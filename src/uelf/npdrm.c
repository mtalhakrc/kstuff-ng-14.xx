// https://github.com/PS5Dev/Byepervisor/blob/57204cbd7bd26ed4623634d52b0f60f40d630087/hen/src/fpkg.cpp#L82

#include <string.h>
#include <sys/sysproto.h>
#include "utils.h"
#include "npdrm.h"
#include "log.h"
#include "fpu.h"
#include "klogk.h"
#include "sha256.h"

#include <isa-l_crypto/aes_cbc.h>
#include <isa-l_crypto/aes_keyexp.h>

extern char sceSblServiceMailbox_lr_npdrm_cmd_5[];
extern char sceSblServiceMailbox_lr_npdrm_cmd_6[];
extern char sceSblServiceMailbox[];
#if KSTUFF_KELF_NO_TF
extern char syscall_after[];
#endif

/* ShellCore's license gate rejects endTimestamp != INT64_MAX on the no-TF ioctl path. */
static void build_rif_output(const struct Rif* rif, struct RifOutput* output,
                             int force_max_endtime)
{
    output->version = __builtin_bswap16(rif->version);
    output->unk04 = __builtin_bswap16(rif->unk06);
    output->psnid = __builtin_bswap64(rif->psnid);
    output->startTimestamp = __builtin_bswap64(rif->startTimestamp);
    output->endTimestamp = force_max_endtime ? 0x7fffffffffffffffull
                                             : __builtin_bswap64(rif->endTimestamp);
    output->extraFlags = __builtin_bswap64(rif->extraFlags);
    output->type = __builtin_bswap16(rif->type);
    output->contentType = __builtin_bswap16(rif->contentType);
    output->skuFlag = __builtin_bswap16(rif->skuFlag);
    output->unk34 = __builtin_bswap32(rif->unk60);
    output->unk38 = __builtin_bswap32(rif->unk64);
    output->unk3C = 0;
    output->unk40 = 0;
    output->unk44 = 0;
    memcpy(output->contentId, rif->contentId, sizeof(output->contentId));
    memcpy(output->rifIv, rif->rifIv, sizeof(output->rifIv));
    output->unk88 = __builtin_bswap32(rif->unk70);
    output->unk8C = __builtin_bswap32(rif->unk74);
    output->unk90 = __builtin_bswap32(rif->unk78);
    output->unk94 = __builtin_bswap32(rif->unk7C);
    memcpy(output->unk98, rif->unk80, sizeof(output->unk98));
    if (output->skuFlag == 2)
        output->skuFlag = 1;
}

static const uint8_t rif_debug_key[] = {0x96, 0xC2, 0x26, 0x8D, 0x69, 0x26, 0x1C, 0x8B, 0x1E, 0x3B, 0x6B, 0xFF, 0x2F, 0xE0, 0x4E, 0x12};

enum { AES128_EXPKEY_SIZE = 16 * 11 };

#if KSTUFF_OBS
static struct
{
    uint64_t com;
    int valid;
} s_current_ioctl_state;
#endif

#if KSTUFF_OBS
void finish_npdrm_ioctl_state(void)
{
    s_current_ioctl_state.valid = 0;
}
#endif

static struct
{
    uint8_t enc_exp_key[AES128_EXPKEY_SIZE] __attribute__((aligned(16)));
    uint8_t dec_exp_key[AES128_EXPKEY_SIZE] __attribute__((aligned(16)));
    int valid;
} s_rif_debug_key_schedule;

static int aes_cbc_128_decrypt_rif_debug_fpu_held(uint8_t *out, const uint8_t *in, int size, const uint8_t *iv)
{
    int err = -1;
    if (!s_rif_debug_key_schedule.valid)
    {
        if (isal_aes_keyexp_128(rif_debug_key, s_rif_debug_key_schedule.enc_exp_key,
                                s_rif_debug_key_schedule.dec_exp_key))
            goto exit;
        s_rif_debug_key_schedule.valid = 1;
    }
    if (isal_aes_cbc_dec_128(in, iv, s_rif_debug_key_schedule.dec_exp_key, out, size))
        goto exit;
    err = 0;
exit:
    return err;
}

static int sha256_buffer_fpu_held(const unsigned char *in, unsigned long inlen, unsigned char *out)
{
    struct uelf_sha256_context ctx;
    int err = -1;

    uelf_sha256_init(&ctx);
    if(uelf_sha256_update(&ctx, in, inlen))
        goto exit;
    if(uelf_sha256_final(&ctx, out))
        goto exit;
    err = 0;
exit:
    return err;
}

int memcmp(const void *s1, const void *s2, size_t n)
{
    const unsigned char *p1 = (const unsigned char *)s1;
    const unsigned char *p2 = (const unsigned char *)s2;
    for (size_t i = 0; i < n; i++)
    {
        if (p1[i] != p2[i])
        {
            return (int)p1[i] - (int)p2[i];
        }
    }
    return 0;
}

int try_handle_npdrm_mailbox(uint64_t *regs, uint64_t lr)
{
    METRIC_TIME_START(start_cycles);
#define RETURN_NPDRM(value) do { METRIC_TIME(npdrm_mailbox_cycles_total, npdrm_mailbox_cycles_max, start_cycles); return (value); } while(0)
    struct {
        uint32_t cmd;
        uint32_t _pad;
        uint64_t rif_pa;
    } request_hdr;
    uint32_t cmd;
    if (lr != (uint64_t)sceSblServiceMailbox_lr_npdrm_cmd_5 &&
        lr != (uint64_t)sceSblServiceMailbox_lr_npdrm_cmd_6)
    {
        METRIC_INC(npdrm_reject_bad_lr);
        RETURN_NPDRM(0);
    }
    if (copy_from_kernel(&request_hdr, regs[RDX], sizeof(request_hdr)))
    {
        METRIC_INC(npdrm_reject_copy_in_fail);
        RETURN_NPDRM(1);
    }
    cmd = request_hdr.cmd;
    METRIC_INC(npdrm_mailbox_total);
    if(cmd == 5)
        METRIC_INC(npdrm_cmd5);
    else if(cmd == 6)
        METRIC_INC(npdrm_cmd6);

    uint64_t rif_pa = request_hdr.rif_pa;
    /* A malformed physical address must not turn a debug-RIF probe into an
     * out-of-range direct-map read or response write. */
    if (rif_pa < 0x1000 ||
        rif_pa > (1ull << 39) - sizeof(struct RifCmd56MemoryLayout))
        RETURN_NPDRM(1);
    const struct Rif* rif = (const struct Rif*)(DMEM + rif_pa);

    if (rif->type != 0x2)
    {
        METRIC_INC(npdrm_reject_bad_rif_type);
        RETURN_NPDRM(1);
    }

    if (uelf_fpu_enter())
    {
        METRIC_INC(npdrm_reject_fpu_fail);
        RETURN_NPDRM(1);
    }
    uint8_t contentid_hash[32];
    if (sha256_buffer_fpu_held(rif->contentId, sizeof(rif->contentId), contentid_hash))
    {
        uelf_fpu_exit();
        METRIC_INC(npdrm_reject_bad_hash);
        RETURN_NPDRM(1);
    }

    if (memcmp(contentid_hash, rif->rifIv, 16) != 0)
    {
        uelf_fpu_exit();
        METRIC_INC(npdrm_reject_bad_hash);
        // not a debug rif
        RETURN_NPDRM(1);
    }
    METRIC_INC(npdrm_debug_rif_matches);

    if (lr == (uint64_t)sceSblServiceMailbox_lr_npdrm_cmd_6)
    {
        uint8_t decrypted_secret[sizeof(rif->rifSecret)];
        if (aes_cbc_128_decrypt_rif_debug_fpu_held(decrypted_secret, rif->rifSecret,
                                                   sizeof(rif->rifSecret), rif->rifIv))
        {
            uelf_fpu_exit();
            METRIC_INC(npdrm_reject_bad_secret);
            RETURN_NPDRM(1);
        }

        if (memcmp(contentid_hash + 16, decrypted_secret, 16) != 0)
        {
            uelf_fpu_exit();
            // does not use debug rif key/failed to decrypt?
            METRIC_INC(npdrm_reject_bad_secret);
            RETURN_NPDRM(1);
        }

        // copy both unk10 and unk20
        if(copy_to_kernel(regs[RDX] + __builtin_offsetof(struct NpDrmCmd6, unk10), &decrypted_secret[0x70], 0x20))
        {
            uelf_fpu_exit();
            METRIC_INC(npdrm_reject_copy_out_fail);
            RETURN_NPDRM(1);
        }
    }

    struct RifOutput output;
    build_rif_output(rif, &output, 0);

    memcpy(DMEM + rif_pa + __builtin_offsetof(struct RifCmd56MemoryLayout, output), &output, sizeof(output));
    METRIC_INC(npdrm_mailbox_emulated);
#if KSTUFF_OBS
    if(s_current_ioctl_state.valid)
        observe_ioctl_com_emulated(s_current_ioctl_state.com, cmd);
#endif
    observe_current_syscall_emulated();

    uint32_t res = 0;
    if(copy_u32_to_kernel(regs[RDX] + 0x4, res))
    {
        uelf_fpu_exit();
        METRIC_INC(npdrm_reject_copy_out_fail);
        RETURN_NPDRM(1);
    }

    uelf_fpu_exit();
    regs[RIP] = lr;
    regs[RAX] = 0;
    regs[RSP] += 8;
    RETURN_NPDRM(1);
#undef RETURN_NPDRM
}

#if KSTUFF_KELF_NO_TF
enum {
    NPDRM_IOCTL_VERIFY    = 0xC0204E0D,
    NPDRM_IOCTL_DECRYPT   = 0xC0204E0E,
    NPDRM_IOCTL_DECRYPT16 = 0xC0204E16,
};

/* Emulate debug-RIF npdrm ioctls at syscall entry without DR breakpoints; non-debug RIFs fall through. */
int try_emulate_npdrm_ioctl(uint64_t* regs, uint64_t com)
{
    static uint32_t s_npdrm_diag;
    com = (uint32_t)com;
    if(com != NPDRM_IOCTL_VERIFY && com != NPDRM_IOCTL_DECRYPT
    && com != NPDRM_IOCTL_DECRYPT16)
    {
        if(com != 0xc0344e18 && com != 0xc0144e19 && s_npdrm_diag < 16)
        {
            s_npdrm_diag++;
            struct ioctl_args duap;
            uint32_t words[13] = {0};
            char ascii[53];
            int derr = -1;
            ascii[0] = '\0';
            if(!copy_from_kernel(&duap, regs[RSI], sizeof(duap)))
            {
                uint32_t sz = (uint32_t)((com >> 16) & 0x1fff);
                if(sz > sizeof(words)) sz = sizeof(words);
                derr = sz ? copy_from_user_va(words, (uint64_t)duap.data, sz) : 0;
                if(!derr)
                {
                    const unsigned char* b = (const unsigned char*)words;
                    for(uint32_t i = 0; i < sz; i++)
                        ascii[i] = (b[i] >= 0x20 && b[i] <= 0x7e) ? (char)b[i] : '.';
                    ascii[sz] = '\0';
                }
            }
            KLOGK(KLOGK_URGENT, "npdrm skip com=0x%x err=%d w=%x,%x,%x,%x s=%s",
                  (unsigned)com, derr, words[0], words[1], words[2], words[3], ascii);
        }
        return 0;
    }
    const int is_decrypt = (com != NPDRM_IOCTL_VERIFY);
    METRIC_INC(npdrm_ioctl_dispatched);

    struct ioctl_args uap;
    if(copy_from_kernel(&uap, regs[RSI], sizeof(uap)))
        return 0;
    const uint64_t arg_uva = (uint64_t)uap.data;

    uint64_t arg[4];
    if(copy_from_user_va(arg, arg_uva, sizeof(arg)))
    {
        METRIC_INC(npdrm_ioctl_user_fault);
        if(s_npdrm_diag < 32) { s_npdrm_diag++; KLOGK(KLOGK_URGENT, "npdrm fail=arg com=0x%x uva=%lx", (unsigned)com, arg_uva); }
        return 0;
    }

    uint64_t keys_uva, out_uva, in_uva;
    if(is_decrypt)
    {
        keys_uva = (com == NPDRM_IOCTL_DECRYPT) ? arg[0] : 0;
        out_uva  = arg[1];
        in_uva   = arg[2];
    }
    else
    {
        keys_uva = 0;
        out_uva  = arg[0];
        in_uva   = arg[1];
    }
    const uint64_t status_uva = arg_uva + 0x18;

    if(!in_uva)
        return 0;

    struct Rif rif;
    if(copy_from_user_va(&rif, in_uva, sizeof(rif)))
    {
        METRIC_INC(npdrm_ioctl_user_fault);
        if(s_npdrm_diag < 32) { s_npdrm_diag++; KLOGK(KLOGK_URGENT, "npdrm fail=rif com=0x%x uva=%lx", (unsigned)com, in_uva); }
        return 0;
    }

    if(rif.type != 0x2)
    {
        METRIC_INC(npdrm_ioctl_not_debug);
        if(s_npdrm_diag < 32) { s_npdrm_diag++; KLOGK(KLOGK_URGENT, "npdrm fail=type com=0x%x type=0x%x sku=0x%x", (unsigned)com, (unsigned)rif.type, (unsigned)rif.skuFlag); }
        return 0;
    }

    if(uelf_fpu_enter())
    {
        METRIC_INC(npdrm_reject_fpu_fail);
        return 0;
    }
    uint8_t contentid_hash[32];
    if(sha256_buffer_fpu_held(rif.contentId, sizeof(rif.contentId), contentid_hash))
    {
        uelf_fpu_exit();
        return 0;
    }
    if(memcmp(contentid_hash, rif.rifIv, 16) != 0)
    {
        uelf_fpu_exit();
        METRIC_INC(npdrm_ioctl_not_debug);
        if(s_npdrm_diag < 32) { s_npdrm_diag++; KLOGK(KLOGK_URGENT, "npdrm fail=iv com=0x%x", (unsigned)com); }
        return 0;
    }

    uint8_t keys_out[0x40];
    if(is_decrypt)
    {
        uint8_t decrypted_secret[sizeof(rif.rifSecret)];
        if(aes_cbc_128_decrypt_rif_debug_fpu_held(decrypted_secret, rif.rifSecret,
                                                  sizeof(rif.rifSecret), rif.rifIv))
        {
            uelf_fpu_exit();
            METRIC_INC(npdrm_ioctl_decrypt_fail);
            return 0;
        }
        if(memcmp(contentid_hash + 16, decrypted_secret, 16) != 0)
        {
            uelf_fpu_exit();
            METRIC_INC(npdrm_ioctl_decrypt_fail);
            return 0;
        }
        memset(keys_out, 0, 0x20);
        memcpy(keys_out + 0x20, decrypted_secret + 0x70, 0x20);
    }
    uelf_fpu_exit();

    struct RifOutput output;
    build_rif_output(&rif, &output, 1);

    /* Validate all user destinations before writing so a COW/RO page aborts cleanly. */
    if((out_uva && user_va_writable(out_uva, sizeof(output)))
    || (keys_uva && user_va_writable(keys_uva, sizeof(keys_out)))
    || user_va_writable(status_uva, sizeof(uint32_t)))
    {
        METRIC_INC(npdrm_ioctl_user_fault);
        if(s_npdrm_diag < 32) { s_npdrm_diag++; KLOGK(KLOGK_URGENT, "npdrm fail=wr com=0x%x", (unsigned)com); }
        return 0;
    }

    if(copy_u64_to_kernel(regs[RDI] + td_retval, 0))
        return 0;

    if(out_uva && copy_to_user_va(out_uva, &output, sizeof(output)))
    {
        METRIC_INC(npdrm_ioctl_user_fault);
        return 0;
    }
    if(keys_uva && copy_to_user_va(keys_uva, keys_out, sizeof(keys_out)))
    {
        METRIC_INC(npdrm_ioctl_user_fault);
        return 0;
    }
    const uint32_t status_ok = 0;
    if(copy_to_user_va(status_uva, &status_ok, sizeof(status_ok)))
    {
        METRIC_INC(npdrm_ioctl_user_fault);
        return 0;
    }

    regs[RAX] = 0;
    regs[RSP] += 8;
    regs[RIP] = (uint64_t)syscall_after;

    METRIC_INC(npdrm_ioctl_emulated);
    observe_current_syscall_emulated();
    KLOGK(KLOGK_URGENT, "npdrm ioctl emu com=0x%x dec=%d sku=%u", (unsigned)com, is_decrypt, (unsigned)output.skuFlag);
    return 1;
}
#else
static const uint64_t dbgregs_for_ioctl[6] = {
    (uint64_t)sceSblServiceMailbox, 0, 0, 0,
    0, 0x401};
#endif

void handle_ioctl_syscall(uint64_t *regs)
{
    struct ioctl_args uap;
#if KSTUFF_OBS
    finish_npdrm_ioctl_state();
#endif
    if(copy_from_kernel(&uap, regs[RSI], sizeof(uap)))
    {
        METRIC_INC(ioctl_prefilter_copy_in_fail_open);
#if KSTUFF_KELF_NO_TF
        return;
#endif
    }
    else
    {
        uint64_t com = (uint64_t)uap.com;
        if(((com >> 8) & 0xff) != 'N')
        {
            METRIC_INC(ioctl_prefilter_skipped);
            return;
        }
        METRIC_INC(ioctl_prefilter_allowed);
#if KSTUFF_OBS
        s_current_ioctl_state.com = com;
        s_current_ioctl_state.valid = 1;
        observe_ioctl_com_total(com);
#endif
#if KSTUFF_KELF_NO_TF
        observe_syscall_armed(KSTUFF_SYSCALL_IOCTL);
        try_emulate_npdrm_ioctl(regs, com);
        return;
#endif
    }
#if !KSTUFF_KELF_NO_TF
    observe_syscall_armed(KSTUFF_SYSCALL_IOCTL);
    start_syscall_with_dbgregs(regs, dbgregs_for_ioctl);
#endif
}
