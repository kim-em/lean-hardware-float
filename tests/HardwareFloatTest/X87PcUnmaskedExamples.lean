/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87Obs

/-!
# Test block `x87-pc-unmasked`: spot cases of the x87 observation reports

Raw lines of the AMD reports in tests/hw/x87/observations/AuthenticAMD-0x19-0x11/
(the Intel reports are identical apart from their headers), each labelled
with its file and line number, checked against the `…Env` functions of
`X86Float.X87.Ext` by the reader of `HardwareFloatTest.X87Obs`.  For `unmasked.txt` and `c1.txt` only the
fields the check reads are kept.  The whole reports are checked by
`lake -d tests exe x87obs` (run by scripts/audit.sh).  Test code only.
-/

namespace HardwareFloatTest.X87PcUnmaskedExamples
open HardwareFloatTest.X87Obs

/-- `(source, raw line)`. -/
def cases : List (String × String) := [
  ("pc.txt:1772", "fadd_st0i 077f 3fd3:f404471acd76525a bffc:a9b0f81e42f9bc9a bffc:a9b0f81e427fba77 7320"),
  ("pc.txt:4919", "fadd_m64 0b7f 7ffe:ffffff1aae6d6707 8c0f89179dae4305 7ffe:ffffff1aae6d6707 7b20"),
  ("pc.txt:6080", "fmul_st0i 027f 3fcf:e997a9d536fcb4e5 c038:ab936496ef49e974 c009:9c8ecc50e8b63800 7320"),
  ("pc.txt:6656", "fmul_st0i 0a7f 052a:99b4dea15b4555e9 3aa8:d9de7973554e8ae3 0000:0000000000041800 7330"),
  ("pc.txt:6770", "fmul_st0i 0e7f 7fff:8000000000000000 a83a:ffffffffffffffff ffff:8000000000000000 7100"),
  ("pc.txt:8201", "fmul_sti0 0c7f 07a7:fa27296dff8be854 b83a:b813e537cc0720ff 8000:0000000000000000 7130"),
  ("pc.txt:9913", "fmulp 0a7f 0000:0000000000000003 c01d:a000000000000000 8000:00000000f0000000 7902"),
  ("pc.txt:11104", "fmul_m32 067f 8000:0000000000000000 ecf4c441 0000:0000000000000000 7900"),
  ("pc.txt:13099", "fmul_m64 0f7f 002d:a47a155375c3e878 ba6d3d43449c3b3c 8000:0000000000096498 7930"),
  ("pc.txt:13678", "fmul_mi32 027f 8000:0180000000000000 00000005 8000:0780000000000000 7902"),
  ("pc.txt:17032", "fsub_sti0 087f 0000:01dc718ec9cfd665 8000:00d3135239defa78 8000:02af840000000000 7132"),
  ("pc.txt:20772", "fsubr_st0i 067f 0000:000000006776febd 8000:0000000004837ae7 8000:000000006bfa8000 7332"),
  ("pc.txt:20919", "fsubr_st0i 0a7f 8000:00b72c9462f6e31b 0000:00679cddb8988e9e 0000:011ec9721b8f7800 7332"),
  ("pc.txt:21462", "fsubr_st0i 077f 7ffe:ffffffce9850b3e8 ffe0:92421493bfd21037 fffe:ffffffd0e1590637 7320"),
  ("pc.txt:21548", "fsubr_st0i 077f 0000:0000000234c1687b 8000:00000005136eaefe 8000:0000000748301779 7102"),
  ("pc.txt:21995", "fsubr_st0i 0f7f 0000:0000000000000035 8000:000000000000001b 8000:0000000000000050 7102"),
  ("pc.txt:26660", "fdiv_st0i 037f 0000:0000000000000000 3bd4:9302edc18bf4f3c3 0000:0000000000000000 7100"),
  ("pc.txt:26973", "fdiv_st0i 077f 12e1:faa5a33f661d57fd d30f:b8ca423dd80aef57 8000:000000000000ad9f 7330"),
  ("pc.txt:27003", "fdiv_st0i 077f 8000:0000000000000000 bade:dc24eaa40edbad45 0000:0000000000000000 7100"),
  ("pc.txt:28012", "fdiv_sti0 027f 0000:0000000000000000 28dc:8000000000000000 7fff:8000000000000000 7104"),
  ("pc.txt:29455", "fdivp 067f 8000:0000000000000000 2cab:8000000000000000 ffff:8000000000000000 7904"),
  ("pc.txt:31094", "fdiv_m32 037f 0000:0000000000000000 8e872efd 8000:0000000000000000 7900"),
  ("pc.txt:37552", "fdivr_sti0 0e7f 7fff:8000000000000000 4edf:f80e1d0c62c1e3b3 7fff:8000000000000000 7100"),
  ("pc.txt:38058", "fdivr_sti0 0f7f 0000:0000000000000000 237b:cc7e2d1e1b7acb8d 0000:0000000000000000 7100"),
  ("pc.txt:40988", "fdivr_m64 087f 7fff:8000000000000000 d315afcf09282ffa 8000:0000000000000000 7900"),
  ("pc.txt:41139", "fdivr_m64 0c7f 8042:bfda1ef617905a0f 45df54bacf5afc39 fffe:ffffff0000000000 7928"),
  ("pc.txt:41666", "fdivr_m64 037f 8000:0000000000000000 8f4f69436e7dbe59 7fff:8000000000000000 7904"),
  ("pc.txt:44175", "fsqrt 027f 4012:d4774721ca0bb6e7 - 4008:e938291926b2f000 7b20"),
  ("pc.txt:44654", "fsqrt 0a7f 0000:003a56f44ba822ad - 1ffb:acd441efa8733000 7b22"),
  ("pc.txt:44978", "fsqrt 037f 0000:000000003cc7915b - 1fef:b067fa87988479f5 7922"),
  ("pcb.txt:216", "fadd_st0i 0c7f 0001:8000000000000000 8000:0000000000000005 0000:7fffff0000000000 7132"),
  ("pcb.txt:386", "fadd_st0i 0a7f 8001:8000000000000000 0000:00000001719102e9 8000:7ffffffe8e6ef800 7132"),
  ("pcb.txt:579", "fadd_st0i 077f 8001:8000000000000000 0000:00000007189565c5 8000:7ffffff8e76a9a3b 7102"),
  ("pcb.txt:921", "fadd_sti0 077f 0001:8000000000000000 8000:0000000000000156 0000:7ffffffffffffeaa 7102"),
  ("pcb.txt:1338", "fadd_m64 0a7f 0001:8000000000000000 000000000038825a 3be2:e209680000000800 7b22"),
  ("pcb.txt:1376", "fadd_m64 037f 8001:8000000000000000 0004cb3e7229c146 3bff:9967ce453828c000 7b22"),
  ("pcb.txt:1552", "fmul_st0i 047f bffe:ffffd90f116ff142 8001:8000000000000000 0000:7fffec0000000000 7130"),
  ("pcb.txt:1932", "fmul_st0i 037f bffe:ffffffffffff613c 8001:8000000000000007 0000:7fffffffffffb0a5 7330"),
  ("pcb.txt:2246", "fmul_sti0 027f bffe:ffffff44bb111249 0001:8000000000000000 8000:7fffffa25d888800 7130"),
  ("pcb.txt:2510", "fmulp 067f 3ffe:fffffffffffffdf6 8001:8000000000000004 8001:8000000000000000 7b20"),
  ("pcb.txt:2680", "fmul_m64 047f 0000:ffffffffc500d0e7 3fefffffffffffff 0001:ffffff0000000000 7922"),
  ("pcb.txt:3122", "fsub_st0i 0c7f 8001:8000000000000000 8000:00000000297cb730 8000:7fffff0000000000 7132"),
  ("pcb.txt:3310", "fsub_st0i 0e7f 8001:8000000000000000 8000:00000e8c94e735a6 8000:7ffff1736b18c800 7132"),
  ("pcb.txt:3384", "fsub_st0i 037f 0001:8000000000000000 0000:0000000000000001 0000:7fffffffffffffff 7102"),
  ("pcb.txt:3603", "fsub_st0i 0f7f 8001:8000000000000000 8000:00598633b6e13683 8000:7fa679cc491ec97d 7102"),
  ("pcb.txt:3837", "fsub_sti0 0f7f 0001:8000000000000000 0000:000000000785b39c 8000:7ffffffff87a4c64 7102"),
  ("pcb.txt:3896", "fsubp 087f 0001:8000000000000000 0000:0000000000000242 8000:7fffff0000000000 7932"),
  ("pcb.txt:3979", "fsubp 0a7f 8001:8000000000000000 8000:0000000000001aff 0000:7fffffffffffe800 7b32"),
  ("pcb.txt:4156", "fsub_m64 0c7f 0001:8000000000000000 000000002a84ae4f bbea:aa12b90000000000 7922"),
  ("pcb.txt:4211", "fsub_m64 0a7f 8001:8000000000000000 000012a63fb76c70 bbf9:9531fdbb63800000 7922"),
  ("pcb.txt:4387", "fsubr_st0i 047f 8001:8000000000000000 8000:000000000007e9bb 0000:7fffff0000000000 7132"),
  ("pcb.txt:4581", "fsubr_st0i 027f 0001:8000000000000000 0000:0006b04a316e1391 8000:7ff94fb5ce91f000 7332"),
  ("pcb.txt:4648", "fsubr_st0i 067f 0001:8000000000000000 0000:00000000005c6c37 8000:7fffffffffa39800 7332"),
  ("pcb.txt:4931", "fsubr_st0i 0b7f 0001:8000000000000000 0000:002ff798e8a45882 8000:7fd00867175ba77e 7102"),
  ("pcb.txt:5002", "fsubr_st0i 0f7f 8001:8000000000000000 8000:0000000000000001 0000:7fffffffffffffff 7102"),
  ("pcb.txt:5506", "fsubrp 0f7f 8001:8000000000000000 8000:00000000000e15fc 8000:7ffffffffff1ea04 7902"),
  ("pcb.txt:6638", "fdiv_sti0 0e7f 3fff:800000000645ca55 0001:80000000000645ca 0000:7ffffffff9c07800 7130"),
  ("pcb.txt:7334", "fdivr_st0i 087f 3fff:80000000000001f7 0001:8000000000000001 0001:8000000000000000 7320"),
  ("pcb.txt:8066", "fdivr_sti0 0e7f 0001:8000000000000001 bfff:8000000000000170 8000:7ffffffffffff800 7130"),
  ("pcb.txt:8488", "fdivr_m64 027f 0001:800000002b4d46b1 bff0000000000001 fffc:ffffffffa9658000 7920"),
  ("unmasked.txt:420", "[one,den] fdivr_st0i cw=037f a=3fff:8000000000000000 b=0000:4000000000000001 sw=7102 fault=0 top=6 R7=0000:4000000000000001 R6=0000:4000000000000001 mem=- rfl=004"),
  ("unmasked.txt:1309", "[unn+one] fsub_st0i cw=037e a=3fff:4000000000000000 b=3fff:8000000000000000 sw=f181 fault=1 top=6 R7=3fff:8000000000000000 R6=3fff:4000000000000000 mem=- rfl=004"),
  ("unmasked.txt:2536", "[zero,den] fsub_st0i cw=037d a=0000:0000000000000000 b=0000:4000000000000001 sw=f182 fault=1 top=6 R7=0000:4000000000000001 R6=0000:0000000000000000 mem=- rfl=004"),
  ("unmasked.txt:3230", "[inf] fstp64 cw=037d a=7fff:8000000000000000 b=- sw=4100 fault=0 top=0 R7=7fff:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=7ff0000000000000 rfl=004"),
  ("unmasked.txt:3767", "[tiny2,-tiny] fsub_st0i cw=037b a=0001:8000000000000003 b=8001:8000000000000000 sw=7320 fault=0 top=6 R7=8001:8000000000000000 R6=0002:8000000000000002 mem=- rfl=004"),
  ("unmasked.txt:6361", "[tiny,tiny] fmul_st0i cw=036f a=0001:c000000000000001 b=0001:c000000000000001 sw=f3b0 fault=1 top=6 R7=0001:c000000000000001 R6=2004:9000000000000002 mem=- rfl=004"),
  ("unmasked.txt:6532", "[big,two] fdivr_st0i cw=036f a=7ffe:c000000000000001 b=4000:8000000000000000 sw=f3b0 fault=1 top=6 R7=4000:8000000000000000 R6=6000:aaaaaaaaaaaaaaaa mem=- rfl=004"),
  ("unmasked.txt:8049", "[2^2000] fstp32 cw=035f a=47cf:8000000000000000 b=- sw=c3a8 fault=1 top=0 R7=47cf:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f800000 rfl=004"),
  ("unmasked.txt:8761", "[inf,inf32] fsubr_m32 cw=0340 a=7fff:8000000000000000 b=7f800000 sw=f981 fault=1 top=7 R7=7fff:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:8782", "[snan+den] fmul_st0i cw=0340 a=7fff:8000000000000456 b=0000:4000000000000001 sw=f181 fault=1 top=6 R7=0000:4000000000000001 R6=7fff:8000000000000456 mem=- rfl=004"),
  ("unmasked.txt:8795", "[pden,zero] fmul_st0i cw=0340 a=0000:8000000000000001 b=0000:0000000000000000 sw=f182 fault=1 top=6 R7=0000:0000000000000000 R6=0000:8000000000000001 mem=- rfl=004"),
  ("unmasked.txt:8845", "[den,den64] fmul_m64 cw=0340 a=0000:4000000000000001 b=0000000000000001 sw=f982 fault=1 top=7 R7=0000:4000000000000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:8903", "[zero,zero] fdivp cw=0340 a=0000:0000000000000000 b=0000:0000000000000000 sw=f181 fault=1 top=6 R7=0000:0000000000000000 R6=0000:0000000000000000 mem=- rfl=004"),
  ("unmasked.txt:8912", "[one,den32] fdiv_m32 cw=0340 a=3fff:8000000000000000 b=00000001 sw=f982 fault=1 top=7 R7=3fff:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:9487", "[tiny] fistp32 cw=0340 a=0001:c000000000000001 b=- sw=c1a0 fault=1 top=0 R7=0001:c000000000000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=00000000 rfl=004"),
  ("unmasked.txt:9562", "[2^-200] fisttp16 cw=0340 a=3f37:8000000000000000 b=- sw=c1a0 fault=1 top=0 R7=3f37:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=0000 rfl=004"),
  ("unmasked.txt:9566", "[max32+] fisttp16 cw=0340 a=407e:ffffff8000000000 b=- sw=f981 fault=1 top=7 R7=407e:ffffff8000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=5a5a rfl=004"),
  ("unmasked.txt:9637", "[1+2^-40] fisttp64 cw=0340 a=3fff:8000000001000000 b=- sw=c1a0 fault=1 top=0 R7=3fff:8000000001000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=0000000000000001 rfl=004"),
  ("unmasked.txt:11128", "[one,eps64] fsub_m64 cw=0040 a=3fff:8000000000000000 b=3bf0000000000000 sw=fba0 fault=1 top=7 R7=3fff:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:11521", "[-2^63] fchs cw=0040 a=c03e:8000000000000000 b=- sw=7900 fault=0 top=7 R7=403e:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:11546", "[-2.5] fabs cw=0040 a=c000:a000000000000000 b=- sw=7900 fault=0 top=7 R7=4000:a000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:11593", "[unn] ftst cw=0040 a=3fff:4000000000000000 b=- sw=fd81 fault=1 top=7 R7=3fff:4000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:12886", "[1.5*2^200] fst32 cw=0067 a=40c7:c000000000000001 b=- sw=f988 fault=1 top=7 R7=40c7:c000000000000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("unmasked.txt:14819", "[den,den] fsubr_st0i cw=0240 a=0000:4000000000000001 b=0000:4000000000000001 sw=f182 fault=1 top=6 R7=0000:4000000000000001 R6=0000:4000000000000001 mem=- rfl=004"),
  ("unmasked.txt:15085", "[one,snan32] fdivr_m32 cw=0240 a=3fff:8000000000000000 b=7fa00000 sw=f981 fault=1 top=7 R7=3fff:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:15628", "[max32+] fistp64 cw=0240 a=407e:ffffff8000000000 b=- sw=f981 fault=1 top=7 R7=407e:ffffff8000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=7ff5a5a5a5a5a5a5 rfl=004"),
  ("unmasked.txt:15803", "[snan,qnan] fcomip cw=0240 a=7fff:8000000000000456 b=7fff:c000000000000123 sw=f381 fault=1 top=6 R7=7fff:c000000000000123 R6=7fff:8000000000000456 mem=- rfl=045"),
  ("unmasked.txt:18657", "[den,one] fdivp cw=0740 a=0000:4000000000000001 b=3fff:8000000000000000 sw=f182 fault=1 top=6 R7=3fff:8000000000000000 R6=0000:4000000000000001 mem=- rfl=004"),
  ("unmasked.txt:18705", "[one,den] fdivr_st0i cw=0740 a=3fff:8000000000000000 b=0000:4000000000000001 sw=f182 fault=1 top=6 R7=0000:4000000000000001 R6=3fff:8000000000000000 mem=- rfl=004"),
  ("unmasked.txt:19192", "[2^31] fist32 cw=0740 a=401e:8000000000000000 b=- sw=f981 fault=1 top=7 R7=401e:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("unmasked.txt:19233", "[qnan] fistp32 cw=0740 a=7fff:c000000000000123 b=- sw=f981 fault=1 top=7 R7=7fff:c000000000000123 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("unmasked.txt:19268", "[den] fistp64 cw=0740 a=0000:4000000000000001 b=- sw=c1a0 fault=1 top=0 R7=0000:4000000000000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=0000000000000000 rfl=004"),
  ("unmasked.txt:19351", "[max32+] fisttp32 cw=0740 a=407e:ffffff8000000000 b=- sw=f981 fault=1 top=7 R7=407e:ffffff8000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("unmasked.txt:19896", "[den,den64] fdiv_m64 cw=0b7f a=0000:4000000000000001 b=0000000000000001 sw=7902 fault=0 top=7 R7=0432:8000000000000002 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:20733", "[unn+one] fadd_st0i cw=0b40 a=3fff:4000000000000000 b=3fff:8000000000000000 sw=f181 fault=1 top=6 R7=3fff:8000000000000000 R6=3fff:4000000000000000 mem=- rfl=004"),
  ("unmasked.txt:21714", "[pcv] fistp64 cw=0b40 a=3fff:8000000100000001 b=- sw=c3a0 fault=1 top=0 R7=3fff:8000000100000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=0000000000000002 rfl=004"),
  ("unmasked.txt:21819", "[2^-1060] fisttp64 cw=0b40 a=3bdb:8000000000000000 b=- sw=c1a0 fault=1 top=0 R7=3bdb:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=0000000000000000 rfl=004"),
  ("unmasked.txt:23384", "[den,zero32] fsubr_m32 cw=0f40 a=0000:4000000000000001 b=00000000 sw=f982 fault=1 top=7 R7=0000:4000000000000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=- rfl=004"),
  ("unmasked.txt:23860", "[2^-200] fst32 cw=0f40 a=3f37:8000000000000000 b=- sw=f990 fault=1 top=7 R7=3f37:8000000000000000 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("unmasked.txt:24210", "[den] fisttp32 cw=0f40 a=0000:4000000000000001 b=- sw=c1a0 fault=1 top=0 R7=0000:4000000000000001 R6=7fff:a5a5a5a5a5a5a5a5 mem=00000000 rfl=004"),
  ("c1.txt:208", "[add-ovf] fadd_st0i cw=0047 a=7ffe:ffffff7fffffffff b=7ff9:8000000000000000 sw=f3a8 fault=1 top=6 R7=7ff9:8000000000000000 R6=1fff:8200000000000000 mem=- rfl=004"),
  ("c1.txt:406", "[add-ovf] fadd_st0i cw=045f a=fffe:835fdf82f2c8b7ce b=fff1:a4fb9f7bae4f576c sw=f3a0 fault=1 top=6 R7=fff1:a4fb9f7bae4f576c R6=fffe:8365080000000000 mem=- rfl=004"),
  ("c1.txt:434", "[div-ovf] fdiv_st0i cw=045f a=6327:ffffffffffffffff b=22cf:8000000000000001 sw=f1a8 fault=1 top=6 R7=22cf:8000000000000001 R6=7ffe:ffffff0000000000 mem=- rfl=004"),
  ("c1.txt:678", "[mul-ovf] fmul_st0i cw=0847 a=6327:bd0df2473cfbae70 b=dd4f:862bd50c8bd41116 sw=f1a8 fault=1 top=6 R7=dd4f:862bd50c8bd41116 R6=a077:c62b560000000000 mem=- rfl=004"),
  ("c1.txt:1298", "[div-ovf] fdiv_st0i cw=0677 a=6327:ffffffffffffffff b=22cf:8000000000000001 sw=f1a8 fault=1 top=6 R7=22cf:8000000000000001 R6=2057:fffffffffffff800 mem=- rfl=004"),
  ("c1.txt:1598", "[div-ovf] fdiv_st0i cw=0a5f a=e327:ffffffffffffffff b=a290:8000000000000001 sw=f3a8 fault=1 top=6 R7=a290:8000000000000001 R6=7fff:8000000000000000 mem=- rfl=004"),
  ("c1.txt:1621", "[mul-unf] fmul_st0i cw=0a5f a=1cd7:ffffff7fffffffff b=229d:8000000000000000 sw=f3b0 fault=1 top=6 R7=229d:8000000000000000 R6=0000:0000000000000800 mem=- rfl=004"),
  ("c1.txt:1622", "[div-ovf] fdiv_st0i cw=0a5f a=6327:ffffffffffffffff b=22fa:8000000000000001 sw=f3a8 fault=1 top=6 R7=22fa:8000000000000001 R6=7fff:8000000000000000 mem=- rfl=004"),
  ("c1.txt:1862", "[div-ovf] fdiv_st0i cw=0e5f a=6327:ffffffffffffffff b=22fa:8000000000000001 sw=f1a8 fault=1 top=6 R7=22fa:8000000000000001 R6=7ffe:fffffffffffff800 mem=- rfl=004"),
  ("c1.txt:1998", "[mul-ovf] fmul_st0i cw=0377 a=6327:9300a078f2d1700d b=dd14:c7d1788489ccff3d sw=f1a8 fault=1 top=6 R7=dd14:c7d1788489ccff3d R6=a03c:e57b8aeadc57106e mem=- rfl=004"),
  ("c1.txt:2320", "[add-ovf] fadd_st0i cw=075f a=7ffe:ffffff7fffffffff b=7ff9:8000000000000000 sw=f1a8 fault=1 top=6 R7=7ff9:8000000000000000 R6=7ffe:ffffffffffffffff mem=- rfl=004"),
  ("c1.txt:2841", "[div-unf] fdiv_st0i cw=0f47 a=1cd7:e6c3111217459f55 b=5cdb:aaabf6d5e54c2a17 sw=f1b0 fault=1 top=6 R7=5cdb:aaabf6d5e54c2a17 R6=5ffb:ad10fbf6b1124d05 mem=- rfl=004"),
  ("c1.txt:3242", "[inexact] fst32 cw=006f a=c010:94aa9a3988a0c67c b=- sw=7920 fault=0 top=7 R7=c010:94aa9a3988a0c67c R6=7fff:a5a5a5a5a5a5a5a5 mem=c814aa9a rfl=004"),
  ("c1.txt:3515", "[unf32] fistp64 cw=005f a=3f78:f5eea4811d34d5a3 b=- sw=c1a0 fault=1 top=0 R7=3f78:f5eea4811d34d5a3 R6=7fff:a5a5a5a5a5a5a5a5 mem=0000000000000000 rfl=004"),
  ("c1.txt:3577", "[unf64] fst32 cw=0047 a=3bde:b9c72f9c2471be66 b=- sw=f990 fault=1 top=7 R7=3bde:b9c72f9c2471be66 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("c1.txt:3715", "[ovf64] fisttp64 cw=0047 a=4400:8e1709f32370b330 b=- sw=4101 fault=0 top=0 R7=4400:8e1709f32370b330 R6=7fff:a5a5a5a5a5a5a5a5 mem=8000000000000000 rfl=004"),
  ("c1.txt:3934", "[unf64] fstp32 cw=0477 a=3bf9:916f549515597452 b=- sw=4130 fault=0 top=0 R7=3bf9:916f549515597452 R6=7fff:a5a5a5a5a5a5a5a5 mem=00000000 rfl=004"),
  ("c1.txt:4511", "[unf64] fist32 cw=0447 a=bbf0:ea73bf79d371e372 b=- sw=fba0 fault=1 top=7 R7=bbf0:ea73bf79d371e372 R6=7fff:a5a5a5a5a5a5a5a5 mem=ffffffff rfl=004"),
  ("c1.txt:5211", "[inexact] fistp64 cw=085f a=400b:c84e98d19cc65a6b b=- sw=c3a0 fault=1 top=0 R7=400b:c84e98d19cc65a6b R6=7fff:a5a5a5a5a5a5a5a5 mem=000000000000190a rfl=004"),
  ("c1.txt:5312", "[ovf32] fstp64 cw=0847 a=c081:fc1adc28996baeb3 b=- sw=c1a0 fault=1 top=0 R7=c081:fc1adc28996baeb3 R6=7fff:a5a5a5a5a5a5a5a5 mem=c81f835b85132d75 rfl=004"),
  ("c1.txt:6363", "[inexact] fist32 cw=027f a=400b:c84e98d19cc65a6b b=- sw=7b20 fault=0 top=7 R7=400b:c84e98d19cc65a6b R6=7fff:a5a5a5a5a5a5a5a5 mem=0000190a rfl=004"),
  ("c1.txt:7708", "[inexact] fist32 cw=065f a=c010:8a4422c1cd9276c8 b=- sw=fba0 fault=1 top=7 R7=c010:8a4422c1cd9276c8 R6=7fff:a5a5a5a5a5a5a5a5 mem=fffdd6ef rfl=004"),
  ("c1.txt:9466", "[unf32] fstp32 cw=0e47 a=bf7d:b32e763122f18e48 b=- sw=f990 fault=1 top=7 R7=bf7d:b32e763122f18e48 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("c1.txt:9519", "[max32-round] fstp64 cw=0e47 a=407e:ffffff9676d35653 b=- sw=c1a0 fault=1 top=0 R7=407e:ffffff9676d35653 R6=7fff:a5a5a5a5a5a5a5a5 mem=47effffff2ceda6a rfl=004"),
  ("c1.txt:10117", "[unf32] fst32 cw=035f a=3f6e:b8e12b39cb6c93ec b=- sw=f9b0 fault=1 top=7 R7=3f6e:b8e12b39cb6c93ec R6=7fff:a5a5a5a5a5a5a5a5 mem=00000017 rfl=004"),
  ("c1.txt:12378", "[ovf64] fstp64 cw=0f77 a=43ff:c64e53d12bd554f0 b=- sw=f988 fault=1 top=7 R7=43ff:c64e53d12bd554f0 R6=7fff:a5a5a5a5a5a5a5a5 mem=7ff5a5a5a5a5a5a5 rfl=004"),
  ("c1.txt:12785", "[min32-round] fisttp64 cw=0f5f a=bf80:ffffff88a4cf96ed b=- sw=c1a0 fault=1 top=0 R7=bf80:ffffff88a4cf96ed R6=7fff:a5a5a5a5a5a5a5a5 mem=0000000000000000 rfl=004"),
  ("c1.txt:12800", "[ovf32] fst32 cw=0f47 a=c081:fc1adc28996baeb3 b=- sw=f988 fault=1 top=7 R7=c081:fc1adc28996baeb3 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004"),
  ("c1.txt:12824", "[ovf32] fstp32 cw=0f47 a=c081:fc1adc28996baeb3 b=- sw=f988 fault=1 top=7 R7=c081:fc1adc28996baeb3 R6=7fff:a5a5a5a5a5a5a5a5 mem=7f8a5a5a rfl=004")]

/-- `fldcw` after a masked flag (`cwseq.txt`, AMD). -/
def cwCases : List (String × String) := [
  ("cwseq.txt:8", "[IE] cwseq masked,unmask-set cw0=037f cw1=037f cw2=037e a=0000:0000000000000000 b=0000:0000000000000000 sw0=3001 sw1=3001 sw2=b081 fault=1 at=9b fcw=037e fsw=b081"),
  ("cwseq.txt:28", "[DE] cwseq unmask-clear,remask cw0=037f cw1=037e cw2=037f a=0000:4000000000000000 b=3fff:8000000000000000 sw0=3002 sw1=3002 sw2=3002 fault=0 at=- fcw=037f fsw=3002"),
  ("cwseq.txt:55", "[ZE] cwseq unmask-set,remask cw0=037f cw1=037b cw2=037f a=3fff:8000000000000000 b=0000:0000000000000000 sw0=3004 sw1=b084 sw2=eeee fault=1 at=d9 fcw=037b fsw=b084"),
  ("cwseq.txt:81", "[OE] cwseq unmask-set,again cw0=037f cw1=0377 cw2=0377 a=7ffe:8000000000000000 b=7ffe:8000000000000000 sw0=3228 sw1=b2a8 sw2=eeee fault=1 at=d9 fcw=0377 fsw=b2a8"),
  ("cwseq.txt:130", "[PE] cwseq unmask-all,remask cw0=037f cw1=0340 cw2=037f a=3fff:8000000000000000 b=4000:c000000000000000 sw0=3220 sw1=b2a0 sw2=eeee fault=1 at=d9 fcw=0340 fsw=b2a0"),
  ("cwseq.txt:151", "[none] cwseq unmask-all,remask cw0=037f cw1=0340 cw2=037f a=3fff:8000000000000000 b=3fff:8000000000000000 sw0=3000 sw1=3000 sw2=3000 fault=0 at=- fcw=037f fsw=3000")]

/-- The case of the review: a masked divide-by-zero (`1/0`), then
`fldcw 0x037B`, then `fnstsw`.  The AMD EPYC 9R14 reads `0xB884`, `0x8084`
without `TOP`. -/
def fldcwZE : Bool :=
  let env : X86Float.X87.Env := {}
  match X86Float.X87.Ext.arithEnv env .div (f80 0x3fff8000000000000000) (f80 0) with
  | none => false
  | some s => ((env.after s).fldcw 0x037b).fnstsw.toNat &&& (0xFFFF - 0x3800) == 0x8084

/-- Check every case: `(checked, failures)`. -/
def check (quiet : Bool) : IO (Nat × Nat) := do
  let mut fails := 0
  for (src, line) in cases do
    match parse? line with
    | none => IO.println s!"FAIL x87-pc-unmasked {src}: unparsed"; fails := fails + 1
    | some o =>
      match X87Obs.check o with
      | .ok => pure ()
      | v => IO.println s!"FAIL x87-pc-unmasked {src}: {line}\n    {repr v}"; fails := fails + 1
  for (src, line) in cwCases do
    match parseCwseq? line with
    | none => IO.println s!"FAIL x87-pc-unmasked {src}: unparsed"; fails := fails + 1
    | some o =>
      match checkCwseq o with
      | .ok => pure ()
      | v => IO.println s!"FAIL x87-pc-unmasked {src}: {line}\n    {repr v}"; fails := fails + 1
  unless fldcwZE do
    IO.println "FAIL x87-pc-unmasked fldcw 0x037B after a masked ZE: fnstsw without TOP is not 0x8084"
    fails := fails + 1
  let n := cases.length + cwCases.length + 1
  unless quiet do
    IO.println s!"ok   x87-pc-unmasked {n - fails}/{n} observation cases"
  return (n, fails)

end HardwareFloatTest.X87PcUnmaskedExamples
