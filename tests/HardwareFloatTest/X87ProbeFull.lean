/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float

/-!
# Compiled callers of the x87 entry points under `import X86Float`

A downstream `module` that imports only `X86Float` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake -d tests env lean --run tests/HardwareFloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

-- the probes of instances are plain definitions of class type
set_option warn.classDefReducibility false

namespace HardwareFloatTest.X87ProbeFull

def «p_X86Float_C_LongDouble_add» := @X86Float.C.LongDouble.add
def «p_X86Float_C_LongDouble_ceil» := @X86Float.C.LongDouble.ceil
def «p_X86Float_C_LongDouble_ceilWith» := @X86Float.C.LongDouble.ceilWith
def «p_X86Float_C_LongDouble_copysign» := @X86Float.C.LongDouble.copysign
def «p_X86Float_C_LongDouble_decOnOperand» := @X86Float.C.LongDouble.decOnOperand
def «p_X86Float_C_LongDouble_decOnOperand2» := @X86Float.C.LongDouble.decOnOperand2
def «p_X86Float_C_LongDouble_decOnOperand3» := @X86Float.C.LongDouble.decOnOperand3
def «p_X86Float_C_LongDouble_decValueOf» := @X86Float.C.LongDouble.decValueOf
def «p_X86Float_C_LongDouble_decValueWith» := @X86Float.C.LongDouble.decValueWith
def «p_X86Float_C_LongDouble_div» := @X86Float.C.LongDouble.div
def «p_X86Float_C_LongDouble_eq» := @X86Float.C.LongDouble.eq
def «p_X86Float_C_LongDouble_fabs» := @X86Float.C.LongDouble.fabs
def «p_X86Float_C_LongDouble_floor» := @X86Float.C.LongDouble.floor
def «p_X86Float_C_LongDouble_floorWith» := @X86Float.C.LongDouble.floorWith
def «p_X86Float_C_LongDouble_fma» := @X86Float.C.LongDouble.fma
def «p_X86Float_C_LongDouble_fmax» := @X86Float.C.LongDouble.fmax
def «p_X86Float_C_LongDouble_fmaxFast» := @X86Float.C.LongDouble.fmaxFast
def «p_X86Float_C_LongDouble_fmaxKey» := @X86Float.C.LongDouble.fmaxKey
def «p_X86Float_C_LongDouble_fmaxKeyed» := @X86Float.C.LongDouble.fmaxKeyed
def «p_X86Float_C_LongDouble_fmin» := @X86Float.C.LongDouble.fmin
def «p_X86Float_C_LongDouble_fminFast» := @X86Float.C.LongDouble.fminFast
def «p_X86Float_C_LongDouble_fminKey» := @X86Float.C.LongDouble.fminKey
def «p_X86Float_C_LongDouble_fminKeyed» := @X86Float.C.LongDouble.fminKeyed
def «p_X86Float_C_LongDouble_fpclassify» := @X86Float.C.LongDouble.fpclassify
def «p_X86Float_C_LongDouble_fpclassifyOp» := @X86Float.C.LongDouble.fpclassifyOp
def «p_X86Float_C_LongDouble_frndintC» := @X86Float.C.LongDouble.frndintC
def «p_X86Float_C_LongDouble_ge» := @X86Float.C.LongDouble.ge
def «p_X86Float_C_LongDouble_gt» := @X86Float.C.LongDouble.gt
def «p_X86Float_C_LongDouble_instDecidableCopysignPermitted» := @X86Float.C.LongDouble.instDecidableCopysignPermitted
def «p_X86Float_C_LongDouble_instDecidableNaNRel» := @X86Float.C.LongDouble.instDecidableNaNRel
def «p_X86Float_C_LongDouble_isNaNEnc» := @X86Float.C.LongDouble.isNaNEnc
def «p_X86Float_C_LongDouble_isUnsupported» := @X86Float.C.LongDouble.isUnsupported
def «p_X86Float_C_LongDouble_isfinite» := @X86Float.C.LongDouble.isfinite
def «p_X86Float_C_LongDouble_isinf» := @X86Float.C.LongDouble.isinf
def «p_X86Float_C_LongDouble_isnan» := @X86Float.C.LongDouble.isnan
def «p_X86Float_C_LongDouble_keepFlags» := @X86Float.C.LongDouble.keepFlags
def «p_X86Float_C_LongDouble_le» := @X86Float.C.LongDouble.le
def «p_X86Float_C_LongDouble_liftBin» := @X86Float.C.LongDouble.liftBin
def «p_X86Float_C_LongDouble_liftTri» := @X86Float.C.LongDouble.liftTri
def «p_X86Float_C_LongDouble_liftUn» := @X86Float.C.LongDouble.liftUn
def «p_X86Float_C_LongDouble_llrint» := @X86Float.C.LongDouble.llrint
def «p_X86Float_C_LongDouble_llrintWith» := @X86Float.C.LongDouble.llrintWith
def «p_X86Float_C_LongDouble_lrint» := @X86Float.C.LongDouble.lrint
def «p_X86Float_C_LongDouble_lrintWith» := @X86Float.C.LongDouble.lrintWith
def «p_X86Float_C_LongDouble_lrintWithFast» := @X86Float.C.LongDouble.lrintWithFast
def «p_X86Float_C_LongDouble_lt» := @X86Float.C.LongDouble.lt
def «p_X86Float_C_LongDouble_mul» := @X86Float.C.LongDouble.mul
def «p_X86Float_C_LongDouble_ne» := @X86Float.C.LongDouble.ne
def «p_X86Float_C_LongDouble_nearbyint» := @X86Float.C.LongDouble.nearbyint
def «p_X86Float_C_LongDouble_nearbyintWith» := @X86Float.C.LongDouble.nearbyintWith
def «p_X86Float_C_LongDouble_neg» := @X86Float.C.LongDouble.neg
def «p_X86Float_C_LongDouble_ofDouble» := @X86Float.C.LongDouble.ofDouble
def «p_X86Float_C_LongDouble_ofFloat» := @X86Float.C.LongDouble.ofFloat
def «p_X86Float_C_LongDouble_ofInt128» := @X86Float.C.LongDouble.ofInt128
def «p_X86Float_C_LongDouble_ofInt32» := @X86Float.C.LongDouble.ofInt32
def «p_X86Float_C_LongDouble_ofInt64» := @X86Float.C.LongDouble.ofInt64
def «p_X86Float_C_LongDouble_ofUInt128» := @X86Float.C.LongDouble.ofUInt128
def «p_X86Float_C_LongDouble_ofUInt32» := @X86Float.C.LongDouble.ofUInt32
def «p_X86Float_C_LongDouble_ofUInt64» := @X86Float.C.LongDouble.ofUInt64
def «p_X86Float_C_LongDouble_rint» := @X86Float.C.LongDouble.rint
def «p_X86Float_C_LongDouble_rintWith» := @X86Float.C.LongDouble.rintWith
def «p_X86Float_C_LongDouble_round» := @X86Float.C.LongDouble.round
def «p_X86Float_C_LongDouble_roundWith» := @X86Float.C.LongDouble.roundWith
def «p_X86Float_C_LongDouble_roundeven» := @X86Float.C.LongDouble.roundeven
def «p_X86Float_C_LongDouble_roundevenWith» := @X86Float.C.LongDouble.roundevenWith
def «p_X86Float_C_LongDouble_signbit» := @X86Float.C.LongDouble.signbit
def «p_X86Float_C_LongDouble_sqrt» := @X86Float.C.LongDouble.sqrt
def «p_X86Float_C_LongDouble_sub» := @X86Float.C.LongDouble.sub
def «p_X86Float_C_LongDouble_supported» := @X86Float.C.LongDouble.supported
def «p_X86Float_C_LongDouble_toDouble» := @X86Float.C.LongDouble.toDouble
def «p_X86Float_C_LongDouble_toFloat» := @X86Float.C.LongDouble.toFloat
def «p_X86Float_C_LongDouble_toInt128?» := @X86Float.C.LongDouble.toInt128?
def «p_X86Float_C_LongDouble_toInt32?» := @X86Float.C.LongDouble.toInt32?
def «p_X86Float_C_LongDouble_toInt32AnnexF» := @X86Float.C.LongDouble.toInt32AnnexF
def «p_X86Float_C_LongDouble_toInt32AnnexFFast» := @X86Float.C.LongDouble.toInt32AnnexFFast
def «p_X86Float_C_LongDouble_toInt64?» := @X86Float.C.LongDouble.toInt64?
def «p_X86Float_C_LongDouble_toInt64AnnexF» := @X86Float.C.LongDouble.toInt64AnnexF
def «p_X86Float_C_LongDouble_toInt64AnnexFFast» := @X86Float.C.LongDouble.toInt64AnnexFFast
def «p_X86Float_C_LongDouble_toUInt128?» := @X86Float.C.LongDouble.toUInt128?
def «p_X86Float_C_LongDouble_toUInt32?» := @X86Float.C.LongDouble.toUInt32?
def «p_X86Float_C_LongDouble_toUInt32AnnexF» := @X86Float.C.LongDouble.toUInt32AnnexF
def «p_X86Float_C_LongDouble_toUInt32AnnexFFast» := @X86Float.C.LongDouble.toUInt32AnnexFFast
def «p_X86Float_C_LongDouble_toUInt64?» := @X86Float.C.LongDouble.toUInt64?
def «p_X86Float_C_LongDouble_toUInt64AnnexF» := @X86Float.C.LongDouble.toUInt64AnnexF
def «p_X86Float_C_LongDouble_toUInt64AnnexFFast» := @X86Float.C.LongDouble.toUInt64AnnexFFast
def «p_X86Float_C_LongDouble_toUIntAnnexFFin» := @X86Float.C.LongDouble.toUIntAnnexFFin
def «p_X86Float_C_LongDouble_toUIntAnnexFWord» := @X86Float.C.LongDouble.toUIntAnnexFWord
def «p_X86Float_C_LongDouble_trunc» := @X86Float.C.LongDouble.trunc
def «p_X86Float_C_LongDouble_truncWith» := @X86Float.C.LongDouble.truncWith
def «p_X86Float_C_LongDouble_value?» := @X86Float.C.LongDouble.value?
def «p_X86Float_Consumer_extToU64Seq» := @X86Float.Consumer.extToU64Seq
def «p_X86Float_Consumer_extToU64With» := @X86Float.Consumer.extToU64With
def «p_X86Float_Consumer_fistTrunc16Env» := @X86Float.Consumer.fistTrunc16Env
def «p_X86Float_Consumer_fistTrunc32Env» := @X86Float.Consumer.fistTrunc32Env
def «p_X86Float_Consumer_fistTrunc64Env» := @X86Float.Consumer.fistTrunc64Env
def «p_X86Float_Consumer_u64ToExtWith» := @X86Float.Consumer.u64ToExtWith
def «p_X86Float_X87_Ext_abs» := @X86Float.X87.Ext.abs
def «p_X86Float_X87_Ext_absEnv» := @X86Float.X87.Ext.absEnv
def «p_X86Float_X87_Ext_add» := @X86Float.X87.Ext.add
def «p_X86Float_X87_Ext_addEnv» := @X86Float.X87.Ext.addEnv
def «p_X86Float_X87_Ext_addWith» := @X86Float.X87.Ext.addWith
def «p_X86Float_X87_Ext_arithEnv» := @X86Float.X87.Ext.arithEnv
def «p_X86Float_X87_Ext_arithF32Env» := @X86Float.X87.Ext.arithF32Env
def «p_X86Float_X87_Ext_arithF32With» := @X86Float.X87.Ext.arithF32With
def «p_X86Float_X87_Ext_arithF64Env» := @X86Float.X87.Ext.arithF64Env
def «p_X86Float_X87_Ext_arithF64With» := @X86Float.X87.Ext.arithF64With
def «p_X86Float_X87_Ext_arithInt16Env» := @X86Float.X87.Ext.arithInt16Env
def «p_X86Float_X87_Ext_arithInt16With» := @X86Float.X87.Ext.arithInt16With
def «p_X86Float_X87_Ext_arithInt32Env» := @X86Float.X87.Ext.arithInt32Env
def «p_X86Float_X87_Ext_arithInt32With» := @X86Float.X87.Ext.arithInt32With
def «p_X86Float_X87_Ext_arithWith» := @X86Float.X87.Ext.arithWith
def «p_X86Float_X87_Ext_cls» := @X86Float.X87.Ext.cls
def «p_X86Float_X87_Ext_cmpPred» := @X86Float.X87.Ext.cmpPred
def «p_X86Float_X87_Ext_cmpPredWith» := @X86Float.X87.Ext.cmpPredWith
def «p_X86Float_X87_Ext_cvt16» := @X86Float.X87.Ext.cvt16
def «p_X86Float_X87_Ext_cvt16Env» := @X86Float.X87.Ext.cvt16Env
def «p_X86Float_X87_Ext_cvt16With» := @X86Float.X87.Ext.cvt16With
def «p_X86Float_X87_Ext_cvt32» := @X86Float.X87.Ext.cvt32
def «p_X86Float_X87_Ext_cvt32Env» := @X86Float.X87.Ext.cvt32Env
def «p_X86Float_X87_Ext_cvt32With» := @X86Float.X87.Ext.cvt32With
def «p_X86Float_X87_Ext_cvt64» := @X86Float.X87.Ext.cvt64
def «p_X86Float_X87_Ext_cvt64Env» := @X86Float.X87.Ext.cvt64Env
def «p_X86Float_X87_Ext_cvt64With» := @X86Float.X87.Ext.cvt64With
def «p_X86Float_X87_Ext_cvtt16» := @X86Float.X87.Ext.cvtt16
def «p_X86Float_X87_Ext_cvtt16Env» := @X86Float.X87.Ext.cvtt16Env
def «p_X86Float_X87_Ext_cvtt16With» := @X86Float.X87.Ext.cvtt16With
def «p_X86Float_X87_Ext_cvtt32» := @X86Float.X87.Ext.cvtt32
def «p_X86Float_X87_Ext_cvtt32Env» := @X86Float.X87.Ext.cvtt32Env
def «p_X86Float_X87_Ext_cvtt32With» := @X86Float.X87.Ext.cvtt32With
def «p_X86Float_X87_Ext_cvtt64» := @X86Float.X87.Ext.cvtt64
def «p_X86Float_X87_Ext_cvtt64Env» := @X86Float.X87.Ext.cvtt64Env
def «p_X86Float_X87_Ext_cvtt64With» := @X86Float.X87.Ext.cvtt64With
def «p_X86Float_X87_Ext_div» := @X86Float.X87.Ext.div
def «p_X86Float_X87_Ext_divEnv» := @X86Float.X87.Ext.divEnv
def «p_X86Float_X87_Ext_divWith» := @X86Float.X87.Ext.divWith
def «p_X86Float_X87_Ext_fcom» := @X86Float.X87.Ext.fcom
def «p_X86Float_X87_Ext_fcomEnv» := @X86Float.X87.Ext.fcomEnv
def «p_X86Float_X87_Ext_fcomF32» := @X86Float.X87.Ext.fcomF32
def «p_X86Float_X87_Ext_fcomF32Env» := @X86Float.X87.Ext.fcomF32Env
def «p_X86Float_X87_Ext_fcomF64» := @X86Float.X87.Ext.fcomF64
def «p_X86Float_X87_Ext_fcomF64Env» := @X86Float.X87.Ext.fcomF64Env
def «p_X86Float_X87_Ext_fcomi» := @X86Float.X87.Ext.fcomi
def «p_X86Float_X87_Ext_fcomiEnv» := @X86Float.X87.Ext.fcomiEnv
def «p_X86Float_X87_Ext_fma» := @X86Float.X87.Ext.fma
def «p_X86Float_X87_Ext_fmaWith» := @X86Float.X87.Ext.fmaWith
def «p_X86Float_X87_Ext_frndint» := @X86Float.X87.Ext.frndint
def «p_X86Float_X87_Ext_frndintEnv» := @X86Float.X87.Ext.frndintEnv
def «p_X86Float_X87_Ext_frndintWith» := @X86Float.X87.Ext.frndintWith
def «p_X86Float_X87_Ext_ftst» := @X86Float.X87.Ext.ftst
def «p_X86Float_X87_Ext_ftstEnv» := @X86Float.X87.Ext.ftstEnv
def «p_X86Float_X87_Ext_fucom» := @X86Float.X87.Ext.fucom
def «p_X86Float_X87_Ext_fucomEnv» := @X86Float.X87.Ext.fucomEnv
def «p_X86Float_X87_Ext_fucomi» := @X86Float.X87.Ext.fucomi
def «p_X86Float_X87_Ext_fucomiEnv» := @X86Float.X87.Ext.fucomiEnv
def «p_X86Float_X87_Ext_fxam» := @X86Float.X87.Ext.fxam
def «p_X86Float_X87_Ext_fxamClass» := @X86Float.X87.Ext.fxamClass
def «p_X86Float_X87_Ext_fxamEnv» := @X86Float.X87.Ext.fxamEnv
def «p_X86Float_X87_Ext_indefinite» := @X86Float.X87.Ext.indefinite
def «p_X86Float_X87_Ext_instHashable» := @X86Float.X87.Ext.instHashable
def «p_X86Float_X87_Ext_instInhabited» := @X86Float.X87.Ext.instInhabited
def «p_X86Float_X87_Ext_instRepr» := @X86Float.X87.Ext.instRepr
def «p_X86Float_X87_Ext_instToString» := @X86Float.X87.Ext.instToString
def «p_X86Float_X87_Ext_isCanonical» := @X86Float.X87.Ext.isCanonical
def «p_X86Float_X87_Ext_isUnsupported» := @X86Float.X87.Ext.isUnsupported
def «p_X86Float_X87_Ext_lift» := @X86Float.X87.Ext.lift
def «p_X86Float_X87_Ext_moveEnv» := @X86Float.X87.Ext.moveEnv
def «p_X86Float_X87_Ext_mul» := @X86Float.X87.Ext.mul
def «p_X86Float_X87_Ext_mulEnv» := @X86Float.X87.Ext.mulEnv
def «p_X86Float_X87_Ext_mulWith» := @X86Float.X87.Ext.mulWith
def «p_X86Float_X87_Ext_neg» := @X86Float.X87.Ext.neg
def «p_X86Float_X87_Ext_negEnv» := @X86Float.X87.Ext.negEnv
def «p_X86Float_X87_Ext_ofBits» := @X86Float.X87.Ext.ofBits
def «p_X86Float_X87_Ext_ofF32» := @X86Float.X87.Ext.ofF32
def «p_X86Float_X87_Ext_ofF32Env» := @X86Float.X87.Ext.ofF32Env
def «p_X86Float_X87_Ext_ofF32With» := @X86Float.X87.Ext.ofF32With
def «p_X86Float_X87_Ext_ofF64» := @X86Float.X87.Ext.ofF64
def «p_X86Float_X87_Ext_ofF64Env» := @X86Float.X87.Ext.ofF64Env
def «p_X86Float_X87_Ext_ofF64With» := @X86Float.X87.Ext.ofF64With
def «p_X86Float_X87_Ext_ofInt» := @X86Float.X87.Ext.ofInt
def «p_X86Float_X87_Ext_ofInt128» := @X86Float.X87.Ext.ofInt128
def «p_X86Float_X87_Ext_ofInt128With» := @X86Float.X87.Ext.ofInt128With
def «p_X86Float_X87_Ext_ofInt16» := @X86Float.X87.Ext.ofInt16
def «p_X86Float_X87_Ext_ofInt16Env» := @X86Float.X87.Ext.ofInt16Env
def «p_X86Float_X87_Ext_ofInt32» := @X86Float.X87.Ext.ofInt32
def «p_X86Float_X87_Ext_ofInt32Env» := @X86Float.X87.Ext.ofInt32Env
def «p_X86Float_X87_Ext_ofInt64» := @X86Float.X87.Ext.ofInt64
def «p_X86Float_X87_Ext_ofInt64Env» := @X86Float.X87.Ext.ofInt64Env
def «p_X86Float_X87_Ext_ofIntWith» := @X86Float.X87.Ext.ofIntWith
def «p_X86Float_X87_Ext_ofUInt128» := @X86Float.X87.Ext.ofUInt128
def «p_X86Float_X87_Ext_ofUInt128With» := @X86Float.X87.Ext.ofUInt128With
def «p_X86Float_X87_Ext_ofUInt64» := @X86Float.X87.Ext.ofUInt64
def «p_X86Float_X87_Ext_parseHexOutput» := @X86Float.X87.Ext.parseHexOutput
def «p_X86Float_X87_Ext_sign» := @X86Float.X87.Ext.sign
def «p_X86Float_X87_Ext_sqrt» := @X86Float.X87.Ext.sqrt
def «p_X86Float_X87_Ext_sqrtEnv» := @X86Float.X87.Ext.sqrtEnv
def «p_X86Float_X87_Ext_sqrtWith» := @X86Float.X87.Ext.sqrtWith
def «p_X86Float_X87_Ext_sub» := @X86Float.X87.Ext.sub
def «p_X86Float_X87_Ext_subEnv» := @X86Float.X87.Ext.subEnv
def «p_X86Float_X87_Ext_subWith» := @X86Float.X87.Ext.subWith
def «p_X86Float_X87_Ext_toBits» := @X86Float.X87.Ext.toBits
def «p_X86Float_X87_Ext_toF32» := @X86Float.X87.Ext.toF32
def «p_X86Float_X87_Ext_toF32Env» := @X86Float.X87.Ext.toF32Env
def «p_X86Float_X87_Ext_toF32With» := @X86Float.X87.Ext.toF32With
def «p_X86Float_X87_Ext_toF64» := @X86Float.X87.Ext.toF64
def «p_X86Float_X87_Ext_toF64Env» := @X86Float.X87.Ext.toF64Env
def «p_X86Float_X87_Ext_toF64With» := @X86Float.X87.Ext.toF64With
def «p_X86Float_X87_Ext_toHexString» := @X86Float.X87.Ext.toHexString
def «p_X86Float_X87_Ext_toInt128?» := @X86Float.X87.Ext.toInt128?
def «p_X86Float_X87_Ext_toInt16?» := @X86Float.X87.Ext.toInt16?
def «p_X86Float_X87_Ext_toInt32?» := @X86Float.X87.Ext.toInt32?
def «p_X86Float_X87_Ext_toInt64?» := @X86Float.X87.Ext.toInt64?
def «p_X86Float_X87_Ext_toUInt128?» := @X86Float.X87.Ext.toUInt128?
def «p_X86Float_X87_Ext_toUInt16?» := @X86Float.X87.Ext.toUInt16?
def «p_X86Float_X87_Ext_toUInt32?» := @X86Float.X87.Ext.toUInt32?
def «p_X86Float_X87_Ext_toUInt64?» := @X86Float.X87.Ext.toUInt64?
def «p_X86Float_X87_Ext_toValueString» := @X86Float.X87.Ext.toValueString
def «p_X86Float_X87_instDecidableEqExt» := @X86Float.X87.instDecidableEqExt
def «p_X86Float_X87_instDecidableEqExt_decEq» := @X86Float.X87.instDecidableEqExt.decEq

end HardwareFloatTest.X87ProbeFull
