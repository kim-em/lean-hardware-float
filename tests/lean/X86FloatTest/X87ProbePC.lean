/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.PC

/-!
# Compiled callers of the x87 entry points under `import X86Float.X87.PC`

A downstream `module` that imports only `X86Float.X87.PC` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake env lean --run tests/lean/X86FloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

namespace X86FloatTest.X87ProbePC

def «p_X86Float_X87_ArithOp_add_elim» := @X86Float.X87.ArithOp.add.elim
def «p_X86Float_X87_ArithOp_ctorElim» := @X86Float.X87.ArithOp.ctorElim
def «p_X86Float_X87_ArithOp_div_elim» := @X86Float.X87.ArithOp.div.elim
def «p_X86Float_X87_ArithOp_divr_elim» := @X86Float.X87.ArithOp.divr.elim
def «p_X86Float_X87_ArithOp_mul_elim» := @X86Float.X87.ArithOp.mul.elim
def «p_X86Float_X87_ArithOp_ofNat» := @X86Float.X87.ArithOp.ofNat
def «p_X86Float_X87_ArithOp_sub_elim» := @X86Float.X87.ArithOp.sub.elim
def «p_X86Float_X87_ArithOp_subr_elim» := @X86Float.X87.ArithOp.subr.elim
def «p_X86Float_X87_FxamClass_codes» := @X86Float.X87.FxamClass.codes
def «p_X86Float_X87_FxamClass_ctorElim» := @X86Float.X87.FxamClass.ctorElim
def «p_X86Float_X87_FxamClass_denormal_elim» := @X86Float.X87.FxamClass.denormal.elim
def «p_X86Float_X87_FxamClass_empty_elim» := @X86Float.X87.FxamClass.empty.elim
def «p_X86Float_X87_FxamClass_infinity_elim» := @X86Float.X87.FxamClass.infinity.elim
def «p_X86Float_X87_FxamClass_nan_elim» := @X86Float.X87.FxamClass.nan.elim
def «p_X86Float_X87_FxamClass_normal_elim» := @X86Float.X87.FxamClass.normal.elim
def «p_X86Float_X87_FxamClass_ofNat» := @X86Float.X87.FxamClass.ofNat
def «p_X86Float_X87_FxamClass_unsupported_elim» := @X86Float.X87.FxamClass.unsupported.elim
def «p_X86Float_X87_FxamClass_zero_elim» := @X86Float.X87.FxamClass.zero.elim
def «p_X86Float_X87_Precision_bits» := @X86Float.X87.Precision.bits
def «p_X86Float_X87_Precision_ctorElim» := @X86Float.X87.Precision.ctorElim
def «p_X86Float_X87_Precision_double_elim» := @X86Float.X87.Precision.double.elim
def «p_X86Float_X87_Precision_extended_elim» := @X86Float.X87.Precision.extended.elim
def «p_X86Float_X87_Precision_fmt» := @X86Float.X87.Precision.fmt
def «p_X86Float_X87_Precision_ofNat» := @X86Float.X87.Precision.ofNat
def «p_X86Float_X87_Precision_single_elim» := @X86Float.X87.Precision.single.elim
def «p_X86Float_X87_add» := @X86Float.X87.add
def «p_X86Float_X87_addBitsPC» := @X86Float.X87.addBitsPC
def «p_X86Float_X87_addPC» := @X86Float.X87.addPC
def «p_X86Float_X87_arith» := @X86Float.X87.arith
def «p_X86Float_X87_arithInt» := @X86Float.X87.arithInt
def «p_X86Float_X87_arithIntPC» := @X86Float.X87.arithIntPC
def «p_X86Float_X87_arithM32» := @X86Float.X87.arithM32
def «p_X86Float_X87_arithM32PC» := @X86Float.X87.arithM32PC
def «p_X86Float_X87_arithM64» := @X86Float.X87.arithM64
def «p_X86Float_X87_arithM64PC» := @X86Float.X87.arithM64PC
def «p_X86Float_X87_arithPC» := @X86Float.X87.arithPC
def «p_X86Float_X87_arithReg» := @X86Float.X87.arithReg
def «p_X86Float_X87_arithRegPC» := @X86Float.X87.arithRegPC
def «p_X86Float_X87_cls» := @X86Float.X87.cls
def «p_X86Float_X87_cmpCodes» := @X86Float.X87.cmpCodes
def «p_X86Float_X87_cmpOutcome» := @X86Float.X87.cmpOutcome
def «p_X86Float_X87_cmpOutcomeI» := @X86Float.X87.cmpOutcomeI
def «p_X86Float_X87_cmpPred» := @X86Float.X87.cmpPred
def «p_X86Float_X87_cmpPredWith» := @X86Float.X87.cmpPredWith
def «p_X86Float_X87_cmpZPC» := @X86Float.X87.cmpZPC
def «p_X86Float_X87_compare» := @X86Float.X87.compare
def «p_X86Float_X87_defaultCW» := @X86Float.X87.defaultCW
def «p_X86Float_X87_div» := @X86Float.X87.div
def «p_X86Float_X87_divBitsPC» := @X86Float.X87.divBitsPC
def «p_X86Float_X87_divPC» := @X86Float.X87.divPC
def «p_X86Float_X87_fabs» := @X86Float.X87.fabs
def «p_X86Float_X87_fchs» := @X86Float.X87.fchs
def «p_X86Float_X87_fcom» := @X86Float.X87.fcom
def «p_X86Float_X87_fcomM32» := @X86Float.X87.fcomM32
def «p_X86Float_X87_fcomM64» := @X86Float.X87.fcomM64
def «p_X86Float_X87_fcomi» := @X86Float.X87.fcomi
def «p_X86Float_X87_fild» := @X86Float.X87.fild
def «p_X86Float_X87_fist» := @X86Float.X87.fist
def «p_X86Float_X87_fisttp» := @X86Float.X87.fisttp
def «p_X86Float_X87_fld32» := @X86Float.X87.fld32
def «p_X86Float_X87_fld64» := @X86Float.X87.fld64
def «p_X86Float_X87_fma» := @X86Float.X87.fma
def «p_X86Float_X87_fmt» := @X86Float.X87.fmt
def «p_X86Float_X87_fsqrt» := @X86Float.X87.fsqrt
def «p_X86Float_X87_fsqrtPC» := @X86Float.X87.fsqrtPC
def «p_X86Float_X87_fst32» := @X86Float.X87.fst32
def «p_X86Float_X87_fst64» := @X86Float.X87.fst64
def «p_X86Float_X87_ftst» := @X86Float.X87.ftst
def «p_X86Float_X87_fucom» := @X86Float.X87.fucom
def «p_X86Float_X87_fucomi» := @X86Float.X87.fucomi
def «p_X86Float_X87_fxam» := @X86Float.X87.fxam
def «p_X86Float_X87_fxamClass» := @X86Float.X87.fxamClass
def «p_X86Float_X87_indefinite» := @X86Float.X87.indefinite
def «p_X86Float_X87_instDecidableEqArithOp» := @X86Float.X87.instDecidableEqArithOp
def «p_X86Float_X87_instDecidableEqCmpOutcome» := @X86Float.X87.instDecidableEqCmpOutcome
def «p_X86Float_X87_instDecidableEqCmpOutcome_decEq» := @X86Float.X87.instDecidableEqCmpOutcome.decEq
def «p_X86Float_X87_instDecidableEqFxamClass» := @X86Float.X87.instDecidableEqFxamClass
def «p_X86Float_X87_instDecidableEqPrecision» := @X86Float.X87.instDecidableEqPrecision
def «p_X86Float_X87_instDecidableEqStatus» := @X86Float.X87.instDecidableEqStatus
def «p_X86Float_X87_instDecidableEqStatus_decEq» := @X86Float.X87.instDecidableEqStatus.decEq
def «p_X86Float_X87_instInhabitedArithOp» := @X86Float.X87.instInhabitedArithOp
def «p_X86Float_X87_instInhabitedArithOp_default» := @X86Float.X87.instInhabitedArithOp.default
def «p_X86Float_X87_instInhabitedCmpOutcome» := @X86Float.X87.instInhabitedCmpOutcome
def «p_X86Float_X87_instInhabitedCmpOutcome_default» := @X86Float.X87.instInhabitedCmpOutcome.default
def «p_X86Float_X87_instInhabitedFxamClass» := @X86Float.X87.instInhabitedFxamClass
def «p_X86Float_X87_instInhabitedFxamClass_default» := @X86Float.X87.instInhabitedFxamClass.default
def «p_X86Float_X87_instInhabitedPrecision» := @X86Float.X87.instInhabitedPrecision
def «p_X86Float_X87_instInhabitedPrecision_default» := @X86Float.X87.instInhabitedPrecision.default
def «p_X86Float_X87_instInhabitedStatus» := @X86Float.X87.instInhabitedStatus
def «p_X86Float_X87_instInhabitedStatus_default» := @X86Float.X87.instInhabitedStatus.default
def «p_X86Float_X87_instReprArithOp» := @X86Float.X87.instReprArithOp
def «p_X86Float_X87_instReprArithOp_repr» := @X86Float.X87.instReprArithOp.repr
def «p_X86Float_X87_instReprCmpOutcome» := @X86Float.X87.instReprCmpOutcome
def «p_X86Float_X87_instReprCmpOutcome_repr» := @X86Float.X87.instReprCmpOutcome.repr
def «p_X86Float_X87_instReprFxamClass» := @X86Float.X87.instReprFxamClass
def «p_X86Float_X87_instReprFxamClass_repr» := @X86Float.X87.instReprFxamClass.repr
def «p_X86Float_X87_instReprPrecision» := @X86Float.X87.instReprPrecision
def «p_X86Float_X87_instReprPrecision_repr» := @X86Float.X87.instReprPrecision.repr
def «p_X86Float_X87_instReprStatus» := @X86Float.X87.instReprStatus
def «p_X86Float_X87_instReprStatus_repr» := @X86Float.X87.instReprStatus.repr
def «p_X86Float_X87_markDE» := @X86Float.X87.markDE
def «p_X86Float_X87_mul» := @X86Float.X87.mul
def «p_X86Float_X87_mulBitsPC» := @X86Float.X87.mulBitsPC
def «p_X86Float_X87_mulPC» := @X86Float.X87.mulPC
def «p_X86Float_X87_nanRank» := @X86Float.X87.nanRank
def «p_X86Float_X87_nanWins» := @X86Float.X87.nanWins
def «p_X86Float_X87_ofCanon» := @X86Float.X87.ofCanon
def «p_X86Float_X87_ofInt» := @X86Float.X87.ofInt
def «p_X86Float_X87_ofInt128» := @X86Float.X87.ofInt128
def «p_X86Float_X87_ofInt64» := @X86Float.X87.ofInt64
def «p_X86Float_X87_ofUInt128» := @X86Float.X87.ofUInt128
def «p_X86Float_X87_ofUInt64» := @X86Float.X87.ofUInt64
def «p_X86Float_X87_propagate» := @X86Float.X87.propagate
def «p_X86Float_X87_rcMode» := @X86Float.X87.rcMode
def «p_X86Float_X87_rebiasExp» := @X86Float.X87.rebiasExp
def «p_X86Float_X87_reg» := @X86Float.X87.reg
def «p_X86Float_X87_sqrt» := @X86Float.X87.sqrt
def «p_X86Float_X87_sqrtBitsPC» := @X86Float.X87.sqrtBitsPC
def «p_X86Float_X87_sqrtPC» := @X86Float.X87.sqrtPC
def «p_X86Float_X87_sub» := @X86Float.X87.sub
def «p_X86Float_X87_subBitsPC» := @X86Float.X87.subBitsPC
def «p_X86Float_X87_subPC» := @X86Float.X87.subPC
def «p_X86Float_X87_toInt128?» := @X86Float.X87.toInt128?
def «p_X86Float_X87_toInt16?» := @X86Float.X87.toInt16?
def «p_X86Float_X87_toInt32?» := @X86Float.X87.toInt32?
def «p_X86Float_X87_toInt64?» := @X86Float.X87.toInt64?
def «p_X86Float_X87_toUInt128?» := @X86Float.X87.toUInt128?
def «p_X86Float_X87_toUInt16?» := @X86Float.X87.toUInt16?
def «p_X86Float_X87_toUInt32?» := @X86Float.X87.toUInt32?
def «p_X86Float_X87_toUInt64?» := @X86Float.X87.toUInt64?
def «p_X86Float_X87_unsupportedResult» := @X86Float.X87.unsupportedResult
def «p_X86Float_X87_widenValue» := @X86Float.X87.widenValue

end X86FloatTest.X87ProbePC
