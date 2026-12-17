/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Print

/-!
# Compiled callers of the x87 entry points under `import X86Float.X87.Print`

A downstream `module` that imports only `X86Float.X87.Print` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake env lean --run tests/lean/X86FloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

namespace X86FloatTest.X87ProbePrint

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
def «p_X86Float_X87_Precision_ctorElim» := @X86Float.X87.Precision.ctorElim
def «p_X86Float_X87_Precision_double_elim» := @X86Float.X87.Precision.double.elim
def «p_X86Float_X87_Precision_extended_elim» := @X86Float.X87.Precision.extended.elim
def «p_X86Float_X87_Precision_ofNat» := @X86Float.X87.Precision.ofNat
def «p_X86Float_X87_Precision_single_elim» := @X86Float.X87.Precision.single.elim
def «p_X86Float_X87_cls» := @X86Float.X87.cls
def «p_X86Float_X87_defaultCW» := @X86Float.X87.defaultCW
def «p_X86Float_X87_fabs» := @X86Float.X87.fabs
def «p_X86Float_X87_fchs» := @X86Float.X87.fchs
def «p_X86Float_X87_fild» := @X86Float.X87.fild
def «p_X86Float_X87_fist» := @X86Float.X87.fist
def «p_X86Float_X87_fisttp» := @X86Float.X87.fisttp
def «p_X86Float_X87_fld32» := @X86Float.X87.fld32
def «p_X86Float_X87_fld64» := @X86Float.X87.fld64
def «p_X86Float_X87_fmt» := @X86Float.X87.fmt
def «p_X86Float_X87_fst32» := @X86Float.X87.fst32
def «p_X86Float_X87_fst64» := @X86Float.X87.fst64
def «p_X86Float_X87_fxam» := @X86Float.X87.fxam
def «p_X86Float_X87_fxamClass» := @X86Float.X87.fxamClass
def «p_X86Float_X87_hexCharsOf» := @X86Float.X87.hexCharsOf
def «p_X86Float_X87_indefinite» := @X86Float.X87.indefinite
def «p_X86Float_X87_instDecidableEqFxamClass» := @X86Float.X87.instDecidableEqFxamClass
def «p_X86Float_X87_instDecidableEqPrecision» := @X86Float.X87.instDecidableEqPrecision
def «p_X86Float_X87_instDecidableEqStatus» := @X86Float.X87.instDecidableEqStatus
def «p_X86Float_X87_instDecidableEqStatus_decEq» := @X86Float.X87.instDecidableEqStatus.decEq
def «p_X86Float_X87_instInhabitedFxamClass» := @X86Float.X87.instInhabitedFxamClass
def «p_X86Float_X87_instInhabitedFxamClass_default» := @X86Float.X87.instInhabitedFxamClass.default
def «p_X86Float_X87_instInhabitedPrecision» := @X86Float.X87.instInhabitedPrecision
def «p_X86Float_X87_instInhabitedPrecision_default» := @X86Float.X87.instInhabitedPrecision.default
def «p_X86Float_X87_instInhabitedStatus» := @X86Float.X87.instInhabitedStatus
def «p_X86Float_X87_instInhabitedStatus_default» := @X86Float.X87.instInhabitedStatus.default
def «p_X86Float_X87_instReprFxamClass» := @X86Float.X87.instReprFxamClass
def «p_X86Float_X87_instReprFxamClass_repr» := @X86Float.X87.instReprFxamClass.repr
def «p_X86Float_X87_instReprPrecision» := @X86Float.X87.instReprPrecision
def «p_X86Float_X87_instReprPrecision_repr» := @X86Float.X87.instReprPrecision.repr
def «p_X86Float_X87_instReprStatus» := @X86Float.X87.instReprStatus
def «p_X86Float_X87_instReprStatus_repr» := @X86Float.X87.instReprStatus.repr
def «p_X86Float_X87_lSuffixChars» := @X86Float.X87.lSuffixChars
def «p_X86Float_X87_nanRank» := @X86Float.X87.nanRank
def «p_X86Float_X87_nanWins» := @X86Float.X87.nanWins
def «p_X86Float_X87_ofCanon» := @X86Float.X87.ofCanon
def «p_X86Float_X87_ofInt» := @X86Float.X87.ofInt
def «p_X86Float_X87_ofInt128With» := @X86Float.X87.ofInt128With
def «p_X86Float_X87_ofInt64» := @X86Float.X87.ofInt64
def «p_X86Float_X87_ofUInt128With» := @X86Float.X87.ofUInt128With
def «p_X86Float_X87_ofUInt64» := @X86Float.X87.ofUInt64
def «p_X86Float_X87_parseHexOutput» := @X86Float.X87.parseHexOutput
def «p_X86Float_X87_parseRaw» := @X86Float.X87.parseRaw
def «p_X86Float_X87_propagate» := @X86Float.X87.propagate
def «p_X86Float_X87_rawChars» := @X86Float.X87.rawChars
def «p_X86Float_X87_rawHexChars» := @X86Float.X87.rawHexChars
def «p_X86Float_X87_rcMode» := @X86Float.X87.rcMode
def «p_X86Float_X87_toHexChars» := @X86Float.X87.toHexChars
def «p_X86Float_X87_toHexString» := @X86Float.X87.toHexString
def «p_X86Float_X87_toInt128?» := @X86Float.X87.toInt128?
def «p_X86Float_X87_toInt16?» := @X86Float.X87.toInt16?
def «p_X86Float_X87_toInt32?» := @X86Float.X87.toInt32?
def «p_X86Float_X87_toInt64?» := @X86Float.X87.toInt64?
def «p_X86Float_X87_toUInt128?» := @X86Float.X87.toUInt128?
def «p_X86Float_X87_toUInt16?» := @X86Float.X87.toUInt16?
def «p_X86Float_X87_toUInt32?» := @X86Float.X87.toUInt32?
def «p_X86Float_X87_toUInt64?» := @X86Float.X87.toUInt64?

end X86FloatTest.X87ProbePrint
