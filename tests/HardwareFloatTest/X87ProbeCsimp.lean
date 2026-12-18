/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Csimp

/-!
# Compiled callers of the x87 entry points under `import X86Float.X87.Fast.Csimp`

A downstream `module` that imports only `X86Float.X87.Fast.Csimp` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake -d tests env lean --run tests/HardwareFloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

-- the probes of instances are plain definitions of class type
set_option warn.classDefReducibility false

namespace HardwareFloatTest.X87ProbeCsimp

def «p_X86Float_X87_Ext_abs» := @X86Float.X87.Ext.abs
def «p_X86Float_X87_Ext_add» := @X86Float.X87.Ext.add
def «p_X86Float_X87_Ext_addWith» := @X86Float.X87.Ext.addWith
def «p_X86Float_X87_Ext_arithF32With» := @X86Float.X87.Ext.arithF32With
def «p_X86Float_X87_Ext_arithF64With» := @X86Float.X87.Ext.arithF64With
def «p_X86Float_X87_Ext_arithInt16With» := @X86Float.X87.Ext.arithInt16With
def «p_X86Float_X87_Ext_arithInt32With» := @X86Float.X87.Ext.arithInt32With
def «p_X86Float_X87_Ext_arithWith» := @X86Float.X87.Ext.arithWith
def «p_X86Float_X87_Ext_cls» := @X86Float.X87.Ext.cls
def «p_X86Float_X87_Ext_cmpPred» := @X86Float.X87.Ext.cmpPred
def «p_X86Float_X87_Ext_cmpPredWith» := @X86Float.X87.Ext.cmpPredWith
def «p_X86Float_X87_Ext_cvt16» := @X86Float.X87.Ext.cvt16
def «p_X86Float_X87_Ext_cvt16With» := @X86Float.X87.Ext.cvt16With
def «p_X86Float_X87_Ext_cvt32» := @X86Float.X87.Ext.cvt32
def «p_X86Float_X87_Ext_cvt32With» := @X86Float.X87.Ext.cvt32With
def «p_X86Float_X87_Ext_cvt64» := @X86Float.X87.Ext.cvt64
def «p_X86Float_X87_Ext_cvt64With» := @X86Float.X87.Ext.cvt64With
def «p_X86Float_X87_Ext_cvtt16» := @X86Float.X87.Ext.cvtt16
def «p_X86Float_X87_Ext_cvtt16With» := @X86Float.X87.Ext.cvtt16With
def «p_X86Float_X87_Ext_cvtt32» := @X86Float.X87.Ext.cvtt32
def «p_X86Float_X87_Ext_cvtt32With» := @X86Float.X87.Ext.cvtt32With
def «p_X86Float_X87_Ext_cvtt64» := @X86Float.X87.Ext.cvtt64
def «p_X86Float_X87_Ext_cvtt64With» := @X86Float.X87.Ext.cvtt64With
def «p_X86Float_X87_Ext_div» := @X86Float.X87.Ext.div
def «p_X86Float_X87_Ext_divWith» := @X86Float.X87.Ext.divWith
def «p_X86Float_X87_Ext_fcom» := @X86Float.X87.Ext.fcom
def «p_X86Float_X87_Ext_fcomF32» := @X86Float.X87.Ext.fcomF32
def «p_X86Float_X87_Ext_fcomF64» := @X86Float.X87.Ext.fcomF64
def «p_X86Float_X87_Ext_fcomi» := @X86Float.X87.Ext.fcomi
def «p_X86Float_X87_Ext_fma» := @X86Float.X87.Ext.fma
def «p_X86Float_X87_Ext_fmaWith» := @X86Float.X87.Ext.fmaWith
def «p_X86Float_X87_Ext_ftst» := @X86Float.X87.Ext.ftst
def «p_X86Float_X87_Ext_fucom» := @X86Float.X87.Ext.fucom
def «p_X86Float_X87_Ext_fucomi» := @X86Float.X87.Ext.fucomi
def «p_X86Float_X87_Ext_fxam» := @X86Float.X87.Ext.fxam
def «p_X86Float_X87_Ext_fxamClass» := @X86Float.X87.Ext.fxamClass
def «p_X86Float_X87_Ext_indefinite» := @X86Float.X87.Ext.indefinite
def «p_X86Float_X87_Ext_instHashable» := @X86Float.X87.Ext.instHashable
def «p_X86Float_X87_Ext_instInhabited» := @X86Float.X87.Ext.instInhabited
def «p_X86Float_X87_Ext_instRepr» := @X86Float.X87.Ext.instRepr
def «p_X86Float_X87_Ext_isCanonical» := @X86Float.X87.Ext.isCanonical
def «p_X86Float_X87_Ext_isUnsupported» := @X86Float.X87.Ext.isUnsupported
def «p_X86Float_X87_Ext_lift» := @X86Float.X87.Ext.lift
def «p_X86Float_X87_Ext_mul» := @X86Float.X87.Ext.mul
def «p_X86Float_X87_Ext_mulWith» := @X86Float.X87.Ext.mulWith
def «p_X86Float_X87_Ext_neg» := @X86Float.X87.Ext.neg
def «p_X86Float_X87_Ext_ofBits» := @X86Float.X87.Ext.ofBits
def «p_X86Float_X87_Ext_ofF32» := @X86Float.X87.Ext.ofF32
def «p_X86Float_X87_Ext_ofF32With» := @X86Float.X87.Ext.ofF32With
def «p_X86Float_X87_Ext_ofF64» := @X86Float.X87.Ext.ofF64
def «p_X86Float_X87_Ext_ofF64With» := @X86Float.X87.Ext.ofF64With
def «p_X86Float_X87_Ext_ofInt» := @X86Float.X87.Ext.ofInt
def «p_X86Float_X87_Ext_ofInt128» := @X86Float.X87.Ext.ofInt128
def «p_X86Float_X87_Ext_ofInt128With» := @X86Float.X87.Ext.ofInt128With
def «p_X86Float_X87_Ext_ofInt16» := @X86Float.X87.Ext.ofInt16
def «p_X86Float_X87_Ext_ofInt32» := @X86Float.X87.Ext.ofInt32
def «p_X86Float_X87_Ext_ofInt64» := @X86Float.X87.Ext.ofInt64
def «p_X86Float_X87_Ext_ofIntWith» := @X86Float.X87.Ext.ofIntWith
def «p_X86Float_X87_Ext_ofUInt128» := @X86Float.X87.Ext.ofUInt128
def «p_X86Float_X87_Ext_ofUInt128With» := @X86Float.X87.Ext.ofUInt128With
def «p_X86Float_X87_Ext_ofUInt64» := @X86Float.X87.Ext.ofUInt64
def «p_X86Float_X87_Ext_sign» := @X86Float.X87.Ext.sign
def «p_X86Float_X87_Ext_sqrt» := @X86Float.X87.Ext.sqrt
def «p_X86Float_X87_Ext_sqrtWith» := @X86Float.X87.Ext.sqrtWith
def «p_X86Float_X87_Ext_sub» := @X86Float.X87.Ext.sub
def «p_X86Float_X87_Ext_subWith» := @X86Float.X87.Ext.subWith
def «p_X86Float_X87_Ext_toBits» := @X86Float.X87.Ext.toBits
def «p_X86Float_X87_Ext_toF32» := @X86Float.X87.Ext.toF32
def «p_X86Float_X87_Ext_toF32With» := @X86Float.X87.Ext.toF32With
def «p_X86Float_X87_Ext_toF64» := @X86Float.X87.Ext.toF64
def «p_X86Float_X87_Ext_toF64With» := @X86Float.X87.Ext.toF64With
def «p_X86Float_X87_Ext_toInt128?» := @X86Float.X87.Ext.toInt128?
def «p_X86Float_X87_Ext_toInt16?» := @X86Float.X87.Ext.toInt16?
def «p_X86Float_X87_Ext_toInt32?» := @X86Float.X87.Ext.toInt32?
def «p_X86Float_X87_Ext_toInt64?» := @X86Float.X87.Ext.toInt64?
def «p_X86Float_X87_Ext_toUInt128?» := @X86Float.X87.Ext.toUInt128?
def «p_X86Float_X87_Ext_toUInt16?» := @X86Float.X87.Ext.toUInt16?
def «p_X86Float_X87_Ext_toUInt32?» := @X86Float.X87.Ext.toUInt32?
def «p_X86Float_X87_Ext_toUInt64?» := @X86Float.X87.Ext.toUInt64?
def «p_X86Float_X87_instDecidableEqExt» := @X86Float.X87.instDecidableEqExt
def «p_X86Float_X87_instDecidableEqExt_decEq» := @X86Float.X87.instDecidableEqExt.decEq

end HardwareFloatTest.X87ProbeCsimp
