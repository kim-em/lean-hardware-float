/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Literal.Print

/-!
# Compiled callers of the x87 entry points under `import X86Float.X87.Literal.Print`

A downstream `module` that imports only `X86Float.X87.Literal.Print` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake -d tests env lean --run tests/HardwareFloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

-- the probes of instances are plain definitions of class type
set_option warn.classDefReducibility false

namespace HardwareFloatTest.X87ProbePrint

def «p_X86Float_X87_Ext_instHashable» := @X86Float.X87.Ext.instHashable
def «p_X86Float_X87_Ext_instInhabited» := @X86Float.X87.Ext.instInhabited
def «p_X86Float_X87_Ext_instRepr» := @X86Float.X87.Ext.instRepr
def «p_X86Float_X87_Ext_instToString» := @X86Float.X87.Ext.instToString
def «p_X86Float_X87_Ext_lift» := @X86Float.X87.Ext.lift
def «p_X86Float_X87_Ext_ofBits» := @X86Float.X87.Ext.ofBits
def «p_X86Float_X87_Ext_parseHexOutput» := @X86Float.X87.Ext.parseHexOutput
def «p_X86Float_X87_Ext_toBits» := @X86Float.X87.Ext.toBits
def «p_X86Float_X87_Ext_toHexString» := @X86Float.X87.Ext.toHexString
def «p_X86Float_X87_Ext_toValueString» := @X86Float.X87.Ext.toValueString
def «p_X86Float_X87_instDecidableEqExt» := @X86Float.X87.instDecidableEqExt
def «p_X86Float_X87_instDecidableEqExt_decEq» := @X86Float.X87.instDecidableEqExt.decEq

end HardwareFloatTest.X87ProbePrint
