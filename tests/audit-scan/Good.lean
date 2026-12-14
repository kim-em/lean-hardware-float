-- Fixture for the host-float scan of scripts/audit.sh (not compiled): no
-- line may be reported.
def a (f : Float.Model.Format) : Float.Model.UnpackedFloat f.numBits := Float.Model.UnpackedFloat.unpack f 0
theorem b := Float.Model.UnpackedFloat.pack.eq_4
open Float.Model in example := UnpackedFloat.packComponents
def c := Float.Model.UnpackedFloat.Sign.neg
def d := Float.Model.Format.binary64
example := UnpackedFloat.pack
