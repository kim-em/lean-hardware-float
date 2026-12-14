-- Fixture for the host-float scan of scripts/audit.sh (not compiled): every
-- line that is not a comment or an `open` must be reported.
#eval Float.Model.UnpackedFloat.add
def r := Float.Model.UnpackedFloat.round
#eval (open Float.Model in UnpackedFloat.add)
example : Float.Model.UnpackedFloat.pack = Float.Model.UnpackedFloat.mul := rfl
def h (x : Float) : Float := x
#eval Float.ofBits 0
def m := Float.Model.roundToFormat
open Float.Model
#eval UnpackedFloat.add
