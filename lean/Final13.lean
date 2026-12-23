import Cert13
import Transfer

/-!
# Main theorem: the exact minimum for side 13

`IsLeast {k | IsCut n k} m` says that a cutting into `m` cubes exists and every cutting has at least `m` cubes.
The small cubes may be rotated and placed at any real position (see `Defs.lean`).
-/

namespace CubeCut

/-- A cutting for side 13: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut13 : List Tile :=
  [⟨2,0,0,7⟩, ⟨2,0,2,7⟩, ⟨2,0,4,11⟩, ⟨2,0,6,11⟩, ⟨2,0,9,11⟩, ⟨2,0,11,11⟩, ⟨2,2,0,7⟩, ⟨2,2,2,7⟩,
   ⟨2,2,4,11⟩, ⟨2,2,6,11⟩, ⟨2,2,9,11⟩, ⟨2,2,11,11⟩, ⟨2,4,3,11⟩, ⟨2,4,5,11⟩, ⟨2,4,7,11⟩, ⟨2,4,9,11⟩,
   ⟨2,4,11,11⟩, ⟨2,5,7,6⟩, ⟨2,5,9,6⟩, ⟨2,5,11,6⟩, ⟨2,6,3,11⟩, ⟨2,6,5,11⟩, ⟨2,6,7,11⟩, ⟨2,6,9,11⟩,
   ⟨2,6,11,11⟩, ⟨2,7,0,0⟩, ⟨2,7,0,2⟩, ⟨2,7,2,0⟩, ⟨2,7,2,2⟩, ⟨2,7,3,4⟩, ⟨2,7,5,3⟩, ⟨2,7,5,5⟩,
   ⟨2,7,7,6⟩, ⟨2,7,9,6⟩, ⟨2,7,11,6⟩, ⟨2,9,11,0⟩, ⟨2,9,11,2⟩, ⟨2,9,11,4⟩, ⟨2,9,11,6⟩, ⟨2,11,11,0⟩,
   ⟨2,11,11,2⟩, ⟨2,11,11,4⟩, ⟨2,11,11,6⟩, ⟨3,0,7,0⟩, ⟨3,0,7,3⟩, ⟨3,0,10,0⟩, ⟨3,0,10,3⟩, ⟨3,4,0,7⟩,
   ⟨3,4,0,10⟩, ⟨3,5,7,8⟩, ⟨3,5,10,8⟩, ⟨3,7,0,4⟩, ⟨3,7,0,7⟩, ⟨3,7,0,10⟩, ⟨3,7,4,0⟩, ⟨3,10,0,4⟩,
   ⟨3,10,0,7⟩, ⟨3,10,0,10⟩, ⟨3,10,4,0⟩, ⟨4,0,0,9⟩, ⟨4,0,4,7⟩, ⟨4,4,3,7⟩, ⟨4,9,0,0⟩, ⟨4,9,3,4⟩,
   ⟨4,9,7,0⟩, ⟨4,9,7,4⟩, ⟨5,0,8,6⟩, ⟨5,8,3,8⟩, ⟨5,8,8,8⟩, ⟨6,3,7,0⟩, ⟨7,0,0,0⟩]

/-- The minimum number of cubes for side 13 is 110. -/
theorem a13 : IsLeast {k | IsCut 13 k} 110 :=
  isLeast_of_claim (P := cut13) (by norm_num) (by simp) claim13_424 (by decide +kernel)

end CubeCut
