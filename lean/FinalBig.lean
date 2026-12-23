import Cert9
import Cert10
import Cert11
import Cert12
import Transfer

/-!
# Main theorems: the exact minimum for sides 9 to 12

`IsLeast {k | IsCut n k} m` says that a cutting into `m` cubes exists and every cutting has at least `m` cubes.
The small cubes may be rotated and placed at any real position (see `Defs.lean`).
-/

namespace CubeCut

/-- A cutting for side 9: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut9 : List Tile :=
  [⟨2,0,0,7⟩, ⟨3,0,3,6⟩, ⟨3,0,6,0⟩, ⟨3,0,6,3⟩, ⟨3,0,6,6⟩, ⟨3,3,0,6⟩, ⟨3,3,3,6⟩, ⟨3,3,6,0⟩,
   ⟨3,3,6,3⟩, ⟨3,3,6,6⟩, ⟨3,6,0,0⟩, ⟨3,6,0,3⟩, ⟨3,6,0,6⟩, ⟨3,6,3,0⟩, ⟨3,6,3,3⟩, ⟨3,6,3,6⟩,
   ⟨3,6,6,0⟩, ⟨3,6,6,3⟩, ⟨3,6,6,6⟩, ⟨6,0,0,0⟩]

/-- The minimum number of cubes for side 9 is 39. -/
theorem a9 : IsLeast {k | IsCut 9 k} 39 :=
  isLeast_of_claim (P := cut9) (by norm_num) (by norm_num) claim9_60 (by decide +kernel)

/-- A cutting for side 10: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut10 : List Tile :=
  [⟨2,5,5,3⟩, ⟨2,5,8,0⟩, ⟨2,6,8,3⟩, ⟨2,8,6,0⟩, ⟨2,8,6,2⟩, ⟨2,8,8,0⟩, ⟨2,8,8,3⟩, ⟨3,5,5,0⟩,
   ⟨5,0,0,0⟩, ⟨5,0,0,5⟩, ⟨5,0,5,0⟩, ⟨5,0,5,5⟩, ⟨5,5,0,0⟩, ⟨5,5,0,5⟩, ⟨5,5,5,5⟩]

/-- The minimum number of cubes for side 10 is 57. -/
theorem a10 : IsLeast {k | IsCut 10 k} 57 :=
  isLeast_of_claim (P := cut10) (by norm_num) (by norm_num) claim10_86 (by decide +kernel)

/-- A cutting for side 11: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut11 : List Tile :=
  [⟨2,0,0,9⟩, ⟨2,0,2,9⟩, ⟨2,0,4,9⟩, ⟨2,0,6,5⟩, ⟨2,0,6,7⟩, ⟨2,0,6,9⟩, ⟨2,2,0,9⟩, ⟨2,2,2,9⟩,
   ⟨2,2,4,9⟩, ⟨2,2,6,5⟩, ⟨2,2,6,7⟩, ⟨2,2,6,9⟩, ⟨2,3,0,0⟩, ⟨2,3,0,2⟩, ⟨2,3,0,4⟩, ⟨2,3,2,0⟩,
   ⟨2,3,2,2⟩, ⟨2,3,2,4⟩, ⟨2,3,4,0⟩, ⟨2,3,4,2⟩, ⟨2,3,4,4⟩, ⟨2,4,0,9⟩, ⟨2,4,2,9⟩, ⟨2,4,4,9⟩,
   ⟨2,4,6,5⟩, ⟨2,4,6,7⟩, ⟨2,4,6,9⟩, ⟨2,5,3,0⟩, ⟨2,5,3,2⟩, ⟨2,5,3,4⟩, ⟨2,5,5,0⟩, ⟨2,5,7,0⟩,
   ⟨2,5,9,0⟩, ⟨2,7,3,0⟩, ⟨2,7,3,2⟩, ⟨2,7,3,4⟩, ⟨2,7,5,0⟩, ⟨2,7,7,0⟩, ⟨2,7,9,0⟩, ⟨2,9,3,0⟩,
   ⟨2,9,3,2⟩, ⟨2,9,3,4⟩, ⟨2,9,5,0⟩, ⟨2,9,5,5⟩, ⟨2,9,5,7⟩, ⟨2,9,5,9⟩, ⟨2,9,7,0⟩, ⟨2,9,7,5⟩,
   ⟨2,9,7,7⟩, ⟨2,9,7,9⟩, ⟨2,9,9,0⟩, ⟨2,9,9,5⟩, ⟨2,9,9,7⟩, ⟨2,9,9,9⟩, ⟨3,0,0,0⟩, ⟨3,0,0,3⟩,
   ⟨3,0,0,6⟩, ⟨3,0,3,0⟩, ⟨3,0,3,3⟩, ⟨3,0,3,6⟩, ⟨3,0,8,5⟩, ⟨3,0,8,8⟩, ⟨3,3,0,6⟩, ⟨3,3,3,6⟩,
   ⟨3,3,8,5⟩, ⟨3,3,8,8⟩, ⟨3,5,0,0⟩, ⟨3,5,0,3⟩, ⟨3,5,5,2⟩, ⟨3,5,8,2⟩, ⟨3,6,5,5⟩, ⟨3,6,5,8⟩,
   ⟨3,6,8,5⟩, ⟨3,6,8,8⟩, ⟨3,8,0,0⟩, ⟨3,8,0,3⟩, ⟨3,8,5,2⟩, ⟨3,8,8,2⟩, ⟨5,0,6,0⟩, ⟨5,6,0,6⟩]

/-- The minimum number of cubes for side 11 is 81. -/
theorem a11 : IsLeast {k | IsCut 11 k} 81 :=
  isLeast_of_claim (P := cut11) (by norm_num) (by norm_num) claim11_34 (by decide +kernel)

/-- A cutting for side 12: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut12 : List Tile :=
  [⟨2,6,0,6⟩, ⟨2,6,0,8⟩, ⟨2,6,0,10⟩, ⟨2,6,8,6⟩, ⟨2,6,10,6⟩, ⟨2,8,0,6⟩, ⟨2,8,0,8⟩, ⟨2,8,0,10⟩,
   ⟨2,8,8,6⟩, ⟨2,8,10,6⟩, ⟨2,10,0,6⟩, ⟨2,10,0,8⟩, ⟨2,10,0,10⟩, ⟨2,10,8,6⟩, ⟨2,10,8,8⟩, ⟨2,10,8,10⟩,
   ⟨2,10,10,6⟩, ⟨2,10,10,8⟩, ⟨2,10,10,10⟩, ⟨3,0,0,6⟩, ⟨3,0,0,9⟩, ⟨3,0,3,6⟩, ⟨3,0,3,9⟩, ⟨3,3,0,6⟩,
   ⟨3,3,0,9⟩, ⟨3,3,3,6⟩, ⟨3,3,3,9⟩, ⟨4,6,8,8⟩, ⟨6,0,0,0⟩, ⟨6,0,6,0⟩, ⟨6,0,6,6⟩, ⟨6,6,0,0⟩,
   ⟨6,6,2,6⟩, ⟨6,6,6,0⟩]

/-- The minimum number of cubes for side 12 is 34. -/
theorem a12 : IsLeast {k | IsCut 12 k} 34 :=
  isLeast_of_claim (P := cut12) (by norm_num) (by norm_num) claim12_146 (by decide +kernel)

end CubeCut
