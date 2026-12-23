import Cert2
import Cert3
import Cert4
import Cert5
import Cert6
import Cert7
import Cert8
import Transfer

/-!
# Main theorems: the exact minimum for sides 2 to 8

`IsLeast {k | IsCut n k} m` says that a cutting into `m` cubes exists and every cutting has at least `m` cubes.
The small cubes may be rotated and placed at any real position (see `Defs.lean`).
-/

namespace CubeCut

/-- A cutting for side 2: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut2 : List Tile :=
  []

/-- The minimum number of cubes for side 2 is 8. -/
theorem a2 : IsLeast {k | IsCut 2 k} 8 :=
  isLeast_of_claim (P := cut2) (by norm_num) (by norm_num) claim2_0 (by decide +kernel)

/-- A cutting for side 3: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut3 : List Tile :=
  [⟨2,1,1,1⟩]

/-- The minimum number of cubes for side 3 is 20. -/
theorem a3 : IsLeast {k | IsCut 3 k} 20 :=
  isLeast_of_claim (P := cut3) (by norm_num) (by norm_num) claim3_0 (by decide +kernel)

/-- A cutting for side 4: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut4 : List Tile :=
  [⟨2,0,0,0⟩, ⟨2,0,0,2⟩, ⟨2,0,2,0⟩, ⟨2,0,2,2⟩, ⟨2,2,0,2⟩, ⟨2,2,2,0⟩, ⟨2,2,2,2⟩]

/-- The minimum number of cubes for side 4 is 15. -/
theorem a4 : IsLeast {k | IsCut 4 k} 15 :=
  isLeast_of_claim (P := cut4) (by norm_num) (by norm_num) claim4_0 (by decide +kernel)

/-- A cutting for side 5: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut5 : List Tile :=
  [⟨2,0,0,3⟩, ⟨2,0,3,0⟩, ⟨2,0,3,3⟩, ⟨2,3,0,0⟩, ⟨2,3,0,3⟩, ⟨2,3,3,0⟩, ⟨2,3,3,3⟩, ⟨3,0,0,0⟩]

/-- The minimum number of cubes for side 5 is 50. -/
theorem a5 : IsLeast {k | IsCut 5 k} 50 :=
  isLeast_of_claim (P := cut5) (by norm_num) (by norm_num) claim5_0 (by decide +kernel)

/-- A cutting for side 6: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut6 : List Tile :=
  [⟨2,0,0,0⟩, ⟨3,0,0,3⟩, ⟨3,0,3,0⟩, ⟨3,0,3,3⟩, ⟨3,3,0,0⟩, ⟨3,3,0,3⟩, ⟨3,3,3,0⟩, ⟨3,3,3,3⟩]

/-- The minimum number of cubes for side 6 is 27. -/
theorem a6 : IsLeast {k | IsCut 6 k} 27 :=
  isLeast_of_claim (P := cut6) (by norm_num) (by norm_num) claim6_11 (by decide +kernel)

/-- A cutting for side 7: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut7 : List Tile :=
  [⟨2,0,0,5⟩, ⟨2,0,2,5⟩, ⟨2,3,3,5⟩, ⟨2,3,5,0⟩, ⟨2,3,5,5⟩, ⟨2,5,0,3⟩, ⟨2,5,0,5⟩, ⟨2,5,2,3⟩,
   ⟨2,5,2,5⟩, ⟨2,5,3,0⟩, ⟨2,5,5,0⟩, ⟨2,5,5,5⟩, ⟨3,0,4,0⟩, ⟨3,0,4,4⟩, ⟨3,2,0,4⟩, ⟨3,4,0,0⟩,
   ⟨3,4,4,2⟩, ⟨4,0,0,0⟩]

/-- The minimum number of cubes for side 7 is 66. -/
theorem a7 : IsLeast {k | IsCut 7 k} 66 :=
  isLeast_of_claim (P := cut7) (by norm_num) (by norm_num) claim7_13 (by decide +kernel)

/-- A cutting for side 8: the cubes of side ≥ 2 as (side, x, y, z). All other cells are unit cubes. -/
def cut8 : List Tile :=
  [⟨2,0,0,0⟩, ⟨2,0,2,0⟩, ⟨2,0,2,2⟩, ⟨2,2,0,0⟩, ⟨2,2,0,2⟩, ⟨2,2,2,0⟩, ⟨2,2,2,2⟩, ⟨4,0,0,4⟩,
   ⟨4,0,4,0⟩, ⟨4,0,4,4⟩, ⟨4,4,0,0⟩, ⟨4,4,0,4⟩, ⟨4,4,4,0⟩, ⟨4,4,4,4⟩]

/-- The minimum number of cubes for side 8 is 22. -/
theorem a8 : IsLeast {k | IsCut 8 k} 22 :=
  isLeast_of_claim (P := cut8) (by norm_num) (by norm_num) claim8_40 (by decide +kernel)

end CubeCut
