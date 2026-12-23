import FinalBig

/-! The axioms used by the main theorems for sides 9 to 12 (only propext, Classical.choice and Quot.sound). -/

open CubeCut

example : IsLeast {k | IsCut 10 k} 57 := a10
example : IsLeast {k | IsCut 11 k} 81 := a11

#print axioms a9
#print axioms a10
#print axioms a11
#print axioms a12
