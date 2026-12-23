import Final

/-! The main theorems and the axioms they use (only propext, Classical.choice and Quot.sound). -/

open CubeCut

example : IsLeast {k | IsCut 5 k} 50 := a5
example : IsLeast {k | IsCut 7 k} 66 := a7

#print axioms a2
#print axioms a3
#print axioms a4
#print axioms a5
#print axioms a6
#print axioms a7
#print axioms a8
