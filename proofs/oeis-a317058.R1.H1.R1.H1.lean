import OMAReductions.R_oeis_a317058_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a317058_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  unfold Nat.ModEq
  decide +kernel
