import OMAReductions.R_oeis_a186254_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a186254_R1_H2_R1.H1
  intro n _ _ h
  subst h
  show Nat.Prime 3
  norm_num
