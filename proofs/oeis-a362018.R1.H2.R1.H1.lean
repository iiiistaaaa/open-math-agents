import OMAReductions.R_oeis_a362018_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a362018_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  unfold OMA.S_oeis_a362018.IsTerm
  rw [not_not]
  first
    | (rw [show Nat.digits 10 (328 ^ 2) = [4, 8, 5, 7, 0, 1] by norm_num]
       conv => arg 2; norm_num
       decide +kernel)
    | decide +kernel
    | (norm_num [Nat.digits_def']; decide +kernel)
