import OMAReductions.R_oeis_a306431_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a306431_R1_H1_R1.H1 := by
  intro x _ _ h
  subst h
  unfold OMA.S_oeis_a306431.G
  first
    | decide +kernel
    | norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
