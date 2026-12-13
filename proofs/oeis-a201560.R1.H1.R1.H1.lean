import OMAReductions.R_oeis_a201560_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a201560_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a201560_R1_H1_R1.H1
  intro n _ _ h
  subst h
  first
    | decide +kernel
    | simp [OMA.S_oeis_a201560.a, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
    | norm_num [OMA.S_oeis_a201560.a, Finset.sum_Ico_succ_top]
