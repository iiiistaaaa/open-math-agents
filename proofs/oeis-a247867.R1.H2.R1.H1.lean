import OMAReductions.R_oeis_a247867_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a247867_R1_H2_R1.H1 := by
  intro k _ _ _ _ hk
  subst hk
  exact ⟨32531, by norm_num, by norm_num, by norm_num⟩
