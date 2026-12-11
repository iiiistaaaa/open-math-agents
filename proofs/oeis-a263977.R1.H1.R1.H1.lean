import OMAReductions.R_oeis_a263977_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a263977_R1_H1_R1.H1 := by
  intro k _ _ _ hk
  subst hk
  exact ⟨5, by norm_num, by norm_num⟩
