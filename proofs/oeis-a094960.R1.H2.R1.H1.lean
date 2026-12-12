import OMAReductions.R_oeis_a094960_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a094960_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  exact ⟨13, by norm_num, by norm_num, by norm_num⟩
