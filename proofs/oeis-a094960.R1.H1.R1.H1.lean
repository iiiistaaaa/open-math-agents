import OMAReductions.R_oeis_a094960_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a094960_R1_H1_R1.H1 := by
  intro k _ _ hk
  subst hk
  exact ⟨3, by norm_num, le_refl _, by norm_num⟩
