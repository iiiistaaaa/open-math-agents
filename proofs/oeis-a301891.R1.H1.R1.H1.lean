import OMAReductions.R_oeis_a301891_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a301891_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨1, 1, 0, 0, 1, by norm_num, by norm_num⟩
