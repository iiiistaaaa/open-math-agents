import OMAReductions.R_oeis_a250204_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a250204_R1_H1_R1.H1 := by
  intro n _ _ _ _ hn
  subst hn
  exact ⟨1, by norm_num⟩
