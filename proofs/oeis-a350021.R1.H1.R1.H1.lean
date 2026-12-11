import OMAReductions.R_oeis_a350021_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a350021_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  exact ⟨0, 1, 0, 0, 0, by norm_num, by norm_num⟩
