import OMAReductions.R_oeis_a254688_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a254688_R1_H1_R1.H1 := by
  intro n _ hn _ _
  subst hn
  exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
