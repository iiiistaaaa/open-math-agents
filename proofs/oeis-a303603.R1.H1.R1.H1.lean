import OMAReductions.R_oeis_a303603_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a303603_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
