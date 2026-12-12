import OMAReductions.R_oeis_a078611_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a078611_R1_H1_R1.H1 := by
  intro p _ _ _ h
  subst h
  exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
