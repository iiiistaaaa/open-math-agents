import OMAReductions.R_oeis_a109904_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a109904_R1_H2_R1.H1 := by
  intro m _ _ h
  subst h
  exact ⟨2, by norm_num, by norm_num, by norm_num⟩
