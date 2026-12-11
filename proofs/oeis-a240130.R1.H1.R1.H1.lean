import OMAReductions.R_oeis_a240130_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a240130_R1_H1_R1.H1 := by
  intro p _ _ hp2
  subst hp2
  exact ⟨1, by norm_num⟩
