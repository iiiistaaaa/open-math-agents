import OMAReductions.R_oeis_a230037_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a230037_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨1, 1, 1, ?_⟩
  norm_num
