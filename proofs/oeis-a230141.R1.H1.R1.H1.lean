import OMAReductions.R_oeis_a230141_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a230141_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [OMA.S_oeis_a230141.InA230138]
