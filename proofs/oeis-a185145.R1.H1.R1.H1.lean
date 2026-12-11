import OMAReductions.R_oeis_a185145_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a185145_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num
