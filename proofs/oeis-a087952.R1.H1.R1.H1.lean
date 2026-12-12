import OMAReductions.R_oeis_a087952_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a087952_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> norm_num
