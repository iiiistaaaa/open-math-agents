import OMAReductions.R_oeis_a398551_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a398551_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a398551_R1_H2_R1.H1
  intro n _ _ h
  subst h
  refine ⟨23, 607, ?_, ?_, by norm_num⟩
  · unfold OMA.S_oeis_a398551.IsIsolated
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · unfold OMA.S_oeis_a398551.IsIsolated
    refine ⟨by norm_num, by norm_num, by norm_num⟩
