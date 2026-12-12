import OMAReductions.R_oeis_a240713_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a240713_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a240713_R1_H1_R1.H1
  intro n _ _ _ hn
  subst hn
  refine ⟨5, 17, 11, 11, ?_, ?_, Or.inl ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num
