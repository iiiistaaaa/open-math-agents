import OMAReductions.R_oeis_a257317_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a257317_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨0, 1, ⟨2, by norm_num, by norm_num, by norm_num⟩, ⟨4, by norm_num, by norm_num, by norm_num⟩, by norm_num, Or.inl ⟨0, rfl⟩, by norm_num⟩
