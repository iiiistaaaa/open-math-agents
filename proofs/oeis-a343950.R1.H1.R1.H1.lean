import OMAReductions.R_oeis_a343950_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a343950_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  exact ⟨2, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1, le_refl _, Or.inl (by norm_num)⟩, ⟨10, by norm_num⟩⟩
