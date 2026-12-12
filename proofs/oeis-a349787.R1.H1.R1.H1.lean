import OMAReductions.R_oeis_a349787_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a349787_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  exact ⟨0, 0, 0, 0, 2, le_refl _, le_refl _, Or.inl rfl, by norm_num⟩
