import OMAReductions.R_oeis_a085053_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a085053_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨1, le_refl _, le_refl _, by norm_num⟩
