import OMAReductions.R_oeis_a261625_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a261625_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a261625_R1_H1_R1.H1
  intro n _ _ hn
  subst hn
  exact ⟨2, by norm_num, le_refl _, by norm_num⟩
