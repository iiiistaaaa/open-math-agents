import OMAReductions.R_oeis_a259788_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a259788_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a259788_R1_H1_R1.H1
  intro n _ _ h
  subst h
  refine ⟨47, by norm_num, by norm_num, ?_⟩
  unfold OMA.S_oeis_a259788.IsSafePrime
  exact ⟨23, by norm_num, by norm_num, by norm_num⟩
