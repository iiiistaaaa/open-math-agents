import OMAReductions.R_oeis_a218867_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a218867_R1_H1_R1.H1 := by
  intro n _ _ _ hn
  subst hn
  refine ⟨48413, 397, ?_⟩
  unfold OMA.S_oeis_a218867.Counted
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
