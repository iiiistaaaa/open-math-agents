import OMAReductions.R_oeis_a099154_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a099154_R1_H1_R1.H1 := by
  intro k _ hk
  subst hk
  unfold OMA.S_oeis_a099154.twinPrimesInSquareInterval
  show 0 < _
  apply Finset.card_pos.mpr
  refine ⟨15269, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
