import OMAReductions.R_oeis_a306995_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a306995_R1_H2_R1.H1 := by
  intro p _ _ hp
  subst hp
  unfold OMA.S_oeis_a306995.countPrimes
  apply Finset.card_pos.mpr
  refine ⟨5, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by norm_num, by norm_num, by norm_num⟩
