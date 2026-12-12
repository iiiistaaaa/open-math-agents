import OMAReductions.R_oeis_a306996_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a306996_R1_H1_R1.H1 := by
  intro p _ _ _ h
  subst h
  unfold OMA.S_oeis_a306996.countPrimes
  first
    | (apply Finset.card_pos.mpr
       exact ⟨3, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩)
    | decide +kernel
