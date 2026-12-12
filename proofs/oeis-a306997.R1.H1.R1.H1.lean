import OMAReductions.R_oeis_a306997_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a306997_R1_H1_R1.H1 := by
  intro p _ _ _ h
  subst h
  unfold OMA.S_oeis_a306997.countPrimes
  apply Finset.card_pos.mpr
  exact ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num⟩⟩
