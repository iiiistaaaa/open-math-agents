import OMAReductions.R_oeis_a159700_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a159700_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  unfold OMA.S_oeis_a159700.a
  apply Finset.card_pos.mpr
  refine ⟨11, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr (by norm_num), ?_, ?_, by norm_num⟩
  · unfold OMA.S_oeis_a159700.IsTwinPrime
    exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · show OMA.S_oeis_a159700.IsTwinPrime 19991
    unfold OMA.S_oeis_a159700.IsTwinPrime
    exact ⟨by norm_num, Or.inr (by norm_num)⟩
