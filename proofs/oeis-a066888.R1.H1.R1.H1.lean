import OMAReductions.R_oeis_a066888_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a066888_R1_H1_R1.H1 := by
  intro n _ h _
  subst h
  unfold OMA.S_oeis_a066888.a OMA.S_oeis_a066888.T
  apply Finset.card_pos.mpr
  exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩, Nat.prime_two⟩⟩
