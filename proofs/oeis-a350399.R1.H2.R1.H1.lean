import OMAReductions.R_oeis_a350399_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a350399_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  unfold OMA.S_oeis_a350399.a
  apply Finset.card_pos.mpr
  refine ⟨281, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  have h1 : Nat.Prime 281 := by norm_num
  have h2 : Nat.Prime 43721 := by norm_num
  have h3 : Nat.Prime 9043 := by norm_num
  exact ⟨⟨by norm_num, by norm_num⟩, h1, h2, h3⟩
