import OMAReductions.R_oeis_a282290_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a282290_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  unfold OMA.S_oeis_a282290.a
  apply Finset.card_pos.mpr
  refine ⟨4, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by norm_num, ⟨⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num, ?_⟩
  show Squarefree 5
  exact Nat.prime_five.prime.squarefree
