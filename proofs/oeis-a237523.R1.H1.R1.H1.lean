import OMAReductions.R_oeis_a237523_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a237523_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  unfold OMA.S_oeis_a237523.a
  apply Finset.card_pos.mpr
  refine ⟨3, ?_⟩
  have h15 : Nat.totient 15 = 8 := by
    have e : (15:ℕ) = 3 * 5 := by norm_num
    rw [e, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  show IsSquare (Nat.totient 15 + 1)
  rw [h15]
  exact ⟨3, rfl⟩
