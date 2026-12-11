import OMAReductions.R_oeis_a400802_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a400802_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hempty : {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ 2 - 2 ∧ OMA.S_oeis_a400802.IsAPN 2 d ∧ ∀ k : ℕ, d ≤ d * 2 ^ k % (2 ^ 2 - 1)} = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, hapn, hmin⟩
    have h2' : d ≤ 2 := by norm_num at h2; omega
    have hd : d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl
    · have h := hapn 1
      have hset : {x : GaloisField 2 2 | (x + 1) ^ 1 + x ^ 1 = 1} = Set.univ := by
        ext x
        simp only [pow_one, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        have htwo : (2 : GaloisField 2 2) = 0 := by
          have := CharP.cast_eq_zero (GaloisField 2 2) 2
          simpa using this
        linear_combination x * htwo
      rw [hset, Set.ncard_univ] at h
      have hc : Nat.card (GaloisField 2 2) = 4 := by
        first
          | (simp only [Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num : (2:ℕ) ≠ 0)] <;> norm_num)
          | (simp only [GaloisField.card 2 2 (by norm_num : (2:ℕ) ≠ 0)] <;> norm_num)
          | (rw [GaloisField.card 2 2 (by norm_num)] <;> norm_num)
      omega
    · have := hmin 1
      norm_num at this
  unfold OMA.S_oeis_a400802.a
  rw [hempty]
  simp
