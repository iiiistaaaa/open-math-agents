import OMAReductions.R_oeis_a223733_R1_H1_R1

theorem OMA.a223733_aux_1885 : ∀ x ∈ Finset.range 26, ∀ y ∈ Finset.range 31, ∀ z ∈ Finset.range 44,
    x ^ 2 + y ^ 2 + z ^ 2 = 1885 → 0 < x → x ≤ y → y ≤ z → Nat.gcd x (Nat.gcd y z) = 1 →
    (x = 16 ∧ y = 27 ∧ z = 30) ∨ (x = 12 ∧ y = 29 ∧ z = 30) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a223733_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a223733_R1_H1_R1.H1 OMA.S_oeis_a223733.IsTerm
  refine ⟨by norm_num, ?_⟩
  have h : OMA.S_oeis_a223733.reps 1885 = {((16 : ℕ), (27 : ℕ), (30 : ℕ)), (12, 29, 30)} := by
    ext ⟨x, y, z⟩
    simp only [OMA.S_oeis_a223733.reps, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hxy, hyz, hs, hg⟩
      have hz : z < 44 := by
        by_contra hc
        have hc' : 44 ≤ z := by omega
        nlinarith [Nat.mul_le_mul hc' hc']
      have hy : y < 31 := by
        by_contra hc
        have hc' : 31 ≤ y := by omega
        nlinarith [Nat.mul_le_mul hc' hc', Nat.mul_le_mul hyz hyz]
      have hx' : x < 26 := by
        by_contra hc
        have hc' : 26 ≤ x := by omega
        nlinarith [Nat.mul_le_mul hc' hc', Nat.mul_le_mul hxy hxy, Nat.mul_le_mul hyz hyz]
      exact OMA.a223733_aux_1885 x (Finset.mem_range.2 hx') y (Finset.mem_range.2 hy) z
        (Finset.mem_range.2 hz) hs hx hxy hyz hg
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide +kernel
  rw [h]
  exact Set.encard_pair (by decide)
