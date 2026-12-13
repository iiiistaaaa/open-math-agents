import OMAReductions.R_oeis_a223732_R1_H1_R1

theorem OMA.aux793 : ∀ x y z : ℕ, x < 17 → y < 21 → z < 29 → 0 < x →
    x ^ 2 + y ^ 2 + z ^ 2 = 793 → x ≤ y → y ≤ z → x = 6 ∧ y = 9 ∧ z = 26 := by
  have h : ((List.range 17).all fun x => (List.range 21).all fun y => (List.range 29).all fun z =>
      (!(decide (0 < x) && decide (x ^ 2 + y ^ 2 + z ^ 2 = 793) && decide (x ≤ y) && decide (y ≤ z)))
        || (decide (x = 6) && decide (y = 9) && decide (z = 26))) = true := by
    decide +kernel
  intro x y z hx hy hz h0 hs hxy hyz
  simp only [List.all_eq_true, List.mem_range] at h
  have := h x hx y hy z hz
  simp [h0, hs, hxy, hyz] at this
  tauto

theorem OMA.solution : OMA.R_oeis_a223732_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a223732_R1_H1_R1.H1 OMA.S_oeis_a223732.IsTerm
  refine ⟨by norm_num, ?_⟩
  have key : OMA.S_oeis_a223732.reps 793 = {(6, 9, 26)} := by
    ext ⟨x, y, z⟩
    simp only [OMA.S_oeis_a223732.reps, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hxy, hyz, hs, -⟩
      have h1 := Nat.mul_le_mul hxy hxy
      have h2 := Nat.mul_le_mul hyz hyz
      have hz : z < 29 := by nlinarith
      have hy : y < 21 := by nlinarith
      have hx' : x < 17 := by nlinarith
      exact OMA.aux793 x y z hx' hy hz hx hs hxy hyz
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [key, Set.encard_singleton]
