import OMAReductions.R_oeis_a223734_R1_H1_R1

theorem OMA.a223734_key :
    ((List.range 37).all fun x => (List.range 46).all fun y => (List.range 64).all fun z =>
      decide ((x ^ 2 + y ^ 2 + z ^ 2 = 4075 ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
          Nat.gcd x (Nat.gcd y z) = 1) →
        ((x = 31 ∧ y = 33 ∧ z = 45) ∨ (x = 23 ∧ y = 39 ∧ z = 45) ∨ (x = 5 ∧ y = 9 ∧ z = 63)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a223734_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a223734_R1_H1_R1.H1 OMA.S_oeis_a223734.IsTerm
  refine ⟨by norm_num, ?_⟩
  have hset : OMA.S_oeis_a223734.reps 4075 =
      ((({(31,33,45),(23,39,45),(5,9,63)} : Finset (ℕ × ℕ × ℕ))) : Set (ℕ × ℕ × ℕ)) := by
    ext ⟨x, y, z⟩
    simp only [OMA.S_oeis_a223734.reps, Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hxy, hyz, hs, hg⟩
      have h1 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
      have h2 : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hyz 2
      have hz : z < 64 := by nlinarith
      have hy : y < 46 := by nlinarith
      have hx' : x < 37 := by nlinarith
      have k1 := List.all_eq_true.mp OMA.a223734_key x (List.mem_range.mpr hx')
      have k2 := List.all_eq_true.mp k1 y (List.mem_range.mpr hy)
      have k3 := List.all_eq_true.mp k2 z (List.mem_range.mpr hz)
      exact of_decide_eq_true k3 ⟨hs, hx, hxy, hyz, hg⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide +kernel
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  have hc : (({(31,33,45),(23,39,45),(5,9,63)} : Finset (ℕ × ℕ × ℕ))).card = 3 := by decide
  rw [hc]
  first | rfl | norm_num | simp
