import OMAReductions.R_oeis_a299794_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a299794_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hset : {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a299794.P 1 t.1 t.2.1 t.2.2.1 t.2.2.2} = {(1,0,0,0)} := by
    ext ⟨x, y, z, w⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, OMA.S_oeis_a299794.P]
    constructor
    · rintro ⟨h, hyx, hzw, _, k, hk⟩
      have h' : x * x + y * y + z * z + w * w = 1 := by nlinarith
      have hx : x ≤ 1 := by nlinarith
      have hy : y ≤ 1 := by nlinarith
      have hz : z ≤ 1 := by nlinarith
      have hw : w ≤ 1 := by nlinarith
      have hp : 0 < 4 ^ k := by positivity
      clear h
      interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by norm_num, by norm_num, le_refl _, Or.inl ⟨0, rfl⟩, 0, rfl⟩
  unfold OMA.S_oeis_a299794.a
  rw [hset, Set.ncard_singleton]
  norm_num
