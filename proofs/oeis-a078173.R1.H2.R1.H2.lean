import OMAReductions.R_oeis_a078173_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a078173_R1_H2_R1.H2 := by
  intro n hn hn1
  constructor
  · show ∃ r t, OMA.S_oeis_a078173.Sol n r (2*n) t
    refine ⟨1, 2*n+1, ?_⟩
    unfold OMA.S_oeis_a078173.Sol
    refine ⟨by norm_num, by omega, by omega, by ring⟩
  · intro s hs
    simp only [Set.mem_setOf_eq, OMA.S_oeis_a078173.Sol] at hs
    obtain ⟨r, t, hr, hrs, hst, h⟩ := hs
    by_contra hc
    push_neg at hc
    have hs1 : 2*n+1 ≤ s := by omega
    have ht1 : 2*n+1 ≤ t := by omega
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · have hr1 : r = 1 := by omega
      subst hr1
      nlinarith [Nat.mul_le_mul hs1 ht1, hs1, ht1]
    · have h1 : 2*(s*t) ≤ r*(s*t) := Nat.mul_le_mul_right _ h2
      have h3 : (2*n+1)*t ≤ s*t := Nat.mul_le_mul_right _ hs1
      have h4 : n*r ≤ n*t := Nat.mul_le_mul_left _ (by omega)
      have h5 : n*s ≤ n*t := Nat.mul_le_mul_left _ hst
      have ht0 : 0 < t := by omega
      nlinarith
