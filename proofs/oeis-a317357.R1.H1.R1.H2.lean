import OMAReductions.R_oeis_a317357_R1_H1_R1

theorem OMA.aux_icc_a317357 (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i + f 0 = ∑ i ∈ Finset.range (n+1), f i := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num)]
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ← ih]
    ring

theorem OMA.aux_period_a317357 (p n k : ℕ) :
    ((∑ i ∈ Finset.range (p*k), i^n : ℕ) : ZMod p)
      = (k : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p)^n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show p * (k+1) = p*k + p by ring, Finset.sum_range_add, Nat.cast_add, ih]
    push_cast
    try simp only [ZMod.natCast_self, zero_mul, zero_add]
    ring

theorem OMA.solution : OMA.R_oeis_a317357_R1_H1_R1.H2 := by
  intro n hn hns hn3 hmod
  obtain ⟨p, hp, hpd⟩ : ∃ p, p.Prime ∧ p * p ∣ n + 1 := by
    by_contra hc
    push_neg at hc
    exact hns ((Nat.squarefree_iff_prime_squarefree).mpr hc)
  haveI := Fact.mk hp
  obtain ⟨c, hc⟩ := hpd
  have hpdvd : p ∣ n + 1 := ⟨p * c, by rw [hc]; ring⟩
  have h1 := Nat.ModEq.of_dvd hpdvd hmod
  have h2 : ((∑ i ∈ Finset.Icc 1 n, i ^ n : ℕ) : ZMod p) = (n : ZMod p) := by
    first
    | exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    | exact ZMod.natCast_eq_natCast_iff.mpr h1
    | exact (ZMod.eq_iff_modEq_nat p).mpr h1
    | (rw [ZMod.natCast_eq_natCast_iff]; exact h1)
  have hz : (0:ℕ) ^ n = 0 := zero_pow (by omega)
  have hsum := OMA.aux_icc_a317357 (fun i => i ^ n) n
  simp only [hz, add_zero] at hsum
  rw [hsum, hc, show p * p * c = p * (p * c) by ring, OMA.aux_period_a317357] at h2
  have h4 : (n : ZMod p) = 0 := by
    rw [← h2]
    push_cast
    simp [ZMod.natCast_self]
  have h3 : ((n + 1 : ℕ) : ZMod p) = 0 := by
    rw [hc]
    push_cast
    simp [ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_one, h4, zero_add] at h3
  exact one_ne_zero h3
