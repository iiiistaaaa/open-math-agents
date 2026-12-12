import OMAReductions.R_oeis_a317058_R1_H1_R1

theorem OMA_a317058_aux (p n q : ℕ) :
    ∑ i ∈ Finset.range (p * q), ((i : ℕ) : ZMod p) ^ n
      = (q : ZMod p) * ∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) ^ n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p * (q + 1) = p * q + p by ring, Finset.sum_range_add, ih]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, zero_add]
    ring

theorem OMA.solution : OMA.R_oeis_a317058_R1_H1_R1.H2 := by
  intro n hn hns _ hmod
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, c, hc⟩ := hns
  haveI := Fact.mk hp
  have hs : ∑ i ∈ Finset.Icc 1 n, i ^ n = ∑ i ∈ Finset.range (p * (p * c)), i ^ n := by
    rw [← mul_assoc, ← hc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      zero_pow (by omega), zero_add]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hd : p ∣ n + 1 := ⟨p * c, by rw [hc]; ring⟩
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.of_dvd hd hmod)
  rw [hs] at h1
  push_cast at h1
  rw [OMA_a317058_aux] at h1
  push_cast at h1
  simp only [ZMod.natCast_self, zero_mul] at h1
  have h2 : ((n + 1 : ℕ) : ZMod p) = 0 := by
    rw [hc]; push_cast; simp [ZMod.natCast_self]
  push_cast at h2
  have h3 : (1 : ZMod p) = 0 := by linear_combination h2 + h1
  exact one_ne_zero h3
