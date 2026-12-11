import OMAReductions.R_oeis_a201560_R1_H1_R1

theorem OMA_a201560_aux_sum (p e : ℕ) : ∀ k : ℕ,
    (∑ m ∈ Finset.range (p * k), ((m : ZMod p)) ^ e)
      = (k : ZMod p) * ∑ x ∈ Finset.range p, ((x : ZMod p)) ^ e := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h : ∀ x : ℕ, ((p * k + x : ℕ) : ZMod p) = (x : ZMod p) := by
      intro x
      push_cast
      simp [ZMod.natCast_self]
    simp only [h]
    push_cast
    ring

theorem OMA_a201560_key (n : ℕ) (hn : 1 < n) (hns : ¬ Squarefree n) :
    OMA.S_oeis_a201560.a n ≠ 0 := by
  intro ha
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, j, hj⟩ := hns
  haveI := Fact.mk hp
  unfold OMA.S_oeis_a201560.a at ha
  have hpn : p ∣ n := ⟨p * j, by rw [hj, Nat.mul_assoc]⟩
  have hdvd : p ∣ (∑ m ∈ Finset.Ico 1 n, m ^ (n - 1) + 1) :=
    dvd_trans hpn (Nat.dvd_of_mod_eq_zero ha)
  have hc := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
  push_cast at hc
  have he : n - 1 ≠ 0 := by omega
  have h1 : (∑ m ∈ Finset.range n, ((m : ZMod p)) ^ (n - 1))
      = ∑ m ∈ Finset.Ico 1 n, ((m : ZMod p)) ^ (n - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [zero_pow he]
  have h2 : (∑ m ∈ Finset.range n, ((m : ZMod p)) ^ (n - 1)) = 0 := by
    have hn' : n = p * (p * j) := by rw [hj, Nat.mul_assoc]
    rw [hn', OMA_a201560_aux_sum]
    push_cast
    simp [ZMod.natCast_self]
  rw [← h1, h2] at hc
  simp at hc

theorem OMA.solution : OMA.R_oeis_a201560_R1_H1_R1.H2 := by
  intro n hn hns _
  exact OMA_a201560_key n hn hns
