import OMAReductions.R_oeis_a306431_R1_H1_R1

theorem OMA_a306431_aux_sum (p e : ℕ) (j : ℕ) :
    (∑ k ∈ Finset.range (p*j), ((k:ZMod p))^e) = (j:ZMod p) * ∑ i ∈ Finset.range p, ((i:ZMod p))^e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h : ∀ i : ℕ, ((p*j + i : ℕ) : ZMod p) = (i : ZMod p) := by
      intro i; push_cast; simp
    simp only [h]
    push_cast; ring

theorem OMA.solution : OMA.R_oeis_a306431_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a306431_R1_H1_R1.H2
  intro x hx hns _ hdvd
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, hpp⟩ := hns
  have hp' : p.Prime := by first | exact hp | exact Nat.prime_iff.mpr hp
  haveI : Fact p.Prime := ⟨hp'⟩
  obtain ⟨c, hc⟩ := hpp
  have hpG : p ∣ OMA.S_oeis_a306431.G x := dvd_trans ⟨p*c, by rw [hc]; ring⟩ hdvd
  have h0 : ((OMA.S_oeis_a306431.G x : ℕ) : ZMod p) = 0 := by
    obtain ⟨t, ht⟩ := hpG
    rw [ht]; push_cast; simp
  have hx' : x = p * (p * c) := by rw [hc]; ring
  have hsum : ∑ k ∈ Finset.range x, ((k:ZMod p))^(x-1) = 0 := by
    have key := OMA_a306431_aux_sum p (x-1) (p*c)
    rw [← hx'] at key
    rw [key]
    push_cast
    simp
  have hsplit : ∑ k ∈ Finset.range x, ((k:ZMod p))^(x-1) = ∑ k ∈ Finset.Ico 1 x, ((k:ZMod p))^(x-1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < x)]
    simp [zero_pow (by omega : x - 1 ≠ 0)]
  have h1 : ((OMA.S_oeis_a306431.G x : ℕ) : ZMod p) = 1 := by
    unfold OMA.S_oeis_a306431.G
    push_cast
    rw [← hsplit, hsum, add_zero]
  rw [h1] at h0
  exact one_ne_zero h0
