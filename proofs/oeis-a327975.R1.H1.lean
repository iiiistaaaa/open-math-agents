import OMAReductions.R_oeis_a327975_R1

open OMA.S_oeis_a327975 in
theorem aux_prime_deriv {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  unfold arithDeriv
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos, hp.factorization_self]

open OMA.S_oeis_a327975 in
theorem aux_lb {n p m : ℕ} (hp : p.Prime) (hn : n = p * m) (hm : 2 ≤ m) :
    m + p ≤ arithDeriv n := by
  have hn0 : n ≠ 0 := by rw [hn]; exact Nat.mul_ne_zero hp.ne_zero (by omega)
  have hpdn : p ∣ n := by rw [hn]; exact dvd_mul_right p m
  have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdn, hn0⟩
  have hdiv : n / p = m := by rw [hn, Nat.mul_div_cancel_left m hp.pos]
  have hk1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpdn
  obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hqdn : q ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right hqm p
  by_cases e : q = p
  · subst e
    have hfp : (n / q) * n.factorization q ≤ arithDeriv n := by
      unfold arithDeriv
      exact Finset.single_le_sum (f := fun r => (n / r) * n.factorization r)
        (fun _ _ => Nat.zero_le _) hpn
    have h2 : q^2 ∣ n := by rw [hn, pow_two]; exact mul_dvd_mul_left q hqm
    have hk2 : 2 ≤ n.factorization q := (hp.pow_dvd_iff_le_factorization hn0).mp h2
    have hple : q ≤ m := Nat.le_of_dvd (by omega) hqm
    rw [hdiv] at hfp
    nlinarith
  · have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqdn, hn0⟩
    have hsum : (n / p) * n.factorization p + (n / q) * n.factorization q ≤ arithDeriv n := by
      unfold arithDeriv
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun r => (n / r) * n.factorization r)
        (Finset.insert_subset_iff.mpr ⟨hpn, Finset.singleton_subset_iff.mpr hqn⟩)
        (fun _ _ _ => Nat.zero_le _)
      simpa only [Finset.sum_pair (Ne.symm e)] using this
    have hkq : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn0).mp hqdn
    have hdq : p ≤ n / q := by
      rw [Nat.le_div_iff_mul_le hqp.pos]
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
      rw [hn]; exact mul_dvd_mul_left p hqm
    rw [hdiv] at hsum
    nlinarith

open OMA.S_oeis_a327975 in
theorem aux_H1 : OMA.R_oeis_a327975_R1.H1 := by
  unfold OMA.R_oeis_a327975_R1.H1
  intro n h
  by_cases hn0 : n = 0
  · subst hn0; simp [arithDeriv] at h
  by_cases hn1 : n = 1
  · subst hn1; simp [arithDeriv] at h
  by_cases hpr : n.Prime
  · rw [aux_prime_deriv hpr] at h; omega
  obtain ⟨m, hn⟩ : ∃ m, n = n.minFac * m :=
    ⟨n / n.minFac, (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm⟩
  have hp := Nat.minFac_prime hn1
  generalize n.minFac = p at hp hn
  have hm : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h' | h'
    · interval_cases m
      · rw [mul_zero] at hn; exact absurd hn hn0
      · rw [mul_one] at hn
        exact absurd (by rw [hn]; exact hp) hpr
    · exact h'
  have lb := aux_lb hp hn hm
  have key : 4 * (p * m) ≤ (m + p) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((m:ℤ) - p)]
  calc 4 * n = 4 * (p * m) := by rw [hn]
    _ ≤ (m + p) ^ 2 := key
    _ ≤ arithDeriv n ^ 2 := Nat.pow_le_pow_left lb 2

theorem OMA.solution : OMA.R_oeis_a327975_R1.H1 := by
  exact aux_H1
