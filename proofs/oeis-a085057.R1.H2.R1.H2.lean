import OMAReductions.R_oeis_a085057_R1_H2_R1

theorem OMA.aux_a085057_key (m P : ℕ) (hm : m ≠ 0) (hP : P ≠ 0) :
    OMA.S_oeis_a085057.sqfreePart (m * P ^ 2) ∣ m := by
  unfold OMA.S_oeis_a085057.sqfreePart
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP
  have hfac : (m * P ^ 2).factorization = m.factorization + 2 • P.factorization := by
    rw [Nat.factorization_mul hm hP2, Nat.factorization_pow]
  have hsub : m.primeFactors ⊆ (m * P ^ 2).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right m _) (mul_ne_zero hm hP2)
  calc ∏ p ∈ (m * P ^ 2).primeFactors, p ^ ((m * P ^ 2).factorization p % 2)
      ∣ ∏ p ∈ (m * P ^ 2).primeFactors, p ^ (m.factorization p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p _
        apply pow_dvd_pow
        rw [hfac]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        omega
    _ = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        symm
        apply Finset.prod_subset hsub
        intro p _ hp
        have h0 : m.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [h0]
    _ = m := by
        have h := Nat.factorization_prod_pow_eq_self hm
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact h

theorem OMA.aux_a085057_fact (n : ℕ) : (n).factorial = ∏ i ∈ Finset.Icc 1 n, i := by
  first
  | exact (Finset.prod_Icc_id_eq_factorial n).symm
  | (rw [← Finset.prod_Ico_id_eq_factorial]; rfl)

theorem OMA.solution : OMA.R_oeis_a085057_R1_H2_R1.H2 := by
  intro n hn _ m hm
  obtain ⟨A, hA, _, hmA⟩ := hm
  have hsplit : (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) * ∏ i ∈ A, i = ∏ i ∈ Finset.Icc 1 (2 * n), i :=
    Finset.prod_sdiff hA
  have hP : (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1
    omega
  have hQ : (∏ i ∈ A, i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have := (Finset.mem_Icc.mp (hA hi)).1
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hQ
    rw [← hmA]
    simp
  have e : (2 * n).factorial = m * (∏ i ∈ Finset.Icc 1 (2 * n) \ A, i) ^ 2 := by
    rw [OMA.aux_a085057_fact, ← hsplit, ← hmA]
    ring
  have hd := OMA.aux_a085057_key m _ hm0 hP
  rw [← e] at hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
