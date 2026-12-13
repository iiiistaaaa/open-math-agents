import OMAReductions.R_oeis_a239669_R1_H1_R1

theorem OMA_a239669_aux_one_le (k : ℕ) (hk : 2 ≤ k) : 1 ≤ ArithmeticFunction.cardFactors k := by
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  have e : k.minFac * (k / k.minFac) = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
  have hne : k / k.minFac ≠ 0 := by
    intro h
    rw [h, mul_zero] at e
    omega
  have h := ArithmeticFunction.cardFactors_mul hp.ne_zero hne
  rw [e, ArithmeticFunction.cardFactors_apply_prime hp] at h
  omega

theorem OMA_a239669_aux_lb (n a b : ℕ) (ha : a ≠ 0) (hb : 2 ≤ b) (h : n = a * b) :
    ArithmeticFunction.cardFactors a + 1 ≤ ArithmeticFunction.cardFactors n := by
  subst h
  have hb0 : b ≠ 0 := by omega
  have hm := ArithmeticFunction.cardFactors_mul ha hb0
  have := OMA_a239669_aux_one_le b hb
  omega

theorem OMA.solution : OMA.R_oeis_a239669_R1_H1_R1.H2 := by
  show ∀ p : ℕ, p.Prime → 13 < p → p ≠ 13 →
    6 ≤ ArithmeticFunction.cardFactors (p-1) + ArithmeticFunction.cardFactors (p+1)
  intro p hp h13 _
  have h2 : p % 2 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have c2 : ArithmeticFunction.cardFactors 2 = 1 :=
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two
  have c3 : ArithmeticFunction.cardFactors 3 = 1 :=
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_three
  have c4' : ArithmeticFunction.cardFactors (2 * 2) =
      ArithmeticFunction.cardFactors 2 + ArithmeticFunction.cardFactors 2 :=
    ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)
  have c6' : ArithmeticFunction.cardFactors (2 * 3) =
      ArithmeticFunction.cardFactors 2 + ArithmeticFunction.cardFactors 3 :=
    ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)
  have c12' : ArithmeticFunction.cardFactors (4 * 3) =
      ArithmeticFunction.cardFactors 4 + ArithmeticFunction.cardFactors 3 :=
    ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num)
  have e4 : (2 * 2 : ℕ) = 4 := by norm_num
  have e6 : (2 * 3 : ℕ) = 6 := by norm_num
  have e12 : (4 * 3 : ℕ) = 12 := by norm_num
  rw [e4] at c4'
  rw [e6] at c6'
  rw [e12] at c12'
  have c4 : ArithmeticFunction.cardFactors 4 = 2 := by omega
  have c6 : ArithmeticFunction.cardFactors 6 = 2 := by omega
  have c12 : ArithmeticFunction.cardFactors 12 = 3 := by omega
  have hcase : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hcase with h | h | h | h
  · have l1 := OMA_a239669_aux_lb (p - 1) 12 ((p - 1) / 12) (by norm_num) (by omega) (by omega)
    have l2 := OMA_a239669_aux_lb (p + 1) 2 ((p + 1) / 2) (by norm_num) (by omega) (by omega)
    omega
  · have l1 := OMA_a239669_aux_lb (p - 1) 4 ((p - 1) / 4) (by norm_num) (by omega) (by omega)
    have l2 := OMA_a239669_aux_lb (p + 1) 6 ((p + 1) / 6) (by norm_num) (by omega) (by omega)
    omega
  · have l1 := OMA_a239669_aux_lb (p - 1) 6 ((p - 1) / 6) (by norm_num) (by omega) (by omega)
    have l2 := OMA_a239669_aux_lb (p + 1) 4 ((p + 1) / 4) (by norm_num) (by omega) (by omega)
    omega
  · have l1 := OMA_a239669_aux_lb (p - 1) 2 ((p - 1) / 2) (by norm_num) (by omega) (by omega)
    have l2 := OMA_a239669_aux_lb (p + 1) 12 ((p + 1) / 12) (by norm_num) (by omega) (by omega)
    omega
