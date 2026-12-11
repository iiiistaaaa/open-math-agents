import OMAReductions.R_oeis_a397621_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a397621_R1_H1_R1.H1 := by
  intro n hn h1
  subst h1
  have hl : Nat.log2 1 = 0 := by
    first
    | rfl
    | decide
    | exact Nat.log2_one
    | simp [Nat.log2]
    | exact (Nat.log2_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  rw [hl]
  show OMA.S_oeis_a397621.RecurrenceOrder 1 1
  refine ⟨1 + Polynomial.X, ?_, ?_, ?_⟩
  · simp
  · exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  · intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      first
      | exact CharTwo.two_eq_zero
      | (rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C 2 by simp]; rfl)
      | (rw [← Polynomial.C_ofNat]; simp)
    rw [show ((1 : Polynomial (ZMod 2)) + Polynomial.X) * (1 + Polynomial.X) ^ 1
        = 1 + Polynomial.X ^ 2 by linear_combination Polynomial.X * h2]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
