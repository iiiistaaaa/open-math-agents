import OMAReductions.R_oeis_a397621_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a397621_R1_H1_R1.H2 := by
  intro n hn _
  have hn0 : n ≠ 0 := by omega
  have h1 : n < 2^(n.log2+1) := (Nat.log2_lt hn0).1 (Nat.lt_succ_self _)
  have h2 : 2^(n.log2) ≤ n := (Nat.le_log2 hn0).1 le_rfl
  have h3 : 2^(n.log2+1) = 2*2^(n.log2) := by ring
  show OMA.S_oeis_a397621.RecurrenceOrder n _
  refine ⟨(1+Polynomial.X)^(2^(n.log2+1)-n), ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  · have hd : ((1:Polynomial (ZMod 2)) + Polynomial.X).natDegree ≤ 1 := by
      first
        | exact (Polynomial.natDegree_add_le _ _).trans (by simp)
        | (rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C])
    calc _ ≤ (2^(n.log2+1)-n)*1 := Polynomial.natDegree_pow_le_of_le _ hd
      _ = _ := mul_one _
  · intro j hj1 hj2
    rw [← pow_add, show 2^(n.log2+1)-n+n = 2^(n.log2+1) by omega, add_pow_char_pow]
    have hj0 : j ≠ 0 := by omega
    have hjN : j ≠ 2^(n.log2+1) := by omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hj0, hjN]
