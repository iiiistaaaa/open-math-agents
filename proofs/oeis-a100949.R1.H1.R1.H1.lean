import OMAReductions.R_oeis_a100949_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a100949_R1_H1_R1.H1 := by
  intro n _ hn _
  subst hn
  unfold OMA.S_oeis_a100949.a
  apply Finset.card_pos.mpr
  refine ⟨2, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨by simp, Nat.prime_two, ?_⟩
  show ArithmeticFunction.cardFactors (11 - 2) = 2
  have h9 : (11 - 2 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9]
  first
    | exact ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three
    | (rw [pow_two, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_three])
