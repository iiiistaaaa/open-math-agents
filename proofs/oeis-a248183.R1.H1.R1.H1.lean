import OMAReductions.R_oeis_a248183_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a248183_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hp : OMA.S_oeis_a248183.proposal 2 = 1 := by
    unfold OMA.S_oeis_a248183.proposal
    have h12 : 2 * 2 ^ 2 + 4 = 3 * 3 + 3 := by norm_num
    rw [h12]
    first
      | rw [Nat.sqrt_add_eq 3 (by norm_num : 3 ≤ 3 + 3)]
      | decide +kernel
  show 0 < OMA.S_oeis_a248183.proposal 2 ∧ OMA.S_oeis_a248183.tail (OMA.S_oeis_a248183.proposal 2) < 1 / ((2 : ℕ) : ℚ) ^ 2
  rw [hp]
  refine ⟨by norm_num, ?_⟩
  unfold OMA.S_oeis_a248183.tail
  first
    | (simp [Finset.sum_range_one]; norm_num)
    | norm_num [Finset.sum_range_one]
    | (rw [Finset.sum_range_one]; norm_num)
