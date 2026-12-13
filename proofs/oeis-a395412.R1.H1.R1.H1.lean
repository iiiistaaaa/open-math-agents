import OMAReductions.R_oeis_a395412_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a395412_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  unfold OMA.S_oeis_a395412.a OMA.S_oeis_a395412.pr OMA.S_oeis_a395412.primorial'
  rw [Finset.card_ne_zero]
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, Finset.prod_range_one, Nat.sub_self, h2]
  norm_num [squarefree_one]
