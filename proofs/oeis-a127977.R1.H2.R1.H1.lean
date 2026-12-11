import OMAReductions.R_oeis_a127977_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a127977_R1_H2_R1.H1 := by
  intro n _ _ _ h
  subst h
  unfold OMA.S_oeis_a127977.evilPrimeCount OMA.S_oeis_a127977.odiousPrimeCount
  first
  | decide +kernel
  | (simp only [Finset.range_succ, Finset.range_zero, Finset.filter_insert, Finset.filter_empty]
     norm_num [Nat.digits_add_two_add_one, Nat.even_iff, Nat.odd_iff]
     all_goals decide)
