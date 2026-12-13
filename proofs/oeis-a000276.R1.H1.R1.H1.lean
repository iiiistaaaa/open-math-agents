import OMAReductions.R_oeis_a000276_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a000276_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  have f5 : Nat.factorial 5 = 120 := rfl
  have f4 : Nat.factorial 4 = 24 := rfl
  have f3 : Nat.factorial 3 = 6 := rfl
  simp only [OMA.S_oeis_a000276.a, show (6:ℕ)-1 = 5 from rfl, show (6:ℕ)-2 = 4 from rfl,
    show (5:ℕ)-1 = 4 from rfl, show (5:ℕ)-2 = 3 from rfl, show (4:ℕ)-1 = 3 from rfl,
    show (4:ℕ)-2 = 2 from rfl, f5, f4, f3, harmonic, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
