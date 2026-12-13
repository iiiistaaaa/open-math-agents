import OMAReductions.R_oeis_a252487_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a252487_R1_H2_R1.H1 := by
  intro p _ hlt h
  subst h
  have h10 : 10 ^ 1 ≤ 10 ^ 100000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  generalize 10 ^ 100000 = N at *
  norm_num at h10
  omega
