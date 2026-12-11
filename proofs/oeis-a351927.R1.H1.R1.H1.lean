import OMAReductions.R_oeis_a351927_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a351927_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  first
    | decide +kernel
    | norm_num
    | simp [Nat.digits_add_two_add_one]
    | (rw [show (2:ℕ)^16 = 65536 by norm_num]; norm_num [Nat.digits_add_two_add_one])
