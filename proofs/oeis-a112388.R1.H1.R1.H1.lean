import OMAReductions.R_oeis_a112388_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a112388_R1_H1_R1.H1 := by
  intro n _ _ h d hd
  subst h
  interval_cases d <;> first
    | norm_num [Nat.digits_of_two_le_of_pos]
    | simp [Nat.digits_of_two_le_of_pos]
    | decide +kernel
