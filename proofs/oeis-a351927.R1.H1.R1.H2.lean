import OMAReductions.R_oeis_a351927_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a351927_R1_H1_R1.H2 := by
  intro n h55 h15 hne
  interval_cases n <;> first
    | omega
    | norm_num [Nat.digits_def']
    | simp [Nat.digits_def']
    | decide +kernel
