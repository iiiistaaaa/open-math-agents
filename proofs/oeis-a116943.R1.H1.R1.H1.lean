import OMAReductions.R_oeis_a116943_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a116943_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  first
    | decide +kernel
    | norm_num [OMA.S_oeis_a116943.a]
    | simp [OMA.S_oeis_a116943.a]
    | (unfold OMA.S_oeis_a116943.a; norm_num [Nat.digits_def'])
