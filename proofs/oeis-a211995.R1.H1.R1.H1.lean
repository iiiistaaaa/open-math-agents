import OMAReductions.R_oeis_a211995_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a211995_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  first
    | decide
    | (unfold OMA.S_oeis_a211995.a; norm_num)
