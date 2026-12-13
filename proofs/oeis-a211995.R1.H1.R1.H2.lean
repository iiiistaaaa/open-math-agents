import OMAReductions.R_oeis_a211995_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a211995_R1_H1_R1.H2 := by
  intro n h42 h2 h3
  interval_cases n <;> first | decide +kernel | (unfold OMA.S_oeis_a211995.a; norm_num)
