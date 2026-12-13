import OMAReductions.R_oeis_a223732_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n h1 h2 h3 _
  exact OMA.R_oeis_a223732_R1_H2_R1_H1_R1.H1_holds n h1 h2 h3
