import OMAReductions.R_oeis_a188861_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a188861_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  decide +kernel
