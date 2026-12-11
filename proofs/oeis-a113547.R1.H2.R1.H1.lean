import OMAReductions.R_oeis_a113547_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a113547_R1_H2_R1.H1 := by
  intro n _ h
  subst h
  decide +kernel
