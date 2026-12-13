import OMAReductions.R_oeis_a390799_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a390799_R1_H1_R1.H1 := by
  intro n _ hn _
  subst hn
  decide +kernel
