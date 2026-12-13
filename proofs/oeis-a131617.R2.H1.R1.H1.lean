import OMAReductions.R_oeis_a131617_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a131617_R2_H1_R1.H1 := by
  intro r a j _ _ _ _ h
  rw [h]
  first
  | decide +kernel
  | decide
