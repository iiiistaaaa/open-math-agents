import OMAReductions.R_oeis_a131625_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a131625_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a131625_R1_H1_R1.H1
  first
    | decide +kernel
    | norm_num
    | simp
