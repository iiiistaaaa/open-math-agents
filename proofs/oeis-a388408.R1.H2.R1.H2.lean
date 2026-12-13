import OMAReductions.R_oeis_a388408_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a388408_R1_H2_R1.H2 := by
  show Nat.Prime (128 * 3 ^ 2 - 1)
  norm_num
