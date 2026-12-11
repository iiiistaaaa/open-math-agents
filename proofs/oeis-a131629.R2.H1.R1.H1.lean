import OMAReductions.R_oeis_a131629_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a131629_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a131629_R2_H1_R1.H1
  first
    | norm_num [Nat.digits_add_two_add_one]
    | simp [Nat.digits_add_two_add_one]
    | decide +kernel
