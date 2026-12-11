import OMAReductions.R_oeis_a030700_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a030700_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a030700_R2_H1_R1.H1
  first
  | (norm_num; done)
  | (rw [show (3:ℕ)^68 = 278128389443693511257285776231761 by norm_num]
     first
     | (norm_num [Nat.digits_def']; done)
     | (simp [Nat.digits_add_two_add_one]; done)
     | (norm_num; done))
  | decide +kernel
