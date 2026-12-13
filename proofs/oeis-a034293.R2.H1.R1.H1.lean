import OMAReductions.R_oeis_a034293_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a034293_R2_H1_R1.H1 := by
  show ¬ 2 ∈ Nat.digits 10 (2 ^ 168)
  rw [show (2:ℕ) ^ 168 = 374144419156711147060143317175368453031918731001856 by norm_num]
  first
  | (norm_num [Nat.digits_add_two_add_one]; done)
  | (norm_num; done)
  | (simp [Nat.digits_def']; done)
  | decide +kernel
