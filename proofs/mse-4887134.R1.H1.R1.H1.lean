import OMAReductions.R_mse_4887134_R1_H1_R1

theorem OMA.solution : OMA.R_mse_4887134_R1_H1_R1.H1 := by
  intro k hk hp hk1
  subst hk1
  first
    | decide
    | (unfold Nat.ModEq; norm_num)
    | (show 2 ^ (3 * 2 ^ 1) % (3 * 2 ^ 1 + 1) = 1 % (3 * 2 ^ 1 + 1); rfl)
