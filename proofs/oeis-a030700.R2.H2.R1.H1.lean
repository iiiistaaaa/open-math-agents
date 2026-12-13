import OMAReductions.R_oeis_a030700_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a030700_R2_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have h1 : 3 ^ 30001 % 1000 = 3 := by decide +kernel
  have hpos : 10 ≤ 3 ^ 30001 :=
    le_trans (by norm_num : 10 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize 3 ^ 30001 = m at h1 hpos ⊢
  rw [Nat.digits_def' (by norm_num : 1 < 10) (show 0 < m by omega),
    Nat.digits_def' (by norm_num : 1 < 10) (show 0 < m / 10 by omega)]
  have h3 : m / 10 % 10 = 0 := by omega
  simp [h3]
