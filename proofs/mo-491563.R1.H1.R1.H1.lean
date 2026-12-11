import OMAReductions.R_mo_491563_R1_H1_R1

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1.H1 := by
  intro n b e hn he h2
  subst h2
  have hc : OMA.S_mo_491563.centralTrinomial 2 = 3 := by
    first
      | decide +kernel
      | rfl
      | simp [OMA.S_mo_491563.centralTrinomial, Finset.sum_range_succ, Nat.choose]
  rw [hc]
  intro h
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b
    · rw [zero_pow (by omega)] at h
      omega
    · rw [one_pow] at h
      omega
  · have h4 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    have h5 : 4 ≤ b ^ 2 := by nlinarith
    linarith
