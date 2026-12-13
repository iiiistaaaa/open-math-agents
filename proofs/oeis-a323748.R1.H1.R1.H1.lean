import OMAReductions.R_oeis_a323748_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a323748_R1_H1_R1.H1 := by
  intro x y m _ hm h
  subst hm
  rcases Nat.lt_or_ge x y with hxy | hxy
  · have h2 : (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
    have : x ≤ 0 := by nlinarith
    omega
  · have h2 : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hxy 2
    exfalso
    linarith
