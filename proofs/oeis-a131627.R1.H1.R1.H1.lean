import OMAReductions.R_oeis_a131627_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a131627_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a131627_R1_H1_R1.H1
  have hd : Nat.digits 10 (3 ^ 43) = [7,2,6,7,7,0,7,3,5,4,9,3,7,6,9,6,5,2,8,2,3] := by
    have h3 : (3:ℕ) ^ 43 = Nat.ofDigits 10 [7,2,6,7,7,0,7,3,5,4,9,3,7,6,9,6,5,2,8,2,3] := by
      norm_num [Nat.ofDigits]
    rw [h3]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      simp at hl
      omega
    · intro h
      first
      | decide
      | simp
  rw [hd]
  decide
