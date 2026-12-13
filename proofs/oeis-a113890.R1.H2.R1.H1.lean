import OMAReductions.R_oeis_a113890_R1_H2_R1

theorem OMA.aux_a113890_prime101 : OMA.S_oeis_a113890.prime 101 = 547 := by
  unfold OMA.S_oeis_a113890.prime
  have h := Nat.nth_count (p := Nat.Prime) (n := 547) (by norm_num)
  have hc : Nat.count Nat.Prime 547 = 100 := by decide +kernel
  rw [hc] at h
  simpa using h

theorem OMA.solution : OMA.R_oeis_a113890_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨2, by norm_num, ?_⟩
  rw [OMA.aux_a113890_prime101]
  have hd : (Nat.digits 10 547).length = 3 := by
    first
    | norm_num
    | simp
    | decide +kernel
    | rfl
  show (8 * ((10 ^ 2 - 1) / 9) * 10 ^ (Nat.digits 10 547).length + 547).Prime
  rw [hd]
  norm_num
