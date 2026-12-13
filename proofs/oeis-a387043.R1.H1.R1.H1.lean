import OMAReductions.R_oeis_a387043_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a387043_R1_H1_R1.H1 := by
  have h3 : Nat.nth Nat.Prime 1 = 3 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num)
    have hc : Nat.count Nat.Prime 3 = 1 := by decide +kernel
    rw [hc] at this
    exact this
  have h5 : Nat.nth Nat.Prime 2 = 5 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
    have hc : Nat.count Nat.Prime 5 = 2 := by decide +kernel
    rw [hc] at this
    exact this
  have h7 : Nat.nth Nat.Prime 3 = 7 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num)
    have hc : Nat.count Nat.Prime 7 = 3 := by decide +kernel
    rw [hc] at this
    exact this
  intro n _ hn
  subst hn
  refine ⟨11, 2, by norm_num, by norm_num, ?_⟩
  show 2 * 13 = 11 + Nat.nth Nat.Prime 1 + Nat.nth Nat.Prime 2 + Nat.nth Nat.Prime 3
  rw [h3, h5, h7]
