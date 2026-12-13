import OMAReductions.R_oeis_a358691_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a358691_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num)
    have hc : Nat.count Nat.Prime 2 = 0 := by
      first | decide | decide +kernel | simp [Nat.count_succ]
    rwa [hc] at this
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
    have hc : Nat.count Nat.Prime 5 = 2 := by
      first | decide | decide +kernel | (simp [Nat.count_succ]; norm_num)
    rwa [hc] at this
  have hg : OMA.S_oeis_a358691.g 1 0
      = |((Nat.nth Nat.Prime 2 : ℕ) : ℤ) - ((Nat.nth Nat.Prime 0 : ℕ) : ℤ)| := rfl
  rw [hg, h2, h0]
  norm_num
