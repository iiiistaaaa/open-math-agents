import OMAReductions.R_oeis_a358691_R1_H1_R1

theorem oma_a358691_np (n k : ℕ) (hp : Nat.Prime n) (hc : Nat.count Nat.Prime n = k) :
    Nat.nth Nat.Prime k = n := by
  have := Nat.nth_count (p := Nat.Prime) hp
  rwa [hc] at this

theorem oma_a358691_p0 : Nat.nth Nat.Prime 0 = 2 :=
  oma_a358691_np 2 0 (by norm_num) (by decide +kernel)
theorem oma_a358691_p2 : Nat.nth Nat.Prime 2 = 5 :=
  oma_a358691_np 5 2 (by norm_num) (by decide +kernel)
theorem oma_a358691_p4 : Nat.nth Nat.Prime 4 = 11 :=
  oma_a358691_np 11 4 (by norm_num) (by decide +kernel)
theorem oma_a358691_p6 : Nat.nth Nat.Prime 6 = 17 :=
  oma_a358691_np 17 6 (by norm_num) (by decide +kernel)
theorem oma_a358691_p8 : Nat.nth Nat.Prime 8 = 23 :=
  oma_a358691_np 23 8 (by norm_num) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a358691_R1_H1_R1.H2 := by
  intro n h1 h4 hne
  interval_cases n
  · exact absurd rfl hne
  · norm_num [OMA.S_oeis_a358691.g, OMA.S_oeis_a358691.s, oma_a358691_p0, oma_a358691_p2, oma_a358691_p4, oma_a358691_p6, oma_a358691_p8]
  · norm_num [OMA.S_oeis_a358691.g, OMA.S_oeis_a358691.s, oma_a358691_p0, oma_a358691_p2, oma_a358691_p4, oma_a358691_p6, oma_a358691_p8]
  · norm_num [OMA.S_oeis_a358691.g, OMA.S_oeis_a358691.s, oma_a358691_p0, oma_a358691_p2, oma_a358691_p4, oma_a358691_p6, oma_a358691_p8]
