import OMAReductions.R_oeis_a285681_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a285681_R1_H2_R1.H1 := by
  intro n _ h
  subst h
  have hc0 : Nat.count (fun k => OMA.S_oeis_a285681.w k = 0) 0 = 0 := Nat.count_zero _
  have hc2 : Nat.count (fun k => OMA.S_oeis_a285681.w k = 0) 2 = 1 := by decide +kernel
  have e0 := Nat.nth_count (p := fun k => OMA.S_oeis_a285681.w k = 0) (n := 0)
    (show OMA.S_oeis_a285681.w 0 = 0 by decide +kernel)
  have e2 := Nat.nth_count (p := fun k => OMA.S_oeis_a285681.w k = 0) (n := 2)
    (show OMA.S_oeis_a285681.w 2 = 0 by decide +kernel)
  rw [hc0] at e0
  rw [hc2] at e2
  have ha2 : OMA.S_oeis_a285681.a 2 = 3 := by
    unfold OMA.S_oeis_a285681.a
    rw [show (2:ℕ) - 1 = 1 from rfl, e2]
  have ha1 : OMA.S_oeis_a285681.a 1 = 1 := by
    unfold OMA.S_oeis_a285681.a
    rw [show (1:ℕ) - 1 = 0 from rfl, e0]
  rw [show (2:ℕ) - 1 = 1 from rfl, ha2, ha1]
  right
  rfl
