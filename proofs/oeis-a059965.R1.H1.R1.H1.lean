import OMAReductions.R_oeis_a059965_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a059965_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  exact ⟨2, 2, 2, Nat.prime_two, Nat.prime_two, Nat.prime_two, rfl⟩
