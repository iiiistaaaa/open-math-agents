import OMAReductions.R_oeis_a238268_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a238268_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨2, 2, Or.inl Nat.prime_two, Or.inl Nat.prime_two, rfl⟩
