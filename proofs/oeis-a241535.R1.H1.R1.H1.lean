import OMAReductions.R_oeis_a241535_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a241535_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a241535_R1_H1_R1.H1
  intro n _ _ _ _ h
  subst h
  exact ⟨4, 22, ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩, ⟨2, 11, Nat.prime_two, by norm_num, rfl⟩, rfl⟩
