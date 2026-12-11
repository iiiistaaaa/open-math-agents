import OMAReductions.R_oeis_a258141_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a258141_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨5, le_refl _, 2, 2, Nat.prime_two, Nat.prime_two, by norm_num, by norm_num⟩
