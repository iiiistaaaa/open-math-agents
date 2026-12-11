import OMAReductions.R_oeis_a065382_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a065382_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a065382_R1_H1_R1.H1
  intro n _ _ h
  subst h
  exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩
