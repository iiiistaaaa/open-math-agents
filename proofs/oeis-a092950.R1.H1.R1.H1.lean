import OMAReductions.R_oeis_a092950_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a092950_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨0, by norm_num, ?_⟩
  first
    | (show Nat.Prime 2; exact Nat.prime_two)
    | (simp [OMA.S_oeis_a092950.seqVal, Nat.prime_two])
    | (norm_num [OMA.S_oeis_a092950.seqVal])
    | decide +kernel
