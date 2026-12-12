import OMAReductions.R_oeis_a304122_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a304122_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨3, 3, by norm_num, ⟨?_, 1, 0, le_refl _, by norm_num⟩, by norm_num⟩
  first
    | exact Nat.prime_three.prime.squarefree
    | exact Irreducible.squarefree Nat.prime_three
    | decide
