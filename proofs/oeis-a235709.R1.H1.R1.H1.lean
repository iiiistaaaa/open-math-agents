import OMAReductions.R_oeis_a235709_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a235709_R1_H1_R1.H1 := by
  intro p _ _ _ hp
  subst hp
  refine ⟨2, Nat.prime_two, by norm_num, ?_⟩
  unfold OMA.S_oeis_a235709.IsQuadraticResidue
  refine ⟨by decide, 5, ?_⟩
  decide
