import OMAReductions.R_oeis_a000276_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a000276_R1_H2_R1.H1 := by
  intro n _ h
  subst h
  simp only [OMA.S_oeis_a000276.a]
  norm_num [harmonic, Finset.sum_range_succ, Nat.factorial]
