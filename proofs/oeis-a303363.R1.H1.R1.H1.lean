import OMAReductions.R_oeis_a303363_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a303363_R1_H1_R1.H1 := by
  intro n _ h _
  subst h
  unfold OMA.S_oeis_a303363.a
  apply Finset.card_pos.mpr
  refine ⟨(0, 0, 0, 0), ?_⟩
  first
    | simp [Finset.mem_filter, Finset.mem_product]
    | decide +kernel
