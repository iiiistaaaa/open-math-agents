import OMAReductions.R_oeis_a374645_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a374645_R1_H2_R1.H1 := by
  intro m _ hm
  subst hm
  refine ⟨1, le_refl _, ?_⟩
  first
    | rfl
    | simp [OMA.S_oeis_a374645.a, OMA.S_oeis_a374645.tab]
    | (show (OMA.S_oeis_a374645.tab 0).getD 0 0 = 1; rw [OMA.S_oeis_a374645.tab]; rfl)
