import OMAReductions.R_oeis_a275603_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a275603_R1_H2_R1.H1 := by
  intro m _ hm
  subst hm
  refine ⟨0, ?_⟩
  first
    | simp [terms]
    | (rw [terms]; simp)
    | exact List.mem_singleton.mpr rfl
    | decide
