import OMAReductions.R_oeis_a356026_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a356026_R1_H1_R1.H1 := by
  intro m _ hm
  subst hm
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · first
      | rfl
      | decide
      | simp [OMA.S_oeis_a356026.a, OMA.S_oeis_a356026.row]
  · first
      | rfl
      | decide
      | simp [OMA.S_oeis_a356026.b, OMA.S_oeis_a356026.row]
