import OMAReductions.R_oeis_a402036_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a402036_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  refine ⟨1, 1, by norm_num, ?_⟩
  have h1 : OMA.S_oeis_a402036.chowla 1 = 0 := by
    first
      | simp [OMA.S_oeis_a402036.chowla]
      | decide
      | rfl
  have h0 : OMA.S_oeis_a402036.chowla 0 = 0 := by
    first
      | simp [OMA.S_oeis_a402036.chowla]
      | decide
      | rfl
  show OMA.S_oeis_a402036.chowla (OMA.S_oeis_a402036.chowla 1) = OMA.S_oeis_a402036.chowla 1
  rw [h1, h0]
