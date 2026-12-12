import OMAReductions.R_oeis_a230140_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a230140_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨1, 1, 1, by norm_num, le_rfl, le_rfl, rfl, ?_, ?_, ?_⟩ <;>
    (unfold OMA.S_oeis_a230140.InA230138; norm_num)
