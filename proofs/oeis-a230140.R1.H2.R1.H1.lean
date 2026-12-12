import OMAReductions.R_oeis_a230140_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a230140_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨1, 100, 100, by norm_num, by norm_num, le_refl _, by norm_num, ?_, ?_, ?_⟩
  all_goals
    simp only [OMA.S_oeis_a230140.InA230138]
    norm_num
