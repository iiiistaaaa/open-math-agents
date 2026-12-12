import OMAReductions.R_oeis_a352241_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a352241_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  simp only [Set.mem_setOf_eq]
  refine ⟨∅, ?_, ?_⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp⟩
  · rw [Finset.card_empty]
    rfl
