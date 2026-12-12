import OMAReductions.R_oeis_a375215_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a375215_R1_H1_R1.H1 := by
  intro n _ _ h
  exact ⟨0, by simp [h]⟩
