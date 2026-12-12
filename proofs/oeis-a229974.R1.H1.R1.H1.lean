import OMAReductions.R_oeis_a229974_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a229974_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨2, 1, 1, by norm_num⟩
