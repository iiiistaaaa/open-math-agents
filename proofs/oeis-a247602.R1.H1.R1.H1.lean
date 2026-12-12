import OMAReductions.R_oeis_a247602_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a247602_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  exact ⟨3, by norm_num, by decide +kernel⟩
