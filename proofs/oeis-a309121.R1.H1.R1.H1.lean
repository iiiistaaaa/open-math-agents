import OMAReductions.R_oeis_a309121_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a309121_R1_H1_R1.H1 := by
  intro j _ _ hj
  subst hj
  exact ⟨2, by norm_num, by norm_num, by norm_num⟩
