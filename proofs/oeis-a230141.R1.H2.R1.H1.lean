import OMAReductions.R_oeis_a230141_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a230141_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨1, 100, 100, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · norm_num
