import OMAReductions.R_OeisA212496_conjecture_4_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA212496_conjecture_4_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  first
    | decide +kernel
    | (unfold OeisA212496.b; decide +kernel)
    | (simp only [OeisA212496.b]; decide +kernel)
    | norm_num [OeisA212496.b, Finset.sum_range_succ]
    | (simp [OeisA212496.b, Finset.sum_range_succ]; norm_num)
