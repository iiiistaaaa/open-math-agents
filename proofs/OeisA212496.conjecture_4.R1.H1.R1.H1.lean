import OMAReductions.R_OeisA212496_conjecture_4_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA212496_conjecture_4_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  first
    | decide +kernel
    | (simp [OeisA212496.b]; decide +kernel)
    | (norm_num [OeisA212496.b])
    | (simp [OeisA212496.b, OeisA212496.a]; decide +kernel)
    | (norm_num [OeisA212496.b, OeisA212496.a, Finset.sum_range_succ])
    | (unfold OeisA212496.b; decide +kernel)
    | (unfold OeisA212496.b; norm_num [Finset.sum_range_succ, Finset.sum_filter])
