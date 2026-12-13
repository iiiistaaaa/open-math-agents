import OMAReductions.R_OeisA236998_conjecture_1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  first
    | decide +kernel
    | (unfold OeisA236998.a; decide +kernel)
    | (simp only [OeisA236998.a]; decide +kernel)
    | (norm_num [OeisA236998.a]; decide +kernel)
    | (unfold OeisA236998.a; decide)
    | (norm_num [OeisA236998.a])
