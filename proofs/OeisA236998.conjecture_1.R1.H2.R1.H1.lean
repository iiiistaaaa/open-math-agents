import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  first
  | decide +kernel
  | (unfold OeisA236998.a; decide +kernel)
  | (simp only [OeisA236998.a]; decide +kernel)
  | (norm_num [OeisA236998.a]; decide +kernel)
  | (unfold OeisA236998.a; rw [Finset.card_pos]; decide +kernel)
  | (unfold OeisA236998.a; simp; decide +kernel)
