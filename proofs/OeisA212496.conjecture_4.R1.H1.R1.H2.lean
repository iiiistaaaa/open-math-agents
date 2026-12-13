import OMAReductions.R_OeisA212496_conjecture_4_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA212496_conjecture_4_R1_H1_R1.H2 := by
  intro n hn h80 hne
  interval_cases n
  all_goals first
    | omega
    | decide +kernel
    | (simp only [OeisA212496.b]; decide +kernel)
    | norm_num [OeisA212496.b]
    | (unfold OeisA212496.b; decide +kernel)
