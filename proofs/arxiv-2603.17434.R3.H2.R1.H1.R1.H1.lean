import OMAReductions.R_arxiv_2603_17434_R3_H2_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1_H1_R1.H1 := by
  intro n _ _ _ h
  subst h
  unfold OMA.S_arxiv_2603_17434.setA
  decide +kernel
