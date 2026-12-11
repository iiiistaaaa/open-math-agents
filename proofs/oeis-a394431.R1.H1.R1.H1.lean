import OMAReductions.R_oeis_a394431_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a394431_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  show OMA.S_oeis_a394431.maximizer 9 5
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro c hc1 hc2
  interval_cases c <;> first
    | decide +kernel
    | norm_num [OMA.S_oeis_a394431.ds]
    | simp [OMA.S_oeis_a394431.ds]
