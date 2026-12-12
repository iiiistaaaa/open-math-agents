import OMAReductions.R_oeis_a283875_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a283875_R1_H1_R1.H1 := by
  intro n _ _ h8
  subst h8
  refine ⟨[5, 3], by simp, ?_, by simp⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [OMA.S_oeis_a283875.IsTwinPrime]
    norm_num
  · simp only [OMA.S_oeis_a283875.IsTwinPrime]
    norm_num
