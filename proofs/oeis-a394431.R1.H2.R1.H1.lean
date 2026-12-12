import OMAReductions.R_oeis_a394431_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a394431_R1_H2_R1.H1 := by
  intro n _ hn m hm
  subst hn
  simp only [Set.mem_setOf_eq, OMA.S_oeis_a394431.maximizer] at hm
  obtain ⟨h1, h2, h3⟩ := hm
  have h5 := h3 5 (by norm_num) (by norm_num)
  show 5 ≤ m
  by_contra hlt
  push_neg at hlt
  interval_cases m <;> revert h5 <;> first
    | norm_num [OMA.S_oeis_a394431.ds]
    | decide +kernel
    | simp [OMA.S_oeis_a394431.ds, Nat.digits_def']
