import OMAReductions.R_oeis_a214799_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a214799_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  rw [Set.mem_setOf_eq]
  refine ⟨{120, 90, 80, 84, 112, 45}, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  unfold OMA.S_oeis_a214799.Good
  decide +kernel
