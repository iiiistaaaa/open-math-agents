import OMAReductions.R_oeis_a239963_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a239963_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a239963_R1_H1_R1.H1
  intro p _ _ _ hp5
  subst hp5
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  unfold OMA.S_oeis_a239963.IsPrimitiveRootMod
  show orderOf ((3:ℕ) : ZMod 5) = 4
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel
