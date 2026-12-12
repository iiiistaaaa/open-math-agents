import OMAReductions.R_oeis_a136117_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a136117_R1_H1_R1.H1 := by
  intro N _ _ hN
  subst hN
  refine ⟨147, 22, 3, ?_⟩
  first
    | rfl
    | decide +kernel
    | (simp only [OMA.S_oeis_a136117.pentagonal]; norm_num)
