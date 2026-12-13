import OMAReductions.R_oeis_a394752_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a394752_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  rw [OMA.S_oeis_a394752.G.eq_1]
  intro h
  unfold OMA.S_oeis_a394752.mex at h
  rw [Nat.find_eq_zero] at h
  apply h
  rw [Finset.mem_image]
  refine ⟨(1, 143), ?_, ?_⟩
  · simp [Finset.mem_filter, Finset.mem_product]
  · simp [Nat.xor_self]
