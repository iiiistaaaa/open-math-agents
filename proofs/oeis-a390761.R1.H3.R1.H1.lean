import OMAReductions.R_oeis_a390761_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a390761_R1_H3_R1.H1 := by
  intro n k _ hn h
  subst hn
  have hv : (1 : ℕ) ∈ {j : ℕ | OMA.S_oeis_a390761.Valid 1 j} := by
    show OMA.S_oeis_a390761.Valid 1 1
    refine ⟨by norm_num, ?_, ?_⟩ <;> simp
  have : k ≤ 1 := h.2 hv
  omega
