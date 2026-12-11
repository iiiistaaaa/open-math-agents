import OMAReductions.R_oeis_a061358_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a061358_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  unfold OMA.S_oeis_a061358.a
  apply Finset.card_pos.mpr
  refine ⟨(2, 2), ?_⟩
  first
    | (simp [Finset.mem_filter, Finset.mem_product, Nat.prime_two])
    | (decide +kernel)
