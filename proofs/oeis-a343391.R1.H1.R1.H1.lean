import OMAReductions.R_oeis_a343391_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a343391_R1_H1_R1.H1 := by
  intro n _ h _
  subst h
  unfold OMA.S_oeis_a343391.a
  apply Finset.card_pos.mpr
  refine ⟨(1, 1, 1), ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, Nat.le_sqrt.mpr (by norm_num)⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, Nat.le_sqrt.mpr (by norm_num)⟩, Finset.mem_Icc.mpr ⟨le_refl 1, Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by norm_num))⟩⟩⟩, by decide⟩
