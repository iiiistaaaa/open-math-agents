import OMAReductions.R_oeis_a253809_R1_H2_R1

theorem OMA.aux_a253809_no26 : ∀ x < 27, ∀ y < 27, x ^ 2 + y ^ 2 + 26 ^ 2 ≠ 3 * x * y * 26 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a253809_R1_H2_R1.H1 := by
  intro x y x' y' z _ h1 _ hz
  subst hz
  obtain ⟨hx, hxy, hy, he⟩ := h1
  exact absurd he (OMA.aux_a253809_no26 x (by omega) y (by omega))
