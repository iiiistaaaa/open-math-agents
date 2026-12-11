import OMAReductions.R_oeis_a350021_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a350021_R1_H1_R1.H2 := by
  intro n hn h250 _
  have key : ∀ m, m < 251 → 0 < m → ∃ w, w < 4 ∧ ∃ y, y < 12 ∧ ∃ k, k < 4 ∧ ∃ z, z < 16 ∧
      w ^ 4 + (y + 2 ^ k) ^ 2 + y ^ 2 + z ^ 2 = m := by
    decide +kernel
  obtain ⟨w, _, y, _, k, _, z, _, h⟩ := key n (by omega) hn
  exact ⟨w, y + 2 ^ k, y, z, k, rfl, h⟩
