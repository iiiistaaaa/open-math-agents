import OMAReductions.R_oeis_a238268_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a238268_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨3, 298, ?_, ?_, rfl⟩
  · show Nat.Prime 3 ∨ _
    exact Or.inl (by norm_num)
  · show _ ∨ ∃ p : ℕ, p.Prime ∧ 298 = 2 * p
    exact Or.inr ⟨149, by norm_num, rfl⟩
