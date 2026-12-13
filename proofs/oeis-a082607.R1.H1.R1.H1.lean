import OMAReductions.R_oeis_a082607_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a082607_R1_H1_R1.H1 := by
  intro a ha
  obtain ⟨_, hs⟩ := ha
  have key : ∀ i j : ℕ, i < j → a i ≠ a j := by
    intro i j hij
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm := (hs m).1
    simp only [Set.mem_setOf_eq] at hm
    exact hm.1 i (by omega)
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h)
  · exact h
  · exact absurd hij.symm (key j i h)
