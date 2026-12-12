import OMAReductions.R_oeis_a397519_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a397519_R1_H1_R2.H2 := by
  unfold OMA.R_oeis_a397519_R1_H1_R2.H2
  intro Z K d hd
  constructor
  · intro H
    refine ⟨fun j hj h1 h2 => ?_, fun j hj => ?_⟩
    · obtain ⟨u, hu, e⟩ := H j hj (j - d) (by unfold Nat.dist; omega)
      have hu' : u = j := by unfold Nat.dist at e; omega
      rw [hu'] at hu
      exact hu
    · obtain ⟨u, hu, e⟩ := H j hj (j + d) (by unfold Nat.dist; omega)
      unfold Nat.dist at e
      rcases (show u = j ∨ u = j + 2 * d by omega) with h | h
      · rw [h] at hu
        exact Or.inl hu
      · rw [h] at hu
        exact Or.inr hu
  · rintro ⟨H1, H2⟩ j hj i hi
    unfold Nat.dist at hi
    rcases (show i = j + d ∨ (i + d = j ∧ j < 2 * d) ∨ (i + d = j ∧ 2 * d ≤ j) by omega) with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases H2 j hj with z | z
      · exact ⟨j, z, by unfold Nat.dist; omega⟩
      · exact ⟨j + 2 * d, z, by unfold Nat.dist; omega⟩
    · exact ⟨j, H1 j hj (by omega) h', by unfold Nat.dist; omega⟩
    · rcases H2 (j - 2 * d) (by omega) with z | z
      · exact ⟨j - 2 * d, z, by unfold Nat.dist; omega⟩
      · have e : j - 2 * d + 2 * d = j := by omega
        rw [e] at z
        exact ⟨j, z, by unfold Nat.dist; omega⟩
