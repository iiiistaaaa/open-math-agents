import OMAReductions.R_oeis_a000276_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a000276_R1_H1_R1.H2 := by
  intro n hn _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega]
  simp only [OMA.S_oeis_a000276.a]
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
  have f1 : ((Nat.factorial (m + 6) : ℕ) : ℚ) = ((m : ℚ) + 6) * (Nat.factorial (m + 5) : ℚ) := by
    rw [show m + 6 = (m + 5) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have f2 : ((Nat.factorial (m + 5) : ℕ) : ℚ) = ((m : ℚ) + 5) * (Nat.factorial (m + 4) : ℚ) := by
    rw [show m + 5 = (m + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have h1 : harmonic (m + 5) = harmonic (m + 4) + ((m : ℚ) + 5)⁻¹ := by
    rw [show m + 5 = (m + 4) + 1 by omega, harmonic_succ]; push_cast; ring
  have h2 : harmonic (m + 4) = harmonic (m + 3) + ((m : ℚ) + 4)⁻¹ := by
    rw [show m + 4 = (m + 3) + 1 by omega, harmonic_succ]; push_cast; ring
  rw [f1, f2, h1, h2]
  have hm4 : ((m : ℚ) + 4) ≠ 0 := by positivity
  have hm5 : ((m : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
