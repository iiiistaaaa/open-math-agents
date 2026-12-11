import OMAReductions.R_oeis_a000276_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a000276_R1_H2_R1.H2 := by
  intro n hn hne
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  rw [show j+5-1 = j+4 by omega, show j+5-2 = j+3 by omega, show j+5-3 = j+2 by omega]
  simp only [OMA.S_oeis_a000276.a]
  rw [show j+5-1 = j+4 by omega, show j+5-2 = j+3 by omega, show j+4-1 = j+3 by omega,
    show j+4-2 = j+2 by omega, show j+3-1 = j+2 by omega, show j+3-2 = j+1 by omega,
    show j+2-1 = j+1 by omega, show j+2-2 = j by omega]
  have e1 : harmonic (j+1) = harmonic j + 1/((j:ℚ)+1) := by
    rw [harmonic_succ]; push_cast; ring
  have e2 : harmonic (j+2) = harmonic (j+1) + 1/((j:ℚ)+2) := by
    rw [show j+2 = (j+1)+1 from rfl, harmonic_succ]; push_cast; ring
  have e3 : harmonic (j+3) = harmonic (j+2) + 1/((j:ℚ)+3) := by
    rw [show j+3 = (j+2)+1 from rfl, harmonic_succ]; push_cast; ring
  have f1 : ((j+1).factorial : ℚ) = ((j:ℚ)+1) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((j+2).factorial : ℚ) = ((j:ℚ)+2) * ((j+1).factorial : ℚ) := by
    rw [show j+2 = (j+1)+1 from rfl, Nat.factorial_succ]; push_cast; ring
  have f3 : ((j+3).factorial : ℚ) = ((j:ℚ)+3) * ((j+2).factorial : ℚ) := by
    rw [show j+3 = (j+2)+1 from rfl, Nat.factorial_succ]; push_cast; ring
  have f4 : ((j+4).factorial : ℚ) = ((j:ℚ)+4) * ((j+3).factorial : ℚ) := by
    rw [show j+4 = (j+3)+1 from rfl, Nat.factorial_succ]; push_cast; ring
  rw [e3, e2, e1, f4, f3, f2, f1]
  have p1 : (j:ℚ) + 1 ≠ 0 := by positivity
  have p2 : (j:ℚ) + 2 ≠ 0 := by positivity
  have p3 : (j:ℚ) + 3 ≠ 0 := by positivity
  push_cast
  field_simp
  ring
