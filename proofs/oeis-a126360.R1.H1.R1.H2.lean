import OMAReductions.R_oeis_a126360_R1_H1_R1

namespace OMA.AuxA126360
open OMA.S_oeis_a126360 Matrix

theorem v1 : adjacency *ᵥ ones = ![2,3,3,3,3,2] := by
  first
  | decide
  | (ext i; fin_cases i <;> rfl)
  | (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, adjacency, ones])

theorem v2 : adjacency *ᵥ (![2,3,3,3,3,2] : Fin 6 → ℤ) = ![5,8,9,9,8,5] := by
  first
  | decide
  | (ext i; fin_cases i <;> rfl)
  | (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, adjacency])

theorem v3 : adjacency *ᵥ (![5,8,9,9,8,5] : Fin 6 → ℤ) = ![13,22,26,26,22,13] := by
  first
  | decide
  | (ext i; fin_cases i <;> rfl)
  | (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, adjacency])

theorem base : adjacency ^ 3 *ᵥ ones
    = (4:ℤ) • (adjacency ^ 2 *ᵥ ones) - (3:ℤ) • (adjacency ^ 1 *ᵥ ones) - ones := by
  have p3 : adjacency ^ 3 = adjacency * adjacency * adjacency := by
    rw [pow_succ, pow_two]
  have p2 : adjacency ^ 2 = adjacency * adjacency := pow_two _
  rw [p3, p2, pow_one, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, v1, v2, v3]
  first
  | decide
  | (ext i; fin_cases i <;> rfl)
  | (ext i; fin_cases i <;> simp [ones])

theorem step (m : ℕ) : adjacency ^ (m+3) *ᵥ ones
    = (4:ℤ) • (adjacency ^ (m+2) *ᵥ ones) - (3:ℤ) • (adjacency ^ (m+1) *ᵥ ones)
      - adjacency ^ m *ᵥ ones := by
  have e : ∀ k, adjacency ^ (m+k) *ᵥ ones = adjacency ^ m *ᵥ (adjacency ^ k *ᵥ ones) := by
    intro k; rw [pow_add, ← mulVec_mulVec]
  rw [e 3, e 2, e 1, base, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul]

end OMA.AuxA126360

theorem OMA.solution : OMA.R_oeis_a126360_R1_H1_R1.H2 := by
  intro n hn _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega]
  show ∑ i : Fin 6, (Matrix.mulVec (OMA.S_oeis_a126360.adjacency ^ (m+3)) OMA.S_oeis_a126360.ones) i
    = 4 * ∑ i : Fin 6, (Matrix.mulVec (OMA.S_oeis_a126360.adjacency ^ (m+2)) OMA.S_oeis_a126360.ones) i
      - 3 * ∑ i : Fin 6, (Matrix.mulVec (OMA.S_oeis_a126360.adjacency ^ (m+1)) OMA.S_oeis_a126360.ones) i
      - ∑ i : Fin 6, (Matrix.mulVec (OMA.S_oeis_a126360.adjacency ^ m) OMA.S_oeis_a126360.ones) i
  rw [OMA.AuxA126360.step m]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
