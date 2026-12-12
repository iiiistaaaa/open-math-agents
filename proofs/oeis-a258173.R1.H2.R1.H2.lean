import OMAReductions.R_oeis_a258173_R1_H2_R1

namespace OMA.Aux_a258173
open OMA.S_oeis_a258173

theorem w0 (k : ℕ) : walk 0 k false = 1 := by
  induction k with
  | zero => rw [walk.eq_1]
  | succ k ih => rw [walk.eq_3]; simp [ih]

theorem wA (n k : ℕ) : walk (n+1) k false = ∑ j ∈ Finset.range (k+1), walk n (j+1) true := by
  induction k with
  | zero => rw [walk.eq_2]; simp
  | succ k ih =>
    rw [walk.eq_4, Finset.sum_range_succ, ← ih]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact Nat.add_comm _ _

theorem wB (n : ℕ) : ∀ k : ℕ, table n k = walk n (k+1) true := by
  induction n with
  | zero =>
    intro k
    rw [table.eq_1, walk.eq_3, w0]
    simp
  | succ n ih =>
    intro k
    simp only [table.eq_2, ih]
    rw [walk.eq_4, wA]
    simp

end OMA.Aux_a258173

theorem OMA.solution : OMA.R_oeis_a258173_R1_H2_R1.H2 := by
  intro n hn _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [OMA.S_oeis_a258173.a, Nat.add_sub_cancel]
  rw [OMA.S_oeis_a258173.walk.eq_2, OMA.Aux_a258173.wB]
