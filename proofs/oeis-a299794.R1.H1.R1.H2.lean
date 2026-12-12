import OMAReductions.R_oeis_a299794_R1_H1_R1

namespace OMA.S_oeis_a299794

theorem le_of_sq' {x n : ℕ} (h : x ^ 2 ≤ n ^ 2) : x ≤ n := by
  by_contra hc
  push_neg at hc
  first
    | exact absurd h (not_le.mpr (Nat.pow_lt_pow_left hc two_ne_zero))
    | nlinarith [Nat.mul_le_mul (hc : n + 1 ≤ x) (hc : n + 1 ≤ x)]

theorem fin (n : ℕ) : Set.Finite {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))))
  rintro ⟨x, y, z, w⟩ ht
  simp only [Set.mem_setOf_eq, P] at ht
  obtain ⟨h, -⟩ := ht
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨le_of_sq' ?_, le_of_sq' ?_, le_of_sq' ?_, le_of_sq' ?_⟩ <;>
    linarith [h, Nat.zero_le (x ^ 2), Nat.zero_le (y ^ 2), Nat.zero_le (z ^ 2), Nat.zero_le (w ^ 2)]

theorem pos_of {n x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  unfold a
  rw [Set.ncard_pos (fin n)]
  exact ⟨(x, y, z, w), h⟩

theorem wit (n x y z w j k : ℕ) (h1 : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2) (h2 : y ≤ x) (h3 : z ≤ w)
    (h4 : x = 4 ^ j ∨ 2 * y = 4 ^ j) (h5 : x + 15 * y = 4 ^ k) : 0 < a n :=
  pos_of (n := n) (x := x) (y := y) (z := z) (w := w)
    ⟨h1, h2, h3, h4.imp (fun h => ⟨j, h⟩) (fun h => ⟨j, h⟩), ⟨k, h5⟩⟩

end OMA.S_oeis_a299794

theorem OMA.solution : OMA.R_oeis_a299794_R1_H1_R1.H2 := by
  intro n hn h100 h1
  have h2 : 2 ≤ n := by omega
  interval_cases n
  · exact OMA.S_oeis_a299794.wit _ 1 1 1 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 2 2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 0 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 2 4 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 1 4 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 4 4 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 4 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 7 7 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 5 8 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 8 8 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 3 12 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 6 12 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 7 12 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 0 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 12 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 6 16 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 6 18 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 0 12 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 5 20 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 12 18 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 1 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 12 20 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 8 23 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 7 25 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 11 24 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 4 16 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 5 28 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 10 28 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 20 23 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 16 16 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 8 32 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 23 25 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 18 30 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 16 32 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 4 29 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 16 34 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 20 33 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 28 28 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 12 39 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 9 41 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 34 2 8 25 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 20 32 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 28 35 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 22 40 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 4 41 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 32 32 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 9 48 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 17 47 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 10 50 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 12 48 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 19 44 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 20 50 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 17 52 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 20 52 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 23 52 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 41 41 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 40 43 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 28 48 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 20 53 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 11 61 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 39 44 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 64 0 0 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 0 63 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 40 50 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 19 64 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 48 48 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 11 68 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 32 62 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 28 65 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 24 64 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 12 72 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 40 62 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 48 53 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 34 2 46 50 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 27 72 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 38 68 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 20 73 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 64 0 0 48 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 28 76 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 41 71 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 56 61 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 0 20 80 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 45 72 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 18 84 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 36 79 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 44 76 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 34 2 19 80 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 23 87 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 32 85 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 64 64 4 16 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 13 92 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 0 42 84 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 23 92 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 48 80 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 4 4 56 79 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 1 41 89 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 1 0 70 70 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.S_oeis_a299794.wit _ 16 16 32 92 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
