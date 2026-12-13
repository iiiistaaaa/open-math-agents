import OMAReductions.R_oeis_a303363_R1_H1_R1

theorem OMA.a303363_pos_of (n x y c d : ℕ) (hxy : x ≤ y) (hcd : c ≤ d) (hc : 2 ∣ c)
    (h : x * (x + 1) / 2 + y * (y + 1) / 2 + 2 ^ c + 2 ^ d = n) : 0 < OMA.S_oeis_a303363.a n := by
  unfold OMA.S_oeis_a303363.a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, c, d), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have ex : 2 * (x * (x + 1) / 2) = x * (x + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self x))
  have ey : 2 * (y * (y + 1) / 2) = y * (y + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self y))
  have hC : 2 ^ c ≤ n := by
    rw [← h]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hD : 2 ^ d ≤ n := by
    rw [← h]
    exact Nat.le_add_left _ _
  have hX : x * (x + 1) / 2 ≤ n := by
    rw [← h]
    exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hY : y * (y + 1) / 2 ≤ n := by
    rw [← h]
    exact le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hx : x * x ≤ 2 * n := by nlinarith
  have hy : y * y ≤ 2 * n := by nlinarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hxy, hcd, hc, h⟩
  · exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hx)
  · exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hy)
  · exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two hC)
  · exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two hD)

theorem OMA.solution : OMA.R_oeis_a303363_R1_H1_R1.H2 := by
  intro n h41 hn2 h1
  interval_cases n
  · exact absurd rfl hn2
  · exact OMA.a303363_pos_of _ 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 3 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 1 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 3 4 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 3 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 3 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 4 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 2 3 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 1 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 0 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 0 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 1 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.a303363_pos_of _ 2 3 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
