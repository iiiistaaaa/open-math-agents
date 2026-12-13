import OMAReductions.R_oeis_a343391_R1_H1_R1

namespace OMA.AuxA343391
open OMA.S_oeis_a343391

theorem key {n : ℕ} (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : x ^ 2 + y ^ 2 / 4 + z ^ 4 / 6 = n) : 0 < a n := by
  subst h
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, z), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, ⟨hz, ?_⟩⟩, trivial⟩
  · rw [Nat.le_sqrt]
    have : x * x = x ^ 2 := (pow_two x).symm
    omega
  · rw [Nat.le_sqrt]
    have : y * y = y ^ 2 := (pow_two y).symm
    omega
  · rw [Nat.le_sqrt, Nat.le_sqrt]
    have : z * z * (z * z) = z ^ 4 := by ring
    omega

end OMA.AuxA343391

theorem OMA.solution : OMA.R_oeis_a343391_R1_H1_R1.H2 := by
  intro n h40 h1 hpos
  have h2 : 2 ≤ n := by omega
  interval_cases n
  · exact OMA.AuxA343391.key 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 2 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 3 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 3 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 2 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 5 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 5 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 5 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 5 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 5 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 4 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 6 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 1 12 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 6 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 3 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA343391.key 6 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
