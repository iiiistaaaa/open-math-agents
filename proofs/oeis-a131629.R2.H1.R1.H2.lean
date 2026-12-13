import OMAReductions.R_oeis_a131629_R2_H1_R1

namespace OMA.A131629Aux

def has3 : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, n => (n % 10 == 3) || has3 f (n / 10)

theorem has3_spec : ∀ f n : ℕ, has3 f (n % 10 ^ f) = true → 3 ∈ Nat.digits 10 n
  | 0, n, h => by simp [has3] at h
  | f+1, n, h => by
    simp only [has3, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [pow_succ' 10 f, Nat.mod_mul_right_mod] at h
      have hn : n ≠ 0 := by
        rintro rfl
        simp at h
      rw [Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero hn)]
      simp [h]
    · rw [pow_succ' 10 f, Nat.mod_mul_right_div_self] at h
      have h' := has3_spec f (n / 10) h
      have hn : n ≠ 0 := by
        rintro rfl
        simp at h'
      rw [Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero hn)]
      exact List.mem_cons_of_mem _ h'

def checkRange : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, k => has3 200 (3 ^ k % 10 ^ 200) && checkRange m (k+1)

theorem checkRange_spec : ∀ m k, checkRange m k = true → ∀ i, i < m →
    has3 200 (3 ^ (k + i) % 10 ^ 200) = true
  | 0, k, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m+1, k, h, i, hi => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := checkRange_spec m (k+1) h.2 i (by omega)
      rw [show k + (i+1) = k + 1 + i by omega]
      exact this

theorem use (m s : ℕ) (hc : checkRange m s = true) (k : ℕ) (h1 : s ≤ k) (h2 : k < s + m) :
    has3 200 (3 ^ k % 10 ^ 200) = true := by
  have := checkRange_spec m s hc (k - s) (by omega)
  rw [show s + (k - s) = k by omega] at this
  exact this

set_option maxHeartbeats 0 in
theorem c0 : checkRange 1000 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c1 : checkRange 1000 1085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c2 : checkRange 1000 2085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c3 : checkRange 1000 3085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c4 : checkRange 1000 4085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c5 : checkRange 1000 5085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c6 : checkRange 1000 6085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c7 : checkRange 1000 7085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c8 : checkRange 1000 8085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c9 : checkRange 1000 9085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c10 : checkRange 1000 10085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c11 : checkRange 1000 11085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c12 : checkRange 1000 12085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c13 : checkRange 1000 13085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c14 : checkRange 1000 14085 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c15 : checkRange 916 15085 = true := by decide +kernel

end OMA.A131629Aux

theorem OMA.solution : OMA.R_oeis_a131629_R2_H1_R1.H2 := by
  show ∀ k : ℕ, 84 < k → k ≤ 16000 → 3 ∈ Nat.digits 10 (3 ^ k)
  intro k hk1 hk2
  apply OMA.A131629Aux.has3_spec 200
  by_cases b0 : k < 1085
  · exact OMA.A131629Aux.use 1000 85 OMA.A131629Aux.c0 k (by omega) (by omega)
  by_cases b1 : k < 2085
  · exact OMA.A131629Aux.use 1000 1085 OMA.A131629Aux.c1 k (by omega) (by omega)
  by_cases b2 : k < 3085
  · exact OMA.A131629Aux.use 1000 2085 OMA.A131629Aux.c2 k (by omega) (by omega)
  by_cases b3 : k < 4085
  · exact OMA.A131629Aux.use 1000 3085 OMA.A131629Aux.c3 k (by omega) (by omega)
  by_cases b4 : k < 5085
  · exact OMA.A131629Aux.use 1000 4085 OMA.A131629Aux.c4 k (by omega) (by omega)
  by_cases b5 : k < 6085
  · exact OMA.A131629Aux.use 1000 5085 OMA.A131629Aux.c5 k (by omega) (by omega)
  by_cases b6 : k < 7085
  · exact OMA.A131629Aux.use 1000 6085 OMA.A131629Aux.c6 k (by omega) (by omega)
  by_cases b7 : k < 8085
  · exact OMA.A131629Aux.use 1000 7085 OMA.A131629Aux.c7 k (by omega) (by omega)
  by_cases b8 : k < 9085
  · exact OMA.A131629Aux.use 1000 8085 OMA.A131629Aux.c8 k (by omega) (by omega)
  by_cases b9 : k < 10085
  · exact OMA.A131629Aux.use 1000 9085 OMA.A131629Aux.c9 k (by omega) (by omega)
  by_cases b10 : k < 11085
  · exact OMA.A131629Aux.use 1000 10085 OMA.A131629Aux.c10 k (by omega) (by omega)
  by_cases b11 : k < 12085
  · exact OMA.A131629Aux.use 1000 11085 OMA.A131629Aux.c11 k (by omega) (by omega)
  by_cases b12 : k < 13085
  · exact OMA.A131629Aux.use 1000 12085 OMA.A131629Aux.c12 k (by omega) (by omega)
  by_cases b13 : k < 14085
  · exact OMA.A131629Aux.use 1000 13085 OMA.A131629Aux.c13 k (by omega) (by omega)
  by_cases b14 : k < 15085
  · exact OMA.A131629Aux.use 1000 14085 OMA.A131629Aux.c14 k (by omega) (by omega)
  exact OMA.A131629Aux.use 916 15085 OMA.A131629Aux.c15 k (by omega) (by omega)
