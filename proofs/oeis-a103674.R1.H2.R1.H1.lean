import OMAReductions.R_oeis_a103674_R1_H2_R1

namespace OMA.A103674Aux

def chk (N : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (N / 2 ^ k % 2048 == 1441) || chk N k

theorem chk_sound (N m : ℕ) : chk N m = true → ∃ k, N / 2 ^ k % 2048 = 1441 := by
  induction m with
  | zero => simp [chk]
  | succ k ih =>
    intro h
    simp only [chk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨k, h⟩
    · exact ih h

theorem key (N k : ℕ) (h : N / 2 ^ k % 2048 = 1441) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 N).reverse := by
  obtain ⟨r, hr⟩ : ∃ r, r = N % 2 ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = N / 2 ^ k := ⟨_, rfl⟩
  have hN : N = r + 2 ^ k * q := by rw [hr, hq]; exact (Nat.mod_add_div N (2 ^ k)).symm
  rw [← hq] at h
  have hq2 : q = 1441 + 2048 * (q / 2048) := by omega
  have hrlt : r < 2 ^ k := by rw [hr]; exact Nat.mod_lt _ (by positivity)
  have hpos : 0 < 2 ^ k := by positivity
  have hlen : (Nat.digits 2 (r + 2 ^ k)).length = k + 1 := by
    rw [Nat.digits_len 2 _ (by norm_num) (by omega)]
    congr 1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]; omega
  have h720 : (Nat.digits 2 720).length = 10 := by
    have hl : Nat.log 2 720 = 9 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [Nat.digits_len 2 720 (by norm_num) (by norm_num), hl]
  have hN' : N = (r + 2 ^ k) + 2 ^ (Nat.digits 2 (r + 2 ^ k)).length
      * (720 + 2 ^ (Nat.digits 2 720).length * (q / 2048)) := by
    rw [hlen, h720, hN, show 2 ^ k * q = 2 ^ k * (1441 + 2048 * (q / 2048)) from congrArg _ hq2]
    ring
  rw [hN', ← Nat.digits_append_digits (by norm_num), ← Nat.digits_append_digits (by norm_num)]
  simp only [List.reverse_append]
  exact List.infix_append _ _ _

end OMA.A103674Aux

theorem OMA.solution : OMA.R_oeis_a103674_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  obtain ⟨k, hk⟩ := OMA.A103674Aux.chk_sound _ _
    (show OMA.A103674Aux.chk (Nat.factorial 1501) 13700 = true by decide +kernel)
  exact OMA.A103674Aux.key _ k hk
