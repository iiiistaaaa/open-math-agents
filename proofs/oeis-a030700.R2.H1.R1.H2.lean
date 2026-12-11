import OMAReductions.R_oeis_a030700_R2_H1_R1

namespace A030700Aux

def zeroFrom : ℕ → ℕ → Bool
  | _, 0 => false
  | x, fuel+1 => (Nat.beq (x % 10) 0 && Nat.ble 10 x) || zeroFrom (x / 10) fuel

theorem zeroFrom_sound : ∀ fuel x, zeroFrom x fuel = true → 0 ∈ Nat.digits 10 x
  | 0, x, h => by simp [zeroFrom] at h
  | fuel+1, x, h => by
    simp only [zeroFrom, Bool.or_eq_true, Bool.and_eq_true] at h
    have key : ∀ y : ℕ, y ≠ 0 → Nat.digits 10 y = y % 10 :: Nat.digits 10 (y / 10) :=
      fun y hy => Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hy)
    rcases h with ⟨h1, h2⟩ | h
    · have e := Nat.eq_of_beq_eq_true h1
      have l := Nat.le_of_ble_eq_true h2
      rw [key x (by omega), e]
      simp
    · have ih := zeroFrom_sound fuel (x / 10) h
      have hx : x / 10 ≠ 0 := by
        intro h0
        rw [h0] at ih
        simp at ih
      rw [key x (by omega)]
      exact List.mem_cons_of_mem _ ih

def allFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k+1 => zeroFrom (3 ^ n) 500 && allFrom (n + 1) k

theorem allFrom_sound : ∀ k n, allFrom n k = true →
    ∀ m, n ≤ m → m < n + k → zeroFrom (3 ^ m) 500 = true
  | 0, n, _, m, h1, h2 => by omega
  | k+1, n, h, m, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e
      exact h.1
    · exact allFrom_sound k (n + 1) h.2 m (by omega) (by omega)

def allChunks : ℕ → ℕ → Bool
  | _, 0 => true
  | n, c+1 => allFrom n 1000 && allChunks (n + 1000) c

theorem allChunks_sound : ∀ c n, allChunks n c = true →
    ∀ m, n ≤ m → m < n + 1000 * c → zeroFrom (3 ^ m) 500 = true
  | 0, n, _, m, h1, h2 => by omega
  | c+1, n, h, m, h1, h2 => by
    simp only [allChunks, Bool.and_eq_true] at h
    by_cases hm : m < n + 1000
    · exact allFrom_sound 1000 n h.1 m h1 hm
    · exact allChunks_sound c (n + 1000) h.2 m (by omega) (by omega)

end A030700Aux

theorem OMA.solution : OMA.R_oeis_a030700_R2_H1_R1.H2 := by
  unfold OMA.R_oeis_a030700_R2_H1_R1.H2
  intro n h1 h2
  apply A030700Aux.zeroFrom_sound 500
  have hall : A030700Aux.allChunks 69 30 = true := by decide +kernel
  exact A030700Aux.allChunks_sound 30 69 hall n (by omega) (by omega)
