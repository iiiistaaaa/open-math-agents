import OMAReductions.R_oeis_a254041_R1_H1_R1

namespace OMA.Aux254041
open OMA.S_oeis_a254041

def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (k == 0 || p % (k+1) != 0) && noDiv p k

theorem noDiv_spec (p : ℕ) : ∀ k, noDiv p k = true → ∀ d, 2 ≤ d → d ≤ k → p % d ≠ 0
  | 0, _, d, h2, hk => by omega
  | k+1, h, d, h2, hk => by
    simp only [noDiv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_or_ge d (k+1) with hd | hd
    · exact noDiv_spec p k h.2 d h2 (by omega)
    · have hdk : d = k+1 := by omega
      subst hdk
      rcases h.1 with h0 | h0
      · omega
      · exact h0

def pc (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p (p-1)

theorem pc_spec (p : ℕ) (h : pc p = true) : p.Prime := by
  simp only [pc, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hm hd => ?_⟩
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · rcases m with _ | _ | m
    · rw [Nat.zero_dvd] at hd; omega
    · rfl
    · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) (noDiv_spec p (p-1) h.2 m h2 (by omega))

def sx (p : ℕ) : Bool := pc p && (pc (p-6) || pc (p+6))

theorem sx_spec (p : ℕ) (h : sx p = true) : IsA136207 p := by
  simp only [sx, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨pc_spec _ h.1, h.2.imp (pc_spec _) (pc_spec _)⟩

def search (n : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => (sx (2*n-k) && sx k) || search n k

theorem search_spec (n : ℕ) : ∀ k, k ≤ 2*n+1 → search n k = true →
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n
  | 0, _, h => by simp [search] at h
  | k+1, hk, h => by
    simp only [search, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨k, 2*n-k, sx_spec _ h2, sx_spec _ h1, by omega⟩
    · exact search_spec n k (by omega) h

theorem check : ∀ n < 301, n ≠ 5 → 4 < n → search n (2*n+1) = true := by
  decide +kernel

end OMA.Aux254041

theorem OMA.solution : OMA.R_oeis_a254041_R1_H1_R1.H2 := by
  intro n h300 h5 h4
  exact OMA.Aux254041.search_spec n (2*n+1) le_rfl (OMA.Aux254041.check n (by omega) h5 h4)
