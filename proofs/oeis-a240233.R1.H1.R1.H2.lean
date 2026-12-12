import OMAReductions.R_oeis_a240233_R1_H1_R1

namespace OMA.A240233Aux

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => if p < d * d then true else (decide (p % d ≠ 0) && noDiv p f (d+1))

def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p 200 2

theorem noDiv_spec (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → p % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m h1 h2
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      exact absurd (lt_of_le_of_lt (le_trans this h2) hlt) (lt_irrefl _)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact h.1
      · exact ih (d+1) h.2 m h3 h2

theorem isPrimeB_spec (p : ℕ) (h : isPrimeB p = true) : Nat.Prime p := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hm2 : 2 ≤ Nat.minFac p := (Nat.minFac_prime (by omega)).two_le
  have hsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : Nat.minFac p * Nat.minFac p ≤ p := by simpa [pow_two] using hsq
  exact noDiv_spec p 200 2 hnd (Nat.minFac p) hm2 hsq'
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def findP (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => (isPrimeB p && isPrimeB (p + 6*n) && isPrimeB (p + 12*n)) || findP n f (p+1)

theorem findP_spec (n : ℕ) : ∀ f p, findP n f p = true →
    ∃ q, Nat.Prime q ∧ Nat.Prime (q + 6*n) ∧ Nat.Prime (q + 12*n) := by
  intro f
  induction f with
  | zero => intro p h; simp [findP] at h
  | succ f ih =>
    intro p h
    simp only [findP, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨p, isPrimeB_spec _ h1, isPrimeB_spec _ h2, isPrimeB_spec _ h3⟩
    · exact ih _ h

def allFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | s, k+1 => findP s 2000 2 && allFrom (s+1) k

theorem allFrom_spec : ∀ k s, allFrom s k = true → ∀ n, s ≤ n → n < s + k →
    ∃ q, Nat.Prime q ∧ Nat.Prime (q + 6*n) ∧ Nat.Prime (q + 12*n) := by
  intro k
  induction k with
  | zero => intro s _ n h1 h2; omega
  | succ k ih =>
    intro s h n h1 h2
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact findP_spec s 2000 2 h.1
    · exact ih (s+1) h.2 n h3 (by omega)

theorem c1 : allFrom 2 250 = true := by decide +kernel
theorem c2 : allFrom 252 250 = true := by decide +kernel
theorem c3 : allFrom 502 250 = true := by decide +kernel
theorem c4 : allFrom 752 249 = true := by decide +kernel

end OMA.A240233Aux

theorem OMA.solution : OMA.R_oeis_a240233_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a240233_R1_H1_R1.H2
  intro n hn h1000 hne1
  by_cases ha : n < 252
  · exact OMA.A240233Aux.allFrom_spec 250 2 OMA.A240233Aux.c1 n (by omega) (by omega)
  by_cases hb : n < 502
  · exact OMA.A240233Aux.allFrom_spec 250 252 OMA.A240233Aux.c2 n (by omega) (by omega)
  by_cases hc : n < 752
  · exact OMA.A240233Aux.allFrom_spec 250 502 OMA.A240233Aux.c3 n (by omega) (by omega)
  · exact OMA.A240233Aux.allFrom_spec 249 752 OMA.A240233Aux.c4 n (by omega) (by omega)
