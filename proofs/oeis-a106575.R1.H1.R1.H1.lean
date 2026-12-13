import OMAReductions.R_oeis_a106575_R1_H1_R1

namespace OMA.Aux106575b

def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => if n < d * d then true else if n % d = 0 then false else tdiv n f (d+1)

theorem tdiv_sound (n : ℕ) : ∀ f d, tdiv n f d = true → ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [tdiv] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [tdiv] at h
    by_cases h1 : n < d * d
    · have hm : d * d ≤ e * e := Nat.mul_le_mul hde hde
      exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_trans hm hen)) (Nat.lt_irrefl n)
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hde with h3 | h3
        · subst h3; exact h2
        · exact ih (d+1) h e h3 hen

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n n 2

theorem primeB_sound (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h3⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hsq' : n.minFac * n.minFac ≤ n := by
    have := hsq
    rw [pow_two] at this
    exact this
  exact tdiv_sound n n 2 h3 _ hmp.two_le hsq' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def findQ (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, q => (decide (q ≤ N) && primeB q && primeB (N - q)) || findQ N f (q+1)

theorem findQ_sound (N : ℕ) : ∀ f q, findQ N f q = true →
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = N := by
  intro f
  induction f with
  | zero => intro q h; simp [findQ] at h
  | succ f ih =>
    intro q h
    simp only [findQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨N - q, q, primeB_sound _ h3, primeB_sound _ h2, by omega⟩
    · exact ih (q+1) h

def checkAll : ℕ → Bool
  | 0 => true
  | k+1 => findQ ((2*(k+1))^2) 300 0 && checkAll k

theorem checkAll_sound : ∀ k, checkAll k = true → ∀ m, 0 < m → m ≤ k →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2 := by
  intro k
  induction k with
  | zero => intro _ m h1 h2; omega
  | succ k ih =>
    intro h m h1 h2
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · subst h3; exact findQ_sound _ 300 0 h.1
    · exact ih h.2 m h1 (by omega)

end OMA.Aux106575b

theorem OMA.solution : OMA.R_oeis_a106575_R1_H1_R1.H1 := by
  intro m hm hm0
  exact OMA.Aux106575b.checkAll_sound 150 (by decide +kernel) m hm0 hm
