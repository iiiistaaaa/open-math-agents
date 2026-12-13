import OMAReductions.R_oeis_a065382_R2

namespace OMA.Aux65382

def td : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, m, n => if n < m * m then true else if n % m = 0 then false else td f (m+1) n

theorem td_spec : ∀ f m n, td f m n = true → (∀ d, 2 ≤ d → d < m → ¬ d ∣ n) →
    ∀ d, 2 ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero => intro m n h; simp [td] at h
  | succ f ih =>
    intro m n h hm d hd hdn
    simp only [td] at h
    by_cases h1 : n < m * m
    · apply hm d hd
      by_contra hc
      have hc' : m ≤ d := Nat.le_of_not_lt hc
      have := Nat.mul_le_mul hc' hc'
      exact lt_irrefl n (lt_of_lt_of_le h1 (le_trans this hdn))
    · rw [if_neg h1] at h
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg h2] at h
        refine ih (m+1) n h ?_ d hd hdn
        intro e he hem hed
        rcases (show e < m ∨ e = m by omega) with h3 | h3
        · exact hm e he h3 hed
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hed)

theorem prime_of_td (n : ℕ) (h2 : 2 ≤ n) (h : td 200 2 n = true) : n.Prime := by
  have key := td_spec 200 2 n h (fun d hd hd2 => absurd hd2 (by omega))
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  exact key n.minFac hp.two_le (by rw [← sq]; exact hm) (Nat.minFac_dvd n)

def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, n, a, T =>
    if 2 ≤ n ∧ td 200 2 n = true then
      (decide ((n - a) * (n - a - 1) ≤ 2 * a) && (decide (T ≤ n) || walk k (n+1) n T))
    else walk k (n+1) a T

theorem walk_spec : ∀ k n a T, walk k n a T = true → ∀ p, a ≤ p → p < T →
    ∃ r, r.Prime ∧ p < r ∧ (r-p)*(r-p-1) ≤ 2*p := by
  intro k
  induction k with
  | zero => intro n a T h; simp [walk] at h
  | succ k ih =>
    intro n a T h p hap hpT
    simp only [walk] at h
    by_cases hn : 2 ≤ n ∧ td 200 2 n = true
    · rw [if_pos hn] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨hg, hT⟩ := h
      by_cases hpn : p < n
      · refine ⟨n, prime_of_td n hn.1 hn.2, hpn, ?_⟩
        have h1 : n - p ≤ n - a := by omega
        have h2 : n - p - 1 ≤ n - a - 1 := by omega
        have := Nat.mul_le_mul h1 h2
        exact le_trans this (le_trans hg (by omega))
      · rcases hT with hT | hT
        · omega
        · exact ih (n+1) n T hT p (by omega) hpT
    · rw [if_neg hn] at h
      exact ih (n+1) a T h p hap hpT

theorem w0 : walk 1100 2 2 1000 = true := by decide +kernel
theorem w1 : walk 1100 1000 1000 2000 = true := by decide +kernel
theorem w2 : walk 1100 2000 2000 3000 = true := by decide +kernel
theorem w3 : walk 1100 3000 3000 4000 = true := by decide +kernel
theorem w4 : walk 1100 4000 4000 5000 = true := by decide +kernel
theorem w5 : walk 1100 5000 5000 6000 = true := by decide +kernel
theorem w6 : walk 1100 6000 6000 7000 = true := by decide +kernel
theorem w7 : walk 1100 7000 7000 8000 = true := by decide +kernel
theorem w8 : walk 1100 8000 8000 9000 = true := by decide +kernel
theorem w9 : walk 1100 9000 9000 10000 = true := by decide +kernel
theorem w10 : walk 1100 10000 10000 11000 = true := by decide +kernel
theorem w11 : walk 1100 11000 11000 12000 = true := by decide +kernel

theorem cover (p : ℕ) (h2 : 2 ≤ p) (h : p < 12000) :
    ∃ r, r.Prime ∧ p < r ∧ (r-p)*(r-p-1) ≤ 2*p := by
  by_cases c : p < 1000
  · exact walk_spec _ _ _ _ w0 p h2 c
  by_cases c1 : p < 2000
  · exact walk_spec _ _ _ _ w1 p (by omega) c1
  by_cases c2 : p < 3000
  · exact walk_spec _ _ _ _ w2 p (by omega) c2
  by_cases c3 : p < 4000
  · exact walk_spec _ _ _ _ w3 p (by omega) c3
  by_cases c4 : p < 5000
  · exact walk_spec _ _ _ _ w4 p (by omega) c4
  by_cases c5 : p < 6000
  · exact walk_spec _ _ _ _ w5 p (by omega) c5
  by_cases c6 : p < 7000
  · exact walk_spec _ _ _ _ w6 p (by omega) c6
  by_cases c7 : p < 8000
  · exact walk_spec _ _ _ _ w7 p (by omega) c7
  by_cases c8 : p < 9000
  · exact walk_spec _ _ _ _ w8 p (by omega) c8
  by_cases c9 : p < 10000
  · exact walk_spec _ _ _ _ w9 p (by omega) c9
  by_cases c10 : p < 11000
  · exact walk_spec _ _ _ _ w10 p (by omega) c10
  exact walk_spec _ _ _ _ w11 p (by omega) h

end OMA.Aux65382

theorem OMA.solution : OMA.R_oeis_a065382_R2.H1 := by
  unfold OMA.R_oeis_a065382_R2.H1
  intro p q hp hq hpq hno hrec hg
  rcases Nat.lt_or_ge (2*p) ((q-p)*(q-p-1)) with hc | hc
  · exfalso
    have hb : (q-p)*(q-p-1) ≤ 154*153 := Nat.mul_le_mul hg (by omega)
    have hpT : p < 12000 := by omega
    obtain ⟨r, hr, hpr, hrb⟩ := OMA.Aux65382.cover p hp.two_le hpT
    have hqr : q ≤ r := by
      by_contra h
      exact hno r hpr (by omega) hr
    have h1 : q - p ≤ r - p := by omega
    have := Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1)
    exact absurd (lt_of_lt_of_le hc (le_trans this hrb)) (lt_irrefl _)
  · exact hc
