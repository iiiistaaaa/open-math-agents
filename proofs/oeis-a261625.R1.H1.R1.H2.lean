import OMAReductions.R_oeis_a261625_R1_H1_R1

namespace OMA.Aux261625

def trialOK (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, d => if m < d*d then true else if m % d = 0 then false else trialOK m fuel (d+1)

theorem trialOK_sound (m : ℕ) : ∀ fuel d, trialOK m fuel d = true →
    ∀ k, d ≤ k → k*k ≤ m → ¬ k ∣ m := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trialOK] at h
  | succ f ih =>
    intro d h k hdk hkk hkd
    simp only [trialOK] at h
    by_cases h1 : m < d*d
    · have := lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul hdk hdk) hkk)
      exact absurd this (lt_irrefl m)
    · rw [if_neg h1] at h
      by_cases h2 : m % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdk with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hkd)
        · exact ih (d+1) h k h3 hkk hkd

def isP (m : ℕ) : Bool := decide (2 ≤ m) && trialOK m m 2

theorem isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp := Nat.minFac_prime (show m ≠ 1 by omega)
  exact trialOK_sound m m 2 ht m.minFac hmp.two_le (by rw [pow_two] at hsq; exact hsq) (Nat.minFac_dvd m)

def findA (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => (decide (p ≤ n) && isP p && isP ((p-1)*n+1)) || findA n f (p+1)

theorem findA_sound (n : ℕ) : ∀ f p, findA n f p = true →
    ∃ q : ℕ, q.Prime ∧ q ≤ n ∧ ((q - 1) * n + 1).Prime := by
  intro f
  induction f with
  | zero => intro p h; simp [findA] at h
  | succ f ih =>
    intro p h
    simp only [findA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨p, isP_sound _ h2, h1, isP_sound _ h3⟩
    · exact ih (p+1) h

def checkAll : ℕ → Bool
  | 0 => true
  | n+1 => (decide (n+1 ≤ 2) || findA (n+1) (n+1) 2) && checkAll n

theorem checkAll_sound : ∀ N, checkAll N = true → ∀ n, 2 < n → n ≤ N →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ ((p - 1) * n + 1).Prime := by
  intro N
  induction N with
  | zero => intro _ n h1 h2; omega
  | succ N ih =>
    intro h n h1 h2
    simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h3, h4⟩ := h
    rcases Nat.eq_or_lt_of_le h2 with h5 | h5
    · subst h5
      rcases h3 with h3 | h3
      · omega
      · exact findA_sound _ _ _ h3
    · exact ih h4 n h1 (by omega)

end OMA.Aux261625

theorem OMA.solution : OMA.R_oeis_a261625_R1_H1_R1.H2 := by
  intro n h1 h2 h3
  have hc : OMA.Aux261625.checkAll 1001 = true := by decide +kernel
  exact OMA.Aux261625.checkAll_sound 1001 hc n (by omega) h2
