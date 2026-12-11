import OMAReductions.R_oeis_a240130_R1_H1_R1

namespace OMA.A240130aux

def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | fuel+1, d => if n < d * d then true else if n % d = 0 then false else trial n fuel (d+1)

theorem trial_sound (n : ℕ) : ∀ fuel d, trial n fuel d = true →
    ∀ m, d ≤ m → m * m ≤ n → n % m ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d h m hdm hmm
    rw [trial] at h
    have h1 : n < d * d := of_decide_eq_true h
    have hdd := Nat.mul_le_mul hdm hdm
    exact absurd (lt_of_lt_of_le h1 (le_trans hdd hmm)) (lt_irrefl _)
  | succ f ih =>
    intro d h m hdm hmm
    have hdd := Nat.mul_le_mul hdm hdm
    by_cases h1 : n < d * d
    · exact absurd (lt_of_lt_of_le h1 (le_trans hdd hmm)) (lt_irrefl _)
    · by_cases h2 : n % d = 0
      · rw [trial, if_neg h1, if_pos h2] at h
        exact absurd h (by decide)
      · rw [trial, if_neg h1, if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2
        · exact ih (d+1) h m hlt hmm

theorem trial_complete (n : ℕ) : ∀ fuel d, n < (d + fuel) * (d + fuel) →
    (∀ m, d ≤ m → m * m ≤ n → n % m ≠ 0) → trial n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hb _
    rw [trial]
    exact decide_eq_true (by simpa using hb)
  | succ f ih =>
    intro d hb hm
    by_cases h1 : n < d * d
    · rw [trial, if_pos h1]
    · have h2 : ¬ n % d = 0 := hm d le_rfl (Nat.le_of_not_lt h1)
      rw [trial, if_neg h1, if_neg h2]
      apply ih (d+1)
      · have : d + 1 + f = d + (f + 1) := by omega
        rw [this]; exact hb
      · intro m hm1 hm2
        exact hm m (by omega) hm2

def isP (n : ℕ) : Bool := decide (2 ≤ n) && trial n 520 2

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  rw [sq] at hsq
  exact trial_sound n 520 2 h.2 (Nat.minFac n) hm.two_le hsq
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem isP_complete (p : ℕ) (hp : p.Prime) (h500 : p ≤ 500) : isP p = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, trial_complete p 520 2 (by nlinarith) ?_⟩
  intro m hm2 hmm hmod
  have hd : m ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd m hd with h | h
  · omega
  · subst h
    nlinarith

theorem table : ∀ p, p < 501 → isP p = true → p ≠ 2 →
    ∃ k, k < 140 ∧ isP (p ^ 2 + k ^ 2) = true := by
  decide +kernel

end OMA.A240130aux

theorem OMA.solution : OMA.R_oeis_a240130_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a240130_R1_H1_R1.H2
  intro p hp h500 h2
  obtain ⟨k, _, hk⟩ := OMA.A240130aux.table p (by omega) (OMA.A240130aux.isP_complete p hp h500) h2
  exact ⟨k, OMA.A240130aux.isP_sound _ hk⟩
