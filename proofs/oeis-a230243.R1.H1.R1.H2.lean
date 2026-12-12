import OMAReductions.R_oeis_a230243_R1_H1_R1

namespace OMA.Aux230243

def trial (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, d => if m < d * d then true else if m % d = 0 then false else trial m fuel (d+1)

theorem trial_sound (m : ℕ) (hm : 2 ≤ m) : ∀ fuel d, trial m fuel d = true → 2 ≤ d →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ m) → m.Prime := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ f ih =>
    intro d h hd hk
    simp only [trial] at h
    by_cases h1 : m < d * d
    · by_contra hnp
      have hpos : 0 < m := by omega
      have hsq := Nat.minFac_sq_le_self hpos hnp
      have hmin : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
      have h2le := hmin.two_le
      have hlt : Nat.minFac m < d := by
        by_contra hc
        push_neg at hc
        have : d * d ≤ Nat.minFac m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
        exact absurd (lt_of_lt_of_le h1 (le_trans this hsq)) (lt_irrefl m)
      exact hk _ h2le hlt (Nat.minFac_dvd m)
    · rw [if_neg h1] at h
      by_cases h2 : m % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        exact ih (d+1) h (by omega) (by
          intro k hk2 hkd hdvd
          rcases Nat.lt_or_ge k d with hlt | hge
          · exact hk k hk2 hlt hdvd
          · have : k = d := by omega
            subst this
            exact h2 (Nat.mod_eq_zero_of_dvd hdvd))

def isPr (m : ℕ) : Bool := decide (2 ≤ m) && trial m 1100 2

theorem isPr_sound {m : ℕ} (h : isPr m = true) : m.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  exact trial_sound m h.1 1100 2 h.2 le_rfl (by intro k hk1 hk2 _; omega)

def good (n p : ℕ) : Bool := isPr p && isPr (3*p+8) && isPr ((p-1)*n+1)

def check (n : ℕ) : Bool := (List.range n).any (fun p => good n p)

theorem check_sound {n : ℕ} (h : check n = true) :
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (3 * p + 8).Prime ∧ ((p - 1) * n + 1).Prime := by
  simp only [check, List.any_eq_true, List.mem_range] at h
  obtain ⟨p, hp, hg⟩ := h
  simp only [good, Bool.and_eq_true] at hg
  exact ⟨p, hp, isPr_sound hg.1.1, isPr_sound hg.1.2, isPr_sound hg.2⟩

theorem c0 : ∀ n, n < 100 → check (n + 6) = true := by decide +kernel
theorem c1 : ∀ n, n < 100 → check (n + 106) = true := by decide +kernel
theorem c2 : ∀ n, n < 100 → check (n + 206) = true := by decide +kernel
theorem c3 : ∀ n, n < 100 → check (n + 306) = true := by decide +kernel
theorem c4 : ∀ n, n < 100 → check (n + 406) = true := by decide +kernel
theorem c5 : ∀ n, n < 100 → check (n + 506) = true := by decide +kernel
theorem c6 : ∀ n, n < 100 → check (n + 606) = true := by decide +kernel
theorem c7 : ∀ n, n < 100 → check (n + 706) = true := by decide +kernel
theorem c8 : ∀ n, n < 100 → check (n + 806) = true := by decide +kernel
theorem c9 : ∀ n, n < 99 → check (n + 906) = true := by decide +kernel

theorem check_all (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 1004) : check n = true := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  by_cases a0 : k < 100
  · exact c0 k a0
  by_cases a1 : k < 200
  · have := c1 (k - 100) (by omega); rwa [show k - 100 + 106 = k + 6 by omega] at this
  by_cases a2 : k < 300
  · have := c2 (k - 200) (by omega); rwa [show k - 200 + 206 = k + 6 by omega] at this
  by_cases a3 : k < 400
  · have := c3 (k - 300) (by omega); rwa [show k - 300 + 306 = k + 6 by omega] at this
  by_cases a4 : k < 500
  · have := c4 (k - 400) (by omega); rwa [show k - 400 + 406 = k + 6 by omega] at this
  by_cases a5 : k < 600
  · have := c5 (k - 500) (by omega); rwa [show k - 500 + 506 = k + 6 by omega] at this
  by_cases a6 : k < 700
  · have := c6 (k - 600) (by omega); rwa [show k - 600 + 606 = k + 6 by omega] at this
  by_cases a7 : k < 800
  · have := c7 (k - 700) (by omega); rwa [show k - 700 + 706 = k + 6 by omega] at this
  by_cases a8 : k < 900
  · have := c8 (k - 800) (by omega); rwa [show k - 800 + 806 = k + 6 by omega] at this
  · have := c9 (k - 900) (by omega); rwa [show k - 900 + 906 = k + 6 by omega] at this

end OMA.Aux230243

theorem OMA.solution : OMA.R_oeis_a230243_R1_H1_R1.H2 := by
  intro n h4 h1004 h5
  exact OMA.Aux230243.check_sound (OMA.Aux230243.check_all n (by omega) h1004)
