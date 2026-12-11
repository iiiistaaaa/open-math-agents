import OMAReductions.R_oeis_a008621_R1_H1_R1

namespace OMA.AuxA008621

def trialOK (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (k < 2) || decide (p ≤ k) || decide (p % k ≠ 0)) && trialOK p k

theorem trialOK_spec (p : ℕ) : ∀ k, trialOK p k = true → ∀ d, d < k → 2 ≤ d → d < p → p % d ≠ 0 := by
  intro k
  induction k with
  | zero => intro _ d hd; omega
  | succ k ih =>
    intro h d hd h2 hp
    simp only [trialOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2'⟩ := h
    by_cases hdk : d < k
    · exact ih h2' d hdk h2 hp
    · have hdk' : d = k := by omega
      subst hdk'
      rcases h1 with (h1 | h1) | h1
      · omega
      · omega
      · exact h1

theorem prime_of_trialOK (p : ℕ) (h2 : 2 ≤ p) (hp : p < 301 * 301)
    (h : trialOK p 301 = true) : p.Prime := by
  by_contra hnp
  have hp0 : 0 < p := by omega
  have hsq := Nat.minFac_sq_le_self hp0 hnp
  have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hm2 := hmp.two_le
  have hdvd := Nat.minFac_dvd p
  have hlt : Nat.minFac p < 301 := by nlinarith
  have hlt2 : Nat.minFac p < p := by nlinarith
  apply trialOK_spec p 301 h _ hlt hm2 hlt2
  first
    | exact Nat.mod_eq_zero_of_dvd hdvd
    | exact (Nat.dvd_iff_mod_eq_zero).mp hdvd
    | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)

def existsPrimeIn (a : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => (decide (2 ≤ a + j + 1) && trialOK (a + j + 1) 301) || existsPrimeIn a j

theorem existsPrimeIn_spec (a : ℕ) : ∀ j, existsPrimeIn a j = true →
    ∃ p, a < p ∧ p ≤ a + j ∧ 2 ≤ p ∧ trialOK p 301 = true := by
  intro j
  induction j with
  | zero => intro h; simp [existsPrimeIn] at h
  | succ j ih =>
    intro h
    simp only [existsPrimeIn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨a + j + 1, by omega, by omega, h1, h2⟩
    · obtain ⟨p, hp1, hp2, hp3, hp4⟩ := ih h
      exact ⟨p, hp1, by omega, hp3, hp4⟩

def allOK : ℕ → Bool
  | 0 => true
  | m+1 => (decide (m + 1 ≤ 1) || existsPrimeIn ((m + 1) * (m + 1)) m) && allOK m

theorem allOK_spec : ∀ k, allOK k = true → ∀ n, n ≤ k → 2 ≤ n →
    existsPrimeIn (n * n) (n - 1) = true := by
  intro k
  induction k with
  | zero => intro _ n hn h2; omega
  | succ k ih =>
    intro h n hn h2
    simp only [allOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2'⟩ := h
    by_cases hnk : n ≤ k
    · exact ih h2' n hnk h2
    · have hn' : n = k + 1 := by omega
      subst hn'
      rcases h1 with h1 | h1
      · omega
      · simp only [Nat.add_sub_cancel]
        exact h1

theorem check : allOK 300 = true := by decide +kernel

end OMA.AuxA008621

theorem OMA.solution : OMA.R_oeis_a008621_R1_H1_R1.H2 := by
  intro n hn h1
  have h := OMA.AuxA008621.allOK_spec 300 OMA.AuxA008621.check n hn (by omega)
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := OMA.AuxA008621.existsPrimeIn_spec _ _ h
  have hs : n * n ≤ 300 * 300 := Nat.mul_le_mul hn hn
  refine ⟨p, OMA.AuxA008621.prime_of_trialOK p hp3 ?_ hp4, ?_, ?_⟩
  · generalize n * n = s at hs hp2
    omega
  · rw [sq]
    exact hp1
  · rw [show n * (n + 1) = n * n + n by ring]
    generalize n * n = s at *
    omega
