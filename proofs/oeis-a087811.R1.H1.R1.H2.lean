import OMAReductions.R_oeis_a087811_R1_H1_R1

namespace OMA.A087811Aux

def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, d => if p < d * d then true else if p % d = 0 then false else trial p fuel (d+1)

theorem trial_sound (p : ℕ) : ∀ fuel d, 2 ≤ d → (∀ m, 2 ≤ m → m < d → ¬ m ∣ p) →
    trial p fuel d = true → ∀ m, 2 ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; simp [trial] at h
  | succ k ih =>
    intro d hd hlt h m hm hmm
    rw [trial] at h
    by_cases h1 : p < d * d
    · apply hlt m hm
      by_contra hc
      push_neg at hc
      have : d * d ≤ m * m := Nat.mul_le_mul hc hc
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        apply ih (d+1) (by omega) _ h m hm hmm
        intro m' hm' hm'd
        rcases Nat.lt_or_ge m' d with h3 | h3
        · exact hlt m' hm' h3
        · have e : m' = d := by omega
          rw [e]
          intro hdv
          exact h2 (Nat.mod_eq_zero_of_dvd hdv)

theorem prime_of_trial (p : ℕ) (hp : 2 ≤ p) (h : trial p 300 2 = true) : p.Prime := by
  by_contra hnp
  have h1 := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  exact trial_sound p 300 2 le_rfl (fun m hm hm2 => by omega) h p.minFac h2
    (by nlinarith [h1]) (Nat.minFac_dvd p)

def hasP (n : ℕ) : Bool := (List.range (n-1)).any (fun k => trial (n^2+1+k) 300 2)

def allOk : Bool := (List.range 201).all (fun n => decide (n < 2) || hasP n)

theorem allOk_eq : allOk = true := by decide +kernel

end OMA.A087811Aux

theorem OMA.solution : OMA.R_oeis_a087811_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a087811_R1_H1_R1.H2
  intro n hn h1
  have h0 := OMA.A087811Aux.allOk_eq
  unfold OMA.A087811Aux.allOk at h0
  rw [List.all_eq_true] at h0
  have h2 := h0 n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  have h3 : OMA.A087811Aux.hasP n = true := by
    rcases h2 with h | h
    · omega
    · exact h
  unfold OMA.A087811Aux.hasP at h3
  rw [List.any_eq_true] at h3
  obtain ⟨k, hk, hk2⟩ := h3
  rw [List.mem_range] at hk
  have hk' : k + 1 < n := by omega
  refine ⟨n^2+1+k, OMA.A087811Aux.prime_of_trial _ (by nlinarith) hk2, by nlinarith, by nlinarith⟩
