import OMAReductions.R_oeis_a317595_R1_H1_R1

def a317595_trialOK (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, d => if p < d*d then true else (p % d != 0) && a317595_trialOK p fuel (d+1)

theorem a317595_trialOK_sound (p : ℕ) : ∀ fuel d, a317595_trialOK p fuel d = true →
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ m h1 h2; omega
  | succ k ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [a317595_trialOK] at h
    split_ifs at h with hlt
    · have := Nat.mul_le_mul h1 h1; omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt2
      · first
          | exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
          | exact h.1 ((Nat.dvd_iff_mod_eq_zero ..).1 hdvd)
      · exact ih (d+1) h.2 m (by omega) (by omega) h3 hdvd

def a317595_isP (p : ℕ) : Bool := decide (2 ≤ p) && a317595_trialOK p p 2

theorem a317595_isP_sound (p : ℕ) (h : a317595_isP p = true) : p.Prime := by
  simp only [a317595_isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hp
  have hp0 : 0 < p := by omega
  have hsq := Nat.minFac_sq_le_self hp0 hp
  have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hm2 := hmp.two_le
  have hle := Nat.minFac_le hp0
  rw [pow_two] at hsq
  exact a317595_trialOK_sound p p 2 ht (Nat.minFac p) hm2 (by omega) hsq (Nat.minFac_dvd p)

def a317595_gb (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, p => (a317595_isP p && a317595_isP (N - p) && decide (p ≤ N)) || a317595_gb N k (p+1)

theorem a317595_gb_sound (N : ℕ) : ∀ fuel p, a317595_gb N fuel p = true →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = N := by
  intro fuel
  induction fuel with
  | zero => intro p h; simp [a317595_gb] at h
  | succ k ih =>
    intro p h
    simp only [a317595_gb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨p, N - p, a317595_isP_sound p h1, a317595_isP_sound _ h2, by omega⟩
    · exact ih (p+1) h

theorem a317595_hall : ∀ n, n < 301 → (decide (n < 3) || a317595_gb (2*n) 100 2) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a317595_R1_H1_R1.H2 := by
  intro n hn h2 hne
  have h := a317595_hall n (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact a317595_gb_sound _ _ _ h
