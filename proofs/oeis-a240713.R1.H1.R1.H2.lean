import OMAReductions.R_oeis_a240713_R1_H1_R1

namespace OMA.AuxA240713

def isPr (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 625) &&
    (List.range 25).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))

theorem isPr_sound (p : ℕ) (h : isPr p = true) : p.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨h2, h625⟩, hall⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hm2 := hmp.two_le
  have hmod : p % Nat.minFac p = 0 := by
    first
    | exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    | exact (Nat.dvd_iff_mod_eq_zero ..).1 (Nat.minFac_dvd p)
  have hsq : Nat.minFac p * Nat.minFac p ≤ p := by nlinarith
  have hlt : Nat.minFac p < 25 := by nlinarith
  have hA : ¬ (Nat.minFac p < 2) := by omega
  have hB : ¬ (p < Nat.minFac p * Nat.minFac p) := not_lt.mpr hsq
  have := hall (Nat.minFac p) hlt
  tauto

def okp (n p : ℕ) : Bool :=
  isPr p && isPr (2 * n - p) && decide (p ≤ n) &&
    ((isPr (p + 6) && isPr (2 * n - (p + 6)) && decide (p + 6 ≤ n)) ||
     (isPr (p + 12) && isPr (2 * n - (p + 12)) && decide (p + 12 ≤ n)))

def ok (n : ℕ) : Bool := (List.range (n + 1)).any (okp n)

theorem ok_sound (n : ℕ) (h : ok n = true) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, OMA.S_oeis_a240713.IsGoldbachPair (2 * n) p₁ p₂ ∧
      OMA.S_oeis_a240713.IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12) := by
  simp only [ok, List.any_eq_true, List.mem_range] at h
  obtain ⟨p, _, hpp⟩ := h
  simp only [okp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpp
  rcases h4 with ⟨⟨h5, h6⟩, h7⟩ | ⟨⟨h5, h6⟩, h7⟩
  · refine ⟨p, 2 * n - p, p + 6, 2 * n - (p + 6), ?_, ?_, ?_⟩
    · unfold OMA.S_oeis_a240713.IsGoldbachPair
      exact ⟨isPr_sound _ h1, isPr_sound _ h2, by omega, by omega⟩
    · unfold OMA.S_oeis_a240713.IsGoldbachPair
      exact ⟨isPr_sound _ h5, isPr_sound _ h6, by omega, by omega⟩
    · left
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 6)]
      right
      push_cast
      ring
  · refine ⟨p, 2 * n - p, p + 12, 2 * n - (p + 12), ?_, ?_, ?_⟩
    · unfold OMA.S_oeis_a240713.IsGoldbachPair
      exact ⟨isPr_sound _ h1, isPr_sound _ h2, by omega, by omega⟩
    · unfold OMA.S_oeis_a240713.IsGoldbachPair
      exact ⟨isPr_sound _ h5, isPr_sound _ h6, by omega, by omega⟩
    · right
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 12)]
      right
      push_cast
      ring

end OMA.AuxA240713

theorem OMA.solution : OMA.R_oeis_a240713_R1_H1_R1.H2 := by
  intro n h1 hne h300 h11
  have hall : (List.range 301).all (fun n => decide (n < 11) || n == 16 || n == 34 || n == 76 || n == 229 || OMA.AuxA240713.ok n) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have hn := hall n (List.mem_range.2 (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  cases hok : OMA.AuxA240713.ok n
  · simp [hok] at hn
    omega
  · exact OMA.AuxA240713.ok_sound n hok
