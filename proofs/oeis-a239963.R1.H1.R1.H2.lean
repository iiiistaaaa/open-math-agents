import OMAReductions.R_oeis_a239963_R1_H1_R1

namespace OMA.A239963Aux

abbrev Good (p g : ℕ) : Prop :=
  g ^ (p - 1) % p = 1 ∧
    ∀ d ∈ List.range 56, 0 < d → (p - 1) % d = 0 →
      (d < p - 1 → g ^ d % p ≠ 1) ∧ (2 ≤ d → g ^ ((p - 1) / d) % p ≠ 1)

abbrev Q (p : ℕ) : Prop :=
  (∃ d ∈ List.range 56, 2 ≤ d ∧ d < p ∧ p % d = 0) ∨
    ∃ k ∈ List.range 80, 0 < k ∧ k * (k + 1) / 2 < p ∧ Good p (k * (k + 1) / 2)

theorem c1 : ∀ p ∈ List.range 300, 4 ≤ p → Q p := by decide +kernel
theorem c2 : ∀ p ∈ List.range 600, 300 ≤ p → Q p := by decide +kernel
theorem c3 : ∀ p ∈ List.range 900, 600 ≤ p → Q p := by decide +kernel
theorem c4 : ∀ p ∈ List.range 1200, 900 ≤ p → Q p := by decide +kernel
theorem c5 : ∀ p ∈ List.range 1500, 1200 ≤ p → Q p := by decide +kernel
theorem c6 : ∀ p ∈ List.range 1800, 1500 ≤ p → Q p := by decide +kernel
theorem c7 : ∀ p ∈ List.range 2100, 1800 ≤ p → Q p := by decide +kernel
theorem c8 : ∀ p ∈ List.range 2400, 2100 ≤ p → Q p := by decide +kernel
theorem c9 : ∀ p ∈ List.range 2700, 2400 ≤ p → Q p := by decide +kernel
theorem c10 : ∀ p ∈ List.range 3001, 2700 ≤ p → Q p := by decide +kernel

theorem good_sound (p g : ℕ) (hp : p.Prime) (hp3 : p ≤ 3000) (h : Good p g) :
    orderOf (g : ZMod p) = p - 1 := by
  have hp1 : 1 < p := hp.one_lt
  have key : ∀ n : ℕ, ((g : ZMod p) ^ n = 1 ↔ g ^ n % p = 1) := by
    intro n
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1]
  obtain ⟨h1, h2⟩ := h
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ((key _).2 h1) ?_
  intro r hr hrd hc
  rw [key] at hc
  have hr2 := hr.two_le
  obtain ⟨e, he⟩ := hrd
  have hdiv : (p - 1) / r = e := by
    rw [he, Nat.mul_div_cancel_left e (by omega)]
  by_cases hrs : r < 56
  · exact (h2 r (List.mem_range.2 hrs) (by omega) (by rw [he]; simp)).2 hr2 hc
  · have he56 : e < 56 := by
      by_contra hc'
      have hc'' : 56 ≤ e := by omega
      have : 56 * 56 ≤ r * e := Nat.mul_le_mul (by omega) hc''
      omega
    have hepos : 0 < e := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      rw [Nat.mul_zero] at he
      omega
    have h2e : 2 * e ≤ r * e := Nat.mul_le_mul hr2 (le_refl e)
    rw [hdiv] at hc
    exact (h2 e (List.mem_range.2 he56) hepos (by rw [he]; simp)).1 (by omega) hc

end OMA.A239963Aux

theorem OMA.solution : OMA.R_oeis_a239963_R1_H1_R1.H2 := by
  intro p hp h3 h3000 h5
  have hQ : OMA.A239963Aux.Q p := by
    by_cases a1 : p < 300
    · exact OMA.A239963Aux.c1 p (List.mem_range.2 a1) (by omega)
    by_cases a2 : p < 600
    · exact OMA.A239963Aux.c2 p (List.mem_range.2 a2) (by omega)
    by_cases a3 : p < 900
    · exact OMA.A239963Aux.c3 p (List.mem_range.2 a3) (by omega)
    by_cases a4 : p < 1200
    · exact OMA.A239963Aux.c4 p (List.mem_range.2 a4) (by omega)
    by_cases a5 : p < 1500
    · exact OMA.A239963Aux.c5 p (List.mem_range.2 a5) (by omega)
    by_cases a6 : p < 1800
    · exact OMA.A239963Aux.c6 p (List.mem_range.2 a6) (by omega)
    by_cases a7 : p < 2100
    · exact OMA.A239963Aux.c7 p (List.mem_range.2 a7) (by omega)
    by_cases a8 : p < 2400
    · exact OMA.A239963Aux.c8 p (List.mem_range.2 a8) (by omega)
    by_cases a9 : p < 2700
    · exact OMA.A239963Aux.c9 p (List.mem_range.2 a9) (by omega)
    exact OMA.A239963Aux.c10 p (List.mem_range.2 (by omega)) (by omega)
  rcases hQ with ⟨d, _, hd2, hdp, hmod⟩ | ⟨k, _, hk0, hkp, hg⟩
  · exfalso
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  · exact ⟨k, hk0, hkp, OMA.A239963Aux.good_sound p _ hp h3000 hg⟩
