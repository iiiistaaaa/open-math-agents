import OMAReductions.R_oeis_a180476_R1

open Polynomial in
theorem OMA.a180476_eis (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (c : ℤ) (hc : c = p ∨ c = -p) :
    Irreducible (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C c : ℤ[X]) := by
  have h36 : ¬ p ∣ 36 := by
    intro a
    have := Nat.le_of_dvd (by norm_num) a
    interval_cases p <;> first | omega | (norm_num at hp; done) | (norm_num at a; done) | (revert a; decide) | (revert hp; decide)
  have h36Z : ¬ (p : ℤ) ∣ 36 := fun h => h36 (by exact_mod_cast h)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp3Z : (3 : ℤ) < p := by exact_mod_cast hp3
  have hdeg : (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C c : ℤ[X]).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  have hlead : (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C c : ℤ[X]).leadingCoeff = 36 :=
    leadingCoeff_quadratic (by norm_num)
  have e0 : (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C c : ℤ[X]).coeff 0 = c := by
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_zero, coeff_C_zero]
    simp
  have e1 : (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C c : ℤ[X]).coeff 1 = 6 * (p : ℤ) := by
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_one, coeff_C]
    simp
  have e2 : (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C c : ℤ[X]).coeff 2 = 36 := by
    have h := hlead
    rw [leadingCoeff, hdeg] at h
    exact h
  have hcp : (p : ℤ) ∣ c := by rcases hc with rfl | rfl <;> simp
  have hc2 : ¬ (p : ℤ) ^ 2 ∣ c := by
    intro h
    have h' : (p : ℤ) ^ 2 ∣ p := by
      rcases hc with rfl | rfl
      · exact h
      · exact dvd_neg.mp h
    have := Int.le_of_dvd (by omega) h'
    nlinarith
  apply IsEisensteinAt.irreducible (𝓟 := Ideal.span {(p : ℤ)})
  · refine ⟨?_, ?_, ?_⟩
    · rw [hlead, Ideal.mem_span_singleton]; exact h36Z
    · intro n hn
      rw [hdeg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n
      · rw [e0]; exact hcp
      · rw [e1]; exact dvd_mul_left _ _
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, e0]; exact hc2
  · exact (Ideal.span_singleton_prime hp0).mpr hpZ
  · intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h2 := hr 2
    have h0 := hr 0
    rw [e2] at h2
    rw [e0] at h0
    have hrp : r ∣ (p : ℤ) := by
      rcases hc with rfl | rfl
      · exact h0
      · exact dvd_neg.mp h0
    have a : r.natAbs ∣ 36 := by simpa using Int.natAbs_dvd_natAbs.mpr h2
    have b : r.natAbs ∣ p := by simpa using Int.natAbs_dvd_natAbs.mpr hrp
    rcases (Nat.dvd_prime hp).mp b with h | h
    · exact Int.isUnit_iff_natAbs_eq.mpr h
    · exact absurd (h ▸ a) h36
  · rw [hdeg]; norm_num

theorem OMA.solution : OMA.R_oeis_a180476_R1.H2 := by
  intro p hp hp3
  exact ⟨OMA.a180476_eis p hp hp3 _ (Or.inl rfl), OMA.a180476_eis p hp hp3 _ (Or.inr rfl)⟩
