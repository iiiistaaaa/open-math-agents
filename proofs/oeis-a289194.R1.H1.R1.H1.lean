import OMAReductions.R_oeis_a289194_R1_H1_R1

namespace OMA.AuxA289194

open OMA.S_oeis_a289194

theorem nio_of (x : ℕ) (hx : x < 2 ^ 6)
    (h : ∀ i < 6, x.testBit i = true →
      (x.testBit (i + 1) = true ∨ (0 < i ∧ x.testBit (i - 1) = true))) :
    NoIsolatedOne x := by
  intro i hi
  by_cases hi6 : i < 6
  · exact h i hi6 hi
  · have hlt : x < 2 ^ i :=
      lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : x.testBit i = false := by
      first
        | exact Nat.testBit_eq_false_of_lt hlt
        | exact Nat.testBit_lt_two_pow hlt
    simp [this] at hi

theorem not_nio (x i : ℕ)
    (h : x.testBit i = true ∧ x.testBit (i + 1) = false ∧ (i = 0 ∨ x.testBit (i - 1) = false)) :
    ¬ NoIsolatedOne x := by
  intro hn
  obtain ⟨h1, h2, h3⟩ := h
  rcases hn i h1 with h | ⟨hp, h⟩
  · simp [h2] at h
  · rcases h3 with h3 | h3
    · omega
    · simp [h3] at h

theorem step (a : ℕ → ℕ) (n c : ℕ)
    (hs : IsLeast {m : ℕ | 0 < m ∧ (∀ k ≤ n, a k ≠ m) ∧ NoIsolatedOne (a n * m)} (a (n + 1)))
    (hc : 0 < c ∧ (∀ k ≤ n, a k ≠ c) ∧ NoIsolatedOne (a n * c))
    (hbad : ∀ x < c, ¬ (0 < x ∧ (∀ k ≤ n, a k ≠ x) ∧ NoIsolatedOne (a n * x))) :
    a (n + 1) = c := by
  obtain ⟨hm, hlb⟩ := hs
  have hle : a (n + 1) ≤ c := hlb hc
  rcases Nat.lt_or_ge (a (n + 1)) c with h | h
  · exact absurd hm (hbad _ h)
  · omega

end OMA.AuxA289194

theorem OMA.solution : OMA.R_oeis_a289194_R1_H1_R1.H1 := by
  intro a ha
  obtain ⟨h0, hs⟩ := ha
  have h1 : a 1 = 3 := by
    apply OMA.AuxA289194.step a 0 3 (hs 0)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k; simp [h0]
      · rw [h0]; exact OMA.AuxA289194.nio_of _ (by norm_num) (by decide)
    · rintro x hx ⟨hp, hne, hn⟩
      rw [h0] at hn
      interval_cases x <;> first
        | exact hne 0 (by norm_num) h0
        | exact OMA.AuxA289194.not_nio _ 0 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 1 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 2 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 3 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 4 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 5 (by decide) hn
  have h2 : a 2 = 2 := by
    apply OMA.AuxA289194.step a 1 2 (hs 1)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1]
      · rw [h1]; exact OMA.AuxA289194.nio_of _ (by norm_num) (by decide)
    · rintro x hx ⟨hp, hne, hn⟩
      rw [h1] at hn
      interval_cases x <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact OMA.AuxA289194.not_nio _ 0 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 1 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 2 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 3 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 4 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 5 (by decide) hn
  have h3 : a 3 = 6 := by
    apply OMA.AuxA289194.step a 2 6 (hs 2)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2]
      · rw [h2]; exact OMA.AuxA289194.nio_of _ (by norm_num) (by decide)
    · rintro x hx ⟨hp, hne, hn⟩
      rw [h2] at hn
      interval_cases x <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact OMA.AuxA289194.not_nio _ 0 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 1 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 2 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 3 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 4 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 5 (by decide) hn
  have h4 : a 4 = 4 := by
    apply OMA.AuxA289194.step a 3 4 (hs 3)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3]
      · rw [h3]; exact OMA.AuxA289194.nio_of _ (by norm_num) (by decide)
    · rintro x hx ⟨hp, hne, hn⟩
      rw [h3] at hn
      interval_cases x <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact OMA.AuxA289194.not_nio _ 0 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 1 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 2 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 3 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 4 (by decide) hn
        | exact OMA.AuxA289194.not_nio _ 5 (by decide) hn
  exact ⟨h0, h1, h2, h3, h4⟩
