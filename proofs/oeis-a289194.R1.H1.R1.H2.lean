import OMAReductions.R_oeis_a289194_R1_H1_R1

namespace OMA.Aux289194
open OMA.S_oeis_a289194

theorem nio_iff (x : ℕ) (hx : x < 256) : NoIsolatedOne x ↔
    (∀ i, i < 9 → x.testBit i = true → (x.testBit (i + 1) = true ∨ (0 < i ∧ x.testBit (i - 1) = true))) := by
  constructor
  · intro h i _ hi; exact h i hi
  · intro h i hi
    by_cases hi9 : i < 9
    · exact h i hi9 hi
    · exfalso
      have hlt : x < 2 ^ i := by
        calc x < 256 := hx
          _ = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : x.testBit i = false := Nat.testBit_eq_false_of_lt hlt
      rw [this] at hi
      exact Bool.false_ne_true hi

end OMA.Aux289194

theorem OMA.solution : OMA.R_oeis_a289194_R1_H1_R1.H2 := by
  intro a ⟨h0, hs⟩
  have step : ∀ n w, (0 < w ∧ (∀ k ≤ n, a k ≠ w) ∧ OMA.S_oeis_a289194.NoIsolatedOne (a n * w)) →
      (∀ m, m < w → 0 < m → (∀ k ≤ n, a k ≠ m) → OMA.S_oeis_a289194.NoIsolatedOne (a n * m) → False) →
      a (n + 1) = w := by
    intro n w hw hlt
    have hl := hs n
    apply le_antisymm (hl.2 hw)
    by_contra hc
    push_neg at hc
    obtain ⟨p1, p2, p3⟩ := hl.1
    exact hlt _ hc p1 p2 p3
  have h1 : a 1 = 3 := by
    apply step 0 3
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0]
      · rw [h0]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h0] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h2 : a 2 = 2 := by
    apply step 1 2
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1]
      · rw [h1]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h1] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h3 : a 3 = 6 := by
    apply step 2 6
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2]
      · rw [h2]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h2] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h4 : a 4 = 4 := by
    apply step 3 4
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3]
      · rw [h3]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h3] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h5 : a 5 = 7 := by
    apply step 4 7
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3, h4]
      · rw [h4]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h4] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact hne 4 (by norm_num) h4
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h6 : a 6 = 8 := by
    apply step 5 8
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3, h4, h5]
      · rw [h5]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h5] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact hne 4 (by norm_num) h4
        | exact hne 5 (by norm_num) h5
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h7 : a 7 = 12 := by
    apply step 6 12
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6]
      · rw [h6]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h6] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact hne 4 (by norm_num) h4
        | exact hne 5 (by norm_num) h5
        | exact hne 6 (by norm_num) h6
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h8 : a 8 = 5 := by
    apply step 7 5
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
      · rw [h7]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h7] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact hne 4 (by norm_num) h4
        | exact hne 5 (by norm_num) h5
        | exact hne 6 (by norm_num) h6
        | exact hne 7 (by norm_num) h7
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  have h9 : a 9 = 11 := by
    apply step 8 11
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk; interval_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
      · rw [h8]; exact (OMA.Aux289194.nio_iff _ (by norm_num)).2 (by decide)
    · intro m hm hp hne hq; rw [h8] at hq
      interval_cases m <;> first
        | exact hne 0 (by norm_num) h0
        | exact hne 1 (by norm_num) h1
        | exact hne 2 (by norm_num) h2
        | exact hne 3 (by norm_num) h3
        | exact hne 4 (by norm_num) h4
        | exact hne 5 (by norm_num) h5
        | exact hne 6 (by norm_num) h6
        | exact hne 7 (by norm_num) h7
        | exact hne 8 (by norm_num) h8
        | exact absurd ((OMA.Aux289194.nio_iff _ (by norm_num)).1 hq) (by decide)
  exact ⟨h5, h6, h7, h8, h9⟩
