import OMAReductions.R_oeis_a360931_R1_H1_R1

open OMA.S_oeis_a360931 in
theorem OMA.aux_next_ge (x y : ℕ) (t : List ℕ) (h : ∀ z ∈ x :: y :: t, 2 ≤ z) :
    2 ≤ next (x :: y :: t) := by
  unfold next
  obtain ⟨s, hs⟩ : ∃ s, s = (x :: y :: t).sum := ⟨_, rfl⟩
  have hy : 2 ≤ y := h y (by simp)
  have hmem : x + (s+1)*y ∈ {m | 1 < m ∧ m ∉ (x :: y :: t) ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - ((x :: y :: t).getD 0 0 : ℤ))) ((x :: y :: t).getD 1 0)} := by
    refine ⟨by nlinarith, ?_, ?_⟩
    · intro hm
      have := List.le_sum_of_mem hm
      rw [← hs] at this
      nlinarith
    · simp only [List.getD_cons_zero, List.getD_cons_succ]
      have e : (((x + (s+1)*y : ℕ) : ℤ) - (x:ℤ)) = (((s+1)*y : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.natAbs_natCast, Nat.gcd_eq_right (dvd_mul_left y (s+1))]
      omega
  have := Nat.sInf_mem ⟨_, hmem⟩
  exact this.1

open OMA.S_oeis_a360931 in
theorem OMA.aux_terms_ge : ∀ k, ∃ x y t, terms k = x :: y :: t ∧ ∀ z ∈ terms k, 2 ≤ z := by
  intro k
  induction k with
  | zero =>
    refine ⟨3, 2, [], rfl, ?_⟩
    intro z hz
    simp [terms] at hz
    omega
  | succ k ih =>
    obtain ⟨x, y, t, he, hall⟩ := ih
    refine ⟨next (terms k), x, y :: t, by simp only [terms, he], ?_⟩
    intro z hz
    simp only [terms, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [he] at hall ⊢
      exact OMA.aux_next_ge x y t hall
    · exact hall z hz

open OMA.S_oeis_a360931 in
theorem OMA.aux_terms_len : ∀ k, (terms k).length = k + 2 := by
  intro k
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

theorem OMA.solution : OMA.R_oeis_a360931_R1_H1_R1.H1 := by
  intro n hn
  show 2 ≤ OMA.S_oeis_a360931.a n
  unfold OMA.S_oeis_a360931.a
  have hn' : 1 ≤ n := hn
  have hlen : n - 1 < (OMA.S_oeis_a360931.terms n).reverse.length := by
    simp [OMA.aux_terms_len]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  obtain ⟨x, y, t, he, hall⟩ := OMA.aux_terms_ge n
  exact hall _ (List.mem_reverse.mp (List.getElem_mem hlen))
