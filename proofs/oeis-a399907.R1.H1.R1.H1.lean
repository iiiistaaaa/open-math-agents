import OMAReductions.R_oeis_a399907_R1_H1_R1

namespace OMA.A399907Aux
open OMA.S_oeis_a399907

lemma sInf_eq' {S : Set ℕ} {a : ℕ} (h : a ∈ S) (h2 : ∀ m ∈ S, a ≤ m) : sInf S = a :=
  le_antisymm (Nat.sInf_le h) (le_csInf ⟨a, h⟩ h2)

lemma pre_empty (k : ℕ) : pre ∅ k = List.map (· + 1) (List.range k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pre, ih]
    rw [List.range_succ, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply sInf_eq'
    · simp only [Set.mem_setOf_eq]
      refine ⟨by omega, ?_, by simp⟩
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro x hx h
      omega
    · rintro m ⟨hm0, hm1, -⟩
      simp only [List.mem_map, List.mem_range, not_exists, not_and] at hm1
      by_contra hlt
      exact hm1 (m - 1) (by omega) (by omega)

lemma row1 (k : ℕ) : rowWith ∅ k = k + 1 := by
  rw [rowWith, pre_empty]
  simp [List.getD_eq_getElem?_getD]

lemma tri (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

lemma forb1 : forb 1 = psums (fun k => k + 1) := by
  have : rowWith ∅ = fun k => k + 1 := funext row1
  show forb (0 + 1) = _
  rw [forb.eq_2, forb.eq_1, this, Set.empty_union]

lemma mem_forb1 (s : ℕ) : s ∈ forb 1 ↔ ∃ j, s * 2 = (j + 1) * (j + 2) := by
  rw [forb1]
  simp only [psums, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    have := tri (j + 1)
    linarith
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have := tri (j + 1)
    nlinarith

lemma sum2 (k : ℕ) : (List.map (· + 2) (List.range k)).sum * 2 = k ^ 2 + 3 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith [ih]

lemma pre_two (k : ℕ) : pre (forb 1) k = List.map (· + 2) (List.range k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pre, ih]
    rw [List.range_succ, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have hs := sum2 k
    apply sInf_eq'
    · simp only [Set.mem_setOf_eq]
      refine ⟨by omega, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_range, not_exists, not_and]
        intro x hx h
        omega
      · rw [mem_forb1]
        rintro ⟨j, hj⟩
        rcases le_or_gt j k with h | h
        · nlinarith [Nat.mul_le_mul h h]
        · have h' : k + 1 ≤ j := h
          nlinarith [Nat.mul_le_mul h' h']
    · rintro m ⟨hm0, hm1, hm2⟩
      by_contra hlt
      rcases Nat.lt_or_ge m 2 with h | h
      · apply hm2
        rw [mem_forb1]
        refine ⟨k, ?_⟩
        have : m = 1 := by omega
        subst this
        nlinarith
      · simp only [List.mem_map, List.mem_range, not_exists, not_and] at hm1
        exact hm1 (m - 2) (by omega) (by omega)

lemma row2 (k : ℕ) : row 2 k = k + 2 := by
  show rowWith (forb 1) k = k + 2
  rw [rowWith, pre_two]
  simp [List.getD_eq_getElem?_getD]

end OMA.A399907Aux

theorem OMA.solution : OMA.R_oeis_a399907_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨1, ⟨by norm_num, fun k => by rw [OMA.A399907Aux.row2]; omega⟩, ?_⟩
  rintro m ⟨hm0, hm⟩
  by_contra hne
  have := hm (m - 2)
  rw [OMA.A399907Aux.row2] at this
  omega
