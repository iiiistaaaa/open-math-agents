import OMAReductions.R_oeis_a373860_R1_H1_R1

namespace OMA.AuxA373860
open OMA.S_oeis_a373860

theorem partner_ne_one (x : ℕ) (r : List ℕ) (h : 1 ∉ r) :
    partner (x :: (r ++ [3, 2, 1])) ≠ 1 := by
  unfold partner
  simp only [List.tail_cons, List.headD_cons, List.find?_append]
  cases hf : r.find? (fun y => y % 2 == x % 2) with
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    simp only [Option.some_or, Option.getD_some]
    intro e
    subst e
    exact h hy
  | none =>
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> simp [List.find?_cons, h2]

theorem next_spec (l : List ℕ) (hp : partner l ≠ 1) : 0 < next l ∧ next l ∉ l := by
  have hne : ({m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)} : Set ℕ).Nonempty := by
    rcases Nat.lt_or_ge (partner l) 2 with h | h
    · have h0 : partner l = 0 := by omega
      refine ⟨l.sum + 2, by omega, ?_, ?_⟩
      · intro hm
        have := List.le_sum_of_mem hm
        omega
      · rw [h0, Nat.gcd_zero_right]; omega
    · refine ⟨partner l * (l.sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
      · intro hm
        have h3 := List.le_sum_of_mem hm
        have h4 : 2 * (l.sum + 1) ≤ partner l * (l.sum + 1) := Nat.mul_le_mul_right _ h
        omega
      · have hg : Nat.gcd (partner l * (l.sum + 1)) (partner l) = partner l := by
          first
            | exact Nat.gcd_eq_right (Nat.dvd_mul_right _ _)
            | simp
        rw [hg]; omega
  have hm := Nat.sInf_mem hne
  obtain ⟨h1, h2, _⟩ := hm
  exact ⟨h1, h2⟩

theorem len (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (next (terms k) :: terms k).length = k + 1 + 4
    simp only [List.length_cons, ih]
    try omega

theorem inv (k : ℕ) : ∃ x r, terms k = x :: (r ++ [3, 2, 1]) ∧ 1 ∉ r ∧ x ≠ 1 ∧ 0 ∉ terms k := by
  induction k with
  | zero => exact ⟨4, [], rfl, by simp, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨x, r, h, h1, hx, h0⟩ := ih
    have hp := partner_ne_one x r h1
    rw [← h] at hp
    obtain ⟨hpos, hnot⟩ := next_spec _ hp
    refine ⟨next (terms k), x :: r, ?_, ?_, ?_, ?_⟩
    · show next (terms k) :: terms k = next (terms k) :: ((x :: r) ++ [3, 2, 1])
      rw [h]
      try simp
    · simp only [List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, h1⟩
    · intro e
      apply hnot
      rw [e, h]
      try simp
    · show 0 ∉ next (terms k) :: terms k
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, h0⟩

end OMA.AuxA373860

theorem OMA.solution : OMA.R_oeis_a373860_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a373860_R1_H1_R1.H1
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  obtain ⟨_, _, _, _, _, h0⟩ := OMA.AuxA373860.inv n
  have hl : n - 1 < (OMA.S_oeis_a373860.terms n).reverse.length := by
    rw [List.length_reverse, OMA.AuxA373860.len]; omega
  have hm := List.getElem_mem hl
  rw [List.mem_reverse] at hm
  have hne : (OMA.S_oeis_a373860.terms n).reverse[n - 1] ≠ 0 := fun e => h0 (e ▸ hm)
  unfold OMA.S_oeis_a373860.a
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  omega
