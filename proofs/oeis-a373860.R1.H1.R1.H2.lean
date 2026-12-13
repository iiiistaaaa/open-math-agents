import OMAReductions.R_oeis_a373860_R1_H1_R1

namespace OMA.AuxA373860
open OMA.S_oeis_a373860

lemma find_ne (L : List ℕ) (q : ℕ → Bool) (hq : q 1 = q 3) (h1 : 1 ∉ L) :
    (L ++ [4,3,2,1]).find? q ≠ some 1 := by
  rw [List.find?_append]
  cases hL : L.find? q with
  | some x =>
    intro he
    simp at he
    subst he
    exact h1 (List.mem_of_find?_eq_some hL)
  | none =>
    show List.find? q [4,3,2,1] ≠ some 1
    cases h4 : q 4 <;> cases h3 : q 3 <;> cases h2 : q 2 <;> simp [List.find?_cons, h4, h3, h2, hq]

lemma partner_ne (L : List ℕ) (hL : (L ++ [4,3,2,1]).Nodup) : partner (L ++ [4,3,2,1]) ≠ 1 := by
  cases L with
  | nil => decide
  | cons h L' =>
    have h1 : 1 ∉ L' := by
      intro hm
      have := (List.nodup_cons.mp hL).2
      exact List.disjoint_of_nodup_append this hm (by simp)
    unfold partner
    simp only [List.cons_append, List.tail_cons, List.headD_cons]
    intro he
    cases hx : List.find? (fun x => x % 2 == h % 2) (L' ++ [4,3,2,1]) with
    | none => simp [hx] at he
    | some y =>
      simp [hx] at he
      subst he
      exact find_ne L' _ (by simp) h1 hx

lemma next_spec (l : List ℕ) (hp : partner l ≠ 1) : 0 < next l ∧ next l ∉ l := by
  have hne : ({m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)} : Set ℕ).Nonempty := by
    have hlt : ∀ x ∈ l, x < l.sum + 1 := fun x hx => Nat.lt_succ_of_le (List.le_sum_of_mem hx)
    rcases Nat.lt_or_ge (partner l) 2 with h | h
    · have h0 : partner l = 0 := by omega
      refine ⟨l.sum + 2, by omega, fun hm => by have := hlt _ hm; omega, ?_⟩
      rw [h0, Nat.gcd_zero_right]; omega
    · refine ⟨partner l * (l.sum + 1), Nat.mul_pos (by omega) (by omega), fun hm => ?_, ?_⟩
      · have h5 := hlt _ hm
        have h6 : 2 * (l.sum + 1) ≤ partner l * (l.sum + 1) := Nat.mul_le_mul_right _ h
        omega
      · have : Nat.gcd (partner l * (l.sum+1)) (partner l) = partner l :=
          Nat.gcd_eq_right (dvd_mul_right _ _)
        rw [this]; omega
  have := Nat.sInf_mem hne
  exact ⟨this.1, this.2.1⟩

lemma inv (k : ℕ) : (terms k).Nodup ∧ ∃ L, terms k = L ++ [4,3,2,1] ∧ (terms k).length = k + 4 := by
  induction k with
  | zero => exact ⟨by show [4,3,2,1].Nodup; decide, [], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hn, L, hL, hlen⟩ := ih
    have hp : partner (terms k) ≠ 1 := by
      rw [hL]; exact partner_ne L (by rw [← hL]; exact hn)
    have hs := next_spec _ hp
    refine ⟨?_, next (terms k) :: L, ?_, ?_⟩
    · show (next (terms k) :: terms k).Nodup
      exact List.nodup_cons.mpr ⟨hs.2, hn⟩
    · show next (terms k) :: terms k = next (terms k) :: (L ++ [4,3,2,1])
      exact congrArg _ hL
    · show (next (terms k) :: terms k).length = k + 1 + 4
      simp [hlen]

lemma a_eq (n m : ℕ) (h : n ≤ m) (hn : 1 ≤ n) : a n = (terms m).reverse.getD (n-1) 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih]
    obtain ⟨-, L, -, hlen⟩ := inv m
    have hb : n - 1 < (terms m).reverse.length := by rw [List.length_reverse, hlen]; omega
    show _ = (next (terms m) :: terms m).reverse.getD (n-1) 0
    rw [List.reverse_cons, List.getD_append _ _ _ _ hb]

end OMA.AuxA373860

theorem OMA.solution : OMA.R_oeis_a373860_R1_H1_R1.H2 := by
  intro n1 hn1 n2 hn2 he
  simp only [Set.mem_setOf_eq] at hn1 hn2
  obtain ⟨M, hM⟩ : ∃ M, M = max n1 n2 := ⟨_, rfl⟩
  obtain ⟨hnd, L, -, hlen⟩ := OMA.AuxA373860.inv M
  rw [OMA.AuxA373860.a_eq n1 M (by omega) hn1, OMA.AuxA373860.a_eq n2 M (by omega) hn2] at he
  have hr : (OMA.S_oeis_a373860.terms M).reverse.length = M + 4 := by
    rw [List.length_reverse, hlen]
  have h1 : n1 - 1 < (OMA.S_oeis_a373860.terms M).reverse.length := by omega
  have h2 : n2 - 1 < (OMA.S_oeis_a373860.terms M).reverse.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at he
  have := (List.nodup_reverse.mpr hnd).getElem_inj_iff.mp he
  omega
