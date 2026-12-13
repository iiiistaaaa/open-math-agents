import OMAReductions.R_oeis_a357377_R1_H1_R1

namespace OMA.Aux357377
open OMA.S_oeis_a357377

theorem next_ne (l : List ℕ) : {m | 0 < m ∧ m ∉ l ∧
    ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ)))) (l.reverse.flatMap dstr)}.Nonempty := by
  obtain ⟨L, hL⟩ : ∃ L, L = (l.reverse.flatMap dstr).length := ⟨_, rfl⟩
  refine ⟨10^L + l.headD 0 + l.sum + 1, Nat.succ_pos _, ?_, ?_⟩
  · intro hm
    have := List.le_sum_of_mem hm
    generalize (10:ℕ)^L = P at this
    omega
  · intro hinf
    have hd : (((10^L + l.headD 0 + l.sum + 1 : ℕ) : ℤ) - (l.headD 0 : ℤ))
        = ((10^L + l.sum + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hd, Int.natAbs_natCast] at hinf
    have hlen := hinf.length_le
    rw [← hL] at hlen
    unfold dstr at hlen
    rw [if_neg (Nat.succ_ne_zero _), List.length_reverse] at hlen
    have h1 := Nat.lt_base_pow_length_digits (b := 10) (m := 10^L + l.sum + 1) (by norm_num)
    have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 10) hlen
    have h3 := lt_of_lt_of_le h1 h2
    generalize (10:ℕ)^L = P at h3
    omega

theorem next_mem (l : List ℕ) : next l ∈ {m | 0 < m ∧ m ∉ l ∧
    ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ)))) (l.reverse.flatMap dstr)} :=
  Nat.sInf_mem (next_ne l)

theorem mem_terms : ∀ n k, k ≤ n → a k ∈ terms n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [a, terms]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n+1) with h | h
    · exact List.mem_cons_of_mem _ (ih k (by omega))
    · have : k = n+1 := by omega
      subst this
      show next (terms n) ∈ next (terms n) :: terms n
      exact List.mem_cons_self

theorem inj : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by simp at hj; omega⟩
    have h1 := mem_terms j' i (by omega)
    have h2 := (next_mem (terms j')).2.1
    have e : a (j'+1) = next (terms j') := rfl
    rw [h, e] at h1
    exact h2 h1
  · obtain ⟨i', rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by simp at hi; omega⟩
    have h1 := mem_terms i' j (by omega)
    have h2 := (next_mem (terms i')).2.1
    have e : a (i'+1) = next (terms i') := rfl
    rw [← h, e] at h1
    exact h2 h1

end OMA.Aux357377

theorem OMA.solution : OMA.R_oeis_a357377_R1_H1_R1.H2 := by
  exact OMA.Aux357377.inj
