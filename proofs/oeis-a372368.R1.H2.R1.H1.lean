import OMAReductions.R_oeis_a372368_R1_H2_R1

namespace OMA.Aux_a372368

open OMA.S_oeis_a372368

lemma sInf_ne_one {S : Set ℕ} (h : ∀ m ∈ S, m ≠ 1) : sInf S ≠ 1 := by
  intro h1
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Nat.sInf_empty] at h1
    exact absurd h1 (by norm_num)
  · exact h _ (Nat.sInf_mem hne) h1

lemma key (k : ℕ) : ∃ t, seqList k = 1 :: t ∧ ∀ x ∈ t, x ≠ 1 := by
  induction k with
  | zero => exact ⟨[], by simp [seqList], by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, hx⟩ := ih
    rw [seqList, ht, List.cons_append]
    refine ⟨_, rfl, ?_⟩
    intro x hx'
    rw [List.mem_append, List.mem_singleton] at hx'
    rcases hx' with h | rfl
    · exact hx x h
    · split
      · apply sInf_ne_one
        intro m hm h1
        subst h1
        exact Nat.not_prime_one hm.1
      · apply sInf_ne_one
        intro m hm h1
        exact hm.2.2 (by rw [h1]; simp)

end OMA.Aux_a372368

theorem OMA.solution : OMA.R_oeis_a372368_R1_H2_R1.H1 := by
  intro m _ hm
  subst hm
  refine ⟨1, ⟨le_refl _, ?_⟩, ?_⟩
  · show (OMA.S_oeis_a372368.seqList 1).getD (1-1) 0 = 1
    rw [OMA.S_oeis_a372368.seqList]
    simp [OMA.S_oeis_a372368.seqList]
  · rintro n ⟨hn, ha⟩
    by_contra hne
    obtain ⟨t, ht, hx⟩ := OMA.Aux_a372368.key n
    unfold OMA.S_oeis_a372368.a at ha
    rw [ht] at ha
    have h2 : n - 1 = (n - 2) + 1 := by omega
    rw [h2, List.getD_cons_succ, List.getD_eq_getElem?_getD] at ha
    cases h : t[n-2]? with
    | none => rw [h] at ha; simp at ha
    | some v =>
      rw [h] at ha
      simp at ha
      exact hx v (List.mem_of_getElem? h) ha
