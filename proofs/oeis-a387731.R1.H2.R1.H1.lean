import OMAReductions.R_oeis_a387731_R1_H2_R1

open OMA.S_oeis_a387731 in
theorem OMA.next_ne_one_aux (l : List ℕ) : next l ≠ 1 := by
  rcases l with _ | ⟨p, _ | ⟨q, t⟩⟩
  · unfold next; simp
  · unfold next; simp
  · simp only [next]
    split
    · rename_i h
      intro h1
      have hm := Finset.max'_mem _ h
      rw [h1] at hm
      simp [ok] at hm
    · rename_i h
      intro h1
      by_cases hne : {k | p < k ∧ ok (p :: q :: t) p q k}.Nonempty
      · have hm := Nat.sInf_mem hne
        rw [h1] at hm
        simp [ok] at hm
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at h1
        exact absurd h1 (by norm_num)

theorem OMA.solution : OMA.R_oeis_a387731_R1_H2_R1.H1 := by
  intro n m hn hm heq h1
  subst h1
  by_contra hne
  have a1 : OMA.S_oeis_a387731.a 1 = 1 := by simp [OMA.S_oeis_a387731.a]
  rw [a1] at heq
  have key : OMA.S_oeis_a387731.a m ≠ 1 := by
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with h | h | h | h
    · omega
    · subst h; simp [OMA.S_oeis_a387731.a]
    · subst h; simp [OMA.S_oeis_a387731.a]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have e : OMA.S_oeis_a387731.a (k + 4) = OMA.S_oeis_a387731.next (OMA.S_oeis_a387731.hist k) := by
        simp only [OMA.S_oeis_a387731.a]
        rw [if_neg (by omega), show k + 4 - 3 = k + 1 from by omega]
        first
          | rfl
          | simp [OMA.S_oeis_a387731.hist]
      rw [e]
      exact OMA.next_ne_one_aux _
  exact key heq.symm
