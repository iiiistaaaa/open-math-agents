import OMAReductions.R_oeis_a374645_R1_H1_R1

open OMA.S_oeis_a374645 in
theorem OMA.aux_tab_a374645 (N : ℕ) :
    ∃ r : List ℕ, tab N = 1 :: r ∧ 1 ∉ r ∧ r.length = N + 2 := by
  induction N with
  | zero => exact ⟨[6, 2], rfl, by decide, rfl⟩
  | succ N ih =>
    obtain ⟨r, hr, h1, hl⟩ := ih
    have hs : sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m} ≠ 1 := by
      intro h
      rcases Set.eq_empty_or_nonempty {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m} with he | he
      · rw [he, Nat.sInf_empty] at h
        exact absurd h (by norm_num)
      · have hm := Nat.sInf_mem he
        rw [h] at hm
        exact hm.2.1 (by rw [hr]; simp)
    have key : ∃ s, tab (N+1) = tab N ++ [s] ∧ s ≠ 1 :=
      ⟨sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m},
        by first | rfl | simp [tab], hs⟩
    obtain ⟨s, hs1, hs2⟩ := key
    refine ⟨r ++ [s], ?_, ?_, ?_⟩
    · rw [hs1, hr]; rfl
    · simp [h1, Ne.symm hs2]
    · simp [hl]

theorem OMA.solution : OMA.R_oeis_a374645_R1_H1_R1.H1 := by
  intro i j hi hj hi1 h
  subst hi1
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rcases k with _ | k
  · rfl
  · exfalso
    obtain ⟨r, hr, h1, hl⟩ := OMA.aux_tab_a374645 (k+1)
    have ha1 : OMA.S_oeis_a374645.a 1 = 1 := by
      first | rfl | simp [OMA.S_oeis_a374645.a, OMA.S_oeis_a374645.tab]
    have hak : OMA.S_oeis_a374645.a (k+1+1) = r.getD k 0 := by
      show (OMA.S_oeis_a374645.tab (k+1+1-1)).getD (k+1+1-1) 0 = _
      rw [show k+1+1-1 = k+1 by omega, hr]
      first | rfl | simp
    have hk : k < r.length := by omega
    rw [ha1, hak, List.getD_eq_getElem _ _ hk] at h
    exact h1 (h ▸ List.getElem_mem hk)
