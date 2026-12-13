import OMAReductions.R_oeis_a392163_R1

theorem a392163_dvd_list (q : ℕ) (hq : q.Prime) : ∀ l : List ℕ, q ∣ l.prod → ∃ x ∈ l, q ∣ x
  | [], h => by
    rw [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, hd⟩ := a392163_dvd_list q hq l h
      exact ⟨x, by simp [hx], hd⟩

theorem a392163_pc (N r : ℕ) (l : List ℕ) (hR : N ∣ l.prod ^ 10) (hRN : l.prod ∣ N)
    (hl : ∀ x ∈ l, 0 < x ∧ x ≤ r) (hp : ∀ p, p ≤ r → p.Prime → p ∣ l.prod) :
    OMA.S_oeis_a392163.IsPrimeComplete N := by
  unfold OMA.S_oeis_a392163.IsPrimeComplete
  intro p q hp' hq' hqN hpq
  have h1 : q ∣ l.prod := hq'.dvd_of_dvd_pow (hqN.trans hR)
  obtain ⟨x, hx, hqx⟩ := a392163_dvd_list q hq' l h1
  have h2 := Nat.le_of_dvd (hl x hx).1 hqx
  have h3 := (hl x hx).2
  exact (hp p (by omega) hp').trans hRN

theorem a392163_cc (N m k : ℕ) (hk : 2 ≤ k) (hc : ∀ i < k, 1 < m + i ∧ ¬ (m + i).Prime)
    (hN : N = ∏ i ∈ Finset.range k, (m + i)) :
    OMA.S_oeis_a392163.IsConsecutiveCompositeProduct N := by
  unfold OMA.S_oeis_a392163.IsConsecutiveCompositeProduct
  exact ⟨m, k, hk, hc, hN⟩

theorem OMA.solution : OMA.R_oeis_a392163_R1.H4 := by
  unfold OMA.R_oeis_a392163_R1.H4
  intro N hN
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨a392163_pc _ 3 [2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 8 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 5 [2,3,5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 9 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 14 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 5 [2,3,5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 15 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 20 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 5 [2,3,5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 24 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 5 [2,3,5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 8 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 35 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 14 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 5 [2,3,5] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 80 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 20 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 125 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 224 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 48 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 384 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 54 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 440 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 539 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 17 [2,3,5,7,11,13,17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 714 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 98 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 13 [2,3,5,7,11,13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 1715 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 13 [2,3,5,7,11,13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 2079 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 2400 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 3024 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 13 [2,3,5,7,11,13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 63 4 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 7 [2,3,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 4374 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 13 [2,3,5,7,11,13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 350 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 17 [2,3,5,7,11,13,17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 440 3 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 11 [2,3,5,7,11] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 9800 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 17 [2,3,5,7,11,13,17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 12375 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 13 [2,3,5,7,11,13] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 123200 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 17 [2,3,5,7,11,13,17] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 194480 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
  · exact ⟨a392163_pc _ 19 [2,3,5,7,11,13,17,19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun p hp hpp => by interval_cases p <;> first | decide +kernel | (exfalso; norm_num at hpp)), a392163_cc _ 633555 2 (by norm_num) (fun i hi => by interval_cases i <;> norm_num) (by norm_num [Finset.prod_range_succ])⟩
