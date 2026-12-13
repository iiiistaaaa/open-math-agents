import OMAReductions.R_oeis_a372368_R1_H1_R1

namespace OMA.Aux372368
open OMA.S_oeis_a372368

theorem mem_le_sum : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.sum
  | [], x, h => by simp at h
  | y :: L, x, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · rw [List.sum_cons]; omega
    · have := mem_le_sum L x h
      rw [List.sum_cons]; omega

theorem len : ∀ k, (seqList k).length = k + 1
  | 0 => rfl
  | k + 1 => by rw [seqList, List.length_append, len k, List.length_singleton]

theorem primorial_zero' : primorial 0 = 1 := by
  unfold primorial
  simp [Finset.filter_singleton, Nat.not_prime_zero]

theorem primorial_two' : primorial 2 = 2 := by
  have h : (Finset.range 3).filter Nat.Prime = {2} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      interval_cases p
      · exact absurd h2 Nat.not_prime_zero
      · exact absurd h2 Nat.not_prime_one
      · rfl
    · rintro rfl
      exact ⟨by norm_num, Nat.prime_two⟩
  unfold primorial
  simp only [show (2:ℕ) + 1 = 3 from rfl, h, Finset.prod_singleton]

theorem step (j : ℕ) : ∃ v, seqList (j+1) = seqList j ++ [v] ∧ 1 ≤ v := by
  rw [seqList]
  refine ⟨_, rfl, ?_⟩
  generalize seqList j = L
  generalize L.getD (L.length - 1) 0 = x
  split_ifs with h
  · obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (L.sum + 1)
    have hne : ({p | Nat.Prime p ∧ p ∉ L} : Set ℕ).Nonempty :=
      ⟨p, hp2, fun hm => by have := mem_le_sum L p hm; omega⟩
    obtain ⟨h1, -⟩ := Nat.sInf_mem hne
    exact h1.one_lt.le
  · have hq : ∃ q ∈ x.primeFactors, q ≠ 2 := by
      by_contra hcon
      push_neg at hcon
      have hsub : x.primeFactors ⊆ {2} := fun q hq => Finset.mem_singleton.mpr (hcon q hq)
      rcases Finset.subset_singleton_iff.mp hsub with he | he
      · exact h ⟨0, by rw [primorial_zero']; simp [rad, he]⟩
      · exact h ⟨2, by rw [primorial_two']; simp [rad, he]⟩
    obtain ⟨q, hq, hq2⟩ := hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hg : q ≤ gpf x := by
      unfold gpf
      exact le_csSup (x.primeFactors.finite_toSet.bddAbove) (Finset.mem_coe.mpr hq)
    have hp : 2 ≤ primeBelow (gpf x) := by
      unfold primeBelow
      apply le_csSup
      · refine ⟨gpf x, ?_⟩
        intro p hp
        simp only [Set.mem_setOf_eq] at hp
        omega
      · exact ⟨Nat.prime_two, by omega⟩
    generalize primeBelow (gpf x) = p at hp ⊢
    have hne : ({m | 0 < m ∧ p ∣ m ∧ m ∉ L} : Set ℕ).Nonempty :=
      ⟨p * (L.sum + 1), Nat.mul_pos (by omega) (by omega), dvd_mul_right _ _,
        fun hm => by
          have h3 := mem_le_sum L _ hm
          exact absurd (le_trans (Nat.mul_le_mul_right (L.sum+1) (show 1 ≤ p by omega)) h3)
            (by rw [one_mul]; omega)⟩
    obtain ⟨h1, -⟩ := Nat.sInf_mem hne
    exact h1

end OMA.Aux372368

theorem OMA.solution : OMA.R_oeis_a372368_R1_H1_R1.H2 := by
  intro n hn hne
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, hv, h1⟩ := OMA.Aux372368.step j
  obtain ⟨w, hw, -⟩ := OMA.Aux372368.step (j+1)
  have hw' : OMA.S_oeis_a372368.seqList (j+2) = OMA.S_oeis_a372368.seqList (j+1) ++ [w] := hw
  have hl := OMA.Aux372368.len j
  unfold OMA.S_oeis_a372368.a
  rw [hw', hv, List.append_assoc]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  have : j + 2 - 1 - (OMA.S_oeis_a372368.seqList j).length = 0 := by omega
  rw [this]
  simpa using h1
