import OMAReductions.R_oeis_a370500_R1_H1_R1

namespace OMA.Aux370500
open OMA.S_oeis_a370500

theorem mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | y :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_le_sum l x h
      omega

theorem sopfr_ge (h : ℕ) (hh : 2 ≤ h) : 2 ≤ sopfr h := by
  unfold sopfr
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hmem : h.minFac ∈ h.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).2 ⟨hp, Nat.minFac_dvd h⟩
  exact le_trans hp.two_le (mem_le_sum _ _ hmem)

theorem key (l : List ℕ) (h : ℕ) (hh : 2 ≤ h) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m h ∧
      ¬ Nat.Coprime (sopfr m) (sopfr h)}.Nonempty := by
  have hs := sopfr_ge h hh
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (h + l.sum + 1)
  have hle : p ≤ p ^ (sopfr h) := Nat.le_self_pow (by omega) p
  have h2 := hp.two_le
  refine ⟨p ^ (sopfr h), ?_⟩
  simp only [Set.mem_setOf_eq]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro hm
    have := mem_le_sum l _ hm
    omega
  · apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · rw [sopfr, hp.primeFactorsList_pow, List.sum_replicate, smul_eq_mul]
    intro hc
    have := Nat.Coprime.coprime_dvd_left (dvd_mul_right (sopfr h) p) hc
    rw [Nat.coprime_self] at this
    omega

theorem inv : ∀ k : ℕ, 2 ≤ (terms k).headD 0 ∧ 1 ∈ terms k ∧
    (∀ x ∈ terms k, 1 ≤ x) ∧ (terms k).length = k + 2
  | 0 => by
    refine ⟨by simp [terms], by simp [terms], ?_, by simp [terms]⟩
    intro x hx
    simp [terms] at hx
    omega
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := inv k
    have hm : next (terms k) ∈ {m : ℕ | 0 < m ∧ m ∉ terms k ∧ Nat.Coprime m ((terms k).headD 0) ∧
        ¬ Nat.Coprime (sopfr m) (sopfr ((terms k).headD 0))} :=
      Nat.sInf_mem (key (terms k) _ h1)
    simp only [Set.mem_setOf_eq] at hm
    obtain ⟨hpos, hnot, -, -⟩ := hm
    have hne : next (terms k) ≠ 1 := by
      intro e
      apply hnot
      rw [e]
      exact h2
    rw [show terms (k + 1) = next (terms k) :: terms k from rfl]
    refine ⟨?_, List.mem_cons_of_mem _ h2, ?_, by simp [h4]⟩
    · simp only [List.headD_cons]
      omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h3 x hx

end OMA.Aux370500

theorem OMA.solution : OMA.R_oeis_a370500_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a370500_R1_H1_R1.H1
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  obtain ⟨-, -, h3, h4⟩ := OMA.Aux370500.inv n
  unfold OMA.S_oeis_a370500.a
  rw [if_neg (by omega)]
  have hi : n - 1 < (OMA.S_oeis_a370500.terms n).reverse.length := by
    rw [List.length_reverse]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h3 _ (List.mem_reverse.1 (List.getElem_mem hi))
