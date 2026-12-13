import OMAReductions.R_oeis_a085057_R1_H2_R1

theorem OMA.aux_sqfreePart_two_a085057 : OMA.S_oeis_a085057.sqfreePart 2 = 2 := by
  unfold OMA.S_oeis_a085057.sqfreePart
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton,
    Nat.Prime.factorization_self Nat.prime_two]
  all_goals norm_num

theorem OMA.solution : OMA.R_oeis_a085057_R1_H2_R1.H1 := by
  intro n _ hn m hm
  subst hn
  obtain ⟨A, hA, hcard, heq⟩ := hm
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  have ha : a ∈ Finset.Icc 1 (2 * 1) := hA (Finset.mem_singleton_self a)
  rw [Finset.mem_Icc] at ha
  have hf : (2 * 1).factorial = 2 := rfl
  rw [hf, OMA.aux_sqfreePart_two_a085057]
  obtain ⟨h1, h2⟩ := ha
  have h2' : a ≤ 2 := by omega
  interval_cases a
  · rw [show Finset.Icc 1 (2 * 1) \ {1} = ({2} : Finset ℕ) from by decide] at heq
    rw [Finset.prod_singleton, Finset.prod_singleton] at heq
    omega
  · rw [show Finset.Icc 1 (2 * 1) \ {2} = ({1} : Finset ℕ) from by decide] at heq
    rw [Finset.prod_singleton, Finset.prod_singleton] at heq
    omega
