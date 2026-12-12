import OMAReductions.R_oeis_a097977_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a097977_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨2, Nat.prime_two, ?_, ?_⟩
  · show Squarefree 3
    first
      | exact Irreducible.squarefree Nat.prime_three
      | exact Nat.prime_three.prime.squarefree
      | decide
  · show (3 : ℕ).primeFactors.card = 1
    first
      | rw [Nat.prime_three.primeFactors]; rfl
      | rw [Nat.Prime.primeFactors Nat.prime_three]; simp
      | simp [Nat.prime_three.primeFactors]
      | decide
