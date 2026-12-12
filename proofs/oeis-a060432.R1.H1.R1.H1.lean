import OMAReductions.R_oeis_a060432_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a060432_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  have ha : OMA.S_oeis_a060432.a 1 = 1 := by
    simp [OMA.S_oeis_a060432.a, Nat.sqrt_one]
  rw [ha]
  simp only [Set.mem_setOf_eq]
  refine ⟨{0, 1}, by decide, ?_, ?_⟩
  · intro d hd
    calc (({0, 1} : Finset ℤ).filter fun x => x + (d : ℤ) ∈ ({0, 1} : Finset ℤ)).card
        ≤ ({0} : Finset ℤ).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          omega
      _ = 1 := by simp
      _ ≤ d := hd
  · decide +kernel
