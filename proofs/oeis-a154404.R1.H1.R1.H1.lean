import OMAReductions.R_oeis_a154404_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a154404_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  unfold OMA.S_oeis_a154404.a
  apply Finset.card_pos.mpr
  refine ⟨(3, 2, 1), Finset.mem_filter.mpr ⟨by simp, Nat.prime_three, ⟨1, rfl⟩, ?_⟩⟩
  show 3 + Nat.fib 2 + catalan 1 = 5
  rw [Nat.fib_two, catalan_one]
