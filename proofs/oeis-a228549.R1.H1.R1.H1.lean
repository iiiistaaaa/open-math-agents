import OMAReductions.R_oeis_a228549_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a228549_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨2, Nat.prime_two, ?_⟩
  have h2 : Squarefree (2 : ℕ) := Prime.squarefree (Nat.prime_two.prime)
  have ha : OMA.S_oeis_a228549.a 1 = 1 := by
    unfold OMA.S_oeis_a228549.a
    rw [Matrix.det_fin_one, Matrix.of_apply]
    have h2' : Squarefree (((0 : Fin 1) : ℕ) + ((0 : Fin 1) : ℕ) + 2) := by
      first
        | exact h2
        | simpa using h2
    exact if_pos h2'
  rw [ha]
  first
    | decide
    | (rw [Int.cast_one]; decide)
    | simp
    | norm_num
