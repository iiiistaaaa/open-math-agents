import OMAReductions.R_oeis_a380414_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a380414_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hq : OMA.S_oeis_a380414.q 0 = 2 := by
    unfold OMA.S_oeis_a380414.q
    rw [Nat.nth_zero]
    apply le_antisymm
    · exact Nat.sInf_le (show IsPrimePow 2 from Nat.prime_two.isPrimePow)
    · apply le_csInf ⟨2, Nat.prime_two.isPrimePow⟩
      intro b hb
      have := (show IsPrimePow b from hb).one_lt
      omega
  have h1 : OMA.S_oeis_a380414.a 1 = OMA.S_oeis_a380414.inner 1 (0 + 1) := rfl
  rw [h1, OMA.S_oeis_a380414.inner]
  simp [OMA.S_oeis_a380414.inner, hq, Nat.totient_two]
