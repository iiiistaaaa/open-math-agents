import OMAReductions.R_oeis_a082607_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a082607_R1_H1_R1.H2 := by
  intro a ha n
  obtain ⟨h0, hstep⟩ := ha
  cases n with
  | zero =>
    rw [h0]
    exact ⟨by norm_num, 0, Subsingleton.elim _ _⟩
  | succ m =>
    obtain ⟨⟨_, s, hs⟩, _⟩ := hstep m
    refine ⟨?_, (s : ZMod (a (m+1))), ?_⟩
    · rcases Nat.eq_zero_or_pos (a (m+1)) with h | h
      · rw [h, zero_mul] at hs
        exact absurd hs.symm (Nat.succ_ne_zero (s^2))
      · exact h
    · have hc : ((s^2+1 : ℕ) : ZMod (a (m+1))) = 0 := by
        rw [← hs]
        simp [Nat.cast_mul, ZMod.natCast_self]
      push_cast at hc
      exact eq_neg_of_add_eq_zero_left hc
