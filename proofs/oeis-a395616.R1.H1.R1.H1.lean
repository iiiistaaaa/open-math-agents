import OMAReductions.R_oeis_a395616_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a395616_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  unfold OMA.S_oeis_a395616.a
  have hne : Nonempty {σ : Equiv.Perm (ZMod (2 ^ 1)) // OMA.S_oeis_a395616.Good 1 σ} := by
    refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
    · exact Equiv.Perm.isCycle_swap (by decide)
    · rw [Equiv.Perm.support_swap (by decide)]
      first
        | decide
        | (ext x; simp; revert x; decide)
    · first
        | decide
        | (intro i; revert i; decide)
  exact Nat.card_pos_iff.2 ⟨hne, inferInstance⟩
