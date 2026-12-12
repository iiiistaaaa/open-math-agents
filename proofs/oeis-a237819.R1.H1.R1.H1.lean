import OMAReductions.R_oeis_a237819_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a237819_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  have hs : Nat.sqrt (6 - 2) = 2 := by
    show Nat.sqrt (2 * 2) = 2
    exact Nat.sqrt_eq' 2
  refine ⟨2, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hs]; norm_num
  · rw [hs]; norm_num
