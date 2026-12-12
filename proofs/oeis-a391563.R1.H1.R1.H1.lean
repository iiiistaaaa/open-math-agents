import OMAReductions.R_oeis_a391563_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a391563_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  refine ⟨5, 7, by norm_num, by norm_num, ?_⟩
  first
    | rfl
    | norm_num [Nat.ofDigits]
    | simp [Nat.ofDigits]
    | decide
    | (rw [Nat.digits_def' (by norm_num) (by norm_num)]; norm_num [Nat.ofDigits])
