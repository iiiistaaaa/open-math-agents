import OMAReductions.R_oeis_a257928_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a257928_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨13, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  first
  | decide +kernel
  | (simp only [Nat.mul_one, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]; norm_num)
