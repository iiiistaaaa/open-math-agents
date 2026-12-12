import OMAReductions.R_oeis_a317357_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a317357_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  unfold Nat.ModEq
  first
    | decide +kernel
    | (simp [Finset.sum_Icc_succ_top])
    | (rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide +kernel]; norm_num)
