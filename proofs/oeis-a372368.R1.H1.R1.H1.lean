import OMAReductions.R_oeis_a372368_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a372368_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  show 1 ≤ (OMA.S_oeis_a372368.seqList 1).getD 0 0
  first
    | (simp [OMA.S_oeis_a372368.seqList])
    | (rw [OMA.S_oeis_a372368.seqList.eq_2, OMA.S_oeis_a372368.seqList.eq_1]; simp)
    | (exact Nat.le_of_eq rfl)
