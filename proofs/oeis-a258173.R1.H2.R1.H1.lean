import OMAReductions.R_oeis_a258173_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a258173_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  show OMA.S_oeis_a258173.walk 1 0 false = OMA.S_oeis_a258173.table 0 0
  first
  | (rw [OMA.S_oeis_a258173.walk.eq_2, OMA.S_oeis_a258173.walk.eq_3, OMA.S_oeis_a258173.walk.eq_1, OMA.S_oeis_a258173.table]; rfl)
  | (rw [OMA.S_oeis_a258173.walk.eq_2, OMA.S_oeis_a258173.walk.eq_3, OMA.S_oeis_a258173.walk.eq_1, OMA.S_oeis_a258173.table]; simp)
  | (simp [OMA.S_oeis_a258173.walk, OMA.S_oeis_a258173.table])
  | decide
