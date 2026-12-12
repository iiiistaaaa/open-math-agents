import OMAReductions.R_oeis_a120299_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a120299_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  have hb : OMA.S_oeis_a120299.b 2 = 3 := by decide
  have hc : OMA.S_oeis_a120299.c 2 = 3 := by
    unfold OMA.S_oeis_a120299.c
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    norm_num <;> rfl
  show OMA.S_oeis_a120299.gpf (OMA.S_oeis_a120299.b 2) = OMA.S_oeis_a120299.gpf (OMA.S_oeis_a120299.c 2)
  rw [hb, hc]
