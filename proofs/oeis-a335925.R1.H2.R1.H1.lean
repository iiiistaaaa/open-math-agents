import OMAReductions.R_oeis_a335925_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a335925_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a335925_R1_H2_R1.H1
  intro n _ hn m hm
  subst hn
  have h0 : OMA.S_oeis_a335925.A000522 (1 - 1) = 1 := by
    first
      | rfl
      | decide
      | simp [OMA.S_oeis_a335925.A000522]
  rw [h0]
  exact hm.1
