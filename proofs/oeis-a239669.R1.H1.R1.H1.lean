import OMAReductions.R_oeis_a239669_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a239669_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a239669_R1_H1_R1.H1
  intro p _ h1 h2
  exfalso
  subst h2
  exact absurd h1 (lt_irrefl 13)
