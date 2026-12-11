import OMAReductions.R_oeis_a285493_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a285493_R1_H1_R1.H2 := by
  intro a ha x hx y hy hxy
  simp only [Set.mem_setOf_eq] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy ((ha y (by omega)).2.1 x (by omega) h)
  · exact h
  · exact absurd hxy.symm ((ha x (by omega)).2.1 y (by omega) h)
