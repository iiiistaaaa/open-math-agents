import OMAReductions.R_oeis_a285493_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a285493_R1_H1_R1.H1 := by
  intro a ha n hn
  have h : 1 ≤ n := hn
  have h2 : 0 < a n := (ha n h).1
  exact h2
