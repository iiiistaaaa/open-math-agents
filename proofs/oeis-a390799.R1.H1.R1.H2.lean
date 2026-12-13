import OMAReductions.R_oeis_a390799_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a390799_R1_H1_R1.H2 := by
  intro n h40 hn1 hpos
  interval_cases n <;> first | omega | decide +kernel
