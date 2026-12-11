import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1.H1 := by
  set_option maxHeartbeats 0 in
  set_option maxRecDepth 100000 in
  intro n k hn hn60 hk hk20
  interval_cases n <;> interval_cases k <;> unfold OMA.S_oeis_a339624.Pal <;> decide +kernel
