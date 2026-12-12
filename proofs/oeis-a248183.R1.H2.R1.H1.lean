import OMAReductions.R_oeis_a248183_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a248183_R1_H2_R1.H1 := by
  intro n _ hn m hm
  subst hn
  have hm0 : 0 < m := hm.1
  have h : Nat.sqrt (2*2^2+4) < 4 := Nat.sqrt_lt'.mpr (by norm_num)
  show (Nat.sqrt (2*2^2+4)-1)/2 ≤ m
  omega
