import OMAReductions.R_oeis_a339817_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a339817_R1_H1_R1.H1 := by
  intro n y _ _ h
  subst h
  obtain ⟨k, hk⟩ := Nat.totient_even (by norm_num : 2 < 4)
  rw [hk]
  intro hc
  have h3 : y * (k + k) = 3 := by simpa using hc
  have h4 : y * (k + k) = 2 * (y * k) := by ring
  omega
