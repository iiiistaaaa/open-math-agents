import OMAReductions.R_oeis_a051756_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a051756_R1_H2_R1.H1 := by
  intro n _ hn k hk
  subst hn
  obtain ⟨s, _, rfl⟩ := hk
  have h := Finset.card_le_univ s
  rw [Fintype.card_prod, Fintype.card_fin] at h
  show s.card ≤ 2 * ((6 * 2 - 2) / 5)
  omega
