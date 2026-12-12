import OMAReductions.R_oeis_a332710_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a332710_R1_H2_R1.H1 := by
  intro n _ hn m hm
  subst hn
  obtain ⟨k, hk3, hk, rfl⟩ := hm
  have hk' : k = 3 := by omega
  subst hk'
  have hpos : 0 < OMA.S_oeis_a332710.T 3 3 := by
    show 0 < Nat.card {π : Equiv.Perm (Fin (2 + 1)) // (π 0).val = 2 ∧ ∀ i, π i ≠ i ∧ π i ≠ finRotate (2 + 1) i}
    exact Nat.card_pos_iff.2 ⟨⟨⟨(finRotate 3).symm, by decide +kernel⟩⟩, inferInstance⟩
  have hb : OMA.S_oeis_a332710.b 3 = 1 := by
    first
      | decide +kernel
      | (simp [OMA.S_oeis_a332710.b, Finset.sum_range_succ]; norm_num [Nat.choose, Nat.factorial])
  rw [hb]
  omega
