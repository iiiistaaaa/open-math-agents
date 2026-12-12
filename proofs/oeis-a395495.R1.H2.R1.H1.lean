import OMAReductions.R_oeis_a395495_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a395495_R1_H2_R1.H1 := by
  intro n _ hn m hm
  subst hn
  obtain ⟨c, ⟨hpoly, _⟩, rfl⟩ := hm
  have hconn : (OMA.S_oeis_a395495.squareGrid.induce (c : Set OMA.S_oeis_a395495.Cell)).Connected := hpoly
  obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
  have hpos : 0 < c.card := Finset.card_pos.mpr ⟨x, Finset.mem_coe.mp hx⟩
  rw [if_pos (by norm_num)]
  omega
