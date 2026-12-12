import OMAReductions.R_oeis_a060432_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a060432_R1_H2_R1.H1 := by
  intro n _ hn D hD
  obtain ⟨S, hS, _, rfl⟩ := hD
  subst hn
  have ha : OMA.S_oeis_a060432.a 1 = 1 := by
    first
    | rfl
    | decide
    | simp [OMA.S_oeis_a060432.a]
    | norm_num [OMA.S_oeis_a060432.a]
  rw [ha]
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  have hmem : (x, y) ∈ ({x, y} : Finset ℤ) ×ˢ ({x, y} : Finset ℤ) := by simp
  have h1 := Finset.le_sup (f := fun xy : ℤ × ℤ => (xy.1 - xy.2).natAbs) hmem
  have h2 : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  unfold OMA.S_oeis_a060432.diameter
  exact Nat.succ_le_of_lt (lt_of_lt_of_le h2 h1)
