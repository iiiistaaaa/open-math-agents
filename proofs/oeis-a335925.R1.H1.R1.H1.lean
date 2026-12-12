import OMAReductions.R_oeis_a335925_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a335925_R1_H1_R1.H1 := by
  intro n hn h
  subst h
  have hA : OMA.S_oeis_a335925.A000522 (1 - 1) = 1 := by
    first
      | simp [OMA.S_oeis_a335925.A000522]
      | decide
      | rfl
  have ha : OMA.S_oeis_a335925.a 1 = 1 := by
    first
      | rw [OMA.S_oeis_a335925.a]
      | simp [OMA.S_oeis_a335925.a]
      | exact OMA.S_oeis_a335925.a.eq_2
  show 1 ≤ OMA.S_oeis_a335925.A000522 (1 - 1) ∧ OMA.S_oeis_a335925.a (OMA.S_oeis_a335925.A000522 (1 - 1)) = 1
  rw [hA]
  exact ⟨le_refl 1, ha⟩
