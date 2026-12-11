import OMAReductions.R_oeis_a075855_R1_H2_R1

theorem OMA.aux_black22 (q : ℕ × ℕ) (h : OMA.S_oeis_a075855.Black 2 2 q) :
    q = (0, 0) ∨ q = (1, 1) := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb, hm⟩ := h
  dsimp only at ha hb hm
  have e : a = b := by omega
  subst e
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp

theorem OMA.solution : OMA.R_oeis_a075855_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  show IsGreatest (OMA.S_oeis_a075855.lengths 2 2) 2
  refine ⟨⟨fun i => (i, i), ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    exact ⟨hi, hi, rfl⟩
  · intro i _ j _ h
    exact congrArg Prod.fst h
  · intro i _
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · intro m hm
    obtain ⟨p, hb, hinj, _⟩ := hm
    by_contra hc
    have h0 := OMA.aux_black22 _ (hb 0 (by omega))
    have h1 := OMA.aux_black22 _ (hb 1 (by omega))
    have h2 := OMA.aux_black22 _ (hb 2 (by omega))
    have i01 := hinj 0 (by omega) 1 (by omega)
    have i02 := hinj 0 (by omega) 2 (by omega)
    have i12 := hinj 1 (by omega) 2 (by omega)
    rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
    first
      | exact absurd (i01 (e0.trans e1.symm)) (by decide)
      | exact absurd (i02 (e0.trans e2.symm)) (by decide)
      | exact absurd (i12 (e1.trans e2.symm)) (by decide)
