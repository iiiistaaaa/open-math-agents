import OMAReductions.R_oeis_a075855_R1_H2_R1

lemma OMA.a075855_black2 (q : ℕ × ℕ) (h : OMA.S_oeis_a075855.Black 2 2 q) :
    q = (0,0) ∨ q = (1,1) := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb, hab⟩ := h
  simp only at ha hb hab
  interval_cases a <;> interval_cases b <;> simp_all

theorem OMA.solution : OMA.R_oeis_a075855_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  refine ⟨?_, ?_⟩
  · show (2:ℕ) ∈ OMA.S_oeis_a075855.lengths 2 2
    refine ⟨fun i => if i = 0 then ((0:ℕ),(0:ℕ)) else ((1:ℕ),(1:ℕ)), ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp [OMA.S_oeis_a075855.Black]
    · intro i hi j hj h
      interval_cases i <;> interval_cases j <;> simp_all
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp [OMA.S_oeis_a075855.Adjacent, OMA.S_oeis_a075855.Step]
  · rintro m ⟨p, hb, hinj, -⟩
    show m ≤ 2
    by_contra hm
    push_neg at hm
    have h0 := OMA.a075855_black2 _ (hb 0 (by omega))
    have h1 := OMA.a075855_black2 _ (hb 1 (by omega))
    have h2 := OMA.a075855_black2 _ (hb 2 (by omega))
    have e01 := hinj 0 (by omega) 1 (by omega)
    have e02 := hinj 0 (by omega) 2 (by omega)
    have e12 := hinj 1 (by omega) 2 (by omega)
    clear hinj hb
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
