import OMAReductions.R_oeis_a368546_R1_H1_R1

theorem OMA.aux_a368546_small : ∀ c, c < 14 → ∀ b, b < c + 1 → ∀ a, a < b + 1 → 0 < a →
    a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → a = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a368546_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a368546_R1_H1_R1.H1
  intro a b c a' b' hc hab hbc ha'b' hb'c hm hm'
  unfold OMA.S_oeis_a368546.IsMarkov at hm hm'
  obtain ⟨ha, -, -, he⟩ := hm
  obtain ⟨ha', -, -, he'⟩ := hm'
  rw [OMA.aux_a368546_small c (by omega) b (by omega) a (by omega) ha he,
    OMA.aux_a368546_small c (by omega) b' (by omega) a' (by omega) ha' he']
