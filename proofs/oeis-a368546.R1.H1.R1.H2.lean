import OMAReductions.R_oeis_a368546_R1_H1_R1

def OMA.aux_a368546_f (c : ℕ) : ℕ := if c = 13 then 5 else if c = 5 then 2 else 1

theorem OMA.aux_a368546_key : ∀ c, c < 14 → ∀ b, b < c + 1 → ∀ a, a < b + 1 →
    0 < a → a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → b = OMA.aux_a368546_f c := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a368546_R1_H1_R1.H2 := by
  intro a b c a' b' hc hab hbc ha'b' hb'c hm hm'
  obtain ⟨ha, _, _, he⟩ := hm
  obtain ⟨ha', _, _, he'⟩ := hm'
  have h1 := OMA.aux_a368546_key c (by omega) b (by omega) a (by omega) ha he
  have h2 := OMA.aux_a368546_key c (by omega) b' (by omega) a' (by omega) ha' he'
  omega
