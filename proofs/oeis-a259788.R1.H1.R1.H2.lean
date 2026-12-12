import OMAReductions.R_oeis_a259788_R1_H1_R1

theorem OMA.aux_a259788_sp (q : ℕ) (hq : Nat.Prime q) (hp : Nat.Prime (2 * q + 1)) :
    OMA.S_oeis_a259788.IsSafePrime (2 * q + 1) := ⟨q, hq, rfl, hp⟩

theorem OMA.solution : OMA.R_oeis_a259788_R1_H1_R1.H2 := by
  intro n h300 h24 hne
  have hn : 25 ≤ n := by omega
  by_cases a : n < 47
  · exact ⟨2 * 23 + 1, by omega, by omega, OMA.aux_a259788_sp 23 (by norm_num) (by norm_num)⟩
  by_cases b : n < 59
  · exact ⟨2 * 29 + 1, by omega, by omega, OMA.aux_a259788_sp 29 (by norm_num) (by norm_num)⟩
  by_cases c : n < 83
  · exact ⟨2 * 41 + 1, by omega, by omega, OMA.aux_a259788_sp 41 (by norm_num) (by norm_num)⟩
  by_cases d : n < 107
  · exact ⟨2 * 53 + 1, by omega, by omega, OMA.aux_a259788_sp 53 (by norm_num) (by norm_num)⟩
  by_cases e : n < 167
  · exact ⟨2 * 83 + 1, by omega, by omega, OMA.aux_a259788_sp 83 (by norm_num) (by norm_num)⟩
  by_cases f : n < 179
  · exact ⟨2 * 89 + 1, by omega, by omega, OMA.aux_a259788_sp 89 (by norm_num) (by norm_num)⟩
  by_cases g : n < 227
  · exact ⟨2 * 113 + 1, by omega, by omega, OMA.aux_a259788_sp 113 (by norm_num) (by norm_num)⟩
  by_cases h : n < 263
  · exact ⟨2 * 131 + 1, by omega, by omega, OMA.aux_a259788_sp 131 (by norm_num) (by norm_num)⟩
  · exact ⟨2 * 173 + 1, by omega, by omega, OMA.aux_a259788_sp 173 (by norm_num) (by norm_num)⟩
