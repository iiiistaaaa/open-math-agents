import OMAReductions.R_oeis_a306996_R1_H2_R1

theorem OMA.aux_a306996_w (q : ℕ) (hq : q < 30011) (h1 : Nat.Prime q)
    (h2 : Nat.Prime (4 * 30011 + q)) : 0 < OMA.S_oeis_a306996.countPrimes 30011 := by
  unfold OMA.S_oeis_a306996.countPrimes
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, h1, h2⟩⟩

theorem OMA.solution : OMA.R_oeis_a306996_R1_H2_R1.H1 := by
  intro p _ _ hp
  subst hp
  first
    | exact OMA.aux_a306996_w 3 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 5 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 11 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 17 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 23 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 29 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 41 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 47 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 53 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 59 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 71 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 83 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 89 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 101 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 107 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 113 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 131 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 137 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 149 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 167 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 173 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 179 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 191 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 197 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 227 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 233 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 239 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 251 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 257 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 263 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 269 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 281 (by norm_num) (by norm_num) (by norm_num)
    | exact OMA.aux_a306996_w 293 (by norm_num) (by norm_num) (by norm_num)
