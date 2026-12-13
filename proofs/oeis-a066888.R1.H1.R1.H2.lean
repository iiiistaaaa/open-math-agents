import OMAReductions.R_oeis_a066888_R1_H1_R1

theorem OMA.oma_a066888_aux_pos (n p : ℕ) (hp : p.Prime) (h1 : OMA.S_oeis_a066888.T n < p)
    (h2 : p ≤ OMA.S_oeis_a066888.T (n + 1)) : 0 < OMA.S_oeis_a066888.a n :=
  Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp⟩⟩

theorem OMA.solution : OMA.R_oeis_a066888_R1_H1_R1.H2 := by
  intro n h40 hne hpos
  interval_cases n
  · exact absurd rfl hne
  · exact OMA.oma_a066888_aux_pos 2 5 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 3 7 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 4 11 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 5 17 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 6 23 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 7 29 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 8 37 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 9 47 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 10 59 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 11 67 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 12 79 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 13 97 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 14 107 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 15 127 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 16 137 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 17 157 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 18 173 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 19 191 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 20 211 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 21 233 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 22 257 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 23 277 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 24 307 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 25 331 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 26 353 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 27 379 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 28 409 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 29 439 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 30 467 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 31 499 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 32 541 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 33 563 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 34 601 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 35 631 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 36 673 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 37 709 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 38 743 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 39 787 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
  · exact OMA.oma_a066888_aux_pos 40 821 (by norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num) (by unfold OMA.S_oeis_a066888.T; norm_num)
