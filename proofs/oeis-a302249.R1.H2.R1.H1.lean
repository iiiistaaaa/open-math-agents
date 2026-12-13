import OMAReductions.R_oeis_a302249_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a302249_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  have h1 : OMA.S_oeis_a302249.IsRec 1 := ⟨by norm_num, fun k hk hk1 => by omega⟩
  have hm : OMA.S_oeis_a302249.A279254 1 = 1 := by
    show Nat.nth OMA.S_oeis_a302249.IsRec 0 = 1
    rw [Nat.nth_zero]
    apply le_antisymm (Nat.sInf_le h1)
    exact Nat.succ_le_of_lt (Nat.sInf_mem (s := setOf OMA.S_oeis_a302249.IsRec) ⟨1, h1⟩).1
  show OMA.S_oeis_a302249.gdiv (OMA.S_oeis_a302249.A279254 1) ≤ 63
  rw [hm]
  decide +kernel
