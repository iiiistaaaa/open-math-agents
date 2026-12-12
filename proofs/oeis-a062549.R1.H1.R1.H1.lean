import OMAReductions.R_oeis_a062549_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a062549_R1_H1_R1.H1 := by
  intro n hn hdvd h3
  subst h3
  have hS : OMA.S_oeis_a062549.S 3 = 10 := by
    first
      | rfl
      | decide
      | simp [OMA.S_oeis_a062549.S, Finset.sum_range_succ, Nat.factorial]
  have hL : OMA.S_oeis_a062549.largestPrimeFactor 10 = 5 := by
    unfold OMA.S_oeis_a062549.largestPrimeFactor
    apply IsGreatest.csSup_eq
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro p ⟨hp, hpd⟩
    have hp10 : p ≤ 10 := Nat.le_of_dvd (by norm_num) hpd
    revert hp hpd
    interval_cases p <;> decide
  unfold OMA.S_oeis_a062549.a
  rw [hS, hL]
  apply le_antisymm
  · apply Nat.sInf_le
    show 10 ∣ Nat.factorial 5
    decide
  · apply le_csInf ⟨5, by show 10 ∣ Nat.factorial 5; decide⟩
    intro m hm
    have hm' : 10 ∣ m.factorial := hm
    rcases Nat.lt_or_ge m 5 with hc | hc
    · exfalso
      revert hm'
      interval_cases m <;> decide
    · exact hc
