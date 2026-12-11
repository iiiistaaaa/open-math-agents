import OMAReductions.R_oeis_a392775_R1_H3_R1

theorem OMA.a_two_eq_three : OMA.S_oeis_a392775.a 2 = 3 := by
  unfold OMA.S_oeis_a392775.a OMA.S_oeis_a392775.leastModulus
  apply le_antisymm
  · apply Nat.sInf_le
    rw [Set.mem_setOf_eq]
    refine ⟨by norm_num, ?_⟩
    intro j hj k hk h
    rw [Finset.mem_Icc] at hj hk
    obtain ⟨hj1, hj2⟩ := hj
    obtain ⟨hk1, hk2⟩ := hk
    interval_cases j <;> interval_cases k <;> first | rfl | (norm_num [Int.ModEq] at h)
  · apply le_csInf
    · refine ⟨3, ?_⟩
      rw [Set.mem_setOf_eq]
      refine ⟨by norm_num, ?_⟩
      intro j hj k hk h
      rw [Finset.mem_Icc] at hj hk
      obtain ⟨hj1, hj2⟩ := hj
      obtain ⟨hk1, hk2⟩ := hk
      interval_cases j <;> interval_cases k <;> first | rfl | (norm_num [Int.ModEq] at h)
    · intro m hm
      rw [Set.mem_setOf_eq] at hm
      obtain ⟨hm0, hm⟩ := hm
      by_contra hlt
      push_neg at hlt
      interval_cases m
      · have := hm 1 (by simp) 2 (by simp) (by norm_num [Int.ModEq])
        omega
      · have := hm 1 (by simp) 2 (by simp) (by norm_num [Int.ModEq])
        omega

theorem OMA.solution : OMA.R_oeis_a392775_R1_H3_R1.H1 := by
  intro n _ hn
  subst hn
  rw [OMA.a_two_eq_three]
  norm_num
