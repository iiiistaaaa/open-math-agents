import OMAReductions.R_oeis_a060264_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a060264_R1_H2_R1.H1 := by
  intro n _ hn p hpmem
  obtain ⟨hp, hinj⟩ := hpmem
  subst hn
  have h7 : 7 ≤ p := by
    by_contra h
    push_neg at h
    interval_cases p
    · norm_num at hp
    · norm_num at hp
    · have := hinj (show (1:ℕ) ∈ Set.Icc 1 3 from ⟨by norm_num, by norm_num⟩)
        (show (3:ℕ) ∈ Set.Icc 1 3 from ⟨by norm_num, by norm_num⟩) (by decide)
      omega
    · have := hinj (show (1:ℕ) ∈ Set.Icc 1 3 from ⟨by norm_num, by norm_num⟩)
        (show (2:ℕ) ∈ Set.Icc 1 3 from ⟨by norm_num, by norm_num⟩) (by decide)
      omega
    · norm_num at hp
    · have := hinj (show (2:ℕ) ∈ Set.Icc 1 3 from ⟨by norm_num, by norm_num⟩)
        (show (3:ℕ) ∈ Set.Icc 1 3 from ⟨by norm_num, by norm_num⟩) (by decide)
      omega
    · norm_num at hp
  unfold OMA.S_oeis_a060264.a OMA.S_oeis_a060264.firstPrimeAfter
  exact Nat.find_min' _ ⟨by omega, hp⟩
