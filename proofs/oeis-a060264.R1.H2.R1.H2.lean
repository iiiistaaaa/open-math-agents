import OMAReductions.R_oeis_a060264_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a060264_R1_H2_R1.H2 := by
  intro n hn hn3 p hpmem
  obtain ⟨hp, hinj⟩ := hpmem
  unfold OMA.S_oeis_a060264.a OMA.S_oeis_a060264.firstPrimeAfter
  by_cases h : 2 * n + 1 ≤ p
  · exact Nat.find_min' _ ⟨h, hp⟩
  · exfalso
    rcases hp.eq_two_or_odd with h2 | hodd
    · subst h2
      have := hinj (show (1:ℕ) ∈ Set.Icc 1 n from Set.mem_Icc.mpr ⟨by omega, by omega⟩)
        (show (3:ℕ) ∈ Set.Icc 1 n from Set.mem_Icc.mpr ⟨by omega, by omega⟩) (by norm_num)
      omega
    · have hp2 := hp.two_le
      obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      have heq : (fun i : ℕ => i ^ 2 % p) k = (fun i : ℕ => i ^ 2 % p) (k + 1) := by
        show k ^ 2 % p = (k + 1) ^ 2 % p
        rw [show (k + 1) ^ 2 = k ^ 2 + p by rw [hk]; ring, Nat.add_mod_right]
      have := hinj (show k ∈ Set.Icc 1 n from Set.mem_Icc.mpr ⟨by omega, by omega⟩)
        (show k + 1 ∈ Set.Icc 1 n from Set.mem_Icc.mpr ⟨by omega, by omega⟩) heq
      omega
