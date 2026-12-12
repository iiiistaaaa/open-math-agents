import OMAReductions.R_oeis_a099154_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a099154_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  unfold OMA.S_oeis_a099154.twinPrimesInSquareInterval
  have p1 : Nat.Prime 45821 := by norm_num
  have p2 : Nat.Prime 45823 := by norm_num
  have p3 : Nat.Prime 46049 := by norm_num
  have p4 : Nat.Prime 46051 := by norm_num
  calc 2 = ({45821, 46049} : Finset ℕ).card := (Finset.card_pair (by norm_num)).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, p1, p2⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, p3, p4⟩
