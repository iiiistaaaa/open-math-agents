import OMAReductions.R_oeis_a363198_R1_H1_R1

theorem OMA.aux_A363198_pow_le (t : ℕ) (B : Finset ℕ) (h : ∀ p ∈ B, t ≤ p) :
    t ^ B.card ≤ ∏ p ∈ B, p := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    calc t ^ s.card * t ≤ (∏ p ∈ s, p) * a := Nat.mul_le_mul h2 h1
      _ = a * ∏ p ∈ s, p := Nat.mul_comm _ _

theorem OMA.aux_A363198_split (N t : ℕ) :
    ∃ c, Nat.primeCounting N ≤ t + c ∧ t ^ c ≤ 4 ^ N := by
  refine ⟨((Nat.primesLE N).filter (fun p => t < p)).card, ?_, ?_⟩
  · rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE N ⊆ Finset.Icc 1 t ∪ (Nat.primesLE N).filter (fun p => t < p) := by
      intro p hp
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
      have := (Nat.mem_primesLE.mp hp).2.one_lt
      by_cases h : t < p
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl ⟨by omega, by omega⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at h1
    omega
  · calc t ^ ((Nat.primesLE N).filter (fun p => t < p)).card
          ≤ ∏ p ∈ (Nat.primesLE N).filter (fun p => t < p), p :=
            OMA.aux_A363198_pow_le t _ (fun p hp => (Finset.mem_filter.mp hp).2.le)
      _ ≤ primorial N := by
          apply Nat.le_of_dvd (primorial_pos N)
          unfold primorial
          apply Finset.prod_dvd_prod_of_subset
          intro p hp
          have := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, this.2⟩
      _ ≤ 4 ^ N := primorial_le_4_pow N

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H2 := by
  intro C
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC
    refine ⟨1, fun n hn => ?_⟩
    rw [Nat.zero_mul]
    have h0 : Nat.primeCounting 0 = 0 := by first | rfl | decide | simp
    omega
  · refine ⟨2 * 2 ^ (4 * C) + 1, fun n hn => ?_⟩
    obtain ⟨c, h1, h2⟩ := OMA.aux_A363198_split (C * n) (2 ^ (4 * C))
    have hc : 2 * c ≤ n := by
      by_contra hlt0
      have hlt : n < 2 * c := by omega
      have e1 : (2 ^ (4 * C)) ^ c = 2 ^ (4 * C * c) := (pow_mul 2 (4 * C) c).symm
      have e2 : (4 : ℕ) ^ (C * n) = 2 ^ (2 * (C * n)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [e1, e2] at h2
      have hlt2 : 2 * (C * n) < 4 * C * c := by
        nlinarith [Nat.mul_lt_mul_of_pos_left hlt hC]
      have : 2 ^ (2 * (C * n)) < 2 ^ (4 * C * c) :=
        Nat.pow_lt_pow_right (by norm_num) hlt2
      exact lt_irrefl _ (this.trans_le h2)
    generalize Nat.primeCounting (C * n) = P at h1 ⊢
    generalize 2 ^ (4 * C) = T at h1 hn
    omega
