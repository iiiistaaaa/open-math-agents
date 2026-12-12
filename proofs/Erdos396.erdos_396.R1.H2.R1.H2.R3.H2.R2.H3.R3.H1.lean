import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3

theorem digits_card (p d : ℕ) (hp : 2 ≤ p) : ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ d := by
  induction d with
  | zero =>
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  | succ d ih =>
    have hp0 : 0 < p := by omega
    calc _ ≤ ((((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)) ×ˢ (Finset.range ((p + 1) / 2))).image (fun x : ℕ × ℕ => x.2 + p * x.1)).card := by
          apply Finset.card_le_card
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_range] at hc
          obtain ⟨hc1, hc2⟩ := hc
          rw [Finset.mem_image]
          refine ⟨(c / p, c % p), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
              exact hc1
            · intro r hr
              have h := hc2 (r + 1) (by omega)
              rwa [pow_succ', ← Nat.div_div_eq_div_mul] at h
            · have h := hc2 0 (by omega)
              rw [pow_zero, Nat.div_one] at h
              omega
          · show c % p + p * (c / p) = c
            exact Nat.mod_add_div c p
      _ ≤ _ := Finset.card_image_le
      _ ≤ _ := by
          rw [Finset.card_product, Finset.card_range, pow_succ]
          exact Nat.mul_le_mul_right _ ih

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3.H1
  intro p d hp
  convert digits_card p d hp
