import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2

namespace OMA.Aux142

lemma val_small (M b : ℕ) (hb : b ≤ M) : ((b : ZMod (4*M+1))).val = b := by
  have h : b < 4*M+1 := by omega
  first
    | exact ZMod.val_natCast_of_lt h
    | exact ZMod.val_cast_of_lt h
    | (rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt h)

lemma G_free {B : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) (hfree : (B : Set ℕ).IsAPOfLengthFree k)
    (s0 δ : ℕ) (hδ : 0 < δ) (hmem : ∀ j < k, s0 + j * δ ∈ B) : False := by
  have hinj : Function.Injective (fun n : ℕ => s0 + n * δ) := by
    intro x y hxy
    have h' : s0 + x * δ = s0 + y * δ := hxy
    exact Nat.eq_of_mul_eq_mul_right hδ (Nat.add_left_cancel h')
  have hsub : ((Finset.image (fun n : ℕ => s0 + n * δ) (Finset.range k) : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact Finset.mem_coe.mpr (hmem j (Finset.mem_range.mp hj))
  have hAP : ((Finset.image (fun n : ℕ => s0 + n * δ) (Finset.range k) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨s0, δ, ?_, ?_⟩
    · have hc : ((Finset.image (fun n : ℕ => s0 + n * δ) (Finset.range k)) : Set ℕ).encard = k := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_range]
      first
        | exact hc
        | (rw [ENat.card_coe_set_eq]; exact hc)
    · ext x
      simp [Finset.mem_image, Finset.mem_range, smul_eq_mul]
  have h2 : (k : ℕ∞) ≤ 1 := hfree _ hsub hAP
  have h3 : k ≤ 1 := by exact_mod_cast h2
  omega

lemma no_nontrivial (M k : ℕ) (hk : 2 ≤ k) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 M)
    (hfree : (B : Set ℕ).IsAPOfLengthFree k) (a d : ZMod (4*M+1))
    (h : ∀ i ∈ Finset.range k, a + i • d ∈ B.image (fun b : ℕ => (b : ZMod (4*M+1)))) :
    d = 0 := by
  haveI : NeZero (4*M+1) := ⟨by omega⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = (a + i • d).val :=
    ⟨fun i => (a + i • d).val, fun _ => rfl⟩
  have hcast : ∀ i, ((c i : ℕ) : ZMod (4*M+1)) = a + i • d := by
    intro i
    rw [hc_def]
    first
      | exact ZMod.natCast_zmod_val _
      | simp
  have hc : ∀ i < k, c i ∈ B := by
    intro i hi
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (h i (Finset.mem_range.mpr hi))
    have hbe' : ((b : ℕ) : ZMod (4*M+1)) = a + i • d := hbe
    have hbM := Finset.mem_Icc.mp (hB hb)
    have hcb : c i = b := by
      rw [hc_def, ← hbe']
      exact val_small M b hbM.2
    rw [hcb]; exact hb
  have hbd : ∀ i < k, 1 ≤ c i ∧ c i ≤ M := fun i hi => Finset.mem_Icc.mp (hB (hc i hi))
  have hstep : ∀ i, i + 1 < k → (c (i+1) : ℤ) - c i = (c 1 : ℤ) - c 0 := by
    intro i hi
    have b0 := hbd 0 (by omega)
    have b1 := hbd 1 (by omega)
    have bi := hbd i (by omega)
    have bi1 := hbd (i+1) hi
    have z0l : (1:ℤ) ≤ c 0 := by exact_mod_cast b0.1
    have z0u : (c 0 : ℤ) ≤ M := by exact_mod_cast b0.2
    have z1l : (1:ℤ) ≤ c 1 := by exact_mod_cast b1.1
    have z1u : (c 1 : ℤ) ≤ M := by exact_mod_cast b1.2
    have zil : (1:ℤ) ≤ c i := by exact_mod_cast bi.1
    have ziu : (c i : ℤ) ≤ M := by exact_mod_cast bi.2
    have zi1l : (1:ℤ) ≤ c (i+1) := by exact_mod_cast bi1.1
    have zi1u : (c (i+1) : ℤ) ≤ M := by exact_mod_cast bi1.2
    have hz : (((c (i+1) : ℤ) - c i - ((c 1 : ℤ) - c 0) : ℤ) : ZMod (4*M+1)) = 0 := by
      push_cast
      rw [hcast (i+1), hcast i, hcast 1, hcast 0]
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring1
    have hdvd : ((4*M+1 : ℕ) : ℤ) ∣ ((c (i+1) : ℤ) - c i - ((c 1 : ℤ) - c 0)) := by
      first
        | exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        | exact (CharP.intCast_eq_zero_iff (ZMod (4*M+1)) (4*M+1) _).mp hz
    obtain ⟨q, hq⟩ := hdvd
    push_cast at hq
    have hMz : (0:ℤ) ≤ M := by positivity
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hneg | hzero | hpos
      · have h1 : q ≤ -1 := by omega
        have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℤ) ≤ 4*M+1)
        nlinarith
      · exact hzero
      · have h1 : 1 ≤ q := by omega
        have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℤ) ≤ 4*M+1)
        nlinarith
    rw [hq0, mul_zero] at hq
    linarith
  have h4 : ∀ i, i < k → (c i : ℤ) = c 0 + (i:ℤ) * ((c 1 : ℤ) - c 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have e := hstep i hi
      have ih' := ih (by omega)
      push_cast
      linear_combination e + ih'
  by_contra hd
  have hne : c 0 ≠ c 1 := by
    intro heq
    apply hd
    have h01 : a + (1:ℕ) • d = a + (0:ℕ) • d := by
      rw [← hcast 1, ← hcast 0, heq]
    simpa using h01
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply G_free hk hfree (c 0) (c 1 - c 0) (by omega)
    intro j hj
    have e : c 0 + j * (c 1 - c 0) = c j := by
      zify [hlt.le]
      linear_combination -(h4 j hj)
    rw [e]; exact hc j hj
  · apply G_free hk hfree (c (k-1)) (c 0 - c 1) (by omega)
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + j := ⟨k - 1 - j, by omega⟩
    have e1 := h4 m (by omega)
    have e2 := h4 (k-1) (by omega)
    have hKz : ((k - 1 : ℕ) : ℤ) = (m : ℤ) + j := by exact_mod_cast hm
    have e : c (k-1) + j * (c 0 - c 1) = c m := by
      zify [hlt.le]
      linear_combination e2 - e1 + ((c 1 : ℤ) - c 0) * hKz
    rw [e]; exact hc m (by omega)

end OMA.Aux142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2.H2
  intro k M hk B hB hfree
  refine ⟨B.image (fun b : ℕ => (b : ZMod (4*M+1))), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp (hB (Finset.mem_coe.mp hx))
    have hy' := Finset.mem_Icc.mp (hB (Finset.mem_coe.mp hy))
    have h : ((x : ℕ) : ZMod (4*M+1)).val = ((y : ℕ) : ZMod (4*M+1)).val := congrArg ZMod.val hxy
    rw [OMA.Aux142.val_small M x hx'.2, OMA.Aux142.val_small M y hy'.2] at h
    exact h
  · calc _ ≤ ((B.image (fun b : ℕ => (b : ZMod (4*M+1)))).image (fun a => (a, (0 : ZMod (4*M+1))))).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨ha, -⟩, hall⟩ := hp
          have hd := OMA.Aux142.no_nontrivial M k (by omega) B hB hfree p.1 p.2 hall
          rw [Finset.mem_image]
          refine ⟨p.1, ha, ?_⟩
          first
            | exact Prod.ext rfl hd.symm
            | (ext <;> simp [hd])
      _ ≤ (B.image (fun b : ℕ => (b : ZMod (4*M+1)))).card := Finset.card_image_le
      _ ≤ B.card := Finset.card_image_le
      _ ≤ M := by
          have := Finset.card_le_card hB
          rw [Nat.card_Icc] at this
          omega
