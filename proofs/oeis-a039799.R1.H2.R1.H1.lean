import OMAReductions.R_oeis_a039799_R1_H2_R1

open OMA.S_oeis_a039799

theorem a039799_memPS {s : Finset ℕ} {t : ℕ} :
    t ∈ pairSums s ↔ ∃ a b, a ∈ s ∧ b ∈ s ∧ a < b ∧ a + b = t := by
  unfold pairSums
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp1
    exact ⟨p.1, p.2, ha, hb, hp2, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩, rfl⟩

theorem a039799_lowCheck : ∀ u ∈ (Finset.Icc 1 8).powerset,
    ((pairSums u ∩ pairSums (Finset.Icc 1 8 \ u)).filter (fun t => t ≤ 9)).card ≤ 3 := by
  decide +kernel

theorem a039799_highCheck : ∀ u ∈ (Finset.Icc 7 14).powerset,
    ((pairSums u ∩ pairSums (Finset.Icc 7 14 \ u)).filter (fun t => 21 ≤ t)).card ≤ 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a039799_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a039799_R1_H2_R1.H1
  intro n _ hn m hm
  subst hn
  simp only [commonSumCounts, Set.mem_setOf_eq] at hm
  obtain ⟨s, hs, rfl⟩ := hm
  show (pairSums s ∩ pairSums (Finset.Icc 1 14 \ s)).card ≤ 17
  have hsub : ∀ x ∈ s, 1 ≤ x ∧ x ≤ 14 := fun x hx => Finset.mem_Icc.1 (hs hx)
  set C := pairSums s ∩ pairSums (Finset.Icc 1 14 \ s) with hC
  have key : C ⊆ C.filter (fun t => t ≤ 9) ∪ C.filter (fun t => 10 ≤ t ∧ t ≤ 20) ∪ C.filter (fun t => 21 ≤ t) := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : t ≤ 9
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · by_cases h2 : t ≤ 20
      · exact Or.inl (Or.inr ⟨ht, by omega, h2⟩)
      · exact Or.inr ⟨ht, by omega⟩
  have c1 : (C.filter (fun t => t ≤ 9)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card ?_) (a039799_lowCheck (s.filter (fun x => x < 9)) ?_)
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      obtain ⟨htC, ht9⟩ := ht
      rw [hC, Finset.mem_inter] at htC
      obtain ⟨h1, h2⟩ := htC
      refine ⟨Finset.mem_inter.2 ⟨?_, ?_⟩, ht9⟩
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := a039799_memPS.1 h1
        have := hsub a ha
        exact a039799_memPS.2 ⟨a, b, Finset.mem_filter.2 ⟨ha, by omega⟩, Finset.mem_filter.2 ⟨hb, by omega⟩, hab, rfl⟩
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := a039799_memPS.1 h2
        rw [Finset.mem_sdiff] at ha hb
        have ha' := Finset.mem_Icc.1 ha.1
        exact a039799_memPS.2 ⟨a, b, Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun h => ha.2 (Finset.mem_filter.1 h).1⟩, Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun h => hb.2 (Finset.mem_filter.1 h).1⟩, hab, rfl⟩
    · rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_filter] at hx
      have := hsub x hx.1
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have c3 : (C.filter (fun t => 21 ≤ t)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card ?_) (a039799_highCheck (s.filter (fun x => 7 ≤ x)) ?_)
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      obtain ⟨htC, ht9⟩ := ht
      rw [hC, Finset.mem_inter] at htC
      obtain ⟨h1, h2⟩ := htC
      refine ⟨Finset.mem_inter.2 ⟨?_, ?_⟩, ht9⟩
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := a039799_memPS.1 h1
        have := hsub a ha
        have := hsub b hb
        exact a039799_memPS.2 ⟨a, b, Finset.mem_filter.2 ⟨ha, by omega⟩, Finset.mem_filter.2 ⟨hb, by omega⟩, hab, rfl⟩
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := a039799_memPS.1 h2
        rw [Finset.mem_sdiff] at ha hb
        have ha' := Finset.mem_Icc.1 ha.1
        have hb' := Finset.mem_Icc.1 hb.1
        exact a039799_memPS.2 ⟨a, b, Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun h => ha.2 (Finset.mem_filter.1 h).1⟩, Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun h => hb.2 (Finset.mem_filter.1 h).1⟩, hab, rfl⟩
    · rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_filter] at hx
      have := hsub x hx.1
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have c2 : (C.filter (fun t => 10 ≤ t ∧ t ≤ 20)).card ≤ 11 := by
    calc (C.filter (fun t => 10 ≤ t ∧ t ≤ 20)).card ≤ (Finset.Icc 10 20).card :=
          Finset.card_le_card (fun t ht => Finset.mem_Icc.2 (Finset.mem_filter.1 ht).2)
      _ = 11 := by simp
  have h3 := Finset.card_le_card key
  have h4 := Finset.card_union_le (C.filter (fun t => t ≤ 9) ∪ C.filter (fun t => 10 ≤ t ∧ t ≤ 20)) (C.filter (fun t => 21 ≤ t))
  have h5 := Finset.card_union_le (C.filter (fun t => t ≤ 9)) (C.filter (fun t => 10 ≤ t ∧ t ≤ 20))
  omega
