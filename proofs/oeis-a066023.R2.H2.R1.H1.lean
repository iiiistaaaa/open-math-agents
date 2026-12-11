import OMAReductions.R_oeis_a066023_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a066023_R2_H2_R1.H1 := by
  intro p e n m hp hn hm
  classical
  rcases Nat.eq_zero_or_pos e with he | he
  · left
    subst he
    simp
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hx : (-(n : ZMod (p ^ e))) ^ 7 = 1 := by
    have h : ((n ^ 7 + 1 : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    push_cast at h
    linear_combination -h
  have hy : (-(m : ZMod (p ^ e))) ^ 7 = 1 := by
    have h : ((m ^ 7 + 1 : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hm
    push_cast at h
    linear_combination -h
  by_cases h1 : -(n : ZMod (p ^ e)) = 1
  · left
    have h0 : ((7 * (n + 1) : ℕ) : ZMod (p ^ e)) = 0 := by
      push_cast
      linear_combination -7 * h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  right
  obtain ⟨u, hu⟩ : ∃ u : (ZMod (p ^ e))ˣ, (u : ZMod (p ^ e)) = -(n : ZMod (p ^ e)) :=
    ⟨Units.ofPowEqOne _ 7 hx (by norm_num), by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : (ZMod (p ^ e))ˣ, (v : ZMod (p ^ e)) = -(m : ZMod (p ^ e)) :=
    ⟨Units.ofPowEqOne _ 7 hy (by norm_num), by simp⟩
  have hu7 : u ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hx, Units.val_one])
  have hv7 : v ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hv, hy, Units.val_one])
  have hu1 : u ≠ 1 := fun h => h1 (by rw [← hu, h, Units.val_one])
  have hord : orderOf u = 7 := orderOf_eq_prime hu7 hu1
  suffices hsuff : ∃ i : ℕ, i < 7 ∧ v = u ^ i by
    obtain ⟨i, hi, hvi⟩ := hsuff
    refine ⟨i, hi, ?_⟩
    rw [← hu, ← hv, hvi, Units.val_pow_eq_pow_val]
  by_cases hp2 : p = 2
  · exfalso
    subst hp2
    have hc : u ^ (2 ^ (e - 1)) = 1 := by
      have h := ZMod.pow_totient u
      rw [Nat.totient_prime_pow Nat.prime_two he] at h
      simpa using h
    have h7 : 7 ∣ 2 ^ (e - 1) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hc
    have h72 : 7 ∣ 2 := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7
    omega
  haveI : IsCyclic (ZMod (p ^ e))ˣ := by
    first
    | exact ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    | exact (ZMod.isCyclic_units_iff (p ^ e)).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, e, hp, hp.odd_of_ne_two hp2, Or.inl rfl⟩))))
    | exact (ZMod.isCyclic_units_iff _).mpr (by right; right; right; right; exact ⟨p, e, hp, hp.odd_of_ne_two hp2, Or.inl rfl⟩)
  have hcard := IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ e))ˣ) (n := 7) (by norm_num)
  by_contra hne
  push_neg at hne
  have hT : ((Finset.range 7).image (fun i => u ^ i)).card = 7 := by
    rw [Finset.card_image_of_injOn]
    · simp
    intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (x := u)
      (by rw [Set.mem_Iio, hord]; simpa using ha)
      (by rw [Set.mem_Iio, hord]; simpa using hb) hab
  have hvT : v ∉ (Finset.range 7).image (fun i => u ^ i) := by
    intro hvm
    obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hvm
    exact hne i (Finset.mem_range.mp hi) hvi.symm
  have hsub : insert v ((Finset.range 7).image (fun i => u ^ i)) ⊆
      Finset.univ.filter (fun a : (ZMod (p ^ e))ˣ => a ^ 7 = 1) := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ha with rfl | ha
    · exact hv7
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [← pow_mul, mul_comm, pow_mul, hu7, one_pow]
  have h8 := le_trans (Finset.card_le_card hsub) hcard
  first
  | rw [Finset.card_insert_of_notMem hvT, hT] at h8
  | rw [Finset.card_insert_of_not_mem hvT, hT] at h8
  omega
