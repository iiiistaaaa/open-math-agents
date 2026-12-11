import OMAReductions.R_arxiv_2603_17434_R3_H2_R1_H1_R1

theorem oma_aux1 (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a) (han : a < p^k)
    (hd1 : p^k ∣ a^2 - 1) : a = 1 ∨ a = p^k - 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have e : (c+1)^2 - 1 = c*(c+2) := Nat.sub_eq_of_eq_add (by ring)
  rw [e] at hd1
  by_cases hc : p ∣ c
  · have hc2 : ¬ p ∣ c + 2 := by
      intro h
      have h2 : p ∣ 2 := by
        first
        | exact (Nat.dvd_add_right hc).1 h
        | exact (Nat.dvd_add_iff_right hc).2 h
        | simpa using Nat.dvd_sub' h hc
        | simpa using Nat.dvd_sub h hc
      have := Nat.le_of_dvd (by norm_num) h2
      have := hp.two_le
      omega
    have hcop : Nat.Coprime (p^k) (c+2) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hc2)
    have h : p^k ∣ c := by
      first
      | exact hcop.dvd_of_dvd_mul_right hd1
      | exact hcop.dvd_of_dvd_mul_left hd1
    left
    have : c = 0 := Nat.eq_zero_of_dvd_of_lt h (by omega)
    omega
  · have hcop : Nat.Coprime (p^k) c :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hc)
    have h : p^k ∣ c + 2 := by
      first
      | exact hcop.dvd_of_dvd_mul_left hd1
      | exact hcop.dvd_of_dvd_mul_right hd1
    have := Nat.le_of_dvd (by omega) h
    right
    omega

theorem oma_aux2 (j a : ℕ) (ha1 : 1 ≤ a) (han : a < 8*2^j) (hd1 : 8*2^j ∣ a^2 - 1)
    (hd2 : a ∣ (8*2^j)^2 - 1) : a = 1 ∨ a = 4*2^j - 1 ∨ a = 8*2^j - 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have e : (c+1)^2 - 1 = c*(c+2) := Nat.sub_eq_of_eq_add (by ring)
  rw [e] at hd1
  have h2 : 2 ∣ c*(c+2) := dvd_trans ⟨4*2^j, by ring⟩ hd1
  have hc : 2 ∣ c := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h <;> omega
  obtain ⟨b, rfl⟩ := hc
  have e2 : 2*b*(2*b+2) = 4*(b*(b+1)) := by ring
  have e3 : 8*2^j = 4*2^(j+1) := by ring
  rw [e2, e3] at hd1
  have hd : 2^(j+1) ∣ b*(b+1) := (mul_dvd_mul_iff_left (by norm_num : (4:ℕ) ≠ 0)).1 hd1
  have hr : 2^(j+1) = 2*2^j := by ring
  have hq : 0 < 2^j := by positivity
  by_cases hb : 2 ∣ b
  · have hcop : Nat.Coprime (2^(j+1)) (b+1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    have hdb : 2^(j+1) ∣ b := by
      first
      | exact hcop.dvd_of_dvd_mul_right hd
      | exact hcop.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hdb
    rw [hr] at ht
    generalize 2^j = q at *
    have ht2 : t < 2 := by
      by_contra h
      push_neg at h
      nlinarith
    interval_cases t
    · omega
    · exfalso
      have hb' : b = 2*q := by omega
      subst hb'
      obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
      have e4 : (8*(s+1))^2 - 1 = (2*(2*(s+1))+1)*(16*s+12) + 3 :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [e4] at hd2
      have h3 : 2*(2*(s+1))+1 ∣ 3 := by
        first
        | exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 hd2
        | exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).2 hd2
        | simpa using Nat.dvd_sub' hd2 (dvd_mul_right _ _)
        | simpa using Nat.dvd_sub hd2 (dvd_mul_right _ _)
      have := Nat.le_of_dvd (by norm_num) h3
      omega
  · have hcop : Nat.Coprime (2^(j+1)) b :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hb)
    have hdb : 2^(j+1) ∣ b + 1 := by
      first
      | exact hcop.dvd_of_dvd_mul_left hd
      | exact hcop.dvd_of_dvd_mul_right hd
    obtain ⟨t, ht⟩ := hdb
    rw [hr] at ht
    generalize 2^j = q at *
    have ht2 : t < 3 := by
      by_contra h
      push_neg at h
      nlinarith
    interval_cases t <;> omega

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1_H1_R1.H2 := by
  intro n hn hnp hpp hn4
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have key : ∃ x, OMA.S_arxiv_2603_17434.setA (p^k) ⊆ {1, x, p^k - 1} := by
    by_cases hp2 : p = 2
    · subst hp2
      have hk1 : k ≠ 1 := by
        rintro rfl
        exact hnp (by norm_num)
      have hk2 : k ≠ 2 := by
        rintro rfl
        exact hn4 (by norm_num)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have e : 2^(j+3) = 8*2^j := by ring
      refine ⟨4*2^j - 1, ?_⟩
      rw [e]
      intro a ha
      simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
      obtain ⟨⟨ha1, han⟩, hd1, hd2⟩ := ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases oma_aux2 j a ha1 han hd1 hd2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · refine ⟨1, ?_⟩
      intro a ha
      simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
      obtain ⟨⟨ha1, han⟩, hd1, hd2⟩ := ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases oma_aux1 p k a hp' hp2 ha1 han hd1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  obtain ⟨x, hx⟩ := key
  calc _ ≤ _ := Finset.card_le_card hx
    _ ≤ 3 := by
      first
      | exact Finset.card_le_three
      | exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
