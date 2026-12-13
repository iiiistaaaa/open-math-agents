import OMAReductions.R_oeis_a373774_R1

namespace OMA.Aux373774

open OMA.S_oeis_a373774

theorem cassZ (k : ℕ) :
    ((Nat.fib k : ℤ) ^ 2 + (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2)
      = (-1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have h : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast h0
    rw [h]
    linear_combination -ih

theorem dOcZ (k e : ℕ) :
    (Nat.fib (k + e + 2) : ℤ) * Nat.fib k - Nat.fib (k + 1) * Nat.fib (k + e + 1) =
      Nat.fib (e + 1) * ((Nat.fib k : ℤ) ^ 2 + (Nat.fib k : ℤ) * (Nat.fib (k + 1) : ℤ)
        - (Nat.fib (k + 1) : ℤ) ^ 2) := by
  have h1 : Nat.fib (k + e + 1) = Nat.fib k * Nat.fib e + Nat.fib (k + 1) * Nat.fib (e + 1) :=
    Nat.fib_add k e
  have h2 : Nat.fib (k + e + 2) = Nat.fib k * Nat.fib (e + 1) + Nat.fib (k + 1) * Nat.fib (e + 2) := by
    rw [show k + e + 2 = k + (e + 1) + 1 by ring]; exact Nat.fib_add k (e + 1)
  have h3 : Nat.fib (e + 2) = Nat.fib e + Nat.fib (e + 1) := Nat.fib_add_two
  rw [h1, h2, h3]; push_cast; ring

theorem seq_formula (s : ℕ → ℤ) (hs : ∀ k, s (k + 2) = s (k + 1) + s k) (n : ℕ) :
    s (n + 1) = s 0 * Nat.fib n + s 1 * Nat.fib (n + 1) := by
  have key : ∀ n, s (n + 1) = s 0 * Nat.fib n + s 1 * Nat.fib (n + 1) ∧
      s (n + 2) = s 0 * Nat.fib (n + 1) + s 1 * Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp only [zero_add, Nat.fib_zero, Nat.fib_one, Nat.cast_zero, Nat.cast_one]; ring
      · rw [hs 0]
        simp only [zero_add, Nat.fib_one, Nat.fib_two, Nat.cast_one]; ring
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h2' : s (n + 1 + 1) = s 0 * Nat.fib (n + 1) + s 1 * Nat.fib (n + 1 + 1) := h2
      have f1 : (Nat.fib (n + 1 + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := by
        exact_mod_cast (Nat.fib_add_two (n := n + 1))
      have f2 : (Nat.fib (n + 1 + 1) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
        exact_mod_cast (Nat.fib_add_two (n := n))
      refine ⟨h2', ?_⟩
      rw [hs (n + 1), h2', h1, f1, f2]; ring
  exact (key n).1

theorem cass_ne (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((Nat.fib k : ZMod p) ^ 2 + (Nat.fib k : ZMod p) * (Nat.fib (k + 1) : ZMod p)
      - (Nat.fib (k + 1) : ZMod p) ^ 2) ≠ 0 := by
  intro h0
  have h := congrArg (Int.cast : ℤ → ZMod p) (cassZ k)
  push_cast at h
  exact pow_ne_zero (k + 1) (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))
    (by linear_combination h0 - h)

theorem ratio_inj (p : ℕ) [Fact p.Prime] (N : ℕ)
    (hN : ∀ i, 0 < i → i < N → (Nat.fib i : ZMod p) ≠ 0) :
    Set.InjOn (fun k : ℕ => (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹)
      (Finset.Icc 1 (N - 1) : Set ℕ) := by
  have key : ∀ k j, 1 ≤ k → k < j → j ≤ N - 1 →
      (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹ ≠
        (Nat.fib (j + 1) : ZMod p) * (Nat.fib j : ZMod p)⁻¹ := by
    intro k j hk hkj hj heq
    obtain ⟨e, rfl⟩ : ∃ e, j = k + e + 1 := ⟨j - k - 1, by omega⟩
    rw [show k + e + 1 + 1 = k + e + 2 by ring] at heq
    have hk0 : (Nat.fib k : ZMod p) ≠ 0 := hN k (by omega) (by omega)
    have hj0 : (Nat.fib (k + e + 1) : ZMod p) ≠ 0 := hN _ (by omega) (by omega)
    have he0 : (Nat.fib (e + 1) : ZMod p) ≠ 0 := hN _ (by omega) (by omega)
    have hc := cass_ne p k
    have hd := congrArg (Int.cast : ℤ → ZMod p) (dOcZ k e)
    push_cast at hd
    have hx := mul_inv_cancel₀ hk0
    have hy := mul_inv_cancel₀ hj0
    have h2 : (Nat.fib (k + e + 2) : ZMod p) * Nat.fib k
        - Nat.fib (k + 1) * Nat.fib (k + e + 1) = 0 := by
      linear_combination (-((Nat.fib k : ZMod p) * Nat.fib (k + e + 1))) * heq
        + ((Nat.fib (k + 1) : ZMod p) * Nat.fib (k + e + 1)) * hx
        - ((Nat.fib (k + e + 2) : ZMod p) * Nat.fib k) * hy
    exact mul_ne_zero he0 hc (by linear_combination h2 - hd)
  intro k hk j hj hkj
  simp only [Finset.coe_Icc, Set.mem_Icc] at hk hj
  rcases lt_trichotomy k j with h | h | h
  · exact absurd hkj (key k j hk.1 h hj.2)
  · exact h
  · exact absurd hkj.symm (key j k hj.1 h hk.2)

theorem ratio_card (p : ℕ) [Fact p.Prime] (N : ℕ)
    (hN : ∀ i, 0 < i → i < N → (Nat.fib i : ZMod p) ≠ 0) :
    ((Finset.Icc 1 (N - 1)).image
      (fun k : ℕ => (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹)).card = N - 1 := by
  rw [Finset.card_image_of_injOn (ratio_inj p N hN), Nat.card_Icc]
  omega

theorem backward (p : ℕ) (hp : p.Prime) (hF : p ∣ Nat.fib (p + 1))
    (hmin : ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j) : IsA000057 p := by
  haveI := Fact.mk hp
  refine ⟨hp, fun s hs => ?_⟩
  have hN : ∀ i, 0 < i → i < p + 1 → (Nat.fib i : ZMod p) ≠ 0 := fun i h1 h2 h =>
    hmin i h1 h2 ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  have hcard := ratio_card p (p + 1) hN
  have huniv : (Finset.Icc 1 (p + 1 - 1)).image
      (fun k : ℕ => (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, ZMod.card]; omega)
  by_cases hx : ((s 0 : ℤ) : ZMod p) = 0
  · exact ⟨0, (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hx⟩
  have hmem : ((s 1 : ℤ) : ZMod p) * ((s 0 : ℤ) : ZMod p)⁻¹ ∈ (Finset.Icc 1 (p + 1 - 1)).image
      (fun k : ℕ => (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹) := by
    rw [huniv]; exact Finset.mem_univ _
  obtain ⟨k, hk, hkr⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_Icc] at hk
  have hkr' : (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹
      = ((s 1 : ℤ) : ZMod p) * ((s 0 : ℤ) : ZMod p)⁻¹ := hkr
  have hk0 : (Nat.fib k : ZMod p) ≠ 0 := hN k (by omega) (by omega)
  have hxinv := mul_inv_cancel₀ hx
  have hkinv := mul_inv_cancel₀ hk0
  have hyx : ((s 1 : ℤ) : ZMod p) * Nat.fib k - ((s 0 : ℤ) : ZMod p) * Nat.fib (k + 1) = 0 := by
    linear_combination (-(((s 0 : ℤ) : ZMod p) * Nat.fib k)) * hkr'
      + (((s 0 : ℤ) : ZMod p) * Nat.fib (k + 1)) * hkinv
      - (((s 1 : ℤ) : ZMod p) * Nat.fib k) * hxinv
  have hadd0 := Nat.fib_add k (p - k)
  rw [show k + (p - k) = p by omega] at hadd0
  have hadd : (Nat.fib (p + 1) : ZMod p)
      = Nat.fib k * Nat.fib (p - k) + Nat.fib (k + 1) * Nat.fib (p - k + 1) := by
    simp only [hadd0, Nat.cast_add, Nat.cast_mul]
  have hzero : (Nat.fib (p + 1) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hF
  have hS := congrArg (Int.cast : ℤ → ZMod p) (seq_formula s hs (p - k))
  push_cast at hS
  have hprod : ((s (p - k + 1) : ℤ) : ZMod p) * Nat.fib k = 0 := by
    linear_combination (Nat.fib k : ZMod p) * hS + (Nat.fib (p - k + 1) : ZMod p) * hyx
      + ((s 0 : ℤ) : ZMod p) * hzero - ((s 0 : ℤ) : ZMod p) * hadd
  have hS0 := (mul_eq_zero.mp hprod).resolve_right hk0
  exact ⟨p - k + 1, (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hS0⟩

theorem forward (p : ℕ) (h : IsA000057 p) : p.Prime ∧ p ∣ Nat.fib (p + 1) ∧
    ∀ j : ℕ, 0 < j → j < p + 1 → ¬ p ∣ Nat.fib j := by
  classical
  obtain ⟨hp, hs⟩ := h
  haveI := Fact.mk hp
  have hcz : ∀ n, (Nat.fib n : ZMod p) = 0 ↔ p ∣ Nat.fib n := fun n =>
    CharP.cast_eq_zero_iff (ZMod p) p _
  have hex : ∃ z, 0 < z ∧ (Nat.fib z : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hs (fun k => (Nat.fib (k + 1) : ℤ)) (fun k => by
      show (Nat.fib (k + 2 + 1) : ℤ) = Nat.fib (k + 1 + 1) + Nat.fib (k + 1)
      have h0 : (Nat.fib (k + 2 + 1) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 1))
      linear_combination h0)
    exact ⟨k + 1, by omega, (hcz _).mpr (Int.natCast_dvd_natCast.mp hk)⟩
  obtain ⟨z, hz, hmin'⟩ : ∃ z, (0 < z ∧ (Nat.fib z : ZMod p) = 0) ∧
      ∀ i, i < z → ¬ (0 < i ∧ (Nat.fib i : ZMod p) = 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hmin : ∀ i, 0 < i → i < z → (Nat.fib i : ZMod p) ≠ 0 := fun i h1 h2 h3 =>
    hmin' i h2 ⟨h1, h3⟩
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have h1 : z = 1 := by omega
    have h2 := hz.2
    rw [h1, Nat.fib_one, Nat.cast_one] at h2
    exact one_ne_zero h2
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have hup : w + 1 - 1 ≤ p := by
    have h1 := ratio_card p (w + 1) hmin
    have h2 := Finset.card_le_univ ((Finset.Icc 1 (w + 1 - 1)).image
      (fun k : ℕ => (Nat.fib (k + 1) : ZMod p) * (Nat.fib k : ZMod p)⁻¹))
    rw [h1, ZMod.card] at h2
    exact h2
  have hlow : p + 1 ≤ w + 1 := by
    by_contra hlt
    have hex2 : ∃ a : ZMod p, a ∉ (Finset.range w).image
        (fun r : ℕ => -(Nat.fib r : ZMod p) * (Nat.fib (r + 1) : ZMod p)⁻¹) := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have h1 := congrArg Finset.card (Finset.eq_univ_of_forall hcon)
      have h2 : ((Finset.range w).image
          (fun r : ℕ => -(Nat.fib r : ZMod p) * (Nat.fib (r + 1) : ZMod p)⁻¹)).card ≤ w :=
        Finset.card_image_le.trans (by simp)
      rw [Finset.card_univ, ZMod.card] at h1
      omega
    obtain ⟨a, ha⟩ := hex2
    obtain ⟨A, hA⟩ := ZMod.intCast_surjective a
    have hQ : ∀ n, (Nat.fib n : ZMod p) + a * Nat.fib (n + 1) ≠ 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases hnz : w + 1 ≤ n
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + (w + 1) := ⟨n - (w + 1), by omega⟩
          have c1 : Nat.fib (n' + (w + 1))
              = Nat.fib n' * Nat.fib w + Nat.fib (n' + 1) * Nat.fib (w + 1) := Nat.fib_add n' w
          have c2 : Nat.fib (n' + (w + 1) + 1)
              = Nat.fib n' * Nat.fib (w + 1) + Nat.fib (n' + 1) * Nat.fib (w + 1 + 1) :=
            Nat.fib_add n' (w + 1)
          have c3 : Nat.fib (w + 1 + 1) = Nat.fib w + Nat.fib (w + 1) := Nat.fib_add_two
          have hw0 : (Nat.fib w : ZMod p) ≠ 0 := hmin w (by omega) (by omega)
          simp only [c1, c2, c3, Nat.cast_add, Nat.cast_mul, hz.2] at hn
          have h3 : (Nat.fib w : ZMod p) * ((Nat.fib n' : ZMod p) + a * Nat.fib (n' + 1)) = 0 := by
            linear_combination hn
          exact ih n' (by omega) ((mul_eq_zero.mp h3).resolve_left hw0)
        · by_cases hnw : n = w
          · rw [hnw, hz.2, mul_zero, add_zero] at hn
            exact hmin w (by omega) (by omega) hn
          · have hn1 : (Nat.fib (n + 1) : ZMod p) ≠ 0 := hmin (n + 1) (by omega) (by omega)
            have hinv := mul_inv_cancel₀ hn1
            apply ha
            rw [Finset.mem_image]
            refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
            show -(Nat.fib n : ZMod p) * (Nat.fib (n + 1) : ZMod p)⁻¹ = a
            linear_combination (-(Nat.fib (n + 1) : ZMod p)⁻¹) * hn + a * hinv
    obtain ⟨m, hm⟩ := hs (fun n => A * (Nat.fib n : ℤ) + Nat.fib (n + 1) - Nat.fib n) (fun k => by
      show A * (Nat.fib (k + 2) : ℤ) + Nat.fib (k + 2 + 1) - Nat.fib (k + 2) =
        (A * (Nat.fib (k + 1) : ℤ) + Nat.fib (k + 1 + 1) - Nat.fib (k + 1)) +
        (A * (Nat.fib k : ℤ) + Nat.fib (k + 1) - Nat.fib k)
      have g2 : (Nat.fib (k + 2 + 1) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 1))
      have g3 : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
        exact_mod_cast (Nat.fib_add_two (n := k))
      rw [g2, g3]; ring)
    have hm' : ((A * (Nat.fib m : ℤ) + Nat.fib (m + 1) - Nat.fib m : ℤ) : ZMod p) = 0 :=
      (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hm
    push_cast at hm'
    rw [hA] at hm'
    cases m with
    | zero => simp at hm'
    | succ n =>
      apply hQ n
      have g0 : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      simp only [g0, Nat.cast_add] at hm'
      linear_combination hm'
  have hzeq : w + 1 = p + 1 := by omega
  refine ⟨hp, ?_, ?_⟩
  · rw [← hzeq]; exact (hcz _).mp hz.2
  · intro j hj1 hj2 hdvd
    exact hmin j hj1 (by omega) ((hcz _).mpr hdvd)

end OMA.Aux373774

theorem OMA.solution : OMA.R_oeis_a373774_R1.H1 := by
  intro p
  exact ⟨OMA.Aux373774.forward p, fun h => OMA.Aux373774.backward p h.1 h.2.1 h.2.2⟩
