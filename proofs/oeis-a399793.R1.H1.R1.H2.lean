import OMAReductions.R_oeis_a399793_R1_H1_R1

namespace OMA.A399793aux

open OMA.S_oeis_a399793

theorem gauss (m : ℕ) : (∑ i ∈ Finset.Icc 1 m, i) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

theorem bad_of (s : Finset ℕ) (hs : ∀ x ∈ s, x % 2 = 0)
    (hsum : (∑ x ∈ s, x) % 4 = 2) : Bad s := by
  rintro ⟨f, hf, habs⟩
  have key : ∑ x ∈ s, (x:ℤ) * f x = ∑ x ∈ s, (x:ℤ) - 4 * ∑ x ∈ s, (if f x = 1 then (0:ℤ) else ((x/2 : ℕ):ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have := hs x hx
    rcases hf x hx with h | h
    · rw [if_neg (by rw [h]; norm_num), h]
      push_cast
      (try simp only [mul_neg, mul_one])
      omega
    · rw [if_pos h, h]
      ring
  have h2 : ((∑ x ∈ s, x : ℕ) : ℤ) = ∑ x ∈ s, (x:ℤ) := by push_cast; rfl
  rw [abs_le, key] at habs
  omega

def T (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).image (fun i => 2 * i)

theorem T_card (m : ℕ) : (T m).card = m := by
  unfold T
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    have : 2 * a = 2 * b := h
    omega)]
  simp

theorem T_sum (m : ℕ) : ∑ x ∈ T m, x = 2 * ∑ i ∈ Finset.Icc 1 m, i := by
  unfold T
  rw [Finset.sum_image (by
    intro a _ b _ h
    have : 2 * a = 2 * b := h
    omega), Finset.mul_sum]

theorem T_even (m : ℕ) : ∀ x ∈ T m, x % 2 = 0 := by
  unfold T
  intro x hx
  simp only [Finset.mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  omega

theorem T_sub (m n : ℕ) (h : 2 * m ≤ n) : T m ⊆ Finset.Icc 1 n := by
  intro x hx
  unfold T at hx
  simp only [Finset.mem_image, Finset.mem_Icc] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [Finset.mem_Icc]
  omega

theorem two_mem (m : ℕ) (h : 1 ≤ m) : 2 ∈ T m := by
  unfold T
  simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨1, ⟨le_refl _, h⟩, rfl⟩

end OMA.A399793aux

theorem OMA.solution : OMA.R_oeis_a399793_R1_H1_R1.H2 := by
  intro n hn hne
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  have g := OMA.A399793aux.gauss m
  have hmm := Nat.mul_mod m (m + 1) 4
  by_cases hc : n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ)
  · rw [if_pos hc, ← hm, Set.mem_setOf_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    refine ⟨OMA.A399793aux.T m, OMA.A399793aux.T_sub m n (by omega), ?_, OMA.A399793aux.T_card m⟩
    apply OMA.A399793aux.bad_of _ (OMA.A399793aux.T_even m)
    rw [OMA.A399793aux.T_sum]
    have : m % 4 = 1 ∨ m % 4 = 2 := by omega
    rcases this with h | h
    · rw [h, show (m + 1) % 4 = 2 by omega] at hmm
      norm_num at hmm
      generalize m * (m + 1) = P at g hmm
      omega
    · rw [h, show (m + 1) % 4 = 3 by omega] at hmm
      norm_num at hmm
      generalize m * (m + 1) = P at g hmm
      omega
  · rw [if_neg hc, ← hm, Set.mem_setOf_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    have h2 := OMA.A399793aux.two_mem m (by omega)
    refine ⟨(OMA.A399793aux.T m).erase 2,
      (Finset.erase_subset _ _).trans (OMA.A399793aux.T_sub m n (by omega)), ?_, ?_⟩
    · apply OMA.A399793aux.bad_of
      · intro x hx
        exact OMA.A399793aux.T_even m x (Finset.mem_of_mem_erase hx)
      · have e : (∑ x ∈ (OMA.A399793aux.T m).erase 2, x) + 2 = ∑ x ∈ OMA.A399793aux.T m, x :=
          Finset.sum_erase_add _ (fun x => x) h2
        rw [OMA.A399793aux.T_sum] at e
        have : m % 4 = 0 ∨ m % 4 = 3 := by omega
        rcases this with h | h
        · rw [h, show (m + 1) % 4 = 1 by omega] at hmm
          norm_num at hmm
          generalize m * (m + 1) = P at g hmm
          omega
        · rw [h, show (m + 1) % 4 = 0 by omega] at hmm
          norm_num at hmm
          generalize m * (m + 1) = P at g hmm
          omega
    · rw [Finset.card_erase_of_mem h2, OMA.A399793aux.T_card]
