import OMAReductions.R_oeis_a216498_R1_H3_R1

namespace OMA.A216498Aux

def bad (n q : ℕ) : Bool := (n % q).beq 0 && q.blt n

def hit5 (a b c e g q : ℕ) : Bool :=
  bad a q || bad b q || bad c q || bad e q || bad g q

noncomputable def findF (a b c e g f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => hit5 a b c e g q || ih (q + 2)) f

noncomputable def chk (m : ℕ) : Bool :=
  findF (2521081 - 30 * m) (2521081 - 2 * (30 * m)) (2521081 - 3 * (30 * m))
    (2521081 - 4 * (30 * m)) (2521081 - 5 * (30 * m)) 800 7

noncomputable def blockOK (base len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => chk (base + i) && acc) len

theorem bad_spec {n q : ℕ} (h : bad n q = true) : n % q = 0 ∧ q < n := by
  have h' : ((n % q).beq 0 && q.blt n) = true := h
  rw [Bool.and_eq_true] at h'
  have h2 := Nat.le_of_ble_eq_true h'.2
  exact ⟨Nat.eq_of_beq_eq_true h'.1, by omega⟩

theorem bad_not_prime {n q : ℕ} (hq : 2 ≤ q) (h : bad n q = true) (hn : n.Prime) : False := by
  obtain ⟨h1, h2⟩ := bad_spec h
  rcases hn.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h1) with e | e <;> omega

theorem bad_false {n q : ℕ} (hq : 2 ≤ q) (hn : n.Prime) : bad n q = false := by
  cases hh : bad n q
  · rfl
  · exact (bad_not_prime hq hh hn).elim

theorem hit5_false {a b c e g q : ℕ} (hq : 2 ≤ q) (h : hit5 a b c e g q = true)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (he : e.Prime) (hg : g.Prime) : False := by
  have h' : (bad a q || bad b q || bad c q || bad e q || bad g q) = true := h
  rw [bad_false hq ha, bad_false hq hb, bad_false hq hc, bad_false hq he,
    bad_false hq hg] at h'
  simp at h'

theorem findF_sound (a b c e g : ℕ) : ∀ f q, 2 ≤ q → findF a b c e g f q = true →
    ∃ q', 2 ≤ q' ∧ hit5 a b c e g q' = true := by
  intro f
  induction f with
  | zero =>
    intro q _ h
    change false = true at h
    cases h
  | succ n ih =>
    intro q hq h
    change (hit5 a b c e g q || findF a b c e g n (q + 2)) = true at h
    cases hh : hit5 a b c e g q
    · rw [hh] at h
      exact ih (q + 2) (by omega) (by simpa using h)
    · exact ⟨q, hq, hh⟩

theorem blockOK_sound (base : ℕ) : ∀ len, blockOK base len = true →
    ∀ i < len, chk (base + i) = true := by
  intro len
  induction len with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    change (chk (base + n) && blockOK base n) = true at h
    cases h1 : chk (base + n)
    · rw [h1] at h
      simp at h
    · rw [h1] at h
      have h' : blockOK base n = true := by simpa using h
      by_cases hin : i = n
      · subst hin; exact h1
      · exact ih h' i (by omega)

theorem b0 : blockOK (1000 * 0 + 1) 1000 = true := by decide +kernel
theorem b1 : blockOK (1000 * 1 + 1) 1000 = true := by decide +kernel
theorem b2 : blockOK (1000 * 2 + 1) 1000 = true := by decide +kernel
theorem b3 : blockOK (1000 * 3 + 1) 1000 = true := by decide +kernel
theorem b4 : blockOK (1000 * 4 + 1) 1000 = true := by decide +kernel
theorem b5 : blockOK (1000 * 5 + 1) 1000 = true := by decide +kernel
theorem b6 : blockOK (1000 * 6 + 1) 1000 = true := by decide +kernel
theorem b7 : blockOK (1000 * 7 + 1) 1000 = true := by decide +kernel
theorem b8 : blockOK (1000 * 8 + 1) 1000 = true := by decide +kernel
theorem b9 : blockOK (1000 * 9 + 1) 1000 = true := by decide +kernel
theorem b10 : blockOK (1000 * 10 + 1) 1000 = true := by decide +kernel
theorem b11 : blockOK (1000 * 11 + 1) 1000 = true := by decide +kernel
theorem b12 : blockOK (1000 * 12 + 1) 1000 = true := by decide +kernel
theorem b13 : blockOK (1000 * 13 + 1) 1000 = true := by decide +kernel
theorem b14 : blockOK (1000 * 14 + 1) 1000 = true := by decide +kernel
theorem b15 : blockOK (1000 * 15 + 1) 1000 = true := by decide +kernel
theorem b16 : blockOK 16001 807 = true := by decide +kernel

theorem blocks : ∀ j, j < 16 → blockOK (1000 * j + 1) 1000 = true
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | 6, _ => b6
  | 7, _ => b7
  | 8, _ => b8
  | 9, _ => b9
  | 10, _ => b10
  | 11, _ => b11
  | 12, _ => b12
  | 13, _ => b13
  | 14, _ => b14
  | 15, _ => b15
  | _ + 16, h => absurd h (by omega)

theorem nmod {n r : ℕ} (hn : n.Prime) (hr : 2 ≤ r) (hrn : r < n) : n % r ≠ 0 := by
  intro h
  rcases hn.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

theorem mem : 2521081 ∈ OMA.S_oeis_a216498.S := by
  show Nat.Prime 2521081 ∧ ¬ ∃ d : ℕ, 0 < d ∧ 5 * d < 2521081 ∧ (2521081 - d).Prime ∧
    (2521081 - 2 * d).Prime ∧ (2521081 - 3 * d).Prime ∧ (2521081 - 4 * d).Prime ∧
    (2521081 - 5 * d).Prime
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd0, hd5, h1, h2, h3, h4, h5⟩
  have e2 : d % 2 = 0 := by
    have a12 := nmod (r := 2) h1 (by norm_num) (by omega)
    have hc : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hc with h | h
    · exact h
    · exfalso; omega
  have e3 : d % 3 = 0 := by
    have a13 := nmod (r := 3) h1 (by norm_num) (by omega)
    have a23 := nmod (r := 3) h2 (by norm_num) (by omega)
    have hc : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hc with h | h | h
    · exact h
    · exfalso; omega
    · exfalso; omega
  have e5 : d % 5 = 0 := by
    have a15 := nmod (r := 5) h1 (by norm_num) (by omega)
    have a25 := nmod (r := 5) h2 (by norm_num) (by omega)
    have a35 := nmod (r := 5) h3 (by norm_num) (by omega)
    have a45 := nmod (r := 5) h4 (by norm_num) (by omega)
    have hc : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    rcases hc with h | h | h | h | h
    · exact h
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  have hm : d % 30 = 0 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, d = 30 * m := ⟨d / 30, by omega⟩
  have hc : chk m = true := by
    by_cases hm16 : m ≤ 16000
    · obtain ⟨j, i, hj, hi, rfl⟩ : ∃ j i, j < 16 ∧ i < 1000 ∧ m = 1000 * j + 1 + i :=
        ⟨(m - 1) / 1000, (m - 1) % 1000, by omega, by omega, by omega⟩
      exact blockOK_sound _ 1000 (blocks j hj) i hi
    · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 807 ∧ m = 16001 + i := ⟨m - 16001, by omega, by omega⟩
      exact blockOK_sound _ 807 b16 i hi
  obtain ⟨q, hq, hh⟩ := findF_sound (2521081 - 30 * m) (2521081 - 2 * (30 * m))
    (2521081 - 3 * (30 * m)) (2521081 - 4 * (30 * m)) (2521081 - 5 * (30 * m)) 800 7
    (by norm_num) hc
  exact hit5_false hq hh h1 h2 h3 h4 h5

end OMA.A216498Aux

theorem OMA.solution : OMA.R_oeis_a216498_R1_H3_R1.H1 := by
  exact OMA.A216498Aux.mem
