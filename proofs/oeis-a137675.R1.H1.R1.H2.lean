import OMAReductions.R_oeis_a137675_R1_H1_R1

namespace OMA.A137675Aux

open OMA.S_oeis_a137675

def wheel (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => n < d * d || (n % d != 0 && n % (d+2) != 0 && wheel n f (d+6))

theorem wheel_sound (n : ℕ) : ∀ f d, d % 6 = 5 → wheel n f d = true → ∀ m, d ≤ m →
    (m % 6 = 1 ∨ m % 6 = 5) → m * m ≤ n → m < d + 6 * f → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ _ m h1 _ _ h3; omega
  | succ f ih =>
    intro d hd h m h1 hm6 h2 h3 hdvd
    simp only [wheel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with hlt | ⟨⟨hne1, hne2⟩, hrest⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · by_cases e1 : m = d
      · subst e1; exact hne1 (Nat.mod_eq_zero_of_dvd hdvd)
      by_cases e2 : m = d + 2
      · subst e2; exact hne2 (Nat.mod_eq_zero_of_dvd hdvd)
      exact ih (d+6) (by omega) hrest m (by omega) hm6 h2 (by omega) hdvd

theorem wheel_complete (n : ℕ) (hn : n.Prime) : ∀ f d, 5 ≤ d → wheel n f d = true := by
  intro f
  induction f with
  | zero => intro d _; simp [wheel]
  | succ f ih =>
    intro d hd
    simp only [wheel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨⟨?_, ?_⟩, ih (d+6) (by omega)⟩
      · intro hmod
        have := Nat.mul_le_mul hd (le_refl d)
        rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · omega
      · intro hmod
        have := Nat.mul_le_mul hd (le_refl d)
        rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · omega

def primeB (n : ℕ) : Bool :=
  2 ≤ n && n < 22500 && (n == 2 || n == 3 || (n % 2 != 0 && n % 3 != 0 && wheel n 25 5))

theorem primeB_sound (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hr⟩ := h
  rcases hr with (rfl | rfl) | ⟨⟨h2', h3'⟩, hw⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hmp := Nat.minFac_prime hn1
  have hdvd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  rw [pow_two] at hsq
  have hm2 := hmp.two_le
  have hmod2 : n.minFac % 2 ≠ 0 := fun hh =>
    h2' (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hh) hdvd))
  have hmod3 : n.minFac % 3 ≠ 0 := fun hh =>
    h3' (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hh) hdvd))
  have hm155 : n.minFac < 155 := by
    by_contra hc
    have hc' : 155 ≤ n.minFac := by omega
    have := Nat.mul_le_mul hc' hc'
    omega
  exact wheel_sound n 25 5 (by decide) hw n.minFac (by omega) (by omega) hsq (by omega) hdvd

theorem primeB_complete (n : ℕ) (hn : n.Prime) (hlt : n < 22500) : primeB n = true := by
  simp only [primeB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq]
  refine ⟨⟨hn.two_le, hlt⟩, ?_⟩
  by_cases e2 : n = 2
  · exact Or.inl (Or.inl e2)
  by_cases e3 : n = 3
  · exact Or.inl (Or.inr e3)
  refine Or.inr ⟨⟨?_, ?_⟩, wheel_complete n hn 25 5 (le_refl 5)⟩
  · intro hh
    rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hh) with h' | h' <;> omega
  · intro hh
    rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hh) with h' | h' <;> omega

def goodB (p x : ℕ) : Bool := primeB (p - x) && primeB (p + x)

theorem good_sym {p x : ℕ} (h : goodB p x = true) : SymPrime p x := by
  simp only [goodB, Bool.and_eq_true] at h
  unfold SymPrime
  exact ⟨primeB_sound _ h.1, primeB_sound _ h.2⟩

def find (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => p
  | f+1, x => if (x < p && goodB p x) = true then x else find p f (x+6)

theorem find_sound (p : ℕ) : ∀ f x, find p f x < p → x ≤ find p f x ∧ goodB p (find p f x) = true := by
  intro f
  induction f with
  | zero => intro x h; simp [find] at h
  | succ f ih =>
    intro x h
    by_cases hc : (x < p && goodB p x) = true
    · have e : find p (f+1) x = x := by
        show (if (x < p && goodB p x) = true then x else find p f (x+6)) = x
        rw [if_pos hc]
      rw [e] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨le_refl _, hc.2⟩
    · have e : find p (f+1) x = find p f (x+6) := by
        show (if (x < p && goodB p x) = true then x else find p f (x+6)) = find p f (x+6)
        rw [if_neg hc]
      rw [e] at h ⊢
      have := ih (x+6) h
      exact ⟨by omega, this.2⟩

def check (p : ℕ) : Bool :=
  decide (find p p (find p p (find p p (find p p 6 + 6) + 6) + 6) < p)

theorem check_sound (p : ℕ) (h : check p = true) : ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p ∧
    SymPrime p a ∧ SymPrime p b ∧ SymPrime p c ∧ SymPrime p d := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hd1, hd2⟩ := find_sound p p _ h
  obtain ⟨hc1, hc2⟩ := find_sound p p _
    (show find p p (find p p (find p p 6 + 6) + 6) < p by omega)
  obtain ⟨hb1, hb2⟩ := find_sound p p _ (show find p p (find p p 6 + 6) < p by omega)
  obtain ⟨ha1, ha2⟩ := find_sound p p _ (show find p p 6 < p by omega)
  exact ⟨find p p 6, find p p (find p p 6 + 6), find p p (find p p (find p p 6 + 6) + 6),
    find p p (find p p (find p p (find p p 6 + 6) + 6) + 6),
    by omega, by omega, by omega, by omega, h, good_sym ha2, good_sym hb2, good_sym hc2, good_sym hd2⟩

def allOK (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (if primeB (lo+n) = true ∧ lo + n ≠ 67 then check (lo+n) else true) && allOK lo n

theorem allOK_sound (lo : ℕ) : ∀ n, allOK lo n = true → ∀ p, lo ≤ p → p < lo + n → p < 22500 → p.Prime → p ≠ 67 → check p = true := by
  intro n
  induction n with
  | zero => intro _ p h1 h2; omega
  | succ n ih =>
    intro h p h1 h2 h3 hp h67
    simp only [allOK, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    by_cases hpn : p = lo + n
    · subst hpn
      rw [if_pos ⟨primeB_complete _ hp h3, h67⟩] at hc
      exact hc
    · exact ih hrest p h1 (by omega) h3 hp h67

set_option maxHeartbeats 0 in
theorem c0 : allOK 62 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c1 : allOK 1062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c2 : allOK 2062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c3 : allOK 3062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c4 : allOK 4062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c5 : allOK 5062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c6 : allOK 6062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c7 : allOK 7062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c8 : allOK 8062 1000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c9 : allOK 9062 1000 = true := by decide +kernel

theorem chunks : ∀ p, 62 ≤ p → p < 10062 → p.Prime → p ≠ 67 → check p = true := by
  intro p h1 h2 hp h67
  by_cases q0 : p < 1062
  · exact allOK_sound 62 1000 c0 p (by omega) (by omega) (by omega) hp h67
  by_cases q1 : p < 2062
  · exact allOK_sound 1062 1000 c1 p (by omega) (by omega) (by omega) hp h67
  by_cases q2 : p < 3062
  · exact allOK_sound 2062 1000 c2 p (by omega) (by omega) (by omega) hp h67
  by_cases q3 : p < 4062
  · exact allOK_sound 3062 1000 c3 p (by omega) (by omega) (by omega) hp h67
  by_cases q4 : p < 5062
  · exact allOK_sound 4062 1000 c4 p (by omega) (by omega) (by omega) hp h67
  by_cases q5 : p < 6062
  · exact allOK_sound 5062 1000 c5 p (by omega) (by omega) (by omega) hp h67
  by_cases q6 : p < 7062
  · exact allOK_sound 6062 1000 c6 p (by omega) (by omega) (by omega) hp h67
  by_cases q7 : p < 8062
  · exact allOK_sound 7062 1000 c7 p (by omega) (by omega) (by omega) hp h67
  by_cases q8 : p < 9062
  · exact allOK_sound 8062 1000 c8 p (by omega) (by omega) (by omega) hp h67
  exact allOK_sound 9062 1000 c9 p (by omega) (by omega) (by omega) hp h67

end OMA.A137675Aux

theorem OMA.solution : OMA.R_oeis_a137675_R1_H1_R1.H2 := by
  intro p h10000 hp h61 h67
  exact OMA.A137675Aux.check_sound p (OMA.A137675Aux.chunks p (by omega) (by omega) hp h67)
