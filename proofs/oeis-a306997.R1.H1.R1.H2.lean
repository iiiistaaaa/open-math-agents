import OMAReductions.R_oeis_a306997_R1_H1_R1

namespace OMA.A306997Aux

noncomputable section

def nd (n : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => if n < d*d then true else if n % d = 0 then false else ih (d+2)) f

theorem nd_zero (n d : ℕ) : nd n 0 d = false := rfl
theorem nd_succ (n f d : ℕ) : nd n (f+1) d =
    (if n < d*d then true else if n % d = 0 then false else nd n f (d+2)) := rfl

theorem nd_sound (n : ℕ) (hn : n % 2 = 1) : ∀ f d, d % 2 = 1 → nd n f d = true →
    ∀ m, d ≤ m → m*m ≤ n → n % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; rw [nd_zero] at h; simp at h
  | succ f ih =>
    intro d hd h m hdm hmm
    by_cases h1 : n < d*d
    · have : d*d ≤ m*m := Nat.mul_le_mul hdm hdm
      exact absurd (lt_of_lt_of_le h1 this) (Nat.not_lt.mpr hmm)
    by_cases h2 : n % d = 0
    · rw [nd_succ, if_neg h1, if_pos h2] at h; simp at h
    rw [nd_succ, if_neg h1, if_neg h2] at h
    rcases Nat.lt_or_ge m (d+2) with hlt | hge
    · intro hm0
      have : m = d ∨ m = d+1 := by omega
      rcases this with h' | h'
      · rw [h'] at hm0; exact h2 hm0
      · rw [h'] at hm0
        have h3 : (d+1) ∣ n := Nat.dvd_of_mod_eq_zero hm0
        have h2d : 2 ∣ d+1 := by omega
        have h4 : 2 ∣ n := Nat.dvd_trans h2d h3
        omega
    · exact ih (d+2) (by omega) h m hge hmm

def isP (n : ℕ) : Bool :=
  if n = 2 then true else if n < 2 then false else if n % 2 = 0 then false else nd n n 3

theorem isP_sound (n : ℕ) (h : isP n = true) : Nat.Prime n := by
  unfold isP at h
  by_cases h2 : n = 2
  · subst h2; exact Nat.prime_two
  by_cases hlt : n < 2
  · rw [if_neg h2, if_pos hlt] at h; simp at h
  by_cases hev : n % 2 = 0
  · rw [if_neg h2, if_neg hlt, if_pos hev] at h; simp at h
  rw [if_neg h2, if_neg hlt, if_neg hev] at h
  have hodd : n % 2 = 1 := by omega
  have key := nd_sound n hodd n 3 (by norm_num) h
  by_contra hp
  have hn1 : n ≠ 1 := by omega
  have hmp := Nat.minFac_prime hn1
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have h2le := hmp.two_le
  rcases Nat.lt_or_ge n.minFac 3 with hl | hg
  · have h22 : n.minFac = 2 := by omega
    rw [h22] at hdvd
    omega
  · exact key n.minFac hg (by simpa [sq] using hsq) (Nat.mod_eq_zero_of_dvd hdvd)

def hd (n : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => if n < d*d then false else if n % d = 0 then true else ih (d+2)) f

theorem hd_zero (n d : ℕ) : hd n 0 d = false := rfl
theorem hd_succ (n f d : ℕ) : hd n (f+1) d =
    (if n < d*d then false else if n % d = 0 then true else hd n f (d+2)) := rfl

theorem hd_sound (n : ℕ) : ∀ f d, 2 ≤ d → hd n f d = true → ¬ Nat.Prime n := by
  intro f
  induction f with
  | zero => intro d _ h; rw [hd_zero] at h; simp at h
  | succ f ih =>
    intro d hd2 h hp
    by_cases h1 : n < d*d
    · rw [hd_succ, if_pos h1] at h; simp at h
    by_cases h2 : n % d = 0
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h3 | h3
      · omega
      · have h4 := Nat.not_lt.mp h1
        rw [h3] at h4
        have := hp.two_le
        nlinarith
    · rw [hd_succ, if_neg h1, if_neg h2] at h
      exact ih (d+2) (by omega) h hp

def ws (p : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => if p ≤ q then false else (isP q && isP (6*p+q)) || ih (q+2)) f

theorem ws_zero (p q : ℕ) : ws p 0 q = false := rfl
theorem ws_succ (p f q : ℕ) : ws p (f+1) q =
    (if p ≤ q then false else (isP q && isP (6*p+q)) || ws p f (q+2)) := rfl

theorem ws_sound (p : ℕ) : ∀ f q, ws p f q = true →
    ∃ r, r < p ∧ Nat.Prime r ∧ Nat.Prime (6*p+r) := by
  intro f
  induction f with
  | zero => intro q h; rw [ws_zero] at h; simp at h
  | succ f ih =>
    intro q h
    by_cases h1 : p ≤ q
    · rw [ws_succ, if_pos h1] at h; simp at h
    rw [ws_succ, if_neg h1] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩ | h2
    · exact ⟨q, by omega, isP_sound _ ha, isP_sound _ hb⟩
    · exact ih _ h2

def ok (p : ℕ) : Bool :=
  decide (p % 2 = 0) || decide (p % 3 = 0) || hd p p 5 || ws p p 5

theorem ok_sound (p : ℕ) (h : ok p = true) (hp : Nat.Prime p) (h7 : 7 < p) :
    0 < OMA.S_oeis_a306997.countPrimes p := by
  unfold ok at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h2 | h3) | h4) | h5
  · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2)
    omega
  · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3)
    omega
  · exact absurd hp (hd_sound p p 5 (by norm_num) h4)
  · obtain ⟨r, hr, hr1, hr2⟩ := ws_sound p p 5 h5
    unfold OMA.S_oeis_a306997.countPrimes
    apply Finset.card_pos.mpr
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr1, hr2⟩⟩

def allOk (a : ℕ) (f : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun f ih => ok (a+f) && ih) f

theorem allOk_succ (a f : ℕ) : allOk a (f+1) = (ok (a+f) && allOk a f) := rfl

theorem allOk_sound (a : ℕ) : ∀ f, allOk a f = true → ∀ p, a ≤ p → p < a + f → ok p = true := by
  intro f
  induction f with
  | zero => intro _ p h1 h2; omega
  | succ f ih =>
    intro h p h1 h2
    rw [allOk_succ] at h
    simp only [Bool.and_eq_true] at h
    by_cases hp : p = a + f
    · subst hp; exact h.1
    · exact ih h.2 p h1 (by omega)

theorem c0 : allOk 8 3000 = true := by decide +kernel
theorem c1 : allOk 3008 3000 = true := by decide +kernel
theorem c2 : allOk 6008 3000 = true := by decide +kernel
theorem c3 : allOk 9008 3000 = true := by decide +kernel
theorem c4 : allOk 12008 3000 = true := by decide +kernel
theorem c5 : allOk 15008 3000 = true := by decide +kernel
theorem c6 : allOk 18008 3000 = true := by decide +kernel
theorem c7 : allOk 21008 3000 = true := by decide +kernel
theorem c8 : allOk 24008 3000 = true := by decide +kernel
theorem c9 : allOk 27008 3000 = true := by decide +kernel

theorem all_ok (p : ℕ) (h1 : 8 ≤ p) (h2 : p ≤ 30000) : ok p = true := by
  by_cases b0 : p < 3008
  · exact allOk_sound 8 3000 c0 p h1 (by omega)
  by_cases b1 : p < 6008
  · exact allOk_sound 3008 3000 c1 p (by omega) (by omega)
  by_cases b2 : p < 9008
  · exact allOk_sound 6008 3000 c2 p (by omega) (by omega)
  by_cases b3 : p < 12008
  · exact allOk_sound 9008 3000 c3 p (by omega) (by omega)
  by_cases b4 : p < 15008
  · exact allOk_sound 12008 3000 c4 p (by omega) (by omega)
  by_cases b5 : p < 18008
  · exact allOk_sound 15008 3000 c5 p (by omega) (by omega)
  by_cases b6 : p < 21008
  · exact allOk_sound 18008 3000 c6 p (by omega) (by omega)
  by_cases b7 : p < 24008
  · exact allOk_sound 21008 3000 c7 p (by omega) (by omega)
  by_cases b8 : p < 27008
  · exact allOk_sound 24008 3000 c8 p (by omega) (by omega)
  exact allOk_sound 27008 3000 c9 p (by omega) (by omega)

end

end OMA.A306997Aux

theorem OMA.solution : OMA.R_oeis_a306997_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a306997_R1_H1_R1.H2
  intro p hp h7 hhi hne
  have h8 : 8 ≤ p := by omega
  exact OMA.A306997Aux.ok_sound p (OMA.A306997Aux.all_ok p h8 hhi) hp (by omega)
