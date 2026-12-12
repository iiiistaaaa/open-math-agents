import OMAReductions.R_oeis_a085053_R1_H1_R1

namespace OMA.A085053Aux

def nd (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => if p < d*d then true else (p % d != 0 && nd p f (d+1))

theorem nd_spec (p : ℕ) : ∀ f d, nd p f d = true → ∀ m, d ≤ m → m*m ≤ p → p % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [nd] at h
  | succ f ih =>
    intro d h m hdm hm
    simp only [nd] at h
    split_ifs at h with h1
    · exfalso
      have := Nat.mul_le_mul hdm hdm
      omega
    · rw [Bool.and_eq_true, bne_iff_ne] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h.1
      · exact ih (d+1) h.2 m hlt hm

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && nd p p 2

theorem primeB_spec (p : ℕ) (h : primeB p = true) : Nat.Prime p := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hq := Nat.minFac_sq_le_self (by omega) hp
  have hqp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have := nd_spec p p 2 h (Nat.minFac p) hqp.two_le (by rw [← pow_two]; exact hq)
  exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def fk (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, k => (decide (k ≤ n) && primeB (n*k+1)) || fk n f (k+1)

theorem fk_spec (n : ℕ) : ∀ f k, fk n f k = true → ∃ j, k ≤ j ∧ j ≤ n ∧ Nat.Prime (n*j+1) := by
  intro f
  induction f with
  | zero => intro k h; simp [fk] at h
  | succ f ih =>
    intro k h
    simp only [fk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨k, le_refl k, h1, primeB_spec _ h2⟩
    · obtain ⟨j, hj, hjn, hp⟩ := ih (k+1) h
      exact ⟨j, by omega, hjn, hp⟩

def allOK : ℕ → Bool
  | 0 => true
  | m+1 => (decide (m+1 < 2) || fk (m+1) (m+1) 1) && allOK m

theorem allOK_spec : ∀ N, allOK N = true → ∀ n, 2 ≤ n → n ≤ N → fk n n 1 = true := by
  intro N
  induction N with
  | zero => intro _ n h1 h2; omega
  | succ N ih =>
    intro h n h1 h2
    simp only [allOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rcases h.1 with h' | h'
      · omega
      · exact h'
    · exact ih h.2 n h1 (by omega)

theorem allOK_1000 : allOK 1000 = true := by decide +kernel

end OMA.A085053Aux

theorem OMA.solution : OMA.R_oeis_a085053_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a085053_R1_H1_R1.H2
  intro n hn h1000 hne
  have h := OMA.A085053Aux.allOK_spec 1000 OMA.A085053Aux.allOK_1000 n (by omega) h1000
  obtain ⟨j, hj, hjn, hp⟩ := OMA.A085053Aux.fk_spec n n 1 h
  exact ⟨j, hj, hjn, hp⟩
