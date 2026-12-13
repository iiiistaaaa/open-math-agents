import OMAReductions.R_oeis_a005479_R1_H2_R2_H2_R1

namespace OMA.Aux_a005479
open OMA.S_oeis_a005479

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, b, e => b ^ e % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pm m f (b * b % m) (e / 2)
    else b * pm m f (b * b % m) (e / 2) % m

theorem pm_eq (m : ℕ) : ∀ f b e, pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e; simp [pm]
  | succ f ih =>
    intro b e
    simp only [pm]
    rw [ih]
    have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, hsq, show 2 * (e / 2) = e by omega]
      · rw [if_neg h2, hsq, show b ^ e = b * b ^ (2 * (e / 2)) by
          rw [← pow_succ']; congr 1; omega]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem fermat_mod (p b : ℕ) (hp : p.Prime) (hb : ¬ p ∣ b) : b ^ (p - 1) % p = 1 := by
  haveI := Fact.mk hp
  have ha : (b : ZMod p) ≠ 0 := by
    intro h
    exact hb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp h)
  have h1 := ZMod.pow_card_sub_one_eq_one ha
  have h2 : ((b ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; exact h1
  have h3 := congrArg ZMod.val h2
  simp only [ZMod.val_natCast] at h3
  rw [h3]
  exact Nat.mod_eq_of_lt hp.one_lt

theorem not_prime_of_pm (N b : ℕ) (hb : 0 < b) (hbN : b < N)
    (h : pm N 1000 b (N - 1) ≠ 1) : ¬ N.Prime := by
  intro hp
  rw [pm_eq] at h
  exact h (fermat_mod N b hp (Nat.not_dvd_of_pos_of_lt hb hbN))

def s : ℕ → ℕ
  | 0 => 3
  | n + 1 => s n ^ 2 - 2

theorem lucas_double (y : ℕ) (hy : Even y) : lucas (2 * y) = lucas y ^ 2 - 2 := by
  have key := OMA.R_oeis_a005479_R1_H2_R2.lucas_add_two_mul 0 y
  simp only [Nat.zero_add, hy.neg_one_pow, one_mul] at key
  have h0 : lucas 0 = 2 := rfl
  have h' : lucas (2 * y) + 2 = lucas y ^ 2 := by
    have : (lucas (2 * y) : ℤ) + 2 = (lucas y : ℤ) ^ 2 := by
      rw [key, h0]; push_cast; ring
    exact_mod_cast this
  generalize lucas y ^ 2 = t at h' ⊢
  omega

theorem s_eq (a : ℕ) : lucas (2 ^ (a + 1)) = s a := by
  induction a with
  | zero => first | rfl | decide | simp [s, lucas]
  | succ a ih =>
    rw [show 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) by ring,
      lucas_double _ ⟨2 ^ a, by ring⟩, ih]
    simp [s]

end OMA.Aux_a005479

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2_H2_R1.H1 := by
  intro a _ ha
  subst ha
  rw [show (2:ℕ) ^ 10 = 2 ^ (9 + 1) by norm_num, OMA.Aux_a005479.s_eq]
  have hN : 7 < OMA.Aux_a005479.s 9 := by decide +kernel
  have key : OMA.Aux_a005479.pm (OMA.Aux_a005479.s 9) 1000 3 (OMA.Aux_a005479.s 9 - 1) ≠ 1 ∨
      OMA.Aux_a005479.pm (OMA.Aux_a005479.s 9) 1000 5 (OMA.Aux_a005479.s 9 - 1) ≠ 1 ∨
      OMA.Aux_a005479.pm (OMA.Aux_a005479.s 9) 1000 7 (OMA.Aux_a005479.s 9 - 1) ≠ 1 := by
    decide +kernel
  rcases key with h | h | h
  · exact OMA.Aux_a005479.not_prime_of_pm _ 3 (by norm_num) (by omega) h
  · exact OMA.Aux_a005479.not_prime_of_pm _ 5 (by norm_num) (by omega) h
  · exact OMA.Aux_a005479.not_prime_of_pm _ 7 (by norm_num) (by omega) h
