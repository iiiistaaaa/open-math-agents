import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1

namespace OMA.Aux339624

def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, m => if m = 0 then [] else m % 10 :: dg f (m / 10)

theorem dg_eq : ∀ f m, m < 10 ^ f → dg f m = Nat.digits 10 m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    have h0 : m = 0 := by omega
    subst h0
    simp [dg]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0
      simp [dg]
    · show (if m = 0 then [] else m % 10 :: dg f (m / 10)) = _
      rw [if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih]
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [pow_succ] at hm
      exact hm

theorem check : ∀ n < 61, 41 ≤ n → ∀ k < 41, 21 ≤ k →
    (dg 80 (n ^ k)).reverse ≠ dg 80 (n ^ k) := by
  decide +kernel

end OMA.Aux339624

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n k hn hn60 hk hk40
  unfold OMA.S_oeis_a339624.Pal
  have hb : n ^ k < 10 ^ 80 :=
    calc n ^ k ≤ 60 ^ k := Nat.pow_le_pow_left hn60 k
      _ ≤ 60 ^ 40 := Nat.pow_le_pow_right (by norm_num) hk40
      _ < 10 ^ 80 := by norm_num
  rw [← OMA.Aux339624.dg_eq 80 _ hb]
  exact OMA.Aux339624.check n (by omega) (by omega) k (by omega) hk
