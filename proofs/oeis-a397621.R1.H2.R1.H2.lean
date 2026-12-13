import OMAReductions.R_oeis_a397621_R1_H2_R1

namespace OMA.AuxA397621
open Polynomial OMA.S_oeis_a397621

theorem lower (n : ℕ) (hn : 0 < n) (L : ℕ) (hL : RecurrenceOrder n L) :
    2^(n.log2+1)-n ≤ L := by
  obtain ⟨Q, hQ0, hQd, hQ⟩ := hL
  have h1 : 2^n.log2 ≤ n := Nat.log2_self_le (by omega)
  have h2 : n < 2^(n.log2+1) := Nat.lt_log2_self
  have hpow : 2^(n.log2+1) = 2*2^n.log2 := by rw [pow_succ]; ring
  rw [hpow] at h2 ⊢
  by_contra hlt
  push_neg at hlt
  have hj := hQ (2^n.log2) (by omega) h1
  have hsplit : ((1:Polynomial (ZMod 2)) + X)^n
      = (1+X)^(n-2^n.log2) * (1 + X^(2^n.log2)) := by
    have e : n = (n-2^n.log2) + 2^n.log2 := by omega
    conv_lhs => rw [e, pow_add]
    rw [add_pow_char_pow, one_pow]
  have hdeg1 : ((1:Polynomial (ZMod 2)) + X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  have key : (Q * (1+X)^(n-2^n.log2)).coeff (2^n.log2) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt natDegree_mul_le
    have := natDegree_pow_le_of_le (n - 2^n.log2) hdeg1
    omega
  have hc0 : (Q * (1+X)^(n-2^n.log2)).coeff 0 = 1 := by
    rw [mul_coeff_zero, hQ0, coeff_zero_eq_eval_zero]
    simp
  have e2 : Q * ((1+X)^(n-2^n.log2) * (1+X^(2^n.log2)))
      = Q*(1+X)^(n-2^n.log2) + Q*(1+X)^(n-2^n.log2) * X^(2^n.log2) := by ring
  rw [hsplit, e2, coeff_add, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, key, hc0] at hj
  simp at hj

end OMA.AuxA397621

theorem OMA.solution : OMA.R_oeis_a397621_R1_H2_R1.H2 := by
  intro n hn _ m hm
  exact OMA.AuxA397621.lower n hn m hm
