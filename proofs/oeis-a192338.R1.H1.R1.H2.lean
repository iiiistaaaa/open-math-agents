import OMAReductions.R_oeis_a192338_R1_H1_R1

namespace OMA.Aux192338
open OMA.S_oeis_a192338 Polynomial

lemma red (f : ℤ[X]) : 3 * (reduce f).coeff 0 = f.eval 2 + 2 * f.eval (-1) := by
  have hm : (X ^ 2 - X - 2 : ℤ[X]).Monic := by
    have hpe : (X ^ 2 - X - 2 : ℤ[X]) = (X - C 2) * (X + C 1) := by
      first
        | (simp only [map_one, map_ofNat]; ring)
        | (simp; ring)
        | (norm_num; ring)
    rw [hpe]
    exact (monic_X_sub_C _).mul (monic_X_add_C _)
  have hnd : (X ^ 2 - X - 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hne : (X ^ 2 - X - 2 : ℤ[X]) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hnd
    omega
  have hlt := natDegree_modByMonic_lt f hm hne
  rw [hnd] at hlt
  have hr := eq_X_add_C_of_natDegree_le_one
    (show (f %ₘ (X ^ 2 - X - 2)).natDegree ≤ 1 by omega)
  have hf : f %ₘ (X ^ 2 - X - 2) + (X ^ 2 - X - 2) * (f /ₘ (X ^ 2 - X - 2)) = f := by
    first
      | exact modByMonic_add_div f hm
      | exact modByMonic_add_div f (X ^ 2 - X - 2 : ℤ[X])
      | exact modByMonic_add_div (q := (X ^ 2 - X - 2 : ℤ[X])) f
  have z2 : (X ^ 2 - X - 2 : ℤ[X]).eval 2 = 0 := by
    first | (simp; norm_num) | simp | norm_num
  have z1 : (X ^ 2 - X - 2 : ℤ[X]).eval (-1) = 0 := by
    first | (simp; norm_num) | simp | norm_num
  have e2 : f.eval 2 = (f %ₘ (X ^ 2 - X - 2)).eval 2 := by
    have := congrArg (eval 2) hf
    rw [eval_add, eval_mul, z2, zero_mul, add_zero] at this
    exact this.symm
  have e1 : f.eval (-1) = (f %ₘ (X ^ 2 - X - 2)).eval (-1) := by
    have := congrArg (eval (-1)) hf
    rw [eval_add, eval_mul, z1, zero_mul, add_zero] at this
    exact this.symm
  have e2' := congrArg (eval 2) hr
  have e1' := congrArg (eval (-1)) hr
  simp only [eval_add, eval_mul, eval_C, eval_X] at e2' e1'
  unfold reduce
  linear_combination -e2 - e2' - 2 * e1 - 2 * e1'

lemma F_eval (n : ℕ) (x : ℤ) :
    (F (n + 1)).eval x = (x + 1) * (F n).eval x + (F n).eval (-x) := by
  show eval x ((X + 1) * F n + (F n).comp (-X)) = _
  simp only [eval_add, eval_mul, eval_X, eval_one, eval_comp, eval_neg]

lemma hu (k : ℕ) : (F (k + 2)).eval 2 = 2 * (F (k + 1)).eval 2 + 4 * (F k).eval 2 := by
  have h1 : (F (k + 1)).eval 2 = (2 + 1) * (F k).eval 2 + (F k).eval (-2) := F_eval k 2
  have h2 : (F (k + 2)).eval 2 = (2 + 1) * (F (k + 1)).eval 2 + (F (k + 1)).eval (-2) :=
    F_eval (k + 1) 2
  have h3 : (F (k + 1)).eval (-2) = (-2 + 1) * (F k).eval (-2) + (F k).eval 2 := by
    have := F_eval k (-2)
    rwa [neg_neg] at this
  linear_combination h2 + h3 + h1

lemma hq (k : ℕ) :
    (F (k + 2)).eval (-1) = 2 * (F (k + 1)).eval (-1) + (F k).eval (-1) := by
  have g1 : (F (k + 2)).eval (-1) = (-1 + 1) * (F (k + 1)).eval (-1) + (F (k + 1)).eval 1 := by
    have := F_eval (k + 1) (-1)
    rwa [neg_neg] at this
  have g2 : (F (k + 1)).eval 1 = (1 + 1) * (F k).eval 1 + (F k).eval (-1) := F_eval k 1
  have g3 : (F (k + 1)).eval (-1) = (-1 + 1) * (F k).eval (-1) + (F k).eval 1 := by
    have := F_eval k (-1)
    rwa [neg_neg] at this
  linear_combination g1 + g2 - 2 * g3

lemma a_succ (k : ℕ) : 3 * a (k + 1) = (F k).eval 2 + 2 * (F k).eval (-1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact red _

theorem H2proof : OMA.R_oeis_a192338_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a192338_R1_H1_R1.H2
  intro n h4 _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have e1 : m + 5 - 1 = m + 4 := by omega
  have e2 : m + 5 - 2 = m + 3 := by omega
  have e3 : m + 5 - 3 = m + 2 := by omega
  have e4 : m + 5 - 4 = m + 1 := by omega
  rw [e1, e2, e3, e4]
  have k0 : 3 * a (m + 1) = (F m).eval 2 + 2 * (F m).eval (-1) := a_succ m
  have k1 : 3 * a (m + 2) = (F (m + 1)).eval 2 + 2 * (F (m + 1)).eval (-1) := a_succ (m + 1)
  have k2 : 3 * a (m + 3) = (F (m + 2)).eval 2 + 2 * (F (m + 2)).eval (-1) := a_succ (m + 2)
  have k3 : 3 * a (m + 4) = (F (m + 3)).eval 2 + 2 * (F (m + 3)).eval (-1) := a_succ (m + 3)
  have k4 : 3 * a (m + 5) = (F (m + 4)).eval 2 + 2 * (F (m + 4)).eval (-1) := a_succ (m + 4)
  have u0 : (F (m + 2)).eval 2 = 2 * (F (m + 1)).eval 2 + 4 * (F m).eval 2 := hu m
  have u1 : (F (m + 3)).eval 2 = 2 * (F (m + 2)).eval 2 + 4 * (F (m + 1)).eval 2 := hu (m + 1)
  have u2 : (F (m + 4)).eval 2 = 2 * (F (m + 3)).eval 2 + 4 * (F (m + 2)).eval 2 := hu (m + 2)
  have q0 : (F (m + 2)).eval (-1) = 2 * (F (m + 1)).eval (-1) + (F m).eval (-1) := hq m
  have q1 : (F (m + 3)).eval (-1) = 2 * (F (m + 2)).eval (-1) + (F (m + 1)).eval (-1) := hq (m + 1)
  have q2 : (F (m + 4)).eval (-1) = 2 * (F (m + 3)).eval (-1) + (F (m + 2)).eval (-1) := hq (m + 2)
  have h3 : 3 * a (m + 5) = 3 * (4 * a (m + 4) + a (m + 3) - 10 * a (m + 2) - 4 * a (m + 1)) := by
    linear_combination k4 - 4 * k3 - k2 + 10 * k1 + 4 * k0 + u2 - 2 * u1 - u0 + 2 * (q2 - 2 * q1 - 4 * q0)
  exact mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0) h3

end OMA.Aux192338

theorem OMA.solution : OMA.R_oeis_a192338_R1_H1_R1.H2 := by
  exact OMA.Aux192338.H2proof
