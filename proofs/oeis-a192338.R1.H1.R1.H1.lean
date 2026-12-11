import OMAReductions.R_oeis_a192338_R1_H1_R1

namespace OMA.AuxA192338
open OMA.S_oeis_a192338 Polynomial

lemma red_aux (f r q : ℤ[X]) (h : f = r + (X^2 - X - 2) * q) (hr : r.degree ≤ 1) :
    reduce f = r := by
  have hm : (X^2 - X - 2 : ℤ[X]).Monic := by monicity!
  have hd : (X^2 - X - 2 : ℤ[X]).degree = 2 := by compute_degree!
  have hlt : r.degree < (X^2 - X - 2 : ℤ[X]).degree := by
    rw [hd]
    exact lt_of_le_of_lt hr (by first | decide | norm_num | exact WithBot.coe_lt_coe.mpr (by norm_num))
  unfold reduce
  have h1 : f %ₘ (X^2 - X - 2) = r %ₘ (X^2 - X - 2) := by
    apply modByMonic_eq_of_dvd_sub hm
    rw [h]
    exact ⟨q, by ring⟩
  rw [h1]
  exact (modByMonic_eq_self_iff hm).2 hlt

lemma Fs (n : ℕ) : F (n+1) = (X + 1) * F n + (F n).comp (-X) := by
  first | rfl | simp [F]

lemma F0 : F 0 = 1 := by first | rfl | simp [F]

lemma F1 : F 1 = X + 2 := by
  show F (0+1) = _
  rw [Fs, F0]
  first
  | (simp only [one_comp]; ring)
  | (simp <;> ring)

lemma F2 : F 2 = X^2 + 2*X + 4 := by
  show F (1+1) = _
  rw [Fs, F1]
  first
  | (simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]; ring)
  | (simp [add_comp, mul_comp, pow_comp]; ring)
  | (simp [add_comp, mul_comp, pow_comp])
  | (simp [add_comp, mul_comp, pow_comp]; push_cast; ring)

lemma F3 : F 3 = X^3 + 4*X^2 + 4*X + 8 := by
  show F (2+1) = _
  rw [Fs, F2]
  first
  | (simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]; ring)
  | (simp [add_comp, mul_comp, pow_comp]; ring)
  | (simp [add_comp, mul_comp, pow_comp])
  | (simp [add_comp, mul_comp, pow_comp]; push_cast; ring)

lemma F4 : F 4 = X^4 + 4*X^3 + 12*X^2 + 8*X + 16 := by
  show F (3+1) = _
  rw [Fs, F3]
  first
  | (simp only [add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]; ring)
  | (simp [add_comp, mul_comp, pow_comp]; ring)
  | (simp [add_comp, mul_comp, pow_comp])
  | (simp [add_comp, mul_comp, pow_comp]; push_cast; ring)

lemma a1 : a 1 = 1 := by
  show (reduce (F 0)).coeff 0 = 1
  rw [red_aux (F 0) 1 0 (by rw [F0]; ring) (by compute_degree!)]
  simp

lemma a2 : a 2 = 2 := by
  show (reduce (F 1)).coeff 0 = 2
  rw [red_aux (F 1) (X + 2) 0 (by rw [F1]; ring) (by compute_degree!)]
  simp

lemma a3 : a 3 = 6 := by
  show (reduce (F 2)).coeff 0 = 6
  rw [red_aux (F 2) (3*X + 6) 1 (by rw [F2]; ring) (by compute_degree!)]
  simp

lemma a4 : a 4 = 18 := by
  show (reduce (F 3)).coeff 0 = 18
  rw [red_aux (F 3) (11*X + 18) (X + 5) (by rw [F3]; ring) (by compute_degree!)]
  simp

lemma a5 : a 5 = 54 := by
  show (reduce (F 4)).coeff 0 = 54
  rw [red_aux (F 4) (37*X + 54) (X^2 + 5*X + 19) (by rw [F4]; ring) (by compute_degree!)]
  simp

end OMA.AuxA192338

theorem OMA.solution : OMA.R_oeis_a192338_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  show OMA.S_oeis_a192338.a 5 = 4 * OMA.S_oeis_a192338.a 4 + OMA.S_oeis_a192338.a 3 - 10 * OMA.S_oeis_a192338.a 2 - 4 * OMA.S_oeis_a192338.a 1
  rw [OMA.AuxA192338.a5, OMA.AuxA192338.a4, OMA.AuxA192338.a3, OMA.AuxA192338.a2, OMA.AuxA192338.a1]
  norm_num
