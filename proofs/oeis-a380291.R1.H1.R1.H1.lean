import OMAReductions.R_oeis_a380291_R1_H1_R1

namespace OMA.A380291Aux

open PowerSeries

def sumR (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumR g n + g n

def cf (k m : ℕ) : ℕ :=
  if k ∣ m then (k ^ 2 * 7).descFactorial (m / k) / (m / k).factorial else 0

def vv : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | k+1, m => sumR (fun i => vv k i * cf (k+1) (m - i)) (m+1)

lemma sumR_eq (g : ℕ → ℕ) (n : ℕ) : sumR g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR, ih, Finset.sum_range_succ]

lemma cf_eq (k m : ℕ) : cf k m = if k ∣ m then (k ^ 2 * 7).choose (m / k) else 0 := by
  simp only [cf, Nat.choose_eq_descFactorial_div_factorial]

lemma coeff_factor (j N m : ℕ) :
    PowerSeries.coeff m (((1 : PowerSeries ℚ) + PowerSeries.X ^ (j+1)) ^ N) =
      ((if (j+1) ∣ m then N.choose (m / (j+1)) else 0 : ℕ) : ℚ) := by
  have hj : 0 < j + 1 := Nat.succ_pos j
  have key : ∀ t, PowerSeries.coeff m ((PowerSeries.X ^ (j+1) : PowerSeries ℚ) ^ t * 1 ^ (N - t)
      * ((N.choose t : ℕ) : PowerSeries ℚ)) = if m = (j+1) * t then (N.choose t : ℚ) else 0 := by
    intro t
    rw [one_pow, mul_one, ← pow_mul, ← nsmul_eq_mul', map_nsmul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [add_comm (1 : PowerSeries ℚ), add_pow, map_sum]
  refine (Finset.sum_congr rfl (fun t _ => key t)).trans ?_
  by_cases h : (j+1) ∣ m
  · rw [if_pos h]
    obtain ⟨q, rfl⟩ := h
    rw [Nat.mul_div_cancel_left q hj]
    rw [Finset.sum_eq_single q]
    · rw [if_pos rfl]
    · intro t _ ht
      rw [if_neg]
      intro h'
      exact ht (Nat.eq_of_mul_eq_mul_left hj h').symm
    · intro hq
      rw [Finset.mem_range] at hq
      rw [if_pos rfl, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [if_neg h, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro h'
    exact h ⟨t, h'⟩

lemma coeff_P (k m : ℕ) :
    PowerSeries.coeff m (∏ j ∈ Finset.Icc 1 k, ((1 : PowerSeries ℚ) + PowerSeries.X ^ j) ^ (j ^ 2 * 7))
      = (vv k m : ℚ) := by
  induction k generalizing m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hm : m = 0 <;> simp [vv, hm]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ih, coeff_factor, vv, sumR_eq, cf_eq, Nat.cast_sum, Nat.cast_mul, Nat.succ_eq_add_one]

lemma gt_seven : OMA.S_oeis_a380291.Gt 7 ^ 7 =
    ∏ j ∈ Finset.Icc 1 7, ((1 : PowerSeries ℚ) + PowerSeries.X ^ j) ^ (j ^ 2 * 7) := by
  rw [OMA.S_oeis_a380291.Gt, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun k _ => (pow_mul _ _ _).symm)

lemma a_seven : OMA.S_oeis_a380291.a 7 = (vv 7 7 : ℚ) := by
  rw [OMA.S_oeis_a380291.a, gt_seven, coeff_P]

lemma vv_mod : vv 7 7 % 343 = 1 := by decide +kernel

end OMA.A380291Aux

theorem OMA.solution : OMA.R_oeis_a380291_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a380291_R1_H1_R1.H1
  intro p _ _ hp
  subst hp
  have hm := OMA.A380291Aux.vv_mod
  have hd := Nat.div_add_mod (OMA.A380291Aux.vv 7 7) 343
  refine ⟨((OMA.A380291Aux.vv 7 7 / 343 : ℕ) : ℤ), ?_⟩
  rw [OMA.A380291Aux.a_seven]
  generalize OMA.A380291Aux.vv 7 7 = v at hm hd ⊢
  generalize v / 343 = q at hd ⊢
  rw [hm] at hd
  subst hd
  push_cast
  ring
