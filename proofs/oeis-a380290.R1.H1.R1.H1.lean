import OMAReductions.R_oeis_a380290_R1_H1_R1

namespace OMA.Aux380290
open PowerSeries OMA.S_oeis_a380290

def mulT (u v : List ℕ) : List ℕ :=
  (List.range 8).map (fun n => ∑ i ∈ Finset.range (n+1), u.getD i 0 * v.getD (n-i) 0)

def oneL : List ℕ := (List.range 8).map (fun i => if i = 0 then 1 else 0)

def baseL (k : ℕ) : List ℕ := (List.range 8).map (fun i => if k ∣ i then 1 else 0)

def powT (u : List ℕ) : ℕ → List ℕ
  | 0 => oneL
  | m+1 => mulT (powT u m) u

def GtL : ℕ → List ℕ
  | 0 => oneL
  | n+1 => mulT (GtL n) (powT (baseL (n+1)) ((n+1)^2))

theorem getD_map_range (f : ℕ → ℕ) {n : ℕ} (hn : n < 8) :
    ((List.range 8).map f).getD n 0 = f n := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hn]

def Rep (f : PowerSeries ℚ) (u : List ℕ) : Prop := ∀ i < 8, coeff i f = (u.getD i 0 : ℚ)

theorem rep_mul {f g : PowerSeries ℚ} {u v : List ℕ} (hf : Rep f u) (hg : Rep g v) :
    Rep (f * g) (mulT u v) := by
  intro n hn
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mulT, getD_map_range _ hn]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [Finset.mem_range] at hi
  try dsimp only
  rw [hf i (by omega), hg (n - i) (by omega)]

theorem rep_one : Rep 1 oneL := by
  intro i hi
  rw [oneL, getD_map_range _ hi, coeff_one]
  split_ifs <;> simp_all

theorem rep_pow {f : PowerSeries ℚ} {u : List ℕ} (hf : Rep f u) : ∀ m, Rep (f ^ m) (powT u m) := by
  intro m
  induction m with
  | zero => rw [pow_zero, powT]; exact rep_one
  | succ m ih => rw [pow_succ, powT]; exact rep_mul ih hf

theorem coeff_inv (k : ℕ) (hk : 0 < k) :
    ∀ n, coeff n ((1 - X ^ k : PowerSeries ℚ)⁻¹) = if k ∣ n then 1 else 0 := by
  have H : (1 - X ^ k : PowerSeries ℚ) * (1 - X ^ k)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hk.ne'])
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := congrArg (coeff n) H
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hk0 : ¬ k ≤ 0 := by omega
      rw [if_neg hk0, if_pos rfl] at h1
      rw [if_pos (dvd_zero k)]
      linarith
    · by_cases hkn : k ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
        have ih' := ih m (by omega)
        rw [if_pos hkn, if_neg (by omega : m + k ≠ 0), Nat.add_sub_cancel, ih'] at h1
        by_cases hd : k ∣ m
        · rw [if_pos hd] at h1
          rw [if_pos (Nat.dvd_add_self_right.mpr hd)]
          linarith
        · rw [if_neg hd] at h1
          rw [if_neg (fun h => hd (Nat.dvd_add_self_right.mp h))]
          linarith
      · rw [if_neg hkn, if_neg (by omega : n ≠ 0)] at h1
        have hnd : ¬ k ∣ n := fun h => by have := Nat.le_of_dvd hn h; omega
        rw [if_neg hnd]
        linarith

theorem rep_base (k : ℕ) (hk : 0 < k) : Rep ((1 - X ^ k : PowerSeries ℚ)⁻¹) (baseL k) := by
  intro i hi
  rw [coeff_inv k hk, baseL, getD_map_range _ hi]
  split_ifs <;> simp

theorem rep_Gt : ∀ n, Rep (Gt n) (GtL n) := by
  intro n
  induction n with
  | zero =>
    rw [Gt, GtL, Finset.Icc_eq_empty_of_lt (by norm_num), Finset.prod_empty]
    exact rep_one
  | succ n ih =>
    rw [Gt, Finset.prod_Icc_succ_top (by omega), GtL]
    exact rep_mul ih (rep_pow (rep_base (n+1) (by omega)) _)

theorem a7 : a 7 = ((powT (GtL 7) 7).getD 7 0 : ℚ) :=
  rep_pow (rep_Gt 7) 7 7 (by norm_num)

end OMA.Aux380290

theorem OMA.solution : OMA.R_oeis_a380290_R1_H1_R1.H1 := by
  intro p _ _ hp7
  subst hp7
  rw [OMA.Aux380290.a7]
  have hd : (OMA.Aux380290.powT (OMA.Aux380290.GtL 7) 7).getD 7 0 % 343 = 1 := by decide +kernel
  generalize (OMA.Aux380290.powT (OMA.Aux380290.GtL 7) 7).getD 7 0 = V at hd ⊢
  obtain ⟨q, rfl⟩ : ∃ q, V = 343 * q + 1 := ⟨V / 343, by omega⟩
  refine ⟨(q : ℤ), ?_⟩
  push_cast
  ring
