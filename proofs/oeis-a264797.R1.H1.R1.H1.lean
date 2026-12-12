import OMAReductions.R_oeis_a264797_R1_H1_R1

namespace OMA.Aux264797

open OMA.S_oeis_a264797

def mk {α : Type} (g : ℕ → α) : ℕ → ℕ → List α
  | _, 0 => []
  | s, k + 1 => g s :: mk g (s + 1) k

def nth {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, n + 1 => nth d l n

theorem nth_mk {α : Type} (g : ℕ → α) (d : α) : ∀ k s a, a < k → nth d (mk g s k) a = g (s + a)
  | 0, s, a, h => absurd h (Nat.not_lt_zero _)
  | k + 1, s, 0, _ => rfl
  | k + 1, s, a + 1, h => by
      rw [show mk g s (k+1) = g s :: mk g (s+1) k from rfl,
        show nth d (g s :: mk g (s+1) k) (a+1) = nth d (mk g (s+1) k) a from rfl,
        nth_mk g d k (s+1) a (by omega)]
      congr 1
      omega

def getG (L : List (List Bool)) (i j : ℤ) : Bool :=
  if -9 ≤ i ∧ i ≤ 9 ∧ -9 ≤ j ∧ j ≤ 9 then
    nth false (nth [] L (i + 9).toNat) (j + 9).toNat
  else false

def rule (L : List (List Bool)) (i j : ℤ) : Bool :=
  Nat.testBit 342 ((getG L i j).toNat + 2 * ((getG L (i + 1) j).toNat +
      (getG L (i - 1) j).toNat + (getG L i (j + 1)).toNat + (getG L i (j - 1)).toNat))

def tab (f : ℤ → ℤ → Bool) : List (List Bool) :=
  mk (fun a => mk (fun b => f ((a : ℤ) - 9) ((b : ℤ) - 9)) 0 19) 0 19

def gridL : ℕ → List (List Bool)
  | 0 => tab (fun i j => decide (i = 0 ∧ j = 0))
  | t + 1 => tab (rule (gridL t))

theorem getG_tab (f : ℤ → ℤ → Bool) (i j : ℤ) (hw : -9 ≤ i ∧ i ≤ 9 ∧ -9 ≤ j ∧ j ≤ 9) :
    getG (tab f) i j = f i j := by
  unfold getG
  rw [if_pos hw]
  obtain ⟨h1, h2, h3, h4⟩ := hw
  obtain ⟨a, ha'⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ i + 9 by omega)
  obtain ⟨b, hb'⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ j + 9 by omega)
  obtain rfl : i = (a : ℤ) - 9 := by omega
  obtain rfl : j = (b : ℤ) - 9 := by omega
  have ha : a < 19 := by omega
  have hb : b < 19 := by omega
  have ea : ((a : ℤ) - 9 + 9).toNat = a := by simp
  have eb : ((b : ℤ) - 9 + 9).toNat = b := by simp
  rw [ea, eb]
  unfold tab
  rw [nth_mk _ _ 19 0 a ha]
  beta_reduce
  rw [nth_mk _ _ 19 0 b hb, Nat.zero_add, Nat.zero_add]

theorem cone : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i ∨ i < -(t : ℤ) ∨ (t : ℤ) < j ∨ j < -(t : ℤ)) → cell 342 t i j = false
  | 0, i, j, h => by
    show decide (i = 0 ∧ j = 0) = false
    rw [decide_eq_false_iff_not]
    omega
  | t + 1, i, j, h => by
    have h1 := cone t i j (by omega)
    have h2 := cone t (i + 1) j (by omega)
    have h3 := cone t (i - 1) j (by omega)
    have h4 := cone t i (j + 1) (by omega)
    have h5 := cone t i (j - 1) (by omega)
    simp only [cell, h1, h2, h3, h4, h5] <;> decide

theorem cell_eq : ∀ t : ℕ, t ≤ 8 → ∀ i j : ℤ, cell 342 t i j = getG (gridL t) i j
  | 0, _, i, j => by
    by_cases hw : -9 ≤ i ∧ i ≤ 9 ∧ -9 ≤ j ∧ j ≤ 9
    · rw [show gridL 0 = tab (fun i j => decide (i = 0 ∧ j = 0)) from rfl, getG_tab _ _ _ hw]
      rfl
    · have hw' := hw
      simp only [not_and_or, not_le] at hw'
      rw [cone 0 i j (by omega)]
      unfold getG
      rw [if_neg hw]
  | t + 1, ht, i, j => by
    have ih := cell_eq t (by omega)
    by_cases hw : -9 ≤ i ∧ i ≤ 9 ∧ -9 ≤ j ∧ j ≤ 9
    · rw [show gridL (t + 1) = tab (rule (gridL t)) from rfl, getG_tab _ _ _ hw]
      simp only [cell, ih, rule]
    · have hw' := hw
      simp only [not_and_or, not_le] at hw'
      rw [cone (t + 1) i j (by omega)]
      unfold getG
      rw [if_neg hw]

def cnt (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if getG (gridL t) ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

theorem onCount_eq (t : ℕ) (h : t ≤ 8) : onCount 342 t = cnt t := by
  unfold onCount cnt
  simp only [cell_eq t h]

theorem cnt_rel : cnt 8 + 2 * cnt 2 = 2 * cnt 6 + cnt 0 := by
  decide +kernel

end OMA.Aux264797

theorem OMA.solution : OMA.R_oeis_a264797_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  show ((OMA.S_oeis_a264797.onCount 342 8 : ℤ) : ℚ) = 2 * ((OMA.S_oeis_a264797.onCount 342 6 : ℤ) : ℚ) - 2 * ((OMA.S_oeis_a264797.onCount 342 2 : ℤ) : ℚ) + ((OMA.S_oeis_a264797.onCount 342 0 : ℤ) : ℚ)
  rw [OMA.Aux264797.onCount_eq 8 (by norm_num), OMA.Aux264797.onCount_eq 6 (by norm_num),
    OMA.Aux264797.onCount_eq 2 (by norm_num), OMA.Aux264797.onCount_eq 0 (by norm_num)]
  have e := OMA.Aux264797.cnt_rel
  have e' : ((OMA.Aux264797.cnt 8 + 2 * OMA.Aux264797.cnt 2 : ℕ) : ℚ) = ((2 * OMA.Aux264797.cnt 6 + OMA.Aux264797.cnt 0 : ℕ) : ℚ) := by rw [e]
  push_cast at e' ⊢
  linarith
