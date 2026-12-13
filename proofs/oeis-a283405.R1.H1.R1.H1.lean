import OMAReductions.R_oeis_a283405_R1_H1_R1

namespace OMA.Aux283405
open OMA.S_oeis_a283405

def M : ℕ := 2 ^ 18769 - 1

def stepF (x a b c d : ℕ) : ℕ :=
  ((x ^^^ M) &&& ((((a &&& b) &&& c) &&& d) ^^^ M)) |||
  ((x &&& (((a ||| b) ||| c) ||| d)) &&&
    (((((a ^^^ b) ^^^ c) ^^^ d) &&&
      ((((((a &&& b) ||| (a &&& c)) ||| (a &&& d)) ||| (b &&& c)) ||| (b &&& d)) ||| (c &&& d))) ^^^ M))

def stepG (g : ℕ) : ℕ := stepF g (g >>> 137) (g <<< 137) (g >>> 1) (g <<< 1)

def simG : ℕ → ℕ
  | 0 => 2 ^ 9384
  | t + 1 => stepG (simG t)

def getN (t x y : ℕ) : Bool := (simG t).testBit (x * 137 + y)

def rule (x n1 n2 n3 n4 : Bool) : Bool :=
  Nat.testBit 637 (x.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

theorem M_testBit (k : ℕ) (hk : k < 18769) : M.testBit k = true := by
  unfold M
  first
    | (rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk)
    | simp [Nat.testBit_two_pow_sub_one, hk]

theorem stepF_testBit (x a b c d k : ℕ) (hk : k < 18769) :
    (stepF x a b c d).testBit k =
      rule (x.testBit k) (a.testBit k) (b.testBit k) (c.testBit k) (d.testBit k) := by
  simp only [stepF, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, M_testBit k hk]
  generalize x.testBit k = p1
  generalize a.testBit k = p2
  generalize b.testBit k = p3
  generalize c.testBit k = p4
  generalize d.testBit k = p5
  revert p1 p2 p3 p4 p5
  decide

theorem sr (g s k : ℕ) : (g >>> s).testBit k = g.testBit (s + k) := by
  first
    | exact Nat.testBit_shiftRight g
    | simp [Nat.testBit_shiftRight, Nat.add_comm]

theorem sl (g s k : ℕ) (h : s ≤ k) : (g <<< s).testBit k = g.testBit (k - s) := by
  first
    | (rw [Nat.testBit_shiftLeft]; simp [h])
    | simp [Nat.testBit_shiftLeft, h]

theorem getN_succ (t x y : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 135) (hy1 : 1 ≤ y) (hy2 : y ≤ 135) :
    getN (t+1) x y = rule (getN t x y) (getN t (x+1) y) (getN t (x-1) y)
      (getN t x (y+1)) (getN t x (y-1)) := by
  have hk : x * 137 + y < 18769 := by omega
  have e : getN (t+1) x y = (stepF (simG t) (simG t >>> 137) (simG t <<< 137)
      (simG t >>> 1) (simG t <<< 1)).testBit (x * 137 + y) := by
    first | rfl | simp [getN, simG, stepG]
  have h137 : 137 ≤ x * 137 + y := by omega
  have h1 : 1 ≤ x * 137 + y := by omega
  rw [e, stepF_testBit _ _ _ _ _ _ hk, sr (simG t) 137 (x * 137 + y),
    sl (simG t) 137 (x * 137 + y) h137, sr (simG t) 1 (x * 137 + y),
    sl (simG t) 1 (x * 137 + y) h1]
  have e1 : 137 + (x * 137 + y) = (x + 1) * 137 + y := by ring
  have e2 : x * 137 + y - 137 = (x - 1) * 137 + y := by omega
  have e3 : 1 + (x * 137 + y) = x * 137 + (y + 1) := by ring
  have e4 : x * 137 + y - 1 = x * 137 + (y - 1) := by omega
  rw [e1, e2, e3, e4] <;> rfl

theorem cell_eq : ∀ t x y : ℕ, t ≤ x → x + t ≤ 136 → t ≤ y → y + t ≤ 136 →
    cell 637 t ((x : ℤ) - 68) ((y : ℤ) - 68) = getN t x y := by
  intro t
  induction t with
  | zero =>
    intro x y _ hx2 _ hy2
    show decide (((x : ℤ) - 68) = 0 ∧ ((y : ℤ) - 68) = 0) = Nat.testBit (2 ^ 9384) (x * 137 + y)
    by_cases h : x = 68 ∧ y = 68
    · have h1 : ((x : ℤ) - 68 = 0 ∧ (y : ℤ) - 68 = 0) := by omega
      have h2 : x * 137 + y = 9384 := by omega
      rw [decide_eq_true h1, h2]
      first
        | rw [Nat.testBit_two_pow_self]
        | simp [Nat.testBit_two_pow]
    · have h1 : ¬((x : ℤ) - 68 = 0 ∧ (y : ℤ) - 68 = 0) := by omega
      have h2 : 9384 ≠ x * 137 + y := by omega
      rw [decide_eq_false h1]
      first
        | rw [Nat.testBit_two_pow_of_ne h2]
        | simp [Nat.testBit_two_pow, h2]
  | succ t ih =>
    intro x y hx1 hx2 hy1 hy2
    rw [getN_succ t x y (by omega) (by omega) (by omega) (by omega)]
    rw [← ih x y (by omega) (by omega) (by omega) (by omega),
      ← ih (x+1) y (by omega) (by omega) (by omega) (by omega),
      ← ih (x-1) y (by omega) (by omega) (by omega) (by omega),
      ← ih x (y+1) (by omega) (by omega) (by omega) (by omega),
      ← ih x (y-1) (by omega) (by omega) (by omega) (by omega)]
    have e1 : ((x + 1 : ℕ) : ℤ) - 68 = (x : ℤ) - 68 + 1 := by push_cast; ring
    have e2 : ((x - 1 : ℕ) : ℤ) - 68 = (x : ℤ) - 68 - 1 := by omega
    have e3 : ((y + 1 : ℕ) : ℤ) - 68 = (y : ℤ) - 68 + 1 := by push_cast; ring
    have e4 : ((y - 1 : ℕ) : ℤ) - 68 = (y : ℤ) - 68 - 1 := by omega
    rw [e1, e2, e3, e4]
    rfl

theorem cell_axis (n k : ℕ) (hn : n ≤ 34) (hk : k ≤ 34) :
    cell 637 n (k : ℤ) 0 = getN n (k + 68) 68 := by
  have := cell_eq n (k + 68) 68 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((k + 68 : ℕ) : ℤ) - 68 = (k : ℤ) := by push_cast; ring
  have e2 : ((68 : ℕ) : ℤ) - 68 = 0 := by norm_num
  first
    | (rw [e1, e2] at this; exact this)
    | simpa using this

def aA (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if getN n (k + 68) 68 then (10 : ℤ) ^ (n - k) else 0

theorem a_eq (n : ℕ) (hn : n ≤ 34) : OMA.S_oeis_a283405.a n = aA n := by
  unfold OMA.S_oeis_a283405.a aA
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [cell_axis n k hn (by omega)]

end OMA.Aux283405

theorem OMA.solution : OMA.R_oeis_a283405_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  show ((OMA.S_oeis_a283405.a 34 : ℤ) : ℚ) = 10 * ((OMA.S_oeis_a283405.a 33 : ℤ) : ℚ) + ((OMA.S_oeis_a283405.a 32 : ℤ) : ℚ) - 10 * ((OMA.S_oeis_a283405.a 31 : ℤ) : ℚ)
  have h : OMA.Aux283405.aA 34 = 10 * OMA.Aux283405.aA 33 + OMA.Aux283405.aA 32 - 10 * OMA.Aux283405.aA 31 := by
    decide +kernel
  rw [OMA.Aux283405.a_eq 34 (by norm_num), OMA.Aux283405.a_eq 33 (by norm_num),
    OMA.Aux283405.a_eq 32 (by norm_num), OMA.Aux283405.a_eq 31 (by norm_num), h]
  push_cast
  try ring
