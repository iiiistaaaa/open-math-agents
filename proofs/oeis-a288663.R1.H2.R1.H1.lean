import OMAReductions.R_oeis_a288663_R1_H2_R1

namespace OMA.S_oeis_a288663

def znxt (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (493 : ℕ).testBit ((f i j).toNat + 2 * ((f (i + 1) j).toNat +
      (f (i - 1) j).toNat + (f i (j + 1)).toNat + (f i (j - 1)).toNat))

theorem zcell_succ (t : ℕ) : cell 493 (t + 1) = znxt (cell 493 t) := rfl

def zbg (t : ℕ) : Bool := decide (t % 2 = 1)

def znth {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: l, k + 1, d => znth l k d

def zbuild {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n + 1, g => g 0 :: zbuild n (fun m => g (m + 1))

theorem znth_build {α : Type} (n : ℕ) (g : ℕ → α) (k : ℕ) (d : α) (h : k < n) :
    znth (zbuild n g) k d = g k := by
  induction n generalizing g k with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (fun m => g (m + 1)) k (by omega)

def zmk (f : ℤ → ℤ → Bool) : List (List Bool) :=
  zbuild 17 (fun x => zbuild 17 (fun y => f ((x : ℤ) - 8) ((y : ℤ) - 8)))

def zlook (b : Bool) (T : List (List Bool)) (i j : ℤ) : Bool :=
  if -8 ≤ i ∧ i ≤ 8 ∧ -8 ≤ j ∧ j ≤ 8 then znth (znth T (i + 8).toNat []) (j + 8).toNat b else b

theorem zlook_in (f : ℤ → ℤ → Bool) (b : Bool) (i j : ℤ)
    (hw : -8 ≤ i ∧ i ≤ 8 ∧ -8 ≤ j ∧ j ≤ 8) : zlook b (zmk f) i j = f i j := by
  have h1 : (i + 8).toNat < 17 := by omega
  have h2 : (j + 8).toNat < 17 := by omega
  unfold zlook
  rw [if_pos hw]
  unfold zmk
  rw [znth_build 17 _ _ _ h1]
  rw [znth_build 17 _ _ _ h2]
  show f (((i + 8).toNat : ℤ) - 8) (((j + 8).toNat : ℤ) - 8) = f i j
  congr 1 <;> omega

theorem zlook_out (b : Bool) (T : List (List Bool)) (i j : ℤ)
    (hw : ¬ (-8 ≤ i ∧ i ≤ 8 ∧ -8 ≤ j ∧ j ≤ 8)) : zlook b T i j = b := by
  unfold zlook
  rw [if_neg hw]

theorem zabsb (i j : ℤ) (t : ℕ) (h : ((t + 1 : ℕ) : ℤ) < |i| + |j|) :
    (t : ℤ) < |i + 1| + |j| ∧ (t : ℤ) < |i - 1| + |j| ∧ (t : ℤ) < |i| + |j + 1| ∧
      (t : ℤ) < |i| + |j - 1| ∧ (t : ℤ) < |i| + |j| := by
  rcases abs_cases i with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
  rcases abs_cases (i + 1) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
  rcases abs_cases (i - 1) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
  rcases abs_cases j with ⟨a4, _⟩ | ⟨a4, _⟩ <;>
  rcases abs_cases (j + 1) with ⟨a5, _⟩ | ⟨a5, _⟩ <;>
  rcases abs_cases (j - 1) with ⟨a6, _⟩ | ⟨a6, _⟩ <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem zkey : ∀ b : Bool,
    (493 : ℕ).testBit (b.toNat + 2 * (b.toNat + b.toNat + b.toNat + b.toNat)) = !b := by
  decide

theorem zbgl (t : ℕ) : ∀ i j : ℤ, (t : ℤ) < |i| + |j| → cell 493 t i j = zbg t := by
  induction t with
  | zero =>
    intro i j h
    have hne : ¬ (i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    show decide (i = 0 ∧ j = 0) = zbg 0
    rw [decide_eq_false hne]
    rfl
  | succ t ih =>
    intro i j h
    obtain ⟨h1, h2, h3, h4, h5⟩ := zabsb i j t h
    have key2 : zbg (t + 1) = !zbg t := by
      unfold zbg
      rcases Nat.mod_two_eq_zero_or_one t with h' | h'
      · have : (t + 1) % 2 = 1 := by omega
        rw [h', this]
        rfl
      · have : (t + 1) % 2 = 0 := by omega
        rw [h', this]
        rfl
    rw [zcell_succ t]
    unfold znxt
    rw [ih i j h5, ih (i + 1) j h1, ih (i - 1) j h2, ih i (j + 1) h3, ih i (j - 1) h4,
      zkey (zbg t), key2]

theorem zstep (t : ℕ) (T : List (List Bool)) (ht : t + 1 ≤ 8)
    (h : cell 493 t = zlook (zbg t) T) :
    cell 493 (t + 1) = zlook (zbg (t + 1)) (zmk (znxt (zlook (zbg t) T))) := by
  funext i j
  by_cases hw : -8 ≤ i ∧ i ≤ 8 ∧ -8 ≤ j ∧ j ≤ 8
  · rw [zlook_in _ _ _ _ hw, ← h, zcell_succ t]
  · rw [zlook_out _ _ _ _ hw]
    exact zbgl (t + 1) i j (by
      rcases abs_cases i with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases j with ⟨a2, _⟩ | ⟨a2, _⟩ <;> omega)

def zT0 : List (List Bool) := zmk (fun i j => decide (i = 0 ∧ j = 0))
def zT1 : List (List Bool) := zmk (znxt (zlook (zbg 0) zT0))
def zT2 : List (List Bool) := zmk (znxt (zlook (zbg 1) zT1))
def zT3 : List (List Bool) := zmk (znxt (zlook (zbg 2) zT2))
def zT4 : List (List Bool) := zmk (znxt (zlook (zbg 3) zT3))
def zT5 : List (List Bool) := zmk (znxt (zlook (zbg 4) zT4))
def zT6 : List (List Bool) := zmk (znxt (zlook (zbg 5) zT5))
def zT7 : List (List Bool) := zmk (znxt (zlook (zbg 6) zT6))

theorem zc0 : cell 493 0 = zlook (zbg 0) zT0 := by
  funext i j
  by_cases hw : -8 ≤ i ∧ i ≤ 8 ∧ -8 ≤ j ∧ j ≤ 8
  · rw [zT0, zlook_in _ _ _ _ hw] <;> rfl
  · rw [zlook_out _ _ _ _ hw]
    exact zbgl 0 i j (by
      rcases abs_cases i with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases j with ⟨a2, _⟩ | ⟨a2, _⟩ <;> omega)

theorem zc1 : cell 493 1 = zlook (zbg 1) zT1 := zstep 0 zT0 (by norm_num) zc0
theorem zc2 : cell 493 2 = zlook (zbg 2) zT2 := zstep 1 zT1 (by norm_num) zc1
theorem zc3 : cell 493 3 = zlook (zbg 3) zT3 := zstep 2 zT2 (by norm_num) zc2
theorem zc4 : cell 493 4 = zlook (zbg 4) zT4 := zstep 3 zT3 (by norm_num) zc3
theorem zc5 : cell 493 5 = zlook (zbg 5) zT5 := zstep 4 zT4 (by norm_num) zc4
theorem zc6 : cell 493 6 = zlook (zbg 6) zT6 := zstep 5 zT5 (by norm_num) zc5
theorem zc7 : cell 493 7 = zlook (zbg 7) zT7 := zstep 6 zT6 (by norm_num) zc6

theorem zkeyA : a 7 = 7 * a 5 - 14 * a 3 + 8 * a 1 := by
  unfold a
  rw [zc7, zc5, zc3, zc1]
  decide +kernel

end OMA.S_oeis_a288663

theorem OMA.solution : OMA.R_oeis_a288663_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a288663_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have k := OMA.S_oeis_a288663.zkeyA
  show ((OMA.S_oeis_a288663.a 7 : ℤ) : ℚ) = 7 * ((OMA.S_oeis_a288663.a 5 : ℤ) : ℚ) - 14 * ((OMA.S_oeis_a288663.a 3 : ℤ) : ℚ) + 8 * ((OMA.S_oeis_a288663.a 1 : ℤ) : ℚ)
  rw [k] <;> push_cast <;> ring
