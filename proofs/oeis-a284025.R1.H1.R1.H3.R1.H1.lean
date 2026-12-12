import OMAReductions.R_oeis_a284025_R1_H1_R1_H3_R1

namespace OMA.Aux284025
open OMA.S_oeis_a284025

def rows : List (List ℕ) := [
    [1],
    [3, 1],
    [7, 1, 1],
    [13, 4, 3, 1],
    [25, 4, 2, 1, 1],
    [59, 21, 2, 1, 3, 1],
    [127, 23, 19, 1, 7, 1, 1],
    [215, 67, 57, 20, 13, 4, 3, 1],
    [407, 73, 41, 30, 9, 4, 2, 1, 1],
    [957, 328, 33, 27, 9, 5, 2, 1, 3, 1],
    [2029, 328, 289, 19, 8, 5, 3, 1, 7, 1, 1],
    [3429, 1112, 937, 278, 10, 5, 3, 4, 13, 4, 3, 1],
    [6437, 1136, 697, 284, 270, 7, 2, 4, 25, 4, 2, 1, 1],
    [15245, 5476, 659, 265, 900, 258, 2, 21, 59, 21, 2, 1, 3, 1],
    [32665, 6116, 5010, 265, 1989, 258, 274, 23, 127, 23, 19, 1, 7, 1, 1],
    [55067, 17317, 14610, 5193, 3429, 1106, 952, 322, 215, 67, 57, 20, 13, 4, 3, 1],
    [103967, 18855, 10579, 7881, 2341, 1138, 748, 458, 150, 73, 41, 30, 9, 4, 2, 1, 1],
    [245271, 84131, 8657, 7048, 2341, 1330, 580, 398, 188, 73, 33, 27, 9, 5, 2, 1, 3, 1],
    [518935, 84641, 73937, 4904, 2149, 1434, 596, 294, 169, 75, 32, 19, 8, 5, 3, 1, 7, 1, 1],
    [876821, 285348, 239731, 71464, 2629, 1422, 596, 290, 169, 90, 40, 22, 10, 5, 3, 4, 13, 4, 3, 1],
    [1646865, 291500, 178546, 73130, 69189, 1934, 596, 298, 173, 114, 56, 28, 14, 7, 2, 4, 25, 4, 2, 1, 1],
    [3899667, 1402813, 168434, 67818, 230471, 66190, 604, 302, 135, 98, 18, 8, 4, 2, 2, 21, 59, 21, 2, 1, 3, 1],
    [8355843, 1568023, 1283234, 67656, 508994, 66180, 67160, 292, 130, 96, 86, 10, 4, 2, 18, 23, 127, 23, 19, 1, 7, 1, 1],
    [14090241, 4434198, 3743402, 1329244, 877674, 279188, 232536, 66852, 130, 36, 212, 78, 4, 18, 56, 66, 215, 67, 57, 20, 13, 4, 3, 1],
    [26607617, 4827412, 2710206, 2017916, 603198, 281244, 170312, 66852, 66754, 44, 400, 110, 84, 18, 44, 74, 406, 73, 41, 30, 9, 4, 2, 1, 1],
    [62783491, 21540117, 2216598, 1805176, 605342, 346760, 176456, 70964, 233162, 66860, 914, 314, 212, 82, 36, 334, 956, 329, 33, 27, 9, 5, 2, 1, 3, 1],
    [132841475, 21671223, 18928514, 1255888, 535690, 346754, 238920, 70972, 511950, 67364, 66514, 314, 132, 90, 292, 326, 2025, 331, 288, 19, 8, 5, 3, 1, 7, 1, 1]]

def v (t x y : ℕ) : Bool := ((rows.getD t []).getD x 0).testBit y

def fold (x : ℕ) : ℕ := if x = 0 then 1 else x - 1

theorem fold_zero : fold 0 = 1 := by simp [fold]

theorem fold_succ (a : ℕ) : fold (a + 1) = a := by simp [fold]

theorem fold_le (x : ℕ) : fold x ≤ x + 1 := by
  unfold fold
  split <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule : ∀ t : Fin 26, ∀ x y : Fin 35, t.val + x.val < 34 → t.val + y.val < 34 →
    v (t.val + 1) x.val y.val =
      (782 : ℕ).testBit ((v t.val x.val y.val).toNat + 2 * ((v t.val (x.val + 1) y.val).toNat +
        (v t.val (fold x.val) y.val).toNat + (v t.val x.val (y.val + 1)).toNat +
        (v t.val x.val (fold y.val)).toNat)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem base : ∀ i j : Fin 35, decide (i.val = 0 ∧ j.val = 0) = v 0 i.val j.val := by
  decide +kernel

theorem negX (t : ℕ) (u w : ℤ) : cell 782 t (-u) w = cell 782 t u w := by
  rw [OMA.R_oeis_a284025_R1_H1_R1.swapCoordinates t w (-u),
    OMA.R_oeis_a284025_R1_H1_R1.reflectY,
    OMA.R_oeis_a284025_R1_H1_R1.swapCoordinates t u w]

theorem leftEq (t x : ℕ) (w : ℤ) :
    cell 782 t ((x : ℤ) - 1) w = cell 782 t ((fold x : ℕ) : ℤ) w := by
  by_cases hx : x = 0
  · subst hx
    rw [fold_zero, show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, negX]
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
    rw [fold_succ, show ((a + 1 : ℕ) : ℤ) - 1 = ((a : ℕ) : ℤ) by push_cast; ring]

theorem downEq (t : ℕ) (u : ℤ) (y : ℕ) :
    cell 782 t u ((y : ℤ) - 1) = cell 782 t u ((fold y : ℕ) : ℤ) := by
  by_cases hy : y = 0
  · subst hy
    rw [fold_zero, show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num,
      OMA.R_oeis_a284025_R1_H1_R1.reflectY]
  · obtain ⟨a, rfl⟩ : ∃ a, y = a + 1 := ⟨y - 1, by omega⟩
    rw [fold_succ, show ((a + 1 : ℕ) : ℤ) - 1 = ((a : ℕ) : ℤ) by push_cast; ring]

theorem cert (t : ℕ) : t ≤ 26 → ∀ x y : ℕ, t + x ≤ 34 → t + y ≤ 34 →
    cell 782 t (x : ℤ) (y : ℤ) = v t x y := by
  induction t with
  | zero =>
    intro _ x y hx hy
    have hb : decide (x = 0 ∧ y = 0) = v 0 x y := base ⟨x, by omega⟩ ⟨y, by omega⟩
    show decide ((x : ℤ) = 0 ∧ (y : ℤ) = 0) = v 0 x y
    rw [← hb]
    simp
  | succ t ih =>
    intro ht x y hx hy
    have ih' := ih (by omega)
    have c := ih' x y (by omega) (by omega)
    have east : cell 782 t ((x : ℤ) + 1) (y : ℤ) = v t (x + 1) y := by
      have h := ih' (x + 1) y (by omega) (by omega)
      push_cast at h
      exact h
    have north : cell 782 t (x : ℤ) ((y : ℤ) + 1) = v t x (y + 1) := by
      have h := ih' x (y + 1) (by omega) (by omega)
      push_cast at h
      exact h
    have hl := ih' (fold x) y (by have := fold_le x; omega) (by omega)
    have hd := ih' x (fold y) (by omega) (by have := fold_le y; omega)
    have r := rule ⟨t, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩
      (show t + x < 34 by omega) (show t + y < 34 by omega)
    show (782 : ℕ).testBit ((cell 782 t (x : ℤ) (y : ℤ)).toNat +
        2 * ((cell 782 t ((x : ℤ) + 1) (y : ℤ)).toNat + (cell 782 t ((x : ℤ) - 1) (y : ℤ)).toNat +
          (cell 782 t (x : ℤ) ((y : ℤ) + 1)).toNat + (cell 782 t (x : ℤ) ((y : ℤ) - 1)).toNat)) =
      v (t + 1) x y
    rw [leftEq, downEq, c, east, north, hl, hd]
    exact r.symm

def g : ℕ → ℕ → ℕ → Bool
  | 0, x, y => v 26 x y
  | s + 1, x, y => (782 : ℕ).testBit ((g s x y).toNat + 2 * ((g s (x + 1) y).toNat +
      (g s (fold x) y).toNat + (g s x (y + 1)).toNat + (g s x (fold y)).toNat))

theorem g_succ (s x y : ℕ) : g (s + 1) x y = (782 : ℕ).testBit ((g s x y).toNat +
    2 * ((g s (x + 1) y).toNat + (g s (fold x) y).toNat + (g s x (y + 1)).toNat +
      (g s x (fold y)).toNat)) := by
  first
  | rfl
  | rw [g]
  | simp [g]

theorem cert2 (s : ℕ) : ∀ x y : ℕ, s + x ≤ 8 → s + y ≤ 8 →
    cell 782 (26 + s) (x : ℤ) (y : ℤ) = g s x y := by
  induction s with
  | zero =>
    intro x y hx hy
    show cell 782 26 (x : ℤ) (y : ℤ) = v 26 x y
    exact cert 26 le_rfl x y (by omega) (by omega)
  | succ s ih =>
    intro x y hx hy
    rw [show 26 + (s + 1) = 26 + s + 1 by omega]
    have c := ih x y (by omega) (by omega)
    have east : cell 782 (26 + s) ((x : ℤ) + 1) (y : ℤ) = g s (x + 1) y := by
      have h := ih (x + 1) y (by omega) (by omega)
      push_cast at h
      exact h
    have north : cell 782 (26 + s) (x : ℤ) ((y : ℤ) + 1) = g s x (y + 1) := by
      have h := ih x (y + 1) (by omega) (by omega)
      push_cast at h
      exact h
    have hl := ih (fold x) y (by have := fold_le x; omega) (by omega)
    have hd := ih x (fold y) (by omega) (by have := fold_le y; omega)
    show (782 : ℕ).testBit ((cell 782 (26 + s) (x : ℤ) (y : ℤ)).toNat +
        2 * ((cell 782 (26 + s) ((x : ℤ) + 1) (y : ℤ)).toNat +
          (cell 782 (26 + s) ((x : ℤ) - 1) (y : ℤ)).toNat +
          (cell 782 (26 + s) (x : ℤ) ((y : ℤ) + 1)).toNat +
          (cell 782 (26 + s) (x : ℤ) ((y : ℤ) - 1)).toNat)) = g (s + 1) x y
    rw [leftEq, downEq, c, east, north, hl, hd, g_succ]

end OMA.Aux284025

theorem OMA.solution : OMA.R_oeis_a284025_R1_H1_R1_H3_R1.H1 := by
  intro t h1 h2
  obtain ⟨s, rfl⟩ : ∃ s, t = 26 + s := ⟨t - 26, by omega⟩
  have hs : s ≤ 5 := by omega
  have h : OMA.S_oeis_a284025.cell 782 (26 + s) 3 2 = OMA.Aux284025.g s 3 2 := by
    first
    | exact OMA.Aux284025.cert2 s 3 2 (by omega) (by omega)
    | exact_mod_cast OMA.Aux284025.cert2 s 3 2 (by omega) (by omega)
  rw [h]
  interval_cases s <;> decide +kernel
