import OMAReductions.R_oeis_a301891_R1_H1_R1

namespace OMA.A301891B

def P (n : ℕ) : Prop := ∃ x y z w k : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
  x + 3 * y + 5 * z + 15 * w = 4 ^ k

noncomputable section

def anyR (f : ℕ → Bool) (c : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => false) (fun _ ih i => f i || ih (i + 1)) c

def allR (f : ℕ → Bool) (c : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true) (fun _ ih i => f i && ih (i + 1)) c

theorem anyR_sound (f : ℕ → Bool) (c : ℕ) : ∀ i, anyR f c i = true → ∃ j, f j = true := by
  induction c with
  | zero =>
    intro i h
    have h' : false = true := h
    exact absurd h' (by decide)
  | succ c ih =>
    intro i h
    have h' : (f i || anyR f c (i + 1)) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨i, h'⟩
    · exact ih (i + 1) h'

theorem allR_sound (f : ℕ → Bool) (c : ℕ) : ∀ i, allR f c i = true →
    ∀ j, i ≤ j → j < i + c → f j = true := by
  induction c with
  | zero => intro i _ j h1 h2; omega
  | succ c ih =>
    intro i h j h1 h2
    have h' : (f i && allR f c (i + 1)) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact h'.1
    · exact ih (i + 1) h'.2 j (by omega) (by omega)

def chk (n x y z w k : ℕ) : Bool :=
  Nat.beq (2 * n * n) (x * x + y * y + z * z + w * w) &&
    Nat.beq (x + 3 * y + 5 * z + 15 * w) (Nat.pow 4 k)

def isqAux (m : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun g => g)
    (fun _ ih g => cond (Nat.blt ((g + m / g) / 2) g) (ih ((g + m / g) / 2)) g) fuel

def isq (m : ℕ) : ℕ := isqAux m 40 16384

def sq64 (r : ℕ) : Bool :=
  Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 9 || Nat.beq r 16 || Nat.beq r 17 ||
  Nat.beq r 25 || Nat.beq r 33 || Nat.beq r 36 || Nat.beq r 41 || Nat.beq r 49 || Nat.beq r 57

def sq9 (r : ℕ) : Bool := Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 7
def sq5 (r : ℕ) : Bool := Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4
def sq7 (r : ℕ) : Bool := Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4

def sqf (D : ℕ) : Bool := sq64 (D % 64) && sq9 (D % 9) && sq5 (D % 5) && sq7 (D % 7)

def tryY (n k w z S s : ℕ) : Bool :=
  chk n (S - 3 * ((3 * S + s) / 10)) ((3 * S + s) / 10) z w k ||
  chk n (S - 3 * ((3 * S - s) / 10)) ((3 * S - s) / 10) z w k

def tryE (n k w z S D : ℕ) : Bool := sqf D && tryY n k w z S (isq D)

def tryD (n k w z S R : ℕ) : Bool :=
  Nat.ble (S * S) (10 * R) && Nat.ble R (S * S) && tryE n k w z S (10 * R - S * S)

def tryZ (n k w z : ℕ) : Bool :=
  tryD n k w z (Nat.pow 4 k - 15 * w - 5 * z) (2 * n * n - w * w - z * z)

def searchW3 (n k w S1 q : ℕ) : Bool :=
  anyR (tryZ n k w) ((10 * S1 + q) / 70 + 2 - (10 * S1 - q) / 70) ((10 * S1 - q) / 70)

def searchW2 (n k w S1 R1 : ℕ) : Bool :=
  Nat.ble (15 * w) (Nat.pow 4 k) && Nat.ble (w * w) (2 * n * n) && Nat.ble R1 (S1 * S1) &&
    Nat.ble (S1 * S1) (35 * R1) && searchW3 n k w S1 (isq (1400 * R1 - 40 * S1 * S1))

def searchW (n k w : ℕ) : Bool := searchW2 n k w (Nat.pow 4 k - 15 * w) (2 * n * n - w * w)

def searchK2 (n k T : ℕ) : Bool :=
  Nat.ble (2 * n * n) (T * T) && Nat.ble (T * T) (520 * n * n) && anyR (searchW n k) (T / 15 + 1) 0

def searchK (n k : ℕ) : Bool := searchK2 n k (Nat.pow 4 k)

def search (n : ℕ) : Bool := anyR (searchK n) 6 1

def searchN (n : ℕ) : Bool := (Nat.beq (n % 4) 0 && search (n / 4)) || search n

theorem chk_sound {n x y z w k : ℕ} (h : chk n x y z w k = true) : P n := by
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  refine ⟨x, y, z, w, k, ?_, ?_⟩
  · have e : 2 * n ^ 2 = 2 * n * n := by ring
    rw [e, h1]; ring
  · rw [h2]; exact Nat.pow_eq

theorem tryY_sound {n k w z S s : ℕ} (h : tryY n k w z S s = true) : P n := by
  unfold tryY at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact chk_sound h
  · exact chk_sound h

theorem tryE_sound {n k w z S D : ℕ} (h : tryE n k w z S D = true) : P n := by
  unfold tryE at h
  simp only [Bool.and_eq_true] at h
  exact tryY_sound h.2

theorem tryD_sound {n k w z S R : ℕ} (h : tryD n k w z S R = true) : P n := by
  unfold tryD at h
  simp only [Bool.and_eq_true] at h
  exact tryE_sound h.2

theorem tryZ_sound {n k w z : ℕ} (h : tryZ n k w z = true) : P n := by
  unfold tryZ at h
  exact tryD_sound h

theorem searchW3_sound {n k w S1 q : ℕ} (h : searchW3 n k w S1 q = true) : P n := by
  unfold searchW3 at h
  obtain ⟨j, hj⟩ := anyR_sound _ _ _ h
  exact tryZ_sound hj

theorem searchW2_sound {n k w S1 R1 : ℕ} (h : searchW2 n k w S1 R1 = true) : P n := by
  unfold searchW2 at h
  simp only [Bool.and_eq_true] at h
  exact searchW3_sound h.2

theorem searchW_sound {n k w : ℕ} (h : searchW n k w = true) : P n := by
  unfold searchW at h
  exact searchW2_sound h

theorem searchK2_sound {n k T : ℕ} (h : searchK2 n k T = true) : P n := by
  unfold searchK2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨j, hj⟩ := anyR_sound _ _ _ h.2
  exact searchW_sound hj

theorem searchK_sound {n k : ℕ} (h : searchK n k = true) : P n := by
  unfold searchK at h
  exact searchK2_sound h

theorem search_sound {n : ℕ} (h : search n = true) : P n := by
  unfold search at h
  obtain ⟨j, hj⟩ := anyR_sound _ _ _ h
  exact searchK_sound hj

theorem scale {m : ℕ} (h : P m) : P (4 * m) := by
  obtain ⟨x, y, z, w, k, h1, h2⟩ := h
  refine ⟨4 * x, 4 * y, 4 * z, 4 * w, k + 1, ?_, ?_⟩
  · rw [show 2 * (4 * m) ^ 2 = 16 * (2 * m ^ 2) by ring, h1]; ring
  · rw [pow_succ, ← h2]; ring

theorem searchN_sound {n : ℕ} (h : searchN n = true) : P n := by
  unfold searchN at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h4, hs⟩ | hs
  · have h4' := Nat.eq_of_beq_eq_true h4
    have := scale (search_sound hs)
    have e : 4 * (n / 4) = n := by omega
    rw [e] at this
    exact this
  · exact search_sound hs

end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c0 : allR searchN 10 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c1 : allR searchN 10 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c2 : allR searchN 10 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c3 : allR searchN 10 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c4 : allR searchN 10 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c5 : allR searchN 10 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c6 : allR searchN 10 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c7 : allR searchN 10 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c8 : allR searchN 10 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c9 : allR searchN 10 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c10 : allR searchN 10 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c11 : allR searchN 10 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c12 : allR searchN 10 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c13 : allR searchN 10 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c14 : allR searchN 10 142 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c15 : allR searchN 10 152 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c16 : allR searchN 10 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c17 : allR searchN 10 172 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c18 : allR searchN 10 182 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c19 : allR searchN 10 192 = true := by decide +kernel

end OMA.A301891B

theorem OMA.solution : OMA.R_oeis_a301891_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a301891_R1_H1_R1.H2
  intro n hn h200 h1
  have h2 : 2 ≤ n := by omega
  have hs : OMA.A301891B.searchN n = true := by
    by_cases a0 : n < 12
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c0 n (by omega) (by omega)
    by_cases a1 : n < 22
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c1 n (by omega) (by omega)
    by_cases a2 : n < 32
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c2 n (by omega) (by omega)
    by_cases a3 : n < 42
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c3 n (by omega) (by omega)
    by_cases a4 : n < 52
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c4 n (by omega) (by omega)
    by_cases a5 : n < 62
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c5 n (by omega) (by omega)
    by_cases a6 : n < 72
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c6 n (by omega) (by omega)
    by_cases a7 : n < 82
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c7 n (by omega) (by omega)
    by_cases a8 : n < 92
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c8 n (by omega) (by omega)
    by_cases a9 : n < 102
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c9 n (by omega) (by omega)
    by_cases a10 : n < 112
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c10 n (by omega) (by omega)
    by_cases a11 : n < 122
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c11 n (by omega) (by omega)
    by_cases a12 : n < 132
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c12 n (by omega) (by omega)
    by_cases a13 : n < 142
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c13 n (by omega) (by omega)
    by_cases a14 : n < 152
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c14 n (by omega) (by omega)
    by_cases a15 : n < 162
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c15 n (by omega) (by omega)
    by_cases a16 : n < 172
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c16 n (by omega) (by omega)
    by_cases a17 : n < 182
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c17 n (by omega) (by omega)
    by_cases a18 : n < 192
    · exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c18 n (by omega) (by omega)
    exact OMA.A301891B.allR_sound _ _ _ OMA.A301891B.c19 n (by omega) (by omega)
  exact OMA.A301891B.searchN_sound hs
