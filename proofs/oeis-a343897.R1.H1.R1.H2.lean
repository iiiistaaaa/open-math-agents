import OMAReductions.R_oeis_a343897_R1_H1_R1

namespace OMA.A343897Aux

def bsqrt (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if (lo + hi) / 2 * ((lo + hi) / 2) ≤ m then bsqrt m f ((lo + hi) / 2) hi
    else bsqrt m f lo ((lo + hi) / 2)

def sqChk (m r : ℕ) : Bool := r * r == m

def qr64 (r : ℕ) : Bool :=
  r == 0 || r == 1 || r == 4 || r == 9 || r == 16 || r == 17 || r == 25 || r == 33 ||
    r == 36 || r == 41 || r == 49 || r == 57

def qr63 (r : ℕ) : Bool :=
  r == 0 || r == 1 || r == 4 || r == 7 || r == 9 || r == 16 || r == 18 || r == 22 ||
    r == 25 || r == 28 || r == 36 || r == 37 || r == 43 || r == 46 || r == 49 || r == 58

def qr11 (r : ℕ) : Bool :=
  r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9

def isSq (m : ℕ) : Bool :=
  qr64 (m % 64) && qr63 (m % 63) && qr11 (m % 11) && sqChk m (bsqrt m 21 0 1048576)

theorem isSq_sound (m : ℕ) (h : isSq m = true) : IsSquare m := by
  unfold isSq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  unfold sqChk at h
  exact ⟨_, (beq_iff_eq.mp h).symm⟩

def good (n x y : ℕ) : Bool :=
  decide (0 < x) && decide (0 < y) && decide (2 * x + y < n) &&
    isSq (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * (n - 2 * x - y) ^ 2 + 29 * (n - 2 * x - y) ^ 2 * x ^ 2)

def anyY (n x : ℕ) : ℕ → Bool
  | 0 => false
  | y+1 => good n x (y+1) || anyY n x y

def anyX (n : ℕ) : ℕ → Bool
  | 0 => false
  | x+1 => anyY n (x+1) (n - 2 * (x+1)) || anyX n x

theorem anyY_sound (n x : ℕ) : ∀ k, anyY n x k = true → ∃ y, good n x y = true
  | 0, h => by simp [anyY] at h
  | k+1, h => by
    simp only [anyY, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨_, h⟩
    · exact anyY_sound n x k h

theorem anyX_sound (n : ℕ) : ∀ k, anyX n k = true → ∃ x y, good n x y = true
  | 0, h => by simp [anyX] at h
  | k+1, h => by
    simp only [anyX, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨y, hy⟩ := anyY_sound n (k+1) _ h
      exact ⟨_, _, hy⟩
    · exact anyX_sound n k h

theorem good_sound (n x y : ℕ) (h : good n x y = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
      IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  unfold good at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx, hy⟩, hn⟩, hsq⟩ := h
  exact ⟨x, y, n - 2 * x - y, hx, hy, by omega, by omega, isSq_sound _ hsq⟩

def rng (s : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (s + k + 1 ≤ 3) || anyX (s + k + 1) ((s + k + 1) / 2)) && rng s k

theorem rng_sound (s : ℕ) : ∀ k, rng s k = true → ∀ n, s < n → n ≤ s + k → 3 < n →
    anyX n (n / 2) = true
  | 0, _, n, h1, h2, _ => by omega
  | k+1, h, n, h1, h2, h3 => by
    simp only [rng, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h4, h5⟩ := h
    rcases Nat.lt_or_ge n (s + k + 1) with h6 | h6
    · exact rng_sound s k h5 n h1 (by omega) h3
    · have e : n = s + k + 1 := by omega
      subst e
      rcases h4 with h4 | h4
      · omega
      · exact h4

theorem c0 : rng 0 25 = true := by decide +kernel
theorem c1 : rng 25 25 = true := by decide +kernel
theorem c2 : rng 50 25 = true := by decide +kernel
theorem c3 : rng 75 25 = true := by decide +kernel
theorem c4 : rng 100 25 = true := by decide +kernel
theorem c5 : rng 125 25 = true := by decide +kernel
theorem c6 : rng 150 25 = true := by decide +kernel
theorem c7 : rng 175 25 = true := by decide +kernel
theorem c8 : rng 200 25 = true := by decide +kernel
theorem c9 : rng 225 25 = true := by decide +kernel

theorem key (n : ℕ) (h1 : n ≤ 250) (h2 : 3 < n) : anyX n (n / 2) = true := by
  by_cases a0 : n ≤ 25
  · exact rng_sound 0 25 c0 n (by omega) (by omega) h2
  by_cases a1 : n ≤ 50
  · exact rng_sound 25 25 c1 n (by omega) (by omega) h2
  by_cases a2 : n ≤ 75
  · exact rng_sound 50 25 c2 n (by omega) (by omega) h2
  by_cases a3 : n ≤ 100
  · exact rng_sound 75 25 c3 n (by omega) (by omega) h2
  by_cases a4 : n ≤ 125
  · exact rng_sound 100 25 c4 n (by omega) (by omega) h2
  by_cases a5 : n ≤ 150
  · exact rng_sound 125 25 c5 n (by omega) (by omega) h2
  by_cases a6 : n ≤ 175
  · exact rng_sound 150 25 c6 n (by omega) (by omega) h2
  by_cases a7 : n ≤ 200
  · exact rng_sound 175 25 c7 n (by omega) (by omega) h2
  by_cases a8 : n ≤ 225
  · exact rng_sound 200 25 c8 n (by omega) (by omega) h2
  · exact rng_sound 225 25 c9 n (by omega) (by omega) h2

end OMA.A343897Aux

theorem OMA.solution : OMA.R_oeis_a343897_R1_H1_R1.H2 := by
  intro n h250 h3 _
  obtain ⟨x, y, h⟩ := OMA.A343897Aux.anyX_sound n (n / 2) (OMA.A343897Aux.key n h250 h3)
  exact OMA.A343897Aux.good_sound n x y h
