import OMAReductions.R_oeis_a085574_R1_H1_R1

namespace OMA.Aux085574
open OMA.S_oeis_a085574

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, m => if m = 0 then [] else m % 10 :: digs f (m / 10)

theorem digs_eq : ∀ f m, m < 10 ^ f → digs f m = Nat.digits 10 m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this
    simp [digs]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [digs]
    · show (if m = 0 then [] else m % 10 :: digs f (m / 10)) = _
      rw [if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]
      rw [pow_succ] at hm
      rw [ih (m / 10) ((Nat.div_lt_iff_lt_mul (by norm_num)).2 hm)]

def checkM (m : ℕ) : Bool :=
  decide (m + 1 < 1000000000000) && decide ((digs 13 m).reverse ≠ digs 13 m)
    && decide ((digs 13 (m + 1)).reverse ≠ digs 13 (m + 1))

def check (n : ℕ) : Bool := checkM (n * (n + 1) * (n + 2))

def checkRange : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, s => check s && checkRange k (s + 1)

theorem range_ok : ∀ k s, checkRange k s = true → ∀ n, s ≤ n → n < s + k → check n = true := by
  intro k
  induction k with
  | zero =>
    intro s _ n h1 h2
    exact absurd h2 (by omega)
  | succ k ih =>
    intro s h n h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hn : n = s
    · subst hn; exact h.1
    · exact ih (s + 1) h.2 n (by omega) (by omega)

theorem c0 : checkRange 500 109 = true := by decide +kernel
theorem c1 : checkRange 500 609 = true := by decide +kernel
theorem c2 : checkRange 500 1109 = true := by decide +kernel
theorem c3 : checkRange 500 1609 = true := by decide +kernel
theorem c4 : checkRange 500 2109 = true := by decide +kernel
theorem c5 : checkRange 500 2609 = true := by decide +kernel
theorem c6 : checkRange 500 3109 = true := by decide +kernel
theorem c7 : checkRange 500 3609 = true := by decide +kernel
theorem c8 : checkRange 500 4109 = true := by decide +kernel
theorem c9 : checkRange 500 4609 = true := by decide +kernel

theorem check_all (n : ℕ) (h1 : 108 < n) (h2 : n ≤ 5000) : check n = true := by
  by_cases g0 : n < 609
  · exact range_ok 500 109 c0 n (by omega) (by omega)
  by_cases g1 : n < 1109
  · exact range_ok 500 609 c1 n (by omega) (by omega)
  by_cases g2 : n < 1609
  · exact range_ok 500 1109 c2 n (by omega) (by omega)
  by_cases g3 : n < 2109
  · exact range_ok 500 1609 c3 n (by omega) (by omega)
  by_cases g4 : n < 2609
  · exact range_ok 500 2109 c4 n (by omega) (by omega)
  by_cases g5 : n < 3109
  · exact range_ok 500 2609 c5 n (by omega) (by omega)
  by_cases g6 : n < 3609
  · exact range_ok 500 3109 c6 n (by omega) (by omega)
  by_cases g7 : n < 4109
  · exact range_ok 500 3609 c7 n (by omega) (by omega)
  by_cases g8 : n < 4609
  · exact range_ok 500 4109 c8 n (by omega) (by omega)
  exact range_ok 500 4609 c9 n (by omega) (by omega)

theorem p13 : (10000000000000 : ℕ) ≤ 10 ^ 13 := by norm_num

theorem pal9 : IsPalindrome 999999999999 := by
  unfold IsPalindrome
  rw [← digs_eq 13 999999999999 (lt_of_lt_of_le (by norm_num) p13)]
  decide +kernel

theorem core (m : ℕ) (h : checkM m = true) :
    1 < sInf {k : ℕ | IsPalindrome (m + k)} := by
  unfold checkM at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hp0⟩, hp1⟩ := h
  rw [digs_eq 13 m (lt_of_lt_of_le (by omega) p13)] at hp0
  rw [digs_eq 13 (m + 1) (lt_of_lt_of_le (by omega) p13)] at hp1
  have hne : {k : ℕ | IsPalindrome (m + k)}.Nonempty := by
    refine ⟨999999999999 - m, ?_⟩
    show IsPalindrome (m + (999999999999 - m))
    have : m + (999999999999 - m) = 999999999999 := by omega
    rw [this]
    exact pal9
  by_contra hcon
  have hmem : IsPalindrome (m + sInf {k : ℕ | IsPalindrome (m + k)}) := Nat.sInf_mem hne
  rcases (by omega : sInf {k : ℕ | IsPalindrome (m + k)} = 0 ∨
      sInf {k : ℕ | IsPalindrome (m + k)} = 1) with h | h
  · rw [h, Nat.add_zero] at hmem
    exact hp0 hmem
  · rw [h] at hmem
    exact hp1 hmem

theorem key (n : ℕ) (h1 : 108 < n) (h2 : n ≤ 5000) : 1 < a n :=
  core (n * (n + 1) * (n + 2)) (check_all n h1 h2)

end OMA.Aux085574

theorem OMA.solution : OMA.R_oeis_a085574_R1_H1_R1.H2 := by
  intro n h1 h2 _
  exact OMA.Aux085574.key n h1 h2
