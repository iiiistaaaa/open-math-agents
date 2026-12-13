import OMAReductions.R_oeis_a266787_R1_H1_R1

namespace OMA.Aux266787
open OMA.S_oeis_a266787

def Ev (x : ℤ) : Bool := decide ((0 ≤ x ∧ x ≤ 3) ∨ x = 5)
def Od (x : ℤ) : Bool := decide (¬(x = -1 ∨ (1 ≤ x ∧ x ≤ 3)))

theorem stepE (x : ℤ) : rule (Ev (x-1)) (Ev x) (Ev (x+1)) = Od x := by
  rcases (show (x ≤ -3 ∨ 7 ≤ x) ∨ (-3 < x ∧ x < 7) by omega) with h | ⟨h1, h2⟩
  · have e1 : Ev (x-1) = false := by unfold Ev; exact decide_eq_false (by omega)
    have e2 : Ev x = false := by unfold Ev; exact decide_eq_false (by omega)
    have e3 : Ev (x+1) = false := by unfold Ev; exact decide_eq_false (by omega)
    have e4 : Od x = true := by unfold Od; exact decide_eq_true (by omega)
    rw [e1, e2, e3, e4]; decide
  · interval_cases x <;> decide +kernel

theorem stepO (x : ℤ) : rule (Od (x-1)) (Od x) (Od (x+1)) = Ev (x+1) := by
  rcases (show (x ≤ -3 ∨ 7 ≤ x) ∨ (-3 < x ∧ x < 7) by omega) with h | ⟨h1, h2⟩
  · have e1 : Od (x-1) = true := by unfold Od; exact decide_eq_true (by omega)
    have e2 : Od x = true := by unfold Od; exact decide_eq_true (by omega)
    have e3 : Od (x+1) = true := by unfold Od; exact decide_eq_true (by omega)
    have e4 : Ev (x+1) = false := by unfold Ev; exact decide_eq_false (by omega)
    rw [e1, e2, e3, e4]; decide
  · interval_cases x <;> decide +kernel

theorem bg (t : ℕ) : ∀ i : ℤ, (i < -(t:ℤ) ∨ (t:ℤ) < i) → state t i = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro i hi
    show decide (i = 0) = decide (0 % 2 = 1)
    have : i ≠ 0 := by omega
    simp [this]
  | succ t ih =>
    intro i hi
    show rule (state t (i-1)) (state t i) (state t (i+1)) = decide ((t+1) % 2 = 1)
    rw [ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [h, show (t+1) % 2 = 1 by omega]; decide
    · rw [h, show (t+1) % 2 = 0 by omega]; decide

theorem base6 (i : ℤ) : state 6 i = Ev (i + 3) := by
  rcases (show (i < -6 ∨ 6 < i) ∨ (-6 ≤ i ∧ i ≤ 6) by omega) with h | ⟨h1, h2⟩
  · rw [bg 6 i (by omega)]
    have hE : Ev (i + 3) = false := by unfold Ev; exact decide_eq_false (by omega)
    rw [hE]; decide
  · interval_cases i <;> decide +kernel

theorem oddStep (m : ℕ) (hE : ∀ i : ℤ, state (2*m) i = Ev (i + (m:ℤ))) :
    ∀ i : ℤ, state (2*m+1) i = Od (i + (m:ℤ)) := by
  intro i
  show rule (state (2*m) (i-1)) (state (2*m) i) (state (2*m) (i+1)) = _
  simp only [hE]
  rw [show i - 1 + (m:ℤ) = i + m - 1 by ring, show i + 1 + (m:ℤ) = i + m + 1 by ring]
  exact stepE (i + m)

theorem evenStep (m : ℕ) (hO : ∀ i : ℤ, state (2*m+1) i = Od (i + (m:ℤ))) :
    ∀ i : ℤ, state (2*m+2) i = Ev (i + (m:ℤ) + 1) := by
  intro i
  show rule (state (2*m+1) (i-1)) (state (2*m+1) i) (state (2*m+1) (i+1)) = _
  simp only [hO]
  rw [show i - 1 + (m:ℤ) = i + m - 1 by ring, show i + 1 + (m:ℤ) = i + m + 1 by ring]
  exact stepO (i + m)

theorem stE : ∀ m : ℕ, 3 ≤ m → ∀ i : ℤ, state (2*m) i = Ev (i + (m:ℤ)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro i
    show state 6 i = Ev (i + ((3:ℕ):ℤ))
    rw [base6]
    simp
  | succ m hm ih =>
    intro i
    have h := evenStep m (oddStep m ih) i
    rw [show 2*(m+1) = 2*m+2 by ring, h]
    congr 1
    omega

theorem stO (m : ℕ) (hm : 3 ≤ m) : ∀ i : ℤ, state (2*m+1) i = Od (i + (m:ℤ)) :=
  oddStep m (stE m hm)

theorem a_eq (n : ℕ) (S : Finset ℕ)
    (hS : ∀ k : ℕ, (k < 2*n+1 ∧ state n ((k:ℤ) - n) = true) ↔ k ∈ S) :
    a n = ∑ k ∈ S, 10^(2*n-k) := by
  unfold a
  have hS' : S = (Finset.range (2*n+1)).filter (fun k : ℕ => state n ((k:ℤ) - n) = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact (hS k).symm
  rw [hS', Finset.sum_filter]

theorem a_add (n : ℕ) (Z : Finset ℕ)
    (hZ : ∀ k : ℕ, (k < 2*n+1 ∧ ¬ state n ((k:ℤ) - n) = true) ↔ k ∈ Z) :
    a n + ∑ k ∈ Z, 10^(2*n-k) = ∑ k ∈ Finset.range (2*n+1), 10^(2*n-k) := by
  unfold a
  have hZ' : Z = (Finset.range (2*n+1)).filter (fun k : ℕ => ¬ state n ((k:ℤ) - n) = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact (hZ k).symm
  rw [hZ', Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : state n ((k:ℤ) - n) = true <;> simp [h]

theorem refl_sum (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), (10:ℕ)^(N-k) = ∑ k ∈ Finset.range (N+1), (10:ℕ)^k := by
  have := Finset.sum_range_reflect (fun k => (10:ℕ)^k) (N+1)
  simpa using this

theorem rep (N : ℕ) : 9 * (∑ k ∈ Finset.range N, (10:ℕ)^k) + 1 = 10^N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, pow_succ, ← ih]; ring

theorem a_even (j : ℕ) : a (2*j+6) = 1111010000 * 10^(3*j) := by
  have hst : ∀ i : ℤ, state (2*j+6) i = Ev (i + ((j+3 : ℕ) : ℤ)) := by
    intro i
    have := stE (j+3) (by omega) i
    rwa [show 2*(j+3) = 2*j+6 by ring] at this
  have hA := a_eq (2*j+6) {j+3, j+4, j+5, j+6, j+8} (by
    intro k
    rw [hst]
    simp only [Ev, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega)
  rw [hA]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [show 2*(2*j+6)-(j+3) = 3*j+9 by omega, show 2*(2*j+6)-(j+4) = 3*j+8 by omega,
      show 2*(2*j+6)-(j+5) = 3*j+7 by omega, show 2*(2*j+6)-(j+6) = 3*j+6 by omega,
      show 2*(2*j+6)-(j+8) = 3*j+4 by omega]
    ring
  all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

theorem a_odd (j : ℕ) : 9 * a (2*j+7) + 9 * (101110000000 * 10^(3*j)) + 1 = 10^(4*j+15) := by
  have hst : ∀ i : ℤ, state (2*j+7) i = Od (i + ((j+3 : ℕ) : ℤ)) := by
    intro i
    have := stO (j+3) (by omega) i
    rwa [show 2*(j+3)+1 = 2*j+7 by ring] at this
  have hA := a_add (2*j+7) {j+3, j+5, j+6, j+7} (by
    intro k
    rw [hst]
    simp only [Od, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> omega)
  rw [refl_sum, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hA
  · rw [show 2*(2*j+7)-(j+3) = 3*j+11 by omega, show 2*(2*j+7)-(j+5) = 3*j+9 by omega,
      show 2*(2*j+7)-(j+6) = 3*j+8 by omega, show 2*(2*j+7)-(j+7) = 3*j+7 by omega] at hA
    have h2 := rep (2*(2*j+7)+1)
    rw [← hA, show 2*(2*j+7)+1 = 4*j+15 by ring] at h2
    rw [← h2]
    ring
  all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

theorem hz (j : ℕ) :
    (9:ℤ) * (a (2*j+7) : ℤ) = 10^(4*j+15) - 1 - 9 * (101110000000 * 10^(3*j)) := by
  have h := a_odd j
  have h' : (9:ℤ) * (a (2*j+7) : ℤ) + 9 * (101110000000 * 10^(3*j)) + 1 = 10^(4*j+15) := by
    exact_mod_cast h
  linear_combination h'

theorem final : OMA.R_oeis_a266787_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a266787_R1_H1_R1.H2
  intro n h10 h11
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+12 ∨ n = 2*k+13 := ⟨(n-12)/2, by omega⟩
  · rw [show 2*k+12-2 = 2*k+10 by omega, show 2*k+12-4 = 2*k+8 by omega,
      show 2*k+12-6 = 2*k+6 by omega]
    have h0 := a_even k
    have h1 := a_even (k+1)
    have h2 := a_even (k+2)
    have h3 := a_even (k+3)
    rw [show 2*(k+1)+6 = 2*k+8 by ring] at h1
    rw [show 2*(k+2)+6 = 2*k+10 by ring] at h2
    rw [show 2*(k+3)+6 = 2*k+12 by ring] at h3
    rw [h0, h1, h2, h3]
    push_cast
    ring
  · rw [show 2*k+13-2 = 2*k+11 by omega, show 2*k+13-4 = 2*k+9 by omega,
      show 2*k+13-6 = 2*k+7 by omega]
    have h0 := hz k
    have h1 := hz (k+1)
    have h2 := hz (k+2)
    have h3 := hz (k+3)
    rw [show 2*(k+1)+7 = 2*k+9 by ring] at h1
    rw [show 2*(k+2)+7 = 2*k+11 by ring] at h2
    rw [show 2*(k+3)+7 = 2*k+13 by ring] at h3
    have key : (9:ℤ) * ((a (2*k+13) : ℤ) - (11001 * (a (2*k+11) : ℤ) - 10011000 * (a (2*k+9) : ℤ) + 10000000 * (a (2*k+7) : ℤ))) = 0 := by
      linear_combination h3 - 11001 * h2 + 10011000 * h1 - 10000000 * h0
    linarith

end OMA.Aux266787

theorem OMA.solution : OMA.R_oeis_a266787_R1_H1_R1.H2 := by
  exact OMA.Aux266787.final
