import OMAReductions.R_oeis_a266787_R1_H1_R1

namespace OMA.Aux266787
open OMA.S_oeis_a266787

def bg (t : ℕ) : Bool := t % 2 == 1

def look (t : ℕ) (L : List Bool) (i : ℤ) : Bool :=
  if (t : ℤ) < i ∨ i < -(t : ℤ) then bg t else L.getD (i + t).toNat false

def rowL : ℕ → List Bool
  | 0 => [true]
  | t + 1 => (List.range (2 * t + 3)).map fun k =>
      rule (look t (rowL t) ((k : ℤ) - (t + 1) - 1)) (look t (rowL t) ((k : ℤ) - (t + 1)))
        (look t (rowL t) ((k : ℤ) - (t + 1) + 1))

theorem key0 (i : ℤ) : state 0 i = look 0 (rowL 0) i := by
  unfold look
  split_ifs with h
  · have hne : i ≠ 0 := by omega
    show decide (i = 0) = bg 0
    rw [decide_eq_false hne]
    rfl
  · have h0 : i = 0 := by omega
    subst h0
    decide

theorem step (t : ℕ) (h : ∀ i, state t i = look t (rowL t) i)
    (hc : ∀ k : ℕ, k < 2 * t + 5 →
      rule (look t (rowL t) ((k : ℤ) - (t + 2) - 1)) (look t (rowL t) ((k : ℤ) - (t + 2)))
        (look t (rowL t) ((k : ℤ) - (t + 2) + 1)) = look (t + 1) (rowL (t + 1)) ((k : ℤ) - (t + 2)))
    (hb : rule (bg t) (bg t) (bg t) = bg (t + 1)) :
    ∀ i, state (t + 1) i = look (t + 1) (rowL (t + 1)) i := by
  intro i
  show rule (state t (i - 1)) (state t i) (state t (i + 1)) = _
  rw [h, h, h]
  by_cases hi : -((t : ℤ) + 2) ≤ i ∧ i ≤ (t : ℤ) + 2
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = i + (t + 2) := ⟨(i + (t + 2)).toNat, by omega⟩
    have hk2 : k < 2 * t + 5 := by omega
    have hh := hc k hk2
    have e : (k : ℤ) - (t + 2) = i := by omega
    rw [e] at hh
    exact hh
  · have h1 : look t (rowL t) (i - 1) = bg t := by
      unfold look; exact if_pos (by omega)
    have h2 : look t (rowL t) i = bg t := by
      unfold look; exact if_pos (by omega)
    have h3 : look t (rowL t) (i + 1) = bg t := by
      unfold look; exact if_pos (by omega)
    have h4 : look (t + 1) (rowL (t + 1)) i = bg (t + 1) := by
      unfold look; exact if_pos (by omega)
    rw [h1, h2, h3, h4]
    exact hb

theorem hc_all : ∀ t, t < 11 → ∀ k : ℕ, k < 2 * t + 5 →
      rule (look t (rowL t) ((k : ℤ) - (t + 2) - 1)) (look t (rowL t) ((k : ℤ) - (t + 2)))
        (look t (rowL t) ((k : ℤ) - (t + 2) + 1)) = look (t + 1) (rowL (t + 1)) ((k : ℤ) - (t + 2)) := by
  decide +kernel

theorem hb_all : ∀ t, t < 11 → rule (bg t) (bg t) (bg t) = bg (t + 1) := by
  decide +kernel

theorem key : ∀ t, t ≤ 11 → ∀ i, state t i = look t (rowL t) i := by
  intro t
  induction t with
  | zero => intro _; exact key0
  | succ t ih =>
    intro ht
    exact step t (ih (by omega)) (hc_all t (by omega)) (hb_all t (by omega))

theorem e (n : ℕ) (hn : n ≤ 11) :
    a n = ∑ k ∈ Finset.range (2 * n + 1), if look n (rowL n) ((k : ℤ) - n) then 10 ^ (2 * n - k) else 0 := by
  unfold a
  exact Finset.sum_congr rfl (fun k _ => by rw [key n hn])

end OMA.Aux266787

theorem OMA.solution : OMA.R_oeis_a266787_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a266787_R1_H1_R1.H1
  intro n _ h
  subst h
  show ((OMA.S_oeis_a266787.a 11 : ℕ) : ℤ) = 11001 * (OMA.S_oeis_a266787.a 9 : ℕ) - 10011000 * (OMA.S_oeis_a266787.a 7 : ℕ) + 10000000 * (OMA.S_oeis_a266787.a 5 : ℕ)
  rw [OMA.Aux266787.e 11 (by norm_num), OMA.Aux266787.e 9 (by norm_num), OMA.Aux266787.e 7 (by norm_num), OMA.Aux266787.e 5 (by norm_num)]
  decide +kernel
