import OMAReductions.R_oeis_a322743_R1_H2_R1

namespace OMA.Aux322743
open OMA.S_oeis_a322743

def PL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

def tst (p : ℕ) : List ℕ → Bool
  | [] => true
  | q :: L => if p < q*q then true else if p % q = 0 then false else tst p L

theorem tst_of_prime {p : ℕ} (hp : p.Prime) : ∀ L : List ℕ, (∀ q ∈ L, 2 ≤ q) → tst p L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons q L ih =>
    intro hL
    have hq : 2 ≤ q := hL q (by simp)
    rw [tst]
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · have := hp.two_le
        rw [h] at h1
        nlinarith
    · exact ih (fun r hr => hL r (by simp [hr]))

def isP (p : ℕ) : Bool := if p < 2 then false else tst p PL

theorem isP_of_prime {p : ℕ} (hp : p.Prime) : isP p = true := by
  unfold isP
  have := hp.two_le
  rw [if_neg (by omega)]
  exact tst_of_prime hp PL (by decide +kernel)

def cnt (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cnt x i + if isP (x ^^^ 2^i) then 1 else 0

theorem card_le_cnt (x i : ℕ) :
    ((Finset.range i).filter fun j => (x ^^^ 2^j).Prime).card ≤ cnt x i := by
  induction i with
  | zero => simp [cnt]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert, cnt]
    by_cases h : (x ^^^ 2^i).Prime
    · rw [if_pos h, if_pos (isP_of_prime h)]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [if_neg h]; split_ifs <;> omega

def bnd (x : ℕ) : ℕ := if x < 1605 then 7 else if x < 1995 then 8 else if x < 4935 then 9 else 10

def ok (x : ℕ) : Bool := decide (cnt x (x.log2+1) ≤ bnd x)

def chk (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => ok (lo+k) && chk lo k

theorem chk_spec (lo : ℕ) : ∀ k, chk lo k = true → ∀ x, lo ≤ x → x < lo + k → ok x = true := by
  intro k
  induction k with
  | zero => intro _ x h1 h2; omega
  | succ k ih =>
    intro h x h1 h2
    rw [chk, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge x (lo+k) with hx | hx
    · exact ih h.2 x h1 hx
    · have : x = lo + k := by omega
      subst this; exact h.1

set_option maxHeartbeats 0 in
theorem c0 : chk 2 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c1 : chk 502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c2 : chk 1002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c3 : chk 1502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c4 : chk 2002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c5 : chk 2502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c6 : chk 3002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c7 : chk 3502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c8 : chk 4002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c9 : chk 4502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c10 : chk 5002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c11 : chk 5502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c12 : chk 6002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c13 : chk 6502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c14 : chk 7002 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c15 : chk 7502 500 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c16 : chk 8002 293 = true := by decide +kernel

theorem all_ok (x : ℕ) (h1 : 2 ≤ x) (h2 : x < 8295) : ok x = true := by
  by_cases a0 : x < 502
  · exact chk_spec 2 500 c0 x h1 (by omega)
  by_cases a1 : x < 1002
  · exact chk_spec 502 500 c1 x (by omega) (by omega)
  by_cases a2 : x < 1502
  · exact chk_spec 1002 500 c2 x (by omega) (by omega)
  by_cases a3 : x < 2002
  · exact chk_spec 1502 500 c3 x (by omega) (by omega)
  by_cases a4 : x < 2502
  · exact chk_spec 2002 500 c4 x (by omega) (by omega)
  by_cases a5 : x < 3002
  · exact chk_spec 2502 500 c5 x (by omega) (by omega)
  by_cases a6 : x < 3502
  · exact chk_spec 3002 500 c6 x (by omega) (by omega)
  by_cases a7 : x < 4002
  · exact chk_spec 3502 500 c7 x (by omega) (by omega)
  by_cases a8 : x < 4502
  · exact chk_spec 4002 500 c8 x (by omega) (by omega)
  by_cases a9 : x < 5002
  · exact chk_spec 4502 500 c9 x (by omega) (by omega)
  by_cases a10 : x < 5502
  · exact chk_spec 5002 500 c10 x (by omega) (by omega)
  by_cases a11 : x < 6002
  · exact chk_spec 5502 500 c11 x (by omega) (by omega)
  by_cases a12 : x < 6502
  · exact chk_spec 6002 500 c12 x (by omega) (by omega)
  by_cases a13 : x < 7002
  · exact chk_spec 6502 500 c13 x (by omega) (by omega)
  by_cases a14 : x < 7502
  · exact chk_spec 7002 500 c14 x (by omega) (by omega)
  by_cases a15 : x < 8002
  · exact chk_spec 7502 500 c15 x (by omega) (by omega)
  · exact chk_spec 8002 293 c16 x (by omega) (by omega)

end OMA.Aux322743

theorem OMA.solution : OMA.R_oeis_a322743_R1_H2_R1.H1 := by
  intro x hx1 hx2
  have hok := OMA.Aux322743.all_ok x (by omega) hx2
  have hle : OMA.S_oeis_a322743.flipPrimes x ≤ OMA.Aux322743.cnt x (x.log2+1) := by
    unfold OMA.S_oeis_a322743.flipPrimes
    rw [Nat.length_digits _ _ (by decide) (by omega), ← Nat.log2_eq_log_two]
    exact OMA.Aux322743.card_le_cnt x _
  simp only [OMA.Aux322743.ok, decide_eq_true_eq] at hok
  exact le_trans hle hok
