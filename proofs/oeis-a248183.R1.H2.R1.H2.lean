import OMAReductions.R_oeis_a248183_R1_H2_R1

namespace OMA.AuxA248183

open OMA.S_oeis_a248183

theorem tail_eq (k : ℕ) : tail k = 1 / (2*((k:ℚ)+1)*((k:ℚ)+2)) := by
  induction k with
  | zero => norm_num [tail]
  | succ k ih =>
    have h : tail (k+1) = tail k - 1/(((k:ℚ)+1)*((k:ℚ)+2)*((k:ℚ)+3)) := by
      unfold tail
      rw [Finset.sum_range_succ]
      ring
    rw [h, ih]
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring

end OMA.AuxA248183

theorem OMA.solution : OMA.R_oeis_a248183_R1_H2_R1.H2 := by
  intro n hn _ m hm
  simp only [Set.mem_setOf_eq] at hm
  obtain ⟨_, hm⟩ := hm
  rw [OMA.AuxA248183.tail_eq] at hm
  have hn0 : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [one_div_lt_one_div (by positivity) (pow_pos hn0 2)] at hm
  have key : n^2 < 2*(m+1)*(m+2) := by exact_mod_cast hm
  unfold OMA.S_oeis_a248183.proposal
  have hs1 := Nat.sqrt_le (2*n^2+4)
  by_contra hc
  have h : 2*m+3 ≤ Nat.sqrt (2*n^2+4) := by omega
  have ha : (2*m+3)*(2*m+3) ≤ 2*n^2+4 := le_trans (Nat.mul_le_mul h h) hs1
  have e1 : (2*m+3)*(2*m+3) = 4*m^2+12*m+9 := by ring
  have e2 : 2*(m+1)*(m+2) = 2*m^2+6*m+4 := by ring
  rw [e1] at ha
  rw [e2] at key
  have hm2 : m^2 % 2 = m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> rw [Nat.pow_mod, h'] <;> norm_num
  have hn4 : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt n (show 4 > 0 by norm_num)
    interval_cases n % 4 <;> simp
  generalize m^2 = M at *
  generalize n^2 = N at *
  omega
