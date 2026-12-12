import OMAReductions.R_oeis_a248183_R1_H1_R1

lemma OMA.tail_eq_a248183 (k : ℕ) : OMA.S_oeis_a248183.tail k = 1 / (2*((k:ℚ)+1)*((k:ℚ)+2)) := by
  induction k with
  | zero => norm_num [OMA.S_oeis_a248183.tail]
  | succ k ih =>
    have h : OMA.S_oeis_a248183.tail (k+1) = OMA.S_oeis_a248183.tail k - 1/(((k:ℚ)+1)*(k+2)*(k+3)) := by
      simp only [OMA.S_oeis_a248183.tail, Finset.sum_range_succ]; ring
    rw [h, ih]; push_cast; field_simp; ring

theorem OMA.solution : OMA.R_oeis_a248183_R1_H1_R1.H2 := by
  intro n hn _
  have hs := Nat.lt_succ_sqrt (2*n^2+4)
  have h3 : 3 ≤ Nat.sqrt (2*n^2+4) := Nat.le_sqrt.mpr (by nlinarith)
  set s := Nat.sqrt (2*n^2+4) with hsdef
  have hk : OMA.S_oeis_a248183.proposal n = (s-1)/2 := rfl
  set k := OMA.S_oeis_a248183.proposal n
  have hsk : s + 1 ≤ 2*k+3 := by omega
  have hsq : (s+1)*(s+1) ≤ (2*k+3)*(2*k+3) := Nat.mul_le_mul hsk hsk
  have hk0 : 0 < k := by omega
  have key : n^2 < 2*(k+1)*(k+2) := by
    simp only [Nat.succ_eq_add_one] at hs; nlinarith
  show 0 < k ∧ OMA.S_oeis_a248183.tail k < 1/(n:ℚ)^2
  refine ⟨hk0, ?_⟩
  rw [OMA.tail_eq_a248183]
  have hq : ((n:ℚ))^2 < 2*((k:ℚ)+1)*((k:ℚ)+2) := by exact_mod_cast key
  have hn' : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  exact one_div_lt_one_div_of_lt (pow_pos hn' 2) hq
