import OMAReductions.R_mo_435104_R1_H2_R1

open OMA.S_mo_435104 in
theorem OMA.mo435104_entries_odd (n k : ℕ) :
    entries (2*n+1) k = (k:ℚ) * entries n k + entries n (k-1) := by
  have e : 2*n+1 = Nat.bit true n := by
    first
    | rfl
    | simp [Nat.bit_val]
    | (simp [Nat.bit]; ring)
    | (unfold Nat.bit; simp; omega)
  rw [e]
  unfold entries
  rw [Nat.binaryRec_eq]
  all_goals first | rfl | exact Or.inr (fun _ => rfl) | simp

open OMA.S_mo_435104 in
theorem OMA.mo435104_key : ∀ r k : ℕ,
    entries (2^r-1) k = ((Nat.stirlingSecond (r+2) k : ℕ) : ℚ) := by
  intro r
  induction r with
  | zero =>
    intro k
    have h0 : entries 0 k = if k=1 ∨ k=2 then 1 else 0 := by
      unfold entries
      rw [Nat.binaryRec_zero]
    show entries 0 k = ((Nat.stirlingSecond 2 k : ℕ) : ℚ)
    rw [h0]
    match k with
    | 0 => rw [show Nat.stirlingSecond 2 0 = 0 by rfl]; simp
    | 1 => rw [show Nat.stirlingSecond 2 1 = 1 by rfl]; simp
    | 2 => rw [show Nat.stirlingSecond 2 2 = 1 by rfl]; simp
    | k+3 =>
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), if_neg (by omega)]
      simp
  | succ r ih =>
    intro k
    have h1 : 2^(r+1)-1 = 2*(2^r-1)+1 := by
      have : 0 < 2^r := by positivity
      rw [pow_succ]; omega
    rw [h1, OMA.mo435104_entries_odd, ih, ih]
    rcases k with _ | k
    · rw [show r+2 = (r+1)+1 by ring, show r+1+2 = (r+2)+1 by ring]
      simp [Nat.stirlingSecond_succ_zero]
    · rw [show r+1+2 = (r+2)+1 by ring, Nat.stirlingSecond_succ_succ (r+2) k]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

theorem OMA.solution : OMA.R_mo_435104_R1_H2_R1.H2 := by
  intro r k _ _
  exact OMA.mo435104_key r k
