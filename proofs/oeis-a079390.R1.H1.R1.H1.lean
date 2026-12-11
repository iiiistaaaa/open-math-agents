import OMAReductions.R_oeis_a079390_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a079390_R1_H1_R1.H1 := by
  intro n hn hpq m hm1 hmn
  obtain ⟨hp, hq⟩ := hpq
  have hn2 : n % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have an : OMA.S_oeis_a079390.a n = n * 2 * (n + 2) := by
    show n.minFac * (n + 1).minFac * (n + 2).minFac = _
    rw [hp.minFac_eq, hq.minFac_eq, (Nat.minFac_eq_two_iff _).mpr (by omega)]
  rw [an]
  show m.minFac * (m + 1).minFac * (m + 2).minFac < n * 2 * (n + 2)
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have h1 : m.minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
    have h3 : (m + 2).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
    have h2 := Nat.minFac_le (show 0 < m + 1 by omega)
    have key : m.minFac * (m + 1).minFac * (m + 2).minFac ≤ 2 * (m + 1) * 2 := by
      rw [h1, h3]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) le_rfl
    have : 2 * (m + 1) * 2 < n * 2 * (n + 2) := by nlinarith
    exact lt_of_le_of_lt key this
  · have h1 := Nat.minFac_le (show 0 < m by omega)
    have h2 : (m + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
    have h3 := Nat.minFac_le (show 0 < m + 2 by omega)
    have key : m.minFac * (m + 1).minFac * (m + 2).minFac ≤ m * 2 * (m + 2) := by
      rw [h2]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
    have : m * 2 * (m + 2) < n * 2 * (n + 2) := by
      nlinarith [Nat.mul_le_mul hmn.le hmn.le]
    exact lt_of_le_of_lt key this
