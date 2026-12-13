import OMAReductions.R_oeis_a395338_R1

theorem OMA.solution : OMA.R_oeis_a395338_R1.H2 := by
  intro b k hb hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, x = b ^ (m + 1) := ⟨_, rfl⟩
  rw [← hx]
  have hbx : b ≤ x := by
    rw [hx]
    exact Nat.le_self_pow (by omega) b
  have hx3 : 3 ≤ x := le_trans hb hbx
  have hsq : x ^ 2 = b ^ (2 * (m + 1)) := by
    rw [hx]
    ring
  have hn : (x - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
  rw [Nat.digits_len b _ (by omega) hn]
  have hlow : b ^ (2 * m + 1) ≤ (x - 1) ^ 2 := by
    have h1 : b * b ^ (2 * m + 1) = x ^ 2 := by
      rw [hsq]
      ring
    have h2 : x ^ 2 ≤ 3 * (x - 1) ^ 2 := by
      obtain ⟨y, hy⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
      rw [hy, show y + 3 - 1 = y + 2 by omega]
      nlinarith
    have h3 : 3 * (x - 1) ^ 2 ≤ b * (x - 1) ^ 2 := Nat.mul_le_mul_right _ hb
    have h4 : b * b ^ (2 * m + 1) ≤ b * (x - 1) ^ 2 := by omega
    exact le_of_mul_le_mul_left h4 (by omega)
  have hup : (x - 1) ^ 2 < b ^ (2 * m + 1 + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ← hsq]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hlog := (Nat.log_eq_iff (Or.inl (by omega : 2 * m + 1 ≠ 0))).mpr ⟨hlow, hup⟩
  omega
