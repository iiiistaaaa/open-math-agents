import OMAReductions.R_oeis_a079390_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a079390_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a079390_R1_H1_R1.H2
  intro n hn h
  by_contra hodd
  have he : 2 ∣ n := by omega
  have he2 : 2 ∣ n + 2 := by omega
  have h1 := h (n - 1) (by omega) (by omega)
  unfold OMA.S_oeis_a079390.a at h1
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h1
  have h2a : n.minFac = 2 :=
    le_antisymm (Nat.minFac_le_of_dvd le_rfl he) (Nat.minFac_prime (by omega)).two_le
  have h2b : (n + 2).minFac = 2 :=
    le_antisymm (Nat.minFac_le_of_dvd le_rfl he2) (Nat.minFac_prime (by omega)).two_le
  rw [h2a, h2b] at h1
  have hq2 : 2 ≤ (n - 1).minFac := (Nat.minFac_prime (by omega)).two_le
  have hq3 : (n - 1).minFac ≠ 2 := by
    intro hq
    have hd := Nat.minFac_dvd (n - 1)
    rw [hq] at hd
    omega
  have hq : 3 ≤ (n - 1).minFac := by omega
  have hp := Nat.minFac_pos (n + 1)
  nlinarith
