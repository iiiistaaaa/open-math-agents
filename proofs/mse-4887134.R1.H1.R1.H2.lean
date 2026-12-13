import OMAReductions.R_mse_4887134_R1_H1_R1

theorem OMA.solution : OMA.R_mse_4887134_R1_H1_R1.H2 := by
  intro k hk hp _
  have hnd : ¬ (3 * 2 ^ k + 1) ∣ 2 := by
    intro hd
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 := Nat.one_le_two_pow (n := k)
    omega
  have hc : Nat.Coprime 2 (3 * 2 ^ k + 1) :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
  have h := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at h
  first
    | (rwa [Nat.add_sub_cancel] at h)
    | simpa using h
