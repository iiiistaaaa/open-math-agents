import OMAReductions.R_oeis_a054979_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a054979_R1_H2_R2_H2_R1.H1 := by
  show ∀ k : ℕ, OMA.S_oeis_a054979.IsEPerfect k → 203 ≤ k.factorization 2 → k = 203 → 3 ∣ k
  intro k _ h2 hk
  exfalso
  have hd : 2 ^ (k.factorization 2) ∣ k := Nat.ordProj_dvd k 2
  have h22 : 2 ∣ 2 ^ (k.factorization 2) := dvd_pow_self 2 (by omega)
  have h2k : 2 ∣ k := h22.trans hd
  rw [hk] at h2k
  first
    | omega
    | exact absurd h2k (by decide)
