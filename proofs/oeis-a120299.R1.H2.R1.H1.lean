import OMAReductions.R_oeis_a120299_R1_H2_R1

theorem OMA.gpf_eq_of (m p : ℕ) (hm : m ≠ 0) (hp : p.Prime) (hd : p ∣ m)
    (h : ∀ q, q.Prime → q ∣ m → q ≤ p) : OMA.S_oeis_a120299.gpf m = p := by
  unfold OMA.S_oeis_a120299.gpf
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hd, hm⟩)

theorem OMA.gpf_b21 : OMA.S_oeis_a120299.gpf (2^14*3^9*5^4*7^2*18858053) = 18858053 := by
  have hp : Nat.Prime 18858053 := by norm_num
  apply OMA.gpf_eq_of _ _ (by norm_num) hp (dvd_mul_left _ _)
  intro q hq hd
  rcases hq.dvd_mul.1 hd with h | h
  · rcases hq.dvd_mul.1 h with h | h
    · rcases hq.dvd_mul.1 h with h | h
      · rcases hq.dvd_mul.1 h with h | h
        · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h); omega
        · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h); omega
  · exact Nat.le_of_dvd hp.pos h

theorem OMA.gpf_c21 : OMA.S_oeis_a120299.gpf (3*18858053) = 18858053 := by
  have hp : Nat.Prime 18858053 := by norm_num
  apply OMA.gpf_eq_of _ _ (by norm_num) hp (dvd_mul_left _ _)
  intro q hq hd
  rcases hq.dvd_mul.1 hd with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · exact Nat.le_of_dvd hp.pos h

theorem OMA.solution : OMA.R_oeis_a120299_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hb : OMA.S_oeis_a120299.b 21 = 2^14*3^9*5^4*7^2*18858053 := by
    first
    | decide +kernel
    | rfl
    | norm_num [OMA.S_oeis_a120299.b, Nat.factorial]
  have hc : OMA.S_oeis_a120299.c 21 = 3*18858053 := by
    first
    | decide +kernel
    | rfl
  show OMA.S_oeis_a120299.gpf (OMA.S_oeis_a120299.b 21) = OMA.S_oeis_a120299.gpf (OMA.S_oeis_a120299.c 21)
  rw [hb, hc, OMA.gpf_b21, OMA.gpf_c21]
