import OMAReductions.R_oeis_a327977_R1

namespace OMA.R_oeis_a327977_R1

open OMA.S_oeis_a327977

theorem aux_H2 : H2 := by
  intro n hn
  by_cases hsmall : n ≤ 1
  · exfalso
    interval_cases n <;> simp [arithmeticDerivative] at hn
  by_cases hp : n.Prime
  · exfalso
    rw [arithmeticDerivative, hp.primeFactors, Finset.sum_singleton, hp.factorization_self,
      Nat.div_self hp.pos] at hn
    omega
  have hpp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hmem : Nat.minFac n ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have hfpos : 0 < n.factorization (Nat.minFac n) :=
    hpp.factorization_pos_of_dvd (by omega) hdvd
  have h2 : n.factorization (Nat.minFac n) * (n / Nat.minFac n) ≤ arithmeticDerivative n := by
    unfold arithmeticDerivative
    exact Finset.single_le_sum (f := fun q => n.factorization q * (n / q))
      (fun _ _ => Nat.zero_le _) hmem
  have h1 : n / Nat.minFac n ≤ n.factorization (Nat.minFac n) * (n / Nat.minFac n) := by
    nlinarith [Nat.zero_le (n / Nat.minFac n)]
  have hn' : Nat.minFac n * (n / Nat.minFac n) = n := Nat.mul_div_cancel' hdvd
  have hpq : Nat.minFac n ≤ n / Nat.minFac n :=
    (Nat.le_div_iff_mul_le hpp.pos).mpr (by nlinarith [hsq])
  have hqd : n / Nat.minFac n ≤ arithmeticDerivative n := le_trans h1 h2
  nlinarith [hn', hpq, hqd, Nat.zero_le (n / Nat.minFac n), Nat.zero_le (Nat.minFac n)]

end OMA.R_oeis_a327977_R1

theorem OMA.solution : OMA.R_oeis_a327977_R1.H2 := by
  exact OMA.R_oeis_a327977_R1.aux_H2
