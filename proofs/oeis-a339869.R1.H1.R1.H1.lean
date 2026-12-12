import OMAReductions.R_oeis_a339869_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a339869_R1_H1_R1.H1 := by
  intro n k _ _ h
  subst h
  have h2 : Nat.totient 4 = 2 := by
    first
      | decide
      | (rw [show (4:ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)])
  rw [h2]
  omega
