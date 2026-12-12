import OMAReductions.R_oeis_a339869_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a339869_R1_H1_R1.H2 := by
  intro n k hn hns _ heq
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, hpp⟩ := hns
  have hpp2 : p ^ 2 ∣ n := by rw [pow_two]; exact hpp
  have h1 : p ∣ Nat.totient n := by
    have ht : Nat.totient (p ^ 2) ∣ Nat.totient n := Nat.totient_dvd_of_dvd hpp2
    have h2 : p ∣ Nat.totient (p ^ 2) := by
      rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
      simp
    exact dvd_trans h2 ht
  have h3 : p ∣ n - 1 := heq ▸ dvd_mul_of_dvd_right h1 k
  have h4 : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have h4' : p ∣ (n - 1) + 1 := by rwa [Nat.sub_add_cancel (by omega)]
  have h5 : p ∣ 1 := (Nat.dvd_add_right h3).mp h4'
  exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
