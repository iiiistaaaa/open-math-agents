import OMAReductions.R_oeis_a339817_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a339817_R1_H1_R1.H2 := by
  intro n y hn hns _ h
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, hpp⟩ := hns
  have h1 : p ∣ Nat.totient n := by
    have := Nat.totient_dvd_of_dvd hpp
    refine dvd_trans ?_ this
    rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p)]
    exact dvd_mul_right _ _
  have h3 : p ∣ n - 1 := by
    rw [← h]
    exact dvd_mul_of_dvd_right h1 y
  have h4 : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have h5 : p ∣ (n - 1) + 1 := by
    rwa [Nat.sub_add_cancel (by omega)]
  have h6 : p ∣ 1 := (Nat.dvd_add_right h3).mp h5
  exact hp.one_lt.ne' (Nat.dvd_one.mp h6)
