import OMAReductions.R_oeis_a212210_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a212210_R1_H1_R1.H1 := by
  intro x y _ _ hx hy
  subst hy
  have h2 : Nat.count Nat.Prime (2 + 1) = 1 := by
    first
      | decide +kernel
      | decide
      | (simp [Nat.count_succ, Nat.prime_two])
      | (rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]; norm_num)
  have key : ¬ (Nat.Prime (x + 1) ∧ Nat.Prime (x + 1 + 1)) := by
    rintro ⟨ha, hb⟩
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := hb.eq_one_or_self_of_dvd 2 ⟨k + 1, by omega⟩
      omega
    · have := ha.eq_one_or_self_of_dvd 2 ⟨k + 1, by omega⟩
      omega
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show x + 2 + 1 = (x + 1) + 1 + 1 by omega, Nat.count_succ, Nat.count_succ]
  split_ifs with ha hb hb <;> first | omega | exact absurd ⟨ha, hb⟩ key
