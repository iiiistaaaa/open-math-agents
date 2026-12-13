import OMAReductions.R_oeis_a397621_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a397621_R1_H2_R1.H1 := by
  intro n _ hn m hm
  subst hn
  obtain ⟨Q, hQ0, hdeg, hj⟩ := hm
  have hlog : (1:ℕ).log2 = 0 := by
    have := (Nat.log2_lt (n := 1) (k := 1) one_ne_zero).2 (by norm_num)
    omega
  rw [hlog]
  by_contra hcon
  have hm0 : m = 0 := by
    have : 2^(0+1)-1 = 1 := by norm_num
    omega
  subst hm0
  have hQ : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0), hQ0, map_one]
  have := hj 0 le_rfl (by norm_num)
  rw [hQ] at this
  simp at this
