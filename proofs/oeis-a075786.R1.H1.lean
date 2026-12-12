import OMAReductions.R_oeis_a075786_R1

theorem OMA.solution : OMA.R_oeis_a075786_R1.H1 := by
  intro m p hm hp h3 hdiv hpal
  unfold OMA.S_oeis_a075786.IsPalindrome at hpal
  have hn : m ^ p ≠ 0 := pow_ne_zero _ (by omega)
  have h10 : 10 ∣ m ^ p := dvd_pow hdiv hp.ne_zero
  have hmod : m ^ p % 10 = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd h10
      | omega
      | exact Nat.eq_zero_of_dvd_of_lt h10 (by omega)
  have hd : Nat.digits 10 (m ^ p) = 0 :: Nat.digits 10 (m ^ p / 10) := by
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), hmod]
  have hne : Nat.digits 10 (m ^ p) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast := Nat.getLast_digit_ne_zero 10 hn
  have h1 : (Nat.digits 10 (m ^ p)).getLast? = some 0 := by
    rw [← List.head?_reverse, hpal, hd]
    rfl
  have h2 : (Nat.digits 10 (m ^ p)).getLast? = some ((Nat.digits 10 (m ^ p)).getLast hne) := by
    rw [List.getLast?_eq_getLast] <;> first | rfl | exact hne
  rw [h2] at h1
  exact hlast (Option.some.inj h1)
