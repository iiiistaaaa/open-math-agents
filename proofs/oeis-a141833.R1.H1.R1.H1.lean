import OMAReductions.R_oeis_a141833_R1_H1_R1

theorem OMA.aux_quots_ge (f : ℕ) : ∀ a b : ℕ, 1 ≤ b → b < a → Nat.Coprime a b → b ≤ f →
    2 ≤ (OMA.S_oeis_a141833.quotsAux f a b).foldr max 0 := by
  induction f with
  | zero => intro a b hb _ _ hf; omega
  | succ f ih =>
    intro a b hb hab hc hf
    have hb0 : b ≠ 0 := by omega
    simp only [OMA.S_oeis_a141833.quotsAux, if_neg hb0, List.foldr_cons]
    by_cases hm : a % b = 0
    · have h1 : b = 1 := by
        have hd : b ∣ a := Nat.dvd_of_mod_eq_zero hm
        have h2 : Nat.gcd a b = b := Nat.gcd_eq_right hd
        have h3 : Nat.gcd a b = 1 := hc
        omega
      subst h1
      apply le_max_of_le_left
      rw [Nat.div_one]
      omega
    · apply le_max_of_le_right
      have hlt := Nat.mod_lt a (show b > 0 by omega)
      apply ih b (a % b) (by omega) hlt
      · show Nat.gcd b (a % b) = 1
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hc
      · omega

theorem OMA.solution : OMA.R_oeis_a141833_R1_H1_R1.H1 := by
  intro n hn _
  unfold OMA.S_oeis_a141833.zar
  apply le_csInf
  · exact ⟨_, 1, le_refl 1, by omega, Nat.coprime_one_left n, rfl⟩
  · rintro v ⟨k, hk1, hkn, hc, rfl⟩
    exact OMA.aux_quots_ge k n k hk1 hkn (Nat.Coprime.symm hc) le_rfl
