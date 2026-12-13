import OMAReductions.R_oeis_a141833_R1_H2_R1

namespace OMA.AuxA141833

open OMA.S_oeis_a141833

theorem aux_ge (f : ℕ) : ∀ a b : ℕ, 1 ≤ b → b < a → b ≤ f → Nat.Coprime a b →
    2 ≤ (quotsAux f a b).foldr max 0 := by
  induction f with
  | zero => intro a b h1 _ h3 _; omega
  | succ f ih =>
    intro a b h1 h2 h3 hc
    have hb : b ≠ 0 := by omega
    rw [quotsAux, if_neg hb, List.foldr_cons]
    by_cases hr : a % b = 0
    · have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      have hg : Nat.gcd a b = b := Nat.gcd_eq_right hdvd
      have hb1 : b = 1 := by
        have : Nat.gcd a b = 1 := hc
        omega
      subst hb1
      rw [Nat.div_one]
      exact le_max_of_le_left (by omega)
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      have hcop : Nat.Coprime b (a % b) := by
        show Nat.gcd b (a % b) = 1
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hc
      have := ih b (a % b) (by omega) hlt (by omega) hcop
      exact le_max_of_le_right this

end OMA.AuxA141833

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R1.H1 := by
  intro n _ h200
  apply le_csInf
  · exact ⟨_, 1, le_refl _, by omega, Nat.coprime_one_left n, rfl⟩
  · rintro v ⟨k, hk1, hkn, hc, rfl⟩
    show 2 ≤ (OMA.S_oeis_a141833.quotsAux k n k).foldr max 0
    exact OMA.AuxA141833.aux_ge k n k hk1 hkn le_rfl hc.symm
