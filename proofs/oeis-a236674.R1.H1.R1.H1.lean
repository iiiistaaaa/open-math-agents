import OMAReductions.R_oeis_a236674_R1_H1_R1

namespace OMA.Aux_a236674

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ f n, n < 10 ^ f → digs f n = Nat.digits 10 n
  | 0, n, h => by
    have hn : n = 0 := by simpa using h
    subst hn
    simp [digs]
  | f+1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [digs]
    · have h' : n / 10 < 10 ^ f := by
        rw [pow_succ] at h
        omega
      rw [digs, if_neg hn, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn),
        digs_eq f (n / 10) h']

end OMA.Aux_a236674

theorem OMA.solution : OMA.R_oeis_a236674_R1_H1_R1.H1 := by
  show 4 ∉ Nat.digits 10 (3 ^ 106)
  rw [← OMA.Aux_a236674.digs_eq 60 (3 ^ 106) (by norm_num)]
  decide +kernel
