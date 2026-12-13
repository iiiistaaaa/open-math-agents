import OMAReductions.R_oeis_a131618_R1_H1_R1

namespace OMA.A131618Aux

def noFour : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, n => if n = 0 then true else (n % 10 != 4 && noFour f (n / 10))

theorem noFour_spec : ∀ f n, noFour f n = true → n < 10 ^ f → ¬ 4 ∈ Nat.digits 10 n
  | 0, n, _, hl => by
    simp at hl
    subst hl
    simp
  | f+1, n, h, hl => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by norm_num) hn]
      have hn0 : n ≠ 0 := by omega
      simp only [noFour] at h
      rw [if_neg hn0] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro hm
      rcases List.mem_cons.1 hm with h1 | h1
      · exact h.1 h1.symm
      · have hl' : n / 10 < 10 ^ f := by
          rw [pow_succ] at hl
          omega
        exact noFour_spec f (n / 10) h.2 hl' h1

end OMA.A131618Aux

theorem OMA.solution : OMA.R_oeis_a131618_R1_H1_R1.H1 := by
  show ¬ 4 ∈ Nat.digits 10 (3 ^ 106)
  exact OMA.A131618Aux.noFour_spec 60 (3 ^ 106) (by decide +kernel) (by decide +kernel)
