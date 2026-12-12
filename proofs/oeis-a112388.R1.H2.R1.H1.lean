import OMAReductions.R_oeis_a112388_R1_H2_R1

namespace OMA.Aux112388

def hasDigit (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, m => m != 0 && (m % 10 == d || hasDigit d k (m / 10))

theorem hasDigit_sound (d : ℕ) : ∀ k m, hasDigit d k m = true → d ∈ Nat.digits 10 m := by
  intro k
  induction k with
  | zero => intro m h; simp [hasDigit] at h
  | succ k ih =>
    intro m h
    simp only [hasDigit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨hm, h⟩ := h
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    rw [Nat.digits_def' (by norm_num) hm']
    rcases h with h | h
    · rw [h]; simp
    · exact List.mem_cons.2 (Or.inr (ih _ h))

end OMA.Aux112388

theorem OMA.solution : OMA.R_oeis_a112388_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  intro d hd
  apply OMA.Aux112388.hasDigit_sound d 3100
  interval_cases d <;> decide +kernel
