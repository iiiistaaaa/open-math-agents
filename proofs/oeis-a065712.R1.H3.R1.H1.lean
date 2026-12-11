import OMAReductions.R_oeis_a065712_R1_H3_R1

namespace OMA.Aux065712

def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => if n = 0 then 0 else cnt f (n / 10) + (if n % 10 = 1 then 1 else 0)

theorem cnt_eq : ∀ f n, n < f → (Nat.digits 10 n).count 1 = cnt f n
  | 0, n, h => absurd h (Nat.not_lt_zero _)
  | f+1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cnt]
    · rw [Nat.digits_def' (by norm_num) hn, List.count_cons, cnt_eq f (n / 10) (by omega)]
      simp [cnt, hn.ne']

end OMA.Aux065712

theorem OMA.solution : OMA.R_oeis_a065712_R1_H3_R1.H1 := by
  intro x hx
  have h : OMA.S_oeis_a065712.I.length = 12 := rfl
  rw [h] at hx
  interval_cases x <;>
  · unfold OMA.S_oeis_a065712.a
    rw [OMA.Aux065712.cnt_eq _ _ (Nat.lt_succ_self _)]
    decide +kernel
