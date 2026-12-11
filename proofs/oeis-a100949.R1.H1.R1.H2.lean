import OMAReductions.R_oeis_a100949_R1_H1_R1

namespace OMA.AuxA100949
open OMA.S_oeis_a100949

theorem semi_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) : IsSemiprime (q * r) := by
  unfold IsSemiprime
  rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hq,
    ArithmeticFunction.cardFactors_apply_prime hr]

theorem pos_of (p q r n : ℕ) (h : p + q * r = n) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) : 0 < a n := by
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨p, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  have hqr : 0 < q * r := Nat.mul_pos hq.pos hr.pos
  refine ⟨by omega, hp, ?_⟩
  have e : n - p = q * r := by omega
  rw [e]
  exact semi_mul hq hr

end OMA.AuxA100949

theorem OMA.solution : OMA.R_oeis_a100949_R1_H1_R1.H2 := by
  intro n h50 h11 h10
  interval_cases n
  · exact absurd rfl h11
  · exact OMA.AuxA100949.pos_of 3 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 7 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 5 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 11 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 7 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 13 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 3 3 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 13 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 11 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 17 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 13 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 19 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 3 3 7 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 19 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 17 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 23 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 19 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 23 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 5 5 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 17 2 7 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 23 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 29 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 19 3 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 31 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 11 5 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 31 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 29 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 29 2 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 31 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 37 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 17 5 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 37 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 29 3 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 41 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 37 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 43 2 2 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 23 5 5 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 43 2 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.AuxA100949.pos_of 41 3 3 _ rfl (by norm_num) (by norm_num) (by norm_num)
