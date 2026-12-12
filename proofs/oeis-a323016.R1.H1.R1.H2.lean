import OMAReductions.R_oeis_a323016_R1_H1_R1

namespace OMA.A323016Aux

def P : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def ok (n : ℕ) : Bool :=
  P.any fun p => P.any fun q => P.any fun r => P.any fun s =>
    p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 == 24 * n + 4

theorem hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := by
  intro p hp
  simp [P] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem okAll : ∀ n, n < 201 → 5 ≤ n → ok n = true := by
  decide +kernel

end OMA.A323016Aux

theorem OMA.solution : OMA.R_oeis_a323016_R1_H1_R1.H2 := by
  intro n h200 h4 hne
  have h5 : 5 ≤ n := by omega
  have hok := OMA.A323016Aux.okAll n (by omega) h5
  simp only [OMA.A323016Aux.ok, List.any_eq_true, beq_iff_eq] at hok
  obtain ⟨p, hp, q, hq, r, hr, s, hs, h⟩ := hok
  exact ⟨p, q, r, s, (OMA.A323016Aux.hP p hp).1, (OMA.A323016Aux.hP q hq).1,
    (OMA.A323016Aux.hP r hr).1, (OMA.A323016Aux.hP s hs).1, (OMA.A323016Aux.hP p hp).2,
    (OMA.A323016Aux.hP q hq).2, (OMA.A323016Aux.hP r hr).2, (OMA.A323016Aux.hP s hs).2, h.symm⟩
