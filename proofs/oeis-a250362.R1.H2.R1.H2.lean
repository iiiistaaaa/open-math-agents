import OMAReductions.R_oeis_a250362_R1_H2_R1

namespace OMA.Aux250362
open OMA.S_oeis_a250362

lemma card_const (n : ℕ) : Nat.card {w : ArrayChoice n // constantArray w} = n - 2 := by
  have e : {w : ArrayChoice n // constantArray w} ≃ Fin (n - 2) :=
  { toFun := fun w => ⟨(w.1 0).val - 3, by
        have h3 : (w.1 3).val + 3 = (w.1 0).val := w.2 3
        have := (w.1 0).isLt
        omega⟩
    invFun := fun k => ⟨fun i => ⟨k.val + 3 - i.val, by have := k.isLt; omega⟩, by
        intro i
        show k.val + 3 - i.val + i.val = k.val + 3 - 0
        have := i.isLt
        omega⟩
    left_inv := by
      intro w
      apply Subtype.ext
      funext i
      apply Fin.ext
      show (w.1 0).val - 3 + 3 - i.val = (w.1 i).val
      have h := w.2 i
      have h3 : (w.1 3).val + 3 = (w.1 0).val := w.2 3
      omega
    right_inv := by
      intro k
      apply Fin.ext
      show k.val + 3 - 0 - 3 = k.val
      omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma key (n : ℕ) (hn : n ≠ 0) : a n + (n - 2) = (n + 1) ^ 4 := by
  classical
  have hs := Nat.card_congr (Equiv.sumCompl (@constantArray n))
  rw [Nat.card_sum] at hs
  have hc : Nat.card (ArrayChoice n) = (n + 1) ^ 4 := by
    simp [ArrayChoice, Nat.card_eq_fintype_card]
  have hk := card_const n
  unfold a
  rw [if_neg hn, ← hc]
  omega

lemma ha (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - ((n : ℤ) - 2) := by
  have h := key n (by omega)
  have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h3
  linarith

end OMA.Aux250362

theorem OMA.solution : OMA.R_oeis_a250362_R1_H2_R1.H2 := by
  intro n h6 _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
    show m + 7 - 5 = m + 2 by omega]
  rw [OMA.Aux250362.ha (m + 7) (by omega), OMA.Aux250362.ha (m + 6) (by omega),
    OMA.Aux250362.ha (m + 5) (by omega), OMA.Aux250362.ha (m + 4) (by omega),
    OMA.Aux250362.ha (m + 3) (by omega), OMA.Aux250362.ha (m + 2) (by omega)]
  push_cast
  ring
