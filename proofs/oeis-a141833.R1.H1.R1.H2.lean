import OMAReductions.R_oeis_a141833_R1_H1_R1

namespace OMA.Aux141833H2
open OMA.S_oeis_a141833

def good (n : ℕ) : Bool :=
  (List.range n).any (fun k => decide (1 ≤ k) && decide (Nat.Coprime k n) &&
    decide ((quots n k).foldr max 0 ≤ 5))

theorem good_spec (n : ℕ) (h : good n = true) : zar n ≤ 5 := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hb⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  rw [List.mem_range] at hk
  exact le_trans (Nat.sInf_le ⟨k, h1, hk, h2, rfl⟩) h3

theorem all_good : ∀ n < 201, 2 ≤ n → good n = true := by decide +kernel

end OMA.Aux141833H2

theorem OMA.solution : OMA.R_oeis_a141833_R1_H1_R1.H2 := by
  intro n h2 h200
  exact OMA.Aux141833H2.good_spec n (OMA.Aux141833H2.all_good n (by omega) h2)
