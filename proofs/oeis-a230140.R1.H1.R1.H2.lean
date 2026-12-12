import OMAReductions.R_oeis_a230140_R1_H1_R1

namespace OMA.Aux230140
open OMA.S_oeis_a230140

def L : List ℕ := [1,2,3,5,10,12,17,23,25,30,33,38,47,52,72,100,103,107,135,137,143,192]

theorem hL : ∀ v ∈ L, InA230138 (6*v-1) := by
  intro v hv
  simp only [L, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [InA230138]

theorem hC : ∀ n, n ≤ 200 → 3 < n → ∃ x ∈ L, ∃ y ∈ L, 0 < x ∧ x ≤ y ∧ y ≤ n - x - y ∧ x + y < n ∧ n - x - y ∈ L := by
  decide +kernel

end OMA.Aux230140

theorem OMA.solution : OMA.R_oeis_a230140_R1_H1_R1.H2 := by
  intro n h200 h2 h3
  have h4 : 3 < n := by omega
  obtain ⟨x, hx, y, hy, hx0, hxy, hyz, hlt, hz⟩ := OMA.Aux230140.hC n h200 h4
  refine ⟨x, y, n - x - y, hx0, hxy, hyz, by omega, OMA.Aux230140.hL x hx, OMA.Aux230140.hL y hy, OMA.Aux230140.hL _ hz⟩
