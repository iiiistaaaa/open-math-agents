import OMAReductions.R_oeis_a249949_R1_H1_R1

open OMA.S_oeis_a249949 in
theorem OMA.aux_nth_a249949 : Nat.nth IsSingle 0 = 7 := by
  have h7 : IsSingle 7 := by unfold IsSingle; decide +kernel
  have hmem : (7:ℕ) ∈ {q : ℕ | IsSingle q} := h7
  rw [Nat.nth_zero]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf (Set.nonempty_of_mem hmem)
  intro q hq
  have hq' : IsSingle q := hq
  by_contra hlt
  have hlt' : q < 7 := by omega
  have hn : ¬ IsSingle q := by
    unfold IsSingle
    interval_cases q <;> decide +kernel
  exact hn hq'

open OMA.S_oeis_a249949 in
theorem OMA.aux_gens_a249949 : gens 7 = 1 := by
  have hp : parent 7 = 5 := by decide +kernel
  have hd : IsDouble (parent^[1] 7) := by
    rw [Function.iterate_one, hp]; unfold IsDouble; decide +kernel
  have hmem : (1:ℕ) ∈ {d : ℕ | 1 ≤ d ∧ IsDouble (parent^[d] 7)} := ⟨le_rfl, hd⟩
  unfold gens
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf (Set.nonempty_of_mem hmem)
  intro d hd'
  exact hd'.1

theorem OMA.solution : OMA.R_oeis_a249949_R1_H1_R1.H1 := by
  intro k _ hk
  subst hk
  refine ⟨1, le_rfl, ?_⟩
  show OMA.S_oeis_a249949.gens (Nat.nth OMA.S_oeis_a249949.IsSingle (1 - 1)) = 1
  rw [Nat.sub_self, OMA.aux_nth_a249949, OMA.aux_gens_a249949]
