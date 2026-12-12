import OMAReductions.R_oeis_a402036_R1_H1_R1

open OMA.S_oeis_a402036 in
theorem OMA.a402036_R1_H1_R1_H2_aux : ∀ n < 201, chowla^[40 + 12] n = chowla^[40] n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a402036_R1_H1_R1.H2 := by
  intro n _ h200 _
  exact ⟨40, 12, by norm_num, OMA.a402036_R1_H1_R1_H2_aux n (by omega)⟩
