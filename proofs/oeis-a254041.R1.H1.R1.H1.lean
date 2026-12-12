import OMAReductions.R_oeis_a254041_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a254041_R1_H1_R1.H1 := by
  intro n _ hn _
  subst hn
  refine ⟨5, 5, ?_, ?_, by norm_num⟩ <;>
    (unfold OMA.S_oeis_a254041.IsA136207; exact ⟨by norm_num, Or.inr (by norm_num)⟩)
