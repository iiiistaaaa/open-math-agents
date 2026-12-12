import OMAReductions.R_oeis_a137675_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a137675_R1_H1_R1.H1 := by
  intro p _ _ _ h
  subst h
  refine ⟨6, 30, 36, 60, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    (unfold OMA.S_oeis_a137675.SymPrime; constructor <;> norm_num)
