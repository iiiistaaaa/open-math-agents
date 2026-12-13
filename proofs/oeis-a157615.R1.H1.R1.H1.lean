import OMAReductions.R_oeis_a157615_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a157615_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  show OMA.S_oeis_a157615.Covers 1 (OMA.S_oeis_a157615.wf 1)
  have hw : OMA.S_oeis_a157615.wf 1 = 1 := by simp [OMA.S_oeis_a157615.wf]
  rw [hw]
  refine ⟨fun _ => (0, 0), ?_, ?_, ?_, ?_⟩
  · intro i _
    simp
  · intro i hi j hj _
    omega
  · intro i hi
    omega
  · intro i hi
    omega
