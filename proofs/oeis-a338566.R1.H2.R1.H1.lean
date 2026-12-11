import OMAReductions.R_oeis_a338566_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a338566_R1_H2_R1.H1 := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
