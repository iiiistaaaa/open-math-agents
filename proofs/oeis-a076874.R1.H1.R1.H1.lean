import OMAReductions.R_oeis_a076874_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a076874_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨[((0:ℤ),(0:ℤ)), (0,-1), (-1,-1), (-1,0), (-1,1), (0,1), (1,1), (1,0)], rfl, ?_, ?_, ?_⟩
  · constructor
    · decide +kernel
    · first
      | decide +kernel
      | (simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
         refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · show OMA.S_oeis_a076874.touch ((0:ℤ),(0:ℤ)) ([((0:ℤ),(-1:ℤ)), (-1,-1), (-1,0), (-1,1), (0,1), (1,1), (1,0)].toFinset) = 4
    decide +kernel
  · decide +kernel
