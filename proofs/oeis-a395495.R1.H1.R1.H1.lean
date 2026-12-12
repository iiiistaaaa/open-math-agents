import OMAReductions.R_oeis_a395495_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a395495_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  rw [Set.mem_setOf_eq]
  refine ⟨{((0:ℤ),(0:ℤ))}, ?_, by simp⟩
  unfold OMA.S_oeis_a395495.Universal OMA.S_oeis_a395495.Polyomino
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨((0:ℤ),(0:ℤ)), by simp⟩⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact SimpleGraph.Reachable.refl _
  · intro piece hcard _
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨-p, ?_⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    simp [Prod.ext_iff]
