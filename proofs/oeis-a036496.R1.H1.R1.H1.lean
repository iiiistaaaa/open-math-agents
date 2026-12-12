import OMAReductions.R_oeis_a036496_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a036496_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨{((0:ℤ), (0:ℤ))}, rfl, ?_, ?_⟩
  · rw [Finset.coe_singleton]
    first
    | exact SimpleGraph.induce_singleton_connected _ _
    | (haveI : Nonempty ({((0:ℤ), (0:ℤ))} : Set (ℤ × ℤ)) := ⟨⟨_, rfl⟩⟩
       refine ⟨fun u v => ?_⟩
       have huv : u = v := Subsingleton.elim u v
       subst huv
       exact SimpleGraph.Reachable.refl _)
  · first
    | decide +kernel
    | rfl
    | simp [OMA.S_oeis_a036496.perimeter, OMA.S_oeis_a036496.a, OMA.S_oeis_a036496.spiral, OMA.S_oeis_a036496.hexDirs]
    | (simp [OMA.S_oeis_a036496.perimeter, OMA.S_oeis_a036496.a, OMA.S_oeis_a036496.spiral, OMA.S_oeis_a036496.hexDirs]; decide)
