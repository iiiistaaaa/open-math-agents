import OMAReductions.R_oeis_a399793_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a399793_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hv : (if 13 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then 13 / 2 else 13 / 2 - 1) = 6 := by decide
  rw [hv]
  simp only [Set.mem_setOf_eq]
  refine ⟨{2, 4, 6, 8, 10, 12}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    omega
  · rintro ⟨f, hf, habs⟩
    have h := abs_le.mp habs
    simp [Finset.sum_insert] at h
    have h2 := hf 2 (by simp)
    have h4 := hf 4 (by simp)
    have h6 := hf 6 (by simp)
    have h8 := hf 8 (by simp)
    have h10 := hf 10 (by simp)
    have h12 := hf 12 (by simp)
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;> rcases h6 with h6 | h6 <;>
      rcases h8 with h8 | h8 <;> rcases h10 with h10 | h10 <;> rcases h12 with h12 | h12 <;>
      omega
  · rfl
