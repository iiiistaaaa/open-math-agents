import OMAReductions.R_oeis_a299439_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a299439_R1_H3_R1.H1 := by
  intro n _ _ hn hl
  subst hn
  have hmem : (112 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a299439.Represents k 445} := by
    show OMA.S_oeis_a299439.Represents 112 445
    refine ⟨@Fin.cons 444 (fun _ => ℕ) 5 (@Fin.cons 443 (fun _ => ℕ) 112 (fun _ => 1)), ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simp
      | succ i =>
        cases i using Fin.cases with
        | zero => simp
        | succ i => simp
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [Fin.cons_succ, Fin.cons_zero, Finset.prod_const_one, Finset.sum_const]
  have := hl.2 hmem
  omega
