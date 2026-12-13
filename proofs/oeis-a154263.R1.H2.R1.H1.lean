import OMAReductions.R_oeis_a154263_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a154263_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  unfold OMA.S_oeis_a154263.a
  refine (Set.ncard_pos ?hf).2 ⟨(2999, 2, 2), ?hm⟩
  case hm =>
    simp only [Set.mem_setOf_eq]
    refine ⟨by norm_num, by decide, by norm_num, by norm_num, by decide, Or.inl (by decide)⟩
  case hf =>
    apply ((Set.finite_Iio 3002).prod ((Set.finite_Iio 20).prod (Set.finite_Iio 20))).subset
    intro x hx
    obtain ⟨p, s, t⟩ := x
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨-, -, -, -, h, -⟩ := hx
    simp only [Set.mem_prod, Set.mem_Iio]
    have h20 : Nat.fib 20 = 6765 := by decide
    refine ⟨by omega, ?_, ?_⟩
    · by_contra hs
      push_neg at hs
      have := Nat.fib_mono hs
      omega
    · by_contra hs
      push_neg at hs
      have := Nat.fib_mono hs
      have h3 := Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) (Nat.fib t)
      omega
