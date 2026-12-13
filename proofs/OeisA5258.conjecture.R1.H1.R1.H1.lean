import OMAReductions.R_OeisA5258_conjecture_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hdeg : (OeisA5258.aperyPoly 1).degree = 1 := by
    unfold OeisA5258.aperyPoly
    first
    | (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; compute_degree!)
    | (norm_num [Finset.sum_range_succ, Nat.choose]; compute_degree!)
    | (simp [Finset.sum_range_succ, Nat.choose]; compute_degree!)
    | compute_degree!
  first
  | exact Polynomial.irreducible_of_degree_eq_one hdeg
  | (have hprim : (OeisA5258.aperyPoly 1).IsPrimitive := by
       intro r hr
       rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
       have h0 := hr 0
       unfold OeisA5258.aperyPoly at h0
       simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_monomial] at h0
       exact isUnit_of_dvd_one h0
     exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mpr
       (Polynomial.irreducible_of_degree_eq_one
         (by rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]; exact hdeg)))
