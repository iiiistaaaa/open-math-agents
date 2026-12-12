import OMAReductions.R_oeis_a060649_R1_H1_R1

open Polynomial in
theorem OMA.a060649_irred : Irreducible (X ^ 2 + C ((3:ℕ) : ℚ)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_add_C]
    first | decide | simp | norm_num
  · intro x hx
    have hx' : eval x (X ^ 2 + C ((3:ℕ) : ℚ)) = 0 := hx
    simp only [eval_add, eval_pow, eval_X, eval_C] at hx'
    have h3 : ((3:ℕ):ℚ) = 3 := by norm_num
    rw [h3] at hx'
    nlinarith [sq_nonneg x]

open NumberField in
theorem OMA.a060649_pid (K : Type*) [Field K] [NumberField K] (r : K) (hr : r ^ 2 + 3 = 0)
    (hgen : Algebra.adjoin ℚ ({r} : Set K) = ⊤) : IsPrincipalIdealRing (𝓞 K) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : K, r = 2 * ζ + 1 :=
    ⟨(r - 1) / 2, by first | ring | (field_simp; ring)⟩
  have hq : ζ ^ 2 + ζ + 1 = 0 := by
    linear_combination hr / 4 - (r + 2 * ζ + 1) / 4 * hζ
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hq
  have h1 : ζ ≠ 1 := by
    intro hh
    rw [hh] at hq
    norm_num at hq
  have hlt : ∀ l : ℕ, 0 < l → l < 3 → ζ ^ l ≠ 1 := by
    intro l hl hl3
    interval_cases l
    · rw [pow_one]; exact h1
    · intro h2
      apply h1
      linear_combination h3 - ζ * h2
  have hprim : IsPrimitiveRoot ζ 3 := IsPrimitiveRoot.mk_of_lt ζ (by norm_num) h3 hlt
  have hadj : Algebra.adjoin ℚ ({ζ} : Set K) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    have hrζ : r = ζ + ζ + 1 := by rw [hζ]; ring
    rw [hrζ]
    have hz : ζ ∈ Algebra.adjoin ℚ ({ζ} : Set K) := Algebra.subset_adjoin (Set.mem_singleton ζ)
    exact add_mem (add_mem hz hz) (one_mem _)
  haveI : IsCyclotomicExtension {3} ℚ K := by
    first
      | (haveI := hprim.adjoin_isCyclotomicExtension ℚ
         exact IsCyclotomicExtension.equiv {3} ℚ _ ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv))
      | (haveI := hprim.adjoin_isCyclotomicExtension ℚ
         exact IsCyclotomicExtension.equiv _ _ _ ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv))
      | (haveI := hprim.adjoin_isCyclotomicExtension ℚ
         exact IsCyclotomicExtension.equiv ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv))
      | (haveI := hprim.adjoin_isCyclotomicExtension (A := ℚ)
         exact IsCyclotomicExtension.equiv _ _ _ ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv))
      | (rw [IsCyclotomicExtension.iff_singleton]
         refine ⟨?_, ?_⟩
         · first | exact ⟨ζ, hprim⟩ | exact fun _ => ⟨ζ, hprim⟩
         · intro x
           have hx : x ∈ (⊤ : Subalgebra ℚ K) := trivial
           rw [← hadj] at hx
           exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr h3) hx)
  first
    | exact IsCyclotomicExtension.Rat.three_pid K
    | exact IsCyclotomicExtension.Rat.three_pid (K := K)

open Polynomial in
theorem OMA.a060649_h3 : OMA.S_oeis_a060649.h 3 = 1 := by
  haveI : Fact (Irreducible (X ^ 2 + C ((3:ℕ) : ℚ))) := ⟨OMA.a060649_irred⟩
  have hr : (AdjoinRoot.root (X ^ 2 + C ((3:ℕ) : ℚ))) ^ 2 + 3 = 0 := by
    have e := AdjoinRoot.eval₂_root (X ^ 2 + C ((3:ℕ) : ℚ))
    simp only [eval₂_add, eval₂_X_pow, eval₂_C] at e
    have e2 : (AdjoinRoot.of (X ^ 2 + C ((3:ℕ) : ℚ))) ((3:ℕ) : ℚ) = 3 := by simp
    rw [e2] at e
    exact e
  have hgen : Algebra.adjoin ℚ ({AdjoinRoot.root (X ^ 2 + C ((3:ℕ) : ℚ))} : Set (AdjoinRoot (X ^ 2 + C ((3:ℕ) : ℚ)))) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have key : NumberField.classNumber (AdjoinRoot (X ^ 2 + C ((3:ℕ) : ℚ))) = 1 :=
    NumberField.classNumber_eq_one_iff.mpr (OMA.a060649_pid _ _ hr hgen)
  unfold OMA.S_oeis_a060649.h
  first
    | (rw [dif_pos OMA.a060649_irred]; exact key)
    | (simp only [dif_pos OMA.a060649_irred]; exact key)

theorem OMA.solution : OMA.R_oeis_a060649_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hmem : (3:ℕ) ∈ {k : ℕ | Squarefree k ∧ k % 4 = 3 ∧ OMA.S_oeis_a060649.h k = 1} :=
    ⟨by first | exact Irreducible.squarefree Nat.prime_three | exact (Nat.prime_iff.mp Nat.prime_three).squarefree | decide,
     by norm_num, OMA.a060649_h3⟩
  have hm := Nat.sInf_mem ⟨3, hmem⟩
  show 0 < sInf {k : ℕ | Squarefree k ∧ k % 4 = 3 ∧ OMA.S_oeis_a060649.h k = 1}
  obtain ⟨_, h2, _⟩ := hm
  omega
