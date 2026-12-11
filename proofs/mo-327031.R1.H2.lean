import OMAReductions.R_mo_327031_R1

universe wOMA

namespace OMA.AuxMO327031
open CategoryTheory CategoryTheory.Abelian

section
variable {C : Type*} [Category C] [Abelian C] [HasExt.{wOMA} C]

theorem mono' (X : C) {a b : ℕ} (h : a ≤ b) (hX : HasProjectiveDimensionLT X a) :
    HasProjectiveDimensionLT X b := by
  first
  | exact hasProjectiveDimensionLT_of_ge X a b h
  | exact (projectiveDimension_lt_iff).1 (lt_of_lt_of_le ((projectiveDimension_lt_iff).2 hX) (by exact_mod_cast h))
  | exact ⟨fun i hi Y => hX.subsingleton' i (le_trans h hi)⟩

theorem projLT (X : C) [Projective X] (n : ℕ) (hn : 1 ≤ n) : HasProjectiveDimensionLT X n := by
  apply mono' X hn
  first
  | infer_instance
  | exact (projective_iff_hasProjectiveDimensionLT_one X).1 inferInstance
  | exact ⟨fun i hi Y => ⟨fun a b => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [a.eq_zero_of_projective, b.eq_zero_of_projective]⟩⟩

theorem X1 {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (h2 : HasProjectiveDimensionLT S.X₂ n) (h3 : HasProjectiveDimensionLT S.X₃ (n + 1)) :
    HasProjectiveDimensionLT S.X₁ n := by
  first
  | exact hS.hasProjectiveDimensionLT_X₁ n h2 h3
  | exact hS.hasProjectiveDimensionLT_X₁ (n := n) h2 h3
  | exact hS.hasProjectiveDimensionLT_X₁ n
  | exact hS.hasProjectiveDimensionLT_X₁ (n := n)
  | exact hS.hasProjectiveDimensionLT_X₁ n h2

theorem exLT (X : C) (h : projectiveDimension X ≠ ⊤) : ∃ n : ℕ, HasProjectiveDimensionLT X n := by
  first
  | exact (projectiveDimension_ne_top_iff X).1 h
  | exact projectiveDimension_ne_top_iff.1 h
  | (by_contra hne
     push_neg at hne
     apply h
     unfold projectiveDimension
     apply sInf_eq_top.2
     intro d hd
     by_contra hd'
     induction d using WithBot.recBotCoe with
     | bot => exact hne 0 (hd 0 (by first | exact WithBot.bot_lt_coe _ | simp))
     | coe e =>
       induction e using ENat.recTopCoe with
       | top => exact hd' rfl
       | coe j => exact hne (j+1) (hd (j+1) (by exact_mod_cast Nat.lt_succ_self j)))

theorem neTop (X : C) (n : ℕ) (hX : HasProjectiveDimensionLT X n) : projectiveDimension X ≠ ⊤ := by
  first
  | exact (projectiveDimension_ne_top_iff X).2 ⟨n, hX⟩
  | exact projectiveDimension_ne_top_iff.2 ⟨n, hX⟩
  | (have h := (projectiveDimension_lt_iff (X := X) (n := n)).2 hX; exact ne_top_of_lt h)
  | (have h := projectiveDimension_lt_iff.2 hX; exact ne_top_of_lt h)
end

theorem projOf (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] :
    Projective (ModuleCat.of R M) := by
  first
  | exact (IsProjective.iff_projective).1 inferInstance
  | exact ModuleCat.projective_of_free (Module.Free.chooseBasis R M)
  | infer_instance

theorem shift : OMA.R_mo_327031_R1.H2 := by
  intro R f h
  by_contra hc
  obtain ⟨m, hm⟩ := exLT _ hc
  let S1 : ShortComplex (ModuleCat.{0} R) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f.rangeRestrict)
      (ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker f) => Subtype.ext (by
        have h0 : f (x : R) = 0 := LinearMap.mem_ker.1 x.2
        first | exact h0 | simp [h0])))
  let S2 : ShortComplex (ModuleCat.{0} R) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.range f).subtype)
      (ModuleCat.ofHom (LinearMap.range f).mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.range f) => by
        have h0 : (LinearMap.range f).mkQ (x : R × R) = 0 := by
          first | simp | exact (Submodule.Quotient.mk_eq_zero _).2 x.2
        first | exact h0 | simp))
  have hS1 : S1.ShortExact :=
    { exact := by
        first
        | rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
        | rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have h0 : f.rangeRestrict x = 0 := by
          first | exact LinearMap.mem_ker.1 hx | exact hx
        have h1 : f x = 0 := by
          have h2 := congrArg Subtype.val h0
          first | exact h2 | simpa using h2
        first
        | exact LinearMap.mem_range.2 ⟨⟨x, LinearMap.mem_ker.2 h1⟩, rfl⟩
        | exact ⟨⟨x, LinearMap.mem_ker.2 h1⟩, rfl⟩
      mono_f := by
        first
        | (rw [ModuleCat.mono_iff_injective]; intro a b hab; exact Subtype.ext hab)
        | exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      epi_g := by
        rw [ModuleCat.epi_iff_surjective]
        intro y
        obtain ⟨y, hy⟩ := y
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
        exact ⟨x, rfl⟩ }
  have hS2 : S2.ShortExact :=
    { exact := by
        first
        | rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
        | rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have h0 : (LinearMap.range f).mkQ x = 0 := by
          first | exact LinearMap.mem_ker.1 hx | exact hx
        have h1 : x ∈ LinearMap.range f := by
          first | exact (Submodule.Quotient.mk_eq_zero _).1 h0 | simpa using h0
        first
        | exact LinearMap.mem_range.2 ⟨⟨x, h1⟩, rfl⟩
        | exact ⟨⟨x, h1⟩, rfl⟩
      mono_f := by
        first
        | (rw [ModuleCat.mono_iff_injective]; intro a b hab; exact Subtype.ext hab)
        | exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      epi_g := by
        first
        | exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
        | (rw [ModuleCat.epi_iff_surjective]
           intro y
           obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range f) y
           exact ⟨x, rfl⟩) }
  have hP1 : Projective S1.X₂ := projOf R R
  have hP2 : Projective S2.X₂ := projOf R (R × R)
  have hC := mono' _ (b := m + 1 + 1) (by omega) hm
  have hI := X1 hS2 (m + 1) (projLT S2.X₂ (m + 1) (by omega)) hC
  have hI' := mono' _ (b := m + 1 + 1) (by omega) hI
  have hK := X1 hS1 (m + 1) (projLT S1.X₂ (m + 1) (by omega)) hI'
  exact neTop _ _ hK h

end OMA.AuxMO327031

theorem OMA.solution : OMA.R_mo_327031_R1.H2 := by
  exact OMA.AuxMO327031.shift
