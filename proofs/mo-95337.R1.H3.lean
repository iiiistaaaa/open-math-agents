import OMAReductions.R_mo_95337_R1

namespace OMA.Aux95337

open CategoryTheory CategoryTheory.Limits

theorem simple_transport {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ≌ D) (X : C) [Simple X] :
    Simple (F.functor.obj X) := by
  constructor
  intro Y f hf
  have key := Simple.mono_isIso_iff_nonzero (X := X) (F.inverse.map f ≫ (F.unitIso.app X).inv)
  have h1 : IsIso f ↔ IsIso (F.inverse.map f ≫ (F.unitIso.app X).inv) := by
    constructor
    · intro hfi
      infer_instance
    · intro hg
      haveI : IsIso (F.inverse.map f) :=
        IsIso.of_isIso_comp_right (F.inverse.map f) (F.unitIso.app X).inv
      first
        | exact isIso_of_reflects_iso f F.inverse
        | exact (Functor.FullyFaithful.ofFullyFaithful F.inverse).isIso_of_isIso_map f
  have hm : F.inverse.map f = 0 ↔ f = 0 := by
    first
      | exact F.inverse.map_eq_zero_iff
      | exact ⟨fun h => F.inverse.map_injective (by rw [h, Functor.map_zero]),
          fun h => by rw [h, Functor.map_zero]⟩
  have hz : (F.inverse.map f ≫ (F.unitIso.app X).inv = 0) ↔ f = 0 := by
    rw [← hm]
    constructor
    · intro h
      have h' := congrArg (fun t => t ≫ (F.unitIso.app X).hom) h
      simpa using h'
    · intro h
      rw [h, zero_comp]
  rw [h1, key]
  exact not_congr hz

noncomputable def resEquiv {G K : Type} [Group G] [Group K] (e : G ≃* K) :
    FDRep ℂ K ≌ FDRep ℂ G :=
  CategoryTheory.Equivalence.mk (Action.res (FGModuleCat ℂ) e.toMonoidHom)
    (Action.res (FGModuleCat ℂ) e.symm.toMonoidHom)
    (NatIso.ofComponents (fun W => Action.mkIso (Iso.refl _) (fun k => by
      try simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      all_goals first
        | exact (congrArg (Action.ρ W) (e.apply_symm_apply k)).symm
        | exact congrArg (Action.ρ W) (e.apply_symm_apply k)
        | exact (Category.comp_id _).trans
            ((congrArg (Action.ρ W) (e.apply_symm_apply k)).symm.trans (Category.id_comp _).symm)
        | rfl
        | simp)))
    (NatIso.ofComponents (fun W => Action.mkIso (Iso.refl _) (fun k => by
      try simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      all_goals first
        | exact congrArg (Action.ρ W) (e.symm_apply_apply k)
        | exact (congrArg (Action.ρ W) (e.symm_apply_apply k)).symm
        | exact (Category.comp_id _).trans
            ((congrArg (Action.ρ W) (e.symm_apply_apply k)).trans (Category.id_comp _).symm)
        | rfl
        | simp)))

open OMA.S_mo_95337 in
theorem induced_map {G K : Type} [Group G] [Group K] (e : G ≃* K) (H : Subgroup G)
    (ψ : H → ℂ) (k : K) :
    inducedClassFun (H.map e.toMonoidHom)
      (fun h => ψ ((H.equivMapOfInjective e.toMonoidHom e.injective).symm h)) k
      = inducedClassFun H ψ (e.symm k) := by
  have hcard : Nat.card (H.map e.toMonoidHom) = Nat.card H :=
    Nat.card_congr (H.equivMapOfInjective e.toMonoidHom e.injective).toEquiv.symm
  unfold inducedClassFun
  rw [hcard]
  congr 1
  rw [← finsum_comp_equiv e.toEquiv]
  apply finsum_congr
  intro x
  by_cases h2 : x * e.symm k * x⁻¹ ∈ H
  · have h1 : e.toEquiv x * k * (e.toEquiv x)⁻¹ ∈ H.map e.toMonoidHom := by
      rw [Subgroup.mem_map_equiv]; simpa using h2
    rw [dif_pos h1, dif_pos h2]
    show ψ _ = ψ _
    congr 1
    apply (MulEquiv.symm_apply_eq _).2
    apply Subtype.ext
    first
      | (change e x * k * (e x)⁻¹ = e (x * e.symm k * x⁻¹)
         rw [map_mul, map_mul, map_inv, e.apply_symm_apply])
      | (change e (x * e.symm k * x⁻¹) = e x * k * (e x)⁻¹
         rw [map_mul, map_mul, map_inv, e.apply_symm_apply])
      | simp [Subgroup.coe_equivMapOfInjective_apply]
      | simp
  · have h1 : e.toEquiv x * k * (e.toEquiv x)⁻¹ ∉ H.map e.toMonoidHom := by
      rw [Subgroup.mem_map_equiv]; simpa using h2
    rw [dif_neg h1, dif_neg h2]

end OMA.Aux95337

theorem OMA.solution : OMA.R_mo_95337_R1.H3 := by
  intro G K _ _ _ _ e hG
  intro V hV
  have hV' : CategoryTheory.Simple ((OMA.Aux95337.resEquiv e).functor.obj V) :=
    OMA.Aux95337.simple_transport (OMA.Aux95337.resEquiv e) V
  obtain ⟨H, θ, hθ⟩ := hG _ hV'
  refine ⟨H.map e.toMonoidHom,
    θ.comp (H.equivMapOfInjective e.toMonoidHom e.injective).symm.toMonoidHom, fun k => ?_⟩
  have hchar : ∀ g : G,
      ((OMA.Aux95337.resEquiv e).functor.obj V).character g = V.character (e g) := by
    intro g
    first
      | rfl
      | simp [OMA.Aux95337.resEquiv, FDRep.character]
  refine (OMA.Aux95337.induced_map e H (fun h => (θ h : ℂ)) k).trans ?_
  rw [hθ (e.symm k), hchar, e.apply_symm_apply]
