import OMAReductions.R_mo_243358_R1

namespace Aux243358

theorem build_aux {n : ℕ} (T : Fin n → Fin n → Prop)
    (d : {p : Fin n × Fin n // T p.1 p.2} → Fin n)
    (hd : ∀ p q, p ≠ q → d p = d q →
      p.val.1 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2 ∧ ¬ T p.val.1 q.val.2 ∧ ¬ T q.val.1 p.val.2)
    (P : Fin n → Fin n → Prop) (f g : Fin n → ℕ)
    (hfb : ∀ x y, T x y → P x y → f x < n) (hgb : ∀ x y, T x y → P x y → g y < n)
    (hfi : ∀ x y x' y', T x y → P x y → T x' y' → P x' y' → f x = f x' → x = x')
    (hgi : ∀ x y x' y', T x y → P x y → T x' y' → P x' y' → g y = g y' → y = y')
    (hsep : ∀ x y x' y', T x y → P x y → T x' y' → P x' y' → f x ≠ g y') :
    ∃ H : SimpleGraph (Fin n),
      (∃ c : H.edgeSet → Fin n, ∀ e e' : H.edgeSet, e ≠ e' → c e = c e' →
        (∀ v : Fin n, v ∈ e.val → v ∉ e'.val) ∧
        Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ e'.val ∧ H.Adj xy.1 xy.2} ≤ 0) ∧
      Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧ P p.1 p.2} ≤ Nat.card H.edgeSet := by
  classical
  obtain ⟨H, hadj⟩ : ∃ H : SimpleGraph (Fin n), ∀ u v, H.Adj u v ↔
      u ≠ v ∧ ((∃ x y, T x y ∧ P x y ∧ u.val = f x ∧ v.val = g y) ∨
               (∃ x y, T x y ∧ P x y ∧ v.val = f x ∧ u.val = g y)) :=
    ⟨SimpleGraph.fromRel (fun u v => ∃ x y, T x y ∧ P x y ∧ u.val = f x ∧ v.val = g y),
      fun u v => Iff.rfl⟩
  have mk : ∀ p : {p : Fin n × Fin n // T p.1 p.2 ∧ P p.1 p.2}, ∃ e : H.edgeSet,
      ∀ u : Fin n, u ∈ e.val ↔ (u.val = f p.val.1 ∨ u.val = g p.val.2) := by
    rintro ⟨⟨x, y⟩, hT, hP⟩
    have hne : (⟨f x, hfb x y hT hP⟩ : Fin n) ≠ ⟨g y, hgb x y hT hP⟩ := fun h =>
      hsep x y x y hT hP hT hP (congrArg Fin.val h)
    refine ⟨⟨s(⟨f x, hfb x y hT hP⟩, ⟨g y, hgb x y hT hP⟩), ?_⟩, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, hadj]
      exact ⟨hne, Or.inl ⟨x, y, hT, hP, rfl, rfl⟩⟩
    · intro u
      rw [Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      · rintro (h | h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
  choose φ hφ using mk
  have φinj : Function.Injective φ := by
    rintro ⟨⟨x, y⟩, hT, hP⟩ ⟨⟨x', y'⟩, hT', hP'⟩ h
    have m1 := (hφ ⟨⟨x, y⟩, hT, hP⟩ ⟨f x, hfb x y hT hP⟩).mpr (Or.inl rfl)
    have m2 := (hφ ⟨⟨x, y⟩, hT, hP⟩ ⟨g y, hgb x y hT hP⟩).mpr (Or.inr rfl)
    rw [h, hφ] at m1 m2
    have ex : x = x' := by
      rcases m1 with m1 | m1
      · exact hfi x y x' y' hT hP hT' hP' m1
      · exact absurd m1 (hsep x y x' y' hT hP hT' hP')
    have ey : y = y' := by
      rcases m2 with m2 | m2
      · exact absurd m2.symm (hsep x' y' x y hT' hP' hT hP)
      · exact hgi x y x' y' hT hP hT' hP' m2
    subst ex
    subst ey
    rfl
  have φsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨-, ⟨x, y, hT, hP, hu, hv⟩ | ⟨x, y, hT, hP, hv, hu⟩⟩ :=
        (hadj u v).mp ((SimpleGraph.mem_edgeSet (G := H)).mp he)
      · refine ⟨⟨⟨x, y⟩, hT, hP⟩, Subtype.ext (Sym2.ext fun w => ?_)⟩
        show _ ↔ w ∈ s(u, v)
        rw [hφ, Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]
        dsimp only
        omega
      · refine ⟨⟨⟨x, y⟩, hT, hP⟩, Subtype.ext (Sym2.ext fun w => ?_)⟩
        show _ ↔ w ∈ s(u, v)
        rw [hφ, Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]
        dsimp only
        omega
  have key : ∀ p q : {p : Fin n × Fin n // T p.1 p.2 ∧ P p.1 p.2}, p ≠ q →
      d ⟨p.val, p.property.1⟩ = d ⟨q.val, q.property.1⟩ →
      (∀ v : Fin n, v ∈ (φ p).val → v ∉ (φ q).val) ∧
      Nat.card {xy : Fin n × Fin n // xy.1 ∈ (φ p).val ∧ xy.2 ∈ (φ q).val ∧ H.Adj xy.1 xy.2} ≤ 0 := by
    rintro ⟨⟨x, y⟩, hT, hP⟩ ⟨⟨x', y'⟩, hT', hP'⟩ hpq hdd
    have hne' : (⟨⟨x, y⟩, hT⟩ : {p : Fin n × Fin n // T p.1 p.2}) ≠ ⟨⟨x', y'⟩, hT'⟩ := by
      intro h
      apply hpq
      have h2 : ((x, y) : Fin n × Fin n) = (x', y') :=
        congrArg (fun z : {p : Fin n × Fin n // T p.1 p.2} => z.val) h
      exact Subtype.ext h2
    obtain ⟨hx, hy, n1, n2⟩ := hd _ _ hne' hdd
    have hx : x ≠ x' := hx
    have hy : y ≠ y' := hy
    have n1 : ¬ T x y' := n1
    have n2 : ¬ T x' y := n2
    have hT : T x y := hT
    have hP : P x y := hP
    have hT' : T x' y' := hT'
    have hP' : P x' y' := hP'
    refine ⟨fun w hw hw' => ?_, ?_⟩
    · have hw1 : w.val = f x ∨ w.val = g y := (hφ _ w).mp hw
      have hw2 : w.val = f x' ∨ w.val = g y' := (hφ _ w).mp hw'
      rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
      · exact hx (hfi x y x' y' hT hP hT' hP' (by omega))
      · exact hsep x y x' y' hT hP hT' hP' (by omega)
      · exact hsep x' y' x y hT' hP' hT hP (by omega)
      · exact hy (hgi x y x' y' hT hP hT' hP' (by omega))
    · rw [Nat.le_zero, Nat.card_eq_zero]
      refine Or.inl ⟨?_⟩
      rintro ⟨⟨u, v⟩, hu, hv, huv⟩
      have hu' : u.val = f x ∨ u.val = g y := (hφ _ u).mp hu
      have hv' : v.val = f x' ∨ v.val = g y' := (hφ _ v).mp hv
      obtain ⟨-, ⟨x0, y0, hT0, hP0, h1, h2⟩ | ⟨x0, y0, hT0, hP0, h1, h2⟩⟩ := (hadj u v).mp huv
      all_goals
        rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;>
          first
          | exact hsep x y x0 y0 hT hP hT0 hP0 (by omega)
          | exact hsep x' y' x0 y0 hT' hP' hT0 hP0 (by omega)
          | exact hsep x0 y0 x y hT0 hP0 hT hP (by omega)
          | exact hsep x0 y0 x' y' hT0 hP0 hT' hP' (by omega)
          | (have e1 := hfi x y x0 y0 hT hP hT0 hP0 (by omega); have e2 := hgi x' y' x0 y0 hT' hP' hT0 hP0 (by omega); subst e1; subst e2; exact n1 hT0)
          | (have e1 := hgi x y x0 y0 hT hP hT0 hP0 (by omega); have e2 := hfi x' y' x0 y0 hT' hP' hT0 hP0 (by omega); subst e1; subst e2; exact n2 hT0)
  refine ⟨H, ⟨fun e => d ⟨(Classical.choose (φsurj e)).val, (Classical.choose (φsurj e)).property.1⟩, ?_⟩,
    Nat.card_le_card_of_injective φ φinj⟩
  intro e e' hne hc
  have he := Classical.choose_spec (φsurj e)
  have he' := Classical.choose_spec (φsurj e')
  have hpq : Classical.choose (φsurj e) ≠ Classical.choose (φsurj e') := fun h =>
    hne (he.symm.trans ((congrArg φ h).trans he'))
  have := key _ _ hpq hc
  rw [he, he'] at this
  exact this

theorem parity_build {n : ℕ} (T : Fin n → Fin n → Prop)
    (d : {p : Fin n × Fin n // T p.1 p.2} → Fin n)
    (hd : ∀ p q, p ≠ q → d p = d q →
      p.val.1 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2 ∧ ¬ T p.val.1 q.val.2 ∧ ¬ T q.val.1 p.val.2)
    (a b : ℕ) :
    ∃ H : SimpleGraph (Fin n),
      (∃ c : H.edgeSet → Fin n, ∀ e e' : H.edgeSet, e ≠ e' → c e = c e' →
        (∀ v : Fin n, v ∈ e.val → v ∉ e'.val) ∧
        Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ e'.val ∧ H.Adj xy.1 xy.2} ≤ 0) ∧
      Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
        (p.1.val % 2 = a ∧ p.2.val % 2 = b ∧ p.2.val / 2 + (n + 1) / 2 < n)} ≤ Nat.card H.edgeSet :=
  build_aux T d hd (fun x y => x.val % 2 = a ∧ y.val % 2 = b ∧ y.val / 2 + (n + 1) / 2 < n)
    (fun x => x.val / 2) (fun y => (n + 1) / 2 + y.val / 2)
    (fun x _ _ _ => by have := x.isLt; show x.val / 2 < n; omega)
    (fun x y _ (hP : x.val % 2 = a ∧ y.val % 2 = b ∧ y.val / 2 + (n + 1) / 2 < n) => by
      have := hP.2.2; show (n + 1) / 2 + y.val / 2 < n; omega)
    (fun x y x' y' _ (hP : x.val % 2 = a ∧ y.val % 2 = b ∧ y.val / 2 + (n + 1) / 2 < n) _
      (hP' : x'.val % 2 = a ∧ y'.val % 2 = b ∧ y'.val / 2 + (n + 1) / 2 < n)
      (h : x.val / 2 = x'.val / 2) => Fin.ext (by have := hP.1; have := hP'.1; omega))
    (fun x y x' y' _ (hP : x.val % 2 = a ∧ y.val % 2 = b ∧ y.val / 2 + (n + 1) / 2 < n) _
      (hP' : x'.val % 2 = a ∧ y'.val % 2 = b ∧ y'.val / 2 + (n + 1) / 2 < n)
      (h : (n + 1) / 2 + y.val / 2 = (n + 1) / 2 + y'.val / 2) =>
        Fin.ext (by have := hP.2.1; have := hP'.2.1; omega))
    (fun x _ _ y' _ _ _ _ => by
      have := x.isLt; show x.val / 2 ≠ (n + 1) / 2 + y'.val / 2; omega)

def fbT (n : ℕ) (x y : Fin n) : Prop :=
  (x.val = 0 ∧ 2 ≤ y.val) ∨ (x.val = 1 ∧ 2 ≤ y.val ∧ y.val < 4)

def fbD (n : ℕ) (p : {p : Fin n × Fin n // fbT n p.1 p.2}) : Fin n :=
  if p.val.1.val = 0 then p.val.2
  else ⟨p.val.2.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.val.2.isLt⟩

theorem fbD_inj (n : ℕ) : Function.Injective (fbD n) := by
  rintro ⟨⟨x, y⟩, hT⟩ ⟨⟨x', y'⟩, hT'⟩ h
  have hv := congrArg Fin.val h
  have hT2 : (x.val = 0 ∧ 2 ≤ y.val) ∨ (x.val = 1 ∧ 2 ≤ y.val ∧ y.val < 4) := hT
  have hT2' : (x'.val = 0 ∧ 2 ≤ y'.val) ∨ (x'.val = 1 ∧ 2 ≤ y'.val ∧ y'.val < 4) := hT'
  have key : x.val = x'.val ∧ y.val = y'.val := by
    unfold fbD at hv
    dsimp only at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> omega
  have e1 : x = x' := Fin.ext key.1
  have e2 : y = y' := Fin.ext key.2
  subst e1
  subst e2
  rfl

theorem fallback_build {n : ℕ} (hn : 4 ≤ n) :
    ∃ H : SimpleGraph (Fin n),
      (∃ c : H.edgeSet → Fin n, ∀ e e' : H.edgeSet, e ≠ e' → c e = c e' →
        (∀ v : Fin n, v ∈ e.val → v ∉ e'.val) ∧
        Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ e'.val ∧ H.Adj xy.1 xy.2} ≤ 0) ∧
      n ≤ Nat.card H.edgeSet := by
  obtain ⟨H, hc, hcard⟩ := build_aux (fbT n) (fbD n)
    (fun p q hne heq => absurd (fbD_inj n heq) hne) (fun _ _ => True)
    (fun x => x.val) (fun y => y.val)
    (fun x _ _ _ => x.isLt) (fun _ y _ _ => y.isLt)
    (fun x _ x' _ _ _ _ _ (h : x.val = x'.val) => Fin.ext h)
    (fun _ y _ y' _ _ _ _ (h : y.val = y'.val) => Fin.ext h)
    (fun x y x' y' hT _ hT' _ => by
      unfold fbT at hT hT'
      show x.val ≠ y'.val
      omega)
  have hf : Nat.card (Fin n) = n := by simp
  refine ⟨H, hc, (hf.symm.le.trans ?_).trans hcard⟩
  refine Nat.card_le_card_of_injective
    (fun i : Fin n => if h : 2 ≤ i.val then
        (⟨(⟨0, by omega⟩, i), Or.inl ⟨rfl, h⟩, trivial⟩ : {p : Fin n × Fin n // fbT n p.1 p.2 ∧ True})
      else ⟨(⟨1, by omega⟩, ⟨i.val + 2, by omega⟩),
        Or.inr ⟨rfl, Nat.le_add_left 2 i.val, by show i.val + 2 < 4; omega⟩, trivial⟩) ?_
  intro i j hij
  have h1 := congrArg (fun p : {p : Fin n × Fin n // fbT n p.1 p.2 ∧ True} => p.val.1.val) hij
  have h2 := congrArg (fun p : {p : Fin n × Fin n // fbT n p.1 p.2 ∧ True} => p.val.2.val) hij
  apply Fin.ext
  try dsimp only at h1 h2
  split_ifs at h1 h2 <;> (try dsimp only at h1 h2) <;> omega

def IsRep {E : Type*} {n : ℕ} (d : E → Fin n) (e : E) : Prop :=
  Classical.choose (⟨e, rfl⟩ : ∃ e', d e' = d e) = e

noncomputable def refC {E : Type*} {n : ℕ} (d : E → Fin n)
    (g : {i : Fin n // ¬ ∃ e, d e = i} ↪ {e : E // ¬ IsRep d e}) (e : E) : Fin n :=
  @dite _ (∃ m, (g m).val = e) (Classical.propDecidable _)
    (fun h => (Classical.choose h).val) (fun _ => d e)

theorem refC_pos {E : Type*} {n : ℕ} (d : E → Fin n)
    (g : {i : Fin n // ¬ ∃ e, d e = i} ↪ {e : E // ¬ IsRep d e}) (e : E)
    (h : ∃ m, (g m).val = e) : refC d g e = (Classical.choose h).val := by
  unfold refC
  exact dif_pos h

theorem refC_neg {E : Type*} {n : ℕ} (d : E → Fin n)
    (g : {i : Fin n // ¬ ∃ e, d e = i} ↪ {e : E // ¬ IsRep d e}) (e : E)
    (h : ¬ ∃ m, (g m).val = e) : refC d g e = d e := by
  unfold refC
  exact dif_neg h

theorem refine_surj {E : Type*} [Fintype E] {n : ℕ} (d : E → Fin n)
    (hcard : n ≤ Fintype.card E) :
    ∃ c : E → Fin n, Function.Surjective c ∧ ∀ e f, c e = c f → d e = d f := by
  classical
  have chcongr : ∀ (i j : Fin n) (hi : ∃ e, d e = i) (hj : ∃ e, d e = j), i = j →
      Classical.choose hi = Classical.choose hj := by
    rintro i j hi hj rfl
    rfl
  have hR : Fintype.card {e // IsRep d e} ≤ Fintype.card {i : Fin n // ∃ e, d e = i} := by
    refine Fintype.card_le_of_injective (fun e => ⟨d e.val, e.val, rfl⟩) ?_
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    have h' : d e = d e' := congrArg Subtype.val h
    apply Subtype.ext
    exact (Eq.symm he).trans ((chcongr _ _ _ _ h').trans he')
  have hE' : Fintype.card {e // ¬ IsRep d e} = Fintype.card E - Fintype.card {e // IsRep d e} :=
    Fintype.card_subtype_compl _
  have hM : Fintype.card {i : Fin n // ¬ ∃ e, d e = i} =
      Fintype.card (Fin n) - Fintype.card {i : Fin n // ∃ e, d e = i} :=
    Fintype.card_subtype_compl _
  have hI : Fintype.card {i : Fin n // ∃ e, d e = i} ≤ Fintype.card (Fin n) :=
    Fintype.card_subtype_le _
  have hRE : Fintype.card {e // IsRep d e} ≤ Fintype.card E := Fintype.card_subtype_le _
  rw [Fintype.card_fin] at hM hI
  have hle : Fintype.card {i : Fin n // ¬ ∃ e, d e = i} ≤ Fintype.card {e // ¬ IsRep d e} := by
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨refC d g, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ e, d e = i
    · refine ⟨Classical.choose hi, ?_⟩
      have hspec : d (Classical.choose hi) = i := Classical.choose_spec hi
      have hrep : IsRep d (Classical.choose hi) := chcongr _ _ _ hi hspec
      rw [refC_neg d g _ ?_]
      · exact hspec
      · rintro ⟨m, hm⟩
        have hp := (g m).property
        rw [hm] at hp
        exact hp hrep
    · have hex : ∃ m, (g m).val = (g ⟨i, hi⟩).val := ⟨⟨i, hi⟩, rfl⟩
      refine ⟨(g ⟨i, hi⟩).val, ?_⟩
      rw [refC_pos d g _ hex]
      have hs := Classical.choose_spec hex
      have : Classical.choose hex = ⟨i, hi⟩ := g.injective (Subtype.ext hs)
      rw [this]
  · intro e f hef
    by_cases h1 : ∃ m, (g m).val = e <;> by_cases h2 : ∃ m, (g m).val = f
    · rw [refC_pos d g e h1, refC_pos d g f h2] at hef
      have hm : Classical.choose h1 = Classical.choose h2 := Subtype.ext hef
      have key : (g (Classical.choose h1)).val = (g (Classical.choose h2)).val := by rw [hm]
      have hef' : e = f :=
        (Classical.choose_spec h1).symm.trans (key.trans (Classical.choose_spec h2))
      rw [hef']
    · rw [refC_pos d g e h1, refC_neg d g f h2] at hef
      exact ((Classical.choose h1).property ⟨f, hef.symm⟩).elim
    · rw [refC_neg d g e h1, refC_pos d g f h2] at hef
      exact ((Classical.choose h2).property ⟨e, hef⟩).elim
    · rw [refC_neg d g e h1, refC_neg d g f h2] at hef
      exact hef

theorem toPartition {n : ℕ} (H : SimpleGraph (Fin n))
    (hc : ∃ c : H.edgeSet → Fin n, ∀ e e' : H.edgeSet, e ≠ e' → c e = c e' →
        (∀ v : Fin n, v ∈ e.val → v ∉ e'.val) ∧
        Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ e'.val ∧ H.Adj xy.1 xy.2} ≤ 0)
    (hcard : n ≤ Nat.card H.edgeSet) : OMA.S_mo_243358.HasMatchingPartition H 0 := by
  classical
  obtain ⟨c, hc⟩ := hc
  letI : Fintype H.edgeSet := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨c', hsurj, href⟩ := refine_surj c hcard
  unfold OMA.S_mo_243358.HasMatchingPartition
  exact ⟨c', hsurj, fun e e' hne heq => hc e e' hne (href e e' heq)⟩

theorem ncard_sub {α : Type*} [Fintype α] (S : α → Prop) [DecidablePred S] :
    Nat.card {p // S p} = (Finset.univ.filter S).card := by
  first
  | (rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; done)
  | (rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype S))
  | (rw [← Nat.card_eq_finsetCard]; exact Nat.card_congr (Equiv.subtypeEquivRight (fun p => by simp)))
  | simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

def QT {n : ℕ} (T : Fin n → Fin n → Prop) (p : Fin n × Fin n) : Prop := T p.1 p.2

def QP {n : ℕ} (T : Fin n → Fin n → Prop) (a b : ℕ) (p : Fin n × Fin n) : Prop :=
  T p.1 p.2 ∧ (p.1.val % 2 = a ∧ p.2.val % 2 = b ∧ p.2.val / 2 + (n + 1) / 2 < n)

def QL {n : ℕ} (T : Fin n → Fin n → Prop) (p : Fin n × Fin n) : Prop :=
  T p.1 p.2 ∧ n ≤ p.2.val / 2 + (n + 1) / 2

theorem count_bound {n : ℕ} (T : Fin n → Fin n → Prop) :
    Nat.card {p : Fin n × Fin n // T p.1 p.2} ≤
      Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
        (p.1.val % 2 = 0 ∧ p.2.val % 2 = 0 ∧ p.2.val / 2 + (n + 1) / 2 < n)} +
      Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
        (p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val / 2 + (n + 1) / 2 < n)} +
      Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
        (p.1.val % 2 = 1 ∧ p.2.val % 2 = 0 ∧ p.2.val / 2 + (n + 1) / 2 < n)} +
      Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
        (p.1.val % 2 = 1 ∧ p.2.val % 2 = 1 ∧ p.2.val / 2 + (n + 1) / 2 < n)} + n := by
  classical
  have eT : Nat.card {p : Fin n × Fin n // T p.1 p.2} = (Finset.univ.filter (QT T)).card :=
    ncard_sub (QT T)
  have e00 : Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
      (p.1.val % 2 = 0 ∧ p.2.val % 2 = 0 ∧ p.2.val / 2 + (n + 1) / 2 < n)} =
      (Finset.univ.filter (QP T 0 0)).card := ncard_sub (QP T 0 0)
  have e01 : Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
      (p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val / 2 + (n + 1) / 2 < n)} =
      (Finset.univ.filter (QP T 0 1)).card := ncard_sub (QP T 0 1)
  have e10 : Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
      (p.1.val % 2 = 1 ∧ p.2.val % 2 = 0 ∧ p.2.val / 2 + (n + 1) / 2 < n)} =
      (Finset.univ.filter (QP T 1 0)).card := ncard_sub (QP T 1 0)
  have e11 : Nat.card {p : Fin n × Fin n // T p.1 p.2 ∧
      (p.1.val % 2 = 1 ∧ p.2.val % 2 = 1 ∧ p.2.val / 2 + (n + 1) / 2 < n)} =
      (Finset.univ.filter (QP T 1 1)).card := ncard_sub (QP T 1 1)
  have eL : Nat.card {p : Fin n × Fin n // QL T p} = (Finset.univ.filter (QL T)).card :=
    ncard_sub (QL T)
  have hL : Nat.card {p : Fin n × Fin n // QL T p} ≤ n := by
    have hinj : Function.Injective (fun p : {p : Fin n × Fin n // QL T p} => p.val.1) := by
      rintro ⟨⟨x, y⟩, hT, hy⟩ ⟨⟨x', y'⟩, hT', hy'⟩ h
      have hx : x = x' := h
      have hy2 : (y : ℕ) = y' := by
        have h1 : n ≤ y.val / 2 + (n + 1) / 2 := hy
        have h2 : n ≤ y'.val / 2 + (n + 1) / 2 := hy'
        have := y.isLt
        have := y'.isLt
        omega
      have hy3 : y = y' := Fin.ext hy2
      subst hx
      subst hy3
      rfl
    have := Nat.card_le_card_of_injective _ hinj
    exact this.trans (by simp)
  have hsub : Finset.univ.filter (QT T) ⊆
      Finset.univ.filter (QP T 0 0) ∪ Finset.univ.filter (QP T 0 1) ∪
      Finset.univ.filter (QP T 1 0) ∪ Finset.univ.filter (QP T 1 1) ∪
      Finset.univ.filter (QL T) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    unfold QT at hp
    unfold QP QL
    have := p.2.isLt
    simp only [hp, true_and]
    omega
  have h1 := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (Finset.univ.filter (QP T 0 0) ∪ Finset.univ.filter (QP T 0 1) ∪
      Finset.univ.filter (QP T 1 0) ∪ Finset.univ.filter (QP T 1 1)) (Finset.univ.filter (QL T))
  have u2 := Finset.card_union_le (Finset.univ.filter (QP T 0 0) ∪ Finset.univ.filter (QP T 0 1) ∪
      Finset.univ.filter (QP T 1 0)) (Finset.univ.filter (QP T 1 1))
  have u3 := Finset.card_union_le (Finset.univ.filter (QP T 0 0) ∪ Finset.univ.filter (QP T 0 1))
      (Finset.univ.filter (QP T 1 0))
  have u4 := Finset.card_union_le (Finset.univ.filter (QP T 0 0)) (Finset.univ.filter (QP T 0 1))
  omega

theorem H2_holds : OMA.R_mo_243358_R1.H2 := by
  unfold OMA.R_mo_243358_R1.H2
  refine ⟨5, 4, by norm_num, ?_⟩
  rintro n hn T ⟨d, hd⟩
  obtain ⟨H00, l00, k00⟩ := parity_build T d hd 0 0
  obtain ⟨H01, l01, k01⟩ := parity_build T d hd 0 1
  obtain ⟨H10, l10, k10⟩ := parity_build T d hd 1 0
  obtain ⟨H11, l11, k11⟩ := parity_build T d hd 1 1
  obtain ⟨F, lF, kF⟩ := fallback_build hn
  have kk := count_bound T
  by_cases c00 : n ≤ Nat.card H00.edgeSet ∧ Nat.card H01.edgeSet ≤ Nat.card H00.edgeSet ∧
      Nat.card H10.edgeSet ≤ Nat.card H00.edgeSet ∧ Nat.card H11.edgeSet ≤ Nat.card H00.edgeSet
  · exact ⟨H00, toPartition H00 l00 c00.1, by omega⟩
  by_cases c01 : n ≤ Nat.card H01.edgeSet ∧ Nat.card H00.edgeSet ≤ Nat.card H01.edgeSet ∧
      Nat.card H10.edgeSet ≤ Nat.card H01.edgeSet ∧ Nat.card H11.edgeSet ≤ Nat.card H01.edgeSet
  · exact ⟨H01, toPartition H01 l01 c01.1, by omega⟩
  by_cases c10 : n ≤ Nat.card H10.edgeSet ∧ Nat.card H00.edgeSet ≤ Nat.card H10.edgeSet ∧
      Nat.card H01.edgeSet ≤ Nat.card H10.edgeSet ∧ Nat.card H11.edgeSet ≤ Nat.card H10.edgeSet
  · exact ⟨H10, toPartition H10 l10 c10.1, by omega⟩
  by_cases c11 : n ≤ Nat.card H11.edgeSet ∧ Nat.card H00.edgeSet ≤ Nat.card H11.edgeSet ∧
      Nat.card H01.edgeSet ≤ Nat.card H11.edgeSet ∧ Nat.card H10.edgeSet ≤ Nat.card H11.edgeSet
  · exact ⟨H11, toPartition H11 l11 c11.1, by omega⟩
  exact ⟨F, toPartition F lF kF, by omega⟩

end Aux243358

theorem OMA.solution : OMA.R_mo_243358_R1.H2 := by
  exact Aux243358.H2_holds
