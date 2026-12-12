import OMAReductions.R_oeis_a188861_R1_H2_R1

namespace OMA.Aux188861

open OMA.S_oeis_a188861

abbrev Row := Fin 4 → Fin 2

def Bad (r s : Row) : Prop :=
  ∃ c d : Fin 4, (d.val = c.val ∨ d.val = c.val + 1 ∨ c.val = d.val + 1) ∧ r c = 0 ∧ s d = 1

instance (r s : Row) : Decidable (Bad r s) := by unfold Bad; infer_instance

def cnt : ℕ → Row → ℕ
  | 0, _ => 1
  | m+1, r => ∑ s : Row, if Bad r s then 0 else cnt m s

def full : Row := fun _ => 1

def c2 (s : Row) : ℕ :=
  if s = full then 41
  else if s = ![1,1,1,0] ∨ s = ![0,1,1,1] then 5
  else if s = ![1,1,0,0] ∨ s = ![0,0,1,1] ∨ s = ![1,1,0,1] ∨ s = ![1,0,1,1] then 2
  else 1

theorem hp_le_one {n : ℕ} (x : Fin n → Row) (hn : n ≤ 1) : ¬ HasPattern x := by
  intro h
  unfold HasPattern at h
  obtain ⟨i, j, hij, -⟩ := h
  have := j.isLt
  omega

theorem hp_cons (m : ℕ) (r : Row) (x : Fin (m+1) → Row) :
    HasPattern (Fin.cons r x : Fin (m+1+1) → Row) ↔ Bad r (x 0) ∨ HasPattern x := by
  unfold HasPattern Bad
  constructor
  · rintro ⟨i, j, hij, c, d, hcd, hi, hj⟩
    cases j using Fin.cases with
    | zero =>
      first
        | (simp only [Fin.val_zero] at hij; omega)
        | (simp at hij; omega)
        | (simp at hij)
    | succ j' =>
      rw [Fin.cons_succ] at hj
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero] at hi
        have h3 : (j' : ℕ) = 0 := by
          first
            | (simp only [Fin.val_succ, Fin.val_zero] at hij; omega)
            | (simp at hij; omega)
            | (simpa using hij)
        have hj0 : j' = 0 := Fin.ext (by rw [h3]; simp)
        subst hj0
        exact Or.inl ⟨c, d, hcd, hi, hj⟩
      | succ i' =>
        rw [Fin.cons_succ] at hi
        simp only [Fin.val_succ] at hij
        exact Or.inr ⟨i', j', by omega, c, d, hcd, hi, hj⟩
  · rintro (⟨c, d, hcd, hc, hd⟩ | ⟨i, j, hij, c, d, hcd, hi, hj⟩)
    · refine ⟨0, Fin.succ 0, ?_, c, d, hcd, ?_, ?_⟩
      · first | simp | (simp only [Fin.val_succ, Fin.val_zero])
      · rw [Fin.cons_zero]; exact hc
      · rw [Fin.cons_succ]; exact hd
    · refine ⟨i.succ, j.succ, ?_, c, d, hcd, ?_, ?_⟩
      · simp only [Fin.val_succ]; omega
      · rw [Fin.cons_succ]; exact hi
      · rw [Fin.cons_succ]; exact hj

theorem sum_cons (k : ℕ) (f : (Fin (k+1) → Row) → ℕ) :
    ∑ x : Fin (k+1) → Row, f x
      = ∑ s : Row, ∑ y : Fin k → Row, f (Fin.cons s y : Fin (k+1) → Row) := by
  have hbij : Function.Bijective
      (fun p : Row × (Fin k → Row) => (Fin.cons p.1 p.2 : Fin (k+1) → Row)) := by
    constructor
    · intro p q h
      have h0 : p.1 = q.1 := by simpa using congrFun h 0
      have h1 : p.2 = q.2 := funext fun i => by simpa using congrFun h i.succ
      exact Prod.ext h0 h1
    · intro z
      exact ⟨(z 0, Fin.tail z), Fin.cons_self_tail z⟩
  calc ∑ x : Fin (k+1) → Row, f x
      = ∑ p : Row × (Fin k → Row), f (Fin.cons p.1 p.2 : Fin (k+1) → Row) := by
        first
          | exact (hbij.sum_comp f).symm
          | exact (Fintype.sum_bijective _ hbij
              (fun p : Row × (Fin k → Row) => f (Fin.cons p.1 p.2 : Fin (k+1) → Row)) f
              (fun _ => rfl)).symm
    _ = ∑ s : Row, ∑ y : Fin k → Row, f (Fin.cons s y : Fin (k+1) → Row) := by
        first
          | exact Fintype.sum_prod_type' (fun s y => f (Fin.cons s y : Fin (k+1) → Row))
          | exact Fintype.sum_prod_type _
          | simp [Fintype.sum_prod_type]

theorem W_eq : ∀ (m : ℕ) (r : Row),
    (∑ x : Fin m → Row, if HasPattern (Fin.cons r x : Fin (m+1) → Row) then 0 else 1)
      = cnt m r := by
  intro m
  induction m with
  | zero =>
    intro r
    have hz : ∀ x : Fin 0 → Row, ¬ HasPattern (Fin.cons r x : Fin (0+1) → Row) :=
      fun x => hp_le_one _ (by norm_num)
    first
      | (rw [Fintype.sum_unique, if_neg (hz _)]; rfl)
      | simp [cnt, hz]
  | succ m ih =>
    intro r
    rw [sum_cons]
    show _ = ∑ s : Row, if Bad r s then 0 else cnt m s
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [hp_cons, Fin.cons_zero]
    by_cases hb : Bad r s
    · simp [hb]
    · simpa [hb] using ih s

theorem a_eq (m : ℕ) : a (m+1) = ∑ r : Row, cnt m r := by
  unfold a
  first
    | rw [Finset.card_filter]
    | rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← W_eq m r]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  first
    | (by_cases h : HasPattern (Fin.cons r y : Fin (m+1) → Row) <;> simp [h])
    | (split_ifs <;> simp_all)

theorem base2 : ∀ s : Row, cnt 2 s = c2 s := by decide +kernel

theorem step1 : ∀ r : Row,
    (∑ s : Row, if Bad r s then 0 else c2 s) = c2 r + 27 * (if r = full then 1 else 0) := by
  decide +kernel

theorem step2 : ∀ r : Row,
    (∑ s : Row, if Bad r s then 0 else (if s = full then 1 else 0))
      = (if r = full then 1 else 0) := by
  decide +kernel

theorem csum : ∑ r : Row, c2 r = 68 := by decide +kernel

theorem ssum : (∑ r : Row, if r = full then 1 else 0) = 1 := by decide +kernel

theorem cnt_formula : ∀ (k : ℕ) (s : Row),
    cnt (k+2) s = c2 s + 27 * k * (if s = full then 1 else 0) := by
  intro k
  induction k with
  | zero => intro s; simpa using base2 s
  | succ k ih =>
    intro s
    have e : cnt (k+1+2) s = ∑ t : Row, if Bad s t then 0 else cnt (k+2) t := rfl
    rw [e]
    simp only [ih]
    have h : ∀ t : Row,
        (if Bad s t then 0 else (c2 t + 27 * k * (if t = full then 1 else 0)))
          = (if Bad s t then 0 else c2 t)
            + 27 * k * (if Bad s t then 0 else (if t = full then 1 else 0)) := by
      intro t
      split_ifs <;> simp
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, step1 s, step2 s]
    ring

end OMA.Aux188861

open OMA.S_oeis_a188861 OMA.Aux188861

theorem OMA.solution : OMA.R_oeis_a188861_R1_H2_R1.H2 := by
  intro n hn hne
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h : a (k+3) = ∑ r : Row, cnt (k+2) r := a_eq (k+2)
  rw [h]
  simp only [cnt_formula]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, csum, ssum]
  omega
