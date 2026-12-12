import OMAReductions.R_oeis_a354575_R1_H1_R1

namespace OMA.AuxA354575

open OMA.S_oeis_a354575

def P (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧ ((m : ℤ) - L.headD 0) ∉ diffs L

instance instDecP (L : List ℕ) : DecidablePred (P L) := fun m =>
  inferInstanceAs (Decidable (0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧
    ((m : ℤ) - L.headD 0) ∉ diffs L))

def nextC (L : List ℕ) : ℕ :=
  ((List.range 500).find? (fun m => decide (P L m))).getD 0

def termsC : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => nextC (termsC k) :: termsC k

theorem next_eq (L : List ℕ) (m : ℕ) (h1 : P L m) (h2 : ∀ j < m, ¬ P L j) :
    next L = m := by
  unfold next
  have hm : m ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧
      ((m : ℤ) - L.headD 0) ∉ diffs L} := h1
  apply le_antisymm (Nat.sInf_le hm)
  by_contra hlt
  push_neg at hlt
  exact h2 _ hlt (Nat.sInf_mem ⟨m, hm⟩)

theorem check : ∀ k < 35, P (termsC k) (nextC (termsC k)) ∧
    ∀ j < nextC (termsC k), ¬ P (termsC k) j := by
  decide +kernel

theorem terms_eq : ∀ k, k ≤ 35 → terms k = termsC k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have e := ih (by omega)
    have hc := check k (by omega)
    rw [terms, termsC, e, next_eq _ _ hc.1 hc.2]

end OMA.AuxA354575

theorem OMA.solution : OMA.R_oeis_a354575_R1_H1_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  simp only [Set.mem_setOf_eq]
  rcases hn with rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    unfold OMA.S_oeis_a354575.a
    rw [OMA.AuxA354575.terms_eq (1 - 1) (by norm_num)]
    decide +kernel
  · refine ⟨by norm_num, ?_⟩
    unfold OMA.S_oeis_a354575.a
    rw [OMA.AuxA354575.terms_eq (2 - 1) (by norm_num)]
    decide +kernel
  · refine ⟨by norm_num, ?_⟩
    unfold OMA.S_oeis_a354575.a
    rw [OMA.AuxA354575.terms_eq (8 - 1) (by norm_num)]
    decide +kernel
  · refine ⟨by norm_num, ?_⟩
    unfold OMA.S_oeis_a354575.a
    rw [OMA.AuxA354575.terms_eq (35 - 1) (by norm_num)]
    decide +kernel
