import OMAReductions.R_oeis_a227259_R1_H1_R1

namespace OMA.S_oeis_a227259

instance lexLEDecAux : ∀ a b : List ℕ, Decidable (lexLE a b)
  | [], _ => isTrue trivial
  | _ :: _, [] => isFalse (fun h => h)
  | x :: xs, y :: ys =>
    have := lexLEDecAux xs ys
    show Decidable (x < y ∨ (x = y ∧ lexLE xs ys)) from inferInstance

theorem image_one_iff (a : Symbol) : actualImage [a] ↔ ∃ r s : Row,
    lexLE [(bits r 0).val, (bits r 1).val, (bits r 2).val]
      [(bits s 0).val, (bits s 1).val, (bits s 2).val] ∧
    lexLE (column [r, s] 0) (column [r, s] 1) ∧
    lexLE (column [r, s] 1) (column [r, s] 2) ∧ label r s = a := by
  constructor
  · rintro ⟨rs, hl, ho, hc, ht⟩
    rcases rs with _ | ⟨r, _ | ⟨s, _ | ⟨t, rs⟩⟩⟩
    · simp at hl
    · simp at hl
    · have ho' : rowLex r s ∧ True := ho
      have hc' : lexLE (column [r, s] 0) (column [r, s] 1) ∧
          lexLE (column [r, s] 1) (column [r, s] 2) := hc
      have ht' : [label r s] = [a] := ht
      exact ⟨r, s, ho'.1, hc'.1, hc'.2, (List.cons_eq_cons.mp ht').1⟩
    · simp at hl
  · rintro ⟨r, s, h1, h2, h3, h4⟩
    refine ⟨[r, s], rfl, ⟨h1, trivial⟩, ⟨h2, h3⟩, ?_⟩
    show [label r s] = [a]
    rw [h4]

theorem image_one_iff' : ∀ a : Symbol, (∃ r s : Row,
    lexLE [(bits r 0).val, (bits r 1).val, (bits r 2).val]
      [(bits s 0).val, (bits s 1).val, (bits s 2).val] ∧
    lexLE (column [r, s] 0) (column [r, s] 1) ∧
    lexLE (column [r, s] 1) (column [r, s] 2) ∧ label r s = a) ↔ a ≠ 1 := by
  decide +kernel

theorem key_one (w : Fin 1 → Symbol) : actualImage (List.ofFn w) ↔ w 0 ≠ 1 := by
  have hw : List.ofFn w = [w 0] := by
    first | rfl | simp [List.ofFn_succ]
  rw [hw, image_one_iff, image_one_iff']

end OMA.S_oeis_a227259

theorem OMA.solution : OMA.R_oeis_a227259_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  unfold OMA.S_oeis_a227259.arrayCount
  calc _ = (Finset.univ.filter (fun w : Fin 1 → OMA.S_oeis_a227259.Symbol => w 0 ≠ 1)).card := by
          apply congrArg Finset.card
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact OMA.S_oeis_a227259.key_one w
    _ = _ := by decide +kernel
