import OMAReductions.R_oeis_a269657_R1_H2_R1

namespace OMA.Aux269657
open OMA.S_oeis_a269657

theorem rep_iff (w : Fin 4 → ℕ) :
    repeated w ↔ (w 2 = w 0 ∧ w 3 = w 1 ∧ w 1 = w 0 + 1) := by
  constructor
  · rintro ⟨i, j, hij, h1, h2, h3⟩
    fin_cases i <;> fin_cases j <;> simp at hij h1 h2 h3 <;> exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨0, 2, by decide, h1.symm, h2.symm, h3⟩

theorem card_rep (n : ℕ) :
    (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))).card = n := by
  have hinj : Function.Injective (fun x : Fin n => fun i : Fin 4 =>
      if i = 0 ∨ i = 2 then x.castSucc else x.succ) := by
    intro x y h
    have := congrFun h 0
    simpa using this
  have key : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))) =
      Finset.univ.image (fun x : Fin n => fun i : Fin 4 =>
        if i = 0 ∨ i = 2 then x.castSucc else x.succ) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, rep_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hv1 := (v 1).isLt
      refine ⟨⟨(v 0 : ℕ), by omega⟩, ?_⟩
      funext i
      fin_cases i <;> simp <;>
        first
        | omega
        | (apply Fin.ext; simp only [Fin.val_succ, Fin.coe_castSucc, Fin.val_mk]; omega)
        | (apply Fin.ext; simp; omega)
        | (apply Fin.ext; omega)
    · rintro ⟨x, rfl⟩
      simp <;> omega
  rw [key, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem a_add (n : ℕ) : a n + n = (n + 1) ^ 4 := by
  have h : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))).card +
      (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => ¬ repeated (fun i => (v i : ℕ))).card =
      (Finset.univ : Finset (Fin 4 → Fin (n + 1))).card := by
    first
    | exact Finset.filter_card_add_filter_neg_card_eq_card _
    | exact Finset.card_filter_add_card_filter_not _
    | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg _ _ _),
          Finset.filter_union_filter_neg_eq])
  rw [card_rep] at h
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  unfold OMA.S_oeis_a269657.a
  first
  | omega
  | (rw [← h, Nat.add_comm])
  | linarith

end OMA.Aux269657

theorem OMA.solution : OMA.R_oeis_a269657_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a269657_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have h1 : OMA.S_oeis_a269657.a 1 + 1 = 16 := OMA.Aux269657.a_add 1
  have h2 : OMA.S_oeis_a269657.a 2 + 2 = 81 := OMA.Aux269657.a_add 2
  have h3 : OMA.S_oeis_a269657.a 3 + 3 = 256 := OMA.Aux269657.a_add 3
  have h4 : OMA.S_oeis_a269657.a 4 + 4 = 625 := OMA.Aux269657.a_add 4
  have h5 : OMA.S_oeis_a269657.a 5 + 5 = 1296 := OMA.Aux269657.a_add 5
  have h6 : OMA.S_oeis_a269657.a 6 + 6 = 2401 := OMA.Aux269657.a_add 6
  show (OMA.S_oeis_a269657.a 6 : ℤ) = 5 * OMA.S_oeis_a269657.a 5 - 10 * OMA.S_oeis_a269657.a 4 + 10 * OMA.S_oeis_a269657.a 3 - 5 * OMA.S_oeis_a269657.a 2 + OMA.S_oeis_a269657.a 1
  omega
