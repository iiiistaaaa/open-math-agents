import OMAReductions.R_oeis_a380494_R1_H1_R1

namespace OMA.AuxA380494
open OMA.S_oeis_a380494

theorem next_not_mem (l : List ℕ) : next l ∉ l := by
  have hne : {m : ℕ | 0 < m ∧ m ∉ l ∧ ((Nat.digits 10 (l.headD 0)).sum + 1) ∣ m}.Nonempty := by
    refine ⟨((Nat.digits 10 (l.headD 0)).sum + 1) * (l.sum + 1), ?_, ?_, dvd_mul_right _ _⟩
    · positivity
    · intro hm
      have h1 := List.le_sum_of_mem hm
      have h2 : l.sum + 1 ≤ ((Nat.digits 10 (l.headD 0)).sum + 1) * (l.sum + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  exact (Nat.sInf_mem hne).2.1

theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

theorem terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simp only [terms]
    exact List.nodup_cons.2 ⟨next_not_mem _, ih⟩

theorem terms_prefix (k m : ℕ) (h : k ≤ m) : (terms k).reverse <+: (terms m).reverse := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m hkm ih =>
    have : (terms (m+1)).reverse = (terms m).reverse ++ [next (terms m)] := by simp [terms]
    rw [this]
    exact ih.trans (List.prefix_append _ _)

theorem a_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    a n = ((terms N).reverse[n-1]?).getD 0 := by
  obtain ⟨t, ht⟩ := terms_prefix n N hN
  have hl : n - 1 < (terms n).reverse.length := by
    simp only [List.length_reverse, terms_length]; omega
  unfold a
  rw [if_neg (by omega), List.getD_eq_getElem?_getD, ← ht, List.getElem?_append_left hl]

theorem inj_aux (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro heq
  rw [a_eq i j hi hij.le, a_eq j j (by omega) le_rfl] at heq
  have hl1 : i - 1 < (terms j).reverse.length := by
    simp only [List.length_reverse, terms_length]; omega
  have hl2 : j - 1 < (terms j).reverse.length := by
    simp only [List.length_reverse, terms_length]; omega
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.getD_some,
    Option.getD_some] at heq
  have := (List.nodup_reverse.2 (terms_nodup j)).getElem_inj_iff.1 heq
  omega

end OMA.AuxA380494

theorem OMA.solution : OMA.R_oeis_a380494_R1_H1_R1.H2 := by
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (OMA.AuxA380494.inj_aux i j hi h)
  · exact h
  · exact absurd hij.symm (OMA.AuxA380494.inj_aux j i hj h)
