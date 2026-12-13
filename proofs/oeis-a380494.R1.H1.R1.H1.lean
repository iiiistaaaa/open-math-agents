import OMAReductions.R_oeis_a380494_R1_H1_R1

namespace OMA.AuxA380494
open OMA.S_oeis_a380494

theorem mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | y :: t, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with h' | h'
    · subst h'; omega
    · have := mem_le_sum t x h'; omega

theorem sInf_pos (l : List ℕ) (d : ℕ) : 0 < sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (d + 1) ∣ m} := by
  have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ (d + 1) ∣ m}).Nonempty := by
    refine ⟨(d + 1) * (l.sum + 1), ?_⟩
    simp only [Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_⟩
    · positivity
    · intro h
      have h1 := mem_le_sum l _ h
      have h2 : l.sum + 1 ≤ (d + 1) * (l.sum + 1) := by
        first
        | exact Nat.le_mul_of_pos_left _ (by omega)
        | nlinarith [Nat.zero_le (d * (l.sum + 1))]
        | (rw [Nat.add_mul]; omega)
      have h3 := h2.trans h1
      omega
    · exact Dvd.intro _ rfl
  have h : sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (d + 1) ∣ m} ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ (d + 1) ∣ m} :=
    Nat.sInf_mem hne
  simp only [Set.mem_setOf_eq] at h
  exact h.1

theorem next_pos (l : List ℕ) : 0 < next l := by
  unfold next
  exact sInf_pos l _

theorem terms_pos : ∀ k, ∀ x ∈ terms k, 0 < x
  | 0 => by
    intro x hx
    simp only [terms, List.mem_singleton] at hx
    omega
  | k + 1 => by
    intro x hx
    simp only [terms, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx; exact next_pos _
    · exact terms_pos k x hx

theorem terms_length : ∀ k, (terms k).length = k + 1
  | 0 => by simp [terms]
  | k + 1 => by simp [terms, terms_length k]

end OMA.AuxA380494

theorem OMA.solution : OMA.R_oeis_a380494_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a380494_R1_H1_R1.H1
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  show 1 ≤ OMA.S_oeis_a380494.a n
  have hlen : (OMA.S_oeis_a380494.terms n).reverse.length = n + 1 := by
    rw [List.length_reverse, OMA.AuxA380494.terms_length]
  have hlt : n - 1 < (OMA.S_oeis_a380494.terms n).reverse.length := by omega
  have hmem : (OMA.S_oeis_a380494.terms n).reverse[n-1] ∈ OMA.S_oeis_a380494.terms n :=
    List.mem_reverse.1 (List.getElem_mem hlt)
  have hpos := OMA.AuxA380494.terms_pos n _ hmem
  unfold OMA.S_oeis_a380494.a
  rw [if_neg (by omega)]
  first
  | (rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hpos)
  | (rw [List.getD_eq_getElem _ _ hlt]; exact hpos)
  | (rw [List.getD_eq_getElem (hn := hlt)]; exact hpos)
  | (rw [List.getD_eq_getElem]; exact hpos; exact hlt)
