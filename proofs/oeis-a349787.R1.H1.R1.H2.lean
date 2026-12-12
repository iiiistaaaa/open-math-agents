import OMAReductions.R_oeis_a349787_R1_H1_R1

def OMA.chk349787 (n : ℕ) : Bool :=
  (List.range 8).any fun a => (List.range (a+1)).any fun b =>
    (List.range 16).any fun x => (List.range (x+1)).any fun y =>
      (n == x^2 + y^2 + 2^a + 2^b) || (n == x^2 + y^3 + 2^a + 2^b)

theorem OMA.chk349787_sound (n : ℕ) (h : OMA.chk349787 n = true) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  simp only [OMA.chk349787, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨a, ha, b, hb, x, hx, y, hy, h⟩ := h
  rcases h with h | h
  · exact ⟨x, y, a, b, 2, by omega, by omega, Or.inl rfl, h⟩
  · exact ⟨x, y, a, b, 3, by omega, by omega, Or.inr rfl, h⟩

theorem OMA.solution : OMA.R_oeis_a349787_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a349787_R1_H1_R1.H2
  have key : ∀ n, n < 251 → 3 ≤ n → OMA.chk349787 n = true := by decide +kernel
  intro n hn h250 hne
  exact OMA.chk349787_sound n (key n (by omega) (by omega))
