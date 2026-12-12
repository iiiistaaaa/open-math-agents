import OMAReductions.R_oeis_a343950_R1_H1_R1

namespace OMA.Aux343950

def isq (v : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f+1, g => if (g + v / g) / 2 < g then isq v f ((g + v / g) / 2) else g

def ok (x y z : ℕ) : Bool :=
  decide (0 < x ∧ 0 < y ∧ 0 < z ∧
    isq (x^2+4*y^2+5*z^2) 20 512 * isq (x^2+4*y^2+5*z^2) 20 512 = x^2+4*y^2+5*z^2)

def find (n : ℕ) : Bool :=
  (List.range 7).any fun k =>
    (List.range n).any fun t =>
      ok (n - 2^(k+1) - t) (2^(k+1)) t || ok (n - 2^(k+1) - t) t (2^(k+1))

theorem find_sound (n : ℕ) (h : find n = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) := by
  unfold find at h
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  obtain ⟨t, -, ht⟩ := List.any_eq_true.mp hk
  simp only [Bool.or_eq_true] at ht
  generalize hp : 2^(k+1) = p at ht
  rcases ht with h1 | h1
  · unfold ok at h1
    obtain ⟨hx, hy, hz, hs⟩ := of_decide_eq_true h1
    exact ⟨n - p - t, p, t, hx, hy, hz, by omega, ⟨k+1, by omega, Or.inl hp.symm⟩, ⟨_, hs.symm⟩⟩
  · unfold ok at h1
    obtain ⟨hx, hy, hz, hs⟩ := of_decide_eq_true h1
    exact ⟨n - p - t, t, p, hx, hy, hz, by omega, ⟨k+1, by omega, Or.inr hp.symm⟩, ⟨_, hs.symm⟩⟩

end OMA.Aux343950

theorem OMA.solution : OMA.R_oeis_a343950_R1_H1_R1.H2 := by
  have hall : (List.range 151).all (fun n => decide (n ≤ 7) || OMA.Aux343950.find n) = true := by
    decide +kernel
  intro n h150 h7 _
  have := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · omega
  · exact OMA.Aux343950.find_sound n h
