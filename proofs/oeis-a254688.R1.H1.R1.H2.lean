import OMAReductions.R_oeis_a254688_R1_H1_R1

namespace OMA_A254688Aux

def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun m => decide (m < 2) || decide (p % m ≠ 0))

theorem isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hm hd => ?_⟩
  rcases h m hm with h' | h'
  · have h'' : m < 2 := by simpa using h'
    interval_cases m
    · simp at hd
      omega
    · rfl
  · exfalso
    have h'' : ¬ p % m = 0 := by simpa using h'
    exact h'' (Nat.mod_eq_zero_of_dvd hd)

def chk (n : ℕ) : Bool :=
  (List.range n).any (fun p => isPrimeB p && isPrimeB (2*n-p) && decide (p < 2*n-p) && isPrimeB (2*n-p-p+1))

theorem chk_sound (n : ℕ) (h : chk n = true) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
  simp only [chk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨p, 2*n-p, isPrimeB_sound h1, isPrimeB_sound h2, h3, by omega, isPrimeB_sound h4⟩

theorem key : ∀ n < 201, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 19 ∨ n = 31 ∨
    n = 139 ∨ chk n = true := by
  decide +kernel

end OMA_A254688Aux

theorem OMA.solution : OMA.R_oeis_a254688_R1_H1_R1.H2 := by
  intro n hn h4 h1 hmem
  rcases OMA_A254688Aux.key n (by omega) with h|h|h|h|h|h|h|h|h|h
  all_goals first
    | exact OMA_A254688Aux.chk_sound n h
    | omega
    | (subst h; simp at hmem)
