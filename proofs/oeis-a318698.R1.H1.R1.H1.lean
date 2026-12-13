import OMAReductions.R_oeis_a318698_R1_H1_R1

namespace OMA.Aux318698
open OMA.S_oeis_a318698

theorem exists_eligible (s : Finset ℕ) (v p : ℕ) : ∃ x, eligible s v p x := by
  obtain ⟨d, hd⟩ : ∃ d, d ∈ digits v := by
    unfold digits
    split_ifs with h
    · exact ⟨0, by simp⟩
    · cases hl : Nat.digits 10 v with
      | nil => exact absurd hl (Nat.digits_ne_nil_iff_ne_zero.mpr h)
      | cons x xs => exact ⟨x, by simp⟩
  have hd10 : d < 10 := by
    unfold digits at hd
    split_ifs at hd
    · simp at hd; omega
    · exact Nat.digits_lt_base (by norm_num) hd
  obtain ⟨N, hN⟩ : ∃ N, N = s.sup id + 1 := ⟨_, rfl⟩
  refine ⟨p%2 + 10*(d + 10*N), ?_⟩
  unfold eligible
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    have : p%2 + 10*(d + 10*N) ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  · omega
  · unfold shares
    refine ⟨d, hd, ?_⟩
    have hx0 : p%2 + 10*(d+10*N) ≠ 0 := by omega
    unfold digits
    rw [if_neg hx0]
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : (p%2 + 10*(d+10*N)) / 10 = d + 10*N := by omega
    rw [h1, Nat.digits_def' (by norm_num) (by omega)]
    have h2 : (d+10*N) % 10 = d := by omega
    rw [h2]
    simp

theorem next_spec (s : Finset ℕ) (v p : ℕ) : eligible s v p (next s v p) := by
  classical
  unfold next
  split_ifs with h
  · convert Nat.find_spec h
  · exact absurd (exists_eligible s v p) h

theorem state_succ (n : ℕ) : state 0 (n+1) =
    (next (state 0 n).2 (state 0 n).1 (n+1),
     insert (next (state 0 n).2 (state 0 n).1 (n+1)) (state 0 n).2) := by
  cases h : state 0 n with
  | mk v s => simp [state, h]

theorem mem_state : ∀ n m, m ≤ n → a 0 m ∈ (state 0 n).2 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    simp [a, state]
  | succ k ih =>
    intro m hm
    rw [state_succ]
    rcases Nat.lt_or_ge m (k+1) with h | h
    · exact Finset.mem_insert_of_mem (ih m (by omega))
    · have : m = k+1 := by omega
      subst this
      simp [a, state_succ]

theorem not_mem_state (n : ℕ) : a 0 (n+1) ∉ (state 0 n).2 := by
  have := (next_spec (state 0 n).2 (state 0 n).1 (n+1)).1
  simpa [a, state_succ] using this

end OMA.Aux318698

theorem OMA.solution : OMA.R_oeis_a318698_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a318698_R1_H1_R1.H1
  have key : ∀ i j, i < j → OMA.S_oeis_a318698.a 0 i ≠ OMA.S_oeis_a318698.a 0 j := by
    intro i j hij h
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h1 := OMA.Aux318698.mem_state k i (by omega)
    rw [h] at h1
    exact OMA.Aux318698.not_mem_state k h1
  intro i j h
  rcases Nat.lt_trichotomy i j with hl | he | hg
  · exact absurd h (key i j hl)
  · exact he
  · exact absurd h.symm (key j i hg)
