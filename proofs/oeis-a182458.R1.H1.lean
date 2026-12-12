import OMAReductions.R_oeis_a182458_R1

namespace OMA.A182458Aux
open OMA.S_oeis_a182458

noncomputable def search (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
    (fun _ ih n x y => (x == 0 && decide (3404 ≤ n)) || ih (n+1) y ((x*y+1) % (n+2))) k

theorem search_zero (n x y : ℕ) : search 0 n x y = false := rfl

theorem search_succ (k n x y : ℕ) :
    search (k+1) n x y = ((x == 0 && decide (3404 ≤ n)) || search k (n+1) y ((x*y+1) % (n+2))) := rfl

theorem search_sound : ∀ k n, search k n (a n) (a (n+1)) = true →
    ∃ j, n ≤ j ∧ j < n + k ∧ 3404 ≤ j ∧ a j = 0 := by
  intro k
  induction k with
  | zero => intro n h; rw [search_zero] at h; exact absurd h (by simp)
  | succ k ih =>
    intro n h
    have e : (a n * a (n+1) + 1) % (n+2) = a (n+1+1) := (a.eq_3 n).symm
    rw [search_succ, e] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with h1 | h1
    · exact ⟨n, le_rfl, by omega, h1.2, h1.1⟩
    · obtain ⟨j, h2, h3, h4, h5⟩ := ih (n+1) h1
      exact ⟨j, by omega, by omega, h4, h5⟩

end OMA.A182458Aux

theorem OMA.solution : OMA.R_oeis_a182458_R1.H1 := by
  have h : OMA.A182458Aux.search 36383 0 1 2 = true := by decide +kernel
  obtain ⟨j, -, hj, h3, h4⟩ := OMA.A182458Aux.search_sound 36383 0 h
  exact ⟨j, ⟨h3, by omega⟩, h4⟩
