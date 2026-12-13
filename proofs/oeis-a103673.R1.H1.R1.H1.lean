import OMAReductions.R_oeis_a103673_R1_H1_R1

def OMA.dg103673 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else (n % 2) :: OMA.dg103673 f (n / 2)

theorem OMA.dg103673_eq : ∀ f n : ℕ, n < 2 ^ f → OMA.dg103673 f n = Nat.digits 2 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [OMA.dg103673]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [OMA.dg103673]
    · show (if n = 0 then [] else (n % 2) :: OMA.dg103673 f (n / 2)) = _
      rw [if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih]
      rw [pow_succ] at hn
      omega

theorem OMA.solution : OMA.R_oeis_a103673_R1_H1_R1.H1 := by
  intro n _ _ h
  subst h
  unfold OMA.S_oeis_a103673.a
  rw [← OMA.dg103673_eq 10 120 (by norm_num), ← OMA.dg103673_eq 400 (Nat.factorial 66) (by decide +kernel)]
  decide +kernel
