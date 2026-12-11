import OMAReductions.R_oeis_a373860_R1_H2_R1

namespace OMA.A373860Aux
open OMA.S_oeis_a373860

def P (l : List ℕ) (m : ℕ) : Bool := decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l))

def srch (l : List ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f+1, m => if P l m then m else srch l f (m+1)

theorem srch_min (l : List ℕ) (f : ℕ) : ∀ m, (∀ j, j < m → P l j = false) →
    P l (srch l f m) = true → ∀ j, j < srch l f m → P l j = false := by
  induction f with
  | zero => intro m h _ j hj; exact h j hj
  | succ f ih =>
    intro m h hp j hj
    by_cases hm : P l m = true
    · have e : srch l (f+1) m = m := by simp [srch, hm]
      rw [e] at hj
      exact h j hj
    · have e : srch l (f+1) m = srch l f (m+1) := by simp [srch, hm]
      rw [e] at hp hj
      exact ih (m+1) (fun j' hj' => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h' | h'
        · exact h j' h'
        · subst h'; simpa using hm) hp j hj

def nextC (l : List ℕ) : ℕ := srch l 1000 0

theorem next_eq (l : List ℕ) (h : P l (nextC l) = true) : next l = nextC l := by
  have hmin := srch_min l 1000 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) h
  have hm : (0 < nextC l ∧ nextC l ∉ l ∧ 1 < Nat.gcd (nextC l) (partner l)) := by
    unfold P at h; exact of_decide_eq_true h
  unfold next
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · exact hm
  · refine le_csInf ⟨nextC l, hm⟩ ?_
    intro b hb
    rcases Nat.lt_or_ge b (nextC l) with hlt | hge
    · have h1 : P l b = true := by unfold P; exact decide_eq_true hb
      rw [hmin b hlt] at h1
      exact absurd h1 (by decide)
    · exact hge

def runC : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k+1, l => runC k (nextC l :: l)

def chk : ℕ → List ℕ → Bool
  | 0, _ => true
  | k+1, l => P l (nextC l) && chk k (nextC l :: l)

theorem terms_run : ∀ k j l, terms j = l → chk k l = true → terms (j + k) = runC k l := by
  intro k
  induction k with
  | zero => intro j l h _; rw [Nat.add_zero]; simp only [runC]; exact h
  | succ k ih =>
    intro j l h hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨hp, hc⟩ := hc
    have h1 : terms (j+1) = nextC l :: l := by
      show next (terms j) :: terms j = nextC l :: l
      rw [h, next_eq l hp]
    have := ih (j+1) (nextC l :: l) h1 hc
    rw [show j + (k+1) = (j+1) + k by omega]
    simp only [runC]
    exact this

theorem terms_eq (k : ℕ) (h : chk k [4,3,2,1] = true) : terms k = runC k [4,3,2,1] := by
  have := terms_run k 0 [4,3,2,1] (by simp [terms]) h
  rw [Nat.zero_add] at this
  exact this

theorem fix (n : ℕ) (hc : chk n [4,3,2,1] = true)
    (hv : (runC n [4,3,2,1]).reverse.getD (n-1) 0 = n) : a n = n := by
  unfold a
  rw [terms_eq n hc]
  exact hv

end OMA.A373860Aux

theorem OMA.solution : OMA.R_oeis_a373860_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a373860_R1_H2_R1.H2
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  show 1 ≤ n ∧ OMA.S_oeis_a373860.a n = n
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, OMA.A373860Aux.fix _ (by decide +kernel) (by decide +kernel)⟩
