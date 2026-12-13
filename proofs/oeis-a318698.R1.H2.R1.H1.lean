import OMAReductions.R_oeis_a318698_R1_H2_R1

namespace OMA.Aux318698
open OMA.S_oeis_a318698

lemma exists_elig (seen : Finset ℕ) (prev parity : ℕ) : ∃ x, eligible seen prev parity x := by
  obtain ⟨d, hd, hd10⟩ : ∃ d ∈ digits prev, d < 10 := by
    unfold digits
    split_ifs with h
    · exact ⟨0, by simp, by norm_num⟩
    · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.mpr h)
      exact ⟨d, hd, Nat.digits_lt_base (by norm_num) hd⟩
  refine ⟨parity % 2 + 10 * (d + 10 * (seen.sup id + 1)), ?_⟩
  unfold eligible shares
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    have : id (parity % 2 + 10 * (d + 10 * (seen.sup id + 1))) ≤ seen.sup id :=
      Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  · omega
  · refine ⟨d, hd, ?_⟩
    unfold digits
    rw [if_neg (by omega)]
    rw [Nat.digits_add 10 (by norm_num) (parity % 2) _ (by omega) (Or.inr (by omega)),
      Nat.digits_add 10 (by norm_num) d (seen.sup id + 1) hd10 (Or.inr (by omega))]
    simp

lemma next_not_mem (seen : Finset ℕ) (prev par : ℕ) : next seen prev par ∉ seen := by
  classical
  unfold next
  split_ifs with h'
  · first
      | exact (Nat.find_spec h').1
      | (convert (Nat.find_spec h').1)
  · exact absurd (exists_elig seen prev par) h'

lemma state_succ (s n : ℕ) : state s (n+1) =
    (next (state s n).2 (state s n).1 (n+1+s),
      insert (next (state s n).2 (state s n).1 (n+1+s)) (state s n).2) := by
  first
    | rfl
    | (rw [state]; done)
    | (rw [state]; generalize state s n = q; rcases q with ⟨v, seen⟩; rfl)

lemma mem_seen (s : ℕ) : ∀ n, ∀ m ≤ n, a s m ∈ (state s n).2 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    simp [a, state]
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n+1) with h | h
    · rw [state_succ]
      exact Finset.mem_insert_of_mem (ih m (by omega))
    · have : m = n+1 := by omega
      subst this
      unfold a
      rw [state_succ]
      exact Finset.mem_insert_self _ _

lemma succ_not_mem (s k : ℕ) : a s (k+1) ∉ (state s k).2 := by
  unfold a
  rw [state_succ]
  exact next_not_mem _ _ _

lemma inj (s : ℕ) : Function.Injective (a s) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have h1 := mem_seen s k i (by omega)
    rw [hij] at h1
    exact succ_not_mem s k h1
  · obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    have h1 := mem_seen s k j (by omega)
    rw [← hij] at h1
    exact succ_not_mem s k h1

end OMA.Aux318698

theorem OMA.solution : OMA.R_oeis_a318698_R1_H2_R1.H1 := by
  exact OMA.Aux318698.inj 1
