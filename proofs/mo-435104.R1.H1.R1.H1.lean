import OMAReductions.R_mo_435104_R1_H1_R1

namespace OMA.Aux435104
open OMA.S_mo_435104

theorem entries_zero01 : entries 0 0 = 0 ∧ entries 0 1 = 1 := by
  refine ⟨?_, ?_⟩ <;> (unfold entries; rw [Nat.binaryRec_zero]; simp)

theorem entries01 (n : ℕ) : entries n 0 = 0 ∧ entries n 1 = 1 := by
  refine Nat.binaryRec (motive := fun n => entries n 0 = 0 ∧ entries n 1 = 1) entries_zero01 ?_ n
  intro b m ih
  show entries (Nat.bit b m) 0 = 0 ∧ entries (Nat.bit b m) 1 = 1
  by_cases hm : m = 0 ∧ b = false
  · obtain ⟨rfl, rfl⟩ := hm
    have : Nat.bit false 0 = 0 := rfl
    rw [this]
    exact entries_zero01
  · have h : m = 0 → b = true := by
      intro h0
      cases b
      · exact absurd ⟨h0, rfl⟩ hm
      · rfl
    have e : entries (Nat.bit b m) =
        (if b then fun (k : ℕ) => (k:ℚ) * entries m k + entries m (k-1) else evenRow (entries m)) := by
      unfold entries
      rw [Nat.binaryRec_eq]
      all_goals first | rfl | exact Or.inr h | exact h
    rw [e]
    cases b <;> simp [ih.1, ih.2, evenRow]

theorem H_zero (n : ℕ) : H n 0 = 0 := by
  simp [H, wordSum]

theorem H_one (n : ℕ) : H n 1 = 1 := by
  unfold H wordSum
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [marks, pathWeight]
  · intro u _ hu
    have hm : marks u ≠ 0 := by
      intro h0
      apply hu
      funext i
      unfold marks at h0
      have h1 := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ _)
      show u i = false
      cases hui : u i
      · rfl
      · rw [hui] at h1; simp at h1
    simp [hm]
  · simp

end OMA.Aux435104

theorem OMA.solution : OMA.R_mo_435104_R1_H1_R1.H1 := by
  intro n k _ hk1
  subst hk1
  show OMA.S_mo_435104.entries n 1 = ((1 * OMA.S_mo_435104.H n 1 + OMA.S_mo_435104.H n 0 : ℕ) : ℚ)
  rw [OMA.Aux435104.H_one, OMA.Aux435104.H_zero, (OMA.Aux435104.entries01 n).2]
  norm_num
