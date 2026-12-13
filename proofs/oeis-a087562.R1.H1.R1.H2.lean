import OMAReductions.R_oeis_a087562_R1_H1_R1

namespace OMA.AuxA087562
open OMA.S_oeis_a087562

theorem key (p n d : ℕ) (hp : 5 ≤ p) (hn : 5 ≤ n)
    (hd : ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime) (hd0 : 0 < d) : 30 ∣ d := by
  have A : ∀ k r : ℕ, 1 ≤ k → k ≤ n → 2 ≤ r → r ≤ 5 → r ∣ p + k * d → False := by
    intro k r hk hkn hr hr5 hdiv
    rcases (hd k hk hkn).eq_one_or_self_of_dvd r hdiv with h | h
    · omega
    · have : d ≤ k * d := by nlinarith
      omega
  have h2 : 2 ∣ d := by
    by_contra hc
    have : 2 ∣ p + 1 * d ∨ 2 ∣ p + 2 * d := by omega
    rcases this with h | h
    · exact A 1 2 (by norm_num) (by omega) (by norm_num) (by norm_num) h
    · exact A 2 2 (by norm_num) (by omega) (by norm_num) (by norm_num) h
  have h3 : 3 ∣ d := by
    by_contra hc
    have hx : d % 3 = 1 ∨ d % 3 = 2 := by omega
    have hy : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy | hy <;>
    first
    | exact A 1 3 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
    | exact A 2 3 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
    | exact A 3 3 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
  have h5 : 5 ∣ d := by
    by_contra hc
    have hx : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    have hy : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy <;>
    first
    | exact A 1 5 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
    | exact A 2 5 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
    | exact A 3 5 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
    | exact A 4 5 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
    | exact A 5 5 (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega)
  omega

theorem se_succ (n : ℕ) :
    stageEnd (n + 1) = stageEnd n + (n + 1) * nextDiff (stageEnd n) (n + 1) := by
  first
  | rfl
  | simp [stageEnd]

theorem nd_pos (p n d : ℕ) (h0 : 0 < d)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime) : 0 < nextDiff p n := by
  have hne : ({d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime}).Nonempty :=
    ⟨d, h0, h⟩
  unfold nextDiff
  exact (Nat.sInf_mem hne).1

theorem nd21 : nextDiff 2 1 = 1 := by
  apply le_antisymm
  · unfold nextDiff
    apply Nat.sInf_le
    refine ⟨by norm_num, fun k hk hk1 => ?_⟩
    interval_cases k
    norm_num
  · apply nd_pos 2 1 1 (by norm_num)
    intro k hk hk1
    interval_cases k
    norm_num

theorem se0 : stageEnd 0 = 2 := rfl

theorem se1 : stageEnd 1 = 3 := by
  rw [se_succ 0, se0]
  norm_num [nd21]

theorem se2 : 5 ≤ stageEnd 2 := by
  rw [se_succ 1, se1]
  show 5 ≤ 3 + 2 * nextDiff 3 2
  have : 0 < nextDiff 3 2 := by
    apply nd_pos 3 2 2 (by norm_num)
    intro k hk hk2
    interval_cases k <;> norm_num
  omega

theorem se_mono : Monotone stageEnd :=
  monotone_nat_of_le_succ (fun n => by rw [se_succ]; exact Nat.le_add_right _ _)

end OMA.AuxA087562

theorem OMA.solution : OMA.R_oeis_a087562_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a087562_R1_H1_R1.H2
  intro n hn h7
  have hp : 5 ≤ OMA.S_oeis_a087562.stageEnd (n - 1) :=
    le_trans OMA.AuxA087562.se2 (OMA.AuxA087562.se_mono (by omega : 2 ≤ n - 1))
  unfold OMA.S_oeis_a087562.stageDiff OMA.S_oeis_a087562.nextDiff
  by_cases hne : ({d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (OMA.S_oeis_a087562.stageEnd (n - 1) + k * d).Prime}).Nonempty
  · obtain ⟨h0, hk⟩ := Nat.sInf_mem hne
    exact OMA.AuxA087562.key _ _ _ hp (by omega) hk h0
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty]
    exact dvd_zero 30
