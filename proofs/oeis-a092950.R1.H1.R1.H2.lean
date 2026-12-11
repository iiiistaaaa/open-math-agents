import OMAReductions.R_oeis_a092950_R1_H1_R1

namespace OMA.Aux92950
open OMA.S_oeis_a092950

def chk (m : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => chk m d && decide (d+1 < 2 ∨ m < (d+1)*(d+1) ∨ m % (d+1) ≠ 0)

theorem chk_sound (m : ℕ) : ∀ b, chk m b = true → ∀ d, 2 ≤ d → d ≤ b → d * d ≤ m → ¬ d ∣ m := by
  intro b
  induction b with
  | zero => intro _ d h1 h2; exfalso; omega
  | succ b ih =>
    intro h d h1 h2 hdd
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hA, hB⟩ := h
    rcases Nat.lt_or_ge d (b+1) with hd | hd
    · exact ih hA d h1 (by omega) hdd
    · have hdb : d = b+1 := by omega
      subst hdb
      intro hdvd
      rcases hB with h3 | h3 | h3
      · omega
      · exact absurd (lt_of_lt_of_le h3 hdd) (lt_irrefl _)
      · exact h3 (Nat.mod_eq_zero_of_dvd hdvd)

def primeB (m : ℕ) : Bool := decide (2 ≤ m) && decide (m < 302*302) && chk m 301

theorem primeB_sound (m : ℕ) (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, hc⟩ := h
  by_contra hp
  have hm1 : m ≠ 1 := by omega
  have hpf := Nat.minFac_prime hm1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
  have hsq2 : m.minFac * m.minFac ≤ m := by
    have := hsq
    rw [sq] at this
    exact this
  have hle : m.minFac ≤ 301 := by
    by_contra hc'
    have hc2 : 302 ≤ m.minFac := by omega
    have : 302*302 ≤ m.minFac * m.minFac := Nat.mul_le_mul hc2 hc2
    omega
  exact chk_sound m 301 hc m.minFac hpf.two_le hle hsq2 (Nat.minFac_dvd m)

def search (n : ℕ) : ℕ → Bool
  | 0 => primeB (seqVal n 0)
  | j+1 => search n j || primeB (seqVal n (j+1))

theorem search_sound (n : ℕ) : ∀ f, search n f = true → ∃ j, j ≤ f ∧ (seqVal n j).Prime := by
  intro f
  induction f with
  | zero =>
    intro h
    simp only [search] at h
    exact ⟨0, le_refl _, primeB_sound _ h⟩
  | succ f ih =>
    intro h
    simp only [search, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, hj, hp⟩ := ih h
      exact ⟨j, by omega, hp⟩
    · exact ⟨f+1, le_refl _, primeB_sound _ h⟩

def allB : ℕ → Bool
  | 0 => true
  | n+1 => allB n && (decide (n+1 < 3) || search (n+1) (2*n))

theorem allB_sound : ∀ N, allB N = true → ∀ n, n ≤ N → 3 ≤ n → search n (2*(n-1)) = true := by
  intro N
  induction N with
  | zero => intro _ n h1 h2; exfalso; omega
  | succ N ih =>
    intro h n hn h3
    simp only [allB, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hA, hB⟩ := h
    rcases Nat.lt_or_ge n (N+1) with hl | hl
    · exact ih hA n (by omega) h3
    · have hnN : n = N+1 := by omega
      subst hnN
      rcases hB with h2 | h2
      · have := of_decide_eq_true h2
        omega
      · rw [show N+1-1 = N by omega]
        exact h2

end OMA.Aux92950

theorem OMA.solution : OMA.R_oeis_a092950_R1_H1_R1.H2 := by
  intro n h300 h2n hne
  have hall : OMA.Aux92950.allB 300 = true := by decide +kernel
  obtain ⟨j, hj, hp⟩ := OMA.Aux92950.search_sound n _ (OMA.Aux92950.allB_sound 300 hall n h300 (by omega))
  exact ⟨j, hj, hp⟩
