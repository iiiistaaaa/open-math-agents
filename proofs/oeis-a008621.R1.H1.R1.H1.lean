import OMAReductions.R_oeis_a008621_R1_H1_R1

namespace OMA.A008621Aux

def chk (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => if p < d*d then true else (p % d != 0 && chk p f (d+1))

theorem chk_sound (p : ℕ) : ∀ f d, chk p f d = true → (∀ m, 2 ≤ m → m < d → ¬ m ∣ p) →
    ∀ m, 2 ≤ m → m < p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [chk] at h
  | succ f ih =>
    intro d h hd
    unfold chk at h
    split_ifs at h with hlt
    · intro m hm2 hmp hdvd
      by_cases hmd : m < d
      · exact hd m hm2 hmd hdvd
      · obtain ⟨k, hk⟩ := hdvd
        have hk2 : 2 ≤ k := by
          rcases Nat.lt_or_ge k 2 with h' | h'
          · interval_cases k <;> omega
          · exact h'
        by_cases hkd : k < d
        · exact hd k hk2 hkd ⟨m, by rw [hk, Nat.mul_comm]⟩
        · have hle : d * d ≤ m * k := Nat.mul_le_mul (by omega) (by omega)
          rw [← hk] at hle
          exact absurd hlt (Nat.not_lt.mpr hle)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      apply ih (d+1) h.2
      intro m hm2 hmd hdvd
      rcases Nat.lt_or_ge m d with h' | h'
      · exact hd m hm2 h' hdvd
      · have hmd' : m = d := by omega
        subst hmd'
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)

theorem prime_of_chk (p : ℕ) (h2 : 2 ≤ p) (h : chk p 300 2 = true) : p.Prime := by
  refine Nat.prime_def_lt.mpr ⟨h2, fun m hm hdvd => ?_⟩
  rcases Nat.lt_or_ge m 2 with h' | h'
  · interval_cases m
    · rw [Nat.zero_dvd] at hdvd; omega
    · rfl
  · exact absurd hdvd (chk_sound p 300 2 h (fun m h1 h3 => absurd h3 (by omega)) m h' hm)

def good (n : ℕ) : Bool :=
  (List.range n).any fun i =>
    decide (n*(n-1)+1+i < n^2) && (decide (2 ≤ n*(n-1)+1+i) && chk (n*(n-1)+1+i) 300 2)

theorem good_sound (n : ℕ) (h : good n = true) : ∃ p : ℕ, p.Prime ∧ n*(n-1) < p ∧ p < n^2 := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  exact ⟨_, prime_of_chk _ hi.2.1 hi.2.2,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _), hi.1⟩

def allGood : ℕ → Bool
  | 0 => true
  | k+1 => (decide (k+1 < 2) || good (k+1)) && allGood k

theorem allGood_sound : ∀ N, allGood N = true → ∀ n, 2 ≤ n → n ≤ N → good n = true
  | 0, _, n, h2, hn => absurd hn (by omega)
  | N+1, h, n, h2, hn => by
    simp only [allGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge n (N+1) with h' | h'
    · exact allGood_sound N h.2 n h2 (by omega)
    · have hn' : n = N+1 := by omega
      subst hn'
      rcases h.1 with h'' | h''
      · omega
      · exact h''

end OMA.A008621Aux

theorem OMA.solution : OMA.R_oeis_a008621_R1_H1_R1.H1 := by
  intro n hn h1
  exact OMA.A008621Aux.good_sound n
    (OMA.A008621Aux.allGood_sound 300 (by decide +kernel) n h1 hn)
