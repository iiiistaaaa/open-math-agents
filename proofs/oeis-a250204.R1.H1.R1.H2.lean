import OMAReductions.R_oeis_a250204_R1_H1_R1

namespace OMA.A250204Aux

def td : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, d => if n < d * d then true else if n % d = 0 then false else td fuel n (d + 2)

theorem td_spec (n : ℕ) : ∀ fuel d, td fuel n d = true → ∀ m, d ≤ m → m * m ≤ n → m % 2 = d % 2 → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h m hdm hmm hpar hdvd
    simp only [td] at h
    by_cases h1 : n < d * d
    · have hdd : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      exact (lt_irrefl n) (lt_of_lt_of_le h1 (hdd.trans hmm))
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with heq | hlt
        · subst heq
          exact h2 (by rcases hdvd with ⟨c, hc⟩; rw [hc]; exact Nat.mul_mod_right _ _)
        · exact ih (d + 2) h m (by omega) hmm (by omega) hdvd

def ptest (n : ℕ) : Bool := if 3 ≤ n ∧ n % 2 = 1 then td n n 3 else false

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  unfold ptest at h
  by_cases hc : 3 ≤ n ∧ n % 2 = 1
  · rw [if_pos hc] at h
    by_contra hp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have h2 := hmp.two_le
    have hdvd := Nat.minFac_dvd n
    have hodd : n.minFac % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n.minFac with h0 | h0
      · exfalso
        have h2n : 2 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hdvd
        omega
      · exact h0
    have h3 : 3 ≤ n.minFac := by omega
    rw [pow_two] at hsq
    exact td_spec n n 3 h n.minFac h3 hsq (by omega) hdvd
  · rw [if_neg hc] at h
    exact absurd h (by simp)

def findOK (n K : ℕ) : Bool := (List.range K).any (fun j => ptest (n * 6 ^ (j + 1) + 1))

theorem findOK_sound (n K : ℕ) (h : findOK n K = true) : ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime := by
  simp only [findOK, List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  exact ⟨j + 1, by omega, ptest_sound _ hj⟩

def allOK : Bool := (List.range 117).all (fun n => decide (n % 5 = 4 ∨ n < 2) || findOK n 14)

theorem allOK_true : allOK = true := by decide +kernel

theorem main_aux (n : ℕ) (h1 : 1 ≤ n) (h3 : n % 5 ≠ 4) (h4 : n ≤ 116) (h5 : n ≠ 1) :
    ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime := by
  have := (List.all_eq_true.1 allOK_true) n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · omega
  · exact findOK_sound n 14 h

end OMA.A250204Aux

theorem OMA.solution : OMA.R_oeis_a250204_R1_H1_R1.H2 := by
  intro n h1 h2 h3 h4 h5
  exact OMA.A250204Aux.main_aux n h1 h3 h4 h5
