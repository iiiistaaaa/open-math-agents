import OMAReductions.R_oeis_a258141_R1_H1_R1

namespace OMA.Aux258141

def isP (m : ℕ) : Bool := decide (2 ≤ m) && (List.range m).all (fun d => decide (d < 2) || m % d != 0)

def check (n : ℕ) : Bool :=
  (List.range 6).any (fun r => [2, 5, 7, 13].any (fun p => decide (p * p ≤ n + r) && isP (n + r - p * p)))

theorem isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun d hd hdvd => ?_⟩
  by_cases hd2 : d < 2
  · interval_cases d
    · rw [Nat.zero_dvd] at hdvd; omega
    · rfl
  · have hm : m % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h' := hall d hd
    simp [hd2, hm] at h'

theorem check_sound (n : ℕ) (h : check n = true) : ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
    n + r = p ^ 2 + q := by
  simp only [check, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, p, hp, hle, hq⟩ := h
  have hp' : p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by simpa using hp
  refine ⟨r, by omega, p, n + r - p * p, ?_, isP_sound _ hq, ?_, ?_⟩
  · rcases hp' with rfl | rfl | rfl | rfl <;> norm_num
  · rcases hp' with rfl | rfl | rfl | rfl <;> norm_num
  · rw [sq]; omega

end OMA.Aux258141

theorem OMA.solution : OMA.R_oeis_a258141_R1_H1_R1.H2 := by
  intro n h250 hn h1
  have hall : (List.range 249).all (fun k => OMA.Aux258141.check (k + 2)) = true := by decide +kernel
  rw [List.all_eq_true] at hall
  have h' : OMA.Aux258141.check (n - 2 + 2) = true := hall (n - 2) (by rw [List.mem_range]; omega)
  rw [show n - 2 + 2 = n by omega] at h'
  exact OMA.Aux258141.check_sound n h'
