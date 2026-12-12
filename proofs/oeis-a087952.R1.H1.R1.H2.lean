import OMAReductions.R_oeis_a087952_R1_H1_R1

namespace A087952Aux

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, d => if p < d * d then true else if p % d = 0 then false else noDiv p fuel (d+1)

theorem noDiv_sound (p : ℕ) : ∀ fuel d, noDiv p fuel d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p
  | 0, d, h => by simp [noDiv] at h
  | fuel+1, d, h => by
    intro m hdm hmm hdvd
    unfold noDiv at h
    split_ifs at h with h1 h2
    · exact absurd hmm (not_le.mpr (lt_of_lt_of_le h1 (Nat.mul_le_mul hdm hdm)))
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDiv_sound p fuel (d+1) h m hlt hmm hdvd

def isP (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p 400 2

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hn⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  exact noDiv_sound p 400 2 hn _ hmp.two_le (by simpa [pow_two] using hm) (Nat.minFac_dvd p)

def checkN (n : ℕ) : Bool :=
  (List.range n).any (fun k => decide (n ^ 2 < (n + k) * n + 1) && decide ((n + k) * n + 1 < 2 * n ^ 2) && isP ((n + k) * n + 1))

def allOK : Bool := (List.range 251).all (fun n => decide (n ≤ 2) || checkN n)

theorem allOK_true : allOK = true := by decide +kernel

theorem checkN_sound (n : ℕ) (h : checkN n = true) (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  simp only [checkN, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, hk⟩ := h
  refine ⟨(n + k) * n + 1, isP_sound _ hk.2, ?_, hk.1.1, hk.1.2⟩
  rw [Nat.add_comm ((n + k) * n) 1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]

end A087952Aux

theorem OMA.solution : OMA.R_oeis_a087952_R1_H1_R1.H2 := by
  intro n h250 h1 h2
  have hall := A087952Aux.allOK_true
  simp only [A087952Aux.allOK, List.all_eq_true, List.mem_range] at hall
  have hn := hall n (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hn
  rcases hn with hn | hn
  · omega
  · exact A087952Aux.checkN_sound n hn h1
