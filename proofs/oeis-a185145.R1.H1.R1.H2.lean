import OMAReductions.R_oeis_a185145_R1_H1_R1

namespace OMA.A185145Aux

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f+1 => if p < d * d then true else if p % d = 0 then false else noDiv p (d+1) f

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p d f = true → ∀ m, d ≤ m → m ∣ p → m * m ≤ p → False
  | 0, d, h => by simp [noDiv] at h
  | f+1, d, h => by
    intro m hdm hmp hmm
    rw [noDiv] at h
    by_cases h1 : p < d * d
    · have := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · rw [if_pos h2] at h
        exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases hdm.eq_or_lt with heq | hlt
        · subst heq
          exact h2 (Nat.mod_eq_zero_of_dvd hmp)
        · exact noDiv_sound p f (d+1) h m hlt hmp hmm

def pb (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p 2 20000

theorem pb_sound (p : ℕ) (h : pb p = true) : p.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hd⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hmin : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  rw [pow_two] at hm
  exact noDiv_sound p _ 2 hd p.minFac hmin (Nat.minFac_dvd p) hm

def check (n s : ℕ) : Bool := pb (s - 1) && pb (s + 1) && pb (n * s - 1) && pb (n * s + 1)

theorem check_sound (n s : ℕ) (h : check n s = true) :
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  exact ⟨pb_sound _ a, pb_sound _ b, pb_sound _ c, pb_sound _ d⟩

def search (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | s, f+1 => check n s || search n (s+1) f

theorem search_sound (n : ℕ) : ∀ f s, search n s f = true → ∃ t, check n t = true
  | 0, s, h => by simp [search] at h
  | f+1, s, h => by
    simp only [search, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨s, h⟩
    · exact search_sound n f (s+1) h

theorem allOK : (List.range' 2 199).all (fun n => search n 0 1000000) = true := by
  decide +kernel

end OMA.A185145Aux

theorem OMA.solution : OMA.R_oeis_a185145_R1_H1_R1.H2 := by
  intro n h200 h1 hn1
  have hall := OMA.A185145Aux.allOK
  rw [List.all_eq_true] at hall
  have hmem : n ∈ List.range' 2 199 := by
    first
      | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
      | exact List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩
      | (simp only [List.mem_range'_1]; omega)
      | (simp only [List.mem_range']; exact ⟨n - 2, by omega, by omega⟩)
  obtain ⟨s, hs⟩ := OMA.A185145Aux.search_sound n _ 0 (hall n hmem)
  exact ⟨s, OMA.A185145Aux.check_sound n s hs⟩
