import OMAReductions.R_oeis_a087811_R1_H1_R1

namespace OMA.AuxA087811

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if p < d * d then true else (p % d != 0) && noDiv p f (d+1)

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨h4, h5⟩ := h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt'
      · subst heq
        exact h4 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d+1) h5 m hlt' (by omega) h3 hdvd

theorem prime_of_noDiv (p : ℕ) (hp : 2 ≤ p) (hle : p ≤ 40000)
    (h : noDiv p 200 2 = true) : p.Prime := by
  by_contra hnp
  have h1 := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have h2 := Nat.minFac_dvd p
  have h3 := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have h4 : p.minFac ≤ 200 := by nlinarith
  exact noDiv_sound p 200 2 h p.minFac h3 (by omega) (by nlinarith) h2

def findP (a : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => noDiv (a+k) 200 2 || findP a k

theorem findP_sound (a : ℕ) : ∀ k, findP a k = true → ∃ j < k, noDiv (a+j) 200 2 = true := by
  intro k
  induction k with
  | zero => intro h; simp [findP] at h
  | succ k ih =>
    intro h
    simp only [findP, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, by omega, h⟩
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, by omega, hj'⟩

theorem check : ∀ n < 201, 1 < n → findP (n*(n-1)+1) (n-1) = true := by
  decide +kernel

end OMA.AuxA087811

theorem OMA.solution : OMA.R_oeis_a087811_R1_H1_R1.H1 := by
  intro n h200 h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  obtain ⟨j, hj, hp⟩ := OMA.AuxA087811.findP_sound _ _ (OMA.AuxA087811.check (m+1) (by omega) h1)
  simp only [hm] at hp hj ⊢
  refine ⟨(m+1)*m+1+j, OMA.AuxA087811.prime_of_noDiv _ (by nlinarith) (by nlinarith) hp, by nlinarith, by nlinarith⟩
