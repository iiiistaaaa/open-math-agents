import OMAReductions.R_oeis_a309121_R1_H1_R1

namespace OMA.A309121aux

def chk (n : ℕ) : Bool :=
  (List.range 150).all (fun d => decide (d < 2) || decide (n < d * d) || (n % d != 0))

theorem prime_of_chk (n : ℕ) (h2 : 2 ≤ n) (hn : n < 22500) (h : chk n = true) : n.Prime := by
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hm2 : n.minFac * n.minFac ≤ n := by simpa [pow_two] using hm
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have h2m := hmp.two_le
  have hdvd := Nat.minFac_dvd n
  have hmod : n % n.minFac = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact (Nat.dvd_iff_mod_eq_zero ..).1 hdvd
      | simpa [Nat.dvd_iff_mod_eq_zero] using hdvd
  have hlt : n.minFac < 150 := by
    by_contra hc
    push_neg at hc
    nlinarith
  simp only [chk, List.all_eq_true, List.mem_range] at h
  have := h n.minFac hlt
  rw [hmod] at this
  simp at this
  rcases this with h' | h'
  · omega
  · exact absurd hm2 (not_le.mpr h')

theorem key : ∀ j, j < 201 → 2 ≤ j → ∃ k, k < j + 2 ∧
    2 ≤ (j ^ 2 + 3 * j - 2) / 2 + k ∧ (j ^ 2 + 3 * j - 2) / 2 + k < 22500 ∧
    (j ^ 2 + 3 * j - 2) / 2 + k ≤ j * (j + 5) / 2 ∧
    chk ((j ^ 2 + 3 * j - 2) / 2 + k) = true := by
  decide +kernel

end OMA.A309121aux

theorem OMA.solution : OMA.R_oeis_a309121_R1_H1_R1.H2 := by
  intro j h1 h200 hne
  obtain ⟨k, _, h2, hlt, hle, hc⟩ := OMA.A309121aux.key j (by omega) (by omega)
  exact ⟨_, OMA.A309121aux.prime_of_chk _ h2 hlt hc, Nat.le_add_right _ _, hle⟩
