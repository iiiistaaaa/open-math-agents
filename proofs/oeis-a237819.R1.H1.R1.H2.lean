import OMAReductions.R_oeis_a237819_R1_H1_R1

namespace OMA.Aux237819

def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 32).all (fun m => decide (m < 2) || decide (p < m * m) || (p % m != 0))

lemma primeB_sound (p : ℕ) (hp : p < 1024) (h : primeB p = true) : p.Prime := by
  unfold primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hm2 := hmp.two_le
  have hdvd := Nat.minFac_dvd p
  have hlt : Nat.minFac p < 32 := by nlinarith
  have := hall _ hlt
  rcases this with (h | h) | h
  · omega
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

def chk (n : ℕ) : Bool :=
  [2, 3, 5, 11, 23, 29].any (fun q => (List.range (2 * q + 1)).any
    (fun k => decide (q * q + k < n) && primeB (n - (q * q + k))))

lemma chk_sound (n : ℕ) (hn : n ≤ 1005) (h : chk n = true) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime := by
  simp only [chk, List.any_eq_true, List.mem_cons, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.not_mem_nil, or_false] at h
  obtain ⟨q, hq, k, hk, hlt, hpr⟩ := h
  have hq4 : 4 ≤ q * q := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨n - (q * q + k), primeB_sound _ (by omega) hpr, by omega, ?_⟩
  have hs : Nat.sqrt (n - (n - (q * q + k))) = q := by
    have e : n - (n - (q * q + k)) = q * q + k := by omega
    rw [e]
    apply le_antisymm
    · have : Nat.sqrt (q * q + k) < q + 1 := Nat.sqrt_lt.2 (by nlinarith)
      omega
    · exact Nat.le_sqrt.2 (by omega)
  rw [hs]
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem tab : ∀ n, n < 1006 → 6 < n → chk n = true := by decide +kernel

end OMA.Aux237819

theorem OMA.solution : OMA.R_oeis_a237819_R1_H1_R1.H2 := by
  intro n h5 h1005 h6
  exact OMA.Aux237819.chk_sound n h1005 (OMA.Aux237819.tab n (by omega) (by omega))
