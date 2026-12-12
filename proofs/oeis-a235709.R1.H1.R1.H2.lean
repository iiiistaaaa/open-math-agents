import OMAReductions.R_oeis_a235709_R1_H1_R1

namespace OMA.A235709Aux

def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)

def isQRB (a p : ℕ) : Bool :=
  a % p != 0 && (List.range p).any (fun x => x ^ 2 % p == a % p)

def good (p : ℕ) : Bool :=
  (List.range p).any (fun q => isPrimeB q && isQRB (2 ^ q - 1) p)

theorem isPrimeB_of_prime {n : ℕ} (h : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨decide_eq_true h.two_le, fun d hd => ?_⟩
  have hdn : d < n := List.mem_range.mp hd
  by_cases h2 : d < 2
  · simp [h2]
  · have hnd : n % d ≠ 0 := by
      intro h0
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega
    simp [h2, hnd]

theorem prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have h2' : 2 ≤ n := of_decide_eq_true h2
  rw [Nat.prime_def_lt]
  refine ⟨h2', fun m hm hdvd => ?_⟩
  have hthis := hall m (List.mem_range.mpr hm)
  have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hm2 : m < 2 := by simpa [hmod] using hthis
  interval_cases m
  · rw [zero_dvd_iff] at hdvd; omega
  · rfl

theorem qr_of_isQRB {a p : ℕ} (h : isQRB a p = true) :
    OMA.S_oeis_a235709.IsQuadraticResidue a p := by
  unfold isQRB at h
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨h1, x, _, hx2⟩ := h
  refine ⟨fun hd => ?_, x, ?_⟩
  · have h0 : a % p = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [h0] at h1
  · have hh : x ^ 2 % p = a % p := by simpa using hx2
    exact hh

theorem check :
    (List.range 701).all
      (fun p => decide (p ≤ 7) || p == 11 || !isPrimeB p || good p) = true := by
  decide +kernel

end OMA.A235709Aux

theorem OMA.solution : OMA.R_oeis_a235709_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a235709_R1_H1_R1.H2
  intro p h700 hp h7 h11
  have hc := OMA.A235709Aux.check
  rw [List.all_eq_true] at hc
  have hthis : (decide (p ≤ 7) || p == 11 || !OMA.A235709Aux.isPrimeB p
      || OMA.A235709Aux.good p) = true := hc p (List.mem_range.mpr (by omega))
  have hpB := OMA.A235709Aux.isPrimeB_of_prime hp
  cases hg : OMA.A235709Aux.good p
  · rw [hg, hpB] at hthis
    have hor : p ≤ 7 ∨ p = 11 := by simpa using hthis
    exfalso
    omega
  · unfold OMA.A235709Aux.good at hg
    simp only [List.any_eq_true, Bool.and_eq_true] at hg
    obtain ⟨q, hq, hq1, hq2⟩ := hg
    exact ⟨q, OMA.A235709Aux.prime_of_isPrimeB hq1, List.mem_range.mp hq,
      OMA.A235709Aux.qr_of_isQRB hq2⟩
