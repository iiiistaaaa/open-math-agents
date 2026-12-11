import OMAReductions.R_oeis_a360930_R1_H1_R1

namespace OMA.Aux360930

def sf (n : ℕ) : Bool :=
  (List.range 880).any (fun d => decide (2 ≤ d) && decide (d < n) && decide (n % d = 0))

theorem sf_np {n : ℕ} (h : sf n = true) : ¬ n.Prime := by
  intro hp
  simp only [sf, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, -, ⟨h2, hlt⟩, hmod⟩ := h
  have hd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 880).all
    (fun d => decide (d < 2) || decide (n < d * d) || decide (n % d ≠ 0))

theorem isPB_prime {n : ℕ} (hn : n < 774400) (h : isPB n = true) : n.Prime := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hdvd := Nat.minFac_dvd n
  rw [pow_two] at hsq
  have hlt : n.minFac < 880 := by
    by_contra hc
    push_neg at hc
    have : 880 * 880 ≤ n.minFac * n.minFac := Nat.mul_le_mul hc hc
    omega
  rcases hall _ hlt with (h | h) | h
  · omega
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h

def check (q : ℕ) : Bool :=
  !(decide (2 ≤ q)) || sf q || sf (772277 - q * (q - 1))

theorem key : (List.range 880).all check = true := by decide +kernel

theorem key2 : (List.range 880).any
    (fun q => isPB q && isPB (772279 - q * (q - 1)) && decide (q * (q - 1) ≤ 772279)) = true := by
  decide +kernel

end OMA.Aux360930

theorem OMA.solution : OMA.R_oeis_a360930_R1_H1_R1.H1 := by
  open OMA.Aux360930 in
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    have hq2 := hq.two_le
    have hqlt : q < 880 := by
      by_contra h
      push_neg at h
      have : 880 * 879 ≤ q * (q - 1) := Nat.mul_le_mul h (by omega)
      omega
    have hc := List.all_eq_true.mp key q (List.mem_range.mpr hqlt)
    have hp' : p = 772277 - q * (q - 1) := by omega
    simp only [check, Bool.or_eq_true] at hc
    rcases hc with (h | h) | h
    · simp at h <;> omega
    · exact sf_np h hq
    · exact sf_np h (hp' ▸ hp)
  · intro n _ _ _ hn
    subst hn
    have hex := key2
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hex
    obtain ⟨q, hq, ⟨hqp, hpp⟩, hle⟩ := hex
    exact ⟨772279 - q * (q - 1), q, isPB_prime (by omega) hpp, isPB_prime (by omega) hqp, by omega⟩
