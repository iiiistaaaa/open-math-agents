import OMAReductions.R_oeis_a391563_R1_H1_R1

namespace OMA.Aux391563

def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, k => if k = 0 then [] else (k % 10) :: dig f (k / 10)

theorem dig_eq (f : ℕ) : ∀ k, k < 10^f → dig f k = Nat.digits 10 k := by
  induction f with
  | zero => intro k h; simp at h; subst h; simp [dig]
  | succ f ih =>
    intro k h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [dig]
    · have h' : k / 10 < 10^f := by
        apply Nat.div_lt_of_lt_mul
        rw [pow_succ] at h
        linarith
      rw [Nat.digits_def' (by norm_num : 1 < 10) hk, ← ih (k/10) h']
      have hk0 : k ≠ 0 := by omega
      simp [dig, hk0]

def primeB (k : ℕ) : Bool :=
  decide (2 ≤ k) && (List.range 32).all (fun d => decide (d < 2) || decide (k < d*d) || decide (k % d ≠ 0))

theorem primeB_sound (k : ℕ) (hk : k < 1024) (h : primeB k = true) : k.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hm2 := hmp.two_le
  have hdvd := Nat.minFac_dvd k
  have hsq : k.minFac * k.minFac ≤ k := by nlinarith [hm]
  have hlt : k.minFac < 32 := by nlinarith
  have hmod : k % k.minFac = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact (Nat.dvd_iff_mod_eq_zero).1 hdvd
      | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have := hall k.minFac hlt
  generalize hs : k.minFac * k.minFac = s at this hsq
  generalize k.minFac = m at *
  omega

def chk (n r : ℕ) : Bool :=
  decide (Nat.ofDigits 10 (dig 3 r).reverse ≤ n) && primeB (n - Nat.ofDigits 10 (dig 3 r).reverse) && primeB r

theorem allB_true : (List.range 301).all (fun n => decide (n < 13) || (List.range 1000).any (chk n)) = true := by
  decide +kernel

end OMA.Aux391563

theorem OMA.solution : OMA.R_oeis_a391563_R1_H1_R1.H2 := by
  intro n h300 h12 hne
  have hall := OMA.Aux391563.allB_true
  rw [List.all_eq_true] at hall
  have := hall n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at this
  rcases this with h | ⟨r, hr, hc⟩
  · omega
  · simp only [OMA.Aux391563.chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hq, hp⟩, hrp⟩ := hc
    refine ⟨n - Nat.ofDigits 10 (OMA.Aux391563.dig 3 r).reverse, r,
      OMA.Aux391563.primeB_sound _ (by omega) hp,
      OMA.Aux391563.primeB_sound _ (by omega) hrp, ?_⟩
    rw [← OMA.Aux391563.dig_eq 3 r (lt_of_lt_of_le hr (by norm_num))]
    omega
