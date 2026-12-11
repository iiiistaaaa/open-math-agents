import OMAReductions.R_oeis_a065382_R1_H1_R1

namespace OMA.Aux065382

def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 180).all (fun m => decide (2 ≤ m → m * m ≤ p → p % m ≠ 0))

theorem pb_sound (p : ℕ) (h : pb p = true) (hp : p < 32400) : Nat.Prime p := by
  unfold pb at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have h2' : 2 ≤ p := of_decide_eq_true h2
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hd := Nat.minFac_dvd p
  have hm2 := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hsq' : p.minFac * p.minFac ≤ p := by nlinarith [hsq]
  have hlt : p.minFac < 180 := by nlinarith
  have hmod := Nat.mod_eq_zero_of_dvd hd
  have := List.all_eq_true.mp hall p.minFac (List.mem_range.mpr hlt)
  have this' := of_decide_eq_true this
  exact this' hm2 hsq' hmod

def good (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun k => pb (n * (n + 1) / 2 + 1 + k))

theorem check : ((List.range 251).all (fun n => decide (n < 2) || good n)) = true := by
  decide +kernel

end OMA.Aux065382

theorem OMA.solution : OMA.R_oeis_a065382_R1_H1_R1.H2 := by
  intro n hn h250 hne1
  have hall := List.all_eq_true.mp OMA.Aux065382.check n (List.mem_range.mpr (by omega))
  have hg : OMA.Aux065382.good n = true := by
    rw [Bool.or_eq_true] at hall
    rcases hall with h | h
    · have := of_decide_eq_true h
      omega
    · exact h
  obtain ⟨k, hk, hpb⟩ := List.any_eq_true.mp hg
  have hk' := List.mem_range.mp hk
  have hT1 : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
  have hT : n * (n + 1) / 2 < 32100 := by
    apply (Nat.div_lt_iff_lt_mul (by norm_num)).2
    nlinarith
  refine ⟨n * (n + 1) / 2 + 1 + k, OMA.Aux065382.pb_sound _ hpb ?_, ?_, ?_⟩
  · generalize n * (n + 1) / 2 = T at hT ⊢
    omega
  · generalize n * (n + 1) / 2 = T at hT ⊢
    omega
  · rw [hT1]
    generalize n * (n + 1) / 2 = T at hT ⊢
    omega
