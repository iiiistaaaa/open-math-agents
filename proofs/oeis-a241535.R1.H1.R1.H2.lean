import OMAReductions.R_oeis_a241535_R1_H1_R1

namespace OMA.Aux241535

open OMA.S_oeis_a241535

def primeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range m).all (fun d => decide (d < 2) || m % d != 0)

def semiB (m : ℕ) : Bool :=
  (List.range m).any (fun p => m % p == 0 && primeB p && primeB (m / p))

def checkAll : Bool :=
  (List.range 601).all (fun n => (n % 2 != 0 || decide (n ≤ 22)) ||
    (List.range n).any (fun a => semiB a && semiB (n - a)))

theorem primeB_sound {m : ℕ} (h : primeB m = true) : m.Prime := by
  unfold primeB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, h⟩ := h
  have h2' : 2 ≤ m := of_decide_eq_true h2
  rw [Nat.prime_def_lt]
  refine ⟨h2', fun d hd hdvd => ?_⟩
  have hd' := h d (List.mem_range.2 hd)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hd'
  rcases hd' with h' | h'
  · interval_cases d
    · rw [zero_dvd_iff] at hdvd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h'

theorem semiB_sound {m : ℕ} (h : semiB m = true) : IsSemiprime m := by
  unfold semiB at h
  rw [List.any_eq_true] at h
  obtain ⟨p, -, hp⟩ := h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hmod, hp1⟩, hp2⟩ := hp
  exact ⟨p, m / p, primeB_sound hp1, primeB_sound hp2,
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩

theorem check : checkAll = true := by decide +kernel

end OMA.Aux241535

theorem OMA.solution : OMA.R_oeis_a241535_R1_H1_R1.H2 := by
  intro n h600 hs he h22 h26
  have hc := OMA.Aux241535.check
  unfold OMA.Aux241535.checkAll at hc
  rw [List.all_eq_true] at hc
  have := hc n (List.mem_range.2 (by omega))
  have hmod : n % 2 = 0 := Nat.even_iff.1 he
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at this
  rcases this with (h | h) | ⟨a, ha, h1, h2⟩
  · exact absurd hmod h
  · omega
  · refine ⟨a, n - a, OMA.Aux241535.semiB_sound h1, OMA.Aux241535.semiB_sound h2, ?_⟩
    have := List.mem_range.1 ha
    omega
