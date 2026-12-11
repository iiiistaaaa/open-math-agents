import OMAReductions.R_oeis_a059965_R1_H1_R1

namespace OMA.A059965Aux

def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

def chk (m : ℕ) : Bool :=
  (List.range m).any (fun q => isP q && isP (m - q))

theorem isP_sound {n : ℕ} (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h2, h⟩ := h
  have h2' : 2 ≤ n := of_decide_eq_true h2
  rw [Nat.prime_def_lt]
  refine ⟨h2', fun m hm hdvd => ?_⟩
  have h' := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  have h'' := of_decide_eq_true h'
  rcases h'' with h3 | h3
  · interval_cases m
    · rw [Nat.zero_dvd] at hdvd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h3

theorem chk_sound {m : ℕ} (h : chk m = true) :
    ∃ q, q < m ∧ isP q = true ∧ isP (m - q) = true := by
  unfold chk at h
  obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at hq2
  exact ⟨q, List.mem_range.mp hq, hq2.1, hq2.2⟩

theorem key : ∀ m < 249, m % 2 = 0 → 4 ≤ m → chk m = true := by
  decide +kernel

end OMA.A059965Aux

theorem OMA.solution : OMA.R_oeis_a059965_R1_H1_R1.H2 := by
  intro n h250 h5 h6
  by_cases hn : n % 2 = 0
  · obtain ⟨q, hqm, hq1, hq2⟩ :=
      OMA.A059965Aux.chk_sound (OMA.A059965Aux.key (n - 2) (by omega) (by omega) (by omega))
    have hp1 := OMA.A059965Aux.isP_sound hq1
    have hp2 := OMA.A059965Aux.isP_sound hq2
    exact ⟨2, q, n - 2 - q, Nat.prime_two, hp1, hp2, by omega⟩
  · obtain ⟨q, hqm, hq1, hq2⟩ :=
      OMA.A059965Aux.chk_sound (OMA.A059965Aux.key (n - 3) (by omega) (by omega) (by omega))
    have hp1 := OMA.A059965Aux.isP_sound hq1
    have hp2 := OMA.A059965Aux.isP_sound hq2
    exact ⟨3, q, n - 3 - q, Nat.prime_three, hp1, hp2, by omega⟩
