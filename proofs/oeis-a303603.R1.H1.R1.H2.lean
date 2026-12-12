import OMAReductions.R_oeis_a303603_R1_H1_R1

namespace OMA.A303603aux

def pr (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || decide (n % d ≠ 0))

theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : 2 ≤ n := of_decide_eq_true h1
  rw [Nat.prime_def_lt]
  refine ⟨h1', fun m hm hd => ?_⟩
  have h3 := h2 m (List.mem_range.mpr hm)
  rw [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · have h3' : m < 2 := of_decide_eq_true h3
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · have := Nat.eq_zero_of_zero_dvd hd
      omega
    · rfl
  · have h3' : n % m ≠ 0 := of_decide_eq_true h3
    exact absurd (Nat.mod_eq_zero_of_dvd hd) h3'

def good (n : ℕ) : Bool :=
  decide (n < 5) || (List.range n).any (fun p => pr p && pr (2 * n - p))

theorem all_good_list : (List.range 301).all good = true := by
  decide +kernel

theorem all_good (n : ℕ) (h : n < 301) : good n = true := by
  have := all_good_list
  rw [List.all_eq_true] at this
  exact this n (List.mem_range.mpr h)

end OMA.A303603aux

theorem OMA.solution : OMA.R_oeis_a303603_R1_H1_R1.H2 := by
  intro n h300 h4 hne
  have hg := OMA.A303603aux.all_good n (by omega)
  unfold OMA.A303603aux.good at hg
  rw [Bool.or_eq_true] at hg
  rcases hg with hg | hg
  · have : n < 5 := of_decide_eq_true hg
    omega
  rw [List.any_eq_true] at hg
  obtain ⟨p, hp, hpq⟩ := hg
  rw [List.mem_range] at hp
  rw [Bool.and_eq_true] at hpq
  exact ⟨p, 2 * n - p, OMA.A303603aux.pr_sound hpq.1, OMA.A303603aux.pr_sound hpq.2, by omega, by omega⟩
