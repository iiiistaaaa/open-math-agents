import OMAReductions.R_oeis_a282290_R1_H1_R1

namespace OMA.Aux282290
open OMA.S_oeis_a282290

def sqfB (n : ℕ) : Bool := (List.range (n+1)).all fun p => p < 2 || n % (p*p) != 0

theorem sqfB_sound (n : ℕ) (h : sqfB n = true) (hn : 0 < n) : Squarefree n := by
  intro x hx
  unfold sqfB at h
  rw [List.all_eq_true] at h
  match x, hx with
  | 0, hx =>
    have : n = 0 := by simpa using hx
    omega
  | 1, _ => exact isUnit_one
  | x+2, hx =>
    have hle : x + 2 ≤ n := Nat.le_of_dvd hn (dvd_trans (dvd_mul_right _ _) hx)
    have h3 := h (x+2) (List.mem_range.2 (by omega))
    have h2 : n % ((x+2)*(x+2)) ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h3
      rcases h3 with h3 | h3
      · omega
      · exact h3
    exact absurd (Nat.mod_eq_zero_of_dvd hx) h2

def L : List ℕ := [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169]

def check (m : ℕ) : Bool := L.any (fun u => decide (u ≤ m) && sqfB (m-u) && decide (1 < m-u))

theorem ppp_of_mem {u : ℕ} (h : u ∈ L) : IsPrimePow u ∧ ¬ u.Prime := by
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨2, 2, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2, 3, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨3, 2, (by norm_num : Nat.Prime 3).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2, 4, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨5, 2, (by norm_num : Nat.Prime 5).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨3, 3, (by norm_num : Nat.Prime 3).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2, 5, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨7, 2, (by norm_num : Nat.Prime 7).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2, 6, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨3, 4, (by norm_num : Nat.Prime 3).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨11, 2, (by norm_num : Nat.Prime 11).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨5, 3, (by norm_num : Nat.Prime 5).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨2, 7, (by norm_num : Nat.Prime 2).prime, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨13, 2, (by norm_num : Nat.Prime 13).prime, by norm_num, by norm_num⟩, by norm_num⟩

theorem pos_of (n u : ℕ) (hu : IsPrimePow u ∧ ¬ u.Prime) (hle : u ≤ n)
    (hs : sqfB (n-u) = true) (h1 : 1 < n-u) : 0 < a n := by
  unfold a
  rw [Finset.card_pos]
  refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
  exact ⟨hu, (⟨h1, sqfB_sound _ hs (by omega)⟩ : 1 < n - u ∧ Squarefree (n - u))⟩

end OMA.Aux282290

theorem OMA.solution : OMA.R_oeis_a282290_R1_H1_R1.H2 := by
  intro n h200 h8 h9
  have key : ∀ m, m < 201 → 10 ≤ m → OMA.Aux282290.check m = true := by decide +kernel
  have hc := key n (by omega) (by omega)
  unfold OMA.Aux282290.check at hc
  rw [List.any_eq_true] at hc
  obtain ⟨u, hu, h⟩ := hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact OMA.Aux282290.pos_of n u (OMA.Aux282290.ppp_of_mem hu) h.1.1 h.1.2 h.2
