import OMAReductions.R_oeis_a154404_R1_H1_R1

namespace OMA.AuxA154404

open OMA.S_oeis_a154404

def isP (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || p % d != 0)

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  refine Nat.prime_def_lt'.mpr ⟨h2, fun m hm hmp hdvd => ?_⟩
  rcases h m hmp with h' | h'
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd hdvd)

def OkC (n s t c : ℕ) : Prop :=
  2 ≤ s ∧ s ≤ n + 1 ∧ 1 ≤ t ∧ t ≤ n ∧ Nat.fib s + c < n ∧
    isP (n - Nat.fib s - c) = true ∧ (n - Nat.fib s - c) % 2 = 1

instance (n s t c : ℕ) : Decidable (OkC n s t c) := by
  unfold OkC; infer_instance

theorem okc_sound {n s t c : ℕ} (h : OkC n s t c) (hc : catalan t = c) : 0 < a n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hp := isP_sound _ h6
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(n - Nat.fib s - c, s, t), ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, hp, Nat.odd_iff.mpr h7, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨by show n - Nat.fib s - c < n + 1; omega, ⟨h1, h2⟩, h3, h4⟩
  · show n - Nat.fib s - c + Nat.fib s + catalan t = n
    rw [hc]; omega

def ok (n : ℕ) : Bool :=
  (List.range 13).any fun s =>
    decide (OkC n s 1 1) || decide (OkC n s 2 2) || decide (OkC n s 3 5)

theorem ok_sound (n : ℕ) (h : ok n = true) : 0 < a n := by
  simp only [ok, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨s, -, h⟩ := h
  rcases h with (h | h) | h
  · exact okc_sound h catalan_one
  · exact okc_sound h catalan_two
  · exact okc_sound h catalan_three

end OMA.AuxA154404

theorem OMA.solution : OMA.R_oeis_a154404_R1_H1_R1.H2 := by
  intro n hn h4 h5
  have hall : (List.range 201).all (fun n => decide (n < 6) || OMA.AuxA154404.ok n) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have := hall n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · omega
  · exact OMA.AuxA154404.ok_sound n h
