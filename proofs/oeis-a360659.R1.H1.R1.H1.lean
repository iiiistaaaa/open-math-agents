import OMAReductions.R_oeis_a360659_R1_H1_R1

namespace OMA.Aux360659
open OMA.S_oeis_a360659

lemma val_eq (s : ℕ → ℤ) (k : ℕ) : val s k = k.factorization.prod (fun p e => s p ^ e) := by
  unfold val Finsupp.prod
  rw [Nat.support_factorization]

lemma val_mul (s : ℕ → ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    val s (m * n) = val s m * val s n := by
  rw [val_eq, val_eq, val_eq, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma val_prime (s : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : val s p = s p := by
  rw [val_eq, hp.factorization]
  simp [Finsupp.prod_single_index]

lemma val_one (s : ℕ → ℤ) : val s 1 = 1 := by
  simp [val]

lemma S_eq (s : ℕ → ℤ) (n : ℕ) : S s n = ∑ k ∈ Finset.range n, val s (k + 1) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [S]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

lemma S22 (s : ℕ → ℤ) : S s 22 =
    1 + s 2 + s 3 + s 2 * s 2 + s 5 + s 2 * s 3 + s 7 + s 2 * (s 2 * s 2) + s 3 * s 3
    + s 2 * s 5 + s 11 + s 2 * (s 2 * s 3) + s 13 + s 2 * s 7 + s 3 * s 5
    + s 2 * (s 2 * (s 2 * s 2)) + s 17 + s 2 * (s 3 * s 3) + s 19 + s 2 * (s 2 * s 5)
    + s 3 * s 7 + s 2 * s 11 := by
  rw [S_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, zero_add]
  have p2 : val s 2 = s 2 := val_prime s (by norm_num)
  have p3 : val s 3 = s 3 := val_prime s (by norm_num)
  have p5 : val s 5 = s 5 := val_prime s (by norm_num)
  have p7 : val s 7 = s 7 := val_prime s (by norm_num)
  have p11 : val s 11 = s 11 := val_prime s (by norm_num)
  have p13 : val s 13 = s 13 := val_prime s (by norm_num)
  have p17 : val s 17 = s 17 := val_prime s (by norm_num)
  have p19 : val s 19 = s 19 := val_prime s (by norm_num)
  have v4 : val s 4 = val s 2 * val s 2 := val_mul s (m := 2) (n := 2) (by norm_num) (by norm_num)
  have v6 : val s 6 = val s 2 * val s 3 := val_mul s (m := 2) (n := 3) (by norm_num) (by norm_num)
  have v8 : val s 8 = val s 2 * val s 4 := val_mul s (m := 2) (n := 4) (by norm_num) (by norm_num)
  have v9 : val s 9 = val s 3 * val s 3 := val_mul s (m := 3) (n := 3) (by norm_num) (by norm_num)
  have v10 : val s 10 = val s 2 * val s 5 := val_mul s (m := 2) (n := 5) (by norm_num) (by norm_num)
  have v12 : val s 12 = val s 2 * val s 6 := val_mul s (m := 2) (n := 6) (by norm_num) (by norm_num)
  have v14 : val s 14 = val s 2 * val s 7 := val_mul s (m := 2) (n := 7) (by norm_num) (by norm_num)
  have v15 : val s 15 = val s 3 * val s 5 := val_mul s (m := 3) (n := 5) (by norm_num) (by norm_num)
  have v16 : val s 16 = val s 2 * val s 8 := val_mul s (m := 2) (n := 8) (by norm_num) (by norm_num)
  have v18 : val s 18 = val s 2 * val s 9 := val_mul s (m := 2) (n := 9) (by norm_num) (by norm_num)
  have v20 : val s 20 = val s 2 * val s 10 := val_mul s (m := 2) (n := 10) (by norm_num) (by norm_num)
  have v21 : val s 21 = val s 3 * val s 7 := val_mul s (m := 3) (n := 7) (by norm_num) (by norm_num)
  have v22 : val s 22 = val s 2 * val s 11 := val_mul s (m := 2) (n := 11) (by norm_num) (by norm_num)
  rw [v22, v21, v20, v18, v16, v15, v14, v12, v10, v9, v8, v6, v4]
  rw [val_one, p2, p3, p5, p7, p11, p13, p17, p19]
  all_goals ring

lemma lower (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) : -4 ≤ S s 22 := by
  rw [S22]
  have h2 := hs 2 (by norm_num)
  have h3 := hs 3 (by norm_num)
  have h5 := hs 5 (by norm_num)
  have h7 := hs 7 (by norm_num)
  have h11 := hs 11 (by norm_num)
  have h13 : -1 ≤ s 13 := by rcases hs 13 (by norm_num) with h | h <;> rw [h] <;> norm_num
  have h17 : -1 ≤ s 17 := by rcases hs 17 (by norm_num) with h | h <;> rw [h] <;> norm_num
  have h19 : -1 ≤ s 19 := by rcases hs 19 (by norm_num) with h | h <;> rw [h] <;> norm_num
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h5 with h5 | h5 <;>
    rcases h7 with h7 | h7 <;> rcases h11 with h11 | h11 <;>
    rw [h2, h3, h5, h7, h11] <;> first | linarith | nlinarith

lemma nth1 : Nat.nth Nat.Prime 1 = 3 := by
  have := Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num)
  rwa [show Nat.count Nat.Prime 3 = 1 by first | decide | norm_num [Nat.count_succ]] at this

lemma mem1 : S (initSigns 1) 22 = -4 := by
  rw [S22]
  simp only [initSigns, nth1]
  all_goals norm_num

end OMA.Aux360659

theorem OMA.solution : OMA.R_oeis_a360659_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a360659_R1_H1_R1.H1
  intro n _ hn
  subst hn
  refine ⟨1, ?_⟩
  have hmem := OMA.Aux360659.mem1
  have hsgn : ∀ p : ℕ, p.Prime → OMA.S_oeis_a360659.initSigns 1 p = 1 ∨ OMA.S_oeis_a360659.initSigns 1 p = -1 := by
    intro p _
    unfold OMA.S_oeis_a360659.initSigns
    split_ifs <;> simp
  have hin : (-4 : ℤ) ∈ {v : ℤ | ∃ s : ℕ → ℤ, (∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) ∧ OMA.S_oeis_a360659.S s 22 = v} :=
    ⟨_, hsgn, hmem⟩
  have hlow : ∀ v ∈ {v : ℤ | ∃ s : ℕ → ℤ, (∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) ∧ OMA.S_oeis_a360659.S s 22 = v}, -4 ≤ v := by
    rintro v ⟨s, hs, rfl⟩
    exact OMA.Aux360659.lower s hs
  rw [hmem]
  unfold OMA.S_oeis_a360659.a
  apply le_antisymm
  · exact le_csInf ⟨_, hin⟩ hlow
  · exact csInf_le ⟨-4, hlow⟩ hin
