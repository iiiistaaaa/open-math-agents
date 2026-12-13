import OMAReductions.R_oeis_a400414_R1_H1_R1

namespace OMA.Aux400414
open OMA.S_oeis_a400414

theorem sInf_eq' (b q : ℕ) (hq : q.Prime) (hb : b < q)
    (h : ∀ r, b < r → r < q → ¬ r.Prime) : sInf {r : ℕ | r.Prime ∧ b < r} = q := by
  have hne : ({r : ℕ | r.Prime ∧ b < r} : Set ℕ).Nonempty := ⟨q, hq, hb⟩
  have hm : (sInf {r : ℕ | r.Prime ∧ b < r}).Prime ∧ b < sInf {r : ℕ | r.Prime ∧ b < r} :=
    Nat.sInf_mem hne
  have hle : sInf {r : ℕ | r.Prime ∧ b < r} ≤ q := Nat.sInf_le ⟨hq, hb⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd hm.1 (h _ hm.2 hlt)
  · exact heq

theorem cnt (n c : ℕ)
    (h : ((Finset.range n).filter (fun k => 2 ≤ k ∧ ∀ m, m < k → m ∣ k → m = 1)).card = c) :
    Nat.count Nat.Prime n = c := by
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range n).filter Nat.Prime
      = (Finset.range n).filter (fun k => 2 ≤ k ∧ ∀ m, m < k → m ∣ k → m = 1) :=
    Finset.filter_congr (fun x _ => Nat.prime_def_lt)
  rw [this]
  exact h

theorem adv (p c b q : ℕ) (hc : Nat.count Nat.Prime p = c)
    (hb : (if Odd (c + 1) then 2 * p else p / 2) = b) (hq : q.Prime) (hbq : b < q)
    (h : ∀ r, b < r → r < q → ¬ r.Prime) : advance p = q := by
  show sInf {r : ℕ | r.Prime ∧ (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) < r} = q
  rw [hc, hb]
  exact sInf_eq' b q hq hbq h

theorem a11 : advance 11 = 23 := adv 11 4 22 23 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; omega)
theorem a23 : advance 23 = 47 := adv 23 8 46 47 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; omega)
theorem a47 : advance 47 = 97 := adv 47 14 94 97 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a97 : advance 97 = 197 := adv 97 24 194 197 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a197 : advance 197 = 397 := adv 197 44 394 397 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a397 : advance 397 = 199 := adv 397 77 198 199 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; omega)
theorem a199 : advance 199 = 101 := adv 199 45 99 101 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a101 : advance 101 = 53 := adv 101 25 50 53 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a53 : advance 53 = 29 := adv 53 15 26 29 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a29 : advance 29 = 17 := adv 29 9 14 17 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a17 : advance 17 = 37 := adv 17 6 34 37 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
theorem a37 : advance 37 = 19 := adv 37 11 18 19 (cnt _ _ (by decide +kernel))
  (by first | decide | simp [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro r h1 h2; omega)

theorem i1 : advance^[1] 11 = 23 := by rw [Function.iterate_one]; exact a11
theorem i2 : advance^[2] 11 = 47 := by
  show advance^[1 + 1] 11 = 47
  rw [Function.iterate_add_apply, i1, Function.iterate_one]; exact a23
theorem i3 : advance^[3] 11 = 97 := by
  show advance^[1 + 2] 11 = 97
  rw [Function.iterate_add_apply, i2, Function.iterate_one]; exact a47
theorem i4 : advance^[4] 11 = 197 := by
  show advance^[1 + 3] 11 = 197
  rw [Function.iterate_add_apply, i3, Function.iterate_one]; exact a97
theorem i5 : advance^[5] 11 = 397 := by
  show advance^[1 + 4] 11 = 397
  rw [Function.iterate_add_apply, i4, Function.iterate_one]; exact a197
theorem i6 : advance^[6] 11 = 199 := by
  show advance^[1 + 5] 11 = 199
  rw [Function.iterate_add_apply, i5, Function.iterate_one]; exact a397
theorem i7 : advance^[7] 11 = 101 := by
  show advance^[1 + 6] 11 = 101
  rw [Function.iterate_add_apply, i6, Function.iterate_one]; exact a199
theorem i8 : advance^[8] 11 = 53 := by
  show advance^[1 + 7] 11 = 53
  rw [Function.iterate_add_apply, i7, Function.iterate_one]; exact a101
theorem i9 : advance^[9] 11 = 29 := by
  show advance^[1 + 8] 11 = 29
  rw [Function.iterate_add_apply, i8, Function.iterate_one]; exact a53
theorem i10 : advance^[10] 11 = 17 := by
  show advance^[1 + 9] 11 = 17
  rw [Function.iterate_add_apply, i9, Function.iterate_one]; exact a29
theorem i11 : advance^[11] 11 = 37 := by
  show advance^[1 + 10] 11 = 37
  rw [Function.iterate_add_apply, i10, Function.iterate_one]; exact a17
theorem i12 : advance^[12] 11 = 19 := by
  show advance^[1 + 11] 11 = 19
  rw [Function.iterate_add_apply, i11, Function.iterate_one]; exact a37

end OMA.Aux400414

theorem OMA.solution : OMA.R_oeis_a400414_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a400414_R1_H1_R1.H2
  rw [show Finset.range 13 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Function.iterate_zero_apply,
    OMA.Aux400414.i1, OMA.Aux400414.i2, OMA.Aux400414.i3, OMA.Aux400414.i4,
    OMA.Aux400414.i5, OMA.Aux400414.i6, OMA.Aux400414.i7, OMA.Aux400414.i8,
    OMA.Aux400414.i9, OMA.Aux400414.i10, OMA.Aux400414.i11, OMA.Aux400414.i12]
  all_goals first | rfl | decide
