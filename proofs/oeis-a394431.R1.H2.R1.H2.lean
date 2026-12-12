import OMAReductions.R_oeis_a394431_R1_H2_R1

namespace OMA.Aux394431
open OMA.S_oeis_a394431

lemma ds_step (b n : ℕ) (hb : 2 ≤ b) : ds b n = n % b + ds b (n / b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ds]
  · unfold ds
    rw [Nat.digits_def' (by omega) hn, List.sum_cons]

lemma ds_le (b n : ℕ) : ds b n ≤ n := Nat.digit_sum_le b n

lemma upper (b n : ℕ) (hb : 2 ≤ b) : ds b n ≤ n % b + n / b := by
  rw [ds_step b n hb]
  have := ds_le b (n / b)
  omega

lemma at_b0 (n : ℕ) (hn : 10 ≤ n) : ds (n/2+1) n = n - n/2 := by
  have hb : 2 ≤ n/2+1 := by omega
  have hpos : 0 < n/2+1 := by omega
  have h1 : 1 ≤ n / (n/2+1) := (Nat.le_div_iff_mul_le hpos).2 (by omega)
  have h2 : n / (n/2+1) < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  have hq : n / (n/2+1) = 1 := by omega
  have hmod := Nat.mod_add_div n (n/2+1)
  rw [hq, mul_one] at hmod
  rw [ds_step _ _ hb, hq, ds_step _ 1 hb]
  have h3 : (1:ℕ) % (n/2+1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h3, Nat.div_eq_of_lt (show 1 < n/2+1 by omega)]
  have h0 : ds (n/2+1) 0 = 0 := by simp [ds]
  rw [h0]
  generalize n % (n/2+1) = r at hmod ⊢
  omega

lemma big (n b : ℕ) (hn : 10 ≤ n) (hb : 3 ≤ b) (hbn : b ≤ n/2) : ds b n < n - n/2 := by
  have hu := upper b n (by omega)
  have hmod := Nat.mod_add_div n b
  have hr := Nat.mod_lt n (by omega : b > 0)
  have hq : 2 ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize n % b = r at *
  generalize n / b = q at *
  have key : r + 2*q < b*q := by
    rcases (show b = 3 ∨ 4 ≤ b by omega) with rfl | h4
    · omega
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 4 := ⟨b-4, by omega⟩
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q-2, by omega⟩
      nlinarith [Nat.zero_le (c*p)]
  omega

lemma two (n : ℕ) (hn : 10 ≤ n) : ds 2 n < n - n/2 := by
  rw [ds_step 2 n le_rfl, ds_step 2 (n/2) le_rfl, ds_step 2 (n/2/2) le_rfl]
  have := ds_le 2 (n/2/2/2)
  omega

end OMA.Aux394431

theorem OMA.solution : OMA.R_oeis_a394431_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a394431_R1_H2_R1.H2
  intro n hn h9 m hm
  simp only [Set.mem_setOf_eq, OMA.S_oeis_a394431.maximizer] at hm
  obtain ⟨hm1, hmn, hmax⟩ := hm
  by_contra hlt
  push_neg at hlt
  have key := hmax (n/2+1) (by omega) (by omega)
  have hn10 : 10 ≤ n := by omega
  rw [OMA.Aux394431.at_b0 n hn10] at key
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · have := OMA.Aux394431.two n hn10
    omega
  · have := OMA.Aux394431.big n m hn10 h3 (by omega)
    omega
