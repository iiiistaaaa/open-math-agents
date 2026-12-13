import OMAReductions.R_oeis_a085574_R1_H1_R1

theorem OMA_a085574_dig (L : List ℕ) (h1 : ∀ l ∈ L, l < 10)
    (h2 : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 L) = L :=
  Nat.digits_ofDigits 10 (by norm_num) L h1 h2

theorem OMA.solution : OMA.R_oeis_a085574_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  unfold OMA.S_oeis_a085574.a
  have d0 : Nat.digits 10 1330890 = [0,9,8,0,3,3,1] := by
    have := OMA_a085574_dig [0,9,8,0,3,3,1] (by decide) (by first | (intro h; simp) | (intro h; exact by decide) | decide)
    rw [show Nat.ofDigits 10 [0,9,8,0,3,3,1] = 1330890 by
      first | norm_num [Nat.ofDigits_cons, Nat.ofDigits_nil] | decide +kernel | rfl] at this
    exact this
  have d1 : Nat.digits 10 1330891 = [1,9,8,0,3,3,1] := by
    have := OMA_a085574_dig [1,9,8,0,3,3,1] (by decide) (by first | (intro h; simp) | (intro h; exact by decide) | decide)
    rw [show Nat.ofDigits 10 [1,9,8,0,3,3,1] = 1330891 by
      first | norm_num [Nat.ofDigits_cons, Nat.ofDigits_nil] | decide +kernel | rfl] at this
    exact this
  have d2 : Nat.digits 10 1331331 = [1,3,3,1,3,3,1] := by
    have := OMA_a085574_dig [1,3,3,1,3,3,1] (by decide) (by first | (intro h; simp) | (intro h; exact by decide) | decide)
    rw [show Nat.ofDigits 10 [1,3,3,1,3,3,1] = 1331331 by
      first | norm_num [Nat.ofDigits_cons, Nat.ofDigits_nil] | decide +kernel | rfl] at this
    exact this
  have e0 : (109:ℕ) * (109 + 1) * (109 + 2) + 0 = 1330890 := by norm_num
  have e1 : (109:ℕ) * (109 + 1) * (109 + 2) + 1 = 1330891 := by norm_num
  have e2 : (109:ℕ) * (109 + 1) * (109 + 2) + 441 = 1331331 := by norm_num
  have hne : {k : ℕ | OMA.S_oeis_a085574.IsPalindrome (109 * (109 + 1) * (109 + 2) + k)}.Nonempty := by
    refine ⟨441, ?_⟩
    show OMA.S_oeis_a085574.IsPalindrome (109 * (109 + 1) * (109 + 2) + 441)
    rw [e2]
    unfold OMA.S_oeis_a085574.IsPalindrome
    rw [d2]
    rfl
  refine lt_of_lt_of_le (by norm_num : 1 < 2) (le_csInf hne ?_)
  intro k hk
  by_contra h
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have hk' : OMA.S_oeis_a085574.IsPalindrome (109 * (109 + 1) * (109 + 2) + 0) := hk
    rw [e0] at hk'
    unfold OMA.S_oeis_a085574.IsPalindrome at hk'
    rw [d0] at hk'
    exact absurd hk' (by decide)
  · have hk' : OMA.S_oeis_a085574.IsPalindrome (109 * (109 + 1) * (109 + 2) + 1) := hk
    rw [e1] at hk'
    unfold OMA.S_oeis_a085574.IsPalindrome at hk'
    rw [d1] at hk'
    exact absurd hk' (by decide)
