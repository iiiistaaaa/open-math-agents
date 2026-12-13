import OMAReductions.R_oeis_a131618_R1_H2_R1

theorem OMA.aux_digit_four (n i : ℕ) (h : n / 10 ^ i % 10 = 4) : 4 ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
    simp at h
    simp [h]
  | succ i ih =>
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
    apply List.mem_cons_of_mem
    apply ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

theorem OMA.solution : OMA.R_oeis_a131618_R1_H2_R1.H1 := by
  intro k _ hk
  subst hk
  have hex : ∃ i < 200, 3 ^ 50001 / 10 ^ i % 10 = 4 := by decide +kernel
  obtain ⟨i, -, hi⟩ := hex
  exact OMA.aux_digit_four _ i hi
