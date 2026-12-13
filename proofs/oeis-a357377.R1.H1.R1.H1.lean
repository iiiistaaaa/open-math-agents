import OMAReductions.R_oeis_a357377_R1_H1_R1

theorem OMA.aux_dstr_len (N : ℕ) : (OMA.S_oeis_a357377.dstr (10 ^ N)).length = N + 1 := by
  have hp : (10:ℕ) ^ N ≠ 0 := by positivity
  unfold OMA.S_oeis_a357377.dstr
  rw [if_neg hp, List.length_reverse, Nat.digits_len 10 _ (by norm_num) hp,
    Nat.log_pow (by norm_num)]

theorem OMA.aux_next_pos (l : List ℕ) : 0 < OMA.S_oeis_a357377.next l := by
  obtain ⟨N, hN⟩ : ∃ N, N = (l.reverse.flatMap OMA.S_oeis_a357377.dstr).length + l.sum := ⟨_, rfl⟩
  have h2 : N < 10 ^ N := Nat.lt_pow_self (n := N) (by norm_num : 1 < 10)
  have hlen := OMA.aux_dstr_len N
  have hmem : (l.headD 0 + 10 ^ N) ∈ {m | 0 < m ∧ m ∉ l ∧
      ¬ List.IsInfix (OMA.S_oeis_a357377.dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))))
        (l.reverse.flatMap OMA.S_oeis_a357377.dstr)} := by
    refine ⟨by positivity, ?_, ?_⟩
    · intro hm
      have h1 := List.le_sum_of_mem hm
      omega
    · intro hinf
      have h3 := hinf.length_le
      have e2 : Int.natAbs (((l.headD 0 + 10 ^ N : ℕ) : ℤ) - (l.headD 0 : ℤ)) = 10 ^ N := by
        omega
      rw [e2, hlen] at h3
      omega
  unfold OMA.S_oeis_a357377.next
  exact (Nat.sInf_mem ⟨_, hmem⟩).1

theorem OMA.solution : OMA.R_oeis_a357377_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a357377_R1_H1_R1.H1 Set.MapsTo
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := OMA.aux_next_pos (OMA.S_oeis_a357377.terms k)
  simp only [OMA.S_oeis_a357377.a, OMA.S_oeis_a357377.terms, List.headD_cons]
  omega
