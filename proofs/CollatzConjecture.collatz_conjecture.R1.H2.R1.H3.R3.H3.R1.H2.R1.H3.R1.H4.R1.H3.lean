import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

theorem cstep_eq (m : ℕ) : (if m % 2 = 0 then m / 2 else 3 * m + 1) = CollatzConjecture.collatzStep m := by
  unfold CollatzConjecture.collatzStep
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have he : Even m := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even m := Nat.not_even_iff.mpr h
    simp [h, he]

theorem drops_sound (n : ℕ) : ∀ fuel m : ℕ, (@Nat.rec (fun _ => ℕ → Bool) (fun _ => false) (fun _ r m => Nat.blt m n || r (if m % 2 = 0 then m / 2 else 3 * m + 1)) fuel m) = true → ∃ i : ℕ, CollatzConjecture.collatzStep^[i] m < n := by
  intro fuel
  induction fuel with
  | zero =>
    intro m h
    first | exact Bool.false_ne_true h | simp at h
  | succ f ih =>
    intro m h
    have h' : (Nat.blt m n || (@Nat.rec (fun _ => ℕ → Bool) (fun _ => false) (fun _ r m => Nat.blt m n || r (if m % 2 = 0 then m / 2 else 3 * m + 1)) f (if m % 2 = 0 then m / 2 else 3 * m + 1))) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨0, by simpa [Nat.blt_eq] using h'⟩
    · obtain ⟨i, hi⟩ := ih _ h'
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq m]
      exact hi

theorem range_sound (lo : ℕ) : ∀ c : ℕ, (@Nat.rec (fun _ => Bool) true (fun c r => (@Nat.rec (fun _ => ℕ → Bool) (fun _ => false) (fun _ r' m => Nat.blt m (lo + c) || r' (if m % 2 = 0 then m / 2 else 3 * m + 1)) 1000 (lo + c)) && r) c) = true → ∀ n : ℕ, lo ≤ n → n < lo + c → ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  intro c
  induction c with
  | zero =>
    intro _ n h1 h2
    omega
  | succ c ih =>
    intro h n h1 h2
    have h' : ((@Nat.rec (fun _ => ℕ → Bool) (fun _ => false) (fun _ r' m => Nat.blt m (lo + c) || r' (if m % 2 = 0 then m / 2 else 3 * m + 1)) 1000 (lo + c)) && (@Nat.rec (fun _ => Bool) true (fun c r => (@Nat.rec (fun _ => ℕ → Bool) (fun _ => false) (fun _ r' m => Nat.blt m (lo + c) || r' (if m % 2 = 0 then m / 2 else 3 * m + 1)) 1000 (lo + c)) && r) c)) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases hn : n = lo + c
    · rw [hn]
      exact drops_sound (lo + c) 1000 (lo + c) h'.1
    · exact ih h'.2 n h1 (by omega)

theorem chunk_0 (n : ℕ) (h1 : 2735000 ≤ n) (h2 : n < 2755500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2735000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_1 (n : ℕ) (h1 : 2755500 ≤ n) (h2 : n < 2776000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2755500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_2 (n : ℕ) (h1 : 2776000 ≤ n) (h2 : n < 2796500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2776000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_3 (n : ℕ) (h1 : 2796500 ≤ n) (h2 : n < 2817000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2796500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_4 (n : ℕ) (h1 : 2817000 ≤ n) (h2 : n < 2837500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2817000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_5 (n : ℕ) (h1 : 2837500 ≤ n) (h2 : n < 2858000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2837500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_6 (n : ℕ) (h1 : 2858000 ≤ n) (h2 : n < 2878500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2858000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_7 (n : ℕ) (h1 : 2878500 ≤ n) (h2 : n < 2899000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2878500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_8 (n : ℕ) (h1 : 2899000 ≤ n) (h2 : n < 2919500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2899000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_9 (n : ℕ) (h1 : 2919500 ≤ n) (h2 : n < 2940000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2919500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_10 (n : ℕ) (h1 : 2940000 ≤ n) (h2 : n < 2960500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2940000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_11 (n : ℕ) (h1 : 2960500 ≤ n) (h2 : n < 2981000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2960500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_12 (n : ℕ) (h1 : 2981000 ≤ n) (h2 : n < 3001500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 2981000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_13 (n : ℕ) (h1 : 3001500 ≤ n) (h2 : n < 3022000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3001500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_14 (n : ℕ) (h1 : 3022000 ≤ n) (h2 : n < 3042500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3022000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_15 (n : ℕ) (h1 : 3042500 ≤ n) (h2 : n < 3063000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3042500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_16 (n : ℕ) (h1 : 3063000 ≤ n) (h2 : n < 3083500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3063000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_17 (n : ℕ) (h1 : 3083500 ≤ n) (h2 : n < 3104000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3083500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_18 (n : ℕ) (h1 : 3104000 ≤ n) (h2 : n < 3124500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3104000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_19 (n : ℕ) (h1 : 3124500 ≤ n) (h2 : n < 3145000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3124500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_20 (n : ℕ) (h1 : 3145000 ≤ n) (h2 : n < 3165500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3145000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_21 (n : ℕ) (h1 : 3165500 ≤ n) (h2 : n < 3186000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3165500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_22 (n : ℕ) (h1 : 3186000 ≤ n) (h2 : n < 3206500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3186000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_23 (n : ℕ) (h1 : 3206500 ≤ n) (h2 : n < 3227000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3206500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_24 (n : ℕ) (h1 : 3227000 ≤ n) (h2 : n < 3247500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3227000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_25 (n : ℕ) (h1 : 3247500 ≤ n) (h2 : n < 3268000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3247500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_26 (n : ℕ) (h1 : 3268000 ≤ n) (h2 : n < 3288500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3268000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_27 (n : ℕ) (h1 : 3288500 ≤ n) (h2 : n < 3309000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3288500 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_28 (n : ℕ) (h1 : 3309000 ≤ n) (h2 : n < 3329500) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3309000 20500 (by decide +kernel) n h1 (by omega)

theorem chunk_29 (n : ℕ) (h1 : 3329500 ≤ n) (h2 : n < 3350000) : ∃ i : ℕ, CollatzConjecture.collatzStep^[i] n < n := by
  exact range_sound 3329500 20500 (by decide +kernel) n h1 (by omega)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro n hlo hhi _
  by_cases c1 : n < 2755500
  · exact chunk_0 n hlo c1
  by_cases c2 : n < 2776000
  · exact chunk_1 n (by omega) c2
  by_cases c3 : n < 2796500
  · exact chunk_2 n (by omega) c3
  by_cases c4 : n < 2817000
  · exact chunk_3 n (by omega) c4
  by_cases c5 : n < 2837500
  · exact chunk_4 n (by omega) c5
  by_cases c6 : n < 2858000
  · exact chunk_5 n (by omega) c6
  by_cases c7 : n < 2878500
  · exact chunk_6 n (by omega) c7
  by_cases c8 : n < 2899000
  · exact chunk_7 n (by omega) c8
  by_cases c9 : n < 2919500
  · exact chunk_8 n (by omega) c9
  by_cases c10 : n < 2940000
  · exact chunk_9 n (by omega) c10
  by_cases c11 : n < 2960500
  · exact chunk_10 n (by omega) c11
  by_cases c12 : n < 2981000
  · exact chunk_11 n (by omega) c12
  by_cases c13 : n < 3001500
  · exact chunk_12 n (by omega) c13
  by_cases c14 : n < 3022000
  · exact chunk_13 n (by omega) c14
  by_cases c15 : n < 3042500
  · exact chunk_14 n (by omega) c15
  by_cases c16 : n < 3063000
  · exact chunk_15 n (by omega) c16
  by_cases c17 : n < 3083500
  · exact chunk_16 n (by omega) c17
  by_cases c18 : n < 3104000
  · exact chunk_17 n (by omega) c18
  by_cases c19 : n < 3124500
  · exact chunk_18 n (by omega) c19
  by_cases c20 : n < 3145000
  · exact chunk_19 n (by omega) c20
  by_cases c21 : n < 3165500
  · exact chunk_20 n (by omega) c21
  by_cases c22 : n < 3186000
  · exact chunk_21 n (by omega) c22
  by_cases c23 : n < 3206500
  · exact chunk_22 n (by omega) c23
  by_cases c24 : n < 3227000
  · exact chunk_23 n (by omega) c24
  by_cases c25 : n < 3247500
  · exact chunk_24 n (by omega) c25
  by_cases c26 : n < 3268000
  · exact chunk_25 n (by omega) c26
  by_cases c27 : n < 3288500
  · exact chunk_26 n (by omega) c27
  by_cases c28 : n < 3309000
  · exact chunk_27 n (by omega) c28
  by_cases c29 : n < 3329500
  · exact chunk_28 n (by omega) c29
  exact chunk_29 n (by omega) hhi
