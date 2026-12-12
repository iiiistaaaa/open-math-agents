import OMAReductions.R_oeis_a343387_R1_H1_R1

def OMA.a343387chk (n : ℕ) : Bool :=
  (List.range 7).any fun i => (List.range 24).any fun j =>
    decide ((j+1)^2/2 + (i+1)^4/8 ≤ n) &&
      (List.range 18).any fun x => x * x == n - ((j+1)^2/2 + (i+1)^4/8)

theorem OMA.a343387_sound (n : ℕ) (h : OMA.a343387chk n = true) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n := by
  simp only [OMA.a343387chk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨i, -, j, -, hs, x, -, hx⟩ := h
  refine ⟨x, j+1, i+1, by omega, by omega, ?_⟩
  have hx2 : x ^ 2 = x * x := by ring
  omega

def OMA.a343387rng (a k : ℕ) : Bool :=
  (List.range k).all fun i => OMA.a343387chk (a + i)

theorem OMA.a343387_get (a k : ℕ) (h : OMA.a343387rng a k = true) (n : ℕ)
    (h1 : a ≤ n) (h2 : n < a + k) : OMA.a343387chk n = true := by
  simp only [OMA.a343387rng, List.all_eq_true, List.mem_range] at h
  have := h (n - a) (by omega)
  rwa [show a + (n - a) = n by omega] at this

theorem OMA.a343387_r0 : OMA.a343387rng 0 60 = true := by decide +kernel
theorem OMA.a343387_r1 : OMA.a343387rng 60 60 = true := by decide +kernel
theorem OMA.a343387_r2 : OMA.a343387rng 120 60 = true := by decide +kernel
theorem OMA.a343387_r3 : OMA.a343387rng 180 60 = true := by decide +kernel
theorem OMA.a343387_r4 : OMA.a343387rng 240 61 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a343387_R1_H1_R1.H2 := by
  intro n hn _
  apply OMA.a343387_sound
  rcases Nat.lt_or_ge n 60 with h | h
  · exact OMA.a343387_get 0 60 OMA.a343387_r0 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 120 with h' | h'
  · exact OMA.a343387_get 60 60 OMA.a343387_r1 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 180 with h'' | h''
  · exact OMA.a343387_get 120 60 OMA.a343387_r2 n (by omega) (by omega)
  rcases Nat.lt_or_ge n 240 with h''' | h'''
  · exact OMA.a343387_get 180 60 OMA.a343387_r3 n (by omega) (by omega)
  · exact OMA.a343387_get 240 61 OMA.a343387_r4 n (by omega) (by omega)
