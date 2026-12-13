import OMAReductions.R_oeis_a033933_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a033933_R1_H2_R1.H1 := by
  intro n m _ h hl
  subst h
  have h1 : (1 : ℕ) ∈ {k : ℕ | (Nat.factorial 3 - k).Prime} := by
    show Nat.Prime (Nat.factorial 3 - 1)
    first
      | norm_num [Nat.factorial]
      | decide
  have hm : m ≤ 1 := hl.2 h1
  show m < 16
  omega
