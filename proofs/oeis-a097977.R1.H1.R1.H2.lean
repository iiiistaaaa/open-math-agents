import OMAReductions.R_oeis_a097977_R1_H1_R1

theorem OMA.a097977_base {a : ℕ} (ha : a.Prime) : Squarefree a ∧ a.primeFactors.card = 1 :=
  ⟨ha.prime.squarefree, by rw [ha.primeFactors, Finset.card_singleton]⟩

theorem OMA.a097977_step {a b k : ℕ} (ha : a.Prime) (hc : Nat.Coprime a b)
    (h : Squarefree b ∧ b.primeFactors.card = k) :
    Squarefree (a * b) ∧ (a * b).primeFactors.card = k + 1 := by
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨ha.prime.squarefree, h.1⟩, ?_⟩
  rw [Nat.Coprime.primeFactors_mul hc,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hc),
    ha.primeFactors, h.2, Finset.card_singleton]
  omega

theorem OMA.solution : OMA.R_oeis_a097977_R1_H1_R1.H2 := by
  intro n hn h6 h1
  interval_cases n
  · exact absurd rfl h1
  · refine ⟨13, by norm_num, ?_⟩
    rw [show (13 + 2 : ℕ) = 3 * 5 by norm_num]
    exact OMA.a097977_step (by norm_num) (by norm_num) (OMA.a097977_base (by norm_num))
  · refine ⟨67, by norm_num, ?_⟩
    rw [show (67 + 3 : ℕ) = 2 * (5 * 7) by norm_num]
    exact OMA.a097977_step (by norm_num) (by norm_num)
      (OMA.a097977_step (by norm_num) (by norm_num) (OMA.a097977_base (by norm_num)))
  · refine ⟨1151, by norm_num, ?_⟩
    rw [show (1151 + 4 : ℕ) = 3 * (5 * (7 * 11)) by norm_num]
    exact OMA.a097977_step (by norm_num) (by norm_num)
      (OMA.a097977_step (by norm_num) (by norm_num)
        (OMA.a097977_step (by norm_num) (by norm_num) (OMA.a097977_base (by norm_num))))
  · refine ⟨9277, by norm_num, ?_⟩
    rw [show (9277 + 5 : ℕ) = 2 * (3 * (7 * (13 * 17))) by norm_num]
    exact OMA.a097977_step (by norm_num) (by norm_num)
      (OMA.a097977_step (by norm_num) (by norm_num)
        (OMA.a097977_step (by norm_num) (by norm_num)
          (OMA.a097977_step (by norm_num) (by norm_num) (OMA.a097977_base (by norm_num)))))
  · refine ⟨1616609, by norm_num, ?_⟩
    rw [show (1616609 + 6 : ℕ) = 5 * (7 * (11 * (13 * (17 * 19)))) by norm_num]
    exact OMA.a097977_step (by norm_num) (by norm_num)
      (OMA.a097977_step (by norm_num) (by norm_num)
        (OMA.a097977_step (by norm_num) (by norm_num)
          (OMA.a097977_step (by norm_num) (by norm_num)
            (OMA.a097977_step (by norm_num) (by norm_num) (OMA.a097977_base (by norm_num))))))
