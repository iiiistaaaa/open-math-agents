import OMAReductions.R_oeis_a062549_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a062549_R1_H1_R1.H2 := by
  intro n hn hdvd _
  have hS : 2 ≤ OMA.S_oeis_a062549.S n := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx
      simp at hx
      simp
      omega
    have := Finset.sum_le_sum_of_subset (f := fun k => k.factorial) hsub
    rw [Finset.sum_pair (by norm_num)] at this
    exact le_trans (by norm_num [Nat.factorial]) this
  have hne : {p : ℕ | p.Prime ∧ p ∣ OMA.S_oeis_a062549.S n}.Nonempty :=
    ⟨(OMA.S_oeis_a062549.S n).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ OMA.S_oeis_a062549.S n} :=
    ⟨OMA.S_oeis_a062549.S n, fun p hp => Nat.le_of_dvd (by omega) hp.2⟩
  have hmem := Nat.sSup_mem hne hbdd
  have hP : (OMA.S_oeis_a062549.largestPrimeFactor (OMA.S_oeis_a062549.S n)).Prime ∧
      OMA.S_oeis_a062549.largestPrimeFactor (OMA.S_oeis_a062549.S n) ∣ OMA.S_oeis_a062549.S n := hmem
  apply le_antisymm
  · exact Nat.sInf_le hdvd
  · have h2 : OMA.S_oeis_a062549.S n ∣ (OMA.S_oeis_a062549.a n).factorial :=
      Nat.sInf_mem (s := {m : ℕ | OMA.S_oeis_a062549.S n ∣ m.factorial}) ⟨_, hdvd⟩
    exact (hP.1.dvd_factorial).1 (hP.2.trans h2)
