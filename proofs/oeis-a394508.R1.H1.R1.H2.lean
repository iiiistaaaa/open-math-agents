import OMAReductions.R_oeis_a394508_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a394508_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a394508_R1_H1_R1.H2
  intro n hn _
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩
  have hT : OMA.S_oeis_a394508.T n (n + 1 - n) = OMA.S_oeis_a394508.prime n := by
    have h1 : n + 1 - n = 1 := by omega
    rw [h1]
    rfl
  have hp : 2 ≤ OMA.S_oeis_a394508.prime n := by
    show 2 ≤ Nat.nth Nat.Prime (n - 1)
    exact (Nat.prime_nth_prime (n - 1)).two_le
  unfold OMA.S_oeis_a394508.a
  calc 2 ≤ OMA.S_oeis_a394508.T n (n + 1 - n) := by rw [hT]; exact hp
    _ ≤ ∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a394508.T k (n + 1 - k) :=
        Finset.single_le_sum (f := fun k => OMA.S_oeis_a394508.T k (n + 1 - k))
          (fun _ _ => Nat.zero_le _) hmem
