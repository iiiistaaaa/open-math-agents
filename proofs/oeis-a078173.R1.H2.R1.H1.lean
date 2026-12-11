import OMAReductions.R_oeis_a078173_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a078173_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  constructor
  · refine ⟨1, 3, ?_⟩
    unfold OMA.S_oeis_a078173.Sol
    norm_num
  · intro s hs
    obtain ⟨r, t, hsol⟩ := hs
    unfold OMA.S_oeis_a078173.Sol at hsol
    obtain ⟨hr, hrs, hst, h⟩ := hsol
    have ht : 0 < t := by omega
    have h1 : r * s ≤ 3 := by
      by_contra hc
      push_neg at hc
      have h4 : 4 * t ≤ r * s * t := Nat.mul_le_mul_right t hc
      nlinarith
    have hs3 : s ≤ 3 := by nlinarith
    have hs2 : s ≤ 2 := by
      by_contra hc
      have hs : s = 3 := by omega
      subst hs
      have hr1 : r = 1 := by nlinarith
      subst hr1
      omega
    show s ≤ 2 * 1
    omega
