import OMAReductions.R_oeis_a087202_R1_H1_R1

namespace OMA.AuxA087202

open OMA.S_oeis_a087202

theorem firstM_two : firstM 2 = 3 := by
  unfold firstM
  apply le_antisymm
  · apply Nat.sInf_le
    show 1 < 3 ∧ (Nat.factorial 2 + 3).Prime
    exact ⟨by norm_num, by norm_num [Nat.factorial]⟩
  · apply le_csInf
    · exact ⟨3, show 1 < 3 ∧ (Nat.factorial 2 + 3).Prime from ⟨by norm_num, by norm_num [Nat.factorial]⟩⟩
    · rintro m ⟨h1, h2⟩
      by_contra h
      have hm : m = 2 := by omega
      subst hm
      norm_num [Nat.factorial] at h2

theorem a_two : a 2 = 5 := by
  unfold a
  rw [firstM_two]
  apply le_antisymm
  · apply Nat.sInf_le
    show 3 < 5 ∧ (Nat.factorial 2 + 5).Prime
    exact ⟨by norm_num, by norm_num [Nat.factorial]⟩
  · apply le_csInf
    · exact ⟨5, show 3 < 5 ∧ (Nat.factorial 2 + 5).Prime from ⟨by norm_num, by norm_num [Nat.factorial]⟩⟩
    · rintro m ⟨h1, h2⟩
      by_contra h
      have hm : m = 4 := by omega
      subst hm
      norm_num [Nat.factorial] at h2

end OMA.AuxA087202

theorem OMA.solution : OMA.R_oeis_a087202_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  rw [OMA.AuxA087202.a_two]
  norm_num
