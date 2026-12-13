import OMAReductions.R_oeis_a090257_R1_H1_R1

namespace OMA.Aux90257

open OMA.S_oeis_a090257

lemma key (c : ℕ) (hc : c % 3 = 2) :
    9 ∣ sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} ∧
    (c * 10 ^ (Nat.digits 10 (sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime})).length
      + sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime}) % 3 = 2 := by
  have hmem : sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} = 0 ∨
      sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} ∈
        {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} := by
    rcases Set.eq_empty_or_nonempty {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} with h | h
    · left; rw [h, Nat.sInf_empty]
    · right; exact Nat.sInf_mem h
  generalize sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (c * 10 ^ (Nat.digits 10 m).length + m).Prime} = k at hmem ⊢
  have h10 : ∀ L : ℕ, 10 ^ L % 3 = 1 := by
    intro L; rw [Nat.pow_mod]; norm_num
  rcases hmem with h0 | hk
  · subst h0; simp [hc]
  · simp only [Set.mem_setOf_eq] at hk
    obtain ⟨hpos, ⟨r, hr⟩, hp⟩ := hk
    have h3 : 3 ∣ r := by
      by_contra hn
      have hk1 : k % 3 = 1 := by
        rw [hr, Nat.mul_mod]
        have : r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases this with h | h <;> rw [h]
      have hdiv : 3 ∣ c * 10 ^ (Nat.digits 10 k).length + k := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, Nat.mul_mod, h10, hc, hk1]
      have hL : 0 < (Nat.digits 10 k).length := by
        rcases hd : Nat.digits 10 k with _ | ⟨x, l⟩
        · exact absurd hd (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
        · simp
      have hP : 10 ≤ 10 ^ (Nat.digits 10 k).length := by
        calc 10 = 10 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hL
      have hc2 : 2 ≤ c := by omega
      have h20 : 20 ≤ c * 10 ^ (Nat.digits 10 k).length := by nlinarith
      rcases hp.eq_one_or_self_of_dvd 3 hdiv with h1 | h1
      · norm_num at h1
      · linarith
    obtain ⟨t, ht⟩ := h3
    have hk0 : k % 3 = 0 := by
      rw [hr, ht]; exact Nat.mod_eq_zero_of_dvd ⟨t * (3 * t), by ring⟩
    refine ⟨?_, ?_⟩
    · rw [hr, ht]; exact ⟨t * t, by ring⟩
    · rw [Nat.add_mod, Nat.mul_mod, h10, hc, hk0]

lemma inv (n : ℕ) : (s (n + 1)).1 % 3 = 2 := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    show (s (n + 2)).1 % 3 = 2
    rw [s]
    exact (key _ ih).2

end OMA.Aux90257

theorem OMA.solution : OMA.R_oeis_a090257_R1_H1_R1.H2 := by
  intro n hn _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold OMA.S_oeis_a090257.a
  rw [OMA.S_oeis_a090257.s]
  exact (OMA.Aux90257.key _ (OMA.Aux90257.inv m)).1
