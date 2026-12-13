import OMAReductions.R_oeis_a338566_R1_H2_R1

theorem OMA.np_noprime (m d : ℕ) (hd : 2 ≤ d) (h : m % d = 0 ∧ d < m) (hp : m.Prime) : False := by
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.1) with e | e <;> omega

theorem OMA.np_eq' (p q : ℕ) (hpq : p < q) (hq : q.Prime)
    (h : ∀ m < q, p < m →
      (m % 2 = 0 ∧ 2 < m) ∨ (m % 3 = 0 ∧ 3 < m) ∨ (m % 5 = 0 ∧ 5 < m) ∨
      (m % 7 = 0 ∧ 7 < m) ∨ (m % 11 = 0 ∧ 11 < m) ∨ (m % 13 = 0 ∧ 13 < m) ∨
      (m % 17 = 0 ∧ 17 < m)) :
    OMA.S_oeis_a338566.nextPrime p = q := by
  unfold OMA.S_oeis_a338566.nextPrime
  have hmem : q ∈ ({x | p < x ∧ x.Prime} : Set ℕ) := ⟨hpq, hq⟩
  have hne : ({x | p < x ∧ x.Prime} : Set ℕ).Nonempty := ⟨q, hmem⟩
  have hle : sInf ({x | p < x ∧ x.Prime} : Set ℕ) ≤ q := Nat.sInf_le hmem
  have hm : sInf ({x | p < x ∧ x.Prime} : Set ℕ) ∈ ({x | p < x ∧ x.Prime} : Set ℕ) :=
    Nat.sInf_mem hne
  rcases Nat.lt_or_ge (sInf ({x | p < x ∧ x.Prime} : Set ℕ)) q with hlt | hge
  · exfalso
    have hP := hm.2
    rcases h _ hlt hm.1 with e | e | e | e | e | e | e
    · exact OMA.np_noprime _ 2 (by norm_num) e hP
    · exact OMA.np_noprime _ 3 (by norm_num) e hP
    · exact OMA.np_noprime _ 5 (by norm_num) e hP
    · exact OMA.np_noprime _ 7 (by norm_num) e hP
    · exact OMA.np_noprime _ 11 (by norm_num) e hP
    · exact OMA.np_noprime _ 13 (by norm_num) e hP
    · exact OMA.np_noprime _ 17 (by norm_num) e hP
  · omega

theorem OMA.np5 : OMA.S_oeis_a338566.nextPrime 5 = 7 :=
  OMA.np_eq' 5 7 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np7 : OMA.S_oeis_a338566.nextPrime 7 = 11 :=
  OMA.np_eq' 7 11 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np11 : OMA.S_oeis_a338566.nextPrime 11 = 13 :=
  OMA.np_eq' 11 13 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np13 : OMA.S_oeis_a338566.nextPrime 13 = 17 :=
  OMA.np_eq' 13 17 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np19 : OMA.S_oeis_a338566.nextPrime 19 = 23 :=
  OMA.np_eq' 19 23 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np23 : OMA.S_oeis_a338566.nextPrime 23 = 29 :=
  OMA.np_eq' 23 29 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np29 : OMA.S_oeis_a338566.nextPrime 29 = 31 :=
  OMA.np_eq' 29 31 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np31 : OMA.S_oeis_a338566.nextPrime 31 = 37 :=
  OMA.np_eq' 31 37 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np43 : OMA.S_oeis_a338566.nextPrime 43 = 47 :=
  OMA.np_eq' 43 47 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np47 : OMA.S_oeis_a338566.nextPrime 47 = 53 :=
  OMA.np_eq' 47 53 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np53 : OMA.S_oeis_a338566.nextPrime 53 = 59 :=
  OMA.np_eq' 53 59 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np283 : OMA.S_oeis_a338566.nextPrime 283 = 293 :=
  OMA.np_eq' 283 293 (by norm_num) (by norm_num) (by decide +kernel)
theorem OMA.np293 : OMA.S_oeis_a338566.nextPrime 293 = 307 :=
  OMA.np_eq' 293 307 (by norm_num) (by norm_num) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a338566_R1_H2_R1.H2 := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h | h | h | h | h <;> subst h
  · rw [OMA.np5, OMA.np7]; norm_num
  · rw [OMA.np11, OMA.np13]; norm_num
  · rw [OMA.np19, OMA.np23]; norm_num
  · rw [OMA.np29, OMA.np31]; norm_num
  · rw [OMA.np43, OMA.np47]; norm_num
  · rw [OMA.np47, OMA.np53]; norm_num
  · rw [OMA.np283, OMA.np293]; norm_num
