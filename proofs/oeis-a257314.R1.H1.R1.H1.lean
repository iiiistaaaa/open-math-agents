import OMAReductions.R_oeis_a257314_R1_H1_R1

namespace OMA.S_oeis_a257314

theorem aux_le_sum : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.sum := by
  intro L
  induction L with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx
    rw [List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with hx | hx
    · omega
    · have := ih x hx; omega

theorem aux_oddprime (h : ℕ) (hh : Nat.Prime (h - 16)) : ∃ q, Nat.Prime q ∧ q ≠ 2 ∧ q ∣ h := by
  have h2 := hh.two_le
  by_cases h18 : h = 18
  · exact ⟨3, Nat.prime_three, by decide, by subst h18; norm_num⟩
  · have hne : h - 16 ≠ 2 := by omega
    have hodd : ¬ 2 ∣ (h - 16) := by
      intro hd
      exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hh).mp hd).symm
    refine ⟨h.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd h⟩
    intro hq
    have : 2 ∣ h := by rw [← hq]; exact Nat.minFac_dvd h
    omega

theorem aux_exists (L : List ℕ) (h : ℕ) (hh : Nat.Prime (h - 16)) :
    ∃ m, Nat.Prime (m - 16) ∧ m ∉ L ∧ 1 < Nat.gcd m h := by
  obtain ⟨q, hq, hq2, hqh⟩ := aux_oddprime h hh
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hndvd : ¬ q ∣ 16 := by
    intro hd
    have h4 : q ∣ 2 ^ 4 := by norm_num [hd]
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h4))
  have hcop : Nat.Coprime 16 q :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hndvd)
  have hu : IsUnit ((16 : ℕ) : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime 16 hcop]; exact Units.isUnit _
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu.neg L.sum
  refine ⟨p + 16, by simpa using hp, ?_, ?_⟩
  · intro hm
    have := aux_le_sum L _ hm
    omega
  · have h0 : ((p + 16 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, hpmod, neg_add_cancel]
    have hqm : q ∣ p + 16 := (CharP.cast_eq_zero_iff (ZMod q) q _).mp h0
    have hpos : 0 < Nat.gcd (p + 16) h := Nat.gcd_pos_of_pos_left _ (by omega)
    have := Nat.le_of_dvd hpos (Nat.dvd_gcd hqm hqh)
    have := hq.two_le
    omega

theorem aux_head : ∀ k, Nat.Prime ((f k).headD 0 - 16) := by
  intro k
  induction k with
  | zero => show Nat.Prime (19 - 16); norm_num
  | succ k ih =>
    show Nat.Prime ((sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} :: f k).headD 0 - 16)
    obtain ⟨m, hm⟩ := aux_exists (f k) _ ih
    have := Nat.sInf_mem (s := {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)}) ⟨m, hm⟩
    exact this.1

end OMA.S_oeis_a257314

theorem OMA.solution : OMA.R_oeis_a257314_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a257314_R1_H1_R1.H1
  intro n hn
  by_cases h1 : n = 1
  · subst h1
    rw [show OMA.S_oeis_a257314.a 1 = 18 from by simp [OMA.S_oeis_a257314.a]]
    norm_num
  · unfold OMA.S_oeis_a257314.a
    rw [if_neg h1]
    exact OMA.S_oeis_a257314.aux_head _
