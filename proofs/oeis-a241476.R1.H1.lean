import OMAReductions.R_oeis_a241476_R1

theorem a241476_h1_mods {p : ℕ} (hp : p.Prime) (hbig : 8192 < p)
    (hall : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q = 2) : p % 4 = 1 ∧ p % 5 = 2 := by
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp5 : p % 5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p - 1) with ⟨m, hm⟩ | ⟨q, hq, hqd, hqo⟩
  · rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
    · rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos s with h0 | hs
        · subst h0; norm_num at hm; omega
        have e : 2 ^ (2 * (2 * s)) = 16 ^ s := by
          rw [pow_mul (2:ℕ) 2 (2 * s), pow_mul (2 ^ 2 : ℕ) 2 s] <;> norm_num
        have h16 : 16 ^ s % 5 = 1 := by rw [Nat.pow_mod]; norm_num
        have h4 : 4 ∣ 16 ^ s := dvd_pow (by norm_num) hs.ne'
        rw [e] at hm
        generalize 16 ^ s = X at hm h16 h4
        omega
      · have e : 2 ^ (2 * (2 * s + 1)) = 16 ^ s * 4 := by
          rw [pow_mul (2:ℕ) 2 (2 * s + 1), pow_succ (2 ^ 2 : ℕ) (2 * s),
            pow_mul (2 ^ 2 : ℕ) 2 s] <;> norm_num
        have h16 : 16 ^ s % 5 = 1 := by rw [Nat.pow_mod]; norm_num
        rw [e] at hm
        generalize 16 ^ s = X at hm h16
        omega
    · have e : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by
        rw [pow_succ (2:ℕ) (2 * t), pow_mul (2:ℕ) 2 t] <;> norm_num
      have h4 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [e] at hm
      generalize 4 ^ t = X at hm h4
      omega
  · have := hall q hq hqd
    subst this
    rw [Nat.odd_iff] at hqo
    omega

theorem OMA.solution : OMA.R_oeis_a241476_R1.H1 := by
  unfold OMA.R_oeis_a241476_R1.H1
  intro p hbig hp hall
  obtain ⟨h4, h5⟩ := a241476_h1_mods hp hbig hall
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨2, by norm_num; omega, ?_⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 5) h4 (by norm_num)
  have h52 : legendreSym 5 (p : ℤ) = -1 := by
    have hmod : legendreSym 5 (p : ℤ) = legendreSym 5 2 := by
      rw [legendreSym.mod 5 (p : ℤ)]
      congr 1
      push_cast
      omega
    rw [hmod]
    first
      | (rw [legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num)
      | (rw [legendreSym.at_two (by norm_num)]; decide)
      | (rcases legendreSym.eq_one_or_neg_one 5 (a := 2) (by decide) with h | h
         · have := legendreSym.eq_pow 5 2
           rw [h] at this
           exact absurd this (by decide)
         · exact h)
  have hpow := legendreSym.eq_pow p ((5 : ℕ) : ℤ)
  rw [← hrec, h52] at hpow
  have key : (5 : ZMod p) ^ (p / 2) = -1 := by
    have h := hpow
    push_cast at h
    exact h.symm
  have hp2 : (p - 1) / 2 = p / 2 := by omega
  rw [hp2]
  intro h
  have h' : (5 : ZMod p) ^ (p / 2) = 1 := by
    have e : ((2 ^ 2 + 1 : ℕ) : ZMod p) = 5 := by norm_num
    first
      | (rw [e] at h; exact h)
      | simpa [e] using h
      | (norm_num at h; exact h)
  rw [key] at h'
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -h'
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have := Nat.le_of_dvd (by norm_num) hd
  omega
