import OMAReductions.R_oeis_a245206_R1

namespace OMA.Aux245206

def S (p n : ℕ) : ZMod p :=
  ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (4 * (k : ZMod p) + 1) ^ n

theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have := Int.le_of_dvd (by norm_num) h'
  omega

theorem shift {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (4 * (k : ZMod p) + 4 + 1) ^ n = 2 - S p n := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hm : Even m := by
    have hodd : Odd (m+1) := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have h1 : ∑ k ∈ Finset.range (m+1), (-1 : ZMod (m+1)) ^ k * (4 * (k : ZMod (m+1)) + 4 + 1) ^ n
      = ∑ k ∈ Finset.range m, (-1 : ZMod (m+1)) ^ k * (4 * (k : ZMod (m+1)) + 4 + 1) ^ n
        + (-1 : ZMod (m+1)) ^ m * (4 * (m : ZMod (m+1)) + 4 + 1) ^ n :=
    Finset.sum_range_succ (fun k => (-1 : ZMod (m+1)) ^ k * (4 * (k : ZMod (m+1)) + 4 + 1) ^ n) m
  have h2 : S (m+1) n = ∑ k ∈ Finset.range m, (-1 : ZMod (m+1)) ^ (k+1) * (4 * ((k+1 : ℕ) : ZMod (m+1)) + 1) ^ n
        + (-1 : ZMod (m+1)) ^ 0 * (4 * ((0:ℕ) : ZMod (m+1)) + 1) ^ n :=
    Finset.sum_range_succ' (fun k => (-1 : ZMod (m+1)) ^ k * (4 * (k : ZMod (m+1)) + 1) ^ n) m
  have h3 : ∑ k ∈ Finset.range m, (-1 : ZMod (m+1)) ^ (k+1) * (4 * ((k+1 : ℕ) : ZMod (m+1)) + 1) ^ n
      = - ∑ k ∈ Finset.range m, (-1 : ZMod (m+1)) ^ k * (4 * (k : ZMod (m+1)) + 4 + 1) ^ n := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hcast : ((m : ZMod (m+1)) + 1) = 0 := by
    have := ZMod.natCast_self (m+1)
    push_cast at this
    exact this
  have h4 : (4 * (m : ZMod (m+1)) + 4 + 1) = 1 := by linear_combination 4 * hcast
  rw [h1, h2, h3, h4, hm.neg_one_pow]
  simp only [one_pow, mul_one, pow_zero, Nat.cast_zero, mul_zero, zero_add]
  ring

theorem expand {p : ℕ} (n : ℕ) :
    ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (4 * (k : ZMod p) + 4 + 1) ^ n
      = ∑ j ∈ Finset.range (n+1), (n.choose j : ZMod p) * 4 ^ (n - j) * S p j := by
  unfold S
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (4 * (k : ZMod p) + 4 + 1) = (4 * (k : ZMod p) + 1) + 4 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem S_rec {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    S p n = 1 - ∑ j : Fin n, (n.choose j.val : ZMod p) * (2 * 4 ^ (n - 1 - j.val)) * S p j.val := by
  have : Fact p.Prime := ⟨hp⟩
  have h := (shift hp hp3 n).symm.trans (expand n)
  rw [Finset.sum_range_succ] at h
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ZMod p) * (2 * 4 ^ (n - 1 - j)) * S p j) n]
  have h2 : ∑ j ∈ Finset.range n, (n.choose j : ZMod p) * 4 ^ (n - j) * S p j
      = 2 * ∑ j ∈ Finset.range n, (n.choose j : ZMod p) * (2 * 4 ^ (n - 1 - j)) * S p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < n := Finset.mem_range.mp hj
    obtain ⟨t, ht⟩ : ∃ t, n - j = t + 1 := ⟨n - 1 - j, by omega⟩
    have ht2 : n - 1 - j = t := by omega
    rw [ht, ht2, pow_succ]
    ring
  have h2ne := two_ne_zero_zmod hp hp3
  have key : (2 : ZMod p) * (S p n - (1 - ∑ j ∈ Finset.range n,
      (n.choose j : ZMod p) * (2 * 4 ^ (n - 1 - j)) * S p j)) = 0 := by
    linear_combination -h - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h2ne)

end OMA.Aux245206

theorem OMA.solution : OMA.R_oeis_a245206_R1.H1 := by
  intro p u hp hp3 hu
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ n, (u n : ZMod p) = OMA.Aux245206.S p n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs : ∀ j : Fin n, ((u j.val : ℤ) : ZMod p) = OMA.Aux245206.S p j.val :=
        fun j => ih j.val j.isLt
      rw [hu n, OMA.Aux245206.S_rec hp hp3 n]
      push_cast
      simp only [hs]
  exact key (p - 3)
