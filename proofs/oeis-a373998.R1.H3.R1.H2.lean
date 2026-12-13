import OMAReductions.R_oeis_a373998_R1_H3_R1

namespace OMA.Aux373998
open OMA.S_oeis_a373998

def Inv (L : List ℕ) : Prop :=
  ∃ x y z r, L = x :: y :: z :: r ∧ (∀ t ∈ L, 0 < t) ∧ 1 ∈ L ∧ L.Nodup ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧
    Nat.Coprime x y ∧ Nat.Coprime y z ∧ Nat.Coprime x z

lemma lt_pow (p n : ℕ) (hp : 2 ≤ p) : n < p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith

lemma next_mem (L : List ℕ) (h : Inv L) : 0 < next L ∧ next L ∉ L ∧
    Nat.Coprime (next L) (L.getD 0 0) ∧ Nat.Coprime (next L) (L.getD 1 0) := by
  obtain ⟨x, y, z, r, rfl, hpos, h1, hnd, hx, hy, hz, hxy, hyz, hxz⟩ := h
  have hne : ({m : ℕ | 0 < m ∧ m ∉ x :: y :: z :: r ∧ Nat.Coprime m ((x :: y :: z :: r).getD 0 0) ∧
      Nat.Coprime m ((x :: y :: z :: r).getD 1 0) ∧
      ∃ w ∈ (x :: y :: z :: r).drop 2, 1 < Nat.gcd m w}).Nonempty := by
    obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
    obtain ⟨N, hN⟩ : ∃ N, N = (x :: y :: z :: r).sum := ⟨_, rfl⟩
    refine ⟨p ^ (N+1), ?_, ?_, ?_, ?_, ?_⟩
    · exact pow_pos hp.pos _
    · intro hm
      have h1 := List.le_sum_of_mem hm
      have h2 := lt_pow p (N+1) hp.two_le
      omega
    · show Nat.Coprime (p ^ (N+1)) x
      exact Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right hpz hxz).symm
    · show Nat.Coprime (p ^ (N+1)) y
      exact Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right hpz hyz).symm
    · refine ⟨z, by simp, ?_⟩
      have hd : p ∣ Nat.gcd (p ^ (N+1)) z := Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero _)) hpz
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd
      have := hp.two_le
      omega
  have hm := Nat.sInf_mem hne
  obtain ⟨a1, a2, a3, a4, _⟩ := hm
  unfold next
  exact ⟨a1, a2, a3, a4⟩

lemma inv_succ (L : List ℕ) (h : Inv L) : Inv (next L :: L) := by
  have h' := h
  obtain ⟨x, y, z, r, rfl, hpos, h1L, hnd, hx, hy, hz, hxy, hyz, hxz⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := next_mem _ h'
  change Nat.Coprime _ x at h2
  change Nat.Coprime _ y at h3
  refine ⟨_, x, y, z :: r, rfl, ?_, List.mem_cons_of_mem _ h1L, List.nodup_cons.2 ⟨h1, hnd⟩, ?_, hx, hy, h2, hxy, h3⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h0
    · exact hpos t ht
  · by_contra hc
    have e : next (x :: y :: z :: r) = 1 := by omega
    rw [e] at h1
    exact h1 h1L

lemma terms_inv (k : ℕ) : Inv (terms k) := by
  induction k with
  | zero =>
    refine ⟨5, 3, 2, [1], rfl, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  | succ k ih => exact inv_succ _ ih

lemma terms_get (k i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ k + 4) : (terms k)[k + 4 - i]? = some (a i) := by
  induction k generalizing i with
  | zero => interval_cases i <;> simp [terms, a]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k+5) with h | h
    · rw [show k + 1 + 4 - i = (k + 4 - i) + 1 by omega]
      show (next (terms k) :: terms k)[(k + 4 - i) + 1]? = some (a i)
      rw [List.getElem?_cons_succ]
      exact ih i hi1 (by omega)
    · have hi5 : i = k + 5 := by omega
      subst hi5
      rw [show k + 1 + 4 - (k + 5) = 0 by omega]
      have e : a (k+5) = next (terms k) := by
        unfold a
        rw [if_neg (by omega), if_neg (by omega), show k + 5 - 4 = k + 1 by omega]
        rfl
      rw [e]
      show (next (terms k) :: terms k)[0]? = some (next (terms k))
      simp

theorem inj : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  obtain ⟨x, y, z, r, -, -, -, hnd, -⟩ := terms_inv (i + j)
  have e1 := terms_get (i + j) i hi (by omega)
  have e2 := terms_get (i + j) j hj (by omega)
  rw [List.getElem?_eq_some_iff] at e1 e2
  obtain ⟨b1, e1⟩ := e1
  obtain ⟨b2, e2⟩ := e2
  have := (List.Nodup.getElem_inj_iff hnd (hi := b1) (hj := b2)).1 (by rw [e1, e2, hij])
  omega

end OMA.Aux373998

theorem OMA.solution : OMA.R_oeis_a373998_R1_H3_R1.H2 := by
  exact OMA.Aux373998.inj
