import OMAReductions.R_oeis_a370500_R1_H1_R1

namespace OMA.A370500Aux
open OMA.S_oeis_a370500

theorem mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | y :: ys, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := mem_le_sum ys x h; omega

theorem sopfr_ne_one (h : ℕ) : sopfr h ≠ 1 := by
  unfold sopfr
  intro h1
  have hp : ∀ q ∈ Nat.primeFactorsList h, 2 ≤ q :=
    fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le
  generalize Nat.primeFactorsList h = l at hp h1
  rcases l with _ | ⟨x, xs⟩
  · simp at h1
  · have := hp x (by simp)
    simp only [List.sum_cons] at h1
    omega

theorem exists_mem' (l : List ℕ) (h : ℕ) (hh : 0 < h) :
    ∃ m, 0 < m ∧ m ∉ l ∧ Nat.Coprime m h ∧ ¬ Nat.Coprime (sopfr m) (sopfr h) := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (l.sum + h + 1)
  have hp2 := hp.two_le
  have s1 : sopfr h ≠ 1 := sopfr_ne_one h
  obtain ⟨s, hs⟩ : ∃ s, s = sopfr h := ⟨_, rfl⟩
  rw [← hs] at s1 ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = max s 1 := ⟨_, rfl⟩
  have t1 : 1 ≤ t := by omega
  have hpow : p ≤ p ^ t := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) t1
  have hsop : sopfr (p ^ t) = t * p := by
    unfold sopfr
    rw [hp.primeFactorsList_pow, List.sum_replicate, smul_eq_mul]
  refine ⟨p ^ t, pow_pos hp.pos t, ?_, ?_, ?_⟩
  · intro hm
    have := le_trans hpow (mem_le_sum l _ hm)
    omega
  · apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd hh hd
    omega
  · rw [hsop]
    intro hc
    have hc' : Nat.gcd (t * p) s = 1 := hc
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · have hd : p ∣ Nat.gcd (t * p) s :=
        Nat.dvd_gcd (dvd_mul_left p t) (by rw [h0]; exact dvd_zero p)
      rw [hc'] at hd
      have := Nat.le_of_dvd one_pos hd
      omega
    · have hts : t = s := by omega
      have hd : s ∣ Nat.gcd (t * p) s :=
        Nat.dvd_gcd (by rw [hts]; exact dvd_mul_right s p) dvd_rfl
      rw [hc'] at hd
      have := Nat.le_of_dvd one_pos hd
      omega

theorem next_mem (l : List ℕ) (hh : 0 < l.headD 0) : 0 < next l ∧ next l ∉ l := by
  obtain ⟨m, h1, h2, h3, h4⟩ := exists_mem' l _ hh
  have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.headD 0) ∧
      ¬ Nat.Coprime (sopfr m) (sopfr (l.headD 0))}).Nonempty := ⟨m, h1, h2, h3, h4⟩
  have hmem := Nat.sInf_mem hne
  rw [Set.mem_setOf_eq] at hmem
  exact ⟨hmem.1, hmem.2.1⟩

theorem headD_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l ≠ [] → 0 < l.headD 0
  | [], _, h => absurd rfl h
  | x :: _, h, _ => h x (by simp)

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem inv (k : ℕ) : (terms k).Nodup ∧ (∀ x ∈ terms k, 0 < x) ∧ terms k ≠ [] := by
  induction k with
  | zero =>
    show List.Nodup [2, 1] ∧ (∀ x ∈ [2, 1], 0 < x) ∧ [2, 1] ≠ []
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hh : 0 < (terms k).headD 0 := headD_pos _ h2 h3
    obtain ⟨n1, n2⟩ := next_mem _ hh
    rw [terms_succ]
    refine ⟨List.nodup_cons.2 ⟨n2, h1⟩, ?_, List.cons_ne_nil _ _⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact n1
    · exact h2 x hx

theorem len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

theorem stable (j i : ℕ) (hi : i < j + 2) :
    ∀ d, (terms (j + d)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have hl : i < (terms (j + d)).reverse.length := by
      rw [List.length_reverse, len]; omega
    have e : terms (j + (d + 1)) = next (terms (j + d)) :: terms (j + d) := terms_succ (j + d)
    rw [e, List.reverse_cons]
    rw [← ih]
    first
      | exact List.getD_append _ _ _ _ hl
      | simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (hN : n ≤ N) :
    a n = (terms N).reverse.getD (n - 1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [stable n (n - 1) (by omega) d]

theorem injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  rw [a_eq i hi (max i j) (le_max_left _ _), a_eq j hj (max i j) (le_max_right _ _)] at hij
  have hnd := List.nodup_reverse.2 (inv (max i j)).1
  have hl : (terms (max i j)).reverse.length = max i j + 2 := by
    rw [List.length_reverse, len]
  have h1 : i - 1 < (terms (max i j)).reverse.length := by rw [hl]; omega
  have h2 : j - 1 < (terms (max i j)).reverse.length := by rw [hl]; omega
  have e1 : (terms (max i j)).reverse.getD (i - 1) 0 = (terms (max i j)).reverse[i - 1]'h1 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have e2 : (terms (max i j)).reverse.getD (j - 1) 0 = (terms (max i j)).reverse[j - 1]'h2 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [e1, e2] at hij
  have := (hnd.getElem_inj_iff).1 hij
  omega

end OMA.A370500Aux

theorem OMA.solution : OMA.R_oeis_a370500_R1_H1_R1.H2 := by
  show Set.InjOn OMA.S_oeis_a370500.a {n : ℕ | 1 ≤ n}
  exact OMA.A370500Aux.injOn
