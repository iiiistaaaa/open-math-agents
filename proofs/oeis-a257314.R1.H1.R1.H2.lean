import OMAReductions.R_oeis_a257314_R1_H1_R1

open OMA.S_oeis_a257314

def OMA.Sset (k : ℕ) : Set ℕ :=
  {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)}

theorem OMA.aux_f_succ (k : ℕ) : f (k + 1) = sInf (OMA.Sset k) :: f k := by
  first
  | rfl
  | (rw [f]; rfl)

theorem OMA.aux_le_sum : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.sum
  | [], x, h => by simp at h
  | y :: L, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := OMA.aux_le_sum L x h
      omega

theorem OMA.aux_q (t : ℕ) (ht : Nat.Prime (t - 16)) : ∃ q, Nat.Prime q ∧ q ≠ 2 ∧ q ∣ t := by
  have h2 := ht.two_le
  rcases Nat.even_or_odd t with he | ho
  · have hev : Even (t - 16) := by
      rcases he with ⟨r, hr⟩
      exact ⟨r - 8, by omega⟩
    have h18 := (Nat.Prime.even_iff ht).mp hev
    exact ⟨3, Nat.prime_three, by norm_num, ⟨6, by omega⟩⟩
  · refine ⟨t.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd t⟩
    intro h
    have h2t : 2 ∣ t := by rw [← h]; exact Nat.minFac_dvd t
    rcases ho with ⟨r, hr⟩
    omega

theorem OMA.aux_new (L : List ℕ) (t : ℕ) (ht : Nat.Prime (t - 16)) :
    ∃ m, Nat.Prime (m - 16) ∧ m ∉ L ∧ 1 < Nat.gcd m t := by
  have ht2 := ht.two_le
  obtain ⟨q, hq, hq2, hqt⟩ := OMA.aux_q t ht
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hu : IsUnit (-16 : ZMod q) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have h16 : (16 : ZMod q) = 0 := neg_eq_zero.mp h
    have h' : ((16 : ℕ) : ZMod q) = 0 := by exact_mod_cast h16
    have hd : q ∣ 16 := (CharP.cast_eq_zero_iff (ZMod q) q 16).mp h'
    have h4 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 4 by rw [show (2:ℕ) ^ 4 = 16 by norm_num]; exact hd)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h4)
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu L.sum
  refine ⟨p + 16, by simpa using hp, ?_, ?_⟩
  · intro hm
    have := OMA.aux_le_sum L _ hm
    omega
  · have hqm : q ∣ p + 16 := by
      apply (CharP.cast_eq_zero_iff (ZMod q) q (p + 16)).mp
      push_cast
      rw [hpmod]
      ring
    have hg := Nat.dvd_gcd hqm hqt
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hg
    have := hq.two_le
    omega

theorem OMA.aux_step (k : ℕ) (hpr : ∀ x ∈ f k, Nat.Prime (x - 16)) :
    sInf (OMA.Sset k) ∈ OMA.Sset k := by
  apply Nat.sInf_mem
  obtain ⟨t, T, hT⟩ : ∃ t T, f k = t :: T := by
    cases k with
    | zero => exact ⟨19, [18], rfl⟩
    | succ j => exact ⟨_, _, OMA.aux_f_succ j⟩
  have ht : Nat.Prime (t - 16) := hpr t (by rw [hT]; exact List.mem_cons.mpr (Or.inl rfl))
  obtain ⟨m, h1, h2, h3⟩ := OMA.aux_new (f k) t ht
  refine ⟨m, ?_⟩
  unfold OMA.Sset
  simp only [Set.mem_setOf_eq]
  refine ⟨h1, h2, ?_⟩
  rw [hT]
  exact h3

theorem OMA.aux_inv (k : ℕ) : (f k).Nodup ∧ ∀ x ∈ f k, Nat.Prime (x - 16) := by
  induction k with
  | zero =>
    show ([19, 18] : List ℕ).Nodup ∧ ∀ x ∈ ([19, 18] : List ℕ), Nat.Prime (x - 16)
    refine ⟨by decide, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  | succ k ih =>
    obtain ⟨hnd, hpr⟩ := ih
    have hmem : Nat.Prime (sInf (OMA.Sset k) - 16) ∧ sInf (OMA.Sset k) ∉ f k ∧
        1 < Nat.gcd (sInf (OMA.Sset k)) ((f k).headD 0) := OMA.aux_step k hpr
    rw [OMA.aux_f_succ]
    refine ⟨List.nodup_cons.mpr ⟨hmem.2.1, hnd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hmem.1
    · exact hpr x hx

theorem OMA.aux_a_succ (k : ℕ) : a (k + 3) = sInf (OMA.Sset k) := by
  unfold OMA.S_oeis_a257314.a
  rw [if_neg (show ¬ (k + 3 = 1) by omega)]
  rw [show k + 3 - 2 = k + 1 by omega, OMA.aux_f_succ]
  rfl

theorem OMA.aux_a1 : a 1 = 18 := by
  unfold OMA.S_oeis_a257314.a
  simp

theorem OMA.aux_a2 : a 2 = 19 := by
  unfold OMA.S_oeis_a257314.a
  rw [if_neg (show ¬ ((2:ℕ) = 1) by omega)]
  first
  | rfl
  | simp [f]
  | decide

theorem OMA.aux_sub (k : ℕ) : ∀ x ∈ f k, x ∈ f (k + 1) := by
  intro x hx
  rw [OMA.aux_f_succ]
  exact List.mem_cons_of_mem _ hx

theorem OMA.aux_mem (k : ℕ) : ∀ n, 1 ≤ n → n ≤ k + 2 → a n ∈ f k := by
  induction k with
  | zero =>
    intro n h1 h2
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      rw [OMA.aux_a1]
      show (18:ℕ) ∈ ([19, 18] : List ℕ)
      simp
    · obtain rfl : n = 2 := by omega
      rw [OMA.aux_a2]
      show (19:ℕ) ∈ ([19, 18] : List ℕ)
      simp
  | succ k ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge n (k + 3) with h | h
    · exact OMA.aux_sub k _ (ih n h1 (by omega))
    · obtain rfl : n = k + 3 := by omega
      rw [OMA.aux_a_succ, OMA.aux_f_succ]
      exact List.mem_cons.mpr (Or.inl rfl)

theorem OMA.solution : OMA.R_oeis_a257314_R1_H1_R1.H2 := by
  show Set.InjOn (fun n => OMA.S_oeis_a257314.a n - 16) (Set.Ici 1)
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  have hij' : OMA.S_oeis_a257314.a i - 16 = OMA.S_oeis_a257314.a j - 16 := hij
  have hpi := (OMA.aux_inv i).2 _ (OMA.aux_mem i i hi' (by omega))
  have hpj := (OMA.aux_inv j).2 _ (OMA.aux_mem j j hj' (by omega))
  have h2i := hpi.two_le
  have h2j := hpj.two_le
  have heq : OMA.S_oeis_a257314.a i = OMA.S_oeis_a257314.a j := by omega
  have key : ∀ i j, 1 ≤ i → i < j → OMA.S_oeis_a257314.a i ≠ OMA.S_oeis_a257314.a j := by
    intro i j hi hij
    rcases Nat.lt_or_ge j 3 with h | h
    · obtain rfl : i = 1 := by omega
      obtain rfl : j = 2 := by omega
      rw [OMA.aux_a1, OMA.aux_a2]
      decide
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      have hmi := OMA.aux_mem k i hi (by omega)
      have hs : Nat.Prime (sInf (OMA.Sset k) - 16) ∧ sInf (OMA.Sset k) ∉ OMA.S_oeis_a257314.f k ∧
          1 < Nat.gcd (sInf (OMA.Sset k)) ((OMA.S_oeis_a257314.f k).headD 0) :=
        OMA.aux_step k (OMA.aux_inv k).2
      rw [OMA.aux_a_succ]
      intro h
      rw [h] at hmi
      exact hs.2.1 hmi
  rcases Nat.lt_or_ge i j with h | h
  · exact absurd heq (key i j hi' h)
  · rcases Nat.eq_or_lt_of_le h with h | h
    · exact h.symm
    · exact absurd heq.symm (key j i hj' h)
