import OMAReductions.R_oeis_a004825_R1

namespace OMA.Aux004825

theorem blocks_gen {β : Type*} [AddCommMonoid β] (f : ℕ → β) (M q : ℕ) :
    (∑ k ∈ Finset.Icc 1 (M * q), f k) =
      ∑ t ∈ Finset.range q, ∑ k ∈ Finset.Icc 1 M, f (k + M * t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [← Finset.Ico_add_one_right_eq_Icc]
    rw [Finset.sum_Ico_add' f 1 (M + 1) (M * q)]
    rw [show M * (q + 1) + 1 = M + 1 + M * q by rw [Nat.mul_succ]; omega]
    rw [Nat.add_comm 1 (M * q)]
    exact (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm

theorem block_mul (F : ℕ → ℕ) (M q : ℕ) (hF : ∀ a t, F (a + M * t) = F a) :
    ∑ x ∈ Finset.Icc 1 (M * q), F x = q * ∑ a ∈ Finset.Icc 1 M, F a := by
  rw [blocks_gen F M q]
  simp only [hF, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem triple_blocks (G : ℕ → ℕ → ℕ → ℕ) (M q : ℕ)
    (h1 : ∀ a b c t, G (a + M * t) b c = G a b c)
    (h2 : ∀ a b c t, G a (b + M * t) c = G a b c)
    (h3 : ∀ a b c t, G a b (c + M * t) = G a b c) :
    ∑ a ∈ Finset.Icc 1 (M * q), ∑ b ∈ Finset.Icc 1 (M * q), ∑ c ∈ Finset.Icc 1 (M * q), G a b c
      = q ^ 3 * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c := by
  have e3 : ∀ a b, ∑ c ∈ Finset.Icc 1 (M * q), G a b c = q * ∑ c ∈ Finset.Icc 1 M, G a b c :=
    fun a b => block_mul (G a b) M q (fun c t => h3 a b c t)
  have e2 : ∀ a, ∑ b ∈ Finset.Icc 1 (M * q), ∑ c ∈ Finset.Icc 1 M, G a b c
      = q * ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c :=
    fun a => block_mul (fun b => ∑ c ∈ Finset.Icc 1 M, G a b c) M q
      (fun b t => by simp only [h2])
  have e1 : ∑ a ∈ Finset.Icc 1 (M * q), ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c
      = q * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c :=
    block_mul (fun a => ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c) M q
      (fun a t => by simp only [h1])
  calc ∑ a ∈ Finset.Icc 1 (M * q), ∑ b ∈ Finset.Icc 1 (M * q), ∑ c ∈ Finset.Icc 1 (M * q), G a b c
      = ∑ a ∈ Finset.Icc 1 (M * q), ∑ b ∈ Finset.Icc 1 (M * q), q * ∑ c ∈ Finset.Icc 1 M, G a b c := by
        simp only [e3]
    _ = ∑ a ∈ Finset.Icc 1 (M * q), q * (q * ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, e2]
    _ = q * (q * (q * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M, G a b c)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, e1]
    _ = _ := by ring

theorem per_elem (M q k n : ℕ) (hM : 0 < M) (hq : 0 < q) (hk1 : 1 ≤ k) (hk2 : k ≤ M) :
    (∑ t ∈ Finset.range q, if n % (M * q) = (k + M * t) % (M * q) then (1 : ℕ) else 0) =
      if n % M = k % M then 1 else 0 := by
  have hMq : 0 < M * q := Nat.mul_pos hM hq
  have huniq : ∀ t1 t2, t1 < q → t2 < q →
      (k + M * t1) % (M * q) = (k + M * t2) % (M * q) → t1 = t2 := by
    intro t1 t2 h1 h2 h
    have h' : M * t1 ≡ M * t2 [MOD M * q] := Nat.ModEq.add_left_cancel' k h
    have h'' : t1 ≡ t2 [MOD q] := Nat.ModEq.mul_left_cancel' hM.ne' h'
    unfold Nat.ModEq at h''
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h''
  have hred : ∀ t, (k + M * t) % M = k % M := fun t => Nat.add_mul_mod_self_left k M t
  have hmodM : ∀ x, x % (M * q) % M = x % M := fun x => Nat.mod_mod_of_dvd x (dvd_mul_right M q)
  by_cases hnk : n % M = k % M
  · rw [if_pos hnk]
    obtain ⟨t0, ht0, hEq⟩ : ∃ t0, t0 < q ∧ n % (M * q) = (k + M * t0) % (M * q) := by
      obtain ⟨r, hr_def⟩ : ∃ r, r = n % (M * q) := ⟨_, rfl⟩
      rw [← hr_def]
      have hr : r < M * q := by rw [hr_def]; exact Nat.mod_lt _ hMq
      have hrM : r % M = k % M := by rw [hr_def, hmodM]; exact hnk
      have hdiv : r % M + M * (r / M) = r := Nat.mod_add_div r M
      have hs : r / M < q := by
        rw [Nat.div_lt_iff_lt_mul hM]; rwa [mul_comm]
      obtain ⟨s, hsdef⟩ : ∃ s, s = r / M := ⟨_, rfl⟩
      rw [← hsdef] at hdiv hs
      rcases Nat.lt_or_ge k M with hkM | hkM
      · refine ⟨s, hs, ?_⟩
        have hkm : k % M = k := Nat.mod_eq_of_lt hkM
        have hks : k + M * s = r := by
          rw [hrM, hkm] at hdiv; exact hdiv
        rw [hks, Nat.mod_eq_of_lt hr]
      · have hkM' : k = M := le_antisymm hk2 hkM
        have hk0 : k % M = 0 := by rw [hkM', Nat.mod_self]
        have hr0 : r % M = 0 := by rw [hrM, hk0]
        rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · have hr00 : r = 0 := by
            rw [hs0, mul_zero, hr0] at hdiv; omega
          have hq1 : M + M * (q - 1) = M * q := by
            obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
            have h1 : q - 1 = q' := by omega
            rw [h1, hq']; ring
          refine ⟨q - 1, by omega, ?_⟩
          rw [hr00, hkM', hq1, Nat.mod_self]
        · refine ⟨s - 1, by omega, ?_⟩
          have hks : k + M * (s - 1) = r := by
            obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            have h1 : s - 1 = s' := by omega
            rw [h1, hkM']
            rw [hs', hr0] at hdiv
            rw [← hdiv]; ring
          rw [hks, Nat.mod_eq_of_lt hr]
    rw [Finset.sum_eq_single t0]
    · rw [if_pos hEq]
    · intro b hb hne
      exact if_neg (fun hb' => hne (huniq b t0 (Finset.mem_range.mp hb) ht0 (hb'.symm.trans hEq)))
    · intro h; exact absurd (Finset.mem_range.mpr ht0) h
  · rw [if_neg hnk]
    apply Finset.sum_eq_zero
    intro t _
    refine if_neg ?_
    intro h
    apply hnk
    have h2 := congrArg (· % M) h
    simp only [hmodM] at h2
    rw [h2, hred]

end OMA.Aux004825

theorem OMA.solution : OMA.R_oeis_a004825_R1.H1 := by
  unfold OMA.R_oeis_a004825_R1.H1
  intro M q k hM hq hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  unfold OMA.S_oeis_a004825.rho
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have key : ∀ n : ℕ, (∑ t ∈ Finset.range q,
      if n % (M * q) = (k + M * t) % (M * q) then (1 : ℕ) else 0) =
      if n % M = k % M then 1 else 0 :=
    fun n => OMA.Aux004825.per_elem M q k n hM hq hk1 hk2
  simp only [key]
  simp only [Finset.sum_product]
  have hc : ∀ a t, a + M * t ≡ a [MOD M] := fun a t => by
    unfold Nat.ModEq; exact Nat.add_mul_mod_self_left a M t
  refine OMA.Aux004825.triple_blocks
    (fun a b c => if (a ^ 3 + b ^ 3 + c ^ 3) % M = k % M then 1 else 0) M q ?_ ?_ ?_
  · intro a b c t
    have h : ((a + M * t) ^ 3 + b ^ 3 + c ^ 3) % M = (a ^ 3 + b ^ 3 + c ^ 3) % M :=
      (((hc a t).pow 3).add_right (b ^ 3)).add_right (c ^ 3)
    simp only [h]
  · intro a b c t
    have h : (a ^ 3 + (b + M * t) ^ 3 + c ^ 3) % M = (a ^ 3 + b ^ 3 + c ^ 3) % M :=
      (((hc b t).pow 3).add_left (a ^ 3)).add_right (c ^ 3)
    simp only [h]
  · intro a b c t
    have h : (a ^ 3 + b ^ 3 + (c + M * t) ^ 3) % M = (a ^ 3 + b ^ 3 + c ^ 3) % M :=
      ((hc c t).pow 3).add_left (a ^ 3 + b ^ 3)
    simp only [h]
