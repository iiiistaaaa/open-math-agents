import OMAReductions.R_oeis_a000961_R2_H2_R3_H1_R1

namespace OMA.AuxA961

open Finset

noncomputable def hg (v j : ℕ) : ℝ := 1/(2*(v:ℝ)+2+2*(j:ℝ))

lemma term_bound (v i : ℕ) :
    (1:ℝ)/(2*(v:ℝ)+3+2*(i:ℝ)) ≤ 1/(3*(2*(v:ℝ)+3)) +
      3*(2*(v:ℝ)+3)/8 * (1/(2*(v:ℝ)+2+2*(i:ℝ)) - 1/(2*(v:ℝ)+2+2*((i:ℝ)+1))) := by
  have hfd : (1:ℝ)/(2*(v:ℝ)+2+2*(i:ℝ)) - 1/(2*(v:ℝ)+2+2*((i:ℝ)+1)) =
      2/((2*(v:ℝ)+2+2*(i:ℝ))*(2*(v:ℝ)+2+2*((i:ℝ)+1))) := by
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hfd]
  have i1 : (1:ℝ)/(2*(v:ℝ)+3+2*(i:ℝ)) ≤ 1/(3*(2*(v:ℝ)+3)) +
      3*(2*(v:ℝ)+3)/(4*(2*(v:ℝ)+3+2*(i:ℝ))^2) := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 2*(v:ℝ)+3+2*(i:ℝ) by positivity)
      (sq_nonneg (2*(2*(v:ℝ)+3+2*(i:ℝ)) - 3*(2*(v:ℝ)+3)))]
  have i2 : 3*(2*(v:ℝ)+3)/(4*(2*(v:ℝ)+3+2*(i:ℝ))^2) ≤
      3*(2*(v:ℝ)+3)/8 * (2/((2*(v:ℝ)+2+2*(i:ℝ))*(2*(v:ℝ)+2+2*((i:ℝ)+1)))) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0:ℝ) ≤ (v:ℝ) by positivity, show (0:ℝ) ≤ (i:ℝ) by positivity]
  linarith

lemma final_ineq (v : ℕ) :
    (2*(v:ℝ)+2) * (1/(3*(2*(v:ℝ)+3))) +
      3*(2*(v:ℝ)+3)/8 * (1/(2*(v:ℝ)+2) - 1/(3*(2*(v:ℝ)+2))) ≤ 2/3 := by
  rw [mul_one_div, div_sub_div _ _ (by positivity) (by positivity), div_mul_div_comm,
    div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  have hv : (0:ℝ) ≤ (v:ℝ) := Nat.cast_nonneg v
  nlinarith [sq_nonneg (v:ℝ), pow_nonneg hv 3, pow_nonneg hv 4, hv]

lemma harm_bound (v : ℕ) :
    (∑ i ∈ Finset.range (2*v+2), (1:ℝ)/(2*(v:ℝ)+3+2*(i:ℝ))) ≤ 2/3 := by
  have hstep : ∀ i ∈ Finset.range (2*v+2), (1:ℝ)/(2*(v:ℝ)+3+2*(i:ℝ)) ≤
      1/(3*(2*(v:ℝ)+3)) + 3*(2*(v:ℝ)+3)/8 * (hg v i - hg v (i+1)) := by
    intro i _
    unfold hg
    push_cast
    exact term_bound v i
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have h0 : hg v 0 = 1/(2*(v:ℝ)+2) := by unfold hg; simp
  have hn : hg v (2*v+2) = 1/(3*(2*(v:ℝ)+2)) := by
    unfold hg
    push_cast
    congr 1
    ring
  rw [h0, hn, show ((2*v+2 : ℕ):ℝ) = 2*(v:ℝ)+2 by push_cast; ring]
  exact final_ineq v

lemma rearr (U : Finset ℕ) : ∀ a : ℝ, 0 < a → (∀ p ∈ U, Odd p ∧ a ≤ (p:ℝ)) →
    (∑ p ∈ U, (1:ℝ)/(p:ℝ)) ≤ ∑ i ∈ Finset.range U.card, (1:ℝ)/(a + 2*(i:ℝ)) := by
  induction U using Finset.induction_on_min with
  | empty => intro a _ _; simp
  | insert m s hm ih =>
    intro a ha hU
    have hms : m ∉ s := fun h => lt_irrefl m (hm m h)
    rw [Finset.sum_insert hms, Finset.card_insert_of_notMem hms, Finset.sum_range_succ']
    have hmU := hU m (Finset.mem_insert_self m s)
    have hrest : ∀ p ∈ s, Odd p ∧ a + 2 ≤ (p:ℝ) := by
      intro p hp
      have hpU := hU p (Finset.mem_insert_of_mem hp)
      have hlt := hm p hp
      obtain ⟨k1, hk1⟩ := hmU.1
      obtain ⟨k2, hk2⟩ := hpU.1
      have h2 : m + 2 ≤ p := by omega
      have h2' : ((m:ℝ) + 2) ≤ (p:ℝ) := by exact_mod_cast h2
      exact ⟨hpU.1, by linarith [hmU.2]⟩
    have ih' := ih (a+2) (by linarith) hrest
    have hre : ∑ i ∈ Finset.range s.card, (1:ℝ)/(a + 2*((i+1:ℕ):ℝ)) =
        ∑ i ∈ Finset.range s.card, (1:ℝ)/(a + 2 + 2*(i:ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      congr 1
      ring
    have hm1 : (1:ℝ)/(m:ℝ) ≤ 1/(a + 2*((0:ℕ):ℝ)) := by
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact one_div_le_one_div_of_le ha hmU.2
    linarith

lemma exists_lower (S : Finset ℕ) :
    ∀ j ≤ S.card, ∃ V ⊆ S, V.card = j ∧ ∀ p ∈ V, ∀ q ∈ S, q ∉ V → p < q := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro j hj
    exact ⟨∅, Finset.empty_subset _, by rw [Finset.card_empty] at hj ⊢; omega, by simp⟩
  | insert a s ha ih =>
    intro j hj
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem has] at hj
    rcases j with _ | j
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨V, hVs, hVc, hVo⟩ := ih j (by omega)
      refine ⟨insert a V, Finset.insert_subset_insert a hVs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun h => has (hVs h)), hVc]
      · intro p hp q hq hqV
        rw [Finset.mem_insert] at hp hq
        have hqa : q ≠ a := fun h => hqV (by rw [h]; exact Finset.mem_insert_self a V)
        have hqs : q ∈ s := hq.resolve_left hqa
        have hqV' : q ∉ V := fun h => hqV (Finset.mem_insert_of_mem h)
        rcases hp with rfl | hp
        · exact ha q hqs
        · exact hVo p hp q hqs hqV'

lemma sum_erase_eq (U : Finset ℕ) (hU : ∀ p ∈ U, 0 < p) :
    ((∑ p ∈ U, ∏ q ∈ U.erase p, q : ℕ) : ℝ) = (∏ p ∈ U, (p:ℝ)) * ∑ p ∈ U, 1/(p:ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hU p hp; omega)
  calc ∏ q ∈ U.erase p, (q:ℝ) = ((p:ℝ) * ∏ q ∈ U.erase p, (q:ℝ)) * (1/(p:ℝ)) := by
        rw [mul_comm (p:ℝ), mul_assoc, mul_one_div_cancel hp0, mul_one]
    _ = (∏ q ∈ U, (q:ℝ)) * (1/(p:ℝ)) := by
        congr 1
        exact Finset.mul_prod_erase U (fun x : ℕ => (x:ℝ)) hp

end OMA.AuxA961

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R3_H1_R1.H1 := by
  unfold OMA.R_oeis_a000961_R2_H2_R3_H1_R1.H1
  intro S hk hS
  obtain ⟨V, hVS, hVc, hVo⟩ := OMA.AuxA961.exists_lower S (S.card / 3) (Nat.div_le_self _ _)
  have hcardU : (S \ V).card + V.card = S.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hVS]
  have hodd3 : ∀ p ∈ S, Odd p ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hpr, ⟨t, ht⟩⟩ := hS p hp
    have := hpr.two_le
    exact ⟨⟨t, ht⟩, by omega⟩
  have hVpos : 0 < V.card := by omega
  have hVne : V.Nonempty := Finset.card_pos.mp hVpos
  have hUlow : ∀ q ∈ S \ V, Odd q ∧ 2 * V.card + 3 ≤ q := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    obtain ⟨⟨t, ht⟩, hq3⟩ := hodd3 q hq.1
    have hc : V.card ≤ (Finset.range (q/2 - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p/2 - 1)
      · intro p hp
        have hp' : p ∈ V := by simpa using hp
        obtain ⟨⟨s1, hs1⟩, hp3⟩ := hodd3 p (hVS hp')
        have hpq := hVo p hp' q hq.1 hq.2
        have hlt : p/2 - 1 < q/2 - 1 := by omega
        simpa using hlt
      · intro x hx y hy hxy
        have hx' : x ∈ V := by simpa using hx
        have hy' : y ∈ V := by simpa using hy
        obtain ⟨⟨s1, hs1⟩, hx3⟩ := hodd3 x (hVS hx')
        obtain ⟨⟨s2, hs2⟩, hy3⟩ := hodd3 y (hVS hy')
        have hxy' : x/2 - 1 = y/2 - 1 := hxy
        omega
    rw [Finset.card_range] at hc
    exact ⟨⟨t, ht⟩, by omega⟩
  refine ⟨S \ V, V, (Finset.sdiff_union_of_subset hVS).symm, Finset.sdiff_disjoint, hVc, ?_, ?_, ?_⟩
  · intro p hp q hq
    rw [Finset.mem_sdiff] at hq
    exact hVo p hp q hq.1 hq.2
  · have hMV : V.max' hVne ∈ V := Finset.max'_mem V hVne
    have h1 : (∏ p ∈ V, p) ≤ (V.max' hVne) ^ V.card := by
      apply Finset.prod_le_pow_card
      intro p hp
      exact Finset.le_max' V p hp
    have h2 : (V.max' hVne + 1) ^ (S \ V).card ≤ ∏ p ∈ S \ V, p := by
      apply Finset.pow_card_le_prod
      intro q hq
      rw [Finset.mem_sdiff] at hq
      exact hVo _ hMV q hq.1 hq.2
    calc (∏ p ∈ V, p)^2 ≤ ((V.max' hVne) ^ V.card)^2 := Nat.pow_le_pow_left h1 2
      _ = (V.max' hVne) ^ (2 * V.card) := by ring
      _ < (V.max' hVne + 1) ^ (2 * V.card) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      _ ≤ (V.max' hVne + 1) ^ (S \ V).card := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      _ ≤ ∏ p ∈ S \ V, p := h2
  · have hUpos : ∀ p ∈ S \ V, 0 < p := fun p hp => by have := (hUlow p hp).2; omega
    have hSig : (∑ p ∈ S \ V, (1:ℝ)/(p:ℝ)) ≤ 2/3 := by
      have hr := OMA.AuxA961.rearr (S \ V) (2*(V.card:ℝ)+3) (by positivity)
        (fun p hp => ⟨(hUlow p hp).1, by exact_mod_cast (hUlow p hp).2⟩)
      refine hr.trans (le_trans ?_ (OMA.AuxA961.harm_bound V.card))
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i _ _
        positivity
    have hP : (0:ℝ) ≤ ∏ p ∈ S \ V, (p:ℝ) := by positivity
    have hreal : (3:ℝ) * ((∑ p ∈ S \ V, ∏ q ∈ (S \ V).erase p, q : ℕ) : ℝ) ≤
        2 * ((∏ p ∈ S \ V, p : ℕ) : ℝ) := by
      rw [OMA.AuxA961.sum_erase_eq (S \ V) hUpos, Nat.cast_prod]
      nlinarith [mul_le_mul_of_nonneg_left hSig hP]
    exact_mod_cast hreal
