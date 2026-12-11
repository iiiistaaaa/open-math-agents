import OMAReductions.R_oeis_a387731_R1_H2_R1

namespace OMA.Aux387731
open OMA.S_oeis_a387731

theorem mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | y :: t, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.sum_cons]; omega
    · have := mem_le_sum t x h
      rw [List.sum_cons]; omega

open Classical in
theorem next_ok (l : List ℕ) (p q : ℕ) (t : List ℕ) (hl : l = p :: q :: t)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) : ok l p q (next l) := by
  subst hl
  simp only [next]
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
  · have hne : ({k | p < k ∧ ok (p :: q :: t) p q k} : Set ℕ).Nonempty := by
      obtain ⟨P, hP1, hP2⟩ := Nat.exists_infinite_primes ((p :: q :: t).sum + 1)
      have hpP : p ≤ (p :: q :: t).sum := mem_le_sum _ _ (by simp)
      have hqP : P ≤ q * P := by nlinarith
      refine ⟨q * P, ?_⟩
      simp only [Set.mem_setOf_eq, ok]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro hmem
        have := mem_le_sum _ _ hmem
        omega
      · have hPp : Nat.Coprime P p := (Nat.Prime.coprime_iff_not_dvd hP2).2 (fun hd => by
          have := Nat.le_of_dvd (by omega) hd
          omega)
        exact Nat.Coprime.mul hc.symm hPp
      · rw [Nat.gcd_eq_right (dvd_mul_right q P)]; omega
    exact (Nat.sInf_mem hne).2

theorem hist_inv : ∀ m, (hist m).Nodup ∧ ∃ p q t, hist m = p :: q :: t ∧ 2 ≤ p ∧ 2 ≤ q ∧ Nat.Coprime p q
  | 0 => ⟨by show ([3, 2, 1] : List ℕ).Nodup; decide, 3, 2, [1], rfl, by norm_num, by norm_num, by norm_num⟩
  | m + 1 => by
    obtain ⟨hnd, p, q, t, hl, hp, hq, hc⟩ := hist_inv m
    obtain ⟨h0, hni, hg1, hg2⟩ := next_ok (hist m) p q t hl hp hq hc
    have h1 : next (hist m) ≠ 1 := by
      intro h1
      rw [h1] at hg2
      simp at hg2
    refine ⟨?_, next (hist m), p, q :: t, ?_, by omega, hp, hg1⟩
    · show (next (hist m) :: hist m).Nodup
      exact List.nodup_cons.2 ⟨hni, hnd⟩
    · show next (hist m) :: hist m = _
      rw [hl]

theorem hist_eq : ∀ m, hist m = ((List.range (m + 3)).map (fun i => a (i + 1))).reverse
  | 0 => by
    show [3, 2, 1] = ((List.range 3).map (fun i => a (i + 1))).reverse
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp [a]
  | m + 1 => by
    have ha : a (m + 3 + 1) = next (hist m) := by
      unfold a
      rw [if_neg (by omega), show m + 3 + 1 - 3 = m + 1 by omega]
      rfl
    have e : hist (m + 1) = next (hist m) :: hist m := rfl
    have hr : List.range (m + 3 + 1) = List.range (m + 3) ++ [m + 3] := List.range_succ
    rw [e, ← ha, show m + 1 + 3 = m + 3 + 1 by omega, hr, List.map_append,
      List.reverse_append, hist_eq m]
    all_goals simp

end OMA.Aux387731

theorem OMA.solution : OMA.R_oeis_a387731_R1_H2_R1.H2 := by
  intro n m hn hm heq _
  obtain ⟨hnd, -⟩ := OMA.Aux387731.hist_inv (n + m)
  rw [OMA.Aux387731.hist_eq, List.nodup_reverse] at hnd
  have h := List.inj_on_of_nodup_map hnd
    (List.mem_range.2 (show n - 1 < n + m + 3 by omega))
    (List.mem_range.2 (show m - 1 < n + m + 3 by omega))
    (by
      show OMA.S_oeis_a387731.a (n - 1 + 1) = OMA.S_oeis_a387731.a (m - 1 + 1)
      rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega]
      exact heq)
  omega
