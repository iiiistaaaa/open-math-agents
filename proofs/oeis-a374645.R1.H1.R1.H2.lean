import OMAReductions.R_oeis_a374645_R1_H1_R1

namespace OMA.Aux374645
open OMA.S_oeis_a374645

def Inv (l : List ℕ) : Prop :=
  ∃ t ∈ l.dropLast, 1 < Nat.gcd t (l.getLastD 0) ∧ ∃ q, q.Prime ∧ q ∣ t ∧ ¬ q ∣ l.getLastD 0

lemma lt_pow' (q k : ℕ) (hq : 2 ≤ q) : k < q ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; nlinarith

lemma le_sum' (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

lemma exists_m (l : List ℕ) (h : Inv l) : ∃ m, 1 ≤ m ∧ m ∉ l ∧ Ok l m := by
  obtain ⟨t, ht, hg, q, hq, hqt, hqx⟩ := h
  have h2 : 2 ≤ q := hq.two_le
  obtain ⟨k, hk⟩ : ∃ k, k = l.sum + 1 := ⟨_, rfl⟩
  have hlt : k < q ^ k := lt_pow' q k h2
  refine ⟨q ^ k, ?_, ?_, ?_⟩
  · omega
  · intro hm
    have := le_sum' l _ hm
    omega
  · unfold Ok
    refine ⟨?_, ?_⟩
    · exact (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqx)).symm
    · refine ⟨t, ht, hg, ?_⟩
      have hpos : 0 < Nat.gcd (q ^ k) t := Nat.gcd_pos_of_pos_left _ (by omega)
      have hd : q ∣ Nat.gcd (q ^ k) t := Nat.dvd_gcd (dvd_pow_self q (by omega)) hqt
      have := Nat.le_of_dvd hpos hd
      omega

lemma inv_step (l : List ℕ) (m : ℕ) (hm : Ok l m) : Inv (l ++ [m]) := by
  obtain ⟨hc, t, ht, hg1, hg2⟩ := hm
  have e1 : (l ++ [m]).dropLast = l := by simp
  have e2 : (l ++ [m]).getLastD 0 = m := by simp [List.getLastD_eq_getLast?]
  unfold Inv
  rw [e1, e2]
  have hne : Nat.gcd t (l.getLastD 0) ≠ 1 := by omega
  refine ⟨t, List.dropLast_subset _ ht, by rw [Nat.gcd_comm]; exact hg2,
    Nat.minFac (Nat.gcd t (l.getLastD 0)), Nat.minFac_prime hne, ?_, ?_⟩
  · exact (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  · intro hd
    have h1 : Nat.minFac (Nat.gcd t (l.getLastD 0)) ∣ l.getLastD 0 :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have h3 := Nat.dvd_gcd h1 hd
    rw [Nat.Coprime.gcd_eq_one hc] at h3
    exact (Nat.minFac_prime hne).one_lt.ne' (Nat.dvd_one.1 h3)

lemma tab_succ (N : ℕ) :
    tab (N + 1) = tab N ++ [sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}] := rfl

lemma tab_props (N : ℕ) : Inv (tab N) ∧ (tab N).Nodup ∧ (tab N).length = N + 3 := by
  induction N with
  | zero =>
    refine ⟨?_, ?_, rfl⟩
    · show Inv [1, 6, 2]
      unfold Inv
      exact ⟨6, by decide, by decide, 3, by norm_num, by decide, by decide⟩
    · show [1, 6, 2].Nodup
      decide
  | succ N ih =>
    obtain ⟨hinv, hnd, hlen⟩ := ih
    obtain ⟨_, h2, h3⟩ :=
      Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}) (exists_m _ hinv)
    rw [tab_succ]
    refine ⟨inv_step _ _ h3, ?_, ?_⟩
    · exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.2 ⟨h2, hnd⟩)
    · simp [hlen]

lemma getD_stable (n K : ℕ) (hn : n < K + 3) (L : ℕ) (hL : K ≤ L) :
    (tab L).getD n 0 = (tab K).getD n 0 := by
  induction L, hL using Nat.le_induction with
  | base => rfl
  | succ L hKL ih =>
    rw [tab_succ, ← ih]
    have hlen := (tab_props L).2.2
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]

end OMA.Aux374645

theorem OMA.solution : OMA.R_oeis_a374645_R1_H1_R1.H2 := by
  intro i j hi hj _ hij
  unfold OMA.S_oeis_a374645.a at hij
  obtain ⟨K, hK1, hK2⟩ : ∃ K, i - 1 ≤ K ∧ j - 1 ≤ K := ⟨i + j, by omega, by omega⟩
  have hA := OMA.Aux374645.getD_stable (i-1) (i-1) (by omega) K hK1
  have hB := OMA.Aux374645.getD_stable (j-1) (j-1) (by omega) K hK2
  rw [← hA, ← hB] at hij
  obtain ⟨_, hnd, hlen⟩ := OMA.Aux374645.tab_props K
  simp only [List.getD_eq_getElem?_getD] at hij
  rw [List.getElem?_eq_getElem (by omega : i - 1 < (OMA.S_oeis_a374645.tab K).length),
    List.getElem?_eq_getElem (by omega : j - 1 < (OMA.S_oeis_a374645.tab K).length)] at hij
  simp only [Option.getD_some] at hij
  have := (hnd.getElem_inj_iff).1 hij
  omega
