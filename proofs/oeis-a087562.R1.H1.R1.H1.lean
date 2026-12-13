import OMAReductions.R_oeis_a087562_R1_H1_R1

namespace OMA.A087562Aux
open OMA.S_oeis_a087562

lemma prime_mods (q : ℕ) (hq : q.Prime) (h : 5 < q) : q % 2 ≠ 0 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h0
  · have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0); omega
  · have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  · have := hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0); omega

lemma m2 (p D : ℕ) (a : (p + 1 * D) % 2 ≠ 0) (b : (p + 2 * D) % 2 ≠ 0) : D % 2 = 0 := by
  omega

lemma m3 (p D : ℕ) (a : (p + 1 * D) % 3 ≠ 0) (b : (p + 2 * D) % 3 ≠ 0)
    (c : (p + 3 * D) % 3 ≠ 0) : D % 3 = 0 := by
  rcases (by omega : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2) with h | h | h <;>
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h' | h' | h' <;> omega

lemma m5 (p D : ℕ) (a : (p + 1 * D) % 5 ≠ 0) (b : (p + 2 * D) % 5 ≠ 0)
    (c : (p + 3 * D) % 5 ≠ 0) (d : (p + 4 * D) % 5 ≠ 0) (e : (p + 5 * D) % 5 ≠ 0) :
    D % 5 = 0 := by
  rcases (by omega : D % 5 = 0 ∨ D % 5 = 1 ∨ D % 5 = 2 ∨ D % 5 = 3 ∨ D % 5 = 4) with h | h | h | h | h <;>
  rcases (by omega : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) with h' | h' | h' | h' | h' <;> omega

lemma nd_mem (p n d : ℕ) (hd : 0 < d) (h : ∀ k, 1 ≤ k → k ≤ n → (p + k * d).Prime) :
    0 < nextDiff p n ∧ ∀ k, 1 ≤ k → k ≤ n → (p + k * nextDiff p n).Prime := by
  have hmem : d ∈ {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime} := ⟨hd, h⟩
  have := Nat.sInf_mem ⟨d, hmem⟩
  exact this

lemma nd_le (p n d : ℕ) (hd : 0 < d) (h : ∀ k, 1 ≤ k → k ≤ n → (p + k * d).Prime) :
    nextDiff p n ≤ d := by
  have hmem : d ∈ {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k * d).Prime} := ⟨hd, h⟩
  exact Nat.sInf_le hmem

lemma mono (n : ℕ) : stageEnd n ≤ stageEnd (n + 1) := by
  show stageEnd n ≤ stageEnd n + (n + 1) * nextDiff (stageEnd n) (n + 1)
  exact Nat.le_add_right _ _

lemma s1 : stageEnd 1 = 3 := by
  have hpr : ∀ k, 1 ≤ k → k ≤ 1 → (2 + k * 1).Prime := by
    intro k h1 h2
    interval_cases k
    norm_num
  have hle := nd_le 2 1 1 (by norm_num) hpr
  have hpos := (nd_mem 2 1 1 (by norm_num) hpr).1
  have e : stageEnd 1 = 2 + 1 * nextDiff 2 1 := rfl
  omega

lemma key (p n : ℕ) (hp : 5 ≤ p) (hn : 5 ≤ n) : 30 ∣ nextDiff p n := by
  by_cases hne : ∃ d, 0 < d ∧ ∀ k, 1 ≤ k → k ≤ n → (p + k * d).Prime
  · obtain ⟨d, hd, h⟩ := hne
    obtain ⟨hpos, hpr⟩ := nd_mem p n d hd h
    have f1 := prime_mods _ (hpr 1 (by omega) (by omega)) (by omega)
    have f2 := prime_mods _ (hpr 2 (by omega) (by omega)) (by omega)
    have f3 := prime_mods _ (hpr 3 (by omega) (by omega)) (by omega)
    have f4 := prime_mods _ (hpr 4 (by omega) (by omega)) (by omega)
    have f5 := prime_mods _ (hpr 5 (by omega) (by omega)) (by omega)
    have g2 := m2 p _ f1.1 f2.1
    have g3 := m3 p _ f1.2.1 f2.2.1 f3.2.1
    have g5 := m5 p _ f1.2.2 f2.2.2 f3.2.2 f4.2.2 f5.2.2
    omega
  · have h0 : nextDiff p n = 0 := by
      unfold nextDiff
      rw [Nat.sInf_eq_zero]
      right
      ext d
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hd => hne ⟨d, hd.1, hd.2⟩
    rw [h0]
    exact dvd_zero 30

end OMA.A087562Aux

theorem OMA.solution : OMA.R_oeis_a087562_R1_H1_R1.H1 := by
  intro n hn h7
  subst h7
  have h1 := OMA.A087562Aux.s1
  have hm2 := OMA.A087562Aux.nd_mem 3 2 2 (by norm_num) (fun k hk1 hk2 => by interval_cases k <;> norm_num)
  have e2 : OMA.S_oeis_a087562.stageEnd 2 = OMA.S_oeis_a087562.stageEnd 1 + 2 * OMA.S_oeis_a087562.nextDiff (OMA.S_oeis_a087562.stageEnd 1) 2 := rfl
  rw [h1] at e2
  have h5 : 5 ≤ OMA.S_oeis_a087562.stageEnd 6 := by
    have a3 : OMA.S_oeis_a087562.stageEnd 2 ≤ OMA.S_oeis_a087562.stageEnd 3 := OMA.A087562Aux.mono 2
    have a4 : OMA.S_oeis_a087562.stageEnd 3 ≤ OMA.S_oeis_a087562.stageEnd 4 := OMA.A087562Aux.mono 3
    have a5 : OMA.S_oeis_a087562.stageEnd 4 ≤ OMA.S_oeis_a087562.stageEnd 5 := OMA.A087562Aux.mono 4
    have a6 : OMA.S_oeis_a087562.stageEnd 5 ≤ OMA.S_oeis_a087562.stageEnd 6 := OMA.A087562Aux.mono 5
    have := hm2.1
    omega
  show 30 ∣ OMA.S_oeis_a087562.nextDiff (OMA.S_oeis_a087562.stageEnd 6) 7
  exact OMA.A087562Aux.key _ _ h5 (by norm_num)
