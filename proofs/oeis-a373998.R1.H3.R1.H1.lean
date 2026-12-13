import OMAReductions.R_oeis_a373998_R1_H3_R1

namespace OMA.AuxA373998
open OMA.S_oeis_a373998

def S (L : List ℕ) : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getD 0 0) ∧ Nat.Coprime m (L.getD 1 0) ∧
    ∃ x ∈ L.drop 2, 1 < Nat.gcd m x}

def Inv (L : List ℕ) : Prop := ∃ x0 x1 x2 : ℕ, ∃ rest : List ℕ, L = x0 :: x1 :: x2 :: rest ∧ 1 < x0 ∧ 1 < x1 ∧ 1 < x2 ∧
  Nat.Coprime x0 x1 ∧ Nat.Coprime x0 x2 ∧ Nat.Coprime x1 x2 ∧ 1 ∈ L

theorem S_nonempty {L : List ℕ} (h : Inv L) : (S L).Nonempty := by
  obtain ⟨x0, x1, x2, rest, rfl, h0, h1, h2, c01, c02, c12, h1L⟩ := h
  obtain ⟨N, hNdef⟩ : ∃ N, N = (x0 :: x1 :: x2 :: rest).sum + 1 := ⟨_, rfl⟩
  have hN : N < x2 ^ N := by
    first
    | exact Nat.lt_pow_self h2
    | exact Nat.lt_pow_self h2 N
  refine ⟨x2 ^ N, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · show Nat.Coprime (x2 ^ N) x0
    exact Nat.Coprime.pow_left N c02.symm
  · show Nat.Coprime (x2 ^ N) x1
    exact Nat.Coprime.pow_left N c12.symm
  · refine ⟨x2, ?_, ?_⟩
    · show x2 ∈ x2 :: rest
      simp
    · rw [Nat.gcd_eq_right (dvd_pow_self x2 (by omega))]
      exact h2

theorem inv_step {L : List ℕ} (h : Inv L) : Inv (next L :: L) := by
  have hm : next L ∈ S L := Nat.sInf_mem (S_nonempty h)
  obtain ⟨x0, x1, x2, rest, rfl, h0, h1, h2, c01, c02, c12, h1L⟩ := h
  generalize next (x0 :: x1 :: x2 :: rest) = m at hm ⊢
  obtain ⟨hpos, hnot, cop0, cop1, -⟩ := hm
  have hm1 : m ≠ 1 := fun e => hnot (e ▸ h1L)
  refine ⟨m, x0, x1, x2 :: rest, rfl, by omega, h0, h1, cop0, cop1, c01, List.mem_cons_of_mem _ h1L⟩

theorem inv_zero : Inv (terms 0) := by
  show Inv [5, 3, 2, 1]
  exact ⟨5, 3, 2, [1], rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem inv_terms : ∀ k, Inv (terms k)
  | 0 => inv_zero
  | k + 1 => by
    show Inv (next (terms k) :: terms k)
    exact inv_step (inv_terms k)

end OMA.AuxA373998

theorem OMA.solution : OMA.R_oeis_a373998_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a373998_R1_H3_R1.H1
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  unfold OMA.S_oeis_a373998.a
  split_ifs with h0 h4
  · omega
  · interval_cases n <;> first | decide | rfl | simp
  · obtain ⟨k, hk⟩ : ∃ k, n - 4 = k + 1 := ⟨n - 5, by omega⟩
    rw [hk]
    show 1 ≤ OMA.S_oeis_a373998.next (OMA.S_oeis_a373998.terms k)
    have := Nat.sInf_mem (OMA.AuxA373998.S_nonempty (OMA.AuxA373998.inv_terms k))
    exact this.1
