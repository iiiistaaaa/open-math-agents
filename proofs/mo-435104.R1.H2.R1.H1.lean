import OMAReductions.R_mo_435104_R1_H2_R1

namespace OMA.AuxMo435104
open OMA.S_mo_435104

theorem entries_zero : entries 0 = fun k => if k=1 ∨ k=2 then 1 else 0 := by
  unfold entries
  rw [Nat.binaryRec_zero]

theorem entries_bit_true (m : ℕ) :
    entries (Nat.bit true m) = fun (k : ℕ) => (k:ℚ) * entries m k + entries m (k-1) := by
  unfold entries
  rw [Nat.binaryRec_eq]
  · first | rfl | simp
  · first | exact Or.inr (fun _ => rfl) | exact fun _ => rfl | simp

theorem ent_aux (r : ℕ) : entries (2^r-1) 0 = 0 ∧ entries (2^r-1) 1 = 1 := by
  induction r with
  | zero =>
    simp [entries_zero]
  | succ r ih =>
    have hb : 2^(r+1)-1 = Nat.bit true (2^r-1) := by
      have := Nat.one_le_two_pow (n := r)
      simp only [Nat.bit_val, pow_succ, Bool.toNat_true]
      omega
    rw [hb, entries_bit_true]
    obtain ⟨h0, h1⟩ := ih
    refine ⟨?_, ?_⟩ <;> simp [h0, h1]

theorem stir_one (n : ℕ) : Nat.stirlingSecond (n+1) 1 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h0 : Nat.stirlingSecond (n+1) 0 = 0 := rfl
    show (0+1) * Nat.stirlingSecond (n+1) (0+1) + Nat.stirlingSecond (n+1) 0 = 1
    first
    | simp [h0, ih]
    | rw [h0, Nat.zero_add, ih]

end OMA.AuxMo435104

theorem OMA.solution : OMA.R_mo_435104_R1_H2_R1.H1 := by
  intro r k _ hk
  subst hk
  show _ = ((Nat.stirlingSecond (r+1+1) 1 : ℕ) : ℚ)
  rw [(OMA.AuxMo435104.ent_aux r).2, OMA.AuxMo435104.stir_one (r+1)]
  simp
