import OMAReductions.R_oeis_a113889_R1_H2_R1

namespace OMA.Aux113889

def p' (n : ℕ) : Prop := 2 ≤ n ∧ ∀ m < 24, 2 ≤ m → m * m ≤ n → ¬ m ∣ n

instance : DecidablePred p' := fun n => by unfold p'; infer_instance

theorem p'_iff (n : ℕ) (h : n < 576) : Nat.Prime n ↔ p' n := by
  rw [Nat.prime_def_le_sqrt]
  unfold p'
  constructor
  · rintro ⟨h2, hm⟩
    exact ⟨h2, fun m _ hm2 hmm => hm m hm2 (Nat.le_sqrt.2 hmm)⟩
  · rintro ⟨h2, hm⟩
    refine ⟨h2, fun m hm2 hms => ?_⟩
    have hmm := Nat.le_sqrt.1 hms
    exact hm m (by nlinarith) hm2 hmm

theorem count547 : Nat.count Nat.Prime 547 = 100 := by
  rw [Nat.count_eq_card_filter_range]
  rw [Finset.filter_congr (p := Nat.Prime) (q := p')
    (fun x hx => p'_iff x (by simp at hx; omega))]
  decide +kernel

theorem nth100 : Nat.nth Nat.Prime 100 = 547 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 547) (by norm_num)
  rw [count547] at h
  exact h

end OMA.Aux113889

theorem OMA.solution : OMA.R_oeis_a113889_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨1, le_refl _, ?_⟩
  have hp : OMA.S_oeis_a113889.prime 101 = 547 := by
    show Nat.nth Nat.Prime 100 = 547
    exact OMA.Aux113889.nth100
  rw [hp]
  unfold OMA.S_oeis_a113889.prefixed
  have hl : (Nat.digits 10 547).length = 3 := by
    first
      | norm_num [Nat.digits_def']
      | simp
      | decide +kernel
  rw [hl]
  norm_num
