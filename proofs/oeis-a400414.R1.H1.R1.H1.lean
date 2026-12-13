import OMAReductions.R_oeis_a400414_R1_H1_R1

def OMA.myPrimeDec : DecidablePred Nat.Prime := fun n => decidable_of_iff' _ Nat.prime_def_lt

theorem OMA.count_inst (n : ℕ) (i j : DecidablePred Nat.Prime) :
    @Nat.count Nat.Prime i n = @Nat.count Nat.Prime j n := by
  have : i = j := Subsingleton.elim _ _
  subst this
  rfl

theorem OMA.sInf_eq_of (b r : ℕ) (hr : r.Prime) (hbr : b < r)
    (hmin : ∀ q, b < q → q < r → ¬ q.Prime) :
    sInf {q : ℕ | q.Prime ∧ b < q} = r := by
  have hmem : r ∈ {q : ℕ | q.Prime ∧ b < q} := ⟨hr, hbr⟩
  have hne : ({q : ℕ | q.Prime ∧ b < q}).Nonempty := ⟨r, hmem⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hm := Nat.sInf_mem hne
    obtain ⟨h1, h2⟩ := hm
    by_contra h
    exact hmin _ h2 (by omega) h1

open OMA.S_oeis_a400414 in
open scoped Classical in
theorem OMA.adv_of (p c b r : ℕ) (hc : @Nat.count Nat.Prime OMA.myPrimeDec p = c)
    (hb : (if Odd (c + 1) then 2 * p else p / 2) = b)
    (hr : r.Prime) (hbr : b < r) (hmin : ∀ q, b < q → q < r → ¬ q.Prime) :
    advance p = r := by
  have hc' : Nat.count Nat.Prime p = c := (OMA.count_inst p _ OMA.myPrimeDec).trans hc
  show sInf {q : ℕ | q.Prime ∧ (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) < q} = r
  rw [hc', hb]
  exact OMA.sInf_eq_of b r hr hbr hmin

theorem OMA.it_step {f : ℕ → ℕ} {n a b c : ℕ} (h : f a = b) (h2 : f^[n] b = c) :
    f^[n+1] a = c := by
  show f^[n] (f a) = c
  rw [h, h2]

theorem OMA.solution : OMA.R_oeis_a400414_R1_H1_R1.H1 := by
  show OMA.S_oeis_a400414.advance^[13] 11 = 11
  have h11 := OMA.adv_of 11 4 22 23 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h23 := OMA.adv_of 23 8 46 47 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h47 := OMA.adv_of 47 14 94 97 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h97 := OMA.adv_of 97 24 194 197 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h197 := OMA.adv_of 197 44 394 397 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h397 := OMA.adv_of 397 77 198 199 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h199 := OMA.adv_of 199 45 99 101 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h101 := OMA.adv_of 101 25 50 53 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h53 := OMA.adv_of 53 15 26 29 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h29 := OMA.adv_of 29 9 14 17 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h17 := OMA.adv_of 17 6 34 37 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h37 := OMA.adv_of 37 11 18 19 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  have h19 := OMA.adv_of 19 7 9 11 (by decide +kernel) (by first | decide | norm_num [Nat.odd_iff]) (by norm_num) (by norm_num) (by intro q h1 h2; first | omega | (interval_cases q <;> norm_num))
  exact OMA.it_step h11 (OMA.it_step h23 (OMA.it_step h47 (OMA.it_step h97 (OMA.it_step h197 (OMA.it_step h397 (OMA.it_step h199 (OMA.it_step h101 (OMA.it_step h53 (OMA.it_step h29 (OMA.it_step h17 (OMA.it_step h37 (OMA.it_step h19 rfl))))))))))))
