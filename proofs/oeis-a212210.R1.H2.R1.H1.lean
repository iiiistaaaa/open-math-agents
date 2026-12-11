import OMAReductions.R_oeis_a212210_R1_H2_R1

theorem OMA.a212210_tab : ∀ r < 30, ((Finset.range 61).filter (fun k => Nat.Coprime (r + k) 30)).card ≤ 17 := by
  decide +kernel

theorem OMA.a212210_pi61 : Nat.primeCounting 61 = 18 := by
  decide +kernel

theorem OMA.a212210_key (x k : ℕ) : Nat.Coprime (x+1+k) 30 ↔ Nat.Coprime ((x+1)%30 + k) 30 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (x+1+k) 30, Nat.gcd_rec 30 (x+1+k), Nat.gcd_comm ((x+1)%30 + k) 30,
    Nat.gcd_rec 30 ((x+1)%30 + k)]
  rw [show ((x+1)%30 + k) % 30 = (x+1+k) % 30 by omega]

theorem OMA.solution : OMA.R_oeis_a212210_R1_H2_R1.H1 := by
  intro x y hy hyx h
  subst h
  have hx : 61 ≤ x := hyx
  have h1 : Nat.primeCounting (x+61) = Nat.primeCounting x + Nat.count (fun k => Nat.Prime (x+1+k)) 61 := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    rw [show x + 61 + 1 = (x+1) + 61 by omega, Nat.count_add]
  have h2 : Nat.count (fun k => Nat.Prime (x+1+k)) 61 ≤ 17 := by
    rw [Nat.count_eq_card_filter_range]
    calc ((Finset.range 61).filter (fun k => Nat.Prime (x+1+k))).card
        ≤ ((Finset.range 61).filter (fun k => Nat.Coprime ((x+1)%30 + k) 30)).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter] at hk ⊢
          refine ⟨hk.1, (OMA.a212210_key x k).1 ?_⟩
          apply (Nat.Prime.coprime_iff_not_dvd hk.2).2
          intro hd
          have := Nat.le_of_dvd (by norm_num) hd
          omega
      _ ≤ 17 := OMA.a212210_tab _ (Nat.mod_lt _ (by norm_num))
  rw [h1, OMA.a212210_pi61]
  omega
