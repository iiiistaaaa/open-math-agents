import OMAReductions.R_oeis_a238268_R1_H1_R1

def OMA.primeB238 (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range 18).all (fun d => decide (d < 2) || d == m || m % d != 0)

def OMA.ppB238 (m : ℕ) : Bool :=
  OMA.primeB238 m || (m % 2 == 0 && OMA.primeB238 (m / 2))

def OMA.check238 : Bool :=
  (List.range 301).all (fun n => decide (n < 5) ||
    (List.range (n+1)).any (fun a => OMA.ppB238 a && OMA.ppB238 (n - a)))

theorem OMA.check238_eq : OMA.check238 = true := by decide +kernel

theorem OMA.primeB238_sound (m : ℕ) (hm : m ≤ 300) (h : OMA.primeB238 m = true) : m.Prime := by
  unfold OMA.primeB238 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have h2' : 2 ≤ m := by simpa using h2
  by_contra hp
  have hm1 : m ≠ 1 := by omega
  have hdp := Nat.minFac_prime hm1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
  have hd2 := hdp.two_le
  have hdvd := Nat.minFac_dvd m
  have hd17 : m.minFac < 18 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hne : m.minFac ≠ m := fun e => hp (e ▸ hdp)
  have := hall _ (List.mem_range.2 hd17)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at this
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  omega

theorem OMA.ppB238_sound (m : ℕ) (hm : m ≤ 300) (h : OMA.ppB238 m = true) :
    OMA.S_oeis_a238268.PP m := by
  unfold OMA.ppB238 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (OMA.primeB238_sound m hm h)
  · exact Or.inr ⟨m / 2, OMA.primeB238_sound _ (by omega) h2, by omega⟩

theorem OMA.solution : OMA.R_oeis_a238268_R1_H1_R1.H2 := by
  intro n h300 h4 hne
  have h := List.all_eq_true.1 OMA.check238_eq n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · obtain ⟨a, ha, hab⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at hab
    have ha' := List.mem_range.1 ha
    exact ⟨a, n - a, OMA.ppB238_sound a (by omega) hab.1,
      OMA.ppB238_sound _ (by omega) hab.2, by omega⟩
