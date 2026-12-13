import OMAReductions.R_oeis_a393928_R1

theorem OMA.solution : OMA.R_oeis_a393928_R1.H2 := by
  unfold OMA.R_oeis_a393928_R1.H2
  intro p d k hp hpd hd hkp
  obtain ⟨M, hM⟩ : ∃ M, M = d * k := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = M.factorial := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = p * F * F := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ j, m j = p * F * (F / j) + 1 := ⟨_, fun _ => rfl⟩
  have hFpos : 0 < F := by rw [hF]; exact Nat.factorial_pos _
  let S := (Finset.range M).filter (fun j => ¬ d ∣ j)
  have hjF : ∀ j ∈ S, j ∣ F ∧ 0 < j ∧ j < M ∧ ¬ d ∣ j := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact absurd (h ▸ dvd_zero d) hj.2
      · exact h
    refine ⟨?_, hj0, hj.1, hj.2⟩
    rw [hF]; exact Nat.dvd_factorial hj0 hj.1.le
  have hmj : ∀ j ∈ S, j * m j = B + j := by
    intro j hj
    obtain ⟨hdv, -, -, -⟩ := hjF j hj
    have hc : j * (F / j) = F := Nat.mul_div_cancel' hdv
    rw [hm, mul_add, mul_one, hB, show j * (p * F * (F / j)) = p * F * (j * (F / j)) by ring, hc]
  have hmpos : ∀ j ∈ S, 2 ≤ m j := by
    intro j hj
    obtain ⟨hdv, hj0, hjM, -⟩ := hjF j hj
    have h1 : 0 < F / j := Nat.div_pos (Nat.le_of_dvd hFpos hdv) hj0
    have h2 : 0 < p * F * (F / j) := Nat.mul_pos (Nat.mul_pos hp.pos hFpos) h1
    rw [hm]; omega
  have hprodpos : 0 < ∏ j ∈ S, m j := Finset.prod_pos (fun j hj => by have := hmpos j hj; omega)
  obtain ⟨A, hA⟩ : ∃ A, A = p * ∏ j ∈ S, m j := ⟨_, rfl⟩
  have hmA : ∀ j ∈ S, m j ∣ A := fun j hj => by
    rw [hA]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
  have hApos : 0 < A := by rw [hA]; exact Nat.mul_pos hp.pos hprodpos
  have hpB : p ∣ B := by rw [hB, mul_assoc]; exact dvd_mul_right _ _
  refine ⟨A, B, 0, hApos, ?_, hpB, ?_, ?_⟩
  · rw [hA]; exact dvd_mul_right _ _
  · intro ℓ hℓ hℓA i hi1 hik hℓb
    have hAeq := hℓA
    rw [hA] at hAeq
    rcases (Nat.Prime.dvd_mul hℓ).mp hAeq with h | h
    · have hℓp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp h
      rw [hℓp] at hℓb
      have h2 : p ∣ d * i := (Nat.dvd_add_right hpB).mp hℓb
      rcases hp.dvd_mul.mp h2 with h3 | h3
      · exact hpd h3
      · have := Nat.le_of_dvd (by omega) h3; omega
    · obtain ⟨j, hj, hℓm⟩ := (Prime.dvd_finset_prod_iff hℓ.prime _).mp h
      obtain ⟨hdv, hj0, hjM, hdj⟩ := hjF j hj
      have hℓM : M < ℓ := by
        by_contra hle
        push_neg at hle
        have h1 : ℓ ∣ F := by rw [hF]; exact Nat.dvd_factorial hℓ.pos hle
        have h2 : ℓ ∣ p * F * (F / j) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 p) _
        have hℓm' := hℓm
        rw [hm] at hℓm'
        have h3 : ℓ ∣ 1 := (Nat.dvd_add_right h2).mp hℓm'
        have h4 := Nat.dvd_one.mp h3
        have := hℓ.one_lt
        omega
      have hℓbj : ℓ ∣ B + j := by rw [← hmj j hj]; exact dvd_mul_of_dvd_right hℓm j
      have hdiM : d * i ≤ M := by rw [hM]; exact Nat.mul_le_mul (le_refl d) hik
      have hne : d * i ≠ j := fun h => hdj ⟨i, h.symm⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have e : B + j = (B + d * i) + (j - d * i) := by omega
        rw [e] at hℓbj
        have h5 : ℓ ∣ j - d * i := (Nat.dvd_add_right hℓb).mp hℓbj
        have := Nat.le_of_dvd (by omega) h5
        omega
      · have e : B + d * i = (B + j) + (d * i - j) := by omega
        rw [e] at hℓb
        have h5 : ℓ ∣ d * i - j := (Nat.dvd_add_right hℓbj).mp hℓb
        have := Nat.le_of_dvd (by omega) h5
        omega
  · intro t j ht hj0 hjM hdj hprime
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by rw [hM]; exact hjM, hdj⟩
    have h1 : m j ∣ A * t + B + j := by
      have h0 : m j ∣ B + j := by rw [← hmj j hjS]; exact dvd_mul_left _ _
      rw [add_assoc]; exact dvd_add (dvd_mul_of_dvd_left (hmA j hjS) t) h0
    rcases (Nat.dvd_prime hprime).mp h1 with h | h
    · have := hmpos j hjS; omega
    · have hle : m j ≤ A := Nat.le_of_dvd hApos (hmA j hjS)
      have hAt : A ≤ A * t := by nlinarith
      omega
