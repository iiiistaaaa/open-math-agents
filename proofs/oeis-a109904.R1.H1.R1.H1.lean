import OMAReductions.R_oeis_a109904_R1_H1_R1

theorem OMA_a109904_next_prime {m : ℕ} (hm : m.Prime) : (OMA.S_oeis_a109904.next m).Prime := by
  unfold OMA.S_oeis_a109904.next
  have h1 : (1:ℕ) ∈ (Finset.Icc 1 (m / 2)).filter (fun k => (k * (m - k) + 1).Prime) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have := hm.two_le
    refine ⟨⟨le_refl _, ?_⟩, ?_⟩
    · omega
    · have h : 1 * (m - 1) + 1 = m := by omega
      rw [h]; exact hm
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ ⟨1, h1⟩ (fun k => k * (m - k) + 1)
  rw [heq]
  exact (Finset.mem_filter.mp hi).2

theorem OMA_a109904_b_prime : ∀ n, (OMA.S_oeis_a109904.b n).Prime
  | 0 => by show (5:ℕ).Prime; norm_num
  | n+1 => by
    show (OMA.S_oeis_a109904.next (OMA.S_oeis_a109904.b n)).Prime
    exact OMA_a109904_next_prime (OMA_a109904_b_prime n)

theorem OMA.solution : OMA.R_oeis_a109904_R1_H1_R1.H1 := by
  intro n _
  show (OMA.S_oeis_a109904.b (n - 1)).Prime
  exact OMA_a109904_b_prime (n - 1)
