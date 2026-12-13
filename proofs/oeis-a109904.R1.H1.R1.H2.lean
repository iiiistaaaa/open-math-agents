import OMAReductions.R_oeis_a109904_R1_H1_R1

theorem OMA_a109904_step (m : ℕ) (hm : m.Prime) (h5 : 5 ≤ m) :
    (OMA.S_oeis_a109904.next m).Prime ∧ m ≤ OMA.S_oeis_a109904.next m := by
  have hmem : (1:ℕ) ∈ (Finset.Icc 1 (m / 2)).filter (fun k => (k * (m - k) + 1).Prime) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_refl _, by omega⟩, ?_⟩
    have h1 : 1 * (m - 1) + 1 = m := by omega
    rw [h1]; exact hm
  constructor
  · obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup _ ⟨1, hmem⟩ (fun k => k * (m - k) + 1)
    have e : OMA.S_oeis_a109904.next m = k * (m - k) + 1 := heq
    rw [e]
    exact (Finset.mem_filter.mp hk).2
  · have h1 : 1 * (m - 1) + 1 = m := by omega
    have hle := Finset.le_sup (f := fun k => k * (m - k) + 1) hmem
    have e : m ≤ ((Finset.Icc 1 (m / 2)).filter (fun k => (k * (m - k) + 1).Prime)).sup
        (fun k => k * (m - k) + 1) := le_trans (le_of_eq h1.symm) hle
    exact e

theorem OMA_a109904_all (n : ℕ) :
    (OMA.S_oeis_a109904.b n).Prime ∧ 5 ≤ OMA.S_oeis_a109904.b n := by
  induction n with
  | zero => exact ⟨by norm_num [OMA.S_oeis_a109904.b], by simp [OMA.S_oeis_a109904.b]⟩
  | succ n ih =>
    obtain ⟨hp, h5⟩ := ih
    obtain ⟨hp', hle⟩ := OMA_a109904_step _ hp h5
    show (OMA.S_oeis_a109904.next (OMA.S_oeis_a109904.b n)).Prime ∧
      5 ≤ OMA.S_oeis_a109904.next (OMA.S_oeis_a109904.b n)
    exact ⟨hp', le_trans h5 hle⟩

theorem OMA.solution : OMA.R_oeis_a109904_R1_H1_R1.H2 := by
  intro n hn
  show 5 ≤ OMA.S_oeis_a109904.b (n - 1)
  exact (OMA_a109904_all (n - 1)).2
