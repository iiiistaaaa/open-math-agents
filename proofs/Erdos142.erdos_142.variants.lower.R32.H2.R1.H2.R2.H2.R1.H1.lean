import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1

theorem oma_apAdd (t : Set ℕ) (l : ℕ∞) (c : ℕ) (h : t.IsAPOfLength l) :
    ((fun x => x + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hcard, hset⟩ := h
  try unfold Set.IsAPOfLength
  refine ⟨a + c, d, ?_⟩
  try unfold Set.IsAPOfLengthWith
  refine ⟨?_, ?_⟩
  · rw [← hcard]
    first
    | exact (ENat.card_congr (Equiv.Set.image _ t (add_left_injective c))).symm
    | exact (add_left_injective c).encard_image t
    | exact Set.encard_image_of_injective _ (add_left_injective c)
    | simp [Set.encard_image_of_injective _ (add_left_injective c)]
  · subst hset
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by abel⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by abel⟩

theorem oma_H1 : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1.H1
  intro k N hk hN
  have hfree_empty : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    have hE : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hE
    exfalso
    obtain ⟨a, d, -, hs⟩ := hAP
    have : a ∈ (∅ : Set ℕ) := by
      rw [hs]
      exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    simpa using this
  have hle : ∀ (M : ℕ) (C : Finset ℕ), C ⊆ Finset.Icc 1 M →
      (C : Set ℕ).IsAPOfLengthFree k → C.card ≤ Erdos142.r k M := by
    intro M C hC hCf
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · exact ⟨M, by rintro m ⟨B, hsub, -, rfl⟩; simpa using Finset.card_le_card hsub⟩
    · exact ⟨C, hC, hCf, rfl⟩
  obtain ⟨A, hAsub, hAfree, hAcard⟩ : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (N^2) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = Erdos142.r k (N^2) := by
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    have h := Nat.sSup_mem (s := {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 (N ^ 2))
        (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)), S.card = x})
      ⟨0, ∅, by simp, hfree_empty, by simp⟩
      ⟨N^2, by rintro m ⟨B, hsub, -, rfl⟩; simpa using Finset.card_le_card hsub⟩
    obtain ⟨A, h1, h2, h3⟩ := h
    first
    | exact ⟨A, h1, h2, h3⟩
    | exact ⟨A, h1, h2, by rw [h3]; congr 1; ext x; simp [exists_prop]⟩
  refine ⟨A, hAfree, ?_, ?_⟩
  · have hcov : (Finset.range N).biUnion (fun i => A ∩ Finset.Icc (i*N+1) ((i+1)*N)) = A := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨i, -, hx, -⟩
        exact hx
      · intro hx
        have hx' := Finset.mem_Icc.mp (hAsub hx)
        have h1 : (x-1)/N*N + (x-1)%N = x-1 := by
          first
          | exact Nat.div_add_mod' (x-1) N
          | (rw [Nat.mul_comm]; exact Nat.div_add_mod _ _)
        have h2 := Nat.mod_lt (x-1) (show 0 < N by omega)
        have h3 : (x-1)/N < N := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have : N^2 = N*N := sq N
          omega
        refine ⟨(x-1)/N, h3, hx, by omega, ?_⟩
        rw [add_mul, one_mul]
        omega
    rw [← hAcard]
    conv_lhs => rw [← hcov]
    apply Finset.card_biUnion
    intro i _ j _ hij
    try simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_inter, Finset.mem_Icc] at hx hx'
    obtain ⟨-, h1, h2⟩ := hx
    obtain ⟨-, h3, h4⟩ := hx'
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_right N (show i + 1 ≤ j by omega)
      omega
    · have := Nat.mul_le_mul_right N (show j + 1 ≤ i by omega)
      omega
  · intro i _
    have hCsub : (Finset.Icc 1 N).filter (fun y => y + i*N ∈ A) ⊆ Finset.Icc 1 N :=
      Finset.filter_subset _ _
    have hCfree : (((Finset.Icc 1 N).filter (fun y => y + i*N ∈ A) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      intro t ht hAP
      refine hAfree ((fun x => x + i*N) '' t) ?_ (oma_apAdd t _ (i*N) hAP)
      rintro _ ⟨y, hy, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp (ht hy))).2
    have himg : A ∩ Finset.Icc (i*N+1) ((i+1)*N) =
        ((Finset.Icc 1 N).filter (fun y => y + i*N ∈ A)).image (fun y => y + i*N) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hx, h1, h2⟩
        rw [add_mul, one_mul] at h2
        refine ⟨x - i*N, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rwa [Nat.sub_add_cancel (by omega)]
      · rintro ⟨y, ⟨⟨h1, h2⟩, hy⟩, rfl⟩
        refine ⟨hy, by omega, ?_⟩
        rw [add_mul, one_mul]
        omega
    rw [himg, Finset.card_image_of_injective _ (add_left_injective _)]
    exact hle N _ hCsub hCfree

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1.H1 := by
  exact oma_H1
