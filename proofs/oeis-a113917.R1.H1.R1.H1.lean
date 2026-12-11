import OMAReductions.R_oeis_a113917_R1_H1_R1

theorem OMA_a113917_aux_count (l : List ℕ) (h : ∀ d ∈ l, d = 1) : l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    subst ha
    have ih' := ih (fun d hd => h d (by simp [hd]))
    simp [List.count_cons, ih']

theorem OMA_a113917_aux_key (x y : ℕ) (hx : x ≤ 2)
    (h : OMA.S_oeis_a113917.ZeroSplit (2 ^ 1) x y) : y ≤ 2 := by
  obtain ⟨left, block, right, hd, hne, hnz, -, -, hy⟩ := h
  have hsub : block.Sublist (Nat.digits (2 ^ 1) (x ^ 2)) := by
    rw [hd]
    exact (List.infix_append _ _ _).sublist
  have hmem : ∀ d ∈ block, d = 1 := by
    intro d hd'
    have h1 := Nat.digits_lt_base (b := 2 ^ 1) (by norm_num) (hsub.subset hd')
    have h2 := hnz d hd'
    norm_num at h1
    omega
  have hc : block.count 1 ≤ (Nat.digits (2 ^ 1) (x ^ 2)).count 1 := hsub.count_le _
  have hD : (Nat.digits (2 ^ 1) (x ^ 2)).count 1 ≤ 1 := by
    interval_cases x <;>
      first
        | (simp [Nat.digits_def']; done)
        | (norm_num [Nat.digits_def']; done)
        | (simp [Nat.digits_def'] <;> decide)
        | decide
  have hL : block.length ≤ 1 := by
    rw [← OMA_a113917_aux_count block hmem]
    omega
  rcases block with _ | ⟨a, _ | ⟨c, t⟩⟩
  · exact absurd rfl hne
  · have ha := hmem a (by simp)
    subst ha
    subst hy
    simp [Nat.ofDigits]
  · simp at hL <;> omega

theorem OMA.solution : OMA.R_oeis_a113917_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a113917_R1_H1_R1.H1
  intro k _ hk
  subst hk
  refine ⟨2, Relation.ReflTransGen.refl, ?_⟩
  rw [mem_upperBounds]
  intro y hy
  have hall : ∀ z, Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit (2 ^ 1)) 2 z → z ≤ 2 := by
    intro z hz
    induction hz with
    | refl => exact le_refl 2
    | tail _ hbc ih => exact OMA_a113917_aux_key _ _ ih hbc
  exact hall y hy
