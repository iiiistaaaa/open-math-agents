import OMAReductions.R_oeis_a113917_R1_H1_R1

lemma oma_digits_pow_mul_aux (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    ∀ q, Nat.digits b (b ^ q * m) = List.replicate q 0 ++ Nat.digits b m := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hpos : 0 < b ^ (q + 1) * m := Nat.mul_pos (pow_pos (by omega) _) hm
    rw [Nat.digits_def' hb hpos]
    have e : b ^ (q + 1) * m = b * (b ^ q * m) := by ring
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < b), ih]
    simp [List.replicate_succ]

lemma oma_block_single (left block right : List ℕ) (c q : ℕ)
    (hL : List.replicate q 0 ++ [c] = left ++ block ++ right) (hne : block ≠ [])
    (hnz : ∀ d ∈ block, d ≠ 0) : block = [c] := by
  have hf : ((List.replicate q 0 ++ [c]).filter (fun d => d != 0)).length
      = ((left ++ block ++ right).filter (fun d => d != 0)).length := by
    rw [hL]
  have hblock : block.filter (fun d => d != 0) = block := by
    rw [List.filter_eq_self]; intro d hd; simpa using hnz d hd
  have hrep : (List.replicate q 0).filter (fun d => d != 0) = [] := by
    rw [List.filter_eq_nil_iff]; intro d hd
    simp [List.eq_of_mem_replicate hd]
  rw [List.filter_append, List.filter_append, List.filter_append, hblock, hrep,
    List.nil_append, List.length_append, List.length_append] at hf
  have h1 : (List.filter (fun d => d != 0) [c]).length ≤ 1 := List.length_filter_le _ [c]
  have h2 : block.length ≤ 1 := by omega
  match block, hne, hnz, h2, hL with
  | [], hne, _, _, _ => exact absurd rfl hne
  | [d], _, hnz, _, hL =>
      have hd : d ∈ List.replicate q 0 ++ [c] := by rw [hL]; simp
      have hd0 := hnz d (by simp)
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact absurd (List.eq_of_mem_replicate hd) hd0
      · simp at hd; simp [hd]
  | _ :: _ :: _, _, _, h2, _ => simp at h2

theorem OMA.solution : OMA.R_oeis_a113917_R1_H1_R1.H2 := by
  intro k hk hk1
  have hb : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have inv : ∀ y, Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit (2 ^ k)) 2 y → ∃ e < k, y = 2 ^ e := by
    intro y hy
    induction hy with
    | refl => exact ⟨1, by omega, by norm_num⟩
    | tail _ hstep ih =>
      obtain ⟨e, he, rfl⟩ := ih
      obtain ⟨left, block, right, hd, hne, hnz, -, -, rfl⟩ := hstep
      refine ⟨2 * e % k, Nat.mod_lt _ (by omega), ?_⟩
      have hc : 0 < 2 ^ (2 * e % k) := by positivity
      have hcb : 2 ^ (2 * e % k) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by omega))
      have hsq : (2 ^ e) ^ 2 = (2 ^ k) ^ (2 * e / k) * 2 ^ (2 * e % k) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        rw [Nat.div_add_mod]; ring
      rw [hsq, oma_digits_pow_mul_aux _ _ hb hc, Nat.digits_of_lt _ _ hc.ne' hcb] at hd
      rw [oma_block_single left block right _ _ hd hne hnz]
      simp [Nat.ofDigits_singleton]
  have hbdd : BddAbove {y | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit (2 ^ k)) 2 y} := by
    refine ⟨2 ^ k, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := inv y hy
    exact (Nat.pow_lt_pow_right (by norm_num) he).le
  have hne : ({y | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit (2 ^ k)) 2 y} : Set ℕ).Nonempty :=
    ⟨2, Relation.ReflTransGen.refl⟩
  exact ⟨_, Nat.sSup_mem hne hbdd, fun y hy => le_csSup hbdd hy⟩
