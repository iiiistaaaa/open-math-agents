import OMAReductions.R_mo_93997_R1

namespace OMA.R_mo_93997_R1_aux

def Good (C : (n : ℕ) → (Fin n → Fin 6) → Prop) (n : ℕ) (v : ℕ → Fin 6) : Prop :=
  ∀ m (hm : n ≤ m), ∃ w : Fin m → Fin 6, C m w ∧ ∀ i : Fin n, w (Fin.castLE hm i) = v i.val

theorem good0 (C : (n : ℕ) → (Fin n → Fin 6) → Prop) (hex : ∀ n, ∃ w, C n w) :
    Good C 0 (fun _ => 0) := by
  intro m hm
  obtain ⟨w, hw⟩ := hex m
  exact ⟨w, hw, fun i => i.elim0⟩

theorem step (C : (n : ℕ) → (Fin n → Fin 6) → Prop)
    (hC : ∀ n m (hm : m ≤ n) (w : Fin n → Fin 6), C n w → C m (fun i => w (Fin.castLE hm i)))
    (n : ℕ) (v : ℕ → Fin 6) (hg : Good C n v) :
    ∃ c : Fin 6, Good C (n+1) (Function.update v n c) := by
  by_contra hcon
  have hcon' : ∀ c, ¬ Good C (n+1) (Function.update v n c) := fun c hc => hcon ⟨c, hc⟩
  have hM : ∀ c : Fin 6, ∃ m, ∃ hm : n + 1 ≤ m, ∀ w : Fin m → Fin 6, C m w →
      ∃ i : Fin (n+1), w (Fin.castLE hm i) ≠ Function.update v n c i.val := by
    intro c
    by_contra h
    apply hcon' c
    intro m hm
    by_contra h2
    apply h
    refine ⟨m, hm, fun w hw => ?_⟩
    by_contra h3
    apply h2
    refine ⟨w, hw, fun i => ?_⟩
    by_contra h4
    exact h3 ⟨i, h4⟩
  choose M hM1 hM2 using hM
  have hK : ∀ c, M c ≤ Finset.univ.sup M := fun c => Finset.le_sup (Finset.mem_univ c)
  obtain ⟨w, hw, hwv⟩ := hg (Finset.univ.sup M + n + 1) (by omega)
  obtain ⟨c, hcdef⟩ : ∃ c, w ⟨n, by omega⟩ = c := ⟨_, rfl⟩
  have hc := hC (Finset.univ.sup M + n + 1) (M c) (by have := hK c; omega) w hw
  obtain ⟨i, hi⟩ := hM2 c _ hc
  apply hi
  by_cases hin : i.val = n
  · rw [Function.update_apply, if_pos hin, ← hcdef]
    apply congrArg w
    apply Fin.ext
    simp [hin]
  · rw [Function.update_apply, if_neg hin]
    have := hwv ⟨i.val, by omega⟩
    rw [← this]
    apply congrArg w
    apply Fin.ext
    simp

noncomputable def seq (C : (n : ℕ) → (Fin n → Fin 6) → Prop)
    (hC : ∀ n m (hm : m ≤ n) (w : Fin n → Fin 6), C n w → C m (fun i => w (Fin.castLE hm i)))
    (hex : ∀ n, ∃ w, C n w) : (n : ℕ) → {v : ℕ → Fin 6 // Good C n v}
  | 0 => ⟨fun _ => 0, good0 C hex⟩
  | k+1 => ⟨Function.update (seq C hC hex k).1 k
      (Classical.choose (step C hC k _ (seq C hC hex k).2)),
      Classical.choose_spec (step C hC k _ (seq C hC hex k).2)⟩

theorem seq_succ_apply (C : (n : ℕ) → (Fin n → Fin 6) → Prop)
    (hC : ∀ n m (hm : m ≤ n) (w : Fin n → Fin 6), C n w → C m (fun i => w (Fin.castLE hm i)))
    (hex : ∀ n, ∃ w, C n w) (k i : ℕ) (hi : i < k) :
    (seq C hC hex (k+1)).1 i = (seq C hC hex k).1 i := by
  have hne : i ≠ k := by omega
  simp only [seq]
  rw [Function.update_apply, if_neg hne]

theorem stable (C : (n : ℕ) → (Fin n → Fin 6) → Prop)
    (hC : ∀ n m (hm : m ≤ n) (w : Fin n → Fin 6), C n w → C m (fun i => w (Fin.castLE hm i)))
    (hex : ∀ n, ∃ w, C n w) (i d : ℕ) :
    (seq C hC hex (i+1+d)).1 i = (seq C hC hex (i+1)).1 i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show i+1+(d+1) = (i+1+d)+1 by omega, seq_succ_apply C hC hex _ _ (by omega), ih]

theorem konig : ∀ C : (n : ℕ) → (Fin n → Fin 6) → Prop,
    (∀ n m (hm : m ≤ n) (w : Fin n → Fin 6), C n w → C m (fun i => w (Fin.castLE hm i))) →
    (∀ n, ∃ w, C n w) → ∃ w : ℕ → Fin 6, ∀ n, C n (fun i => w i.val) := by
  intro C hC hex
  refine ⟨fun i => (seq C hC hex (i+1)).1 i, fun n => ?_⟩
  obtain ⟨w', hw', hag⟩ := (seq C hC hex n).2 n le_rfl
  convert hw' using 1
  funext i
  have h1 : w' i = (seq C hC hex n).1 i.val := hag i
  show (seq C hC hex (i.val+1)).1 i.val = w' i
  rw [h1]
  have h3 := stable C hC hex i.val (n - i.val - 1)
  rw [show i.val + 1 + (n - i.val - 1) = n by omega] at h3
  exact h3.symm

end OMA.R_mo_93997_R1_aux

theorem OMA.solution : OMA.R_mo_93997_R1.H2 := by
  exact OMA.R_mo_93997_R1_aux.konig
