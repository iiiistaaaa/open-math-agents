import OMAReductions.R_oeis_a360931_R1_H1_R1

namespace OMA.AuxA360931
open OMA.S_oeis_a360931

lemma le_sum (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (next (terms k) :: terms k).length = k + 1 + 2
    simp [ih]

lemma natAbs_cast_aux (n : ℕ) : Int.natAbs (n : ℤ) = n := by
  first
  | exact Int.natAbs_natCast n
  | exact Int.natAbs_cast n
  | rfl
  | simp

lemma next_spec (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) (h1 : 2 ≤ l.getD 1 0) :
    1 < next l ∧ next l ∉ l := by
  have hA : (l.sum + 1) * 1 ≤ (l.sum + 1) * l.getD 1 0 := Nat.mul_le_mul_left _ (by omega)
  have hB : 1 * l.getD 1 0 ≤ (l.sum + 1) * l.getD 1 0 := Nat.mul_le_mul_right _ (by omega)
  have h0 := Nat.zero_le (l.getD 0 0)
  have hne : Set.Nonempty {m | 1 < m ∧ m ∉ l ∧
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)} := by
    refine ⟨l.getD 0 0 + (l.sum + 1) * l.getD 1 0, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · intro hm
      have := le_sum l _ hm
      linarith
    · have e : (((l.getD 0 0 + (l.sum + 1) * l.getD 1 0 : ℕ) : ℤ) - ((l.getD 0 0 : ℕ) : ℤ))
          = (((l.sum + 1) * l.getD 1 0 : ℕ) : ℤ) := by push_cast; ring
      show 1 < Nat.gcd (Int.natAbs (((l.getD 0 0 + (l.sum + 1) * l.getD 1 0 : ℕ) : ℤ)
        - ((l.getD 0 0 : ℕ) : ℤ))) (l.getD 1 0)
      rw [e, natAbs_cast_aux]
      have hd : l.getD 1 0 ∣ Nat.gcd ((l.sum + 1) * l.getD 1 0) (l.getD 1 0) :=
        Nat.dvd_gcd (Dvd.intro_left _ rfl) dvd_rfl
      have hp : 0 < Nat.gcd ((l.sum + 1) * l.getD 1 0) (l.getD 1 0) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have := Nat.le_of_dvd hp hd
      omega
  have := Nat.sInf_mem hne
  exact ⟨this.1, this.2.1⟩

lemma terms_inv (k : ℕ) : (terms k).Nodup ∧ ∀ x ∈ terms k, 2 ≤ x := by
  induction k with
  | zero =>
    show [3, 2].Nodup ∧ ∀ x ∈ [3, 2], 2 ≤ x
    refine ⟨by decide, ?_⟩
    intro x hx
    simp at hx
    omega
  | succ k ih =>
    obtain ⟨hn, hx⟩ := ih
    have h1 : 2 ≤ (terms k).getD 1 0 := by
      have hl := terms_length k
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 1 < (terms k).length by omega)]
      simp only [Option.getD_some]
      exact hx _ (List.getElem_mem _)
    obtain ⟨a1, a2⟩ := next_spec _ hx h1
    rw [show terms (k + 1) = next (terms k) :: terms k from rfl]
    refine ⟨List.nodup_cons.2 ⟨a2, hn⟩, ?_⟩
    intro x hx'
    rcases List.mem_cons.1 hx' with rfl | h
    · omega
    · exact hx _ h

lemma pref (n d : ℕ) : (terms n).reverse <+: (terms (n + d)).reverse := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega,
      show terms (n + d + 1) = next (terms (n + d)) :: terms (n + d) from rfl,
      List.reverse_cons]
    exact ih.trans (List.prefix_append _ _)

lemma a_eq (n d : ℕ) (hn : 1 ≤ n) : a n = (terms (n + d)).reverse.getD (n - 1) 0 := by
  obtain ⟨t, ht⟩ := pref n d
  unfold a
  rw [← ht]
  have : n - 1 < (terms n).reverse.length := by simp [terms_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left this]

end OMA.AuxA360931

theorem OMA.solution : OMA.R_oeis_a360931_R1_H1_R1.H2 := by
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  have e1 := OMA.AuxA360931.a_eq i j hi
  have e2 := OMA.AuxA360931.a_eq j i hj
  rw [Nat.add_comm j i] at e2
  have hnd := List.nodup_reverse.2 (OMA.AuxA360931.terms_inv (i + j)).1
  have hl : (OMA.S_oeis_a360931.terms (i + j)).reverse.length = i + j + 2 := by
    simp [OMA.AuxA360931.terms_length]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i - 1 < (OMA.S_oeis_a360931.terms (i + j)).reverse.length by omega)] at e1
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j - 1 < (OMA.S_oeis_a360931.terms (i + j)).reverse.length by omega)] at e2
  simp only [Option.getD_some] at e1 e2
  have := (List.Nodup.getElem_inj_iff hnd).1 (e1.symm.trans (hij.trans e2))
  omega
