import OMAReductions.R_oeis_a253897_R1

namespace OMA.A253897Aux
open OMA.S_oeis_a253897

def good (L : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ L ∧ (L.sum + m) ∣ (L.prod * m))

def ok (L : List ℕ) (m : ℕ) : Bool :=
  good L m && (List.range m).all (fun k => decide (¬ (0 < k ∧ k ∉ L ∧ (L.sum + k) ∣ (L.prod * k))))

def nextC (L : List ℕ) : ℕ := ((List.range 51).find? (good L)).getD 0

def checkAll : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, L => ok L (nextC L) && checkAll n (L ++ [nextC L])

def buildC : ℕ → List ℕ → List ℕ
  | 0, L => L
  | n+1, L => buildC n (L ++ [nextC L])

theorem ok_spec {L : List ℕ} {m : ℕ} (h : ok L m = true) : next L = m := by
  simp only [ok, good, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hm, hlt⟩ := h
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hm
  · by_contra hc
    push_neg at hc
    have := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ (L.sum + m) ∣ (L.prod * m)}) ⟨m, hm⟩
    exact hlt _ hc this

theorem key : ∀ n k L, checkAll n L = true → initialTerms k = L →
    initialTerms (k+n) = buildC n L := by
  intro n
  induction n with
  | zero => intro k L _ h; simpa [buildC] using h
  | succ n ih =>
    intro k L hc h
    simp only [checkAll, Bool.and_eq_true] at hc
    have e := ok_spec hc.1
    have h' : initialTerms (k+1) = L ++ [nextC L] := by
      rw [initialTerms, h, e]
    rw [show k + (n+1) = (k+1) + n by omega, ih (k+1) _ hc.2 h']
    rfl

end OMA.A253897Aux

theorem OMA.solution : OMA.R_oeis_a253897_R1.H1 := by
  have h := OMA.A253897Aux.key 49 0 [3] (by decide +kernel) rfl
  simp only [Nat.zero_add] at h
  unfold OMA.R_oeis_a253897_R1.H1
  rw [h]
  decide +kernel
