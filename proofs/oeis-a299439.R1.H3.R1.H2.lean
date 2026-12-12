import OMAReductions.R_oeis_a299439_R1_H3_R1

namespace OMA.Aux299439c
open OMA.S_oeis_a299439

def good (n : ℕ) (c : List ℕ) : Bool :=
  decide (c.length ≤ n) && c.all (fun x => decide (1 ≤ x) && decide (x + 1 ≤ n)) &&
    decide (c.prod = n - c.length + c.sum)

def loopX (n : ℕ) (pre : List ℕ) (p s m : ℕ) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | fuel+1, x =>
    if 2 * n < p * x * x then none
    else
      if (s + x + n - m - 2) % (p * x - 1) == 0 &&
          good n (pre ++ [x, (s + x + n - m - 2) / (p * x - 1)]) then
        some (pre ++ [x, (s + x + n - m - 2) / (p * x - 1)])
      else loopX n pre p s m fuel (x+1)

def loopE (n : ℕ) (f : ℕ → Option (List ℕ)) (p : ℕ) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | fuel+1, e =>
    if 2 * n < p * e * e * e then none
    else match f e with
      | some c => some c
      | none => loopE n f p fuel (e+1)

def dfs (n : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | fuel+1, pre, p, s, m, lo =>
    match loopX n pre p s m 100 lo with
    | some c => some c
    | none => loopE n (fun e => dfs n fuel (pre ++ [e]) (p*e) (s+e) (m+1) e) p 100 lo

def chk (n : ℕ) : Bool :=
  match dfs n 14 [] 1 0 0 2 with
  | some c => good n c
  | none => false

theorem allchk : (List.range' 446 3908).all chk = true := by decide +kernel

theorem exists_good (n : ℕ) (h : chk n = true) : ∃ c, good n c = true := by
  revert h
  unfold chk
  cases dfs n 14 [] 1 0 0 2 with
  | none =>
    intro h
    first | exact absurd h (by decide) | simp at h | cases h
  | some c =>
    intro h
    exact ⟨c, h⟩

theorem prod_get (L : List ℕ) : ∏ j : Fin L.length, L[j.1] = L.prod := by
  first
    | (rw [← List.prod_ofFn, List.ofFn_getElem])
    | (induction L with
        | nil => simp
        | cons a L ih =>
          show ∏ j : Fin (L.length + 1), (a :: L)[j.1] = (a :: L).prod
          rw [Fin.prod_univ_succ]
          simp [ih])

theorem sum_get (L : List ℕ) : ∑ j : Fin L.length, L[j.1] = L.sum := by
  first
    | (rw [← List.sum_ofFn, List.ofFn_getElem])
    | (induction L with
        | nil => simp
        | cons a L ih =>
          show ∑ j : Fin (L.length + 1), (a :: L)[j.1] = (a :: L).sum
          rw [Fin.sum_univ_succ]
          simp [ih])

theorem rep_of_list (k : ℕ) (L : List ℕ) (h : ∀ x ∈ L, 1 ≤ x ∧ x ≤ k) (he : L.prod = L.sum) :
    Represents k L.length :=
  ⟨fun j => L[j.1], fun j => h _ (by first | exact List.getElem_mem _ | exact List.getElem_mem .. | simp),
    (prod_get L).trans (he.trans (sum_get L).symm)⟩

theorem sound_good (n : ℕ) (c : List ℕ) (h2 : 2 ≤ n) (hg : good n c = true) :
    Represents (n-1) n := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  obtain ⟨⟨hlen, hall⟩, hp⟩ := hg
  have hL := rep_of_list (n-1) (List.replicate (n - c.length) 1 ++ c) ?_ ?_
  · simp only [List.length_append, List.length_replicate] at hL
    rwa [Nat.sub_add_cancel hlen] at hL
  · intro x hx
    rw [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨-, rfl⟩ | hx
    · omega
    · obtain ⟨ha, hb⟩ := hall x hx
      omega
  · simp only [List.prod_append, List.sum_append, List.prod_replicate, List.sum_replicate,
      one_pow, one_mul, smul_eq_mul, mul_one]
    omega

end OMA.Aux299439c

theorem OMA.solution : OMA.R_oeis_a299439_R1_H3_R1.H2 := by
  intro n h1 h2 h3 hL
  have hc : OMA.Aux299439c.chk n = true :=
    List.all_eq_true.mp OMA.Aux299439c.allchk n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  obtain ⟨c, hc'⟩ := OMA.Aux299439c.exists_good n hc
  have := hL.2 (OMA.Aux299439c.sound_good n c (by omega) hc')
  omega
