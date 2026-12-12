import OMAReductions.R_oeis_a399492_R1_H1_R1

namespace OMA.Aux_a399492_echo
open Finset OMA.S_oeis_a399492

theorem size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

theorem old_value (n i : ℕ) (hi : i≤n) :
    (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
  cases n with
  | zero =>
    have : i=0 := by omega
    subst i; rfl
  | succ n =>
    have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
    have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
    rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
    simp only [termsThrough,Array.getElem_push_lt in0]

theorem prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ n ih =>
    by_cases lt : i≤n
    · exact (old_value n i lt).trans (ih lt)
    · obtain rfl : i=n+1 := by omega
      rfl

abbrev pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

theorem next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (a (n+1) - a n)).card := by
  let A := termsThrough (n+1)
  let x := A[n+1]!
  let D := x-A[n]!
  let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
  have heq : source=pairs (n+1) (a (n+1) - a n) := by
    ext z
    simp only [source,pairs,mem_filter,mem_product,mem_range]
    apply and_congr_right
    rintro ⟨h1,h2⟩
    simp only [A,x,D,prefix_eq (n+1) _ (by omega : z.1≤n+1),
      prefix_eq (n+1) _ (by omega : z.2≤n+1),
      prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
  have hs : A.size=n+2 := size_prefix _
  change (A.push (x+1+source.card))[n+2]! = _
  have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
  rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
  simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
  rfl

theorem echo_increases {i j : ℕ} (ij : i<j) (same : a (i+1) - a i = a (j+1) - a j) :
    a (i+2) - a (i+1) < a (j+2) - a (j+1) := by
  have si := next_eq i
  have sj := next_eq j
  have key : (pairs (i+1) (a (i+1) - a i)).card < (pairs (j+1) (a (j+1) - a j)).card := by
    rw [← same]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega, same.symm⟩
      · intro h
        have h1 := (mem_filter.mp h).1
        have h2 : j+1 < i+1+1 := mem_range.mp (mem_product.mp h1).2
        omega
  omega

end OMA.Aux_a399492_echo

theorem OMA.solution : OMA.R_oeis_a399492_R1_H1_R1.H1 := by
  intro i j hij h
  exact OMA.Aux_a399492_echo.echo_increases hij h
