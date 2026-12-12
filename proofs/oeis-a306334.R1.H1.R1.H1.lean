import OMAReductions.R_oeis_a306334_R1_H1_R1

namespace OMA.Aux306334

open OMA.S_oeis_a306334

def extOk (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: _ => decide (x + y ≤ 4)

theorem valid_nil : Valid [] := ⟨by simp, by first | exact List.IsChain.nil | simp⟩

theorem ic (x y : ℕ) (t : List ℕ) :
    List.IsChain (fun a b : ℕ => a + b ≤ 4) (x :: y :: t) ↔
      x + y ≤ 4 ∧ List.IsChain (fun a b : ℕ => a + b ≤ 4) (y :: t) := by
  first
  | exact List.isChain_cons_cons
  | simp [List.isChain_cons_cons]
  | exact ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => List.IsChain.cons_cons h.1 h.2⟩

theorem valid_cons (x : ℕ) (m : List ℕ) :
    Valid (x :: m) ↔ (x = 1 ∨ x = 2 ∨ x = 3) ∧ Valid m ∧ extOk x m = true := by
  cases m with
  | nil =>
    constructor
    · intro h
      exact ⟨h.1 x (List.mem_singleton_self x), valid_nil, rfl⟩
    · rintro ⟨hx, -, -⟩
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [List.mem_singleton] at hz
        subst hz
        exact hx
      · first | exact List.IsChain.singleton x | simp
  | cons y t =>
    simp only [Valid, extOk, List.forall_mem_cons, decide_eq_true_eq]
    rw [ic]
    tauto

theorem valid_rev {l : List ℕ} (h : Valid l) : Valid l.reverse := by
  refine ⟨fun x hx => h.1 x (List.mem_reverse.1 hx), ?_⟩
  have h2 := h.2
  first
  | exact List.isChain_reverse.2 (List.IsChain.imp (fun a b hab => by
      have h' : a + b ≤ 4 := hab
      show b + a ≤ 4
      omega) h2)
  | exact List.isChain_reverse.2 (List.IsChain.imp (fun {a b} hab => by
      have h' : a + b ≤ 4 := hab
      show b + a ≤ 4
      omega) h2)
  | simpa [flip, Nat.add_comm] using h2
  | (simp only [List.isChain_reverse, flip]; simpa [Nat.add_comm] using h2)

def lle : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => decide (a < b) || (decide (a = b) && lle l m)

theorem lle_total : ∀ l m : List ℕ, lle l m = true ∨ lle m l = true
  | [], _ => Or.inl (by simp [lle])
  | _ :: _, [] => Or.inr (by simp [lle])
  | a :: l, b :: m => by
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · left; simp [lle, h]
    · rcases lle_total l m with h | h
      · left; simp [lle, h]
      · right; simp [lle, h]
    · right; simp [lle, h]

theorem lle_antisym : ∀ l m : List ℕ, lle l m = true → lle m l = true → l = m
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => fun _ h => by simp [lle] at h
  | _ :: _, [] => fun h _ => by simp [lle] at h
  | a :: l, b :: m => fun h1 h2 => by
    simp only [lle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    · rcases h2 with h2 | ⟨_, h2⟩
      · omega
      · rw [lle_antisym l m h1 h2]

def rep (l : List ℕ) : List ℕ := if lle l l.reverse then l else l.reverse

theorem rep_of (l : List ℕ) (h : lle l l.reverse = true) : rep l = l := by
  rw [rep, if_pos h]

theorem rep_same (l : List ℕ) : rep l = l ∨ rep l = l.reverse := by
  by_cases h : lle l l.reverse = true
  · left; rw [rep, if_pos h]
  · right; rw [rep, if_neg h]

theorem rep_length (l : List ℕ) : (rep l).length = l.length := by
  rcases rep_same l with h | h <;> simp [h]

theorem rep_valid {l : List ℕ} (hv : Valid l) : Valid (rep l) := by
  rcases rep_same l with h | h
  · rw [h]; exact hv
  · rw [h]; exact valid_rev hv

theorem rep_canon (l : List ℕ) : lle (rep l) (rep l).reverse = true := by
  by_cases h : lle l l.reverse = true
  · rw [rep, if_pos h]; exact h
  · rw [rep, if_neg h, List.reverse_reverse]
    rcases lle_total l l.reverse with h' | h'
    · exact absurd h' h
    · exact h'

theorem rep_rev (l : List ℕ) : rep l.reverse = rep l := by
  simp only [rep, List.reverse_reverse]
  by_cases h1 : lle l l.reverse = true <;> by_cases h2 : lle l.reverse l = true
  · rw [if_pos h1, if_pos h2]; exact (lle_antisym _ _ h1 h2).symm
  · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos h2]
  · exfalso
    rcases lle_total l l.reverse with t | t
    · exact h1 t
    · exact h2 t

def step (g : List (List ℕ)) : List (List ℕ) :=
  g.flatMap (fun l => ([1, 2, 3].filter (fun x => extOk x l)).map (fun x => x :: l))

def gen : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => step (gen k)

theorem mem_gen : ∀ (k : ℕ) (l : List ℕ), l ∈ gen k ↔ l.length = k ∧ Valid l
  | 0, l => by
    simp only [gen, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, valid_nil⟩
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | k + 1, l => by
    constructor
    · intro h
      have h' : l ∈ step (gen k) := h
      obtain ⟨m, hm, h2⟩ := List.mem_flatMap.1 h'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h2
      obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
      have hm' := (mem_gen k m).1 hm
      refine ⟨?_, (valid_cons x m).2 ⟨?_, hm'.2, hx2⟩⟩
      · show (x :: m).length = k + 1
        simp [hm'.1]
      · simpa using hx1
    · rintro ⟨hl, hv⟩
      cases l with
      | nil => simp at hl
      | cons x m =>
        obtain ⟨hx, hm, he⟩ := (valid_cons x m).1 hv
        have hml : m.length = k := by simpa using hl
        show x :: m ∈ step (gen k)
        exact List.mem_flatMap.2 ⟨m, (mem_gen k m).2 ⟨hml, hm⟩,
          List.mem_map.2 ⟨x, List.mem_filter.2
            ⟨by rcases hx with h | h | h <;> simp [h], he⟩, rfl⟩⟩

theorem gen_nodup : ∀ k, (gen k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
    show (step (gen k)).Nodup
    unfold step
    refine List.nodup_flatMap.2 ⟨fun l _ => ?_, List.Pairwise.imp ?_ (gen_nodup k)⟩
    · exact List.Nodup.map (by intro x y h; simpa using h) (List.Nodup.filter _ (by decide))
    · intro a b hab z hz1 hz2
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hz1
      obtain ⟨y, _, hy⟩ := List.mem_map.1 hz2
      exact hab (List.cons.inj hy).2.symm

def C (k : ℕ) : List (List ℕ) := (gen k).filter (fun l => lle l l.reverse)

theorem a_eq (n : ℕ) : a n = (C (n - 1)).length := by
  have hnd : (C (n - 1)).Nodup := List.Nodup.filter _ (gen_nodup (n - 1))
  have memC : ∀ l, l ∈ C (n - 1) ↔ (l.length = n - 1 ∧ Valid l) ∧ lle l l.reverse = true := by
    intro l; rw [C, List.mem_filter, mem_gen]
  have memT : ∀ x : {l // l ∈ (C (n - 1)).toFinset},
      (x.1.length = n - 1 ∧ Valid x.1) ∧ lle x.1 x.1.reverse = true :=
    fun x => (memC x.1).1 (List.mem_toFinset.1 x.2)
  let f : {l // l ∈ (C (n - 1)).toFinset} → Quot (Same n) := fun x =>
    Quot.mk (Same n) (Subtype.mk x.1 (memT x).1 : Chains n)
  let g : Quot (Same n) → List ℕ := Quot.lift (fun c : Chains n => rep c.1) (by
    intro c d h
    show rep c.1 = rep d.1
    rcases (h : d.1 = c.1 ∨ d.1 = c.1.reverse) with h | h
    · rw [h]
    · rw [h, rep_rev])
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := congrArg g hxy
      change rep x.1 = rep y.1 at h
      rw [rep_of _ (memT x).2, rep_of _ (memT y).2] at h
      exact Subtype.ext h
    · intro q
      induction q using Quot.ind with
      | mk c =>
        have hc : rep c.1 ∈ (C (n - 1)).toFinset := List.mem_toFinset.2 ((memC _).2
          ⟨⟨by rw [rep_length]; exact c.2.1, rep_valid c.2.2⟩, rep_canon _⟩)
        refine ⟨⟨rep c.1, hc⟩, ?_⟩
        apply Quot.sound
        show c.1 = rep c.1 ∨ c.1 = (rep c.1).reverse
        rcases rep_same c.1 with h | h
        · left; exact h.symm
        · right; rw [h, List.reverse_reverse]
  show Nat.card (Quot (Same n)) = _
  rw [← Nat.card_eq_of_bijective f hf]
  first
  | rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnd]
  | simp [List.toFinset_card_of_nodup hnd]

end OMA.Aux306334

theorem OMA.solution : OMA.R_oeis_a306334_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have e : ∀ k, OMA.S_oeis_a306334.a k = (OMA.Aux306334.C (k - 1)).length :=
    OMA.Aux306334.a_eq
  have h1 : OMA.S_oeis_a306334.a 1 = 1 := by rw [e]; decide +kernel
  have h2 : OMA.S_oeis_a306334.a 2 = 3 := by rw [e]; decide +kernel
  have h3 : OMA.S_oeis_a306334.a 3 = 4 := by rw [e]; decide +kernel
  have h4 : OMA.S_oeis_a306334.a 4 = 10 := by rw [e]; decide +kernel
  have h6 : OMA.S_oeis_a306334.a 6 = 42 := by rw [e]; decide +kernel
  have h7 : OMA.S_oeis_a306334.a 7 = 84 := by rw [e]; decide +kernel
  have h8 : OMA.S_oeis_a306334.a 8 = 192 := by rw [e]; decide +kernel
  have h9 : OMA.S_oeis_a306334.a 9 = 409 := by rw [e]; decide +kernel
  have h10 : OMA.S_oeis_a306334.a 10 = 926 := by rw [e]; decide +kernel
  first
  | (show (OMA.S_oeis_a306334.a 10 : ℤ) = 2 * (OMA.S_oeis_a306334.a 9 : ℤ) + 3 * (OMA.S_oeis_a306334.a 8 : ℤ) - 5 * (OMA.S_oeis_a306334.a 7 : ℤ) - (OMA.S_oeis_a306334.a 6 : ℤ) - 2 * (OMA.S_oeis_a306334.a 4 : ℤ) + 3 * (OMA.S_oeis_a306334.a 3 : ℤ) + (OMA.S_oeis_a306334.a 2 : ℤ) - (OMA.S_oeis_a306334.a 1 : ℤ)
     rw [h10, h9, h8, h7, h6, h4, h3, h2, h1]
     norm_num)
  | norm_num [h1, h2, h3, h4, h6, h7, h8, h9, h10]
