import OMAReductions.R_oeis_a283875_R1_H1_R1

namespace OMA.Aux283875

open OMA.S_oeis_a283875

def T : List ℕ := [3,5,7,11,13,17,19,29,31,41,43,59,61,71,73,101,103,107,109,137,139,149,151,179,181,191,193,197,199,227,229,239,241,269,271,281,283]

theorem T_twin : ∀ p ∈ T, IsTwinPrime p := by
  intro p hp
  simp [T] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [IsTwinPrime]

def repTable : List (List ℕ) :=
  [[], [], [], [3], [], [5], [3,3], [7], [3,5], [3,3,3], [5,5], [3,3,5], [5,7], [3,5,5],
   [7,7], [5,5,5], [5,11], [3,3,11], [7,11], [19], [7,13], [3,5,13], [11,11], [3,3,17],
   [5,19], [3,3,19], [7,19], [3,5,19], [11,17], [29], [11,19], [31], [13,19], [3,11,19],
   [3,31], [3,3,29], [5,31]]

def rep (r : ℕ) : List ℕ := repTable.getD r []

def w (n : ℕ) : List ℕ :=
  if n ≤ 36 then rep n
  else
    let p := T.foldl (fun acc q => if q + 9 ≤ n then q else acc) 0
    p :: rep (n - p)

def Ok (n : ℕ) : Prop := (w n).length ≤ 4 ∧ (∀ p ∈ w n, p ∈ T) ∧ (w n).sum = n

instance (n : ℕ) : Decidable (Ok n) := by unfold Ok; infer_instance

theorem key : ∀ n, n < 301 → 8 ≤ n → Ok n := by decide +kernel

end OMA.Aux283875

theorem OMA.solution : OMA.R_oeis_a283875_R1_H1_R1.H2 := by
  intro n h300 h7 _
  obtain ⟨h1, h2, h3⟩ := OMA.Aux283875.key n (by omega) (by omega)
  exact ⟨OMA.Aux283875.w n, h1, fun p hp => OMA.Aux283875.T_twin p (h2 p hp), h3⟩
