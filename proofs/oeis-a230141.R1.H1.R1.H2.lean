import OMAReductions.R_oeis_a230141_R1_H1_R1

namespace OMA.Aux230141
open OMA.S_oeis_a230141

def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (k+1 < 2 ∨ p < (k+1)*(k+1) ∨ p % (k+1) ≠ 0) && noDiv p k

def pb (p : ℕ) : Bool := decide (2 ≤ p ∧ p < 2500) && noDiv p 49

def good (v : ℕ) : Bool := pb (6*v-1) && pb (6*v-1+2) && pb (2*(6*v-1)-5)

def G : List ℕ := [1,2,3,5,10,12,17,23,25,30,33,38,47,52,72,100,103,107,135,137,143,192]

theorem Gall_eq : G.all (fun v => decide (0 < v) && good v) = true := by decide +kernel

def check (n : ℕ) : Bool :=
  G.any fun y => G.any fun z =>
    decide (y ≤ z ∧ y + z < n) && (G.any fun x => decide (x + y + z = n)) && pb (6*(y+z)+1)

def allOk : Bool := (List.range 201).all fun n => decide (n ≤ 3) || check n

theorem allOk_eq : allOk = true := by decide +kernel

theorem noDiv_spec (p : ℕ) : ∀ k, noDiv p k = true → ∀ d, 2 ≤ d → d ≤ k → d * d ≤ p → p % d ≠ 0 := by
  intro k
  induction k with
  | zero => intro _ d h1 h2 _; omega
  | succ k ih =>
    intro h d h1 h2 hdd
    simp only [noDiv, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge d (k+1) with hd | hd
    · exact ih h.2 d h1 (by omega) hdd
    · have : d = k+1 := by omega
      subst this
      rcases h.1 with h' | h' | h'
      · omega
      · exfalso; nlinarith
      · exact h'

theorem pb_spec (p : ℕ) : pb p = true → p.Prime := by
  intro h
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hm2 := hmp.two_le
  have hdvd := Nat.minFac_dvd p
  have hle : Nat.minFac p ≤ 49 := by nlinarith
  have hmm : Nat.minFac p * Nat.minFac p ≤ p := by nlinarith
  exact noDiv_spec p 49 h4 _ hm2 hle hmm (Nat.mod_eq_zero_of_dvd hdvd)

theorem good_spec (v : ℕ) : good v = true → InA230138 (6*v-1) := by
  intro h
  simp only [good, Bool.and_eq_true] at h
  unfold OMA.S_oeis_a230141.InA230138
  exact ⟨pb_spec _ h.1.1, pb_spec _ h.1.2, pb_spec _ h.2⟩

theorem G_spec (v : ℕ) (hv : v ∈ G) : 0 < v ∧ InA230138 (6*v-1) := by
  have hG := Gall_eq
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hG
  obtain ⟨h1, h2⟩ := hG v hv
  exact ⟨h1, good_spec v h2⟩

theorem check_spec (n : ℕ) (h : check n = true) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime := by
  simp only [check, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨y, hyG, z, hzG, ⟨⟨⟨hyz, _⟩, x, hxG, hsum⟩, pp⟩⟩ := h
  obtain ⟨hx0, hx⟩ := G_spec x hxG
  obtain ⟨hy0, hy⟩ := G_spec y hyG
  obtain ⟨_, hz⟩ := G_spec z hzG
  exact ⟨x, y, z, hx0, hy0, hyz, hsum, hx, hy, hz, pb_spec _ pp⟩

end OMA.Aux230141

theorem OMA.solution : OMA.R_oeis_a230141_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a230141_R1_H1_R1.H2
  intro n h2 h200 _
  have h := OMA.Aux230141.allOk_eq
  simp only [OMA.Aux230141.allOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_range] at h
  rcases h n (by omega) with h' | h'
  · omega
  · exact OMA.Aux230141.check_spec n h'
