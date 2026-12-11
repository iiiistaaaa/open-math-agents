import OMAReductions.R_oeis_a326410_R2

namespace OMA.Aux326410
open OMA.S_oeis_a326410 OMA.R_oeis_a326410_R2

theorem seg1 (s l : ℕ) (hl : l ≤ 2*s+1) :
    pos ((2*s+1)^2+1+l) = ((s:ℤ)+1, -(s:ℤ)+l) := by
  rw [ray_segment ((2*s+1)^2+1) l (4*s+1) 0 1 (by nlinarith) (by nlinarith)
    (by intro i hi; unfold dirvec; rw [hi, show (4*s+1)%4 = 1 by omega]; rfl), ray_corner]
  refine Prod.ext ?_ ?_ <;> simp <;> omega

theorem seg2 (s l : ℕ) (hl : l ≤ 2*s+2) :
    pos ((2*s+1)^2+2*s+2+l) = ((s:ℤ)+1-l, (s:ℤ)+1) := by
  have h0 : pos ((2*s+1)^2+2*s+2) = ((s:ℤ)+1, (s:ℤ)+1) := by
    have := seg1 s (2*s+1) le_rfl
    rw [show (2*s+1)^2+1+(2*s+1) = (2*s+1)^2+2*s+2 by ring] at this
    rw [this]
    refine Prod.ext ?_ ?_ <;> simp <;> omega
  rw [ray_segment ((2*s+1)^2+2*s+2) l (4*s+2) (-1) 0 (by nlinarith) (by nlinarith)
    (by intro i hi; unfold dirvec; rw [hi, show (4*s+2)%4 = 2 by omega]; rfl), h0]
  refine Prod.ext ?_ ?_ <;> simp <;> omega

theorem seg3 (s l : ℕ) (hl : l ≤ 2*s+2) :
    pos ((2*s+1)^2+4*s+4+l) = (-(s:ℤ)-1, (s:ℤ)+1-l) := by
  have h0 : pos ((2*s+1)^2+4*s+4) = (-(s:ℤ)-1, (s:ℤ)+1) := by
    have := seg2 s (2*s+2) le_rfl
    rw [show (2*s+1)^2+2*s+2+(2*s+2) = (2*s+1)^2+4*s+4 by ring] at this
    rw [this]
    refine Prod.ext ?_ ?_ <;> simp <;> omega
  rw [ray_segment ((2*s+1)^2+4*s+4) l (4*s+3) 0 (-1) (by nlinarith) (by nlinarith)
    (by intro i hi; unfold dirvec; rw [hi, show (4*s+3)%4 = 3 by omega]; rfl), h0]
  refine Prod.ext ?_ ?_ <;> simp <;> omega

theorem seg4 (s l : ℕ) (hl : l ≤ 2*s+2) :
    pos ((2*s+1)^2+6*s+6+l) = (-(s:ℤ)-1+l, -(s:ℤ)-1) := by
  have h0 : pos ((2*s+1)^2+6*s+6) = (-(s:ℤ)-1, -(s:ℤ)-1) := by
    have := seg3 s (2*s+2) le_rfl
    rw [show (2*s+1)^2+4*s+4+(2*s+2) = (2*s+1)^2+6*s+6 by ring] at this
    rw [this]
    refine Prod.ext ?_ ?_ <;> simp <;> omega
  rw [ray_segment ((2*s+1)^2+6*s+6) l (4*s+4) 1 0 (by nlinarith) (by nlinarith)
    (by intro i hi; unfold dirvec; rw [hi, show (4*s+4)%4 = 0 by omega]; rfl), h0]
  refine Prod.ext ?_ ?_ <;> simp <;> omega

def spF (x y : ℤ) : ℤ :=
  if x = 0 ∧ y = 0 then 1
  else if -x < y ∧ y ≤ x then (2*x-1)^2 + x + y
  else if -y ≤ x ∧ x < y then (2*y-1)^2 + 3*y - x
  else if x ≤ y ∧ y < -x then (-2*x-1)^2 - 5*x - y
  else (-2*y-1)^2 - 7*y + x

theorem ring_exists (n : ℕ) (hn : 2 ≤ n) : ∃ s : ℕ, (2*s+1)^2 < n ∧ n ≤ (2*s+3)^2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by norm_num, by norm_num⟩
  | succ n hn ih =>
    obtain ⟨s, h1, h2⟩ := ih
    by_cases h : n + 1 ≤ (2*s+3)^2
    · exact ⟨s, by omega, h⟩
    · refine ⟨s+1, ?_, ?_⟩
      · have : (2*(s+1)+1)^2 = (2*s+3)^2 := by ring
        omega
      · have : (2*(s+1)+3)^2 = (2*s+3)^2 + 8*s + 16 := by ring
        omega

theorem pos_inv (n : ℕ) (hn : 1 ≤ n) : ∃ x y : ℤ, pos n = (x, y) ∧ spF x y = n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    exact ⟨0, 0, by decide +kernel, by simp [spF]⟩
  · obtain ⟨s, h1, h2⟩ := ring_exists n h
    have e : (2*s+3)^2 = (2*s+1)^2 + 8*s + 8 := by ring
    by_cases c1 : n ≤ (2*s+1)^2 + 2*s + 2
    · obtain ⟨l, rfl⟩ : ∃ l, n = (2*s+1)^2+1+l := ⟨n - ((2*s+1)^2+1), by omega⟩
      exact ⟨_, _, seg1 s l (by omega), by
        unfold spF; split_ifs <;> first | omega | (push_cast; ring)⟩
    by_cases c2 : n ≤ (2*s+1)^2 + 4*s + 4
    · obtain ⟨l, rfl⟩ : ∃ l, n = (2*s+1)^2+2*s+2+l := ⟨n - ((2*s+1)^2+2*s+2), by omega⟩
      exact ⟨_, _, seg2 s l (by omega), by
        unfold spF; split_ifs <;> first | omega | (push_cast; ring)⟩
    by_cases c3 : n ≤ (2*s+1)^2 + 6*s + 6
    · obtain ⟨l, rfl⟩ : ∃ l, n = (2*s+1)^2+4*s+4+l := ⟨n - ((2*s+1)^2+4*s+4), by omega⟩
      exact ⟨_, _, seg3 s l (by omega), by
        unfold spF; split_ifs <;> first | omega | (push_cast; ring)⟩
    · obtain ⟨l, rfl⟩ : ∃ l, n = (2*s+1)^2+6*s+6+l := ⟨n - ((2*s+1)^2+6*s+6), by omega⟩
      exact ⟨_, _, seg4 s l (by omega), by
        unfold spF; split_ifs <;> first | omega | (push_cast; ring)⟩

end OMA.Aux326410

theorem OMA.solution : OMA.R_oeis_a326410_R2.H2 := by
  unfold OMA.R_oeis_a326410_R2.H2
  intro i j hi hj h
  obtain ⟨x, y, hx, fx⟩ := OMA.Aux326410.pos_inv i hi
  obtain ⟨x', y', hx', fx'⟩ := OMA.Aux326410.pos_inv j hj
  rw [hx, hx'] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have : (i:ℤ) = j := fx.symm.trans fx'
  exact_mod_cast this
