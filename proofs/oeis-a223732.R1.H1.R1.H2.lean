import OMAReductions.R_oeis_a223732_R1_H1_R1

namespace OMA.A223732Aux4

open OMA.S_oeis_a223732

def isqStep (m z b : ℕ) : ℕ := bif Nat.ble ((z + b) * (z + b)) m then z + b else z

def isq (m : ℕ) : ℕ :=
  isqStep m (isqStep m (isqStep m (isqStep m (isqStep m (isqStep m 0 32) 16) 8) 4) 2) 1

def tp (n x : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, y, z =>
    bif Nat.blt z y then [] else
      bif Nat.beq (x * x + y * y + z * z) n then (x, y, z) :: tp n x fuel (y + 1) (z - 1)
      else bif Nat.blt (x * x + y * y + z * z) n then tp n x fuel (y + 1) z
      else tp n x fuel y (z - 1)

def cands (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 31).flatMap (fun x => tp n x 64 x (isq (n - x * x - x * x)))

def isRep (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 1 t.1 && (Nat.ble t.1 t.2.1 && (Nat.ble t.2.1 t.2.2 &&
    (Nat.beq (t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2) n &&
      Nat.beq (Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)) 1)))

def sols (n : ℕ) : List (ℕ × ℕ × ℕ) := (cands n).filter (isRep n)

def two : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [_] => false
  | a :: b :: _ => decide (a ≠ b)

def ok (n : ℕ) : Bool :=
  decide (n % 8 = 0) || decide (n % 8 = 4) || decide (n % 8 = 7) || two (sols n)

theorem isRep_sound (n : ℕ) (t : ℕ × ℕ × ℕ) (h : isRep n t = true) : t ∈ reps n := by
  obtain ⟨x, y, z⟩ := t
  have h0 : (Nat.ble 1 x && (Nat.ble x y && (Nat.ble y z &&
      (Nat.beq (x * x + y * y + z * z) n && Nat.beq (Nat.gcd x (Nat.gcd y z)) 1)))) = true := h
  simp only [Bool.and_eq_true] at h0
  obtain ⟨h1, h2, h3, h4, h5⟩ := h0
  have e1 : 1 ≤ x := Nat.le_of_ble_eq_true h1
  have e2 : x ≤ y := Nat.le_of_ble_eq_true h2
  have e3 : y ≤ z := Nat.le_of_ble_eq_true h3
  have e4 : x * x + y * y + z * z = n := Nat.eq_of_beq_eq_true h4
  have e5 : Nat.gcd x (Nat.gcd y z) = 1 := Nat.eq_of_beq_eq_true h5
  show 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ Nat.gcd x (Nat.gcd y z) = 1
  refine ⟨by omega, e2, e3, ?_, e5⟩
  rw [← e4]; ring

theorem sols_sound (n : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ sols n) : t ∈ reps n :=
  isRep_sound n t (List.mem_filter.mp ht).2

theorem two_sound : ∀ l : List (ℕ × ℕ × ℕ), two l = true → ∃ a ∈ l, ∃ b ∈ l, a ≠ b
  | [], h => by simp [two] at h
  | [_], h => by simp [two] at h
  | a :: b :: _, h => ⟨a, by simp, b, by simp, by
      first
        | simpa [two] using h
        | exact of_decide_eq_true h⟩

theorem sq8 (x : ℕ) : (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ x = 8 * q + r :=
    ⟨x / 8, x % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod x 8).symm⟩
  have e : ∃ k, (8 * q + r) ^ 2 = 8 * k + r * r := ⟨8 * q * q + 2 * q * r, by ring⟩
  obtain ⟨k, hk⟩ := e
  rw [hk]
  interval_cases r <;> omega

theorem empty_of_mod (n : ℕ) (hn : n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7) :
    ∀ t ∈ reps n, False := by
  rintro ⟨x, y, z⟩ ht
  have ht' : 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧
      Nat.gcd x (Nat.gcd y z) = 1 := ht
  obtain ⟨-, -, -, hsum, hg⟩ := ht'
  have hx := sq8 x
  have hy := sq8 y
  have hz := sq8 z
  generalize x ^ 2 = a at hx hsum
  generalize y ^ 2 = b at hy hsum
  generalize z ^ 2 = c at hz hsum
  have hev : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by omega
  have h2 : 2 ∣ Nat.gcd x (Nat.gcd y z) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hev.1)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hev.2.1) (Nat.dvd_of_mod_eq_zero hev.2.2))
  rw [hg] at h2
  first
    | omega
    | exact absurd (Nat.le_of_dvd Nat.one_pos h2) (by norm_num)

theorem not_one (n : ℕ) (h : (∀ t ∈ reps n, False) ∨ ∃ a ∈ reps n, ∃ b ∈ reps n, a ≠ b) :
    (reps n).encard ≠ 1 := by
  intro h1
  rw [Set.encard_eq_one] at h1
  obtain ⟨c, hc⟩ := h1
  rcases h with h | ⟨a, ha, b, hb, hab⟩
  · exact h c (by rw [hc]; exact Set.mem_singleton c)
  · rw [hc] at ha hb
    exact hab ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)

theorem ok_sound (n : ℕ) (h : ok n = true) : (reps n).encard ≠ 1 := by
  refine not_one n ?_
  by_cases h0 : n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7
  · exact Or.inl (empty_of_mod n h0)
  · right
    have h' : two (sols n) = true := by
      simp only [ok, Bool.or_eq_true, decide_eq_true_eq] at h
      tauto
    obtain ⟨a, ha, b, hb, hab⟩ := two_sound _ h'
    exact ⟨a, sols_sound n a ha, b, sols_sound n b hb, hab⟩

set_option maxHeartbeats 0 in
theorem chunk1 : (List.range' 794 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk2 : (List.range' 1094 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk3 : (List.range' 1394 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk4 : (List.range' 1694 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk5 : (List.range' 1994 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk6 : (List.range' 2294 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk7 : (List.range' 2594 300).all ok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chunk8 : (List.range' 2894 107).all ok = true := by decide +kernel

theorem ok_of_mem (s k n : ℕ) (h : (List.range' s k).all ok = true) (h1 : s ≤ n)
    (h2 : n < s + k) : ok n = true := by
  rw [List.all_eq_true] at h
  apply h n
  first
    | exact List.mem_range'_1.mpr ⟨h1, h2⟩
    | exact List.mem_range'.mpr ⟨n - s, by omega, by omega⟩
    | (simp only [List.mem_range'_1]; omega)

theorem all_ok (n : ℕ) (h1 : 793 < n) (h2 : n ≤ 3000) : ok n = true := by
  rcases Nat.lt_or_ge n 1094 with h | h
  · exact ok_of_mem 794 300 n chunk1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1394 with h | h
  · exact ok_of_mem 1094 300 n chunk2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1694 with h | h
  · exact ok_of_mem 1394 300 n chunk3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1994 with h | h
  · exact ok_of_mem 1694 300 n chunk4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 2294 with h | h
  · exact ok_of_mem 1994 300 n chunk5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 2594 with h | h
  · exact ok_of_mem 2294 300 n chunk6 (by omega) (by omega)
  rcases Nat.lt_or_ge n 2894 with h | h
  · exact ok_of_mem 2594 300 n chunk7 (by omega) (by omega)
  · exact ok_of_mem 2894 107 n chunk8 (by omega) (by omega)

end OMA.A223732Aux4

theorem OMA.solution : OMA.R_oeis_a223732_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a223732_R1_H1_R1.H2
  intro n h1 h2 hT
  have hT' : 0 < n ∧ (OMA.S_oeis_a223732.reps n).encard = 1 := hT
  exact OMA.A223732Aux4.ok_sound n (OMA.A223732Aux4.all_ok n h1 h2) hT'.2
