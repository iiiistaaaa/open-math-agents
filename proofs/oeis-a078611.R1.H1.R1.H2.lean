import OMAReductions.R_oeis_a078611_R1_H1_R1

namespace OMA.A078611Aux

def pc (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun m => decide (m < 2) || n % m != 0)

theorem pc_sound {n : ℕ} (h : pc n = true) : n.Prime := by
  unfold pc at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : 2 ≤ n := of_decide_eq_true h1
  rw [Nat.prime_def_lt]
  refine ⟨h1', fun m hmn hdvd => ?_⟩
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have h3 := h2 m (List.mem_range.2 hmn)
  have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp [hmod] at h3 <;> omega

theorem pc_complete {n : ℕ} (h : n.Prime) : pc n = true := by
  unfold pc
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨decide_eq_true h.two_le, fun m hm => ?_⟩
  have hm' := List.mem_range.1 hm
  by_cases h2 : m < 2
  · simp [h2]
  · have hne : n % m ≠ 0 := by
      intro h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases h.eq_one_or_self_of_dvd m hd with h' | h' <;> omega
    simp [h2, hne]

def good (n : ℕ) : Bool :=
  (List.range n).any (fun k => decide (0 < k) && pc (n - k) && pc (n + k))

theorem all_good : (List.range 501).all (fun n => decide (n < 4) || !pc n || good n) = true := by
  decide +kernel

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hb⟩ := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  exact ⟨k, of_decide_eq_true hb.1.1, List.mem_range.1 hk, pc_sound hb.1.2, pc_sound hb.2⟩

end OMA.A078611Aux

theorem OMA.solution : OMA.R_oeis_a078611_R1_H1_R1.H2 := by
  intro p hp h3 h500 _
  have h := List.all_eq_true.1 OMA.A078611Aux.all_good p (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · have := of_decide_eq_true h
    omega
  · simp [OMA.A078611Aux.pc_complete hp] at h
  · exact OMA.A078611Aux.good_sound h
