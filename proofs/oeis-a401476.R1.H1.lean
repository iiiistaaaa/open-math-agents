import OMAReductions.R_oeis_a401476_R1

namespace OMA.R_oeis_a401476_R1
open OMA.S_oeis_a401476

def oma401SS (n B : ℕ) : Finset ℕ := n.divisors.filter (fun d => ∀ q ∈ d.primeFactors, q < B)

theorem oma401SS_mem {n B d : ℕ} :
    d ∈ oma401SS n B ↔ (d ∣ n ∧ n ≠ 0) ∧ ∀ q ∈ d.primeFactors, q < B := by
  unfold oma401SS
  rw [Finset.mem_filter, Nat.mem_divisors]

abbrev oma401Hyp (n B : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p < B → p ≤ (∑ d ∈ oma401SS n p, d) + 1

theorem oma401_base {n : ℕ} (hn : n ≠ 0) :
    ∀ x ≤ ∑ d ∈ oma401SS n 0, d, ∃ s ⊆ oma401SS n 0, ∑ d ∈ s, d = x := by
  have hsub : oma401SS n 0 ⊆ {1} := by
    intro d hd
    rw [oma401SS_mem] at hd
    rw [Finset.mem_singleton]
    by_contra h1
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hn (Nat.eq_zero_of_zero_dvd hd.1.1)
    have := hd.2 d.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd d, hd0⟩)
    omega
  have h1 : (1:ℕ) ∈ oma401SS n 0 := by
    rw [oma401SS_mem]
    refine ⟨⟨one_dvd n, hn⟩, ?_⟩
    intro q hq
    simp at hq
  have hsum : ∑ d ∈ oma401SS n 0, d ≤ 1 := by
    calc ∑ d ∈ oma401SS n 0, d ≤ ∑ d ∈ ({1} : Finset ℕ), d := Finset.sum_le_sum_of_subset hsub
      _ = 1 := by simp
  intro x hx
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, Finset.singleton_subset_iff.mpr h1, by simp⟩

theorem oma401_step (B : ℕ)
    (ih : ∀ n, n ≠ 0 → oma401Hyp n B → ∀ x ≤ ∑ d ∈ oma401SS n B, d,
      ∃ s ⊆ oma401SS n B, ∑ d ∈ s, d = x) :
    ∀ n, n ≠ 0 → oma401Hyp n (B+1) → ∀ x ≤ ∑ d ∈ oma401SS n (B+1), d,
      ∃ s ⊆ oma401SS n (B+1), ∑ d ∈ s, d = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro hn hyp x hx
  have hypB : oma401Hyp n B := fun p hp hpB => hyp p hp (by omega)
  have hmono : oma401SS n B ⊆ oma401SS n (B+1) := by
    intro d hd
    rw [oma401SS_mem] at hd ⊢
    exact ⟨hd.1, fun q hq => by have := hd.2 q hq; omega⟩
  by_cases hB : B.Prime ∧ B ∣ n
  · obtain ⟨hBp, hBn⟩ := hB
    have hB2 := hBp.two_le
    have hBpos : 0 < B := by omega
    obtain ⟨m, rfl⟩ := hBn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hn
    have hmlt : m < B * m := by
      have : 0 < m := Nat.pos_of_ne_zero hm0
      nlinarith
    have hBmem : B ∈ (B*m).primeFactors := Nat.mem_primeFactors.mpr ⟨hBp, dvd_mul_right B m, hn⟩
    have hBT : B ≤ (∑ d ∈ oma401SS (B*m) B, d) + 1 := hyp B hBmem (by omega)
    have hsubm : ∀ p ≤ B, oma401SS (B*m) p ⊆ oma401SS m p := by
      intro p hp d hd
      rw [oma401SS_mem] at hd ⊢
      obtain ⟨⟨hdn, -⟩, hq⟩ := hd
      refine ⟨⟨?_, hm0⟩, hq⟩
      have hnd : ¬ B ∣ d := by
        intro hBd
        have hd0 : d ≠ 0 := by
          rintro rfl
          exact hn (Nat.eq_zero_of_zero_dvd hdn)
        have := hq B (Nat.mem_primeFactors.mpr ⟨hBp, hBd, hd0⟩)
        omega
      have hcop : Nat.Coprime d B := ((Nat.Prime.coprime_iff_not_dvd hBp).mpr hnd).symm
      first
        | exact hcop.dvd_of_dvd_mul_left hdn
        | exact hcop.dvd_of_dvd_mul_right hdn
        | exact hcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hdn)
        | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hdn)
    have hypm : oma401Hyp m (B+1) := by
      intro p hp hpB
      have hpn : p ∈ (B*m).primeFactors := Nat.primeFactors_mono (dvd_mul_left m B) hn hp
      have h1 := hyp p hpn hpB
      have h2 : ∑ d ∈ oma401SS (B*m) p, d ≤ ∑ d ∈ oma401SS m p, d :=
        Finset.sum_le_sum_of_subset (hsubm p (by omega))
      omega
    have ihm := ihn m hmlt hm0 hypm
    have ihB := ih (B*m) hn hypB
    have himg : (oma401SS m (B+1)).image (fun x => B * x) ⊆ oma401SS (B*m) (B+1) := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨e, he, rfl⟩ := hd
      show B * e ∈ oma401SS (B*m) (B+1)
      rw [oma401SS_mem] at he ⊢
      obtain ⟨⟨hem, -⟩, hq⟩ := he
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hm0 (Nat.eq_zero_of_zero_dvd hem)
      refine ⟨⟨mul_dvd_mul_left B hem, hn⟩, ?_⟩
      intro q hq'
      rw [Nat.primeFactors_mul (by omega) he0, Finset.mem_union, hBp.primeFactors,
        Finset.mem_singleton] at hq'
      rcases hq' with h | h
      · omega
      · exact hq q h
    have hdisj : Disjoint (oma401SS (B*m) B) ((oma401SS m (B+1)).image (fun x => B * x)) := by
      rw [Finset.disjoint_left]
      intro d hd hd'
      rw [Finset.mem_image] at hd'
      obtain ⟨e, he, rfl⟩ := hd'
      rw [oma401SS_mem] at hd he
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hm0 (Nat.eq_zero_of_zero_dvd he.1.1)
      have := hd.2 B (Nat.mem_primeFactors.mpr ⟨hBp, dvd_mul_right B e, mul_ne_zero (by omega) he0⟩)
      omega
    have hsumimg : ∑ d ∈ (oma401SS m (B+1)).image (fun x => B * x), d
        = B * ∑ d ∈ oma401SS m (B+1), d := by
      rw [Finset.sum_image, Finset.mul_sum]
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hBpos h
    have hcover : oma401SS (B*m) (B+1) ⊆
        oma401SS (B*m) B ∪ (oma401SS m (B+1)).image (fun x => B * x) := by
      intro d hd
      rw [Finset.mem_union]
      have hd' := hd
      rw [oma401SS_mem] at hd'
      obtain ⟨⟨hdn, -⟩, hq⟩ := hd'
      by_cases hBd : B ∣ d
      · right
        obtain ⟨e, rfl⟩ := hBd
        rw [Finset.mem_image]
        refine ⟨e, ?_, rfl⟩
        have hd0 : B * e ≠ 0 := by
          intro h
          rw [h] at hdn
          exact hn (Nat.eq_zero_of_zero_dvd hdn)
        rw [oma401SS_mem]
        refine ⟨⟨(mul_dvd_mul_iff_left (by omega : B ≠ 0)).mp hdn, hm0⟩, ?_⟩
        intro q hq'
        exact hq q (Nat.primeFactors_mono (dvd_mul_left e B) hd0 hq')
      · left
        rw [oma401SS_mem]
        refine ⟨⟨hdn, hn⟩, ?_⟩
        intro q hq'
        have h1 := hq q hq'
        have h2 : q ≠ B := by
          intro h
          rw [h] at hq'
          exact hBd (Nat.dvd_of_mem_primeFactors hq')
        omega
    have hbound : ∑ d ∈ oma401SS (B*m) (B+1), d ≤
        (∑ d ∈ oma401SS (B*m) B, d) + B * ∑ d ∈ oma401SS m (B+1), d := by
      calc ∑ d ∈ oma401SS (B*m) (B+1), d
          ≤ ∑ d ∈ oma401SS (B*m) B ∪ (oma401SS m (B+1)).image (fun x => B * x), d :=
            Finset.sum_le_sum_of_subset hcover
        _ = _ := by rw [Finset.sum_union hdisj, hsumimg]
    obtain ⟨y, r, hy, hr, hxe⟩ : ∃ y r, y ≤ ∑ d ∈ oma401SS m (B+1), d ∧
        r ≤ ∑ d ∈ oma401SS (B*m) B, d ∧ x = r + B * y := by
      by_cases hc : x / B ≤ ∑ d ∈ oma401SS m (B+1), d
      · refine ⟨x / B, x % B, hc, ?_, ?_⟩
        · have := Nat.mod_lt x hBpos
          omega
        · have := Nat.mod_add_div x B
          omega
      · push_neg at hc
        have h1 : B * ((∑ d ∈ oma401SS m (B+1), d) + 1) ≤ B * (x / B) :=
          Nat.mul_le_mul le_rfl (by omega)
        have h2 : B * (x / B) ≤ x := by
          have := Nat.mod_add_div x B
          omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
          (show B * ∑ d ∈ oma401SS m (B+1), d ≤ x by nlinarith)
        refine ⟨∑ d ∈ oma401SS m (B+1), d, r, le_rfl, ?_, ?_⟩
        · nlinarith
        · omega
    obtain ⟨s1, hs1, hs1sum⟩ := ihB r hr
    obtain ⟨s2, hs2, hs2sum⟩ := ihm y hy
    have hdisj' : Disjoint s1 (s2.image (fun x => B * x)) :=
      Finset.disjoint_of_subset_left hs1
        (Finset.disjoint_of_subset_right (Finset.image_subset_image hs2) hdisj)
    refine ⟨s1 ∪ s2.image (fun x => B * x), ?_, ?_⟩
    · apply Finset.union_subset (hs1.trans hmono)
      exact (Finset.image_subset_image hs2).trans himg
    · rw [Finset.sum_union hdisj', Finset.sum_image, ← Finset.mul_sum, hs1sum, hs2sum, hxe]
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hBpos h
  · have hsub : oma401SS n (B+1) ⊆ oma401SS n B := by
      intro d hd
      rw [oma401SS_mem] at hd ⊢
      refine ⟨hd.1, fun q hq => ?_⟩
      have h1 := hd.2 q hq
      have h2 : q ≠ B := by
        intro h
        rw [h] at hq
        exact hB ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans hd.1.1⟩
      omega
    obtain ⟨s, hs, hsum⟩ := ih n hn hypB x (hx.trans (Finset.sum_le_sum_of_subset hsub))
    exact ⟨s, hs.trans hmono, hsum⟩

theorem oma401_key (B : ℕ) : ∀ n, n ≠ 0 → oma401Hyp n B → ∀ x ≤ ∑ d ∈ oma401SS n B, d,
    ∃ s ⊆ oma401SS n B, ∑ d ∈ s, d = x := by
  induction B with
  | zero => intro n hn _; exact oma401_base hn
  | succ B ihB => exact oma401_step B ihB

theorem oma401_h1 : H1 := by
  intro n hn hgaps
  show 0 < n ∧ ∀ m : ℕ, 0 < m → m ≤ n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = m
  refine ⟨hn, fun x hx0 hxn => ?_⟩
  have hhyp : oma401Hyp n (n+1) := by
    intro p hp _
    exact hgaps p hp
  have hall : oma401SS n (n+1) = n.divisors := by
    ext d
    rw [oma401SS_mem, Nat.mem_divisors]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) ((Nat.dvd_of_mem_primeFactors hq).trans h.1)
      omega
  have hnle : n ≤ ∑ d ∈ oma401SS n (n+1), d := by
    rw [hall]
    exact Finset.single_le_sum (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x)
      (Nat.mem_divisors_self n hn.ne')
  obtain ⟨s, hs, hsum⟩ := oma401_key (n+1) n hn.ne' hhyp x (by omega)
  refine ⟨s, ?_, hsum⟩
  rw [← hall]
  exact hs

end OMA.R_oeis_a401476_R1

theorem OMA.solution : OMA.R_oeis_a401476_R1.H1 := by
  exact OMA.R_oeis_a401476_R1.oma401_h1
