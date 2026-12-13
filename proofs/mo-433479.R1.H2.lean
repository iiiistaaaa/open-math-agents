import OMAReductions.R_mo_433479_R1

theorem OMA.dsq_aux (u v : OMA.S_mo_433479.Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem OMA.alg_aux (a0 a1 b0 b1 c0 c1 d0 d1 y0 y1 t : ℝ) (ht : 0 < t) (hy : y0 = 0)
    (ha : a0 ≤ 0) (hb : b0 ≤ 0) (hc : c0 ≤ 0) (hd : d0 ≤ 0)
    (E1 : (a0 - y0) ^ 2 + (a1 - y1) ^ 2 = t ^ 2) (E2 : (b0 - y0) ^ 2 + (b1 - y1) ^ 2 = t ^ 2)
    (E3 : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = (2 * t) ^ 2)
    (E4 : (c0 - y0) ^ 2 + (c1 - y1) ^ 2 = t ^ 2) (E5 : (d0 - y0) ^ 2 + (d1 - y1) ^ 2 = t ^ 2)
    (E6 : (c0 - d0) ^ 2 + (c1 - d1) ^ 2 = (2 * t) ^ 2)
    (E7 : (a0 - c0) ^ 2 + (a1 - c1) ^ 2 = t ^ 2 + t ^ 2) : False := by
  subst hy
  have S1 : (a0 + b0) ^ 2 + (a1 + b1 - 2 * y1) ^ 2 = 0 := by
    linear_combination 2 * E1 + 2 * E2 - E3
  have S2 : (c0 + d0) ^ 2 + (c1 + d1 - 2 * y1) ^ 2 = 0 := by
    linear_combination 2 * E4 + 2 * E5 - E6
  have q1 : (a0 + b0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a0 + b0), sq_nonneg (a1 + b1 - 2 * y1)]
  have q2 : (c0 + d0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (c0 + d0), sq_nonneg (c1 + d1 - 2 * y1)]
  have ha0 : a0 = 0 := by
    have := (pow_eq_zero_iff two_ne_zero).mp q1
    linarith
  have hc0 : c0 = 0 := by
    have := (pow_eq_zero_iff two_ne_zero).mp q2
    linarith
  subst ha0 hc0
  have hPQ : (a1 - y1) * (c1 - y1) = 0 := by
    linear_combination (E1 + E4 - E7) / 2
  rcases mul_eq_zero.mp hPQ with h | h
  · have : a1 = y1 := by linarith
    subst this
    nlinarith
  · have : c1 = y1 := by linarith
    subst this
    nlinarith

theorem OMA.solution : OMA.R_mo_433479_R1.H2 := by
  classical
  intro p hP x hx
  have hyle : (p.place x) 0 ≤ 0 := hP _ ⟨x, rfl⟩
  rcases hyle.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x.val hx
  let F : OMA.S_mo_433479.Plane → OMA.S_mo_433479.Plane :=
    fun z => if hz : z ∈ p.shape then p.place ⟨z, hz⟩ else 0
  have hFz : ∀ z (hz : z ∈ p.shape), F z = p.place ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hFle : ∀ z ∈ p.shape, F z 0 ≤ 0 := by
    intro z hz
    rw [hFz z hz]
    exact hP _ ⟨_, rfl⟩
  have key : ∀ z w, z ∈ p.shape → w ∈ p.shape → dist (F z) (F w) = dist z w := by
    intro z w hz hw
    rw [hFz z hz, hFz w hw]
    exact p.distancePreserving.dist_eq ⟨z, hz⟩ ⟨w, hw⟩
  have ht : 0 < r / 2 := by positivity
  have hx' : x.val ∈ p.shape := x.2
  have hy : F x.val 0 = 0 := by rw [hFz x.val hx']; exact h
  obtain ⟨a, ha⟩ : ∃ a : OMA.S_mo_433479.Plane, a = x.val + EuclideanSpace.single 0 (r / 2) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : OMA.S_mo_433479.Plane, b = x.val + EuclideanSpace.single 0 (-(r / 2)) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : OMA.S_mo_433479.Plane, c = x.val + EuclideanSpace.single 1 (r / 2) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : OMA.S_mo_433479.Plane, d = x.val + EuclideanSpace.single 1 (-(r / 2)) :=
    ⟨_, rfl⟩
  have a0 : a 0 = x.val 0 + r / 2 := by rw [ha]; simp
  have a1 : a 1 = x.val 1 := by rw [ha]; simp
  have b0 : b 0 = x.val 0 + -(r / 2) := by rw [hb]; simp
  have b1 : b 1 = x.val 1 := by rw [hb]; simp
  have c0 : c 0 = x.val 0 := by rw [hc]; simp
  have c1 : c 1 = x.val 1 + r / 2 := by rw [hc]; simp
  have d0 : d 0 = x.val 0 := by rw [hd]; simp
  have d1 : d 1 = x.val 1 + -(r / 2) := by rw [hd]; simp
  have ma : a ∈ p.shape := by
    have h0 := OMA.dsq_aux a x.val
    rw [a0, a1] at h0
    have hd' : dist a x.val < r := by
      nlinarith [dist_nonneg (x := a) (y := x.val)]
    exact interior_subset (hball (Metric.mem_ball.mpr hd'))
  have mb : b ∈ p.shape := by
    have h0 := OMA.dsq_aux b x.val
    rw [b0, b1] at h0
    have hd' : dist b x.val < r := by
      nlinarith [dist_nonneg (x := b) (y := x.val)]
    exact interior_subset (hball (Metric.mem_ball.mpr hd'))
  have mc : c ∈ p.shape := by
    have h0 := OMA.dsq_aux c x.val
    rw [c0, c1] at h0
    have hd' : dist c x.val < r := by
      nlinarith [dist_nonneg (x := c) (y := x.val)]
    exact interior_subset (hball (Metric.mem_ball.mpr hd'))
  have md : d ∈ p.shape := by
    have h0 := OMA.dsq_aux d x.val
    rw [d0, d1] at h0
    have hd' : dist d x.val < r := by
      nlinarith [dist_nonneg (x := d) (y := x.val)]
    exact interior_subset (hball (Metric.mem_ball.mpr hd'))
  have E1 : (F a 0 - F x.val 0) ^ 2 + (F a 1 - F x.val 1) ^ 2 = (r / 2) ^ 2 := by
    have h0 := OMA.dsq_aux a x.val
    rw [← key _ _ ma hx', OMA.dsq_aux, a0, a1] at h0
    linear_combination h0
  have E2 : (F b 0 - F x.val 0) ^ 2 + (F b 1 - F x.val 1) ^ 2 = (r / 2) ^ 2 := by
    have h0 := OMA.dsq_aux b x.val
    rw [← key _ _ mb hx', OMA.dsq_aux, b0, b1] at h0
    linear_combination h0
  have E3 : (F a 0 - F b 0) ^ 2 + (F a 1 - F b 1) ^ 2 = (2 * (r / 2)) ^ 2 := by
    have h0 := OMA.dsq_aux a b
    rw [← key _ _ ma mb, OMA.dsq_aux, a0, a1, b0, b1] at h0
    linear_combination h0
  have E4 : (F c 0 - F x.val 0) ^ 2 + (F c 1 - F x.val 1) ^ 2 = (r / 2) ^ 2 := by
    have h0 := OMA.dsq_aux c x.val
    rw [← key _ _ mc hx', OMA.dsq_aux, c0, c1] at h0
    linear_combination h0
  have E5 : (F d 0 - F x.val 0) ^ 2 + (F d 1 - F x.val 1) ^ 2 = (r / 2) ^ 2 := by
    have h0 := OMA.dsq_aux d x.val
    rw [← key _ _ md hx', OMA.dsq_aux, d0, d1] at h0
    linear_combination h0
  have E6 : (F c 0 - F d 0) ^ 2 + (F c 1 - F d 1) ^ 2 = (2 * (r / 2)) ^ 2 := by
    have h0 := OMA.dsq_aux c d
    rw [← key _ _ mc md, OMA.dsq_aux, c0, c1, d0, d1] at h0
    linear_combination h0
  have E7 : (F a 0 - F c 0) ^ 2 + (F a 1 - F c 1) ^ 2 = (r / 2) ^ 2 + (r / 2) ^ 2 := by
    have h0 := OMA.dsq_aux a c
    rw [← key _ _ ma mc, OMA.dsq_aux, a0, a1, c0, c1] at h0
    linear_combination h0
  exact OMA.alg_aux _ _ _ _ _ _ _ _ _ _ _ ht hy (hFle _ ma) (hFle _ mb) (hFle _ mc)
    (hFle _ md) E1 E2 E3 E4 E5 E6 E7
