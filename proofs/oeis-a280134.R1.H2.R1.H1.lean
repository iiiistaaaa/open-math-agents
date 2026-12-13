import OMAReductions.R_oeis_a280134_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a280134_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a280134_R1_H2_R1.H1
  intro n _ hn
  subst hn
  unfold OMA.S_oeis_a280134.a
  apply Finset.card_pos.mpr
  first
  | exact ⟨5, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨7, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨10, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨11, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨14, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨16, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨17, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨19, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨20, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨25, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨26, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨31, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨32, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨34, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨37, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨40, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨41, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨44, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨47, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨49, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨52, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨55, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨56, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨59, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨62, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨65, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨67, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨70, by rw [Finset.mem_filter, Finset.mem_range]; norm_num⟩
