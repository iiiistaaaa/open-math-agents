import OMAReductions.R_oeis_a306997_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a306997_R1_H2_R1.H1 := by
  intro p _ _ hp
  subst hp
  unfold OMA.S_oeis_a306997.countPrimes
  apply Finset.card_pos.mpr
  first
  | exact ⟨5, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨7, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨11, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨13, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨17, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨19, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨23, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨29, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨31, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨37, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨41, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨43, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨47, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨53, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨59, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨61, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨67, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨71, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨73, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨79, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨83, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨89, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨97, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨101, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨103, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨107, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
  | exact ⟨109, by simp only [Finset.mem_filter, Finset.mem_range]; norm_num⟩
