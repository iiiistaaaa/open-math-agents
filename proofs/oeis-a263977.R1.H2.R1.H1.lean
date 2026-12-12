import OMAReductions.R_oeis_a263977_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a263977_R1_H2_R1.H1 := by
  intro k _ _ _ hk
  subst hk
  first
    | exact ⟨5, by norm_num, by norm_num⟩
    | exact ⟨7, by norm_num, by norm_num⟩
    | exact ⟨11, by norm_num, by norm_num⟩
    | exact ⟨13, by norm_num, by norm_num⟩
    | exact ⟨17, by norm_num, by norm_num⟩
    | exact ⟨19, by norm_num, by norm_num⟩
    | exact ⟨23, by norm_num, by norm_num⟩
    | exact ⟨29, by norm_num, by norm_num⟩
    | exact ⟨31, by norm_num, by norm_num⟩
    | exact ⟨37, by norm_num, by norm_num⟩
    | exact ⟨41, by norm_num, by norm_num⟩
    | exact ⟨43, by norm_num, by norm_num⟩
    | exact ⟨47, by norm_num, by norm_num⟩
    | exact ⟨53, by norm_num, by norm_num⟩
    | exact ⟨59, by norm_num, by norm_num⟩
    | exact ⟨61, by norm_num, by norm_num⟩
    | exact ⟨67, by norm_num, by norm_num⟩
    | exact ⟨71, by norm_num, by norm_num⟩
    | exact ⟨73, by norm_num, by norm_num⟩
    | exact ⟨79, by norm_num, by norm_num⟩
    | exact ⟨83, by norm_num, by norm_num⟩
    | exact ⟨89, by norm_num, by norm_num⟩
    | exact ⟨97, by norm_num, by norm_num⟩
