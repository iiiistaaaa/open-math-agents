import OMAStatements.S_mo_144285

open OMA.S_mo_144285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144285.main) := by
  intro h
  have h' := h (2) (2)
  revert h'
  decide +kernel
