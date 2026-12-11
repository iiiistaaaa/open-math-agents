import OMAReductions.R_oeis_a257317_R1_H1_R1

namespace OMA.Aux_a257317

open OMA.S_oeis_a257317

def P : List (ℕ × ℕ) :=
  [(0,2),(1,4),(2,6),(3,10),(4,14),(6,20),(8,24),(11,34),(12,36),(15,46),(16,50),(20,60),(21,64),(22,66),(25,76),(26,80),(30,90),(31,94),(34,104),(38,116),(46,140),(48,144),(51,154),(58,174),(63,190),(66,200),(68,206),(71,214),(73,220),(90,270),(91,274),(92,276),(95,286),(98,294),(113,340),(114,344),(116,350),(118,354),(121,364),(128,384),(136,410),(142,426),(143,430),(144,434),(146,440),(158,476),(161,484),(164,494),(165,496),(178,536),(180,540),(185,556),(188,566),(191,574),(198,596),(208,624),(214,644),(216,650),(222,666),(225,676),(231,694),(232,696),(234,704),(236,710),(238,714),(248,746),(252,756),(256,770),(260,780),(264,794),(283,850),(288,864),(295,886),(298,896)]

set_option maxHeartbeats 4000000 in
theorem memP : ∀ p ∈ P, p.1 ∈ S := by
  have h : ∀ p ∈ P, (3*p.2-1).Prime ∧ (3*p.2+1).Prime ∧ p.1 = p.2/3 := by
    norm_num [P]
  intro p hp
  obtain ⟨a, b, c⟩ := h p hp
  exact ⟨p.2, a, b, c⟩

theorem coverP : ∀ n < 301, 2 ≤ n → ∃ p ∈ P, ∃ q ∈ P, p.1 ≠ q.1 ∧ (p.1 % 2 = 0 ∨ q.1 % 2 = 0) ∧ n = p.1 + q.1 := by
  decide +kernel

end OMA.Aux_a257317

theorem OMA.solution : OMA.R_oeis_a257317_R1_H1_R1.H2 := by
  intro n h300 hn h1
  obtain ⟨p, hp, q, hq, hne, hev, heq⟩ := OMA.Aux_a257317.coverP n (by omega) (by omega)
  refine ⟨p.1, q.1, OMA.Aux_a257317.memP p hp, OMA.Aux_a257317.memP q hq, hne, ?_, heq⟩
  rcases hev with h | h
  · exact Or.inl (Nat.even_iff.mpr h)
  · exact Or.inr (Nat.even_iff.mpr h)
