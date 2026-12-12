import OMAReductions.R_oeis_a087982_R1_H1_R1

def OMA.kraeuterLeftInv5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, 0, 0, 1; 0, -1, 0, 0, 1; 0, 0, -1, 0, 1; 0, 0, 0, -1, 1; 1, 1, 1, 1, -2]

theorem OMA.kraeuterLeftInv5_mul :
    OMA.kraeuterLeftInv5 * OMA.S_oeis_a087982.kraeuterMatrix 5 = (2:ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  ext i j
  revert i j
  first
    | decide +kernel
    | (intro i j
       fin_cases i <;> fin_cases j <;>
         simp [OMA.kraeuterLeftInv5, OMA.S_oeis_a087982.kraeuterMatrix, Matrix.mul_apply,
           Fin.sum_univ_succ, Matrix.one_apply])

theorem OMA.solution : OMA.R_oeis_a087982_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨OMA.S_oeis_a087982.kraeuterMatrix 5, ?_, ?_, rfl⟩
  · intro i j
    simp only [OMA.S_oeis_a087982.kraeuterMatrix, Matrix.of_apply]
    split_ifs <;> simp
  · intro h0
    have hd := congrArg Matrix.det OMA.kraeuterLeftInv5_mul
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, h0, mul_zero] at hd
    norm_num at hd
