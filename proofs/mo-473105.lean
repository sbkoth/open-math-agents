import OMAStatements.S_mo_473105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473105.main := fun h => by
  have := h 3 !![-2, 0, 0; 0, -1, -2; 0, -2, -1] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  simp [pow_succ, Fin.sum_univ_three, Matrix.mul_apply] at this
  norm_num at this
