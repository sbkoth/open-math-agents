import OMAStatements.S_mse_3142145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3142145.main := by
  refine ⟨Real.deriv_exp, fun ⟨p, hp⟩ => ?_⟩
  have hd : p.derivative = p := Polynomial.funext fun x => by
    rw [← Polynomial.deriv, funext hp, Real.deriv_exp, hp]
  by_cases h : p.natDegree = 0
  · simpa [hd ▸ Polynomial.derivative_of_natDegree_zero h] using hp 0
  · exact (Polynomial.natDegree_derivative_lt h).ne (by rw [hd])
