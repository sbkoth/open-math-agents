import OMAStatements.S_mo_349112
import Mathlib

open OMA.S_mo_349112

theorem OMA.solution : type_of% @OMA.S_mo_349112.main := fun p k h =>
  Polynomial.X_pow_dvd_iff.2 fun d hd => by
    simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      Nat.factorial_ne_zero] using h d (by omega)
