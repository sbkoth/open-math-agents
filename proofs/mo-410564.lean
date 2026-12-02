import OMAStatements.S_mo_410564

open Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410564.main) := fun h => by
  have := h ℤ {0, 1, 3} {0, 1, 3} (by decide) (by decide)
  rw [Finset.union_idempotent, show ({0, 1, 3} - {0, 1, 3} : Finset ℤ).card = 7 by decide,
    show ({0, 1, 3} + {0, 1, 3} : Finset ℤ).card = 6 by decide,
    show ({0, 1, 3} : Finset ℤ).card = 3 by decide, Real.sqrt_mul_self (by norm_num)] at this
  norm_num at this
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 7 / 3)]
