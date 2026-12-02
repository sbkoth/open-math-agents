import OMAStatements.S_mo_154227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154227.main := by
  intro n M
  refine ⟨fun x t h => by rw [h.deriv]; exact M.le_opNorm _, fun b => M.opNorm_le_bound,
    fun v => ⟨fun h => (h 0).unique (hasDerivAt_const 0 v), fun h t => by rw [show M v = 0 from h]; exact hasDerivAt_const t v⟩,
    M.toLinearMap.card_support_singularValues, ?_⟩
  rw [M.toLinearMap.card_support_singularValues, M.toLinearMap.finrank_range_add_finrank_ker]
  exact finrank_euclideanSpace_fin
