import OMAStatements.S_mo_27738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_27738.main := by
  intro n x₀ x
  simp only [OMA.S_mo_27738.solve, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have := abs_le.1 (sq_le_sq.1 (by linarith : x i ^ 2 ≤ x₀ ^ 2))
  rw [← Int.natCast_natAbs] at this
  exact ⟨(x i + x₀.natAbs).toNat, by omega, by omega⟩
