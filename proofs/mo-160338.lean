import OMAStatements.S_mo_160338
import Mathlib

open MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160338.main) := fun h => by
  let f : ℕ → ENNReal := fun n => 1 + (n : ENNReal)⁻¹
  let μ := Measure.count.withDensity f
  have hs n : μ {n} = f n := by simp [μ]
  have : (1 : ENNReal) ∈ closure {x | ∃ A, MeasurableSet A ∧ μ A = x} := mem_closure_of_tendsto
    (by simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero : Tendsto f atTop (nhds 1))
    (.of_forall fun n => ⟨{n}, measurableSet_singleton n, hs n⟩)
  obtain ⟨A, -, hA⟩ := (h ℕ μ).closure_eq ▸ this
  obtain rfl | ⟨n, hn⟩ := A.eq_empty_or_nonempty
  · simp at hA
  · exact (hA ▸ hs n ▸ measure_mono (μ := μ) (Set.singleton_subset_iff.2 hn)).not_gt
      (ENNReal.lt_add_right ENNReal.one_ne_top (by simp))
