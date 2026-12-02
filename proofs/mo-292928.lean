import OMAStatements.S_mo_292928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292928.main := by
  intro R _ J
  exact ⟨fun h => le_antisymm (fun t ht => (Ideal.span_singleton_le_iff_mem _).1 (h _ ⟨⟨t, rfl⟩⟩ ((Ideal.span_singleton_le_iff_mem _).2 ht)))
    fun j hj => Submodule.mem_annihilator.2 fun r hr => by simpa [mul_comm] using Submodule.mem_annihilator.1 hr j hj,
    fun h _ _ hI => h ▸ hI⟩
