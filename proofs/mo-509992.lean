import OMAStatements.S_mo_509992
import Mathlib

open OMA.S_mo_509992

private def p : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def i : ZMod 2 →+ ZMod 4 where
  toFun := fun x => if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509992.main) := fun h => by
  obtain ⟨s, hs⟩ := h _ _ _ _ _ i (i.comp p) p i p (by decide) (by unfold ExactAt; decide)
    (by unfold ExactAt; decide) (by decide) (by decide) (by unfold ExactAt; decide) (by decide)
    ⟨.id _, rfl⟩ ⟨.id _, rfl⟩
  have : ∀ x : ZMod 4, p x = 1 → x + x ≠ 0 := by decide
  exact this _ (DFunLike.congr_fun hs 1) (by rw [← map_add]; exact map_zero s)
