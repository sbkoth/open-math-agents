import OMAStatements.S_mo_306694
import Mathlib

open OMA.S_mo_306694

instance (a b n : ℕ) : Decidable (HasLength a b n) := by unfold HasLength; infer_instance

lemma key : ∀ j : Fin 5, (0 < recB j ∧ recB j < recA j ∧ HasLength (recA j) (recB j) (j + 2)) ∧
    (∀ a < recA j, ∀ b < a, 0 < b → ¬ HasLength a b (j + 2)) ∧
    (∀ b < recB j, 0 < b → ¬ HasLength (recA j) b (j + 2)) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_306694.main := fun j =>
  let ⟨h1, h2, h3⟩ := key j
  ⟨⟨⟨_, h1⟩, fun a ⟨b, hb, hba, hl⟩ => not_lt.1 fun h => h2 a h b hba hb hl⟩,
    h1, fun b ⟨hb, _, hl⟩ => not_lt.1 fun h => h3 b h hb hl⟩
