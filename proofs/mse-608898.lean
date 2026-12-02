import OMAStatements.S_mse_608898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_608898.main := by
  refine ⟨fun j => ⟨fun ⟨t, _, _, h⟩ => ?_, fun ⟨h1, h2⟩ => ⟨(50 * j - 1) / 49, ?_, ?_, ?_⟩⟩, by decide, by decide, by decide⟩
  · have : (1 : ℚ) < 50 * j ∧ (50 : ℚ) * j < 4803 := ⟨by linarith, by linarith⟩
    norm_cast at this
    omega
  all_goals have : (1 : ℚ) ≤ j ∧ (j : ℚ) ≤ 96 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  all_goals linarith
