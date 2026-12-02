import OMAStatements.S_mo_106066
import Mathlib
open OMA.S_mo_106066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106066.main) := fun h => by
  obtain ⟨p, hp⟩ := h 0
  have := hp 2 1 1 two_pos one_pos one_pos
  have e : qprod p 2 1 = 2 := by
    unfold qprod
    split_ifs with h
    · norm_num
    · rw [Real.one_rpow, add_sub_cancel_right, ← Real.rpow_mul two_pos.le,
        mul_one_div_cancel (sub_ne_zero.2 (Ne.symm h)), Real.rpow_one]
  rw [e] at this
  norm_num [qprod] at this
