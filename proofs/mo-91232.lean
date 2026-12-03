import OMAStatements.S_mo_91232
import Mathlib

open OMA.S_mo_91232

theorem OMA.solution : type_of% @OMA.S_mo_91232.main := by
  intro n x y h
  have := sub_ne_zero.mpr h
  induction n with
  | zero => simp [hermiteH]; field_simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    simp only [hermiteH]
    push_cast
    field_simp
    ring
