import OMAStatements.S_mo_212694
import Mathlib

open OMA.S_mo_212694

theorem OMA.solution : type_of% @OMA.S_mo_212694.main := fun M _ pole =>
  ⟨fun A => ⟨fun x y => x.val = y.val ∨ x.val * y.val ∈ pole, fun _ => .inl rfl,
      fun {x y} h => h.imp Eq.symm (mul_comm x.val y.val ▸ ·)⟩,
    fun A x y h => ⟨(·.elim (fun e => (h (Subtype.ext e)).elim) id), .inr⟩,
    fun A B x y u v hx hy => by simp only [hx, hy]⟩
