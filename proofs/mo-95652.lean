import OMAStatements.S_mo_95652

-- Problem: Ideal class group isomorphic to $\mathbb{Z}$
-- Upstream: formal-conjectures statements/mo-95652.lean:0 (declaration OMA.S_mo_95652.main)
-- Credit: @sbkoth (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof: the coordinate ring R = F[X][Y]/(Y^2 + Y - X^3) over F = algebraic closure of F_2 is
-- finite free over the Dedekind domain F[X], and the Y-derivative of the equation is 2Y + 1 = 1,
-- so Omega[R/F[X]] = 0 (R is unramified over F[X]); Mathlib's
-- `isDedekindDomain.of_formallyUnramified` makes R a Dedekind domain. Every x in F gives a
-- point (x, y) with y^2 + y = x^3 (F is algebraically closed, and every point is nonsingular since
-- 2y + 1 = 1), and Mathlib's injective `toClass` embeds these infinitely many points in the class
-- group.

open Polynomial WeierstrassCurve

namespace MO95652
abbrev F := AlgebraicClosure (ZMod 2)
noncomputable abbrev W : WeierstrassCurve.Affine F := OMA.S_mo_95652.curve

instance : CharP F 2 := inferInstance

lemma two_eq_zero : (2 : F) = 0 := CharTwo.two_eq_zero

lemma exists_y (x : F) : ∃ y : F, y ^ 2 + y = x ^ 3 := by
  have hdeg : (X ^ 2 + (X + C (-(x ^ 3))) : F[X]).degree ≠ 0 := by
    rw [degree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_add_C, degree_X_pow]; norm_num
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨y, ?_⟩
  simp [IsRoot] at hy
  linear_combination hy

lemma nonsing (x y : F) (h : y ^ 2 + y = x ^ 3) : W.Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [Affine.equation_iff']
    simp [W, OMA.S_mo_95652.curve]
    linear_combination h
  · simp [W, OMA.S_mo_95652.curve, two_eq_zero]

noncomputable def pt (x : F) : W.Point :=
  .some x (exists_y x).choose (nonsing x _ (exists_y x).choose_spec)

lemma pt_injective : Function.Injective pt := by
  intro a b h
  simp only [pt, Affine.Point.some.injEq] at h
  exact h.1

instance : Infinite W.Point := Infinite.of_injective pt pt_injective

open Classical in
lemma infinite_class : Infinite (ClassGroup W.CoordinateRing) := by
  have : Infinite (Additive (ClassGroup W.CoordinateRing)) :=
    Infinite.of_injective _ Affine.Point.toClass_injective
  exact this

lemma deriv_poly : derivative (W.polynomial) = 1 := by
  simp only [Affine.polynomial, W, OMA.S_mo_95652.curve]
  simp
  rw [← C_pow, derivative_C, CharTwo.add_self_eq_zero]
  ring

lemma D_root : KaehlerDifferential.D F[X] W.CoordinateRing (AdjoinRoot.root W.polynomial) = 0 := by
  have h := congrArg (KaehlerDifferential.D F[X] W.CoordinateRing)
    (AdjoinRoot.aeval_eq (f := W.polynomial) W.polynomial)
  rw [AdjoinRoot.mk_self, map_zero, Derivation.map_aeval, deriv_poly, map_one, one_smul] at h
  exact h

instance : Algebra.FormallyUnramified F[X] W.CoordinateRing := by
  refine ⟨⟨fun a b => ?_⟩⟩
  have key : ∀ x : W.CoordinateRing, KaehlerDifferential.D F[X] W.CoordinateRing x = 0 := by
    intro x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq, Derivation.map_aeval, D_root, smul_zero]
  have htop := KaehlerDifferential.span_range_derivation F[X] W.CoordinateRing
  have hbot : Submodule.span W.CoordinateRing
      (Set.range (KaehlerDifferential.D F[X] W.CoordinateRing)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact key x
  have ha : a ∈ (⊥ : Submodule W.CoordinateRing _) := by rw [← hbot, htop]; trivial
  have hb : b ∈ (⊥ : Submodule W.CoordinateRing _) := by rw [← hbot, htop]; trivial
  rw [Submodule.mem_bot] at ha hb
  rw [ha, hb]

instance : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)

lemma dedekind : IsDedekindDomain W.CoordinateRing :=
  isDedekindDomain.of_formallyUnramified F[X] W.CoordinateRing

end MO95652

theorem OMA.solution : type_of% @OMA.S_mo_95652.main :=
  ⟨MO95652.dedekind, MO95652.infinite_class⟩
