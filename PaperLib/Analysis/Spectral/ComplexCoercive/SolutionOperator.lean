/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.ComplexCoercive.Continuity
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Lax--Milgram Solution Map and Compact Solution Operator of a Coercive Sesquilinear Form

For a coercive bounded sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` on a `𝕜`-Hilbert space `V` and a
continuous linear operator `J : V →L[𝕜] H` into a `𝕜`-inner product space `H`, this module defines
the Lax--Milgram solution map `hB.formSolutionMap J : H →L[𝕜] V` and the solution operator
`hB.formSolutionOperator J : H →L[𝕜] H`, establishing completion compatibility, compactness,
non-Hermitian adjoint duality with `B.sesqAdjoint`, Hermitian symmetry and self-adjointness, and
kernel characterization.

## Main declarations

* `ContinuousLinearMap.IsSesqCoercive.formSolutionMap`,
  `ContinuousLinearMap.IsSesqCoercive.apply_formSolutionMap`,
  `ContinuousLinearMap.IsSesqCoercive.eq_formSolutionMap`,
  `ContinuousLinearMap.IsSesqCoercive.norm_formSolutionMap_apply_le`,
  `ContinuousLinearMap.IsSesqCoercive.formPerturbationOperator_eq_comp`: Lax--Milgram solution map
  `h ↦ u` solving `B u v = ⟪h, J v⟫_𝕜`.
* `ContinuousLinearMap.IsSesqCoercive.formSolutionOperator`,
  `ContinuousLinearMap.IsSesqCoercive.formSolutionMap_toComplL_apply`,
  `ContinuousLinearMap.IsSesqCoercive.formSolutionOperator_toComplL_apply`,
  `ContinuousLinearMap.IsSesqCoercive.norm_formSolutionOperator_toComplL`,
  `ContinuousLinearMap.IsSesqCoercive.isCompactOperator_formSolutionOperator`: solution operator
  `J ∘ formSolutionMap`, completion bridge, and compactness.
* `ContinuousLinearMap.IsSesqCoercive.inner_formSolutionOperator_eq_sesqAdjoint`,
  `ContinuousLinearMap.IsSesqCoercive.isSymmetric_formSolutionOperator`,
  `ContinuousLinearMap.IsSesqCoercive.adjoint_formSolutionOperator`,
  `ContinuousLinearMap.IsSesqCoercive.isSelfAdjoint_formSolutionOperator`,
  `ContinuousLinearMap.IsSesqCoercive.ker_formSolutionOperator`,
  `ContinuousLinearMap.IsSesqCoercive.eigenspace_formSolutionOperator_zero_eq_bot`: adjoint
  pairing, symmetry, self-adjointness, and kernel / zero-eigenspace characterizations.
-/

public section

noncomputable section

open Module.End UniformSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap.IsSesqCoercive

section SolutionOperator

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- The **Lax--Milgram solution map** of a coercive sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜`
along `J : V →L[𝕜] H`, sending `h : H` to the unique `u : V` solving `B u v = ⟪h, J v⟫_𝕜`. -/
@[expose]
def formSolutionMap (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) : H →L[𝕜] V :=
  hB.solutionOfFunctional.comp (ContinuousLinearMap.toSesqForm J)

/-- Definitional unfolding of `ContinuousLinearMap.IsSesqCoercive.formSolutionMap`. -/
theorem formSolutionMap_def (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) :
    hB.formSolutionMap J = hB.solutionOfFunctional.comp (ContinuousLinearMap.toSesqForm J) := rfl

/-- Evaluation of `formSolutionMap` in terms of `solutionOfFunctional`. -/
theorem formSolutionMap_apply (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) :
    hB.formSolutionMap J h = hB.solutionOfFunctional (ContinuousLinearMap.toSesqForm J h) := rfl

/-- Defining variational equation of `formSolutionMap`:
`B (hB.formSolutionMap J h) v = ⟪h, J v⟫_𝕜`. -/
@[simp, grind =]
theorem apply_formSolutionMap (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) (v : V) :
    B (hB.formSolutionMap J h) v = ⟪h, J v⟫_𝕜 := by
  simp only [formSolutionMap_apply, apply_solutionOfFunctional_eq,
    ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Uniqueness characterization of `formSolutionMap`. -/
theorem eq_formSolutionMap (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {h : H} {u : V}
    (hu : ∀ v : V, B u v = ⟪h, J v⟫_𝕜) : u = hB.formSolutionMap J h := by
  rw [formSolutionMap_apply]
  apply hB.eq_solutionOfFunctional
  simpa only [ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply] using hu

/-- Quantitative norm bound for `formSolutionMap` under coercivity constant `0 < c`. -/
theorem norm_formSolutionMap_apply_le (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w : V, c * ‖w‖ ^ 2 ≤ RCLike.re (B w w)) (h : H) :
    ‖hB.formSolutionMap J h‖ ≤ ‖J‖ * ‖h‖ / c := by
  rw [formSolutionMap_apply]
  refine (hB.norm_solutionOfFunctional_apply_le hc hcoer _).trans ?_
  refine div_le_div_of_nonneg_right ?_ hc.le
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg J) (norm_nonneg h)) fun v ↦ ?_
  rw [ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  calc ‖⟪h, J v⟫_𝕜‖ ≤ ‖h‖ * ‖J v‖ := norm_inner_le_norm h (J v)
    _ ≤ ‖h‖ * (‖J‖ * ‖v‖) := mul_le_mul_of_nonneg_left (J.le_opNorm v) (norm_nonneg h)
    _ = ‖J‖ * ‖h‖ * ‖v‖ := by ring

/-- The form perturbation operator on `V` is `formSolutionMap` precomposed with `J`. -/
theorem formPerturbationOperator_eq_comp (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) :
    hB.formPerturbationOperator J = (hB.formSolutionMap J).comp J := by
  ext u
  rw [ContinuousLinearMap.comp_apply]
  exact hB.eq_formSolutionMap J fun v ↦ hB.apply_formPerturbationOperator J u v

/-- The **solution operator** of a coercive sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` along
`J : V →L[𝕜] H`, defined by `h ↦ J (hB.formSolutionMap J h)`. -/
@[expose]
def formSolutionOperator (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) : H →L[𝕜] H :=
  J.comp (hB.formSolutionMap J)

/-- Definitional unfolding of `ContinuousLinearMap.IsSesqCoercive.formSolutionOperator`. -/
theorem formSolutionOperator_def (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) :
    hB.formSolutionOperator J = J.comp (hB.formSolutionMap J) := rfl

/-- Evaluation of the solution operator as `J (hB.formSolutionMap J h)`. -/
@[simp, grind =]
theorem formSolutionOperator_apply (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) :
    hB.formSolutionOperator J h = J (hB.formSolutionMap J h) := rfl

/-- Passing the target to its completion preserves the solution map on embedded vectors. -/
@[simp]
theorem formSolutionMap_toComplL_apply (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) :
    hB.formSolutionMap ((Completion.toComplL : H →L[𝕜] Completion H).comp J) (h : Completion H) =
      hB.formSolutionMap J h := by
  apply (hB.eq_formSolutionMap ((Completion.toComplL : H →L[𝕜] Completion H).comp J) ?_).symm
  intro v
  simp only [apply_formSolutionMap, ContinuousLinearMap.comp_apply, Completion.coe_toComplL,
    Completion.inner_coe]

/-- The solution operator on the completion agrees with the original operator on embedded
vectors. -/
@[simp high]
theorem formSolutionOperator_toComplL_apply (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) :
    hB.formSolutionOperator ((Completion.toComplL : H →L[𝕜] Completion H).comp J)
        (h : Completion H) =
      (hB.formSolutionOperator J h : Completion H) := by
  simp only [formSolutionOperator_apply, formSolutionMap_toComplL_apply,
    ContinuousLinearMap.comp_apply, Completion.coe_toComplL]

/-- Passing the target to its completion preserves the operator norm of the solution operator. -/
@[simp]
theorem norm_formSolutionOperator_toComplL (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) :
    ‖hB.formSolutionOperator ((Completion.toComplL : H →L[𝕜] Completion H).comp J)‖ =
      ‖hB.formSolutionOperator J‖ := by
  let S := hB.formSolutionOperator J
  let S' := hB.formSolutionOperator ((Completion.toComplL : H →L[𝕜] Completion H).comp J)
  have hS' : ∀ h : H, S' (h : Completion H) = (S h : Completion H) :=
    hB.formSolutionOperator_toComplL_apply J
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound S' (norm_nonneg S) fun x ↦ ?_
    refine Completion.induction_on x ?_ ?_
    · exact isClosed_le S'.continuous.norm (continuous_const.mul continuous_norm)
    · intro h
      rw [hS', Completion.norm_coe, Completion.norm_coe]
      exact S.le_opNorm h
  · refine opNorm_le_bound S (norm_nonneg S') fun h ↦ ?_
    calc ‖S h‖ = ‖(S h : Completion H)‖ := by rw [Completion.norm_coe]
      _ = ‖S' (h : Completion H)‖ := by rw [hS']
      _ ≤ ‖S'‖ * ‖(h : Completion H)‖ := S'.le_opNorm _
      _ = ‖S'‖ * ‖h‖ := by rw [Completion.norm_coe]

/-- The solution operator is compact whenever `J` is compact. -/
theorem isCompactOperator_formSolutionOperator (hB : B.IsSesqCoercive) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) : IsCompactOperator (hB.formSolutionOperator J) := by
  rw [formSolutionOperator_def]
  exact hJ.comp_clm (hB.formSolutionMap J)

/-- **Adjoint pairing without Hermitianness**: for any coercive sesquilinear form `B`, the
solution operator of `B` pairs adjointly with the solution operator of `B.sesqAdjoint`. -/
theorem inner_formSolutionOperator_eq_sesqAdjoint (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    (x y : H) :
    ⟪hB.formSolutionOperator J x, y⟫_𝕜 =
      ⟪x, hB.sesqAdjoint.formSolutionOperator J y⟫_𝕜 := by
  simp only [formSolutionOperator_apply]
  calc ⟪J (hB.formSolutionMap J x), y⟫_𝕜
      = starRingEnd 𝕜 ⟪y, J (hB.formSolutionMap J x)⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = starRingEnd 𝕜 (B.sesqAdjoint (hB.sesqAdjoint.formSolutionMap J y)
          (hB.formSolutionMap J x)) := by
        rw [hB.sesqAdjoint.apply_formSolutionMap J y (hB.formSolutionMap J x)]
    _ = B (hB.formSolutionMap J x) (hB.sesqAdjoint.formSolutionMap J y) := by
        rw [ContinuousLinearMap.sesqAdjoint_apply, starRingEnd_self_apply]
    _ = ⟪x, J (hB.sesqAdjoint.formSolutionMap J y)⟫_𝕜 :=
        hB.apply_formSolutionMap J x (hB.sesqAdjoint.formSolutionMap J y)

/-- When `B` is Hermitian (`∀ u v, B u v = starRingEnd 𝕜 (B v u)`), the solution operator is
symmetric (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_formSolutionOperator (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) :
    LinearMap.IsSymmetric (hB.formSolutionOperator J : H →ₗ[𝕜] H) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, formSolutionOperator_apply]
  calc ⟪J (hB.formSolutionMap J x), y⟫_𝕜
      = starRingEnd 𝕜 ⟪y, J (hB.formSolutionMap J x)⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = starRingEnd 𝕜 (B (hB.formSolutionMap J y) (hB.formSolutionMap J x)) := by
        rw [hB.apply_formSolutionMap J y]
    _ = B (hB.formSolutionMap J x) (hB.formSolutionMap J y) := (hsymm _ _).symm
    _ = ⟪x, J (hB.formSolutionMap J y)⟫_𝕜 := hB.apply_formSolutionMap J x _

/-- The quadratic form of the solution operator is the diagonal energy of the solution. -/
theorem inner_formSolutionOperator_self (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) :
    ⟪h, hB.formSolutionOperator J h⟫_𝕜 =
      B (hB.formSolutionMap J h) (hB.formSolutionMap J h) :=
  (hB.apply_formSolutionMap J h _).symm

/-- Even without Hermitian symmetry, the solution operator has nonnegative real quadratic part. -/
theorem re_inner_formSolutionOperator_self_nonneg (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    (h : H) : 0 ≤ RCLike.re ⟪h, hB.formSolutionOperator J h⟫_𝕜 := by
  rw [inner_formSolutionOperator_self]
  exact hB.re_apply_self_nonneg _

/-- When `B` is Hermitian, the quadratic form of the solution operator is real-valued. -/
theorem im_inner_formSolutionOperator_self_eq_zero (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) (h : H) :
    RCLike.im ⟪h, hB.formSolutionOperator J h⟫_𝕜 = 0 := by
  rw [inner_formSolutionOperator_self]
  exact RCLike.conj_eq_iff_im.mp (hsymm _ _).symm

/-- The solution operator kills precisely the vectors orthogonal to the range of `J`. -/
theorem formSolutionOperator_apply_eq_zero_iff (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (h : H) :
    hB.formSolutionOperator J h = 0 ↔ ∀ v : V, ⟪h, J v⟫_𝕜 = 0 := by
  constructor
  · intro hzero v
    have hself : B (hB.formSolutionMap J h) (hB.formSolutionMap J h) = 0 := by
      rw [apply_formSolutionMap, ← formSolutionOperator_apply, hzero, inner_zero_right]
    have hzero' : hB.formSolutionMap J h = 0 := by
      by_contra hne
      have hpos := hB.re_apply_self_pos hne
      rw [hself, map_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [← hB.apply_formSolutionMap J h v, hzero', map_zero, zero_apply]
  · intro horth
    have hsol : (0 : V) = hB.formSolutionMap J h :=
      hB.eq_formSolutionMap J fun v ↦ by rw [horth v, map_zero, zero_apply]
    rw [formSolutionOperator_apply, ← hsol, map_zero]

end SolutionOperator

section AdjointAndKernel

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- When `H` is complete, `(hB.formSolutionOperator J).adjoint` is the solution operator of the
Hermitian adjoint form `B.sesqAdjoint`. -/
theorem adjoint_formSolutionOperator [CompleteSpace H] (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) :
    ContinuousLinearMap.adjoint (hB.formSolutionOperator J) =
      hB.sesqAdjoint.formSolutionOperator J := by
  ext y
  refine ext_inner_left 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hB.inner_formSolutionOperator_eq_sesqAdjoint J x y

/-- When `H` is complete and `B` is Hermitian, the solution operator is self-adjoint. -/
theorem isSelfAdjoint_formSolutionOperator [CompleteSpace H] (hB : B.IsSesqCoercive)
    (J : V →L[𝕜] H) (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) :
    IsSelfAdjoint (hB.formSolutionOperator J) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr
    (hB.isSymmetric_formSolutionOperator J hsymm)

/-- The solution operator is nonzero whenever `J ≠ 0`. -/
theorem formSolutionOperator_ne_zero (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} (hJ : J ≠ 0) :
    hB.formSolutionOperator J ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : V, J w ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp hJ
  intro hzero
  have hJw : hB.formSolutionOperator J (J w) = 0 := by rw [hzero, zero_apply]
  exact hw (inner_self_eq_zero.mp ((hB.formSolutionOperator_apply_eq_zero_iff J (J w)).mp hJw w))

/-- **The kernel of the solution operator** equals the orthogonal complement of the range of
`J`. -/
theorem ker_formSolutionOperator (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) :
    LinearMap.ker (hB.formSolutionOperator J : H →ₗ[𝕜] H) =
      (LinearMap.range (J : V →ₗ[𝕜] H))ᗮ := by
  ext h
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hB.formSolutionOperator_apply_eq_zero_iff J h, Submodule.mem_orthogonal]
  constructor
  · rintro hh - ⟨v, rfl⟩
    change ⟪J v, h⟫_𝕜 = 0
    rw [← inner_conj_symm, hh v, map_zero]
  · intro hh v
    have hv := hh (J v) ⟨v, rfl⟩
    rw [← inner_conj_symm, hv, map_zero]

/-- When `J` has dense range, `0` is not an eigenvalue of the solution operator. -/
theorem eigenspace_formSolutionOperator_zero_eq_bot (hB : B.IsSesqCoercive) {J : V →L[𝕜] H}
    (hJ : DenseRange J) :
    eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) 0 = ⊥ := by
  rw [eigenspace_zero]
  refine le_antisymm (fun h hh ↦ ?_) bot_le
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hB.formSolutionOperator_apply_eq_zero_iff J h] at hh
  exact (Submodule.mem_bot 𝕜).mpr (hJ.eq_zero_of_inner_left 𝕜 hh)

end AdjointAndKernel

end ContinuousLinearMap.IsSesqCoercive
