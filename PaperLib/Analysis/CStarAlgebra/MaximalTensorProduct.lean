/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.AlgebraicTensorProduct
public import PaperLib.Analysis.CStarAlgebra.MinimalTensorProduct
public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Analysis.CStarAlgebra.Classes

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Maximal unital $C^*$-tensor product

Given two unital complex $C^*$-algebras `A : Type u` and `B : Type v`, this module builds on
`CStarAlgebra.AlgTensorProduct` and `CStarAlgebra.MinTensorProduct` to construct:

1. The maximal $C^*$-seminorm `CStarAlgebra.maxCStarSeminorm` on `AlgTensorProduct A B`, defined as
   the supremum of operator norms over all commuting unital $\ast$-representations on complex
   Hilbert spaces in `Type (max u v)` (which bounds representations in all universes via cyclic
   GNS subrepresentations).
2. The maximal $C^*$-tensor product `CStarAlgebra.MaxTensorProduct A B : Type (max u v)` obtained by
   Hausdorff completion, together with its cross-norm property, isometric factor inclusions,
   universal property `lift`, canonical surjection `toMin` onto `MinTensorProduct A B`, and scalar
   intersection `inl_range_inf_inr_range`.

All constructions and proofs use only standard Lean axioms.

## Main declarations

* `CStarAlgebra.maxCStarSeminorm`: maximal $C^*$-seminorm on `AlgTensorProduct A B`.
* `CStarAlgebra.MaxTensorProduct`: maximal $C^*$-tensor product with `CStarAlgebra`,
  `PartialOrder`, and `StarOrderedRing` instances.
* `CStarAlgebra.MaxTensorProduct.lift`: universal property for commuting unital
  $\ast$-homomorphisms into any unital $C^*$-algebra `C : Type*`.
* `CStarAlgebra.MaxTensorProduct.toMin`: canonical surjective $\ast$-homomorphism from
  `MaxTensorProduct A B` onto `MinTensorProduct A B`.
-/

public section

open scoped TensorProduct InnerProductSpace
open UniformSpace

namespace CStarAlgebra

universe u v

private theorem starAlgHom_continuous {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    (φ : C →⋆ₐ[ℂ] D) : Continuous φ := by
  have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le φ (x - y)
  exact hlip.continuous

private theorem commute_minLeftRep_minRightRep {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (a : A) (b : B) :
    Commute (minLeftRep A B a) (minRightRep A B b) := by
  change minLeftRep A B a * minRightRep A B b = minRightRep A B b * minLeftRep A B a
  simp only [minLeftRep_apply, minRightRep_apply, ← HilbertTensor.mapL_mul]
  change HilbertTensor.mapL (spectralRep A a * 1) (1 * spectralRep B b) =
    HilbertTensor.mapL (1 * spectralRep A a) (spectralRep B b * 1)
  rw [mul_one, one_mul, one_mul, mul_one]

private theorem minAlgRep_eq_lift {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] :
    minAlgRep A B =
      AlgTensorProduct.lift (minLeftRep A B) (minRightRep A B) commute_minLeftRep_minRightRep := by
  rw [minAlgRep_def]

/-! ### Maximal $C^*$-seminorm and maximal $C^*$-tensor product -/

section MaxSeminorm

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

/-- The set of operator norms of `x : AlgTensorProduct A B` over all pairs of commuting unital
$\ast$-representations on complex Hilbert spaces in `Type (max u v)`. -/
private def maxRepNormSet (x : AlgTensorProduct A B) : Set ℝ :=
  { r : ℝ | ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)),
    r = ‖AlgTensorProduct.lift πA πB hcomm x‖ }

/-- The **maximal $C^*$-seminorm** on `AlgTensorProduct A B`, defined as the supremum of operator
norms over all commuting unital $\ast$-representations on complex Hilbert spaces in
`Type (max u v)`. -/
noncomputable def maxCStarSeminorm (x : AlgTensorProduct A B) : ℝ :=
  sSup { r : ℝ | ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)),
    r = ‖AlgTensorProduct.lift πA πB hcomm x‖ }

/-- Definitional formula for `maxCStarSeminorm`. -/
theorem maxCStarSeminorm_def (x : AlgTensorProduct A B) :
    maxCStarSeminorm x =
      sSup { r : ℝ | ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
        (hcomm : ∀ a b, Commute (πA a) (πB b)),
        r = ‖AlgTensorProduct.lift πA πB hcomm x‖ } := by rfl

private theorem maxRepNormSet_nonempty (x : AlgTensorProduct A B) :
    (maxRepNormSet x).Nonempty :=
  ⟨‖AlgTensorProduct.lift (minLeftRep A B) (minRightRep A B) commute_minLeftRep_minRightRep x‖,
    minHilbertSpace A B, inferInstance, inferInstance, inferInstance,
    minLeftRep A B, minRightRep A B, commute_minLeftRep_minRightRep, rfl⟩

private theorem maxRepNormSet_bddAbove (x : AlgTensorProduct A B) :
    BddAbove (maxRepNormSet x) := by
  induction x using AlgTensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    rintro _ ⟨H, _, _, _, πA, πB, hcomm, rfl⟩
    simp
  | tmul a b =>
    refine ⟨‖a‖ * ‖b‖, ?_⟩
    rintro _ ⟨H, _, _, _, πA, πB, hcomm, rfl⟩
    rw [AlgTensorProduct.lift_tmul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le πA a)
        (NonUnitalStarAlgHom.norm_apply_le πB b) (norm_nonneg _) (norm_nonneg _))
  | add x y hx hy =>
    obtain ⟨Mx, hMx⟩ := hx
    obtain ⟨My, hMy⟩ := hy
    refine ⟨Mx + My, ?_⟩
    rintro _ ⟨H, _, _, _, πA, πB, hcomm, rfl⟩
    rw [map_add]
    exact (norm_add_le _ _).trans <| add_le_add
      (hMx ⟨H, _, _, _, πA, πB, hcomm, rfl⟩)
      (hMy ⟨H, _, _, _, πA, πB, hcomm, rfl⟩)

private theorem norm_lift_le_maxCStarSeminorm_same {H : Type (max u v)}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)) (x : AlgTensorProduct A B) :
    ‖AlgTensorProduct.lift πA πB hcomm x‖ ≤ maxCStarSeminorm x :=
  le_csSup (maxRepNormSet_bddAbove x) ⟨H, inferInstance, inferInstance, inferInstance,
    πA, πB, hcomm, rfl⟩

section CyclicReduction

@[instance_reducible]
private noncomputable def cyclicCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)) (ξ : H) :
    PreInnerProductSpace.Core ℂ (AlgTensorProduct A B) where
  inner u v := ⟪AlgTensorProduct.lift πA πB hcomm u ξ,
    AlgTensorProduct.lift πA πB hcomm v ξ⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg u := by
    rw [inner_self_eq_norm_sq]
    exact sq_nonneg _
  add_left u₁ u₂ v := by
    rw [map_add, add_apply, inner_add_left]
  smul_left u v c := by
    rw [map_smul, smul_apply, inner_smul_left]

private theorem cyclicCore_norm_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)) (ξ : H) (u : AlgTensorProduct A B) :
    let _ : SeminormedAddCommGroup (AlgTensorProduct A B) :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (c := cyclicCore πA πB hcomm ξ)
    let _ : InnerProductSpace ℂ (AlgTensorProduct A B) :=
      InnerProductSpace.ofCore (cyclicCore πA πB hcomm ξ)
    ‖u‖ = ‖AlgTensorProduct.lift πA πB hcomm u ξ‖ := by
  let _ : SeminormedAddCommGroup (AlgTensorProduct A B) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := cyclicCore πA πB hcomm ξ)
  let _ : InnerProductSpace ℂ (AlgTensorProduct A B) :=
    InnerProductSpace.ofCore (cyclicCore πA πB hcomm ξ)
  have hsq : ‖u‖ ^ 2 = ‖AlgTensorProduct.lift πA πB hcomm u ξ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (x := u)]
    change RCLike.re ⟪AlgTensorProduct.lift πA πB hcomm u ξ,
      AlgTensorProduct.lift πA πB hcomm u ξ⟫_ℂ = _
    rw [inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u, norm_nonneg (AlgTensorProduct.lift πA πB hcomm u ξ)]

private noncomputable def cyclicMkHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)) (ξ : H)
    (R : Type*) [SeminormedRing R] [StarRing R] [Algebra ℂ R]
    (φ : R →⋆ₐ[ℂ] AlgTensorProduct A B)
    (hnorm : ∀ r : R, ‖AlgTensorProduct.lift πA πB hcomm (φ r)‖ ≤ ‖r‖) :
    let _ : SeminormedAddCommGroup (AlgTensorProduct A B) :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (c := cyclicCore πA πB hcomm ξ)
    let _ : InnerProductSpace ℂ (AlgTensorProduct A B) :=
      InnerProductSpace.ofCore (cyclicCore πA πB hcomm ξ)
    R →⋆ₐ[ℂ] (UniformSpace.Completion (AlgTensorProduct A B) →L[ℂ]
      UniformSpace.Completion (AlgTensorProduct A B)) :=
  let _ : SeminormedAddCommGroup (AlgTensorProduct A B) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := cyclicCore πA πB hcomm ξ)
  let _ : InnerProductSpace ℂ (AlgTensorProduct A B) :=
    InnerProductSpace.ofCore (cyclicCore πA πB hcomm ξ)
  let K : Type (max u v) := UniformSpace.Completion (AlgTensorProduct A B)
  let mulR : R → (AlgTensorProduct A B →L[ℂ] AlgTensorProduct A B) := fun r ↦
    ({ toFun := fun u ↦ φ r * u
       map_add' := fun u v ↦ mul_add (φ r) u v
       map_smul' := fun c u ↦ mul_smul_comm c (φ r) u } :
      AlgTensorProduct A B →ₗ[ℂ] AlgTensorProduct A B).mkContinuous ‖r‖ fun u ↦ by
        rw [cyclicCore_norm_eq πA πB hcomm ξ, cyclicCore_norm_eq πA πB hcomm ξ]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_mul, mul_apply_eq_comp]
        exact ((AlgTensorProduct.lift πA πB hcomm (φ r)).le_opNorm _).trans <|
          mul_le_mul_of_nonneg_right (hnorm r) (norm_nonneg _)
  { toFun := fun r ↦ (mulR r).completion
    map_one' := by
      ext w
      refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
        fun u ↦ ?_
      rw [ContinuousLinearMap.completion_apply_coe, one_apply_eq_self]
      exact congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) <|
        by change φ 1 * u = u; rw [map_one, one_mul]
    map_mul' := fun r₁ r₂ ↦ by
      ext w
      refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
        fun u ↦ ?_
      change (mulR (r₁ * r₂)).completion (u : K) =
        (mulR r₁).completion ((mulR r₂).completion (u : K))
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearMap.completion_apply_coe]
      exact congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) <|
        by change φ (r₁ * r₂) * u = φ r₁ * (φ r₂ * u); rw [map_mul, mul_assoc]
    map_zero' := by
      ext w
      refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
        fun u ↦ ?_
      rw [ContinuousLinearMap.completion_apply_coe, zero_apply,
        ← UniformSpace.Completion.coe_zero]
      exact congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) <|
        by change φ 0 * u = 0; rw [map_zero, zero_mul]
    map_add' := fun r₁ r₂ ↦ by
      ext w
      refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
        fun u ↦ ?_
      rw [add_apply, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ← UniformSpace.Completion.coe_add]
      exact congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) <|
        by change φ (r₁ + r₂) * u = φ r₁ * u + φ r₂ * u; rw [map_add, add_mul]
    commutes' := fun c ↦ by
      ext w
      refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
        fun u ↦ ?_
      change (mulR (algebraMap ℂ R c)).completion (u : K) = c • (u : K)
      rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_smul]
      exact congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) <|
        by change φ (algebraMap ℂ R c) * u = c • u; rw [AlgHomClass.commutes, Algebra.smul_def]
    map_star' := fun r ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w₁ w₂ ↦ ?_
      induction w₁, w₂ using UniformSpace.Completion.induction_on₂ with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih u₁ u₂ =>
        simp only [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe]
        change ⟪AlgTensorProduct.lift πA πB hcomm (φ (star r) * u₁) ξ,
            AlgTensorProduct.lift πA πB hcomm u₂ ξ⟫_ℂ =
          ⟪AlgTensorProduct.lift πA πB hcomm u₁ ξ,
            AlgTensorProduct.lift πA πB hcomm (φ r * u₂) ξ⟫_ℂ
        rw [map_mul, map_mul, map_star, map_star, mul_apply_eq_comp,
          mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left] }

private theorem norm_lift_le_maxCStarSeminorm_cyclic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)) (x : AlgTensorProduct A B) (ξ : H) :
    ‖AlgTensorProduct.lift πA πB hcomm x ξ‖ ≤ maxCStarSeminorm x * ‖ξ‖ := by
  let _ : SeminormedAddCommGroup (AlgTensorProduct A B) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := cyclicCore πA πB hcomm ξ)
  let _ : InnerProductSpace ℂ (AlgTensorProduct A B) :=
    InnerProductSpace.ofCore (cyclicCore πA πB hcomm ξ)
  let K : Type (max u v) := UniformSpace.Completion (AlgTensorProduct A B)
  let repA : A →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    cyclicMkHom πA πB hcomm ξ A AlgTensorProduct.inl fun a ↦ by
      rw [AlgTensorProduct.lift_inl]; exact NonUnitalStarAlgHom.norm_apply_le πA a
  let repB : B →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    cyclicMkHom πA πB hcomm ξ B AlgTensorProduct.inr fun b ↦ by
      rw [AlgTensorProduct.lift_inr]; exact NonUnitalStarAlgHom.norm_apply_le πB b
  have hcomm' : ∀ a b, Commute (repA a) (repB b) := by
    intro a b
    ext w
    refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun u ↦ ?_
    change (repA a) ((repB b) (u : K)) = (repB b) ((repA a) (u : K))
    dsimp [repA, repB, cyclicMkHom]
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
    refine congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) ?_
    change AlgTensorProduct.inl a * (AlgTensorProduct.inr b * u) =
      AlgTensorProduct.inr b * (AlgTensorProduct.inl a * u)
    rw [← mul_assoc, (AlgTensorProduct.commute_inl_inr a b).eq, mul_assoc]
  have heval : ∀ y : AlgTensorProduct A B,
      AlgTensorProduct.lift repA repB hcomm' y ((1 : AlgTensorProduct A B) : K) = (y : K) := by
    intro y
    induction y using AlgTensorProduct.induction_on with
    | zero =>
      rw [map_zero, zero_apply, ← UniformSpace.Completion.coe_zero]
    | tmul a b =>
      rw [AlgTensorProduct.lift_tmul]
      change (repA a) ((repB b) ((1 : AlgTensorProduct A B) : K)) =
        ((AlgTensorProduct.tmul a b) : K)
      dsimp [repA, repB, cyclicMkHom]
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
      refine congrArg (UniformSpace.Completion.coe' : AlgTensorProduct A B → K) ?_
      change AlgTensorProduct.inl a * (AlgTensorProduct.inr b * 1) = AlgTensorProduct.tmul a b
      rw [mul_one, AlgTensorProduct.inl_mul_inr_eq_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, add_apply, hy₁, hy₂, ← UniformSpace.Completion.coe_add]
  calc ‖AlgTensorProduct.lift πA πB hcomm x ξ‖
      = ‖x‖ := (cyclicCore_norm_eq πA πB hcomm ξ x).symm
    _ = ‖(x : K)‖ := (UniformSpace.Completion.norm_coe _).symm
    _ = ‖AlgTensorProduct.lift repA repB hcomm' x ((1 : AlgTensorProduct A B) : K)‖ :=
        by rw [heval x]
    _ ≤ ‖AlgTensorProduct.lift repA repB hcomm' x‖ *
          ‖((1 : AlgTensorProduct A B) : K)‖ :=
        (AlgTensorProduct.lift repA repB hcomm' x).le_opNorm _
    _ ≤ maxCStarSeminorm x * ‖((1 : AlgTensorProduct A B) : K)‖ :=
        mul_le_mul_of_nonneg_right (norm_lift_le_maxCStarSeminorm_same repA repB hcomm' x)
          (norm_nonneg _)
    _ = maxCStarSeminorm x * ‖ξ‖ := by
        rw [UniformSpace.Completion.norm_coe, cyclicCore_norm_eq πA πB hcomm ξ,
          map_one, one_apply_eq_self]

end CyclicReduction

/-- Every commuting unital Hilbert-space representation (in any universe) is bounded by
`maxCStarSeminorm`. -/
theorem norm_lift_le_maxCStarSeminorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcomm : ∀ a b, Commute (πA a) (πB b)) (x : AlgTensorProduct A B) :
    ‖AlgTensorProduct.lift πA πB hcomm x‖ ≤ maxCStarSeminorm x := by
  have hnonneg : 0 ≤ maxCStarSeminorm x := by
    have hmin :
        ‖AlgTensorProduct.lift (minLeftRep A B) (minRightRep A B)
          commute_minLeftRep_minRightRep x‖ ≤ maxCStarSeminorm x :=
      norm_lift_le_maxCStarSeminorm_same (minLeftRep A B) (minRightRep A B)
        commute_minLeftRep_minRightRep x
    exact (norm_nonneg _).trans hmin
  exact ContinuousLinearMap.opNorm_le_bound _ hnonneg fun ξ ↦
    norm_lift_le_maxCStarSeminorm_cyclic πA πB hcomm x ξ

/-- Upper-bound characterization of `maxCStarSeminorm`. -/
theorem maxCStarSeminorm_le_iff {x : AlgTensorProduct A B} {M : ℝ} :
    maxCStarSeminorm x ≤ M ↔
      ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (πA : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (πB : B →⋆ₐ[ℂ] (H →L[ℂ] H))
        (hcomm : ∀ a b, Commute (πA a) (πB b)),
        ‖AlgTensorProduct.lift πA πB hcomm x‖ ≤ M := by
  constructor
  · intro h H _ _ _ πA πB hcomm
    exact (norm_lift_le_maxCStarSeminorm πA πB hcomm x).trans h
  · intro h
    refine csSup_le (maxRepNormSet_nonempty x) ?_
    rintro _ ⟨H, _, _, _, πA, πB, hcomm, rfl⟩
    exact h H πA πB hcomm

/-- The minimal $C^*$-norm is dominated by `maxCStarSeminorm`. -/
theorem norm_toAlg_le_maxCStarSeminorm (x : AlgTensorProduct A B) :
    ‖MinTensorProduct.toAlg x‖ ≤ maxCStarSeminorm x := by
  rw [← MinTensorProduct.norm_toOperator, MinTensorProduct.toOperator_toAlg, minAlgRep_eq_lift]
  exact norm_lift_le_maxCStarSeminorm (minLeftRep A B) (minRightRep A B)
    commute_minLeftRep_minRightRep x

/-- `maxCStarSeminorm` is nonnegative. -/
theorem maxCStarSeminorm_nonneg (x : AlgTensorProduct A B) : 0 ≤ maxCStarSeminorm x :=
  (norm_nonneg _).trans (norm_toAlg_le_maxCStarSeminorm x)

/-- `maxCStarSeminorm 0 = 0`. -/
@[simp] theorem maxCStarSeminorm_zero : maxCStarSeminorm (0 : AlgTensorProduct A B) = 0 := by
  apply le_antisymm _ (maxCStarSeminorm_nonneg 0)
  rw [maxCStarSeminorm_le_iff]
  intro H _ _ _ πA πB hcomm
  simp

/-- Triangle inequality for `maxCStarSeminorm`. -/
theorem maxCStarSeminorm_add_le (x y : AlgTensorProduct A B) :
    maxCStarSeminorm (x + y) ≤ maxCStarSeminorm x + maxCStarSeminorm y := by
  rw [maxCStarSeminorm_le_iff]
  intro H _ _ _ πA πB hcomm
  rw [map_add]
  exact (norm_add_le _ _).trans <| add_le_add
    (norm_lift_le_maxCStarSeminorm πA πB hcomm x)
    (norm_lift_le_maxCStarSeminorm πA πB hcomm y)

/-- Negation invariance of `maxCStarSeminorm`. -/
@[simp] theorem maxCStarSeminorm_neg (x : AlgTensorProduct A B) :
    maxCStarSeminorm (-x) = maxCStarSeminorm x := by
  apply le_antisymm <;> rw [maxCStarSeminorm_le_iff] <;> intro H _ _ _ πA πB hcomm
  · rw [map_neg, norm_neg]
    exact norm_lift_le_maxCStarSeminorm πA πB hcomm x
  · have h := norm_lift_le_maxCStarSeminorm πA πB hcomm (-x)
    rwa [map_neg, norm_neg] at h

/-- Homogeneity of `maxCStarSeminorm` under complex scalar multiplication. -/
@[simp] theorem maxCStarSeminorm_smul (c : ℂ) (x : AlgTensorProduct A B) :
    maxCStarSeminorm (c • x) = ‖c‖ * maxCStarSeminorm x := by
  by_cases hc : c = 0
  · simp [hc]
  · apply le_antisymm
    · rw [maxCStarSeminorm_le_iff]
      intro H _ _ _ πA πB hcomm
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_lift_le_maxCStarSeminorm πA πB hcomm x)
        (norm_nonneg c)
    · have hle : maxCStarSeminorm x ≤ ‖c⁻¹‖ * maxCStarSeminorm (c • x) := by
        rw [maxCStarSeminorm_le_iff]
        intro H _ _ _ πA πB hcomm
        have h := norm_lift_le_maxCStarSeminorm πA πB hcomm (c • x)
        rw [map_smul, norm_smul] at h
        calc ‖AlgTensorProduct.lift πA πB hcomm x‖
            = ‖c⁻¹‖ * (‖c‖ * ‖AlgTensorProduct.lift πA πB hcomm x‖) := by
              rw [norm_inv, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
          _ ≤ ‖c⁻¹‖ * maxCStarSeminorm (c • x) :=
              mul_le_mul_of_nonneg_left h (norm_nonneg _)
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc ‖c‖ * maxCStarSeminorm x
          ≤ ‖c‖ * (‖c⁻¹‖ * maxCStarSeminorm (c • x)) :=
            mul_le_mul_of_nonneg_left hle hcpos.le
        _ = maxCStarSeminorm (c • x) := by
            rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

/-- Submultiplicativity of `maxCStarSeminorm`. -/
theorem maxCStarSeminorm_mul_le (x y : AlgTensorProduct A B) :
    maxCStarSeminorm (x * y) ≤ maxCStarSeminorm x * maxCStarSeminorm y := by
  rw [maxCStarSeminorm_le_iff]
  intro H _ _ _ πA πB hcomm
  rw [map_mul]
  exact (norm_mul_le _ _).trans <| mul_le_mul
    (norm_lift_le_maxCStarSeminorm πA πB hcomm x)
    (norm_lift_le_maxCStarSeminorm πA πB hcomm y)
    (norm_nonneg _) (maxCStarSeminorm_nonneg x)

/-- Involution invariance of `maxCStarSeminorm`. -/
@[simp] theorem maxCStarSeminorm_star (x : AlgTensorProduct A B) :
    maxCStarSeminorm (star x) = maxCStarSeminorm x := by
  apply le_antisymm <;> rw [maxCStarSeminorm_le_iff] <;> intro H _ _ _ πA πB hcomm
  · rw [map_star, norm_star]
    exact norm_lift_le_maxCStarSeminorm πA πB hcomm x
  · have h := norm_lift_le_maxCStarSeminorm πA πB hcomm (star x)
    rwa [map_star, norm_star] at h

/-- **The $C^*$-identity for `maxCStarSeminorm`:**
`maxCStarSeminorm (star x * x) = maxCStarSeminorm x ^ 2`. -/
theorem maxCStarSeminorm_star_mul_self (x : AlgTensorProduct A B) :
    maxCStarSeminorm (star x * x) = maxCStarSeminorm x ^ 2 := by
  apply le_antisymm
  · calc maxCStarSeminorm (star x * x)
        ≤ maxCStarSeminorm (star x) * maxCStarSeminorm x := maxCStarSeminorm_mul_le _ _
      _ = maxCStarSeminorm x ^ 2 := by rw [maxCStarSeminorm_star, sq]
  · have hsqrt : maxCStarSeminorm x ≤ Real.sqrt (maxCStarSeminorm (star x * x)) := by
      rw [maxCStarSeminorm_le_iff]
      intro H _ _ _ πA πB hcomm
      have hsq : ‖AlgTensorProduct.lift πA πB hcomm x‖ ^ 2 ≤ maxCStarSeminorm (star x * x) := by
        calc ‖AlgTensorProduct.lift πA πB hcomm x‖ ^ 2
            = ‖AlgTensorProduct.lift πA πB hcomm x‖ * ‖AlgTensorProduct.lift πA πB hcomm x‖ :=
              sq _
          _ = ‖star (AlgTensorProduct.lift πA πB hcomm x) *
                AlgTensorProduct.lift πA πB hcomm x‖ := (CStarRing.norm_star_mul_self).symm
          _ = ‖AlgTensorProduct.lift πA πB hcomm (star x * x)‖ := by rw [map_mul, map_star]
          _ ≤ maxCStarSeminorm (star x * x) :=
              norm_lift_le_maxCStarSeminorm πA πB hcomm (star x * x)
      exact Real.le_sqrt_of_sq_le hsq
    calc maxCStarSeminorm x ^ 2
        ≤ Real.sqrt (maxCStarSeminorm (star x * x)) ^ 2 :=
          pow_le_pow_left₀ (maxCStarSeminorm_nonneg x) hsqrt 2
      _ = maxCStarSeminorm (star x * x) := Real.sq_sqrt (maxCStarSeminorm_nonneg _)

/-- **Cross-norm property of `maxCStarSeminorm`:**
`maxCStarSeminorm (tmul a b) = ‖a‖ * ‖b‖`. -/
@[simp] theorem maxCStarSeminorm_tmul (a : A) (b : B) :
    maxCStarSeminorm (AlgTensorProduct.tmul a b) = ‖a‖ * ‖b‖ := by
  apply le_antisymm
  · rw [maxCStarSeminorm_le_iff]
    intro H _ _ _ πA πB hcomm
    rw [AlgTensorProduct.lift_tmul]
    exact (norm_mul_le _ _).trans <| mul_le_mul
      (NonUnitalStarAlgHom.norm_apply_le πA a)
      (NonUnitalStarAlgHom.norm_apply_le πB b)
      (norm_nonneg _) (norm_nonneg _)
  · calc ‖a‖ * ‖b‖
        = ‖MinTensorProduct.tmul a b‖ := (MinTensorProduct.norm_tmul a b).symm
      _ = ‖MinTensorProduct.toAlg (AlgTensorProduct.tmul a b)‖ := by
          rw [MinTensorProduct.toAlg_tmul]
      _ ≤ maxCStarSeminorm (AlgTensorProduct.tmul a b) := norm_toAlg_le_maxCStarSeminorm _

end MaxSeminorm

/-- The maximal $C^*$-seminorm on `AlgTensorProduct A B`, packaged as a `CStarSeminorm`. -/
noncomputable def maxCStarSeminormHom (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B] :
    CStarSeminorm (AlgTensorProduct A B) where
  toFun := maxCStarSeminorm
  map_zero' := maxCStarSeminorm_zero
  add_le' := maxCStarSeminorm_add_le
  neg' := maxCStarSeminorm_neg
  smul' := maxCStarSeminorm_smul
  mul_le' := maxCStarSeminorm_mul_le
  cstar_eq' x := by
    change maxCStarSeminorm (star x * x) = maxCStarSeminorm x * maxCStarSeminorm x
    rw [maxCStarSeminorm_star_mul_self, sq]

/-- Definitional function coercion for `maxCStarSeminormHom`. -/
theorem maxCStarSeminormHom_def (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B] :
    ⇑(maxCStarSeminormHom A B) = maxCStarSeminorm := by rfl

/-- Evaluation of `maxCStarSeminormHom` recovers `maxCStarSeminorm`. -/
@[simp] theorem maxCStarSeminormHom_apply {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (x : AlgTensorProduct A B) :
    maxCStarSeminormHom A B x = maxCStarSeminorm x := by rfl

/-- The **maximal unital $C^*$-tensor product** `A ⊗_max B` of two unital complex $C^*$-algebras
`A` and `B`, defined as the Hausdorff completion of `AlgTensorProduct A B` with respect to
`maxCStarSeminorm`. -/
@[expose] noncomputable def MaxTensorProduct (A : Type u) (B : Type v)
    [CStarAlgebra A] [CStarAlgebra B] : Type (max u v) :=
  (maxCStarSeminormHom A B).Completion

namespace MaxTensorProduct

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

noncomputable instance instCStarAlgebra : CStarAlgebra (MaxTensorProduct A B) :=
  inferInstanceAs (CStarAlgebra (maxCStarSeminormHom A B).Completion)

noncomputable instance instPartialOrder : PartialOrder (MaxTensorProduct A B) :=
  CStarAlgebra.spectralOrder (MaxTensorProduct A B)

noncomputable instance instStarOrderedRing : StarOrderedRing (MaxTensorProduct A B) :=
  CStarAlgebra.spectralOrderedRing (MaxTensorProduct A B)

/-- Canonical unital $\ast$-homomorphism from `AlgTensorProduct A B` into `MaxTensorProduct A B`.
-/
noncomputable def ofAlg : AlgTensorProduct A B →⋆ₐ[ℂ] MaxTensorProduct A B :=
  (maxCStarSeminormHom A B).toCompletionAlgHom

/-- Definitional formula for `MaxTensorProduct.ofAlg`. -/
theorem ofAlg_def :
    (ofAlg : AlgTensorProduct A B →⋆ₐ[ℂ] MaxTensorProduct A B) =
      (maxCStarSeminormHom A B).toCompletionAlgHom := by rfl

/-- Evaluation of `MaxTensorProduct.ofAlg`. -/
theorem ofAlg_apply (x : AlgTensorProduct A B) :
    ofAlg x = (maxCStarSeminormHom A B).toCompletionAlgHom x := by rfl

/-- The norm of `ofAlg x` in `MaxTensorProduct A B` equals `maxCStarSeminorm x`. -/
@[simp] theorem norm_ofAlg (x : AlgTensorProduct A B) :
    ‖ofAlg x‖ = maxCStarSeminorm x :=
  (maxCStarSeminormHom A B).norm_toCompletionAlgHom x

/-- `ofAlg` has dense range in `MaxTensorProduct A B`. -/
theorem denseRange_ofAlg : DenseRange (ofAlg (A := A) (B := B)) :=
  (maxCStarSeminormHom A B).denseRange_toCompletionAlgHom

/-- Canonical left unital $\ast$-homomorphism `A →⋆ₐ[ℂ] MaxTensorProduct A B`. -/
noncomputable def inl : A →⋆ₐ[ℂ] MaxTensorProduct A B :=
  ofAlg.comp AlgTensorProduct.inl

/-- Definitional formula for `MaxTensorProduct.inl`. -/
theorem inl_def :
    (inl : A →⋆ₐ[ℂ] MaxTensorProduct A B) = ofAlg.comp AlgTensorProduct.inl := by rfl

/-- Evaluation of `MaxTensorProduct.inl`. -/
theorem inl_apply (a : A) : inl (B := B) a = ofAlg (AlgTensorProduct.inl a) := by rfl

/-- Canonical right unital $\ast$-homomorphism `B →⋆ₐ[ℂ] MaxTensorProduct A B`. -/
noncomputable def inr : B →⋆ₐ[ℂ] MaxTensorProduct A B :=
  ofAlg.comp AlgTensorProduct.inr

/-- Definitional formula for `MaxTensorProduct.inr`. -/
theorem inr_def :
    (inr : B →⋆ₐ[ℂ] MaxTensorProduct A B) = ofAlg.comp AlgTensorProduct.inr := by rfl

/-- Evaluation of `MaxTensorProduct.inr`. -/
theorem inr_apply (b : B) : inr (A := A) b = ofAlg (AlgTensorProduct.inr b) := by rfl

/-- Elementary tensor `a ⊗ b` inside `MaxTensorProduct A B`. -/
noncomputable def tmul (a : A) (b : B) : MaxTensorProduct A B := inl a * inr b

/-- Definitional formula for `MaxTensorProduct.tmul`. -/
theorem tmul_def (a : A) (b : B) : tmul a b = inl a * inr b := by rfl

/-- `ofAlg` maps `AlgTensorProduct.inl a` to `MaxTensorProduct.inl a`. -/
@[simp] theorem ofAlg_inl (a : A) : ofAlg (AlgTensorProduct.inl (B := B) a) = inl a := by rfl

/-- `ofAlg` maps `AlgTensorProduct.inr b` to `MaxTensorProduct.inr b`. -/
@[simp] theorem ofAlg_inr (b : B) : ofAlg (AlgTensorProduct.inr (A := A) b) = inr b := by rfl

/-- `ofAlg` maps elementary tensors to elementary tensors. -/
@[simp] theorem ofAlg_tmul (a : A) (b : B) :
    ofAlg (AlgTensorProduct.tmul a b) = tmul a b := by
  rw [← AlgTensorProduct.inl_mul_inr_eq_tmul, map_mul, ofAlg_inl, ofAlg_inr, tmul_def]

/-- The left and right inclusions into `MaxTensorProduct A B` have commuting ranges. -/
theorem commute_inl_inr (a : A) (b : B) : Commute (inl a) (inr b) :=
  (AlgTensorProduct.commute_inl_inr a b).map ofAlg

/-- The complex linear span of elementary tensors is dense in `MaxTensorProduct A B`. -/
theorem dense_span_tmul :
    Dense (Submodule.span ℂ {x : MaxTensorProduct A B | ∃ a b, x = tmul a b} :
      Set (MaxTensorProduct A B)) := by
  refine (denseRange_ofAlg (A := A) (B := B)).mono ?_
  rintro _ ⟨x, rfl⟩
  induction x using AlgTensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | tmul a b =>
    rw [ofAlg_tmul]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- **Cross-norm property of the maximal $C^*$-tensor product:** `‖a ⊗ b‖_max = ‖a‖ * ‖b‖`. -/
@[simp] theorem norm_tmul (a : A) (b : B) : ‖tmul a b‖ = ‖a‖ * ‖b‖ := by
  rw [← ofAlg_tmul, norm_ofAlg, maxCStarSeminorm_tmul]

/-- When `B` is nontrivial, `MaxTensorProduct.inl` preserves norms. -/
@[simp] theorem norm_inl [Nontrivial B] (a : A) : ‖inl (B := B) a‖ = ‖a‖ := by
  have h1 : tmul a (1 : B) = inl a := by simp [tmul_def]
  rw [← h1, norm_tmul, norm_one, mul_one]

/-- When `B` is nontrivial, `MaxTensorProduct.inl` is an isometry. -/
theorem isometry_inl [Nontrivial B] : Isometry (inl (A := A) (B := B)) :=
  AddMonoidHomClass.isometry_of_norm inl (norm_inl (A := A) (B := B))

/-- When `B` is nontrivial, `MaxTensorProduct.inl` is injective. -/
theorem injective_inl [Nontrivial B] : Function.Injective (inl (A := A) (B := B)) :=
  (isometry_inl (A := A) (B := B)).injective

/-- When `A` is nontrivial, `MaxTensorProduct.inr` preserves norms. -/
@[simp] theorem norm_inr [Nontrivial A] (b : B) : ‖inr (A := A) b‖ = ‖b‖ := by
  have h1 : tmul (1 : A) b = inr b := by simp [tmul_def]
  rw [← h1, norm_tmul, norm_one, one_mul]

/-- When `A` is nontrivial, `MaxTensorProduct.inr` is an isometry. -/
theorem isometry_inr [Nontrivial A] : Isometry (inr (A := A) (B := B)) :=
  AddMonoidHomClass.isometry_of_norm inr (norm_inr (A := A) (B := B))

/-- When `A` is nontrivial, `MaxTensorProduct.inr` is injective. -/
theorem injective_inr [Nontrivial A] : Function.Injective (inr (A := A) (B := B)) :=
  (isometry_inr (A := A) (B := B)).injective

/-- Extensionality for unital $\ast$-homomorphisms from `MaxTensorProduct A B` into any unital
$C^*$-algebra `C`: two morphisms agreeing on `inl` and `inr` are equal. -/
theorem hom_ext {C : Type*} [CStarAlgebra C]
    ⦃φ ψ : MaxTensorProduct A B →⋆ₐ[ℂ] C⦄
    (hl : φ.comp inl = ψ.comp inl) (hr : φ.comp inr = ψ.comp inr) : φ = ψ := by
  have halg : φ.comp ofAlg = ψ.comp ofAlg := by
    refine AlgTensorProduct.hom_ext ?_ ?_
    · exact hl
    · exact hr
  exact DFunLike.ext' <| (denseRange_ofAlg (A := A) (B := B)).equalizer
    (starAlgHom_continuous φ) (starAlgHom_continuous ψ)
    (funext fun x ↦ congr($halg x))

/-- Every algebraic lift of commuting unital $\ast$-homomorphisms into a unital $C^*$-algebra `C`
is bounded in norm by `maxCStarSeminorm`. -/
theorem norm_algLift_le_maxCStarSeminorm {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b))
    (x : AlgTensorProduct A B) :
    ‖AlgTensorProduct.lift f g hcomm x‖ ≤ maxCStarSeminorm x := by
  obtain ⟨H, _, _, _, π, hπ⟩ := exists_unital_isometric_starAlgHom C
  have hcommπ : ∀ a b, Commute ((π.comp f) a) ((π.comp g) b) := fun a b ↦
    (hcomm a b).map π
  have heq : π.comp (AlgTensorProduct.lift f g hcomm) =
      AlgTensorProduct.lift (π.comp f) (π.comp g) hcommπ :=
    AlgTensorProduct.lift_unique _ _ hcommπ _
      (by ext a; simp) (by ext b; simp)
  have hnorm : ‖π (AlgTensorProduct.lift f g hcomm x)‖ = ‖AlgTensorProduct.lift f g hcomm x‖ :=
    hπ.norm_map_of_map_zero (map_zero π) _
  rw [← hnorm]
  change ‖(π.comp (AlgTensorProduct.lift f g hcomm)) x‖ ≤ maxCStarSeminorm x
  rw [heq]
  exact norm_lift_le_maxCStarSeminorm (π.comp f) (π.comp g) hcommπ x

/-- **Universal property of `MaxTensorProduct A B`:** any pair of commuting unital
$\ast$-homomorphisms `f : A →⋆ₐ[ℂ] C` and `g : B →⋆ₐ[ℂ] C` into a unital $C^*$-algebra `C`
lifts uniquely to a unital $\ast$-homomorphism `MaxTensorProduct A B →⋆ₐ[ℂ] C`. -/
noncomputable def lift {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    MaxTensorProduct A B →⋆ₐ[ℂ] C :=
  (maxCStarSeminormHom A B).lift (AlgTensorProduct.lift f g hcomm)
    (norm_algLift_le_maxCStarSeminorm f g hcomm)

/-- Definitional formula for `MaxTensorProduct.lift`. -/
theorem lift_def {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    lift f g hcomm =
      (maxCStarSeminormHom A B).lift (AlgTensorProduct.lift f g hcomm)
        (fun x ↦ (norm_algLift_le_maxCStarSeminorm f g hcomm x).trans_eq
          (maxCStarSeminormHom_apply x).symm) := by rfl

/-- Evaluation of `MaxTensorProduct.lift` on `ofAlg`. -/
@[simp] theorem lift_ofAlg {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b))
    (x : AlgTensorProduct A B) :
    lift f g hcomm (ofAlg x) = AlgTensorProduct.lift f g hcomm x :=
  (maxCStarSeminormHom A B).lift_toCompletionAlgHom (AlgTensorProduct.lift f g hcomm)
    (norm_algLift_le_maxCStarSeminorm f g hcomm) x

/-- Evaluation of `MaxTensorProduct.lift` on `inl`. -/
@[simp] theorem lift_inl {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) (a : A) :
    lift f g hcomm (inl a) = f a := by
  rw [← ofAlg_inl, lift_ofAlg, AlgTensorProduct.lift_inl]

/-- Evaluation of `MaxTensorProduct.lift` on `inr`. -/
@[simp] theorem lift_inr {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) (b : B) :
    lift f g hcomm (inr b) = g b := by
  rw [← ofAlg_inr, lift_ofAlg, AlgTensorProduct.lift_inr]

/-- Evaluation of `MaxTensorProduct.lift` on elementary tensors. -/
@[simp] theorem lift_tmul {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) (a : A) (b : B) :
    lift f g hcomm (tmul a b) = f a * g b := by
  rw [← ofAlg_tmul, lift_ofAlg, AlgTensorProduct.lift_tmul]

/-- Composition of `MaxTensorProduct.lift` with `inl`. -/
@[simp] theorem lift_comp_inl {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    (lift f g hcomm).comp inl = f :=
  StarAlgHom.ext fun a ↦ lift_inl f g hcomm a

/-- Composition of `MaxTensorProduct.lift` with `inr`. -/
@[simp] theorem lift_comp_inr {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b)) :
    (lift f g hcomm).comp inr = g :=
  StarAlgHom.ext fun b ↦ lift_inr f g hcomm b

/-- Uniqueness part of the universal property of `MaxTensorProduct A B`. -/
theorem lift_unique {C : Type*} [CStarAlgebra C]
    (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hcomm : ∀ a b, Commute (f a) (g b))
    (φ : MaxTensorProduct A B →⋆ₐ[ℂ] C) (hl : φ.comp inl = f) (hr : φ.comp inr = g) :
    φ = lift f g hcomm :=
  hom_ext (by rw [hl, lift_comp_inl]) (by rw [hr, lift_comp_inr])

/-- Canonical unital $\ast$-homomorphism from `MaxTensorProduct A B` onto `MinTensorProduct A B`.
-/
noncomputable def toMin : MaxTensorProduct A B →⋆ₐ[ℂ] MinTensorProduct A B :=
  lift MinTensorProduct.inl MinTensorProduct.inr MinTensorProduct.commute_inl_inr

/-- Definitional formula for `MaxTensorProduct.toMin`. -/
theorem toMin_def :
    (toMin : MaxTensorProduct A B →⋆ₐ[ℂ] MinTensorProduct A B) =
      lift MinTensorProduct.inl MinTensorProduct.inr MinTensorProduct.commute_inl_inr := by rfl

/-- `toMin` intertwines `ofAlg` and `MinTensorProduct.toAlg`. -/
@[simp] theorem toMin_ofAlg (x : AlgTensorProduct A B) :
    toMin (ofAlg x) = MinTensorProduct.toAlg x := by
  rw [toMin_def, lift_ofAlg]
  have h : AlgTensorProduct.lift (MinTensorProduct.inl (A := A) (B := B))
      (MinTensorProduct.inr (A := A) (B := B))
      (MinTensorProduct.commute_inl_inr (A := A) (B := B)) =
      MinTensorProduct.toAlg (A := A) (B := B) :=
    (AlgTensorProduct.lift_unique (MinTensorProduct.inl (A := A) (B := B))
      (MinTensorProduct.inr (A := A) (B := B))
      (MinTensorProduct.commute_inl_inr (A := A) (B := B))
      (MinTensorProduct.toAlg (A := A) (B := B))
      MinTensorProduct.inl_def.symm MinTensorProduct.inr_def.symm).symm
  exact congr($h x)

/-- `toMin` sends `MaxTensorProduct.inl` to `MinTensorProduct.inl`. -/
@[simp] theorem toMin_inl (a : A) : toMin (inl (B := B) a) = MinTensorProduct.inl a :=
  lift_inl _ _ _ a

/-- `toMin` sends `MaxTensorProduct.inr` to `MinTensorProduct.inr`. -/
@[simp] theorem toMin_inr (b : B) : toMin (inr (A := A) b) = MinTensorProduct.inr b :=
  lift_inr _ _ _ b

/-- `toMin` sends elementary tensors to elementary tensors. -/
@[simp] theorem toMin_tmul (a : A) (b : B) :
    toMin (tmul a b) = MinTensorProduct.tmul a b := by
  rw [toMin_def, lift_tmul, MinTensorProduct.tmul_def]

/-- `toMin` has dense range in `MinTensorProduct A B`. -/
theorem denseRange_toMin : DenseRange (toMin (A := A) (B := B)) := by
  refine (MinTensorProduct.denseRange_toAlg (A := A) (B := B)).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨ofAlg x, toMin_ofAlg x⟩

/-- **Surjectivity of the canonical quotient map `A ⊗_max B → A ⊗_min B`.** -/
theorem surjective_toMin : Function.Surjective (toMin (A := A) (B := B)) :=
  StarAlgHom.surjective_of_denseRange denseRange_toMin

/-- When `B` is nontrivial, the images of `inl` and `inr` in `MaxTensorProduct A B` intersect
only in scalar multiples of `1`. -/
theorem inl_range_inf_inr_range [Nontrivial B] {x : MaxTensorProduct A B}
    (hA : x ∈ (inl (A := A) (B := B)).range) (hB : x ∈ (inr (A := A) (B := B)).range) :
    ∃ c : ℂ, x = algebraMap ℂ (MaxTensorProduct A B) c := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, hba⟩
  change inr b = inl a at hba
  have hminA : toMin (inl (B := B) a) ∈ (MinTensorProduct.inl (A := A) (B := B)).range :=
    ⟨a, (toMin_inl a).symm⟩
  have hminB : toMin (inl (B := B) a) ∈ (MinTensorProduct.inr (A := A) (B := B)).range :=
    ⟨b, by
      change MinTensorProduct.inr b = toMin (inl (B := B) a)
      rw [← toMin_inr, hba]⟩
  obtain ⟨c, hc⟩ := MinTensorProduct.inl_range_inf_inr_range hminA hminB
  rw [toMin_inl, ← AlgHomClass.commutes MinTensorProduct.inl c] at hc
  have ha : a = algebraMap ℂ A c := MinTensorProduct.injective_inl hc
  refine ⟨c, ?_⟩
  change inl a = algebraMap ℂ (MaxTensorProduct A B) c
  rw [ha, AlgHomClass.commutes]

end MaxTensorProduct

end CStarAlgebra
