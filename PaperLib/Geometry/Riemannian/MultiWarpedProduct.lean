/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Multiply Warped Euclidean Metrics

Given `d ≤ n` and smooth positive warping functions
`φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ`, this module constructs the smooth **multiply
warped Euclidean metric**
`g = ∑_{α : Fin (n - d)} dx_α² + ∑_{i : Fin d} φ_i(x)² dy_i²`
on `ℝⁿ = EuclideanSpace ℝ (Fin n)` (`TauCeti.Manifold.multiWarpedMetric`) and computes its
differential-geometric invariants on `TauCeti.WithMetric (multiWarpedMetric ...)`:

* the coordinate vector fields `multiWarpedBaseField`, `multiWarpedFiberField`, and normalized
  commuting Killing fields `multiWarpedKillingField`, which are orthonormal at `0`;
* all five coordinate blocks of the Levi-Civita connection (`∇_{∂_x} ∂_x`, `∇_{∂_x} ∂_y`,
  `∇_{∂_y} ∂_x`, `∇_{∂_y} ∂_{y'}` for `y ≠ y'`, and `∇_{∂_y} ∂_y = -φ_i grad φ_i`);
* exact Riemann curvature vanishing for three distinct fiber directions
  (`curvatureTensor_multiWarped_distinct`) and exact sectional curvature formula
  `sec(K_i, K_j) = -⟪grad φ_i, grad φ_j⟫ / (φ_i(0) φ_j(0))` (`sectionalCurvature_multiWarped_eq`);
* the globally positive smooth exponential warping helper `expWarp` realizing prescribed value
  `c > 0` and gradient `w` at `0`;
* the global `C^∞` isometric embedding `multiWarpedFiberSlice` of standard flat
  `EuclideanSpace ℝ (Fin d)` as the rescaled `y`-fiber slice through the origin.

## Main declarations

* `RiemannianGeometry.multiWarpedBaseProj`, `RiemannianGeometry.multiWarpedMetric`,
  `RiemannianGeometry.multiWarpedMetric_inner`: base projection and bundled `C^∞` metric.
* `RiemannianGeometry.multiWarpedConstField`, `RiemannianGeometry.multiWarpedBaseField`,
  `RiemannianGeometry.multiWarpedFiberField`, `RiemannianGeometry.multiWarpedKillingField`,
  `RiemannianGeometry.isKillingField_multiWarpedKillingField`,
  `RiemannianGeometry.mlieBracket_multiWarpedKillingField`,
  `RiemannianGeometry.orthonormal_multiWarpedKillingField_zero`: coordinate and Killing fields.
* `RiemannianGeometry.leviCivitaConnection_multiWarped_base_base`,
  `RiemannianGeometry.leviCivitaConnection_multiWarped_base_fiber`,
  `RiemannianGeometry.leviCivitaConnection_multiWarped_fiber_base`,
  `RiemannianGeometry.leviCivitaConnection_multiWarped_fiber_fiber_ne`,
  `RiemannianGeometry.leviCivitaConnection_multiWarped_fiber_fiber_self`: Levi-Civita formulas.
* `RiemannianGeometry.curvatureTensor_multiWarped_distinct`,
  `RiemannianGeometry.sectionalCurvature_multiWarped_fiber_eq`,
  `RiemannianGeometry.sectionalCurvature_multiWarped_eq`: Riemann and sectional curvature formulas.
* `RiemannianGeometry.expWarp`, `RiemannianGeometry.contDiff_expWarp`,
  `RiemannianGeometry.expWarp_pos`, `RiemannianGeometry.expWarp_zero`,
  `RiemannianGeometry.fderiv_expWarp_zero`,
  `RiemannianGeometry.gradient_expWarp_zero`: globally positive exponential warping helper.
* `RiemannianGeometry.isKillingField_const_model_space`,
  `RiemannianGeometry.multiWarpedFiberSliceLinear`, `RiemannianGeometry.multiWarpedFiberSlice`,
  `RiemannianGeometry.isIsometricImmersion_multiWarpedFiberSlice`,
  `RiemannianGeometry.isIsometricEmbedding_multiWarpedFiberSlice`: flat fiber slice embedding.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7 (warped products).
* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171 (2016), Chapters 4 and 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set VectorField
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianGeometry

/-! ### 1. Base projection and multiply warped Euclidean metric -/

section Metric

/-- Canonical orthogonal projection `ℝⁿ →L[ℝ] ℝ^(n - d)` onto the first `n - d` coordinates. -/
@[expose]
def multiWarpedBaseProj {n d : ℕ} (hd : d ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun a : Fin (n - d) ↦ p ⟨a.1, by omega⟩
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext a; rfl
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext a; rfl }

/-- Evaluation of `multiWarpedBaseProj` at a coordinate `a : Fin (n - d)`. -/
@[simp]
theorem multiWarpedBaseProj_apply {n d : ℕ} (hd : d ≤ n) (p : EuclideanSpace ℝ (Fin n))
    (a : Fin (n - d)) :
    multiWarpedBaseProj hd p a = p ⟨a.1, by omega⟩ :=
  rfl

/-- `multiWarpedBaseProj` sends a base coordinate vector to the corresponding basis vector in
`ℝ^(n - d)`. -/
@[simp]
theorem multiWarpedBaseProj_single_base {n d : ℕ} (hd : d ≤ n) (a : Fin (n - d)) (c : ℝ) :
    multiWarpedBaseProj hd (EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) c) =
      EuclideanSpace.single a c := by
  apply WithLp.ofLp_injective
  ext b
  simp only [PiLp.single_apply, multiWarpedBaseProj_apply, Fin.ext_iff]

/-- `multiWarpedBaseProj` kills every fiber coordinate vector. -/
@[simp]
theorem multiWarpedBaseProj_single_fiber {n d : ℕ} (hd : d ≤ n) (i : Fin d) (c : ℝ) :
    multiWarpedBaseProj hd (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) c) = 0 := by
  apply WithLp.ofLp_injective
  ext b
  have hne : (⟨b.1, by omega⟩ : Fin n) ≠ ⟨n - d + i.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  simp [multiWarpedBaseProj_apply, hne]

private def coordBilin {n : ℕ} (j : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)

private theorem coordBilin_apply {n : ℕ} (j : Fin n) (v w : EuclideanSpace ℝ (Fin n)) :
    coordBilin j v w = v j * w j := by
  simp [coordBilin]

private def multiWarpedForm {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ a : Fin (n - d), coordBilin ⟨a.1, by omega⟩ +
    ∑ i : Fin d, (φ i (multiWarpedBaseProj hd p) ^ 2) • coordBilin ⟨n - d + i.1, by omega⟩

private theorem multiWarpedForm_apply {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (p v w : EuclideanSpace ℝ (Fin n)) :
    multiWarpedForm hd φ p v w =
      ∑ a : Fin (n - d), v ⟨a.1, by omega⟩ * w ⟨a.1, by omega⟩ +
        ∑ i : Fin d, φ i (multiWarpedBaseProj hd p) ^ 2 *
          v ⟨n - d + i.1, by omega⟩ * w ⟨n - d + i.1, by omega⟩ := by
  simp only [multiWarpedForm, add_apply, sum_apply, smul_apply, coordBilin_apply, smul_eq_mul,
    mul_assoc]

private theorem contDiff_sum_smul_const {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} (c₀ : F)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (c : ι → F) :
    ContDiff ℝ ∞ (fun x ↦ c₀ + ∑ i ∈ s, f i x • c i) :=
  contDiff_const.add (ContDiff.sum fun i hi ↦ (hf i hi).smul contDiff_const)

private theorem contDiff_multiWarpedForm {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ContDiff ℝ ∞ (multiWarpedForm hd φ) :=
  contDiff_sum_smul_const _ (fun i _ ↦ ((hφ_smooth i).comp (multiWarpedBaseProj hd).contDiff).pow 2)
    (fun i ↦ coordBilin ⟨n - d + i.1, by omega⟩)

private theorem norm_mul_self_split {n d : ℕ} (hd : d ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ * ‖v‖ =
      ∑ a : Fin (n - d), v ⟨a.1, by omega⟩ ^ 2 +
        ∑ i : Fin d, v ⟨n - d + i.1, by omega⟩ ^ 2 := by
  have hsq : ‖v‖ * ‖v‖ = ∑ j : Fin n, v j ^ 2 := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  let e : Fin ((n - d) + d) ≃ Fin n := finCongr (Nat.sub_add_cancel hd)
  rw [← Equiv.sum_comp e (fun j : Fin n ↦ v j ^ 2), Fin.sum_univ_add]
  rfl

private theorem isCoercive_multiWarpedForm {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (hφ_pos : ∀ i x, 0 < φ i x) (p : EuclideanSpace ℝ (Fin n)) :
    IsCoercive (multiWarpedForm hd φ p) := by
  have hc_ex : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i : Fin d, c ≤ φ i (multiWarpedBaseProj hd p) ^ 2 := by
    by_cases hd0 : d = 0
    · subst hd0
      exact ⟨1, zero_lt_one, le_rfl, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, -, hi₀⟩ :=
        Finset.univ.exists_min_image (fun i : Fin d ↦ φ i (multiWarpedBaseProj hd p) ^ 2) hne
      refine ⟨min 1 (φ i₀ (multiWarpedBaseProj hd p) ^ 2), ?_, min_le_left _ _, fun i ↦ ?_⟩
      · exact lt_min zero_lt_one (sq_pos_of_pos (hφ_pos i₀ _))
      · exact (min_le_right _ _).trans (hi₀ i (Finset.mem_univ _))
  obtain ⟨c, hc_pos, hc_le1, hc_le⟩ := hc_ex
  refine ⟨c, hc_pos, fun v ↦ ?_⟩
  rw [mul_assoc, norm_mul_self_split hd v, mul_add, Finset.mul_sum, Finset.mul_sum,
    multiWarpedForm_apply]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) hc_le1
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hc_le i) (sq_nonneg _)

/-- The smooth **multiply warped Euclidean metric**
`g = ∑_{α : Fin (n - d)} dx_α² + ∑_{i : Fin d} φ_i(x)² dy_i²`
on `EuclideanSpace ℝ (Fin n)` (`n - d` flat base coordinates `x` and `d` warped fiber coordinates
`y`), packaged as a `C^∞` Riemannian metric. -/
def multiWarpedMetric {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ_pos : ∀ i x, 0 < φ i x) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  TauCeti.coerciveRiemannianMetric (multiWarpedForm hd φ)
    (contDiff_multiWarpedForm hd φ hφ_smooth)
    (fun p v w ↦ by
      simp only [multiWarpedForm_apply]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)
    (isCoercive_multiWarpedForm hd φ hφ_pos)

/-- Coordinate inner product formula for `multiWarpedMetric`. -/
@[simp]
theorem multiWarpedMetric_inner {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ_pos : ∀ i x, 0 < φ i x)
    (p : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    (multiWarpedMetric hd φ hφ_smooth hφ_pos).inner p v w =
      ∑ a : Fin (n - d),
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v ⟨a.1, by omega⟩ *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p w ⟨a.1, by omega⟩ +
        ∑ i : Fin d,
          φ i (multiWarpedBaseProj hd p) ^ 2 *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v ⟨n - d + i.1, by omega⟩ *
            tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p w ⟨n - d + i.1, by omega⟩ := by
  rw [multiWarpedMetric, TauCeti.coerciveRiemannianMetric_inner, multiWarpedForm_apply]

/-- `TauCeti.WithMetric (multiWarpedMetric ...)` is Hausdorff. -/
instance instT2SpaceWithMetricMultiWarped {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ_pos : ∀ i x, 0 < φ i x) :
    T2Space (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :=
  (WithMetric.homeomorph (multiWarpedMetric hd φ hφ_smooth hφ_pos)).isEmbedding.t2Space

end Metric

/-! ### 2. Coordinate vector fields, Killing fields, and Lie brackets -/

section VectorFields

variable {n d : ℕ} {hd : d ≤ n}
  {φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ}
  {hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)} {hφ_pos : ∀ i x, 0 < φ i x}

private theorem tangentSpaceCastModel_mfderiv_ofWithMetric
    (x : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          WithMetric.ofWithMetric x v) =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x v := by
  rw [WithMetric.mfderiv_ofWithMetric_apply]
  rfl

private theorem tangentSpaceCastModel_mfderiv_toWithMetric
    (x : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) x v) =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x v := by
  rw [WithMetric.mfderiv_toWithMetric_apply]
  rfl

variable (hd φ hφ_smooth hφ_pos) in
/-- Constant coordinate vector field on `WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)`. -/
@[expose]
def multiWarpedConstField (v : EuclideanSpace ℝ (Fin n))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm v

/-- Coordinate formula for `multiWarpedConstField`. -/
theorem multiWarpedConstField_apply (v : EuclideanSpace ℝ (Fin n))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    multiWarpedConstField hd φ hφ_smooth hφ_pos v p =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm v :=
  rfl

variable (hd φ hφ_smooth hφ_pos) in
/-- The `a`-th base coordinate field `∂_{x_a}` (`a : Fin (n - d)`) on
`WithMetric (multiWarpedMetric ...)`. -/
@[expose]
def multiWarpedBaseField (a : Fin (n - d))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p :=
  multiWarpedConstField hd φ hφ_smooth hφ_pos
    (EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) 1) p

/-- Coordinate formula for `multiWarpedBaseField`. -/
theorem multiWarpedBaseField_apply (a : Fin (n - d))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    multiWarpedBaseField hd φ hφ_smooth hφ_pos a p =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm
        (EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) 1) :=
  rfl

variable (hd φ hφ_smooth hφ_pos) in
/-- The `i`-th fiber coordinate field `∂_{y_i}` (`i : Fin d`) on
`WithMetric (multiWarpedMetric ...)`. -/
@[expose]
def multiWarpedFiberField (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p :=
  multiWarpedConstField hd φ hφ_smooth hφ_pos
    (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) p

/-- Coordinate formula for `multiWarpedFiberField`. -/
theorem multiWarpedFiberField_apply (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    multiWarpedFiberField hd φ hφ_smooth hφ_pos i p =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm
        (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) :=
  rfl

variable (hd φ hφ_smooth hφ_pos) in
/-- The `i`-th normalized fiber Killing field `K_i = (φ_i(0))⁻¹ ∂_{y_i}` (`i : Fin d`) on
`WithMetric (multiWarpedMetric ...)`. -/
@[expose]
def multiWarpedKillingField (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p :=
  (φ i 0)⁻¹ • multiWarpedFiberField hd φ hφ_smooth hφ_pos i p

/-- Coordinate formula for `multiWarpedKillingField`. -/
theorem multiWarpedKillingField_apply (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    multiWarpedKillingField hd φ hφ_smooth hφ_pos i p =
      (φ i 0)⁻¹ • multiWarpedFiberField hd φ hφ_smooth hφ_pos i p :=
  rfl

private theorem isInvertible_mfderiv_ofWithMetric
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      WithMetric.ofWithMetric p).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
  rw [WithMetric.mfderiv_ofWithMetric]
  rfl

private def eucConstField (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).symm v

private theorem mpullback_ofWithMetric_eucConstField (v : EuclideanSpace ℝ (Fin n)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      WithMetric.ofWithMetric (eucConstField n v) =
      multiWarpedConstField hd φ hφ_smooth hφ_pos v := by
  funext p
  apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).injective
  rw [multiWarpedConstField_apply, ContinuousLinearEquiv.apply_symm_apply,
    ← tangentSpaceCastModel_mfderiv_ofWithMetric, mpullback_apply,
    (isInvertible_mfderiv_ofWithMetric p).self_apply_inverse]
  rfl

/-- Constant coordinate fields on `WithMetric (multiWarpedMetric ...)` are `C^∞`. -/
theorem contMDiff_multiWarpedConstField (v : EuclideanSpace ℝ (Fin n)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞
      (T% (multiWarpedConstField hd φ hφ_smooth hφ_pos v)) := by
  rw [← mpullback_ofWithMetric_eucConstField]
  have heuc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞ (T% (eucConstField n v)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin n) ↦ v)).2 contDiff_const
  exact heuc.mpullback_vectorField WithMetric.contMDiff_ofWithMetric
    isInvertible_mfderiv_ofWithMetric le_rfl

/-- Base coordinate fields on `WithMetric (multiWarpedMetric ...)` are `C^∞`. -/
theorem contMDiff_multiWarpedBaseField (a : Fin (n - d)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞
      (T% (multiWarpedBaseField hd φ hφ_smooth hφ_pos a)) :=
  contMDiff_multiWarpedConstField _

/-- Fiber coordinate fields on `WithMetric (multiWarpedMetric ...)` are `C^∞`. -/
theorem contMDiff_multiWarpedFiberField (i : Fin d) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞
      (T% (multiWarpedFiberField hd φ hφ_smooth hφ_pos i)) :=
  contMDiff_multiWarpedConstField _

/-- Normalized fiber Killing fields on `WithMetric (multiWarpedMetric ...)` are `C^∞`. -/
theorem contMDiff_multiWarpedKillingField (i : Fin d) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞
      (T% (multiWarpedKillingField hd φ hφ_smooth hφ_pos i)) :=
  (contMDiff_multiWarpedFiberField i).const_smul_section

/-- Constant coordinate fields on `WithMetric (multiWarpedMetric ...)` commute. -/
@[simp]
theorem mlieBracket_multiWarpedConstField (u v : EuclideanSpace ℝ (Fin n))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedConstField hd φ hφ_smooth hφ_pos u)
      (multiWarpedConstField hd φ hφ_smooth hφ_pos v) p = 0 := by
  have heuc (w : EuclideanSpace ℝ (Fin n)) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent (T% (eucConstField n w)) p.ofWithMetric :=
    (mdifferentiableAt_vectorSpace_iff_differentiableAt
      (V := fun _ : EuclideanSpace ℝ (Fin n) ↦ w)).2 (differentiableAt_const w)
  have hmin : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (minSmoothness ℝ 2)
      (EuclideanSpace ℝ (Fin n)) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hminM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (minSmoothness ℝ 2)
      (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [← mpullback_ofWithMetric_eucConstField u, ← mpullback_ofWithMetric_eucConstField v,
    ← mpullback_mlieBracket (heuc u) (heuc v) WithMetric.contMDiff_ofWithMetric.contMDiffAt
      (n := ∞) (by simp)]
  have h0 : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (eucConstField n u) (eucConstField n v) p.ofWithMetric = 0 :=
    mlieBracket_const_model_space u v p.ofWithMetric
  rw [mpullback_apply, h0, map_zero]

/-- Any two normalized fiber Killing fields commute everywhere. -/
@[simp]
theorem mlieBracket_multiWarpedKillingField (i j : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos i)
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos j) p = 0 := by
  have hK (k : Fin d) : multiWarpedKillingField hd φ hφ_smooth hφ_pos k =
      multiWarpedConstField hd φ hφ_smooth hφ_pos
        ((φ k 0)⁻¹ • EuclideanSpace.single (⟨n - d + k.1, by omega⟩ : Fin n) 1) := by
    funext q
    simp only [multiWarpedKillingField_apply, multiWarpedFiberField_apply,
      multiWarpedConstField_apply, map_smul]
  rw [hK i, hK j, mlieBracket_multiWarpedConstField]

/-- Inner product of two constant coordinate fields in `WithMetric (multiWarpedMetric ...)`. -/
@[simp]
theorem inner_multiWarpedConstField (u v : EuclideanSpace ℝ (Fin n))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    inner ℝ (multiWarpedConstField hd φ hφ_smooth hφ_pos u p)
        (multiWarpedConstField hd φ hφ_smooth hφ_pos v p) =
      ∑ a : Fin (n - d), u ⟨a.1, by omega⟩ * v ⟨a.1, by omega⟩ +
        ∑ i : Fin d, φ i (multiWarpedBaseProj hd p.ofWithMetric) ^ 2 *
          u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩ := by
  rw [WithMetric.inner_def, multiWarpedMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric, tangentSpaceCastModel_mfderiv_ofWithMetric]
  simp only [multiWarpedConstField_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Inner product of two base coordinate fields. -/
@[simp]
theorem inner_multiWarpedBaseField (a b : Fin (n - d))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    inner ℝ (multiWarpedBaseField hd φ hφ_smooth hφ_pos a p)
        (multiWarpedBaseField hd φ hφ_smooth hφ_pos b p) =
      if a = b then 1 else 0 := by
  simp only [multiWarpedBaseField, inner_multiWarpedConstField, PiLp.single_apply, Fin.ext_iff]
  have h2 : ∑ i : Fin d, φ i (multiWarpedBaseProj hd p.ofWithMetric) ^ 2 *
      (if n - d + i.1 = a.1 then (1 : ℝ) else 0) *
      (if n - d + i.1 = b.1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by have hne : n - d + i.1 ≠ a.1 := (by omega); simp [hne]
  rw [h2, add_zero, Finset.sum_eq_single a _ (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  · by_cases hab : a = b <;> simp [hab]
  · intro c _ hca
    simp [Fin.val_ne_of_ne hca]

/-- Base and fiber coordinate fields are everywhere orthogonal. -/
@[simp]
theorem inner_multiWarpedBaseField_fiberField (a : Fin (n - d)) (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    inner ℝ (multiWarpedBaseField hd φ hφ_smooth hφ_pos a p)
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) = 0 := by
  simp only [multiWarpedBaseField, multiWarpedFiberField, inner_multiWarpedConstField,
    PiLp.single_apply]
  rw [Finset.sum_eq_zero fun b _ ↦ by have hne : b.1 ≠ n - d + i.1 := (by omega); simp [hne],
    Finset.sum_eq_zero fun j _ ↦ by have hne : n - d + j.1 ≠ a.1 := (by omega); simp [hne],
    add_zero]

/-- Fiber and base coordinate fields are everywhere orthogonal. -/
@[simp]
theorem inner_multiWarpedFiberField_baseField (i : Fin d) (a : Fin (n - d))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    inner ℝ (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p)
        (multiWarpedBaseField hd φ hφ_smooth hφ_pos a p) = 0 := by
  rw [real_inner_comm, inner_multiWarpedBaseField_fiberField]

/-- Inner product of two fiber coordinate fields. -/
@[simp]
theorem inner_multiWarpedFiberField (i j : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    inner ℝ (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p)
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos j p) =
      if i = j then φ i (multiWarpedBaseProj hd p.ofWithMetric) ^ 2 else 0 := by
  simp only [multiWarpedFiberField, inner_multiWarpedConstField, PiLp.single_apply, Fin.ext_iff]
  have h1 : ∑ a : Fin (n - d), (if a.1 = n - d + i.1 then (1 : ℝ) else 0) *
      (if a.1 = n - d + j.1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by have hne : a.1 ≠ n - d + i.1 := (by omega); simp [hne]
  rw [h1, zero_add, Finset.sum_eq_single i _ (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki
    simp [Fin.val_ne_of_ne hki]

/-- At the origin `0`, the normalized fiber Killing fields `{K_i(0)}` are orthonormal. -/
theorem orthonormal_multiWarpedKillingField_zero :
    Orthonormal ℝ (fun i : Fin d ↦
      multiWarpedKillingField hd φ hφ_smooth hφ_pos i
        (WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) 0)) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  simp only [multiWarpedKillingField_apply, real_inner_smul_left, real_inner_smul_right,
    inner_multiWarpedFiberField, map_zero]
  by_cases hij : i = j
  · subst hij
    have hpos : φ i 0 ≠ 0 := (hφ_pos i 0).ne'
    simp only [↓reduceIte]
    field_simp [hpos]
  · simp [hij]

end VectorFields

/-! ### 3. Levi-Civita connection and Killing property -/

section LeviCivita

private noncomputable def christoffelVec {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n - d))) (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    if hj : j.1 < n - d then
      -∑ i : Fin d, φ i x * gradient (φ i) x ⟨j.1, hj⟩ *
        u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩
    else
      let i : Fin d := ⟨j.1 - (n - d), by have := j.isLt; omega⟩
      (inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd u) * v ⟨n - d + i.1, by omega⟩ +
        inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd v) * u ⟨n - d + i.1, by omega⟩) /
        φ i x

variable {n d : ℕ} {hd : d ≤ n}
  {φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ}
  {hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)} {hφ_pos : ∀ i x, 0 < φ i x}

private theorem inner_gradient_baseProj_eq {g : EuclideanSpace ℝ (Fin (n - d)) → ℝ}
    (x : EuclideanSpace ℝ (Fin (n - d))) (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient g x) (multiWarpedBaseProj hd w) =
      ∑ a : Fin (n - d), gradient g x a * w ⟨a.1, by omega⟩ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, multiWarpedBaseProj_apply]
  ring

private theorem hasFDerivAt_phi_comp_baseProj (i : Fin d)
    (hφ_smooth : ∀ k, ContDiff ℝ ∞ (φ k)) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z ↦ φ i (multiWarpedBaseProj hd z))
      ((fderiv ℝ (φ i) (multiWarpedBaseProj hd y)).comp (multiWarpedBaseProj hd)) y :=
  (((hφ_smooth i).differentiable (by simp) _).hasFDerivAt).comp y
    (multiWarpedBaseProj hd).hasFDerivAt

private theorem mvfderiv_inner_multiWarpedConstField (u v w : EuclideanSpace ℝ (Fin n))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun q ↦ inner ℝ (multiWarpedConstField hd φ hφ_smooth hφ_pos u q)
          (multiWarpedConstField hd φ hφ_smooth hφ_pos v q))
        p (multiWarpedConstField hd φ hφ_smooth hφ_pos w p) =
      ∑ i : Fin d, 2 * φ i (multiWarpedBaseProj hd p.ofWithMetric) *
        inner ℝ (gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric))
          (multiWarpedBaseProj hd w) *
        u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩ := by
  let gfn : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ∑ a : Fin (n - d), u ⟨a.1, by omega⟩ * v ⟨a.1, by omega⟩ +
      ∑ i : Fin d, φ i (multiWarpedBaseProj hd y) ^ 2 *
        u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩
  have heq : (fun q ↦ inner ℝ (multiWarpedConstField hd φ hφ_smooth hφ_pos u q)
      (multiWarpedConstField hd φ hφ_smooth hφ_pos v q)) =
      gfn ∘ WithMetric.ofWithMetric := funext fun q ↦ inner_multiWarpedConstField u v q
  rw [heq, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ gfn p.ofWithMetric
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p.ofWithMetric
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        WithMetric.ofWithMetric p (multiWarpedConstField hd φ hφ_smooth hφ_pos w p))) = _
  rw [tangentSpaceCastModel_mfderiv_ofWithMetric, multiWarpedConstField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin d, ((2 * φ i (multiWarpedBaseProj hd p.ofWithMetric) *
      u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩) •
      ((fderiv ℝ (φ i) (multiWarpedBaseProj hd p.ofWithMetric)).comp (multiWarpedBaseProj hd)))
  have hfd : HasFDerivAt gfn D p.ofWithMetric := by
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin d, φ i (multiWarpedBaseProj hd y) ^ 2 *
        u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩) D p.ofWithMetric := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hsq : HasFDerivAt (fun y ↦ φ i (multiWarpedBaseProj hd y) ^ 2)
          ((2 * φ i (multiWarpedBaseProj hd p.ofWithMetric)) •
            ((fderiv ℝ (φ i) (multiWarpedBaseProj hd p.ofWithMetric)).comp
              (multiWarpedBaseProj hd)))
          p.ofWithMetric := by
        have hpow := (hasFDerivAt_phi_comp_baseProj (hd := hd) i hφ_smooth p.ofWithMetric).pow 2
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul] using hpow
      convert ((hsq.mul_const (u ⟨n - d + i.1, by omega⟩)).mul_const
        (v ⟨n - d + i.1, by omega⟩)) using 1
      ext z
      simp only [smul_apply, smul_eq_mul]
      ring
    simpa only [gfn] using hsum.const_add _
  rw [hfd.fderiv]
  simp only [D, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← toDual_gradient (𝕜 := ℝ) (f := φ i), InnerProductSpace.toDual_apply_apply]
  ring

private theorem leviCivitaConnection_multiWarped_constField (u v : EuclideanSpace ℝ (Fin n))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
        (multiWarpedConstField hd φ hφ_smooth hφ_pos v) p
        (multiWarpedConstField hd φ hφ_smooth hφ_pos u p) =
      multiWarpedConstField hd φ hφ_smooth hφ_pos
        (christoffelVec hd φ (multiWarpedBaseProj hd p.ofWithMetric) u v) p := by
  let x := multiWarpedBaseProj hd p.ofWithMetric
  apply ext_inner_right ℝ
  intro w
  obtain ⟨w, rfl⟩ :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm.surjective w
  change inner ℝ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) _ _ p _)
      (multiWarpedConstField hd φ hφ_smooth hφ_pos w p) =
    inner ℝ (multiWarpedConstField hd φ hφ_smooth hφ_pos (christoffelVec hd φ x u v) p)
      (multiWarpedConstField hd φ hφ_smooth hφ_pos w p)
  have hmd (z : EuclideanSpace ℝ (Fin n)) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent
        (T% (multiWarpedConstField hd φ hφ_smooth hφ_pos z)) p :=
    (contMDiff_multiWarpedConstField z).mdifferentiable (by simp) p
  have hkos := two_inner_leviCivitaConnection_eq_koszul
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (M := WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
    (hmd u) (hmd v) (hmd w)
  rw [koszul_apply] at hkos
  simp only [mlieBracket_multiWarpedConstField, inner_zero_left,
    mvfderiv_inner_multiWarpedConstField, sub_zero, add_zero] at hkos
  have hinner :
      2 * inner ℝ (multiWarpedConstField hd φ hφ_smooth hφ_pos (christoffelVec hd φ x u v) p)
          (multiWarpedConstField hd φ hφ_smooth hφ_pos w p) =
        ∑ i : Fin d, 2 * φ i x * (
          inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd u) *
            v ⟨n - d + i.1, by omega⟩ * w ⟨n - d + i.1, by omega⟩ +
          inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd v) *
            w ⟨n - d + i.1, by omega⟩ * u ⟨n - d + i.1, by omega⟩ -
          inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd w) *
            u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩) := by
    rw [inner_multiWarpedConstField]
    have hbase :
        ∑ a : Fin (n - d), christoffelVec hd φ x u v ⟨a.1, by omega⟩ * w ⟨a.1, by omega⟩ =
          -∑ i : Fin d, φ i x * inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd w) *
            u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩ := by
      have hterm : ∑ a : Fin (n - d),
            christoffelVec hd φ x u v ⟨a.1, by omega⟩ * w ⟨a.1, by omega⟩ =
          -∑ a : Fin (n - d), ∑ i : Fin d, φ i x * gradient (φ i) x a *
            u ⟨n - d + i.1, by omega⟩ * v ⟨n - d + i.1, by omega⟩ * w ⟨a.1, by omega⟩ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [christoffelVec, PiLp.toLp_apply, a.2, ↓reduceDIte, Fin.eta, neg_mul,
          Finset.sum_mul]
      rw [hterm, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_gradient_baseProj_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hfib :
        ∑ i : Fin d, φ i x ^ 2 * christoffelVec hd φ x u v ⟨n - d + i.1, by omega⟩ *
            w ⟨n - d + i.1, by omega⟩ =
          ∑ i : Fin d, φ i x *
            (inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd u) *
                v ⟨n - d + i.1, by omega⟩ * w ⟨n - d + i.1, by omega⟩ +
              inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd v) *
                u ⟨n - d + i.1, by omega⟩ * w ⟨n - d + i.1, by omega⟩) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnot : ¬ (n - d + i.1 < n - d) := by omega
      have hpos : φ i x ≠ 0 := (hφ_pos i x).ne'
      simp only [christoffelVec, PiLp.toLp_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      field_simp [hpos]
    change 2 * (∑ a : Fin (n - d), _ + ∑ i : Fin d, _) = _
    rw [hbase, hfib, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hkos' :
      2 * inner ℝ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) _
          (multiWarpedConstField hd φ hφ_smooth hφ_pos v) p
          (multiWarpedConstField hd φ hφ_smooth hφ_pos u p))
          (multiWarpedConstField hd φ hφ_smooth hφ_pos w p) =
        2 * inner ℝ (multiWarpedConstField hd φ hφ_smooth hφ_pos (christoffelVec hd φ x u v) p)
          (multiWarpedConstField hd φ hφ_smooth hφ_pos w p) := by
    rw [hkos, hinner]; dsimp only [x]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Levi-Civita covariant derivative of two base coordinate fields: `∇_{∂_{x_a}} ∂_{x_b} = 0`. -/
theorem leviCivitaConnection_multiWarped_base_base (a b : Fin (n - d))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
        (multiWarpedBaseField hd φ hφ_smooth hφ_pos b) p
        (multiWarpedBaseField hd φ hφ_smooth hφ_pos a p) = 0 := by
  have hbase_eq (c : Fin (n - d)) :
      multiWarpedBaseField hd φ hφ_smooth hφ_pos c =
        multiWarpedConstField hd φ hφ_smooth hφ_pos
          (EuclideanSpace.single (⟨c.1, by omega⟩ : Fin n) 1) := rfl
  rw [hbase_eq a, hbase_eq b, leviCivitaConnection_multiWarped_constField]
  have h0 : christoffelVec hd φ (multiWarpedBaseProj hd p.ofWithMetric)
      (EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) 1)
      (EuclideanSpace.single (⟨b.1, by omega⟩ : Fin n) 1) = 0 := by
    apply WithLp.ofLp_injective
    ext j
    by_cases hj : j.1 < n - d
    · simp only [christoffelVec, PiLp.toLp_apply, hj, ↓reduceDIte, PiLp.zero_apply, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : n - d + i.1 ≠ a.1 := by omega
      simp [Fin.ext_iff, hne]
    · simp only [christoffelVec, PiLp.toLp_apply, hj, ↓reduceDIte, PiLp.zero_apply]
      have hna : n - d + (j.1 - (n - d)) ≠ a.1 := by omega
      have hnb : n - d + (j.1 - (n - d)) ≠ b.1 := by omega
      simp [Fin.ext_iff, hna, hnb]
  rw [h0]
  exact map_zero _

/-- Mixed Levi-Civita covariant derivative `∇_{∂_{x_a}} ∂_{y_i} = (∂_a φ_i / φ_i) ∂_{y_i}`. -/
theorem leviCivitaConnection_multiWarped_base_fiber (a : Fin (n - d)) (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i) p
        (multiWarpedBaseField hd φ hφ_smooth hφ_pos a p) =
      (gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric) a /
          φ i (multiWarpedBaseProj hd p.ofWithMetric)) •
        multiWarpedFiberField hd φ hφ_smooth hφ_pos i p := by
  have hbase_eq : multiWarpedBaseField hd φ hφ_smooth hφ_pos a =
      multiWarpedConstField hd φ hφ_smooth hφ_pos
        (EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) 1) := rfl
  have hfib_eq : multiWarpedFiberField hd φ hφ_smooth hφ_pos i =
      multiWarpedConstField hd φ hφ_smooth hφ_pos
        (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) := rfl
  rw [hbase_eq, hfib_eq, leviCivitaConnection_multiWarped_constField]
  have hvec : christoffelVec hd φ (multiWarpedBaseProj hd p.ofWithMetric)
      (EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) 1)
      (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) =
      (gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric) a /
          φ i (multiWarpedBaseProj hd p.ofWithMetric)) •
        EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1 := by
    apply WithLp.ofLp_injective
    ext j
    by_cases hj : j.1 < n - d
    · have hne' : j.1 ≠ n - d + i.1 := by omega
      simp only [christoffelVec, PiLp.toLp_apply, hj, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.ext_iff, hne', ↓reduceIte, mul_zero, neg_eq_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : n - d + k.1 ≠ a.1 := by omega
      simp [hne]
    · simp only [christoffelVec, PiLp.toLp_apply, hj, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
      rw [multiWarpedBaseProj_single_base, multiWarpedBaseProj_single_fiber, inner_zero_right,
        zero_mul, add_zero, real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul]
      by_cases hji : j.1 = n - d + i.1
      · have hji' : j = ⟨n - d + i.1, by omega⟩ := Fin.ext hji
        simp [hji']
      · have hji' : j ≠ ⟨n - d + i.1, by omega⟩ := Fin.ne_of_val_ne hji
        have hne : j.1 - (n - d) ≠ i.1 := by omega
        simp [hji', hne]
  rw [hvec, multiWarpedConstField_apply, map_smul]
  rfl

/-- Mixed Levi-Civita covariant derivative `∇_{∂_{y_i}} ∂_{x_a} = (∂_a φ_i / φ_i) ∂_{y_i}`. -/
theorem leviCivitaConnection_multiWarped_fiber_base (i : Fin d) (a : Fin (n - d))
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
        (multiWarpedBaseField hd φ hφ_smooth hφ_pos a) p
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) =
      (gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric) a /
          φ i (multiWarpedBaseProj hd p.ofWithMetric)) •
        multiWarpedFiberField hd φ hφ_smooth hφ_pos i p := by
  have ht := (isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)))).2
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
  have htf := (isTorsionFree_iff _).mp ht
    ((contMDiff_multiWarpedFiberField i).mdifferentiable (by simp) p)
    ((contMDiff_multiWarpedBaseField a).mdifferentiable (by simp) p)
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i)
      (multiWarpedBaseField hd φ hφ_smooth hφ_pos a) p = 0 :=
    mlieBracket_multiWarpedConstField _ _ p
  rw [hbr, sub_eq_zero] at htf
  rw [htf, leviCivitaConnection_multiWarped_base_fiber]

/-- Off-diagonal fiber Levi-Civita covariant derivative vanishes: `∇_{∂_{y_i}} ∂_{y_j} = 0` for
`i ≠ j`. -/
theorem leviCivitaConnection_multiWarped_fiber_fiber_ne {i j : Fin d} (hij : i ≠ j)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos j) p
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) = 0 := by
  have hfib_eq (k : Fin d) :
      multiWarpedFiberField hd φ hφ_smooth hφ_pos k =
        multiWarpedConstField hd φ hφ_smooth hφ_pos
          (EuclideanSpace.single (⟨n - d + k.1, by omega⟩ : Fin n) 1) := rfl
  rw [hfib_eq i, hfib_eq j, leviCivitaConnection_multiWarped_constField]
  have h0 : christoffelVec hd φ (multiWarpedBaseProj hd p.ofWithMetric)
      (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1)
      (EuclideanSpace.single (⟨n - d + j.1, by omega⟩ : Fin n) 1) = 0 := by
    apply WithLp.ofLp_injective
    ext k
    by_cases hk : k.1 < n - d
    · simp only [christoffelVec, PiLp.toLp_apply, hk, ↓reduceDIte, PiLp.zero_apply, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp [Fin.ext_iff, Fin.val_ne_of_ne hij]
      · simp [Fin.ext_iff, Fin.val_ne_of_ne hli]
    · simp [christoffelVec, hk]
  rw [h0]
  exact map_zero _

/-- Diagonal fiber Levi-Civita covariant derivative:
`∇_{∂_{y_i}} ∂_{y_i} = - φ_i(x) ∑_a (grad φ_i)(x)_a ∂_{x_a}`. -/
theorem leviCivitaConnection_multiWarped_fiber_fiber_self (i : Fin d)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i) p
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) =
      -φ i (multiWarpedBaseProj hd p.ofWithMetric) •
        ∑ a : Fin (n - d),
          gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric) a •
            multiWarpedBaseField hd φ hφ_smooth hφ_pos a p := by
  have hfib_eq : multiWarpedFiberField hd φ hφ_smooth hφ_pos i =
      multiWarpedConstField hd φ hφ_smooth hφ_pos
        (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) := rfl
  rw [hfib_eq, leviCivitaConnection_multiWarped_constField]
  let x := multiWarpedBaseProj hd p.ofWithMetric
  have hvec : christoffelVec hd φ x
      (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1)
      (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) =
      -φ i x • ∑ a : Fin (n - d), gradient (φ i) x a •
        EuclideanSpace.single (⟨a.1, by omega⟩ : Fin n) 1 := by
    apply WithLp.ofLp_injective
    ext k
    by_cases hk : k.1 < n - d
    · simp only [christoffelVec, PiLp.toLp_apply, hk, ↓reduceDIte, PiLp.smul_apply,
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Fin.ext_iff, smul_eq_mul,
        neg_smul, PiLp.neg_apply]
      have hsum1 : ∑ l : Fin d, φ l x * gradient (φ l) x ⟨k.1, hk⟩ *
          (if n - d + l.1 = n - d + i.1 then (1 : ℝ) else 0) *
          (if n - d + l.1 = n - d + i.1 then 1 else 0) =
          φ i x * gradient (φ i) x ⟨k.1, hk⟩ := by
        rw [Finset.sum_eq_single i _ (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        · simp
        · intro l _ hli; simp [Fin.val_ne_of_ne hli]
      have hsum2 : ∑ a : Fin (n - d), gradient (φ i) x a *
          (if k.1 = a.1 then (1 : ℝ) else 0) = gradient (φ i) x ⟨k.1, hk⟩ := by
        rw [Finset.sum_eq_single (⟨k.1, hk⟩ : Fin (n - d)) _
            (fun hk' ↦ absurd (Finset.mem_univ _) hk')]
        · simp
        · intro a _ ha; simp [show k.1 ≠ a.1 from fun h ↦ ha (Fin.ext h.symm)]
      rw [hsum1, hsum2]
    · simp only [christoffelVec, PiLp.toLp_apply, hk, ↓reduceDIte, PiLp.smul_apply,
        WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, neg_smul, PiLp.neg_apply,
        multiWarpedBaseProj_single_fiber, inner_zero_right, zero_mul, add_zero, zero_div]
      rw [Finset.sum_eq_zero fun a _ ↦ by
        have hne : k.1 ≠ a.1 := by omega
        simp [Fin.ext_iff, hne], mul_zero, neg_zero]
  rw [hvec, multiWarpedConstField_apply, map_smul, map_sum]
  simp only [map_smul, multiWarpedBaseField_apply]; rfl

/-- Every fiber coordinate field `∂_{y_i}` is a Killing field on
`WithMetric (multiWarpedMetric ...)`. -/
theorem isKillingField_multiWarpedFiberField (i : Fin d) :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i) := by
  rw [(isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (M := WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))]
  refine ⟨contMDiff_multiWarpedFiberField i, fun p u ↦ ?_⟩
  let uVec := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p u
  have hu : u = multiWarpedConstField hd φ hφ_smooth hφ_pos uVec p := by
    simp [multiWarpedConstField_apply, uVec]
  have hfib_eq : multiWarpedFiberField hd φ hφ_smooth hφ_pos i =
      multiWarpedConstField hd φ hφ_smooth hφ_pos
        (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1) := rfl
  rw [hu, hfib_eq, leviCivitaConnection_multiWarped_constField, inner_multiWarpedConstField]
  let x := multiWarpedBaseProj hd p.ofWithMetric
  have hbase : ∑ a : Fin (n - d),
      christoffelVec hd φ x uVec (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1)
        ⟨a.1, by omega⟩ * uVec ⟨a.1, by omega⟩ =
      -φ i x * inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd uVec) *
        uVec ⟨n - d + i.1, by omega⟩ := by
    have hsum : ∑ a : Fin (n - d),
          christoffelVec hd φ x uVec (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1)
            ⟨a.1, by omega⟩ * uVec ⟨a.1, by omega⟩ =
        ∑ a : Fin (n - d),
          (-φ i x * gradient (φ i) x a * uVec ⟨n - d + i.1, by omega⟩) *
            uVec ⟨a.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [christoffelVec, PiLp.toLp_apply, a.2, ↓reduceDIte, Fin.eta]
      rw [Finset.sum_eq_single i _ (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      · simp
      · intro l _ hli
        have hne : l.1 ≠ i.1 := Fin.val_ne_of_ne hli
        simp [Fin.ext_iff, hne]
    rw [hsum, inner_gradient_baseProj_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hfib : ∑ j : Fin d,
      φ j x ^ 2 *
        christoffelVec hd φ x uVec (EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1)
          ⟨n - d + j.1, by omega⟩ * uVec ⟨n - d + j.1, by omega⟩ =
      φ i x * inner ℝ (gradient (φ i) x) (multiWarpedBaseProj hd uVec) *
        uVec ⟨n - d + i.1, by omega⟩ := by
    rw [Finset.sum_eq_single i _ (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    · have hnot : ¬ (n - d + i.1 < n - d) := by omega
      have hpos : φ i x ≠ 0 := (hφ_pos i x).ne'
      simp only [christoffelVec, PiLp.toLp_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
        multiWarpedBaseProj_single_fiber, inner_zero_right, zero_mul, add_zero, PiLp.single_apply,
        ↓reduceIte, mul_one]
      field_simp [hpos]
    · intro j _ hji
      have hnot : ¬ (n - d + j.1 < n - d) := by omega
      have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
      simp [christoffelVec, hnot, hne]
  change ∑ a : Fin (n - d), _ + ∑ j : Fin d, _ = 0
  rw [hbase, hfib]
  ring

/-- Every normalized fiber vector field `K_i = (φ_i(0))⁻¹ ∂_{y_i}` is a Killing field on
`WithMetric (multiWarpedMetric ...)`. -/
theorem isKillingField_multiWarpedKillingField (i : Fin d) :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos i) :=
  (isKillingField_multiWarpedFiberField i).const_smul (φ i 0)⁻¹

end LeviCivita

/-! ### 4. Riemann curvature and sectional curvature formulas -/

section Curvature

variable {n d : ℕ} {hd : d ≤ n}
  {φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ}
  {hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)} {hφ_pos : ∀ i x, 0 < φ i x}

/-- Vanishing of the Riemann curvature tensor on fiber coordinate fields:
`R(∂_{y_i}, ∂_{y_j}) ∂_{y_l} = 0` whenever `j ≠ l` and `i ≠ l` (in particular, when `i, j, l` are
mutually distinct). -/
theorem curvatureTensor_multiWarped_fiber_distinct {i j l : Fin d}
    (hjl : j ≠ l) (hil : i ≠ l)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))).curvatureTensor
      p
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j p)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos l p) = 0 := by
  let M := WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)
  let nabla := leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M
  rw [nabla.curvatureTensor_apply p (contMDiff_multiWarpedFiberField i)
      (contMDiff_multiWarpedFiberField j) (contMDiff_multiWarpedFiberField l),
    nabla.curvatureOperator_apply]
  have hj : (fun q : M ↦ nabla (multiWarpedFiberField hd φ hφ_smooth hφ_pos l) q
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j q)) = 0 :=
    funext fun q ↦ leviCivitaConnection_multiWarped_fiber_fiber_ne hjl q
  have hi : (fun q : M ↦ nabla (multiWarpedFiberField hd φ hφ_smooth hφ_pos l) q
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i q)) = 0 :=
    funext fun q ↦ leviCivitaConnection_multiWarped_fiber_fiber_ne hil q
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j) p = 0 :=
    mlieBracket_multiWarpedConstField _ _ p
  rw [hj, hi, hbr, nabla.isCovariantDerivativeOnUniv.zero (Set.mem_univ p), map_zero]
  simp only [zero_apply, sub_self]

/-- Vanishing of the Riemann curvature tensor on Killing fields:
`R(K_i, K_j) K_l = 0` whenever `j ≠ l` and `i ≠ l` (in particular, when `i, j, l` are mutually
distinct). -/
theorem curvatureTensor_multiWarped_distinct {i j l : Fin d}
    (hjl : j ≠ l) (hil : i ≠ l)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))).curvatureTensor
      p
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos i p)
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos j p)
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos l p) = 0 := by
  simp only [multiWarpedKillingField_apply, map_smul, LinearMap.smul_apply,
    curvatureTensor_multiWarped_fiber_distinct hjl hil p, smul_zero]

/-- Curvature formula `R(∂_{y_i}, ∂_{y_j}) ∂_{y_j}` for distinct fiber indices `i ≠ j`. -/
theorem curvatureTensor_multiWarped_fiber_self_pair {i j : Fin d} (hij : i ≠ j)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))).curvatureTensor
      p
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j p)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j p) =
      -(φ j (multiWarpedBaseProj hd p.ofWithMetric) /
          φ i (multiWarpedBaseProj hd p.ofWithMetric) *
          inner ℝ (gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric))
            (gradient (φ j) (multiWarpedBaseProj hd p.ofWithMetric))) •
        multiWarpedFiberField hd φ hφ_smooth hφ_pos i p := by
  let nabla := leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))
  let x := multiWarpedBaseProj hd p.ofWithMetric
  rw [nabla.curvatureTensor_apply p (contMDiff_multiWarpedFiberField i)
      (contMDiff_multiWarpedFiberField j) (contMDiff_multiWarpedFiberField j),
    nabla.curvatureOperator_apply]
  have hi : (fun q : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) ↦
      nabla (multiWarpedFiberField hd φ hφ_smooth hφ_pos j) q
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i q)) = 0 :=
    funext fun q ↦ leviCivitaConnection_multiWarped_fiber_fiber_ne hij q
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j) p = 0 :=
    mlieBracket_multiWarpedConstField _ _ p
  rw [hi, hbr, nabla.isCovariantDerivativeOnUniv.zero (Set.mem_univ p), map_zero]
  simp only [zero_apply, sub_zero]
  let coeff (a : Fin (n - d)) (y : EuclideanSpace ℝ (Fin (n - d))) : ℝ :=
    -(φ j y * gradient (φ j) y a)
  have hcoeff_diff (a : Fin (n - d)) : Differentiable ℝ (coeff a) := by
    have hgrad : Differentiable ℝ (gradient (φ j)) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ (φ j)) := (hφ_smooth j).fderiv_right (m := 1) (by simp)
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin (n - d)))).symm.toContinuousLinearMap.differentiable.comp
        (hfd.differentiable (by simp))
    exact ((hφ_smooth j).differentiable (by simp) |>.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).differentiable.comp hgrad)).neg
  let c (a : Fin (n - d)) (q : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) : ℝ :=
    coeff a (multiWarpedBaseProj hd q.ofWithMetric)
  have hc_diff (a : Fin (n - d)) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) (c a) p :=
    ((hcoeff_diff a).comp
        (multiWarpedBaseProj hd).differentiable).differentiableAt.mdifferentiableAt.comp p
      (WithMetric.hasMFDerivAt_ofWithMetric p).mdifferentiableAt
  have hderiv_c (a : Fin (n - d)) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (c a) p
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) = 0 := by
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ coeff a (multiWarpedBaseProj hd z)) ∘
        WithMetric.ofWithMetric) p (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) = 0
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun z ↦ coeff a (multiWarpedBaseProj hd z)) p.ofWithMetric
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          WithMetric.ofWithMetric p (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p))) = 0
    rw [tangentSpaceCastModel_mfderiv_ofWithMetric, multiWarpedFiberField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    have hfd := ((hcoeff_diff a _).hasFDerivAt.comp p.ofWithMetric
      (multiWarpedBaseProj hd).hasFDerivAt).fderiv
    change fderiv ℝ (coeff a ∘ multiWarpedBaseProj hd) p.ofWithMetric _ = 0
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, multiWarpedBaseProj_single_fiber, map_zero]
  have hdiag : (fun q : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) ↦
      nabla (multiWarpedFiberField hd φ hφ_smooth hφ_pos j) q
        (multiWarpedFiberField hd φ hφ_smooth hφ_pos j q)) =
      ∑ a : Fin (n - d), c a • multiWarpedBaseField hd φ hφ_smooth hφ_pos a := by
    funext q
    rw [leviCivitaConnection_multiWarped_fiber_fiber_self j q, Finset.smul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, neg_mul]
    rfl
  rw [hdiag, covariantDerivative_sum nabla.isCovariantDerivativeOnUniv (Set.mem_univ p) fun a _ ↦
      (hc_diff a).smul_section ((contMDiff_multiWarpedBaseField a).mdifferentiable (by simp) p)]
  simp only [sum_apply]
  have hterm (a : Fin (n - d)) :
      nabla (c a • multiWarpedBaseField hd φ hφ_smooth hφ_pos a) p
          (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p) =
        -(φ j x * gradient (φ j) x a * (gradient (φ i) x a / φ i x)) •
          multiWarpedFiberField hd φ hφ_smooth hφ_pos i p := by
    rw [CovariantDerivative.covariantDerivative_smul_section_apply nabla (hc_diff a)
        ((contMDiff_multiWarpedBaseField a).mdifferentiable (by simp) p),
      hderiv_c, zero_smul, add_zero, leviCivitaConnection_multiWarped_fiber_base, smul_smul]
    congr 1
    simp only [c, coeff, x]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_smul]
  congr 1
  have hdot : inner ℝ (gradient (φ i) x) (gradient (φ j) x) =
      ∑ a : Fin (n - d), gradient (φ i) x a * gradient (φ j) x a := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hdot, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Sectional curvature of the two-plane spanned by two distinct fiber coordinate fields
`∂_{y_i}, ∂_{y_j}` at any point `p`:
`sec(∂_{y_i}, ∂_{y_j})(p) = -⟪grad φ_i(x), grad φ_j(x)⟫ / (φ_i(x) φ_j(x))`. -/
theorem sectionalCurvature_multiWarped_fiber_eq {i j : Fin d} (hij : i ≠ j)
    (p : WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      p
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos i p)
      (multiWarpedFiberField hd φ hφ_smooth hφ_pos j p) =
      -inner ℝ (gradient (φ i) (multiWarpedBaseProj hd p.ofWithMetric))
          (gradient (φ j) (multiWarpedBaseProj hd p.ofWithMetric)) /
        (φ i (multiWarpedBaseProj hd p.ofWithMetric) *
          φ j (multiWarpedBaseProj hd p.ofWithMetric)) := by
  let x := multiWarpedBaseProj hd p.ofWithMetric
  have hpi : φ i x ≠ 0 := (hφ_pos i x).ne'
  have hpj : φ j x ≠ 0 := (hφ_pos j x).ne'
  rw [sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    curvatureTensor_multiWarped_fiber_self_pair hij p, real_inner_smul_left,
    inner_multiWarpedFiberField, inner_multiWarpedFiberField, inner_multiWarpedFiberField]
  simp only [↓reduceIte, hij]
  change -(φ j x / φ i x * inner ℝ (gradient (φ i) x) (gradient (φ j) x)) * φ i x ^ 2 /
      (φ i x ^ 2 * φ j x ^ 2 - 0 ^ 2) =
    -inner ℝ (gradient (φ i) x) (gradient (φ j) x) / (φ i x * φ j x)
  field_simp [hpi, hpj]
  ring

/-- Sectional curvature of the two-plane spanned by two distinct Killing fields `K_i, K_j` at the
origin `0`:
`sec(K_i(0), K_j(0)) = -⟪grad φ_i(0), grad φ_j(0)⟫ / (φ_i(0) φ_j(0))`. -/
theorem sectionalCurvature_multiWarped_eq {i j : Fin d} (hij : i ≠ j) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) 0)
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos i
        (WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) 0))
      (multiWarpedKillingField hd φ hφ_smooth hφ_pos j
        (WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) 0)) =
      -inner ℝ (gradient (φ i) 0) (gradient (φ j) 0) / (φ i 0 * φ j 0) := by
  let p0 := WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) 0
  have hci : (φ i 0)⁻¹ ≠ 0 := inv_ne_zero (hφ_pos i 0).ne'
  have hcj : (φ j 0)⁻¹ ≠ 0 := inv_ne_zero (hφ_pos j 0).ne'
  rw [multiWarpedKillingField_apply, multiWarpedKillingField_apply,
    sectionalCurvature_smul_smul _ _ p0 _ _ _ _ hci hcj,
    sectionalCurvature_multiWarped_fiber_eq hij p0]
  simp only [p0, map_zero]

end Curvature

/-! ### 5. Globally positive exponential warping helper -/

section ExpWarp

/-- Exponential positive warping function `expWarp c w x = c * exp(⟪w, x⟫ / c)`. For `c > 0`,
it is `C^∞` and strictly positive everywhere on `ℝᵐ`, with value `c` and gradient `w` at `0`. -/
@[expose]
def expWarp {m : ℕ} (c : ℝ) (w x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  c * Real.exp (inner ℝ w x / c)

/-- Definitional formula for `expWarp`. -/
theorem expWarp_def {m : ℕ} (c : ℝ) (w x : EuclideanSpace ℝ (Fin m)) :
    expWarp c w x = c * Real.exp (inner ℝ w x / c) :=
  rfl

/-- `expWarp c w` is `C^∞` everywhere on `EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_expWarp {m : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ∞ (expWarp c w) := by
  have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ w x / c) := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w).contDiff.div_const c
  exact contDiff_const.mul (Real.contDiff_exp.comp hlin)

/-- For `c > 0`, `expWarp c w x > 0` for every `x : EuclideanSpace ℝ (Fin m)`. -/
theorem expWarp_pos {m : ℕ} {c : ℝ} (hc : 0 < c) (w x : EuclideanSpace ℝ (Fin m)) :
    0 < expWarp c w x :=
  mul_pos hc (Real.exp_pos _)

/-- `expWarp c w` evaluates to `c` at `0`. -/
@[simp]
theorem expWarp_zero {m : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    expWarp c w 0 = c := by
  simp [expWarp]

/-- For `c ≠ 0`, the Fréchet derivative of `expWarp c w` at `0` is `⟪w, ·⟫`. -/
theorem fderiv_expWarp_zero {m : ℕ} {c : ℝ} (hc : c ≠ 0) (w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (expWarp c w) 0 = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ w x / c)
      (c⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w) 0 := by
    simpa only [div_eq_inv_mul, smul_eq_mul, smul_apply,
      InnerProductSpace.toDual_apply_apply] using
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w).hasFDerivAt.const_mul c⁻¹)
  have hexp : HasFDerivAt (expWarp c w)
      (c • (Real.exp (inner ℝ w (0 : EuclideanSpace ℝ (Fin m)) / c) •
        (c⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w))) 0 :=
    hlin.exp.const_mul c
  have hcoeff : c * Real.exp (inner ℝ w (0 : EuclideanSpace ℝ (Fin m)) / c) * c⁻¹ = 1 := by
    simp [hc]
  rw [smul_smul, smul_smul, hcoeff, one_smul] at hexp
  exact hexp.fderiv

/-- For `c ≠ 0`, the Euclidean gradient of `expWarp c w` at `0` is `w`. -/
theorem gradient_expWarp_zero {m : ℕ} {c : ℝ} (hc : c ≠ 0) (w : EuclideanSpace ℝ (Fin m)) :
    gradient (expWarp c w) 0 = w := by
  rw [gradient, fderiv_expWarp_zero hc w, LinearIsometryEquiv.symm_apply_apply]

end ExpWarp

/-! ### 6. Constant model-space Killing fields and isometric fiber slice embedding -/

section FiberSlice

/-- Every constant vector field on a finite-dimensional real inner-product space with its standard
flat metric is a Killing field. -/
theorem isKillingField_const_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (v : F) :
    IsKillingField 𝓘(ℝ, F) (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm v) := by
  let X : Π x : F, TangentSpace 𝓘(ℝ, F) x := fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm v
  change IsKillingField 𝓘(ℝ, F) X
  rw [(isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, F)) (M := F)).isKillingField_iff
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, F))]
  refine ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : F ↦ v)).2 contDiff_const,
    fun x u w ↦ ?_⟩
  have h0 (z : TangentSpace 𝓘(ℝ, F) x) : leviCivitaConnection 𝓘(ℝ, F) F X x z = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
    have hX : X = fun _ : F ↦ v := rfl
    rw [← (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply z, hX,
      leviCivitaConnection_eq_fderiv_model_space (differentiableAt_const v),
      fderiv_const_apply, zero_apply, map_zero]
  rw [h0 u, h0 w, inner_zero_left, inner_zero_right, neg_zero]

/-- Rescaled linear inclusion `ℝ^d →L[ℝ] ℝⁿ` sending `y` to `(0, fun i ↦ (φ i 0)⁻¹ * y i)`. -/
@[expose]
def multiWarpedFiberSliceLinear {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin n ↦
        if hj : n - d ≤ j.1 then
          (φ ⟨j.1 - (n - d), by have hjlt := j.isLt; omega⟩ 0)⁻¹ *
            y ⟨j.1 - (n - d), by have hjlt := j.isLt; omega⟩
        else 0
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

@[simp]
theorem multiWarpedFiberSliceLinear_apply_base {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (a : Fin (n - d)) :
    multiWarpedFiberSliceLinear hd φ y ⟨a.1, by omega⟩ = 0 := by
  have hnot : ¬ (n - d ≤ a.1) := by omega
  simp only [multiWarpedFiberSliceLinear, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hnot, ↓reduceDIte]

@[simp]
theorem multiWarpedFiberSliceLinear_apply_fiber {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    multiWarpedFiberSliceLinear hd φ y ⟨n - d + i.1, by omega⟩ = (φ i 0)⁻¹ * y i := by
  have hge : n - d ≤ n - d + i.1 := by omega
  have hidx : (⟨n - d + i.1 - (n - d), by have := i.isLt; omega⟩ : Fin d) = i :=
    Fin.ext (by dsimp only; omega)
  simp only [multiWarpedFiberSliceLinear, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hge, ↓reduceDIte, hidx]

@[simp]
theorem multiWarpedFiberSliceLinear_single {n d : ℕ} (hd : d ≤ n)
    (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ) (i : Fin d) :
    multiWarpedFiberSliceLinear hd φ (EuclideanSpace.single i 1) =
      (φ i 0)⁻¹ • EuclideanSpace.single (⟨n - d + i.1, by omega⟩ : Fin n) 1 := by
  apply WithLp.ofLp_injective
  ext j
  simp only [multiWarpedFiberSliceLinear, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  have hjlt := j.isLt
  by_cases hj : n - d ≤ j.1
  · simp only [hj, ↓reduceDIte]
    by_cases hji : j.1 = n - d + i.1
    · have hji' : j = ⟨n - d + i.1, by omega⟩ := Fin.ext hji
      simp [hji']
    · have hji' : j ≠ ⟨n - d + i.1, by omega⟩ := Fin.ne_of_val_ne hji
      have hidx_ne : (⟨j.1 - (n - d), by omega⟩ : Fin d) ≠ i := fun h ↦
        hji (by have := congrArg Fin.val h; dsimp only at this; omega)
      simp only [hidx_ne, hji', ↓reduceIte, mul_zero]
  · simp only [hj, ↓reduceDIte]
    have hne : j ≠ ⟨n - d + i.1, by omega⟩ := fun h ↦
      hj (by have := congrArg Fin.val h; dsimp only at this; omega)
    simp only [hne, ↓reduceIte, mul_zero]

variable {n d : ℕ} (hd : d ≤ n)
  (φ : Fin d → EuclideanSpace ℝ (Fin (n - d)) → ℝ)
  (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ_pos : ∀ i x, 0 < φ i x)

/-- The global `C^∞` isometric embedding of standard flat `EuclideanSpace ℝ (Fin d)` as the
rescaled `y`-fiber slice through `0` in `WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)`,
sending `y` to `(0, fun i ↦ (φ i 0)⁻¹ * y i)`. -/
@[expose]
def multiWarpedFiberSlice (y : EuclideanSpace ℝ (Fin d)) :
    WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) :=
  WithMetric.toWithMetric _ (multiWarpedFiberSliceLinear hd φ y)

variable {hd φ hφ_smooth hφ_pos}

@[simp]
theorem multiWarpedFiberSlice_zero :
    multiWarpedFiberSlice hd φ hφ_smooth hφ_pos 0 =
      WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) 0 := by
  simp [multiWarpedFiberSlice]

/-- Every point on `multiWarpedFiberSlice` has zero base projection. -/
@[simp]
theorem multiWarpedBaseProj_ofWithMetric_multiWarpedFiberSlice (y : EuclideanSpace ℝ (Fin d)) :
    multiWarpedBaseProj hd
        (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos y).ofWithMetric = 0 := by
  apply WithLp.ofLp_injective
  ext a
  simp [multiWarpedFiberSlice]

/-- `multiWarpedFiberSlice` is `C^∞`-smooth. -/
theorem contMDiff_multiWarpedFiberSlice :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos) :=
  WithMetric.contMDiff_toWithMetric.comp
    (multiWarpedFiberSliceLinear hd φ).contDiff.contMDiff

/-- The manifold differential of `multiWarpedFiberSlice` at any point `y` is given by
`multiWarpedFiberSliceLinear`. -/
theorem mfderiv_multiWarpedFiberSlice_apply (y : EuclideanSpace ℝ (Fin d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos) y v =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos y)).symm
        (multiWarpedFiberSliceLinear hd φ
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y v)) := by
  have hcomp : multiWarpedFiberSlice hd φ hφ_smooth hφ_pos =
      WithMetric.toWithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos) ∘
        multiWarpedFiberSliceLinear hd φ := rfl
  apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos y)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hcomp, mfderiv_comp_apply y
      (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
      (multiWarpedFiberSliceLinear hd φ).differentiableAt.mdifferentiableAt v]
  simp only [Function.comp_apply]
  rw [tangentSpaceCastModel_mfderiv_toWithMetric, (multiWarpedFiberSliceLinear hd φ).mfderiv_eq]
  rfl

/-- The differential of `multiWarpedFiberSlice` sends the `i`-th standard basis vector field of
`ℝᵈ` to the Killing field `K_i` along the slice. -/
@[simp]
theorem mfderiv_multiWarpedFiberSlice_single (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos) y
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y).symm
          (EuclideanSpace.single i 1)) =
      multiWarpedKillingField hd φ hφ_smooth hφ_pos i
        (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos y) := by
  rw [mfderiv_multiWarpedFiberSlice_apply, ContinuousLinearEquiv.apply_symm_apply,
    multiWarpedFiberSliceLinear_single, map_smul]
  rfl

/-- `multiWarpedFiberSlice` is a global `C^∞` isometric immersion of standard flat
`EuclideanSpace ℝ (Fin d)` into `WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)`. -/
theorem isIsometricImmersion_multiWarpedFiberSlice :
    IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos) := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨contMDiff_multiWarpedFiberSlice, fun y u v ↦ ?_⟩
  rw [WithMetric.inner_def, multiWarpedMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric, tangentSpaceCastModel_mfderiv_ofWithMetric,
    mfderiv_multiWarpedFiberSlice_apply, mfderiv_multiWarpedFiberSlice_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  let uVec := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y u
  let vVec := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y v
  simp only [multiWarpedFiberSliceLinear_apply_base, mul_zero, Finset.sum_const_zero, zero_add,
    multiWarpedBaseProj_ofWithMetric_multiWarpedFiberSlice,
    multiWarpedFiberSliceLinear_apply_fiber]
  have hsum : ∑ i : Fin d, φ i 0 ^ 2 * ((φ i 0)⁻¹ * uVec i) * ((φ i 0)⁻¹ * vVec i) =
      ∑ i : Fin d, uVec i * vVec i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : φ i 0 ≠ 0 := (hφ_pos i 0).ne'
    field_simp [hpi]
  have huv : inner ℝ u v = inner ℝ uVec vVec := rfl
  rw [hsum, huv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `multiWarpedFiberSlice` is a global `C^∞` isometric embedding of standard flat
`EuclideanSpace ℝ (Fin d)` into `WithMetric (multiWarpedMetric hd φ hφ_smooth hφ_pos)`. -/
theorem isIsometricEmbedding_multiWarpedFiberSlice :
    IsIsometricEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos) := by
  let leftInv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin d ↦ φ i 0 * p ⟨n - d + i.1, by omega⟩
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext i; simp [mul_add]
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext i; simp; ring }
  have hlinv : LeftInverse leftInv (multiWarpedFiberSliceLinear hd φ) := fun y ↦ by
    apply WithLp.ofLp_injective
    ext i
    have hpi : φ i 0 ≠ 0 := (hφ_pos i 0).ne'
    simp only [leftInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, multiWarpedFiberSliceLinear_apply_fiber]
    field_simp [hpi]
  have hemb_lin : Topology.IsEmbedding (multiWarpedFiberSliceLinear hd φ) :=
    hlinv.isEmbedding leftInv.continuous (multiWarpedFiberSliceLinear hd φ).continuous
  have hemb : Topology.IsEmbedding (multiWarpedFiberSlice hd φ hφ_smooth hφ_pos) := by
    have hcomp : multiWarpedFiberSlice hd φ hφ_smooth hφ_pos =
        ⇑(WithMetric.homeomorph (multiWarpedMetric hd φ hφ_smooth hφ_pos)).symm ∘
          multiWarpedFiberSliceLinear hd φ := funext fun _ ↦ by simp [multiWarpedFiberSlice]
    rw [hcomp]
    exact (WithMetric.homeomorph _).symm.isEmbedding.comp hemb_lin
  exact isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨isIsometricImmersion_multiWarpedFiberSlice, hemb⟩

end FiberSlice

end RiemannianGeometry

end
