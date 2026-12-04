/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Ricci Pinching and Willmore--Gauss--Bonnet Geometry of Surfaces in Three-Manifolds

Curvature-pinching predicates, three-dimensional Weyl--Schouten flatness criteria, pointwise and
integrated Willmore--Gauss--Bonnet identities for closed oriented surfaces in Riemannian
three-manifolds, and model-space sharpness witnesses, proved under standard Lean axioms.

## Main definitions

All public declarations live in `namespace PaperLib.Geometry.Riemannian`:
- `IsRicciNonneg`: nonnegative Ricci curvature `Ric(v, v) ≥ 0`.
- `IsRicciPinchedWith`: quantitative linear Ricci pinching `Ric ≥ ε R g` (`ε > 0`, `Ric ≥ 0`).
- `IsRicciPinched`: existential linear Ricci pinching.

## Main results

- `isRicciNonneg_def`, `isRicciNonneg_iff`, `IsRicciNonneg.apply`,
  `scalarCurvature_nonneg_of_isRicciNonneg`, `ricciTensor_le_scalarCurvature_mul_norm_sq`:
  Ricci nonnegativity and pointwise trace upper bound `Ric(v, v) ≤ R ‖v‖²`.
- `isRicciPinchedWith_def`, `isRicciPinchedWith_iff`, `IsRicciPinchedWith.pos`,
  `IsRicciPinchedWith.isRicciNonneg`, `IsRicciPinchedWith.le_ricciTensor`,
  `IsRicciPinchedWith.mono`, `one_le_finrank_of_scalarCurvature_pos`,
  `IsRicciPinchedWith.le_inv_finrank`, `IsRicciPinchedWith.le_one_div_three`,
  `isRicciPinched_def`, `isRicciPinched_iff`, `IsRicciPinched.isRicciNonneg`:
  basic pinching API and the dimensional threshold `ε ≤ 1 / n` at points of positive scalar
  curvature (`ε ≤ 1 / 3` in dimension `3`).
- `IsRicciNonneg.of_isLocalRiemannianIsometry`, `IsRicciPinchedWith.of_isLocalRiemannianIsometry`,
  `IsRicciPinched.of_isLocalRiemannianIsometry`, `IsRicciPinched.of_riemannianIsometry`,
  `isRicciNonneg_iff_of_riemannianIsometry`, `isRicciPinchedWith_iff_of_riemannianIsometry`,
  `isRicciPinched_iff_of_riemannianIsometry`: local and global Riemannian isometry invariance.
- `ricciTensor_eq_zero_iff_scalarCurvature_eq_zero_of_isRicciNonneg`,
  `curvatureTensor_eq_zero_iff_ricciTensor_eq_zero_of_finrank_eq_three`,
  `curvatureTensor_eq_zero_iff_scalar_eq_zero_of_finrank_three_isRicciNonneg`,
  `exists_ricciTensor_pos_of_isRicciPinched_not_flat`: 3D Weyl--Schouten flatness criteria and
  strict Ricci positivity on non-flat Ricci-pinched 3-manifolds.
- `sq_scalarMeanCurvature_eq_two_scalar_add_two_traceless_add_four_ricci_sub_ambient`,
  `integral_scalarCurvature_eq_four_pi_mul_deRhamEulerChar`, `willmore_gaussBonnet_identity`,
  `willmore_le_two_mul_integral_ricci_add_traceless_of_eulerChar_nonpos`,
  `eps_mul_sixteen_pi_sub_willmore_le_two_mul_integral_ricci_of_eulerChar_eq_two`:
  pointwise and integrated Willmore--Gauss--Bonnet identities and genus-stratified Willmore bounds.
- `isRicciPinchedWith_euclideanSpace`, `isRicciPinched_euclideanSpace_three`,
  `isRicciPinchedWith_sphere_three`, `not_isRicciPinchedWith_sphere_three_of_gt`,
  `isRicciNonneg_real_prod_sphere_two`, `not_isRicciPinched_real_prod_sphere_two`,
  `hyperbolic_three_pinching_ineq_not_isRicciNonneg`, `willmore_unit_sphere_two_eq_sixteen_pi`:
  model-space witnesses and sharpness counterexamples on `ℝ³`, `S³`, `ℝ × S²`, `ℍ³`, and
  `S² ↪ ℝ³`.

## References

- R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, *J. Differential Geom.*
  **17** (1982), no. 2, 255–306, `doi:10.4310/jdg/1214436922`.
- T. J. Willmore, *Riemannian Geometry*, Oxford University Press, 1993,
  `doi:10.1093/oso/9780198532538.001.0001`.
- P. Petersen, *Riemannian Geometry*, Springer, 1998, `doi:10.1007/978-1-4757-6434-5`.
- F. C. Marques and A. Neves, *Min-max theory and the Willmore conjecture*, *Ann. of Math.* (2)
  **179** (2014), no. 2, 683–782, `doi:10.4007/annals.2014.179.2.6`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Ricci nonnegativity, linear Ricci pinching, and isometric invariance -/

section RicciPinching

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth finite-dimensional Riemannian manifold `(M, g)` has **nonnegative Ricci curvature**
if `0 ≤ Ric(v, v)` for every point `x : M` and tangent vector `v ∈ T_x M`. -/
def IsRicciNonneg : Prop :=
  ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v

/-- A smooth finite-dimensional Riemannian manifold `(M, g)` is **Ricci-pinched with constant
`ε`** if `0 < ε`, `M` has nonnegative Ricci curvature, and `ε * R(x) * ‖v‖ ^ 2 ≤ Ric(v, v)` for
all `x : M` and `v ∈ T_x M`. -/
def IsRicciPinchedWith (ε : ℝ) : Prop :=
  0 < ε ∧ IsRicciNonneg I M ∧
    ∀ (x : M) (v : TangentSpace I x),
      ε * (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v

/-- A smooth finite-dimensional Riemannian manifold `(M, g)` is **Ricci-pinched** if it is
Ricci-pinched with some positive constant `ε`. -/
def IsRicciPinched : Prop :=
  ∃ ε : ℝ, IsRicciPinchedWith I M ε

variable {I M}

/-- Definitional unfolding of `IsRicciNonneg`. -/
theorem isRicciNonneg_def :
    IsRicciNonneg I M =
      ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rfl

/-- Characterization of `IsRicciNonneg` by pointwise nonnegativity of the Ricci quadratic form. -/
@[grind =]
theorem isRicciNonneg_iff :
    IsRicciNonneg I M ↔
      ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v :=
  Iff.rfl

/-- Evaluate `IsRicciNonneg` on a point `x` and tangent vector `v`. -/
theorem IsRicciNonneg.apply (h : IsRicciNonneg I M) (x : M) (v : TangentSpace I x) :
    0 ≤ (leviCivitaConnection I M).ricciTensor x v v :=
  h x v

/-- Under `IsRicciNonneg`, the scalar curvature is nonnegative at every point. -/
theorem scalarCurvature_nonneg_of_isRicciNonneg (h : IsRicciNonneg I M) (x : M) :
    0 ≤ (leviCivitaConnection I M).scalarCurvature x := by
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x
    (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ ↦ h x _

/-- **Pointwise Ricci-to-scalar trace bound**: if `Ric ≥ 0`, then `Ric(v, v) ≤ R(x) * ‖v‖ ^ 2` for
every `x : M` and `v ∈ T_x M`. -/
theorem ricciTensor_le_scalarCurvature_mul_norm_sq (h : IsRicciNonneg I M) (x : M)
    (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v v ≤
      (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : TangentSpace I x := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
    have hon : Orthonormal ℝ ((↑) : ({w} : Set (TangentSpace I x)) → TangentSpace I x) := by
      rw [orthonormal_iff_ite]
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      rw [mem_singleton_iff] at hu₁ hu₂
      subst hu₁ hu₂
      simp [hw_norm]
    obtain ⟨s, b, hsub, hb⟩ := hon.exists_orthonormalBasis_extension
    let i₀ : s := ⟨w, hsub (mem_singleton w)⟩
    have hbw : b i₀ = w := congrFun hb i₀
    have hw_le : (leviCivitaConnection I M).ricciTensor x w w ≤
        (leviCivitaConnection I M).scalarCurvature x := by
      rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b, ← hbw]
      exact Finset.single_le_sum (fun i _ ↦ h x (b i)) (Finset.mem_univ i₀)
    have hv_eq : v = ‖v‖ • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    calc (leviCivitaConnection I M).ricciTensor x v v
        = ‖v‖ ^ 2 * (leviCivitaConnection I M).ricciTensor x w w := by
            conv_lhs => rw [hv_eq]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring
      _ ≤ ‖v‖ ^ 2 * (leviCivitaConnection I M).scalarCurvature x :=
            mul_le_mul_of_nonneg_left hw_le (sq_nonneg ‖v‖)
      _ = (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 := mul_comm _ _

/-- Definitional unfolding of `IsRicciPinchedWith`. -/
theorem isRicciPinchedWith_def (ε : ℝ) :
    IsRicciPinchedWith I M ε =
      (0 < ε ∧ IsRicciNonneg I M ∧
        ∀ (x : M) (v : TangentSpace I x),
          ε * (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 ≤
            (leviCivitaConnection I M).ricciTensor x v v) := by
  rfl

/-- Characterization of `IsRicciPinchedWith`. -/
@[grind =]
theorem isRicciPinchedWith_iff {ε : ℝ} :
    IsRicciPinchedWith I M ε ↔
      0 < ε ∧ IsRicciNonneg I M ∧
        ∀ (x : M) (v : TangentSpace I x),
          ε * (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 ≤
            (leviCivitaConnection I M).ricciTensor x v v :=
  Iff.rfl

/-- The pinching constant of `IsRicciPinchedWith` is strictly positive. -/
theorem IsRicciPinchedWith.pos {ε : ℝ} (h : IsRicciPinchedWith I M ε) : 0 < ε :=
  h.1

/-- A manifold satisfying `IsRicciPinchedWith` has nonnegative Ricci curvature. -/
theorem IsRicciPinchedWith.isRicciNonneg {ε : ℝ} (h : IsRicciPinchedWith I M ε) :
    IsRicciNonneg I M :=
  h.2.1

/-- Pointwise pinching inequality `ε * R(x) * ‖v‖ ^ 2 ≤ Ric(v, v)` from `IsRicciPinchedWith`. -/
theorem IsRicciPinchedWith.le_ricciTensor {ε : ℝ} (h : IsRicciPinchedWith I M ε) (x : M)
    (v : TangentSpace I x) :
    ε * (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v :=
  h.2.2 x v

/-- Monotonicity of `IsRicciPinchedWith` upon decreasing the positive pinching constant. -/
theorem IsRicciPinchedWith.mono {ε₁ ε₂ : ℝ} (h : IsRicciPinchedWith I M ε₂)
    (hpos : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    IsRicciPinchedWith I M ε₁ := by
  refine ⟨hpos, h.isRicciNonneg, fun x v ↦ ?_⟩
  have hR : 0 ≤ (leviCivitaConnection I M).scalarCurvature x :=
    scalarCurvature_nonneg_of_isRicciNonneg h.isRicciNonneg x
  calc ε₁ * (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2
      ≤ ε₂ * (leviCivitaConnection I M).scalarCurvature x * ‖v‖ ^ 2 := by
          gcongr
    _ ≤ (leviCivitaConnection I M).ricciTensor x v v := h.le_ricciTensor x v

/-- Any manifold admitting a point of positive scalar curvature has dimension at least `1`. -/
theorem one_le_finrank_of_scalarCurvature_pos
    (hR : ∃ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x) :
    1 ≤ Module.finrank ℝ E := by
  obtain ⟨x, hx⟩ := hR
  by_contra h0
  have hdim : Module.finrank ℝ E ≤ 1 := by omega
  have hric := (leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one x hdim
  have hsc := (leviCivitaConnection I M).scalarCurvature_eq_zero_of_ricciTensor_eq_zero x hric
  linarith

/-- **Dimensional upper bound on the Ricci-pinching constant**: if `(M, g)` is Ricci-pinched with
constant `ε` and `R(x) > 0` at some point `x : M`, then `ε ≤ 1 / dim E` (with `1 ≤ dim E`). -/
theorem IsRicciPinchedWith.le_inv_finrank {ε : ℝ} (h : IsRicciPinchedWith I M ε)
    (hR : ∃ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x) :
    ε ≤ 1 / (Module.finrank ℝ E : ℝ) := by
  have hn1 : 1 ≤ Module.finrank ℝ E := one_le_finrank_of_scalarCurvature_pos hR
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn1
  obtain ⟨x, hx⟩ := hR
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (ε * (leviCivitaConnection I M).scalarCurvature x * ‖b i‖ ^ 2) ≤
      ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
    Finset.sum_le_sum fun i _ ↦ h.le_ricciTensor x (b i)
  rw [← (leviCivitaConnection I M).scalarCurvature_eq_sum x b] at hsum
  simp only [b.orthonormal.1, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul] at hsum
  rw [le_div_iff₀ hn_pos]
  nlinarith

/-- In dimension `3`, any manifold satisfying `IsRicciPinchedWith I M ε` with positive scalar
curvature somewhere satisfies `ε ≤ 1 / 3`. -/
theorem IsRicciPinchedWith.le_one_div_three {ε : ℝ} (h : IsRicciPinchedWith I M ε)
    (hdim : Module.finrank ℝ E = 3)
    (hR : ∃ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x) :
    ε ≤ 1 / 3 := by
  simpa [hdim] using h.le_inv_finrank hR

/-- Definitional unfolding of `IsRicciPinched`. -/
theorem isRicciPinched_def :
    IsRicciPinched I M = ∃ ε : ℝ, IsRicciPinchedWith I M ε := by
  rfl

/-- Characterization of `IsRicciPinched`. -/
@[grind =]
theorem isRicciPinched_iff :
    IsRicciPinched I M ↔ ∃ ε : ℝ, IsRicciPinchedWith I M ε :=
  Iff.rfl

/-- Every Ricci-pinched manifold has nonnegative Ricci curvature. -/
theorem IsRicciPinched.isRicciNonneg (h : IsRicciPinched I M) : IsRicciNonneg I M := by
  obtain ⟨_, hε⟩ := h
  exact hε.isRicciNonneg

section IsometryTransfer

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Nonnegative Ricci curvature pulls back along any local Riemannian isometry `f : M → N`. -/
theorem IsRicciNonneg.of_isLocalRiemannianIsometry {f : M → N} (hN : IsRicciNonneg J N)
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) :
    IsRicciNonneg I M := fun x v ↦ by
  rw [← hf.ricciTensor_mfderiv x v v]
  exact hN (f x) (mfderiv I J f x v)

/-- Quantitative Ricci pinching with constant `ε` pulls back along any local Riemannian isometry
`f : M → N`. -/
theorem IsRicciPinchedWith.of_isLocalRiemannianIsometry {ε : ℝ} {f : M → N}
    (hN : IsRicciPinchedWith J N ε) (hf : TauCeti.IsLocalRiemannianIsometry I J f) :
    IsRicciPinchedWith I M ε := by
  refine ⟨hN.pos, hN.isRicciNonneg.of_isLocalRiemannianIsometry hf, fun x v ↦ ?_⟩
  have hnorm : ‖mfderiv I J f x v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hf.inner_mfderiv]
  rw [← hf.ricciTensor_mfderiv x v v, ← hf.scalarCurvature_map x, ← hnorm]
  exact hN.le_ricciTensor (f x) (mfderiv I J f x v)

/-- Ricci pinching pulls back along any local Riemannian isometry `f : M → N`. -/
theorem IsRicciPinched.of_isLocalRiemannianIsometry {f : M → N} (hN : IsRicciPinched J N)
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) :
    IsRicciPinched I M := by
  obtain ⟨ε, hε⟩ := hN
  exact ⟨ε, hε.of_isLocalRiemannianIsometry hf⟩

/-- Ricci pinching transfers along a global Riemannian isometry `Φ : M → N`. -/
theorem IsRicciPinched.of_riemannianIsometry (hN : IsRicciPinched J N)
    (Φ : TauCeti.RiemannianIsometry I J M N) :
    IsRicciPinched I M :=
  hN.of_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry

/-- Nonnegative Ricci curvature is invariant under global Riemannian isometries. -/
theorem isRicciNonneg_iff_of_riemannianIsometry (Φ : TauCeti.RiemannianIsometry I J M N) :
    IsRicciNonneg I M ↔ IsRicciNonneg J N :=
  ⟨fun hM ↦ hM.of_isLocalRiemannianIsometry Φ.symm.isLocalRiemannianIsometry,
    fun hN ↦ hN.of_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry⟩

/-- Quantitative Ricci pinching is invariant under global Riemannian isometries. -/
theorem isRicciPinchedWith_iff_of_riemannianIsometry (Φ : TauCeti.RiemannianIsometry I J M N)
    (ε : ℝ) :
    IsRicciPinchedWith I M ε ↔ IsRicciPinchedWith J N ε :=
  ⟨fun hM ↦ hM.of_isLocalRiemannianIsometry Φ.symm.isLocalRiemannianIsometry,
    fun hN ↦ hN.of_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry⟩

/-- Ricci pinching is invariant under global Riemannian isometries. -/
theorem isRicciPinched_iff_of_riemannianIsometry (Φ : TauCeti.RiemannianIsometry I J M N) :
    IsRicciPinched I M ↔ IsRicciPinched J N :=
  ⟨fun hM ↦ hM.of_riemannianIsometry Φ.symm, fun hN ↦ hN.of_riemannianIsometry Φ⟩

end IsometryTransfer

/-! ### 2. Three-dimensional flatness equivalence and strict Ricci positivity -/

/-- On a smooth finite-dimensional Riemannian manifold with `Ric ≥ 0`, the Ricci tensor vanishes at
`x` if and only if the scalar curvature vanishes at `x`. -/
theorem ricciTensor_eq_zero_iff_scalarCurvature_eq_zero_of_isRicciNonneg
    (h : IsRicciNonneg I M) (x : M) :
    (leviCivitaConnection I M).ricciTensor x = 0 ↔
      (leviCivitaConnection I M).scalarCurvature x = 0 := by
  refine ⟨(leviCivitaConnection I M).scalarCurvature_eq_zero_of_ricciTensor_eq_zero x, fun hsc ↦ ?_⟩
  have hdiag (w : TangentSpace I x) : (leviCivitaConnection I M).ricciTensor x w w = 0 := by
    have hle := ricciTensor_le_scalarCurvature_mul_norm_sq h x w
    have hge := h x w
    rw [hsc, zero_mul] at hle
    linarith
  have hsymm := CovariantDerivative.IsMetricCompatible.ricciTensor_comm
    (cov := leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection (M := M) I)
    (torsion_leviCivitaConnection_eq_zero (M := M) I) x
  ext u v
  have hpol : (leviCivitaConnection I M).ricciTensor x (u + v) (u + v) =
      (leviCivitaConnection I M).ricciTensor x u u +
        2 * (leviCivitaConnection I M).ricciTensor x u v +
        (leviCivitaConnection I M).ricciTensor x v v := by
    simp only [map_add, LinearMap.add_apply, hsymm v u]
    ring
  rw [hdiag (u + v), hdiag u, hdiag v] at hpol
  simp only [LinearMap.zero_apply]
  linarith

/-- **Three-dimensional Weyl--Schouten flatness criterion**: on a smooth 3-dimensional Riemannian
manifold, the Riemann curvature tensor vanishes at `x` if and only if the Ricci tensor vanishes at
`x`. -/
theorem curvatureTensor_eq_zero_iff_ricciTensor_eq_zero_of_finrank_eq_three
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x = 0 ↔
      (leviCivitaConnection I M).ricciTensor x = 0 := by
  refine ⟨(leviCivitaConnection I M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x,
    fun hric ↦ ?_⟩
  rw [CovariantDerivative.curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero]
  have htx : Module.finrank ℝ (TangentSpace I x) = 3 :=
    (TauCeti.finrank_tangentSpace (I := I) x).trans hdim
  refine ⟨CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three
    (cov := leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection (M := M) I) x htx,
    ?_⟩
  have hsc := (leviCivitaConnection I M).scalarCurvature_eq_zero_of_ricciTensor_eq_zero x hric
  ext u v
  simp [hric, hsc]

/-- On a smooth 3-dimensional Riemannian manifold with `Ric ≥ 0`, the Riemann curvature tensor
vanishes at `x` if and only if the scalar curvature vanishes at `x`. -/
theorem curvatureTensor_eq_zero_iff_scalar_eq_zero_of_finrank_three_isRicciNonneg
    (hdim : Module.finrank ℝ E = 3) (h : IsRicciNonneg I M) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x = 0 ↔
      (leviCivitaConnection I M).scalarCurvature x = 0 :=
  (curvatureTensor_eq_zero_iff_ricciTensor_eq_zero_of_finrank_eq_three hdim x).trans
    (ricciTensor_eq_zero_iff_scalarCurvature_eq_zero_of_isRicciNonneg h x)

/-- **Strict Ricci positivity on non-flat Ricci-pinched 3-manifolds**: if `(M, g)` is a smooth
3-dimensional Ricci-pinched manifold that is not flat, then there exists a point `p : M` where
`0 < R(p)` and `0 < Ric_p(v, v)` for every nonzero `v ∈ T_p M`. -/
theorem exists_ricciTensor_pos_of_isRicciPinched_not_flat
    (hdim : Module.finrank ℝ E = 3) (h : IsRicciPinched I M)
    (hflat : ∃ x : M, (leviCivitaConnection I M).curvatureTensor x ≠ 0) :
    ∃ p : M, 0 < (leviCivitaConnection I M).scalarCurvature p ∧
      ∀ v : TangentSpace I p, v ≠ 0 → 0 < (leviCivitaConnection I M).ricciTensor p v v := by
  obtain ⟨ε, hε⟩ := h
  obtain ⟨p, hp_curv⟩ := hflat
  have hp_iff :=
    curvatureTensor_eq_zero_iff_scalar_eq_zero_of_finrank_three_isRicciNonneg
      hdim hε.isRicciNonneg p
  have hp_ne : (leviCivitaConnection I M).scalarCurvature p ≠ 0 := fun h0 ↦
    hp_curv (hp_iff.mpr h0)
  have hp_nonneg : 0 ≤ (leviCivitaConnection I M).scalarCurvature p :=
    scalarCurvature_nonneg_of_isRicciNonneg hε.isRicciNonneg p
  have hp_pos : 0 < (leviCivitaConnection I M).scalarCurvature p :=
    lt_of_le_of_ne hp_nonneg hp_ne.symm
  refine ⟨p, hp_pos, fun v hv ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hpinch := hε.le_ricciTensor p v
  have hpos_lhs : 0 < ε * (leviCivitaConnection I M).scalarCurvature p * ‖v‖ ^ 2 :=
    mul_pos (mul_pos hε.pos hp_pos) hv_pos
  linarith

end RicciPinching

/-! ### 3. Pointwise and integrated Willmore--Gauss--Bonnet identities -/

section WillmoreGaussBonnet

/-- **Pointwise 2D-in-3D squared mean curvature identity**: for a `C³` isometric immersion
`φ : S → M` from a smooth boundaryless Riemannian 2-manifold into a smooth Riemannian 3-manifold
with unit normal `ν` at `x`,
`H(x)² = 2 R_S(x) + 2 |h̊(x)|² + 4 Ric_M(ν, ν) - 2 R_M(φ x)`. -/
theorem sq_scalarMeanCurvature_eq_two_scalar_add_two_traceless_add_four_ricci_sub_ambient
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [T2Space S] [I_S.Boundaryless]
    [IsManifold I_S ∞ S] [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    {φ : S → M} (hφ : IsIsometricImmersion I_S I_M 3 φ)
    (hdim_S : Module.finrank ℝ E_S = 2) (hdim_M : Module.finrank ℝ E_M = 3)
    (x : S) {ν : TangentSpace I_M (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_S I_M φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (scalarMeanCurvature I_S I_M φ x ν) ^ 2 =
      2 * (leviCivitaConnection I_S S).scalarCurvature x +
        2 * tracelessSecondFundamentalFormNormSq I_S I_M φ x ν +
        4 * (leviCivitaConnection I_M M).ricciTensor (φ x) ν ν -
        2 * (leviCivitaConnection I_M M).scalarCurvature (φ x) := by
  have hcodim : Module.finrank ℝ E_M = Module.finrank ℝ E_S + 1 := by omega
  have hd : 1 ≤ Module.finrank ℝ E_S := by omega
  have hgauss := scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq
    hφ x hcodim hν_mem hν_norm
  have hpyth := scalarSecondFundamentalFormNormSq_eq_traceless_add (I_M := I_S) (I_N := I_M)
    φ x hd ν
  rw [hdim_S, Nat.cast_ofNat] at hpyth
  linarith

/-- **Scalar-curvature Gauss--Bonnet theorem on closed oriented surfaces**: on any closed oriented
smooth Riemannian 2-manifold `S` modeled on `𝓡 2`,
`∫ x, R_S(x) dμ_S = 4 * π * χ_dR(S)`. -/
theorem integral_scalarCurvature_eq_four_pi_mul_deRhamEulerChar
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [IsManifold (𝓡 2) ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2)) :
    ∫ x, (leviCivitaConnection (𝓡 2) S).scalarCurvature x ∂TauCeti.riemannianVolume (𝓡 2) S =
      4 * Real.pi * (TauCeti.deRhamEulerChar (𝓡 2) S : ℝ) := by
  have : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * 1))) = 2 * 1 :=
    finrank_euclideanSpace_fin
  have hcgb := TauCeti.chernGaussBonnet_euclidean (M := S) (r := 1) le_rfl o hdim
  have hdens : TauCeti.chernGaussBonnetDensity (𝓡 (2 * 1)) S 1 hdim =
      fun x ↦ (leviCivitaConnection (𝓡 2) S).scalarCurvature x / (4 * Real.pi) :=
    funext fun x ↦ TauCeti.chernGaussBonnetDensity_one (I := 𝓡 2) (M := S) hdim x
  rw [hdens, MeasureTheory.integral_div] at hcgb
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (div_eq_iff h4pi).mp hcgb |>.trans (mul_comm _ _)

section RegularityHelpers

private theorem isContinuousRiemannianBundle_of_contMDiff
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)] :
    IsContinuousRiemannianBundle E_M (fun y : M ↦ TangentSpace I_M y) := by
  obtain ⟨g, hg_sm, hg⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle I_M ∞ E_M
      (fun y : M ↦ TangentSpace I_M y)).exists_contMDiff
  exact ⟨g, hg_sm.continuous, hg⟩

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]

/-- Along a smooth map `φ : S → M` and a continuous vector field `ν` over `φ`, the quadratic Ricci
evaluation `x ↦ Ric_M(ν x, ν x)` is continuous. -/
private theorem continuous_ricciTensor_along [T2Space M] {φ : S → M} (hφ : ContMDiff I_S I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M)) :
    Continuous fun x : S ↦ (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) := by
  let _ : IsContinuousRiemannianBundle E_M (fun y : M ↦ TangentSpace I_M y) :=
    isContinuousRiemannianBundle_of_contMDiff (I_M := I_M)
  let _ : IsManifold I_M (∞ + 1) M := by simpa using (inferInstance : IsManifold I_M ∞ M)
  rw [continuous_iff_continuousAt]
  intro x₀
  let a := φ x₀
  have ha_chart : a ∈ (chartAt H_M a).source := mem_chart_source H_M a
  have ha_base : a ∈ (trivializationAt E_M (TangentSpace I_M) a).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) a
  have hφ_nhds : ∀ᶠ x in 𝓝 x₀, φ x ∈ (chartAt H_M a).source :=
    hφ.continuous.continuousAt.preimage_mem_nhds ((chartAt H_M a).open_source.mem_nhds ha_chart)
  let c : Fin (Module.finrank ℝ E_M) → S → ℝ := fun i x ↦
    inner ℝ (Riemannian.Tensor.chartDualFrame (I := I_M) a i (φ x)) (ν x)
  have hc_cont (i : Fin (Module.finrank ℝ E_M)) : ContinuousAt (c i) x₀ := by
    have hdual : ContinuousAt (fun x : S ↦
        (⟨φ x, Riemannian.Tensor.chartDualFrame (I := I_M) a i (φ x)⟩ : TangentBundle I_M M))
        x₀ :=
      (Riemannian.Tensor.contMDiffAt_chartDualFrame (I := I_M) (n := ∞) a ha_base i).continuousAt
        |>.comp hφ.continuous.continuousAt
    exact ContinuousAt.inner_bundle (F := E_M) (E := fun y : M ↦ TangentSpace I_M y)
      hdual hν_cont.continuousAt
  have hric_cont (i j : Fin (Module.finrank ℝ E_M)) : ContinuousAt (fun x : S ↦
      (leviCivitaConnection I_M M).ricciTensor (φ x)
        (Riemannian.Tensor.chartLocalFrame (I := I_M) a i (φ x))
        (Riemannian.Tensor.chartLocalFrame (I := I_M) a j (φ x))) x₀ :=
    (((leviCivitaConnection I_M M).contMDiffOn_ricciTensor_chartLocalFrame a i j).contMDiffAt
      ((chartAt H_M a).open_source.mem_nhds ha_chart)).continuousAt.comp
      hφ.continuous.continuousAt
  have hsum_cont : ContinuousAt (fun x : S ↦
      ∑ i, ∑ j, c i x * c j x *
        (leviCivitaConnection I_M M).ricciTensor (φ x)
          (Riemannian.Tensor.chartLocalFrame (I := I_M) a i (φ x))
          (Riemannian.Tensor.chartLocalFrame (I := I_M) a j (φ x))) x₀ :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((hc_cont i).mul (hc_cont j)).mul (hric_cont i j)
  refine hsum_cont.congr ?_
  filter_upwards [hφ_nhds] with x hx
  have hexp := (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := I_M) a hx (ν x)).1
  conv_rhs => rw [← hexp]
  simp only [c, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable [IsManifold I_S ∞ S]

private theorem alongCurve_eq_symmL_fixed_chart
    {φ : S → M} (hφ : ContMDiff I_S I_M ∞ φ) (a : M)
    {W₀ : Set S} (hW₀_open : IsOpen W₀) (hW₀_chart : ∀ y ∈ W₀, φ y ∈ (chartAt H_M a).source)
    {V : Π y : S, TangentSpace I_S y}
    (hV : ContMDiffOn I_S I_S.tangent ∞ (T% V) W₀)
    {y : S} (hy : y ∈ W₀)
    {γ : ℝ → S} {t : ℝ} (hγt : γ t = y) (u : TangentSpace I_S y)
    (hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ t)
    (hu_heq : HEq (curveVelocity I_S γ t) u) :
    let e_a := trivializationAt E_M (TangentSpace I_M) a
    let ψ_a : S → E_M := extChartAt I_M a ∘ φ
    let Γ_a := christoffelMap (Module.finBasis ℝ E_M)
      ((leviCivitaConnection I_M M).isCovariantDerivativeOn (s := e_a.baseSet))
    alongCurve (leviCivitaConnection I_M M) (φ ∘ γ)
        (fun r ↦ mfderiv I_S I_M φ (γ r) (V (γ r))) t =
      e_a.symmL ℝ (φ y)
        (mvfderiv I_S (fun z ↦ mvfderiv I_S ψ_a z (V z)) y u +
          Γ_a (φ y) (mvfderiv I_S ψ_a y (V y)) (mvfderiv I_S ψ_a y u)) := by
  rcases hγt with rfl
  rcases heq_iff_eq.mp hu_heq with rfl
  intro e_a ψ_a Γ_a
  have hy_chart : φ (γ t) ∈ (chartAt H_M a).source := hW₀_chart (γ t) hy
  have hy_base : (φ ∘ γ) t ∈ e_a.baseSet := by
    simpa only [e_a, Function.comp_apply, TangentBundle.trivializationAt_baseSet] using hy_chart
  have hV_md : MDiffAt (T% V) (γ t) :=
    ((hV (γ t) hy).contMDiffAt (hW₀_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have hφ_C2 : ContMDiffAt I_S I_M 2 φ (γ t) := (hφ.of_le (by simp)) (γ t)
  have hφγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (φ ∘ γ) t :=
    ((hφ (γ t)).mdifferentiableAt (by simp)).comp t hγ_diff
  have hV_coord_self : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E_M) (φ ∘ γ) (fun r ↦ mfderiv I_S I_M φ (γ r) (V (γ r))) ((φ ∘ γ) t))
      t := by
    have hVc := differentiableAt_sectionCoord γ (fun r ↦ V (γ r)) (hV_md.comp t hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_S (TangentSpace I_S) (γ t))
    exact hφ_C2.differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hVc
  have hchart := CovariantDerivative.symmL_alongCurveInChartWithin (leviCivitaConnection I_M M)
    (s := univ) (φ ∘ γ) (fun r ↦ mfderiv I_S I_M φ (γ r) (V (γ r))) hy_base
    hφγ_diff.mdifferentiableWithinAt hV_coord_self.differentiableWithinAt
  rw [alongCurveWithin_univ] at hchart
  rw [← hchart]
  congr 1
  have hnear_W₀ : ∀ᶠ z in 𝓝 (γ t), z ∈ W₀ := hW₀_open.mem_nhds hy
  have h_eq : ∀ᶠ z in 𝓝 (γ t), ∀ w : TangentSpace I_S z,
      e_a.continuousLinearMapAt ℝ (φ z) (mfderiv I_S I_M φ z w) = mvfderiv I_S ψ_a z w := by
    filter_upwards [hnear_W₀] with z hz w
    have hz_chart : φ z ∈ (chartAt H_M a).source := hW₀_chart z hz
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hz_chart]
    exact (mfderiv_comp_apply z (mdifferentiableAt_extChartAt hz_chart)
      ((hφ z).mdifferentiableAt (by simp)) w).symm
  have hsec_eq : sectionCoord ℝ (F := E_M) (φ ∘ γ)
      (fun r ↦ mfderiv I_S I_M φ (γ r) (V (γ r))) a =ᶠ[𝓝 t]
      fun r ↦ mvfderiv I_S ψ_a (γ r) (V (γ r)) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually h_eq] with r hr
    rw [sectionCoord_apply]
    exact hr (V (γ r))
  have hψ_C2 : ContMDiffAt I_S 𝓘(ℝ, E_M) 2 ψ_a (γ t) :=
    (contMDiffAt_extChartAt' (I := I_M) (n := 2) hy_chart).comp (γ t) hφ_C2
  have hψV_diff : MDiffAt (fun z ↦ mvfderiv I_S ψ_a z (V z)) (γ t) := by
    have : IsManifold I_S (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply hψ_C2 (by simp) hV_md
  have hderiv_sec : HasDerivAt
      (sectionCoord ℝ (F := E_M) (φ ∘ γ) (fun r ↦ mfderiv I_S I_M φ (γ r) (V (γ r))) a)
      (mvfderiv I_S (fun z ↦ mvfderiv I_S ψ_a z (V z)) (γ t) (curveVelocity I_S γ t)) t :=
    (hasDerivAt_comp_curve hψV_diff (hasMFDerivAt_curveVelocity hγ_diff)).congr_of_eventuallyEq
      hsec_eq
  have hderiv_chart : HasDerivAt (extChartAt I_M a ∘ (φ ∘ γ))
      (mvfderiv I_S ψ_a (γ t) (curveVelocity I_S γ t)) t := by
    simpa only [Function.comp_def, ψ_a] using
      hasDerivAt_comp_curve (hψ_C2.mdifferentiableAt (by norm_num))
        (hasMFDerivAt_curveVelocity hγ_diff)
  rw [alongCurveInChartWithin_apply, derivWithin_univ, derivWithin_univ,
    hderiv_sec.deriv, hderiv_chart.deriv, sectionCoord_apply, Function.comp_apply,
    h_eq.self_of_nhds (V (γ t))]

variable [FiniteDimensional ℝ E_S] [T2Space S] [I_S.Boundaryless]
  [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]

/-- Fixed-chart formula for `ambientCovDerivAlong` over an open neighborhood `W₀` mapped into the
ambient chart around `a`. -/
private theorem ambientCovDerivAlong_eq_symmL_fixed_chart
    {φ : S → M} (hφ : ContMDiff I_S I_M ∞ φ) (a : M)
    {W₀ : Set S} (hW₀_open : IsOpen W₀) (hW₀_chart : ∀ y ∈ W₀, φ y ∈ (chartAt H_M a).source)
    {U V : Π y : S, TangentSpace I_S y}
    (hV : ContMDiffOn I_S I_S.tangent ∞ (T% V) W₀)
    {y : S} (hy : y ∈ W₀) :
    let e_a := trivializationAt E_M (TangentSpace I_M) a
    let ψ_a : S → E_M := extChartAt I_M a ∘ φ
    let Γ_a := christoffelMap (Module.finBasis ℝ E_M)
      ((leviCivitaConnection I_M M).isCovariantDerivativeOn (s := e_a.baseSet))
    ambientCovDerivAlong I_S I_M φ V y (U y) =
      e_a.symmL ℝ (φ y)
        (mvfderiv I_S (fun z ↦ mvfderiv I_S ψ_a z (V z)) y (U y) +
          Γ_a (φ y) (mvfderiv I_S ψ_a y (V y)) (mvfderiv I_S ψ_a y (U y))) := by
  set γ := maximalGeodesic I_S S y (U y)
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic y (U y)
  have hs_nhds : geodesicInterval I_S S y (U y) ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hu_heq : HEq (curveVelocity I_S γ 0) (U y) := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  rw [ambientCovDerivAlong_def]
  exact alongCurve_eq_symmL_fixed_chart hφ a hW₀_open hW₀_chart hV hy
    (maximalGeodesic_zero y (U y)) (U y) hγ_diff hu_heq

/-- For a `C^∞` isometric immersion `φ : S → M`, a continuous normal vector field `ν` along `φ`,
and `C^∞` local sections `U, V` on an open neighborhood `W` of `x₀`, the scalar second fundamental
form evaluation `y ↦ A_{ν y}(U y, V y)` is continuous at `x₀`. -/
private theorem continuousAt_scalarSecondFundamentalForm_sections
    {φ : S → M} (hφ : IsIsometricImmersion I_S I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M))
    (hν_mem : ∀ x, ν x ∈ (LinearMap.range (mfderiv I_S I_M φ x).toLinearMap)ᗮ)
    {W : Set S} (hW_open : IsOpen W) {x₀ : S} (hx₀ : x₀ ∈ W)
    {U V : Π y : S, TangentSpace I_S y}
    (hU : ContMDiffOn I_S I_S.tangent ∞ (T% U) W)
    (hV : ContMDiffOn I_S I_S.tangent ∞ (T% V) W) :
    ContinuousAt (fun y : S ↦ scalarSecondFundamentalForm I_S I_M φ y (ν y) (U y) (V y)) x₀ := by
  let _ : IsContinuousRiemannianBundle E_M (fun y : M ↦ TangentSpace I_M y) :=
    isContinuousRiemannianBundle_of_contMDiff (I_M := I_M)
  let _ : IsManifold I_M (∞ + 1) M := by simpa using (inferInstance : IsManifold I_M ∞ M)
  have hφ2 : IsIsometricImmersion I_S I_M 2 φ := hφ.of_le (by simp)
  let a := φ x₀
  let e_a := trivializationAt E_M (TangentSpace I_M) a
  let b := Module.finBasis ℝ E_M
  let W₀ : Set S := W ∩ φ ⁻¹' (chartAt H_M a).source
  have hW₀_open : IsOpen W₀ :=
    hW_open.inter ((chartAt H_M a).open_source.preimage hφ.contMDiff.continuous)
  have hx₀_W₀ : x₀ ∈ W₀ := ⟨hx₀, mem_chart_source H_M a⟩
  let ψ_a : S → E_M := extChartAt I_M a ∘ φ
  let Γ_a := christoffelMap b
    ((leviCivitaConnection I_M M).isCovariantDerivativeOn (s := e_a.baseSet))
  have hψ_sm : ContMDiffOn I_S 𝓘(ℝ, E_M) ∞ ψ_a W₀ := fun y hy ↦
    ((contMDiffAt_extChartAt' (I := I_M) (n := ∞) hy.2).comp y
      (hφ.contMDiff y)).contMDiffWithinAt
  have hUW₀ : ContMDiffOn I_S I_S.tangent ∞ (T% U) W₀ := hU.mono inter_subset_left
  have hVW₀ : ContMDiffOn I_S I_S.tangent ∞ (T% V) W₀ := hV.mono inter_subset_left
  have hdV : ContMDiffOn I_S 𝓘(ℝ, E_M) ∞ (fun z ↦ mvfderiv I_S ψ_a z (V z)) W₀ :=
    hψ_sm.contMDiffOn_mvfderiv_apply hW₀_open hVW₀ (by simp)
  have hdU : ContMDiffOn I_S 𝓘(ℝ, E_M) ∞ (fun z ↦ mvfderiv I_S ψ_a z (U z)) W₀ :=
    hψ_sm.contMDiffOn_mvfderiv_apply hW₀_open hUW₀ (by simp)
  have hddV : ContMDiffOn I_S 𝓘(ℝ, E_M) ∞
      (fun y ↦ mvfderiv I_S (fun z ↦ mvfderiv I_S ψ_a z (V z)) y (U y)) W₀ :=
    hdV.contMDiffOn_mvfderiv_apply hW₀_open hUW₀ (by simp)
  have hΓ_sm : ContMDiffOn I_M 𝓘(ℝ, E_M →L[ℝ] E_M →L[ℝ] E_M) ∞ Γ_a e_a.baseSet :=
    CovariantDerivative.contMDiffOn_christoffelMap_leviCivitaConnection (I := I_M) (M := M)
      (n := ∞) (m := ∞) (k := ∞) b (by simp) (by simp)
  have hΓ_at : ContinuousAt (fun y : S ↦ Γ_a (φ y)) x₀ := by
    have ha_base : a ∈ e_a.baseSet := FiberBundle.mem_baseSet_trivializationAt E_M _ a
    exact ((hΓ_sm.contMDiffAt (e_a.open_baseSet.mem_nhds ha_base)).continuousAt).comp
      hφ.contMDiff.continuous.continuousAt
  let w : S → E_M := fun y ↦
    mvfderiv I_S (fun z ↦ mvfderiv I_S ψ_a z (V z)) y (U y) +
      Γ_a (φ y) (mvfderiv I_S ψ_a y (V y)) (mvfderiv I_S ψ_a y (U y))
  have hw_cont : ContinuousAt w x₀ := by
    have h1 := (hddV.contMDiffAt (hW₀_open.mem_nhds hx₀_W₀)).continuousAt
    have h2 := (hdV.contMDiffAt (hW₀_open.mem_nhds hx₀_W₀)).continuousAt
    have h3 := (hdU.contMDiffAt (hW₀_open.mem_nhds hx₀_W₀)).continuousAt
    exact h1.add ((hΓ_at.clm_apply h2).clm_apply h3)
  have hpair_cont (k : Fin (Module.finrank ℝ E_M)) : ContinuousAt (fun y : S ↦
      inner ℝ (Riemannian.Tensor.chartLocalFrame (I := I_M) a k (φ y)) (ν y)) x₀ := by
    have ha_base : a ∈ e_a.baseSet := FiberBundle.mem_baseSet_trivializationAt E_M _ a
    have hfr : ContinuousAt (fun y : S ↦
        (⟨φ y, Riemannian.Tensor.chartLocalFrame (I := I_M) a k (φ y)⟩ : TangentBundle I_M M))
        x₀ :=
      ((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I_M) (n := ∞) a k).contMDiffAt
        (e_a.open_baseSet.mem_nhds ha_base)).continuousAt.comp
        hφ.contMDiff.continuous.continuousAt
    exact ContinuousAt.inner_bundle (F := E_M) (E := fun z : M ↦ TangentSpace I_M z)
      hfr hν_cont.continuousAt
  have hsum_cont : ContinuousAt (fun y : S ↦
      -(∑ k, (b.repr (w y) k) *
        inner ℝ (Riemannian.Tensor.chartLocalFrame (I := I_M) a k (φ y)) (ν y))) x₀ :=
    ContinuousAt.neg <| tendsto_finsetSum _ fun k _ ↦
      ((LinearMap.toContinuousLinearMap (b.coord k)).continuous.continuousAt.comp hw_cont).mul
        (hpair_cont k)
  refine hsum_cont.congr ?_
  filter_upwards [hW₀_open.mem_nhds hx₀_W₀] with y hy
  have hV_md : MDiffAt (T% V) y :=
    ((hVW₀ y hy).contMDiffAt (hW₀_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have hgauss := ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hφ2 hV_md (U y)
  have horth : inner ℝ (mfderiv I_S I_M φ y (leviCivitaConnection I_S S V y (U y))) (ν y) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) (hν_mem y)
  have hsff : scalarSecondFundamentalForm I_S I_M φ y (ν y) (U y) (V y) =
      -inner ℝ (ambientCovDerivAlong I_S I_M φ V y (U y)) (ν y) := by
    rw [hgauss, inner_add_left, horth, zero_add, ← scalarSecondFundamentalForm_def]
  have hamb := ambientCovDerivAlong_eq_symmL_fixed_chart hφ.contMDiff a hW₀_open
    (fun z hz ↦ hz.2) (U := U) hVW₀ hy
  have hsymm_exp : e_a.symmL ℝ (φ y) (w y) =
      ∑ k, (b.repr (w y) k) • Riemannian.Tensor.chartLocalFrame (I := I_M) a k (φ y) := by
    conv_lhs => rw [← b.sum_repr (w y)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  rw [hsff, hamb, hsymm_exp, sum_inner]
  simp only [real_inner_smul_left]

/-- For a `C^∞` isometric immersion `φ : S → M` and a continuous normal vector field `ν` along `φ`,
both `x ↦ scalarMeanCurvature I_S I_M φ x (ν x)` and
`x ↦ tracelessSecondFundamentalFormNormSq I_S I_M φ x (ν x)` are continuous on `S`. -/
private theorem continuous_scalarMeanCurvature_and_traceless
    {φ : S → M} (hφ : IsIsometricImmersion I_S I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M))
    (hν_mem : ∀ x, ν x ∈ (LinearMap.range (mfderiv I_S I_M φ x).toLinearMap)ᗮ) :
    Continuous (fun x : S ↦ scalarMeanCurvature I_S I_M φ x (ν x)) ∧
      Continuous (fun x : S ↦ tracelessSecondFundamentalFormNormSq I_S I_M φ x (ν x)) := by
  let _ : IsManifold I_S (∞ + 1) S := by simpa using (inferInstance : IsManifold I_S ∞ S)
  have hpoint (x₀ : S) :
      ContinuousAt (fun x : S ↦ scalarMeanCurvature I_S I_M φ x (ν x)) x₀ ∧
        ContinuousAt (fun x : S ↦ tracelessSecondFundamentalFormNormSq I_S I_M φ x (ν x)) x₀ := by
    let _ : ContMDiffVectorBundle ∞ E_S (TangentSpace I_S : S → Type _) I_S :=
      TangentBundle.contMDiffVectorBundle
    obtain ⟨U, hU_open, hx₀_U, u, hu_frame, hu_orth⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I_S) (F := E_S)
        (V := fun x : S ↦ TangentSpace I_S x) (n := ∞) x₀
    have hu_cont (i j : Fin (Module.finrank ℝ E_S)) : ContinuousAt (fun y : S ↦
        scalarSecondFundamentalForm I_S I_M φ y (ν y) (u i y) (u j y)) x₀ :=
      continuousAt_scalarSecondFundamentalForm_sections hφ hν_cont hν_mem hU_open hx₀_U
        (hu_frame.contMDiffOn i) (hu_frame.contMDiffOn j)
    have hH_ev : (fun y : S ↦ scalarMeanCurvature I_S I_M φ y (ν y)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i, scalarSecondFundamentalForm I_S I_M φ y (ν y) (u i y) (u i y) := by
      filter_upwards [hU_open.mem_nhds hx₀_U] with y hy
      let by_orth : OrthonormalBasis (Fin (Module.finrank ℝ E_S)) ℝ (TangentSpace I_S y) :=
        (hu_frame.toBasisAt hy).toOrthonormalBasis (by
          convert hu_orth y hy using 1; ext i; exact hu_frame.toBasisAt_coe hy i)
      have hcoe (i : Fin (Module.finrank ℝ E_S)) : by_orth i = u i y := by
        rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
        exact hu_frame.toBasisAt_coe hy i
      rw [scalarMeanCurvature_eq_sum ((hφ.contMDiff.of_le (by simp)) y) (ν y) by_orth]
      simp only [hcoe]
    have hH_sum : ContinuousAt
        (fun y : S ↦ ∑ i, scalarSecondFundamentalForm I_S I_M φ y (ν y) (u i y) (u i y)) x₀ :=
      tendsto_finsetSum _ fun i _ ↦ hu_cont i i
    have hH_cont : ContinuousAt (fun y : S ↦ scalarMeanCurvature I_S I_M φ y (ν y)) x₀ :=
      hH_sum.congr hH_ev.symm
    let d : ℝ := (Module.finrank ℝ E_S : ℝ)
    let δ : Fin (Module.finrank ℝ E_S) → Fin (Module.finrank ℝ E_S) → ℝ :=
      fun i j ↦ if i = j then 1 else 0
    have htr_ev : (fun y : S ↦ tracelessSecondFundamentalFormNormSq I_S I_M φ y (ν y)) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i, ∑ j,
          (scalarSecondFundamentalForm I_S I_M φ y (ν y) (u i y) (u j y) -
            (scalarMeanCurvature I_S I_M φ y (ν y) / d) * δ i j) ^ 2 := by
      filter_upwards [hU_open.mem_nhds hx₀_U] with y hy
      let by_orth : OrthonormalBasis (Fin (Module.finrank ℝ E_S)) ℝ (TangentSpace I_S y) :=
        (hu_frame.toBasisAt hy).toOrthonormalBasis (by
          convert hu_orth y hy using 1; ext i; exact hu_frame.toBasisAt_coe hy i)
      have hcoe (i : Fin (Module.finrank ℝ E_S)) : by_orth i = u i y := by
        rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
        exact hu_frame.toBasisAt_coe hy i
      rw [tracelessSecondFundamentalFormNormSq_eq_sum
        ((hφ.contMDiff.of_le (by simp)) y) (ν y) by_orth]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tracelessSecondFundamentalForm_def, orthonormal_iff_ite.mp by_orth.orthonormal i j,
        hcoe i, hcoe j]
    have htr_sum : ContinuousAt (fun y : S ↦ ∑ i, ∑ j,
        (scalarSecondFundamentalForm I_S I_M φ y (ν y) (u i y) (u j y) -
          (scalarMeanCurvature I_S I_M φ y (ν y) / d) * δ i j) ^ 2) x₀ :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        ((hu_cont i j).sub ((hH_cont.div_const d).mul continuousAt_const)).pow 2
    have htr_cont : ContinuousAt
        (fun y : S ↦ tracelessSecondFundamentalFormNormSq I_S I_M φ y (ν y)) x₀ :=
      htr_sum.congr htr_ev.symm
    exact ⟨hH_cont, htr_cont⟩
  exact ⟨continuous_iff_continuousAt.mpr fun x₀ ↦ (hpoint x₀).1,
    continuous_iff_continuousAt.mpr fun x₀ ↦ (hpoint x₀).2⟩

end RegularityHelpers

/-- Shared integrability of the intrinsic, traceless-extrinsic, and ambient curvature terms on a
closed smooth Riemannian surface `S`. -/
private theorem integrable_willmore_terms
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [IsManifold (𝓡 2) ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    {φ : S → M} (hφ : IsIsometricImmersion (𝓡 2) I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M))
    (hν_mem : ∀ x, ν x ∈ (LinearMap.range (mfderiv (𝓡 2) I_M φ x).toLinearMap)ᗮ) :
    let μ := TauCeti.riemannianVolume (𝓡 2) S
    Integrable (fun x : S ↦ (leviCivitaConnection (𝓡 2) S).scalarCurvature x) μ ∧
      Integrable (fun x : S ↦ tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x)) μ ∧
      Integrable (fun x : S ↦ (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x)) μ ∧
      Integrable (fun x : S ↦ (leviCivitaConnection I_M M).scalarCurvature (φ x)) μ := by
  have : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  obtain ⟨_, htr_cont⟩ := continuous_scalarMeanCurvature_and_traceless hφ hν_cont hν_mem
  have hRS_cont : Continuous (leviCivitaConnection (𝓡 2) S).scalarCurvature :=
    (leviCivitaConnection (𝓡 2) S).continuous_scalarCurvature
  have hRic_cont : Continuous fun x : S ↦
      (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) :=
    continuous_ricciTensor_along hφ.contMDiff hν_cont
  have hRM_cont : Continuous fun x : S ↦ (leviCivitaConnection I_M M).scalarCurvature (φ x) :=
    (leviCivitaConnection I_M M).continuous_scalarCurvature.comp hφ.contMDiff.continuous
  exact ⟨hRS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    htr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hRic_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hRM_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

/-- **Integrated Willmore--Gauss--Bonnet identity**: for a `C^∞` isometric immersion `φ : S → M`
of a closed oriented smooth Riemannian 2-manifold `S` into a smooth Riemannian 3-manifold `M` with
a continuous unit normal vector field `ν` along `φ`,
`∫ H² dμ_S = 8π χ_dR(S) + 2 ∫ |h̊|² dμ_S + ∫ (4 Ric_M(ν, ν) - 2 R_M ∘ φ) dμ_S`. -/
theorem willmore_gaussBonnet_identity
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [IsManifold (𝓡 2) ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    (hdim_M : Module.finrank ℝ E_M = 3)
    {φ : S → M} (hφ : IsIsometricImmersion (𝓡 2) I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M))
    (hν_mem : ∀ x, ν x ∈ (LinearMap.range (mfderiv (𝓡 2) I_M φ x).toLinearMap)ᗮ)
    (hν_norm : ∀ x, ‖ν x‖ = 1) :
    ∫ x, (scalarMeanCurvature (𝓡 2) I_M φ x (ν x)) ^ 2 ∂TauCeti.riemannianVolume (𝓡 2) S =
      8 * Real.pi * (TauCeti.deRhamEulerChar (𝓡 2) S : ℝ) +
        2 * ∫ x, tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x)
          ∂TauCeti.riemannianVolume (𝓡 2) S +
        ∫ x, (4 * (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) -
          2 * (leviCivitaConnection I_M M).scalarCurvature (φ x))
          ∂TauCeti.riemannianVolume (𝓡 2) S := by
  set μ := TauCeti.riemannianVolume (𝓡 2) S
  have hφ3 : IsIsometricImmersion (𝓡 2) I_M 3 φ := hφ.of_le (by simp)
  have hdim_S : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨hint_RS, hint_tr, hint_Ric, hint_RM⟩ := integrable_willmore_terms hφ hν_cont hν_mem
  have hint_RS2 : Integrable
      (fun x : S ↦ 2 * (leviCivitaConnection (𝓡 2) S).scalarCurvature x) μ :=
    hint_RS.const_mul 2
  have hint_tr2 : Integrable
      (fun x : S ↦ 2 * tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x)) μ :=
    hint_tr.const_mul 2
  have hint_12 : Integrable (fun x : S ↦
      2 * (leviCivitaConnection (𝓡 2) S).scalarCurvature x +
        2 * tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x)) μ :=
    hint_RS2.add hint_tr2
  have hint_amb : Integrable (fun x : S ↦
      4 * (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) -
        2 * (leviCivitaConnection I_M M).scalarCurvature (φ x)) μ :=
    (hint_Ric.const_mul 4).sub (hint_RM.const_mul 2)
  have hpt : (fun x : S ↦ (scalarMeanCurvature (𝓡 2) I_M φ x (ν x)) ^ 2) =
      fun x : S ↦
        (2 * (leviCivitaConnection (𝓡 2) S).scalarCurvature x +
          2 * tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x)) +
        (4 * (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) -
          2 * (leviCivitaConnection I_M M).scalarCurvature (φ x)) := by
    funext x
    have h :=
      sq_scalarMeanCurvature_eq_two_scalar_add_two_traceless_add_four_ricci_sub_ambient
        hφ3 hdim_S hdim_M x (hν_mem x) (hν_norm x)
    linarith
  rw [hpt, MeasureTheory.integral_add hint_12 hint_amb,
    MeasureTheory.integral_add hint_RS2 hint_tr2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_scalarCurvature_eq_four_pi_mul_deRhamEulerChar o]
  ring

/-- **Higher-genus Willmore upper bound (`χ_dR(S) ≤ 0`, `Ric_M ≥ 0`)**: for a smooth isometric
immersion `φ : S → M` of a closed oriented surface with `χ_dR(S) ≤ 0` into a smooth 3-manifold
with nonnegative Ricci curvature,
`∫ H² dμ_S ≤ 2 ∫ (Ric_M(ν, ν) + |h̊|²) dμ_S`. -/
theorem willmore_le_two_mul_integral_ricci_add_traceless_of_eulerChar_nonpos
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [IsManifold (𝓡 2) ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    (hdim_M : Module.finrank ℝ E_M = 3) (hRic : IsRicciNonneg I_M M)
    (hχ : TauCeti.deRhamEulerChar (𝓡 2) S ≤ 0)
    {φ : S → M} (hφ : IsIsometricImmersion (𝓡 2) I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M))
    (hν_mem : ∀ x, ν x ∈ (LinearMap.range (mfderiv (𝓡 2) I_M φ x).toLinearMap)ᗮ)
    (hν_norm : ∀ x, ‖ν x‖ = 1) :
    ∫ x, (scalarMeanCurvature (𝓡 2) I_M φ x (ν x)) ^ 2 ∂TauCeti.riemannianVolume (𝓡 2) S ≤
      2 * ∫ x, ((leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) +
        tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x))
        ∂TauCeti.riemannianVolume (𝓡 2) S := by
  set μ := TauCeti.riemannianVolume (𝓡 2) S
  have hwgb := willmore_gaussBonnet_identity o hdim_M hφ hν_cont hν_mem hν_norm
  obtain ⟨_, hint_tr, hint_Ric, hint_RM⟩ := integrable_willmore_terms hφ hν_cont hν_mem
  have hamb_le : ∫ x, (4 * (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) -
        2 * (leviCivitaConnection I_M M).scalarCurvature (φ x)) ∂μ ≤
      ∫ x, 2 * (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) ∂μ := by
    refine MeasureTheory.integral_mono ((hint_Ric.const_mul 4).sub (hint_RM.const_mul 2))
      (hint_Ric.const_mul 2) fun x ↦ ?_
    have hle := ricciTensor_le_scalarCurvature_mul_norm_sq hRic (φ x) (ν x)
    rw [hν_norm x, one_pow, mul_one] at hle
    linarith
  rw [MeasureTheory.integral_const_mul] at hamb_le
  have hχ_real : (TauCeti.deRhamEulerChar (𝓡 2) S : ℝ) ≤ 0 := by exact_mod_cast hχ
  have h8pi : 8 * Real.pi * (TauCeti.deRhamEulerChar (𝓡 2) S : ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hχ_real
  rw [MeasureTheory.integral_add hint_Ric hint_tr]
  linarith

/-- **Genus-zero Willmore deficit bound (`χ_dR(S) = 2`, `IsRicciPinchedWith ε`)**: for a smooth
isometric immersion `φ : S → M` of a closed oriented topological 2-sphere (`χ_dR(S) = 2`) into a
smooth 3-manifold that is Ricci-pinched with constant `ε`,
`ε * (16π - ∫ H² dμ_S) ≤ 2 ∫ Ric_M(ν, ν) dμ_S`. -/
theorem eps_mul_sixteen_pi_sub_willmore_le_two_mul_integral_ricci_of_eulerChar_eq_two
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [IsManifold (𝓡 2) ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    (hdim_M : Module.finrank ℝ E_M = 3) {ε : ℝ} (hRic : IsRicciPinchedWith I_M M ε)
    (hχ : TauCeti.deRhamEulerChar (𝓡 2) S = 2)
    {φ : S → M} (hφ : IsIsometricImmersion (𝓡 2) I_M ∞ φ)
    {ν : ∀ x : S, TangentSpace I_M (φ x)}
    (hν_cont : Continuous fun x : S ↦ (⟨φ x, ν x⟩ : TangentBundle I_M M))
    (hν_mem : ∀ x, ν x ∈ (LinearMap.range (mfderiv (𝓡 2) I_M φ x).toLinearMap)ᗮ)
    (hν_norm : ∀ x, ‖ν x‖ = 1) :
    ε * (16 * Real.pi -
        ∫ x, (scalarMeanCurvature (𝓡 2) I_M φ x (ν x)) ^ 2 ∂TauCeti.riemannianVolume (𝓡 2) S) ≤
      2 * ∫ x, (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x)
        ∂TauCeti.riemannianVolume (𝓡 2) S := by
  set μ := TauCeti.riemannianVolume (𝓡 2) S
  have hwgb := willmore_gaussBonnet_identity o hdim_M hφ hν_cont hν_mem hν_norm
  rw [hχ, Int.cast_ofNat] at hwgb
  obtain ⟨_, _, hint_Ric, hint_RM⟩ := integrable_willmore_terms hφ hν_cont hν_mem
  have hamb_split : ∫ x, (4 * (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) -
        2 * (leviCivitaConnection I_M M).scalarCurvature (φ x)) ∂μ =
      4 * (∫ x, (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) ∂μ) -
        2 * ∫ x, (leviCivitaConnection I_M M).scalarCurvature (φ x) ∂μ := by
    rw [MeasureTheory.integral_sub (hint_Ric.const_mul 4) (hint_RM.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hamb_split] at hwgb
  have htr_nonneg : 0 ≤ ∫ x, tracelessSecondFundamentalFormNormSq (𝓡 2) I_M φ x (ν x) ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦
      tracelessSecondFundamentalFormNormSq_nonneg (I_M := 𝓡 2) (I_N := I_M) φ x (ν x)
  have hRic_nonneg : 0 ≤ ∫ x, (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦ hRic.isRicciNonneg (φ x) (ν x)
  have hpinch_int : ε * (∫ x, (leviCivitaConnection I_M M).scalarCurvature (φ x) ∂μ) ≤
      ∫ x, (leviCivitaConnection I_M M).ricciTensor (φ x) (ν x) (ν x) ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono (hint_RM.const_mul ε) hint_Ric fun x ↦ ?_
    have hle := hRic.le_ricciTensor (φ x) (ν x)
    rwa [hν_norm x, one_pow, mul_one] at hle
  have hpos : 0 < ε := hRic.pos
  nlinarith

end WillmoreGaussBonnet

/-! ### 4. Concrete `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples -/

section ConcreteWitnesses

/-- Flat Euclidean space `ℝ^d` is Ricci-pinched with every positive constant `ε > 0`. -/
theorem isRicciPinchedWith_euclideanSpace (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsRicciPinchedWith 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ε := by
  have hric (x : EuclideanSpace ℝ (Fin d)) :
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).ricciTensor x = 0 :=
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
      (curvatureTensor_leviCivitaConnection_model_space x)
  have hsc (x : EuclideanSpace ℝ (Fin d)) :
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).scalarCurvature x = 0 :=
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).scalarCurvature_eq_zero_of_ricciTensor_eq_zero x (hric x)
  refine ⟨hε, fun x v ↦ by rw [hric x]; simp, fun x v ↦ ?_⟩
  rw [hric x, hsc x]
  simp

/-- Three-dimensional Euclidean space `ℝ³` is Ricci-pinched. -/
theorem isRicciPinched_euclideanSpace_three :
    IsRicciPinched 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨1 / 3, isRicciPinchedWith_euclideanSpace 3 (by positivity)⟩

/-- The round unit 3-sphere `S³ ⊂ ℝ⁴` is Ricci-pinched with sharp constant `ε = 1 / 3`. -/
theorem isRicciPinchedWith_sphere_three :
    IsRicciPinchedWith (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 / 3) := by
  refine ⟨by positivity, fun p v ↦ ?_, fun p v ↦ ?_⟩
  · rw [TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p v v,
      real_inner_self_eq_norm_sq]
    positivity
  · rw [TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p,
      TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p v v,
      real_inner_self_eq_norm_sq]
    linarith

/-- **Sharpness of `ε = 1 / 3` on `S³`**: the round unit 3-sphere fails `IsRicciPinchedWith` for
every constant `ε > 1 / 3`. -/
theorem not_isRicciPinchedWith_sphere_three_of_gt {ε : ℝ} (hε : 1 / 3 < ε) :
    ¬ IsRicciPinchedWith (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ε := by
  intro h
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp₀ : 0 < (leviCivitaConnection (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature p₀ := by
    rw [TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p₀]
    norm_num
  have hle := h.le_one_div_three finrank_euclideanSpace_fin ⟨p₀, hp₀⟩
  linarith

/-- The Riemannian product cylinder `ℝ × S²` has nonnegative Ricci curvature everywhere. -/
theorem isRicciNonneg_real_prod_sphere_two :
    IsRicciNonneg (𝓘(ℝ, ℝ).prod (𝓡 2))
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro p v
  rw [ricciTensor_leviCivitaConnection_prod p v v]
  have hR1 : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor p.1 = 0 :=
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_eq_zero_of_curvatureTensor_eq_zero p.1
      (curvatureTensor_leviCivitaConnection_model_space p.1)
  rw [hR1, LinearMap.zero_apply, LinearMap.zero_apply, zero_add,
    TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p.2,
    real_inner_self_eq_norm_sq]
  positivity

/-- **Product cylinder sharpness witness**: `ℝ × S²` has `Ric ≥ 0` and positive scalar curvature
`R = 2`, yet is **not** Ricci-pinched because its axial tangent directions have zero Ricci
curvature. -/
theorem not_isRicciPinched_real_prod_sphere_two :
    ¬ IsRicciPinched (𝓘(ℝ, ℝ).prod (𝓡 2))
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨ε, hε⟩
  let q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (0, q₀)
  have hfin1 : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) p₀.1) := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_self]
    decide
  let u₁ : TangentSpace 𝓘(ℝ, ℝ) p₀.1 :=
    stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ) p₀.1) ⟨0, hfin1⟩
  have hu₁_norm : ‖u₁‖ = 1 :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ) p₀.1)).orthonormal.1 ⟨0, hfin1⟩
  let v₀ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p₀ :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p₀).symm (u₁, 0)
  have hprod_apply : tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p₀ v₀ = (u₁, 0) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hv₀_norm : ‖v₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_prod, hprod_apply, inner_zero_left,
      add_zero, real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
  have hR1 : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor p₀.1 = 0 :=
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_eq_zero_of_curvatureTensor_eq_zero p₀.1
      (curvatureTensor_leviCivitaConnection_model_space p₀.1)
  have hric_v₀ : (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2))
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor p₀ v₀ v₀ = 0 := by
    rw [ricciTensor_leviCivitaConnection_prod p₀ v₀ v₀, hprod_apply, hR1]
    simp
  have hsc_p₀ : (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2))
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).scalarCurvature p₀ = 2 := by
    rw [scalarCurvature_leviCivitaConnection_prod p₀,
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).scalarCurvature_eq_zero_of_ricciTensor_eq_zero p₀.1 hR1,
      TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p₀.2]
    norm_num
  have hpinch := hε.le_ricciTensor p₀ v₀
  rw [hsc_p₀, hv₀_norm, hric_v₀] at hpinch
  have hpos := hε.pos
  linarith

/-- **Hyperbolic 3-space sharpness witness**: 3D hyperbolic upper half-space `ℍ³` satisfies the
linear pinching inequality `(1 / 2) * R(x) * ‖v‖ ^ 2 ≤ Ric(v, v)` everywhere yet fails
`IsRicciNonneg`, demonstrating that `IsRicciNonneg` is an indispensable clause of
`IsRicciPinchedWith`. -/
theorem hyperbolic_three_pinching_ineq_not_isRicciNonneg :
    (∀ (x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
        (v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) x),
      (1 / 2 : ℝ) *
          (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
            (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).scalarCurvature x *
          ‖v‖ ^ 2 ≤
        (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
          (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))).ricciTensor x v v) ∧
      ¬ IsRicciNonneg 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
          (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let P := WithLp 2 (E2 × ℝ)
  have hdim_T (x : TauCeti.UpperHalfSpace E2) :
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, P) x) = 3 := by
    rw [TauCeti.finrank_tangentSpace, (WithLp.linearEquiv 2 ℝ (E2 × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hsc (x : TauCeti.UpperHalfSpace E2) :
      (leviCivitaConnection 𝓘(ℝ, P) (TauCeti.UpperHalfSpace E2)).scalarCurvature x = -6 := by
    rw [(leviCivitaConnection 𝓘(ℝ, P)
      (TauCeti.UpperHalfSpace E2)).scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub x (-1)
      (fun w u v ↦ TauCeti.UpperHalfSpace.curvatureTensor_eq x w u v), hdim_T x]
    norm_num
  refine ⟨fun x v ↦ ?_, fun hnn ↦ ?_⟩
  · rw [hsc x, TauCeti.UpperHalfSpace.ricciTensor_eq x v v, finrank_euclideanSpace_fin,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]
  · let x₀ : TauCeti.UpperHalfSpace E2 :=
      TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) one_pos
    have hfin : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, P) x₀) := by rw [hdim_T x₀]; decide
    let v₀ : TangentSpace 𝓘(ℝ, P) x₀ :=
      stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, P) x₀) ⟨0, hfin⟩
    have hv₀_norm : ‖v₀‖ = 1 :=
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, P) x₀)).orthonormal.1 ⟨0, hfin⟩
    have hge := hnn x₀ v₀
    rw [TauCeti.UpperHalfSpace.ricciTensor_eq x₀ v₀ v₀, finrank_euclideanSpace_fin,
      real_inner_self_eq_norm_sq, hv₀_norm] at hge
    norm_num at hge

/-- **Round unit 2-sphere Willmore saturation**: for `S² ↪ ℝ³` with outward unit normal
`sphereOutwardNormal 2`, `∫ H² dμ_{S²} = 16π`, saturating the genus-zero Willmore bound
(`χ_dR(S²) = 2`, `Ric_{ℝ³} = 0`). -/
theorem willmore_unit_sphere_two_eq_sixteen_pi :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (scalarMeanCurvature (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p
          (sphereOutwardNormal 2 p)) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      16 * Real.pi := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let S2 := Metric.sphere (0 : E3) 1
  let o : Manifold.Orientation (𝓡 2) S2 (Fin 2) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
  have hι : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) :=
    ((isIsometricEmbedding_coe_sphere_euclideanSpace 2).isIsometricImmersion).of_le le_top
  have hν_cont : Continuous fun p : S2 ↦
      (⟨(p : E3), sphereOutwardNormal 2 p⟩ : TangentBundle 𝓘(ℝ, E3) E3) := by
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, E3).tangent ∞
        (fun p : S2 ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E3)).symm ((p : E3), (p : E3))) := by
      have hpair : ContMDiff (𝓡 2) 𝓘(ℝ, E3).tangent ∞ (fun p : S2 ↦ ((p : E3), (p : E3))) :=
        contMDiff_coe_sphere.prodMk contMDiff_coe_sphere
      rw [chartedSpaceSelf_prod] at hpair
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair
    exact hsm.continuous.congr fun p ↦ by rw [sphereOutwardNormal_def]; rfl
  have hwgb := willmore_gaussBonnet_identity o (finrank_euclideanSpace_fin (n := 3)) hι hν_cont
    (sphereOutwardNormal_mem_orthogonal 2) (norm_sphereOutwardNormal 2)
  have hχ : TauCeti.deRhamEulerChar (𝓡 2) S2 = 2 :=
    TauCeti.deRhamEulerChar_sphere_even (E := E3) (n := 2) (by decide) (by decide)
  have htr : (fun p : S2 ↦ tracelessSecondFundamentalFormNormSq (𝓡 2) 𝓘(ℝ, E3) Subtype.val p
      (sphereOutwardNormal 2 p)) = fun _ ↦ 0 :=
    funext fun p ↦ tracelessSecondFundamentalFormNormSq_sphere 2 (by decide) p
  have hamb : (fun p : S2 ↦
      4 * (leviCivitaConnection 𝓘(ℝ, E3) E3).ricciTensor (p : E3)
          (sphereOutwardNormal 2 p) (sphereOutwardNormal 2 p) -
        2 * (leviCivitaConnection 𝓘(ℝ, E3) E3).scalarCurvature (p : E3)) = fun _ ↦ 0 := by
    funext p
    obtain ⟨_, hsc, hric, _, _⟩ := traced_gauss_witness_sphere_two p
    rw [hric, hsc]
    ring
  rw [hwgb, hχ, htr, hamb, MeasureTheory.integral_zero, Int.cast_ofNat]
  ring

end ConcreteWitnesses

end PaperLib.Geometry.Riemannian

end
