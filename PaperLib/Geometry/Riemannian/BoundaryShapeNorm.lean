/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.IteratedCurvatureBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness

import PaperLib.Geometry.Riemannian.ManifoldBoundaryMetrics
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

/-!
# Boundary Shape Operator and Basis-Invariant Frobenius Tensor Norms

Under standard Lean axioms, this module develops:

1. **Boundary curvature regularity & shape operator** (in `RiemannianGeometry`):
   * `RiemannianGeometry.contMDiff_boundaryMeanCurvature` and
     `RiemannianGeometry.continuous_boundaryMeanCurvature`: `C^∞` smoothness and continuity of
     `boundaryMeanCurvature` along `∂M` via local `C^∞` unit outward normal extensions and
     ambient divergence on chart domains.
   * `RiemannianGeometry.boundaryTracelessSFFNormSq`: the squared Hilbert–Schmidt norm
     `|mathring{II}|²` of the traceless boundary second fundamental form along `∂M`, together with
     the Pythagorean splitting `|II|² = |mathring{II}|² + H² / n`.
   * `RiemannianGeometry.boundaryShapeOperator` and
     `RiemannianGeometry.contMDiff_boundaryShapeOperator`: the intrinsic `(1,1)` symmetric boundary
     shape operator `T_y(∂M) →L[ℝ] T_y(∂M)` representing `II` via the boundary Riemannian metric,
     proved `C^∞` on `∂M`.
2. **Basis-invariant Frobenius inner product and squared norm on iterated covariant tensor fibers**
   (in `RiemannianGeometry`):
   * `RiemannianGeometry.iteratedHomInner`, `RiemannianGeometry.iteratedHomNormSq`: recursive
     Hilbert–Schmidt pairing and squared norm `|T|²` on `CovariantDerivative.iteratedHomFiber`
     without typeclass diamonds on CLM spaces, proved basis-independent, symmetric, and nonnegative.
   * `RiemannianGeometry.riemCurvDeriv`, `RiemannianGeometry.riemCurvDerivNormSq`,
     `RiemannianGeometry.boundarySFFDeriv`, `RiemannianGeometry.boundarySFFDerivNormSq`:
     iterated covariant derivatives `∇^j Rm` and `∇_⊤^j II` and their squared norms `|∇^j Rm|²`
     and `|∇_⊤^j II|²`, together with vanishing/identity checks on `FlatClosedBall n`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module
  Riemannian.Tensor Set TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

namespace RiemannianGeometry

/-! ### 1. Boundary Mean Curvature Smoothness, Shape Operator, and Traceless Norm -/

section BoundaryMeanCurvatureSmoothness

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instBoundaryShapeNormIsManifoldOne :
    IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instBoundaryShapeNormIsManifoldTwo :
    IsManifold (𝓡∂ (n + 1)) 2 M :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instBoundaryShapeNormIsContMDiffBundleOne :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma inner_leviCivita_unit_self_eq_zero
    {N : (z : M) → TangentSpace (𝓡∂ (n + 1)) z}
    {U : Set M} (hU : IsOpen U)
    (hN_md : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% N) U)
    (hN_norm : ∀ z ∈ U, ‖N z‖ = 1) {z : M} (hz : z ∈ U) :
    inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M N z (N z)) (N z) = 0 := by
  have hN_at : MDiffAt (T% N) z :=
    (hN_md z hz).contMDiffAt (hU.mem_nhds hz) |>.mdifferentiableAt (by simp)
  have hmetric := (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))).mvfderiv_inner_eq
    N (σ := N) (τ := N) hN_at hN_at
  have hconst : (fun w ↦ inner ℝ (N w) (N w)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [real_inner_self_eq_norm_sq, hN_norm w hw, one_pow]
  have hderiv0 : mvfderiv (𝓡∂ (n + 1)) (fun w ↦ inner ℝ (N w) (N w)) z (N z) = 0 := by
    rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply]
  dsimp only at hmetric
  rw [hderiv0] at hmetric
  have hsym : inner ℝ (N z) (leviCivitaConnection (𝓡∂ (n + 1)) M N z (N z)) =
      inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M N z (N z)) (N z) := real_inner_comm _ _
  linarith [hmetric, hsym]

private lemma boundaryMeanCurvature_eq_divergence_of_local_normal
    {N : (z : M) → TangentSpace (𝓡∂ (n + 1)) z}
    {U : Set M} (hU : IsOpen U)
    (hN_md : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% N) U)
    (hN_norm : ∀ z ∈ U, ‖N z‖ = 1)
    (hN_bd : ∀ z ∈ U, ∀ hz : z ∈ (𝓡∂ (n + 1)).boundary M, N z = unitOutwardNormal hz)
    {y : ↥((𝓡∂ (n + 1)).boundary M)} (hy : y.1 ∈ U) :
    boundaryMeanCurvature y.2 =
      divergence (I := 𝓡∂ (n + 1)) N y.1 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)
  have hcodim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by simp
  let B := codimOneAmbientOrthonormalBasis
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 1) one_ne_zero (by simp))
    y hcodim b (unitOutwardNormal_mem_orthogonal_range_mfderiv y) (norm_unitOutwardNormal y.2)
  have hdiv_sum :
      divergence (I := 𝓡∂ (n + 1)) N y.1 =
        ∑ o : Option (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y))),
          inner ℝ (B o) (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1 (B o)) := by
    rw [divergence_def, LinearMap.trace_eq_sum_inner _ B]
    rfl
  rw [hdiv_sum, Fintype.sum_option, boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis y b]
  have hN_at : MDiffAt (T% N) y.1 :=
    (hN_md y.1 hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp)
  have hN_ev : ∀ᶠ z in 𝓝 y.1, ∀ hz : z ∈ (𝓡∂ (n + 1)).boundary M,
      N z = unitOutwardNormal hz :=
    Filter.Eventually.mono (hU.mem_nhds hy) fun z hz ↦ hN_bd z hz
  have hnone : inner ℝ (B none) (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1 (B none)) = 0 := by
    rw [codimOneAmbientOrthonormalBasis_none, ← hN_bd y.1 hy y.2, real_inner_comm]
    exact inner_leviCivita_unit_self_eq_zero hU hN_md hN_norm hy
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [codimOneAmbientOrthonormalBasis_some, real_inner_comm]
  have htan : inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i))
      (unitOutwardNormal y.2) = 0 := by
    rw [real_inner_comm]
    exact inner_unitOutwardNormal_boundaryTangent y.2 (b i)
  exact boundarySecondFundamentalForm_eq_inner_normal_deriv y.2 hN_at hN_ev htan htan

/-- `boundaryMeanCurvature` is `C^∞`-smooth as a function on `∂M`. -/
theorem contMDiff_boundaryMeanCurvature :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ boundaryMeanCurvature y.2) := by
  intro y₀
  obtain ⟨N, hN_md, hN_norm, hN_bd⟩ := exists_local_contMDiffOn_unitOutwardNormal y₀.2
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let U : Set M := (chartAt (EuclideanHalfSpace (n + 1)) y₀.1).source
  have hU_open : IsOpen U := (chartAt (EuclideanHalfSpace (n + 1)) y₀.1).open_source
  let e := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) y₀.1
  have he_base : e.baseSet = U := TangentBundle.trivializationAt_baseSet y₀.1
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hA : ContMDiffOn (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y
        (leviCivitaConnection (𝓡∂ (n + 1)) M N y)) U := by
    simpa only [add_top, top_add] using
      CovariantDerivative.contMDiffOn_leviCivitaConnection (n := (∞ : ℕ∞ω))
        (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω)) hU_open (by simp) (by simp) hN_md
  have heh : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (eh ⟨y, leviCivitaConnection (𝓡∂ (n + 1)) M N y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    simpa only [he_base] using hA
  have ht : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
      (fun y ↦ TauCeti.traceCLM ℝ E
        ((eh ⟨y, leviCivitaConnection (𝓡∂ (n + 1)) M N y⟩).2)) e.baseSet :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq (y : M) (hy : y ∈ e.baseSet) :
      TauCeti.traceCLM ℝ E ((eh ⟨y, leviCivitaConnection (𝓡∂ (n + 1)) M N y⟩).2) =
        divergence (I := 𝓡∂ (n + 1)) N y := by
    let L := e.continuousLinearEquivAt ℝ y hy
    have hconj : (eh ⟨y, leviCivitaConnection (𝓡∂ (n + 1)) M N y⟩).2 =
        L.toContinuousLinearMap.comp
          ((leviCivitaConnection (𝓡∂ (n + 1)) M N y).comp L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy]
    rw [hconj, TauCeti.traceCLM_apply, divergence_def]
    have hcomp :
        (L.toContinuousLinearMap.comp
          ((leviCivitaConnection (𝓡∂ (n + 1)) M N y).comp
            L.symm.toContinuousLinearMap)).toLinearMap =
          L.toLinearEquiv.conj (leviCivitaConnection (𝓡∂ (n + 1)) M N y).toLinearMap := by
      ext v; rfl
    rw [hcomp, LinearMap.trace_conj']
  have hdiv_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
      (fun y ↦ divergence (I := 𝓡∂ (n + 1)) N y) y₀.1 :=
    (ht.congr (fun y hy ↦ (hEq y hy).symm)).contMDiffAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace (𝓡∂ (n + 1))) y₀.1))
  have hsub_md : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (boundaryInclusion (n := n) (M := M)) :=
    contMDiff_boundaryInclusion (by simp)
  have hcomp_md := hdiv_at.comp y₀ (hsub_md y₀)
  have hev_div : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ boundaryMeanCurvature y.2) =ᶠ[𝓝 y₀]
      fun y ↦ divergence (I := 𝓡∂ (n + 1)) N y.1 := by
    filter_upwards [hsub_md.continuous.continuousAt.preimage_mem_nhds
      (hU_open.mem_nhds (mem_chart_source _ _))] with y hyU
    exact boundaryMeanCurvature_eq_divergence_of_local_normal hU_open hN_md hN_norm hN_bd hyU
  exact (hcomp_md.congr_of_eventuallyEq hev_div).contMDiffWithinAt

/-- `boundaryMeanCurvature` is continuous along `∂M`. -/
theorem continuous_boundaryMeanCurvature :
    Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ boundaryMeanCurvature y.2) :=
  contMDiff_boundaryMeanCurvature.continuous

/-- The squared Hilbert–Schmidt norm `|mathring{II}|²` of the traceless boundary second
fundamental form along `∂M`. -/
def boundaryTracelessSFFNormSq {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) : ℝ :=
  tracelessSecondFundamentalFormNormSq (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion
    ⟨x, hx⟩ (unitOutwardNormal hx)

/-- Unfolding identity for `boundaryTracelessSFFNormSq`. -/
theorem boundaryTracelessSFFNormSq_def {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    boundaryTracelessSFFNormSq hx =
      tracelessSecondFundamentalFormNormSq (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion
        ⟨x, hx⟩ (unitOutwardNormal hx) := by
  rw [boundaryTracelessSFFNormSq]

/-- `boundaryTracelessSFFNormSq` is everywhere nonnegative. -/
theorem boundaryTracelessSFFNormSq_nonneg {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    0 ≤ boundaryTracelessSFFNormSq hx := by
  rw [boundaryTracelessSFFNormSq_def]
  exact tracelessSecondFundamentalFormNormSq_nonneg _ _ _

/-- Pythagorean splitting `|II|² = |mathring{II}|² + H² / n` along `∂M`. -/
theorem boundarySecondFundamentalFormNormSq_eq_traceless_add [T2Space M]
    (hn : 0 < n) {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    scalarSecondFundamentalFormNormSq (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion
        ⟨x, hx⟩ (unitOutwardNormal hx) =
      boundaryTracelessSFFNormSq hx +
        boundaryMeanCurvature hx ^ 2 / (n : ℝ) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [boundaryTracelessSFFNormSq_def, ← scalarMeanCurvature_boundaryInclusion ⟨x, hx⟩,
    scalarSecondFundamentalFormNormSq_eq_traceless_add (hd := hfin.symm ▸ Nat.succ_le_of_lt hn)]
  simp [hfin]

/-- On `∂(FlatClosedBall n)`, the traceless boundary second fundamental form vanishes identically
(every boundary point is totally umbilical). -/
@[simp]
theorem boundaryTracelessSFFNormSq_flatClosedBall {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    boundaryTracelessSFFNormSq hx = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [boundaryTracelessSFFNormSq_def, tracelessSecondFundamentalFormNormSq_def]
    refine Finset.sum_eq_zero fun i _ ↦ Fin.elim0 ?_
    simpa only [_root_.TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin] using i
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) := ⟨x, hx⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)
    have h12 (i j) : scalarSecondFundamentalForm (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion
        ⟨x, hx⟩ (unitOutwardNormal hx) (b i) (b j) = inner ℝ (b i) (b j) :=
      (scalarSecondFundamentalForm_boundaryInclusion y (b i) (b j)).trans
        (boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion y (b i) (b j))
    have hsff : scalarSecondFundamentalFormNormSq (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion
        ⟨x, hx⟩ (unitOutwardNormal hx) = (n : ℝ) := by
      rw [scalarSecondFundamentalFormNormSq_def]
      calc ∑ i, ∑ j, (scalarSecondFundamentalForm (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion
              ⟨x, hx⟩ (unitOutwardNormal hx) (b i) (b j)) ^ 2
          = ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · rw [h12, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_pow]
            · intro j _ hji; rw [h12, b.orthonormal.2 hji.symm, zero_pow two_ne_zero]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
        _ = (n : ℝ) := by simp [_root_.TauCeti.finrank_tangentSpace]
    have hsplit := boundarySecondFundamentalFormNormSq_eq_traceless_add hn hx
    rw [hsff, boundaryMeanCurvature_flatClosedBall hx] at hsplit
    have hdiv : (n : ℝ) ^ 2 / (n : ℝ) = (n : ℝ) := by field_simp [Nat.cast_ne_zero.mpr hn0]
    linarith

private def boundarySFFLinearMap (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    TangentSpace (𝓡 n) y →ₗ[ℝ] (TangentSpace (𝓡 n) y →L[ℝ] ℝ) where
  toFun u :=
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) y) :=
      VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
    let L : TangentSpace (𝓡 n) y →ₗ[ℝ] ℝ :=
      { toFun v := boundarySecondFundamentalForm y.2
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y v)
        map_add' v₁ v₂ := by rw [map_add, boundarySecondFundamentalForm_add_right]
        map_smul' c v := by
          rw [map_smul, boundarySecondFundamentalForm_smul_right, RingHom.id_apply, smul_eq_mul] }
    { toLinearMap := L
      cont := LinearMap.continuous_of_finiteDimensional L }
  map_add' u₁ u₂ := by ext v; simp [map_add, boundarySecondFundamentalForm_add_left]
  map_smul' c u := by ext v; simp [map_smul, boundarySecondFundamentalForm_smul_left]

/-- The **intrinsic boundary shape operator** `S_y : T_y(∂M) →L[ℝ] T_y(∂M)` along `∂M`,
satisfying `⟪S_y u, v⟫ = II(dι_y u, dι_y v)`. -/
def boundaryShapeOperator (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y :=
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) y) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 n) y)
  (rieszDual (I := 𝓡 n) y).toContinuousLinearMap.comp
    ((boundarySFFLinearMap y).toContinuousLinearMap)

/-- Inner-product characterization of `boundaryShapeOperator`:
`⟪boundaryShapeOperator y u, v⟫ = II(dι_y u, dι_y v)`. -/
@[grind =]
theorem inner_boundaryShapeOperator (y : ↥((𝓡∂ (n + 1)).boundary M))
    (u v : TangentSpace (𝓡 n) y) :
    inner ℝ (boundaryShapeOperator y u) v =
      boundarySecondFundamentalForm y.2
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y v) := by
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) y) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 n) y)
  rw [boundaryShapeOperator, ContinuousLinearMap.comp_apply]
  exact inner_rieszDual (I := 𝓡 n) ((boundarySFFLinearMap y).toContinuousLinearMap u) v

/-- `boundaryShapeOperator y` is self-adjoint with respect to the boundary Riemannian metric. -/
theorem boundaryShapeOperator_symm (y : ↥((𝓡∂ (n + 1)).boundary M))
    (u v : TangentSpace (𝓡 n) y) :
    inner ℝ (boundaryShapeOperator y u) v = inner ℝ u (boundaryShapeOperator y v) := by
  rw [inner_boundaryShapeOperator]
  conv_rhs => rw [real_inner_comm]
  rw [inner_boundaryShapeOperator, boundarySecondFundamentalForm_symm]

/-- On `∂(FlatClosedBall n)`, the boundary shape operator is the identity map. -/
@[simp]
theorem boundaryShapeOperator_flatClosedBall {n : ℕ}
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) :
    boundaryShapeOperator y = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y) := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_boundaryShapeOperator, boundarySecondFundamentalForm_flatClosedBall_boundaryInclusion,
    ContinuousLinearMap.id_apply]

/-- The intrinsic boundary shape operator `boundaryShapeOperator` is a `C^∞` section of the
homomorphism bundle `Hom(T(∂M), T(∂M))` over `∂M`. -/
theorem contMDiff_boundaryShapeOperator [T2Space M] :
    let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      inferInstance
    let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      inferInstance
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∞
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y
          (boundaryShapeOperator y)) := by
  intro normEnd spaceEnd
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) (∞ + 1) ↥((𝓡∂ (n + 1)).boundary M) := by
    rw [show (∞ + 1 : ℕ∞ω) = ∞ by simp]; infer_instance
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TangentSpace (𝓡 n) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  apply (contMDiff_hom_iff (boundaryShapeOperator (n := n) (M := M))).2
  intro X hX y₀
  obtain ⟨N, hN_md, _, hN_bd⟩ := exists_local_contMDiffOn_unitOutwardNormal y₀.2
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let E_bdy := EuclideanSpace ℝ (Fin n)
  let B := ↥((𝓡∂ (n + 1)).boundary M)
  let V : Set M := (chartAt (EuclideanHalfSpace (n + 1)) y₀.1).source
  have hV_open : IsOpen V := (chartAt (EuclideanHalfSpace (n + 1)) y₀.1).open_source
  have hsub_md : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (boundaryInclusion (n := n) (M := M)) :=
    contMDiff_boundaryInclusion (by simp)
  let U : Set B := (chartAt E_bdy y₀).source ∩ boundaryInclusion ⁻¹' V
  have hU_open : IsOpen U :=
    (chartAt E_bdy y₀).open_source.inter (hsub_md.continuous.isOpen_preimage V hV_open)
  let Φ (y : B) : TangentSpace (𝓡 n) y →L[ℝ] ℝ :=
    (boundarySFFLinearMap y).toContinuousLinearMap (X y)
  have hΦ_eq : ∀ y : B, boundaryShapeOperator y (X y) = rieszDual (I := 𝓡 n) y (Φ y) := fun y ↦
    ext_inner_right ℝ fun v ↦ by rw [inner_boundaryShapeOperator, inner_rieszDual]; rfl
  simp_rw [hΦ_eq]
  refine contMDiffAt_rieszDual (I := 𝓡 n) (n := (∞ : ℕ∞ω)) y₀ (mem_chart_source _ _) fun l ↦ ?_
  have h_eval_eq : EqOn
      (fun y : B ↦ Φ y (chartLocalFrame (I := 𝓡 n) y₀ l y))
      (fun y : B ↦ inner ℝ
        (leviCivitaConnection (𝓡∂ (n + 1)) M N y.1
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (X y)))
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y
          (chartLocalFrame (I := 𝓡 n) y₀ l y))) U := fun y hy ↦ by
    have hN_at : MDiffAt (T% N) y.1 :=
      ((hN_md y.1 hy.2).contMDiffAt (hV_open.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have hN_ev : ∀ᶠ z in 𝓝 y.1, ∀ hz : z ∈ (𝓡∂ (n + 1)).boundary M,
        N z = unitOutwardNormal hz :=
      Filter.Eventually.mono (hV_open.mem_nhds hy.2) fun z hz ↦ hN_bd z hz
    have htan (u : TangentSpace (𝓡 n) y) :
        inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y u) (unitOutwardNormal y.2) = 0 := by
      rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 u
    exact boundarySecondFundamentalForm_eq_inner_normal_deriv y.2 hN_at hN_ev
      (htan (X y)) (htan (chartLocalFrame (I := 𝓡 n) y₀ l y))
  have hnabla : ContMDiffOn (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (leviCivitaConnection (𝓡∂ (n + 1)) M N x)) V := by
    simpa only [add_top, top_add] using
      CovariantDerivative.contMDiffOn_leviCivitaConnection (n := (∞ : ℕ∞ω))
        (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω)) hV_open (by simp) (by simp) hN_md
  have hnabla_at :=
    (hnabla.contMDiffAt (hV_open.mem_nhds (mem_chart_source _ y₀.1))).comp y₀ (hsub_md y₀)
  have ht_X : ContMDiffAt (𝓡 n) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, E)) ∞
      (fun y : B ↦ TotalSpace.mk' E y.1
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (X y))) y₀ :=
    (((hsub_md.contMDiff_tangentMap (by simp)).comp hX).contMDiffAt (x := y₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ TotalSpace.ext rfl (heq_of_eq tangentMap_snd.symm))
  have hfl_on : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun y : B ↦ TotalSpace.mk' E_bdy y (chartLocalFrame (I := 𝓡 n) y₀ l y))
      (chartAt E_bdy y₀).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartLocalFrame (I := 𝓡 n) (n := (∞ : ℕ∞ω)) y₀ l
  have hfl : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y : B ↦ TotalSpace.mk' E_bdy y (chartLocalFrame (I := 𝓡 n) y₀ l y)) y₀ :=
    hfl_on.contMDiffAt ((chartAt E_bdy y₀).open_source.mem_nhds (mem_chart_source _ _))
  have ht_l : ContMDiffAt (𝓡 n) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, E)) ∞
      (fun y : B ↦ TotalSpace.mk' E y.1
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y
          (chartLocalFrame (I := 𝓡 n) y₀ l y))) y₀ :=
    ((hsub_md.contMDiff_tangentMap (by simp)).contMDiffAt.comp y₀ hfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ TotalSpace.ext rfl (heq_of_eq tangentMap_snd.symm))
  exact ((hnabla_at.clm_bundle_apply ht_X).inner_bundle ht_l).congr_of_eventuallyEq
    (Filter.Eventually.mono (hU_open.mem_nhds ⟨mem_chart_source _ _, mem_chart_source _ _⟩)
      fun _ hy ↦ h_eval_eq hy)

end BoundaryMeanCurvatureSmoothness

/-! ### 2. Basis-Invariant Frobenius Norms and Iterated Curvature Derivatives -/

section IteratedHomNorm

universe u v w

private def clmInner {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (innerW : W → W → ℝ) (A B : U →L[ℝ] W) : ℝ :=
  let b := stdOrthonormalBasis ℝ U
  ∑ i, innerW (A (b i)) (B (b i))

private lemma clmInner_eq_sum_orthonormalBasis {U W ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [TopologicalSpace W] [AddCommGroup W]
    [Module ℝ W] [Fintype ι] {innerW : W → W → ℝ}
    (haddL : ∀ w₁ w₂ w₃ : W, innerW (w₁ + w₂) w₃ = innerW w₁ w₃ + innerW w₂ w₃)
    (haddR : ∀ w₁ w₂ w₃ : W, innerW w₁ (w₂ + w₃) = innerW w₁ w₂ + innerW w₁ w₃)
    (hsmulL : ∀ (c : ℝ) (w₁ w₂ : W), innerW (c • w₁) w₂ = c * innerW w₁ w₂)
    (hsmulR : ∀ (c : ℝ) (w₁ w₂ : W), innerW w₁ (c • w₂) = c * innerW w₁ w₂)
    (b : OrthonormalBasis ι ℝ U) (A B : U →L[ℝ] W) :
    clmInner innerW A B = ∑ j, innerW (A (b j)) (B (b j)) := by
  classical
  let b₀ := stdOrthonormalBasis ℝ U
  change ∑ i, innerW (A (b₀ i)) (B (b₀ i)) = ∑ j, innerW (A (b j)) (B (b j))
  have hzeroL (w : W) : innerW 0 w = 0 := by
    have h := hsmulL 0 0 w
    simpa only [zero_smul, zero_mul] using h
  have hzeroR (w : W) : innerW w 0 = 0 := by
    have h := hsmulR 0 w 0
    simpa only [zero_smul, zero_mul] using h
  have hsumL (s : Finset ι) (f : ι → W) (w : W) :
      innerW (∑ k ∈ s, f k) w = ∑ k ∈ s, innerW (f k) w := by
    induction s using Finset.induction_on with
    | empty => simp [hzeroL]
    | insert a s ha ih => rw [Finset.sum_insert ha, haddL, ih, Finset.sum_insert ha]
  have hsumR (s : Finset ι) (w : W) (f : ι → W) :
      innerW w (∑ k ∈ s, f k) = ∑ k ∈ s, innerW w (f k) := by
    induction s using Finset.induction_on with
    | empty => simp [hzeroR]
    | insert a s ha ih => rw [Finset.sum_insert ha, haddR, ih, Finset.sum_insert ha]
  have hexpand (i : Fin (Module.finrank ℝ U)) :
      innerW (A (b₀ i)) (B (b₀ i)) =
        ∑ j, ∑ k, (b.repr (b₀ i) j * b.repr (b₀ i) k) * innerW (A (b j)) (B (b k)) := by
    conv_lhs => rw [(b.sum_repr (b₀ i)).symm]
    rw [map_sum, map_sum, hsumL]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsumR]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, hsmulL, hsmulR, mul_assoc]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have h_orth (k : ι) :
      (∑ i, (b.repr (b₀ i) j * b.repr (b₀ i) k) * innerW (A (b j)) (B (b k))) =
        if k = j then innerW (A (b j)) (B (b j)) else 0 := by
    rw [← Finset.sum_mul]
    have hparseval : (∑ i, b.repr (b₀ i) j * b.repr (b₀ i) k) = inner ℝ (b j) (b k) := by
      rw [← b₀.sum_inner_mul_inner (b j) (b k)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm (b₀ i) (b k)]
    rw [hparseval, orthonormal_iff_ite.mp b.orthonormal j k]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  simp [h_orth]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {V : M → Type u}
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- **Basis-invariant Frobenius inner product** on the iterated covariant homomorphism fiber
`iteratedHomFiber I V k x`, induced from a pointwise inner product `innerV` on `V` and the
Riemannian metric on `TangentSpace I x`. -/
def iteratedHomInner (innerV : ∀ x : M, V x → V x → ℝ) :
    (k : ℕ) → (x : M) → iteratedHomFiber I V k x → iteratedHomFiber I V k x → ℝ
  | 0, x, s, t => innerV x s t
  | k + 1, x, S, T =>
    clmInner (W := iteratedHomFiber I V k x) (iteratedHomInner innerV k x) S T

/-- Unfolding identity for `iteratedHomInner` at order `0`. -/
@[simp]
theorem iteratedHomInner_zero (innerV : ∀ x : M, V x → V x → ℝ) (x : M) (s t : V x) :
    iteratedHomInner I innerV 0 x s t = innerV x s t := by rfl

/-- Unfolding identity for `iteratedHomInner` at order `k + 1` in terms of
`stdOrthonormalBasis ℝ (TangentSpace I x)`. -/
@[simp]
theorem iteratedHomInner_succ (innerV : ∀ x : M, V x → V x → ℝ) (k : ℕ) (x : M)
    (S T : iteratedHomFiber I V (k + 1) x) :
    iteratedHomInner I innerV (k + 1) x S T =
      ∑ i, iteratedHomInner I innerV k x (S (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (T (stdOrthonormalBasis ℝ (TangentSpace I x) i)) := by rfl

/-- Additivity in the first argument of `iteratedHomInner` when `innerV` is bilinear. -/
theorem iteratedHomInner_add_left (innerV : ∀ x : M, V x → V x → ℝ)
    (haddL : ∀ x s₁ s₂ t, innerV x (s₁ + s₂) t = innerV x s₁ t + innerV x s₂ t) :
    ∀ (k : ℕ) (x : M) (S₁ S₂ T : iteratedHomFiber I V k x),
      iteratedHomInner I innerV k x (S₁ + S₂) T =
        iteratedHomInner I innerV k x S₁ T + iteratedHomInner I innerV k x S₂ T
  | 0, x, s₁, s₂, t => haddL x s₁ s₂ t
  | k + 1, x, S₁, S₂, T => by
    rw [iteratedHomInner_succ, iteratedHomInner_succ, iteratedHomInner_succ,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ iteratedHomInner_add_left innerV haddL k x (S₁ _) (S₂ _) _

/-- Additivity in the second argument of `iteratedHomInner` when `innerV` is bilinear. -/
theorem iteratedHomInner_add_right (innerV : ∀ x : M, V x → V x → ℝ)
    (haddR : ∀ x s t₁ t₂, innerV x s (t₁ + t₂) = innerV x s t₁ + innerV x s t₂) :
    ∀ (k : ℕ) (x : M) (S T₁ T₂ : iteratedHomFiber I V k x),
      iteratedHomInner I innerV k x S (T₁ + T₂) =
        iteratedHomInner I innerV k x S T₁ + iteratedHomInner I innerV k x S T₂
  | 0, x, s, t₁, t₂ => haddR x s t₁ t₂
  | k + 1, x, S, T₁, T₂ => by
    rw [iteratedHomInner_succ, iteratedHomInner_succ, iteratedHomInner_succ,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ iteratedHomInner_add_right innerV haddR k x (S _) (T₁ _) _

/-- Left scalar homogeneity of `iteratedHomInner` when `innerV` is bilinear. -/
theorem iteratedHomInner_smul_left (innerV : ∀ x : M, V x → V x → ℝ)
    (hsmulL : ∀ (x : M) (c : ℝ) (s t : V x), innerV x (c • s) t = c * innerV x s t) :
    ∀ (k : ℕ) (x : M) (c : ℝ) (S T : iteratedHomFiber I V k x),
      iteratedHomInner I innerV k x (c • S) T = c * iteratedHomInner I innerV k x S T
  | 0, x, c, s, t => hsmulL x c s t
  | k + 1, x, c, S, T => by
    rw [iteratedHomInner_succ, iteratedHomInner_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ iteratedHomInner_smul_left innerV hsmulL k x c (S _) _

/-- Right scalar homogeneity of `iteratedHomInner` when `innerV` is bilinear. -/
theorem iteratedHomInner_smul_right (innerV : ∀ x : M, V x → V x → ℝ)
    (hsmulR : ∀ (x : M) (c : ℝ) (s t : V x), innerV x s (c • t) = c * innerV x s t) :
    ∀ (k : ℕ) (x : M) (c : ℝ) (S T : iteratedHomFiber I V k x),
      iteratedHomInner I innerV k x S (c • T) = c * iteratedHomInner I innerV k x S T
  | 0, x, c, s, t => hsmulR x c s t
  | k + 1, x, c, S, T => by
    rw [iteratedHomInner_succ, iteratedHomInner_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ iteratedHomInner_smul_right innerV hsmulR k x c (S _) _

/-- **Basis independence of `iteratedHomInner`**: at step `k + 1`, the Frobenius pairing is
independent of the choice of orthonormal basis of `TangentSpace I x`. -/
theorem iteratedHomInner_succ_eq_sum_orthonormalBasis (innerV : ∀ x : M, V x → V x → ℝ)
    (haddL : ∀ x s₁ s₂ t, innerV x (s₁ + s₂) t = innerV x s₁ t + innerV x s₂ t)
    (haddR : ∀ x s t₁ t₂, innerV x s (t₁ + t₂) = innerV x s t₁ + innerV x s t₂)
    (hsmulL : ∀ (x : M) (c : ℝ) (s t : V x), innerV x (c • s) t = c * innerV x s t)
    (hsmulR : ∀ (x : M) (c : ℝ) (s t : V x), innerV x s (c • t) = c * innerV x s t)
    {ι : Type*} [Fintype ι] (k : ℕ) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (S T : iteratedHomFiber I V (k + 1) x) :
    iteratedHomInner I innerV (k + 1) x S T =
      ∑ j, iteratedHomInner I innerV k x (S (b j)) (T (b j)) :=
  clmInner_eq_sum_orthonormalBasis
    (W := iteratedHomFiber I V k x)
    (iteratedHomInner_add_left I innerV haddL k x)
    (iteratedHomInner_add_right I innerV haddR k x)
    (iteratedHomInner_smul_left I innerV hsmulL k x)
    (iteratedHomInner_smul_right I innerV hsmulR k x) b S T

/-- Symmetry of `iteratedHomInner` when `innerV` is symmetric. -/
theorem iteratedHomInner_symm (innerV : ∀ x : M, V x → V x → ℝ)
    (hsymm : ∀ x s t, innerV x s t = innerV x t s) :
    ∀ (k : ℕ) (x : M) (S T : iteratedHomFiber I V k x),
      iteratedHomInner I innerV k x S T = iteratedHomInner I innerV k x T S
  | 0, x, s, t => hsymm x s t
  | k + 1, x, S, T => by
    rw [iteratedHomInner_succ, iteratedHomInner_succ]
    exact Finset.sum_congr rfl fun _ _ ↦ iteratedHomInner_symm innerV hsymm k x _ _

/-- Nonnegativity of `iteratedHomInner` on the diagonal when `innerV` is positive semidefinite. -/
theorem iteratedHomInner_nonneg (innerV : ∀ x : M, V x → V x → ℝ)
    (hnonneg : ∀ x s, 0 ≤ innerV x s s) :
    ∀ (k : ℕ) (x : M) (S : iteratedHomFiber I V k x),
      0 ≤ iteratedHomInner I innerV k x S S
  | 0, x, s => hnonneg x s
  | k + 1, x, S => by
    rw [iteratedHomInner_succ]
    exact Finset.sum_nonneg fun _ _ ↦ iteratedHomInner_nonneg innerV hnonneg k x _

/-- The squared Frobenius norm `|T|²` of an iterated tensor in `iteratedHomFiber I V k x`. -/
def iteratedHomNormSq (innerV : ∀ x : M, V x → V x → ℝ) (k : ℕ) (x : M)
    (T : iteratedHomFiber I V k x) : ℝ :=
  iteratedHomInner I innerV k x T T

/-- Unfolding identity for `iteratedHomNormSq`. -/
theorem iteratedHomNormSq_def (innerV : ∀ x : M, V x → V x → ℝ) (k : ℕ) (x : M)
    (T : iteratedHomFiber I V k x) :
    iteratedHomNormSq I innerV k x T = iteratedHomInner I innerV k x T T := by rfl

/-- Unfolding identity for `iteratedHomNormSq` at order `0`. -/
@[simp]
theorem iteratedHomNormSq_zero (innerV : ∀ x : M, V x → V x → ℝ) (x : M) (s : V x) :
    iteratedHomNormSq I innerV 0 x s = innerV x s s := by rfl

/-- Unfolding identity for `iteratedHomNormSq` at order `k + 1`. -/
@[simp]
theorem iteratedHomNormSq_succ (innerV : ∀ x : M, V x → V x → ℝ) (k : ℕ) (x : M)
    (T : iteratedHomFiber I V (k + 1) x) :
    iteratedHomNormSq I innerV (k + 1) x T =
      ∑ i, iteratedHomNormSq I innerV k x (T (stdOrthonormalBasis ℝ (TangentSpace I x) i)) := by rfl

/-- Nonnegativity of `iteratedHomNormSq`. -/
theorem iteratedHomNormSq_nonneg (innerV : ∀ x : M, V x → V x → ℝ)
    (hnonneg : ∀ x s, 0 ≤ innerV x s s) (k : ℕ) (x : M) (T : iteratedHomFiber I V k x) :
    0 ≤ iteratedHomNormSq I innerV k x T :=
  iteratedHomInner_nonneg I innerV hnonneg k x T

/-- `iteratedHomNormSq` of the zero tensor vanishes whenever `innerV x 0 0 = 0`. -/
theorem iteratedHomNormSq_eq_zero (innerV : ∀ x : M, V x → V x → ℝ)
    (hzero : ∀ x, innerV x 0 0 = 0) :
    ∀ (k : ℕ) (x : M), iteratedHomNormSq I innerV k x 0 = 0
  | 0, x => hzero x
  | k + 1, x => by
    rw [iteratedHomNormSq_succ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact iteratedHomNormSq_eq_zero innerV hzero k x

end IteratedHomNorm

section CurvatureAndSFFDerivs

universe u v w

private lemma covariantDeriv_zero_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : _root_.CovariantDerivative I F V) (x : M) (v : TangentSpace I x) :
    cov (fun _ : M ↦ (0 : V _)) x v = 0 := by
  have hzero : MDiffAt (fun _ : M ↦ (0 : ℝ)) x := mdifferentiableAt_const
  have hsec : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (0 : V y)) x :=
    (contMDiff_zeroSection (𝕜 := ℝ) (IB := I) (F := F) (E := V) (n := ∞)).mdifferentiable
      (by simp) x
  have hleib := congrArg (fun L : TangentSpace I x →L[ℝ] V x ↦ L v)
    (cov.isCovariantDerivativeOnUniv.leibniz hsec hzero)
  have hprod : ((fun _ : M ↦ (0 : ℝ)) • (fun y : M ↦ (0 : V y))) = fun _ ↦ 0 := by
    ext y; exact zero_smul ℝ (0 : V y)
  simpa only [hprod, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    zero_smul, smul_zero, zero_add] using hleib

private lemma iteratedHomCov_zero_section
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V : M → Type u} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : _root_.CovariantDerivative I F V)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℕ) (x : M) :
    iteratedHomCov cov covT k (fun y : M ↦ (0 : iteratedHomFiber I V k y)) x = 0 :=
  ContinuousLinearMap.ext fun v ↦
    covariantDeriv_zero_section I M (iteratedHomCov cov covT k) x v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **`j`-th iterated covariant derivative `∇^j Rm`** of the Riemann curvature tensor
`(leviCivitaConnection I M).curvatureTensorCLM`, as a section of
`iteratedHomFiber I (TangentSpace I) (j + 3)`. -/
def riemCurvDeriv :
    (j : ℕ) → Π x : M, iteratedHomFiber I (TangentSpace I) (j + 3) x
  | 0 => fun x ↦
    (leviCivitaConnection I M).curvatureTensorCLM (V := fun y : M ↦ TangentSpace I y) x
  | j + 1 =>
    iteratedHomCov (leviCivitaConnection I M) (leviCivitaConnection I M) (j + 3)
      (riemCurvDeriv j)

/-- Unfolding identity for `riemCurvDeriv` at `j = 0`. -/
@[simp]
theorem riemCurvDeriv_zero (x : M) :
    riemCurvDeriv I M 0 x =
      (leviCivitaConnection I M).curvatureTensorCLM (V := fun y : M ↦ TangentSpace I y) x := by
  rfl

/-- Evaluation of `riemCurvDeriv I M 0` equals the pointwise curvature tensor `Rm`. -/
theorem riemCurvDeriv_zero_apply (x : M) (u v w : TangentSpace I x) :
    (riemCurvDeriv I M 0 x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
        u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w := by
  rw [riemCurvDeriv_zero]
  exact CovariantDerivative.curvatureTensorCLM_apply (V := fun y : M ↦ TangentSpace I y)
    (leviCivitaConnection I M) x u v w

/-- Unfolding identity for `riemCurvDeriv` at `j + 1`. -/
@[simp]
theorem riemCurvDeriv_succ (j : ℕ) (x : M) :
    riemCurvDeriv I M (j + 1) x =
      iteratedHomCov (leviCivitaConnection I M) (leviCivitaConnection I M) (j + 3)
        (riemCurvDeriv I M j) x := by rfl

/-- The squared Frobenius norm `|∇^j Rm|²` at `x : M`. -/
def riemCurvDerivNormSq (j : ℕ) (x : M) : ℝ :=
  iteratedHomNormSq I (fun _ u v ↦ inner ℝ u v) (j + 3) x (riemCurvDeriv I M j x)

/-- Unfolding identity for `riemCurvDerivNormSq`. -/
theorem riemCurvDerivNormSq_def (j : ℕ) (x : M) :
    riemCurvDerivNormSq I M j x =
      iteratedHomNormSq I (fun _ u v ↦ inner ℝ u v) (j + 3) x (riemCurvDeriv I M j x) := by rfl

/-- Nonnegativity of `|∇^j Rm|²`. -/
theorem riemCurvDerivNormSq_nonneg (j : ℕ) (x : M) :
    0 ≤ riemCurvDerivNormSq I M j x :=
  iteratedHomNormSq_nonneg I (fun _ u v ↦ inner ℝ u v)
    (fun _ _ ↦ real_inner_self_nonneg) (j + 3) x (riemCurvDeriv I M j x)

/-- On `FlatClosedBall n`, every iterated covariant derivative `∇^j Rm` vanishes identically. -/
@[simp]
theorem riemCurvDeriv_flatClosedBall (n j : ℕ) (x : FlatClosedBall n) :
    riemCurvDeriv (𝓡∂ (n + 1)) (FlatClosedBall n) j x = 0 := by
  induction j generalizing x with
  | zero =>
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
      ContinuousLinearMap.ext fun w ↦ ?_
    change (riemCurvDeriv (𝓡∂ (n + 1)) (FlatClosedBall n) 0 x :
      TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x →L[ℝ]
        TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x) u v w = 0
    rw [riemCurvDeriv_zero_apply]
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (EuclideanSpace ℝ (Fin (n + 1)))
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    have hloc := isLocalRiemannianIsometry_flatClosedBallVal n
    have hmap := hloc.mfderiv_curvatureTensor x u v w
    rw [curvatureTensor_leviCivitaConnection_model_space (flatClosedBallVal n x)] at hmap
    exact (hloc.isInvertible_mfderiv x).injective (hmap.trans (map_zero _).symm)
  | succ j ih =>
    rw [riemCurvDeriv_succ]
    have hfn : riemCurvDeriv (𝓡∂ (n + 1)) (FlatClosedBall n) j = fun _ ↦ 0 := funext ih
    rw [hfn]
    exact iteratedHomCov_zero_section
      (leviCivitaConnection (𝓡∂ (n + 1)) (FlatClosedBall n))
      (leviCivitaConnection (𝓡∂ (n + 1)) (FlatClosedBall n)) (j + 3) x

/-- On `FlatClosedBall n`, `|∇^j Rm|² = 0` everywhere for every `j : ℕ`. -/
@[simp]
theorem riemCurvDerivNormSq_flatClosedBall (n j : ℕ) (x : FlatClosedBall n) :
    riemCurvDerivNormSq (𝓡∂ (n + 1)) (FlatClosedBall n) j x = 0 := by
  rw [riemCurvDerivNormSq_def, riemCurvDeriv_flatClosedBall]
  exact iteratedHomNormSq_eq_zero (𝓡∂ (n + 1)) (fun _ u v ↦ inner ℝ u v)
    (fun _ ↦ inner_zero_left 0) (j + 3) x

section BoundarySFFDeriv

variable {n : ℕ} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The **`j`-th tangential iterated covariant derivative `∇_⊤^j II`** of the boundary
second fundamental form (represented via `boundaryShapeOperator`). -/
def boundarySFFDeriv :
    (j : ℕ) → Π y : ↥((𝓡∂ (n + 1)).boundary M'),
      iteratedHomFiber (𝓡 n) (TangentSpace (𝓡 n)) (j + 1) y
  | 0 => fun y ↦ boundaryShapeOperator y
  | j + 1 =>
    iteratedHomCov (leviCivitaConnection (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M'))
      (leviCivitaConnection (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M')) (j + 1)
      (boundarySFFDeriv j)

/-- Unfolding identity for `boundarySFFDeriv` at `j = 0`. -/
@[simp]
theorem boundarySFFDeriv_zero (y : ↥((𝓡∂ (n + 1)).boundary M')) :
    boundarySFFDeriv (n := n) (M' := M') 0 y = boundaryShapeOperator y := by rfl

/-- Unfolding identity for `boundarySFFDeriv` at `j + 1`. -/
@[simp]
theorem boundarySFFDeriv_succ (j : ℕ) (y : ↥((𝓡∂ (n + 1)).boundary M')) :
    boundarySFFDeriv (n := n) (M' := M') (j + 1) y =
      iteratedHomCov (leviCivitaConnection (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M'))
        (leviCivitaConnection (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M')) (j + 1)
        (boundarySFFDeriv (n := n) (M' := M') j) y := by rfl

/-- The squared Frobenius norm `|∇_⊤^j II|²` at `y : ∂M'`. -/
def boundarySFFDerivNormSq (j : ℕ) (y : ↥((𝓡∂ (n + 1)).boundary M')) : ℝ :=
  iteratedHomNormSq (𝓡 n) (fun _ u v ↦ inner ℝ u v) (j + 1) y
    (boundarySFFDeriv (n := n) (M' := M') j y)

/-- Unfolding identity for `boundarySFFDerivNormSq`. -/
theorem boundarySFFDerivNormSq_def (j : ℕ) (y : ↥((𝓡∂ (n + 1)).boundary M')) :
    boundarySFFDerivNormSq (n := n) (M' := M') j y =
      iteratedHomNormSq (𝓡 n) (fun _ u v ↦ inner ℝ u v) (j + 1) y
        (boundarySFFDeriv (n := n) (M' := M') j y) := by rfl

/-- Nonnegativity of `|∇_⊤^j II|²`. -/
theorem boundarySFFDerivNormSq_nonneg (j : ℕ) (y : ↥((𝓡∂ (n + 1)).boundary M')) :
    0 ≤ boundarySFFDerivNormSq (n := n) (M' := M') j y :=
  iteratedHomNormSq_nonneg (𝓡 n) (fun _ u v ↦ inner ℝ u v)
    (fun _ _ ↦ real_inner_self_nonneg) (j + 1) y (boundarySFFDeriv (n := n) (M' := M') j y)

private lemma boundarySFFDeriv_succ_eq_zero_of_eq_zero {j : ℕ}
    (h : ∀ y : ↥((𝓡∂ (n + 1)).boundary M'), boundarySFFDeriv (n := n) (M' := M') j y = 0)
    (y : ↥((𝓡∂ (n + 1)).boundary M')) :
    boundarySFFDeriv (n := n) (M' := M') (j + 1) y = 0 := by
  rw [boundarySFFDeriv_succ]
  have hfn : boundarySFFDeriv (n := n) (M' := M') j = fun _ ↦ 0 := funext h
  rw [hfn]
  exact iteratedHomCov_zero_section
    (leviCivitaConnection (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M'))
    (leviCivitaConnection (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M')) (j + 1) y

/-- On `∂(FlatClosedBall n)`, `|II|² = n` at `j = 0`. -/
@[simp]
theorem boundarySFFDerivNormSq_zero_flatClosedBall {n : ℕ}
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) :
    boundarySFFDerivNormSq (n := n) (M' := FlatClosedBall n) 0 y = (n : ℝ) := by
  rw [boundarySFFDerivNormSq_def, iteratedHomNormSq_succ, boundarySFFDeriv_zero,
    boundaryShapeOperator_flatClosedBall]
  trans ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)), (1 : ℝ)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y) i)
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y) i) = 1
    rw [real_inner_self_eq_norm_sq,
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)).orthonormal.1 i, one_pow]
  · simp [_root_.TauCeti.finrank_tangentSpace]

/-- On `∂(FlatClosedBall n)`, every higher tangential covariant derivative `∇_⊤^(j+1) II` vanishes
identically. -/
theorem boundarySFFDeriv_succ_flatClosedBall {n j : ℕ}
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) :
    boundarySFFDeriv (n := n) (M' := FlatClosedBall n) (j + 1) y = 0 := by
  induction j generalizing y with
  | zero =>
    let B := ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))
    let covB := leviCivitaConnection (𝓡 n) B
    rw [boundarySFFDeriv_succ]
    have hfun : boundarySFFDeriv (n := n) (M' := FlatClosedBall n) 0 =
        fun z : B ↦ ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) z) :=
      funext fun z ↦ (boundarySFFDeriv_zero z).trans (boundaryShapeOperator_flatClosedBall z)
    rw [hfun]
    exact CovariantDerivative.hom_id covB y
  | succ j ih =>
    exact boundarySFFDeriv_succ_eq_zero_of_eq_zero ih y

/-- On `∂(FlatClosedBall n)`, `|∇_⊤^(j+1) II|² = 0` for every `j : ℕ`. -/
@[simp]
theorem boundarySFFDerivNormSq_succ_flatClosedBall {n j : ℕ}
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) :
    boundarySFFDerivNormSq (n := n) (M' := FlatClosedBall n) (j + 1) y = 0 := by
  rw [boundarySFFDerivNormSq_def, boundarySFFDeriv_succ_flatClosedBall]
  exact iteratedHomNormSq_eq_zero (𝓡 n) (fun _ u v ↦ inner ℝ u v)
    (fun _ ↦ inner_zero_left 0) (j + 1 + 1) y

end BoundarySFFDeriv

end CurvatureAndSFFDerivs

end RiemannianGeometry

end
