/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.MvPolynomial.SphericalLayerPotential
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Three-Dimensional Single-Layer Potentials, Resonator Families, and Spherical Spectra

Foundational theory of three-dimensional Laplace single-layer potentials on bounded Lipschitz and
$C^{1,s}$ domains in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with normalized surface measure
`TauCeti.PDE.euclideanSurfaceMeasure`:
1. Laplace Green kernel $G(x) = -(4\pi \|x\|)^{-1}$, real/complex boundary single-layer
   potentials, and the $\pi / 4$ scaling bridge to `MeasureTheory.frontierSurfaceMeasure`.
2. $C^{1,s}$ resonator inclusions (`isResonatorInclusion_ball`), finite disjoint resonator unions,
   and orthogonal $L^2(\partial\Omega)$ component indicator classes.
3. Intrinsic boundary Sobolev space $H^1(\partial\Omega)$ via local $W^{1,2}$ chart pullbacks
   (`TauCeti.W1p`), submodule structures, and $C^1$ / indicator membership.
4. Weakly singular Schur kernel bound, bounded `singleLayerOp` and `complexSingleLayerOp`
   on $L^2(\partial\Omega)$, and $L^2$ self-adjointness.
5. Exact ball surface-measure pushforward, sphere single-layer integral $-R$, harmonic eigenvalues
   $-R / (2n + 1)$, and non-existence of a bounded $L^2 \to L^2$ left-inverse.

## Main declarations

* `LayerPotential.laplaceGreen3D`, `LayerPotential.laplaceGreen3D_eq`,
  `LayerPotential.singleLayerPotential3D`, `LayerPotential.complexSingleLayerPotential3D`,
  `LayerPotential.euclideanSurfaceMeasure_eq_smul_frontierSurfaceMeasure`.
* `LayerPotential.IsResonatorInclusion`, `LayerPotential.isResonatorInclusion_ball`,
  `LayerPotential.IsDisjointResonatorFamily`, `LayerPotential.componentIndicatorLp`,
  `LayerPotential.IsDisjointResonatorFamily.isBoundedCkHolderDomain_iUnion`,
  `LayerPotential.complexComponentIndicatorLp`, `LayerPotential.inner_componentIndicatorLp`.
* `LayerPotential.MemRealBoundaryH1`, `LayerPotential.realBoundaryH1Submodule`,
  `LayerPotential.MemBoundaryH1`, `LayerPotential.boundaryH1Submodule`,
  `LayerPotential.memRealBoundaryH1_of_contDiff`,
  `LayerPotential.memRealBoundaryH1_componentIndicatorLp`.
* `LayerPotential.singleLayerOp`, `LayerPotential.coeFn_singleLayerOp`,
  `LayerPotential.inner_singleLayerOp_eq`, `LayerPotential.complexSingleLayerOp`.
* `LayerPotential.euclideanSurfaceMeasure_ball_eq_smul_map_toSphere`,
  `LayerPotential.integral_laplaceGreen3D_ball_eq_neg_radius`,
  `LayerPotential.boundaryConstOneLp`, `LayerPotential.singleLayerOp_ball_const_one`,
  `LayerPotential.not_exists_leftInverse_singleLayerOp_ball`.
-/

public section

noncomputable section

namespace LayerPotential

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Topology

private lemma ae_of_forall_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ x ∈ frontier Ω, P x) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, P x := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall h

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (EuclideanSpace ℝ (Fin 3))) (T : Set (EuclideanSpace ℝ (Fin 3))) :
    (∑ a ∈ s, μ a) T = ∑ a ∈ s, μ a T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma isFiniteMeasure_euclideanSurfaceMeasure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  ⟨by rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
      have hlt :=
        TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
      rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
        inter_self] at hlt⟩

/-! ### 1. Three-Dimensional Laplace Green Kernel, Surface Measure Bridge, and Potentials -/

section GreenAndPotentials

/-- Fundamental solution $G(x) = -(4\pi \|x\|)^{-1}$ of the three-dimensional Laplacian
$\Delta G = \delta_0$, defined as `-TauCeti.newtonianKernel 3 x` (totalized to $0$ at $0$). -/
def laplaceGreen3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ := -TauCeti.newtonianKernel 3 x

/-- Definitional unfolding of `LayerPotential.laplaceGreen3D`. -/
theorem laplaceGreen3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D x = -TauCeti.newtonianKernel 3 x := by rfl

/-- Explicit formula $G(x) = -(4\pi \|x\|)^{-1}$ for `LayerPotential.laplaceGreen3D`. -/
theorem laplaceGreen3D_eq (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D x = -(4 * Real.pi * ‖x‖)⁻¹ := by
  rw [laplaceGreen3D_def, TauCeti.newtonianKernel_three]

@[simp, grind =] theorem laplaceGreen3D_zero : laplaceGreen3D 0 = 0 := by
  simp [laplaceGreen3D_def]

@[simp, grind =] theorem laplaceGreen3D_neg (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D (-x) = laplaceGreen3D x := by simp [laplaceGreen3D_eq]

/-- Symmetry $G(x - y) = G(y - x)$ of the three-dimensional Laplace Green kernel. -/
theorem laplaceGreen3D_sub_comm (x y : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D (x - y) = laplaceGreen3D (y - x) := by rw [← neg_sub, laplaceGreen3D_neg]

/-- Away from the origin, `LayerPotential.laplaceGreen3D` is strictly negative. -/
theorem laplaceGreen3D_neg_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    laplaceGreen3D x < 0 := by
  rw [laplaceGreen3D_def, neg_lt_zero]; exact TauCeti.newtonianKernel_pos 3 le_rfl hx

/-- Away from the pole $y$, $z \mapsto G(z - y)$ is harmonic. -/
theorem harmonicAt_laplaceGreen3D_sub {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    InnerProductSpace.HarmonicAt (fun z ↦ laplaceGreen3D (z - y)) x := by
  have h : (fun z ↦ laplaceGreen3D (z - y)) = -fun z ↦ TauCeti.newtonianKernel 3 (z - y) := by
    ext z; rw [laplaceGreen3D_def, Pi.neg_apply]
  rw [h]; exact (TauCeti.harmonicAt_newtonianKernel_sub 3 hxy).neg

/-- Exact normalization bridge in $\mathbb{R}^3$: `TauCeti.PDE.euclideanSurfaceMeasure Ω` equals
$(\pi / 4)$ times `MeasureTheory.frontierSurfaceMeasure Ω`. -/
theorem euclideanSurfaceMeasure_eq_smul_frontierSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.euclideanSurfaceMeasure Ω =
      ENNReal.ofReal (Real.pi / 4) • MeasureTheory.frontierSurfaceMeasure Ω := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, MeasureTheory.frontierSurfaceMeasure_def,
    TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2, Measure.restrict_smul]
  congr 1
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Real-valued single-layer potential
$\mathcal{S}_\Omega[\varphi](x) = \int_{\partial\Omega} G(x - y)\,\varphi(y)\,d\sigma(y)$. -/
def singleLayerPotential3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, laplaceGreen3D (x - y) * φ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω

/-- Definitional unfolding of `LayerPotential.singleLayerPotential3D`. -/
theorem singleLayerPotential3D_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    singleLayerPotential3D Ω φ x =
      ∫ y, laplaceGreen3D (x - y) * φ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by rfl

@[simp, grind =] theorem singleLayerPotential3D_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : singleLayerPotential3D Ω 0 x = 0 := by
  simp [singleLayerPotential3D_def]

/-- Complex-valued single-layer potential
$\mathcal{S}_\Omega[\varphi](x) = \int_{\partial\Omega} G(x - y)\,\varphi(y)\,d\sigma(y)$. -/
def complexSingleLayerPotential3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, (laplaceGreen3D (x - y) : ℂ) * φ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω

/-- Definitional unfolding of `LayerPotential.complexSingleLayerPotential3D`. -/
theorem complexSingleLayerPotential3D_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    complexSingleLayerPotential3D Ω φ x =
      ∫ y, (laplaceGreen3D (x - y) : ℂ) * φ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by rfl

@[simp, grind =] theorem complexSingleLayerPotential3D_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : complexSingleLayerPotential3D Ω 0 x = 0 := by
  simp [complexSingleLayerPotential3D_def]

/-- Compatibility of `complexSingleLayerPotential3D` with real-valued densities. -/
theorem complexSingleLayerPotential3D_ofReal (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    complexSingleLayerPotential3D Ω (fun y ↦ (φ y : ℂ)) x =
      (singleLayerPotential3D Ω φ x : ℂ) := by
  rw [complexSingleLayerPotential3D_def, singleLayerPotential3D_def]
  simp_rw [← Complex.ofReal_mul]; exact integral_ofReal

end GreenAndPotentials

/-! ### 2. Resonator Inclusions, Ball Witness, and Finite Disjoint Resonator Families -/

section ResonatorFamilies

/-- A subset $D \subseteq \mathbb{R}^3$ is a $C^{1,s}$ resonator inclusion ($s \in (0, 1]$) if it
is a connected bounded $C^{1,s}$ domain whose exterior $\mathbb{R}^3 \setminus \overline{D}$ is
also connected. -/
def IsResonatorInclusion (s : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  0 < s ∧ s ≤ 1 ∧ TauCeti.PDE.IsBoundedCkHolderDomain 1 s D ∧
    IsConnected D ∧ IsConnected (closure D)ᶜ

/-- Definitional unfolding of `LayerPotential.IsResonatorInclusion`. -/
theorem isResonatorInclusion_def (s : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) :
    IsResonatorInclusion s D =
      (0 < s ∧ s ≤ 1 ∧ TauCeti.PDE.IsBoundedCkHolderDomain 1 s D ∧
        IsConnected D ∧ IsConnected (closure D)ᶜ) := by rfl

@[simp, grind =] theorem isResonatorInclusion_iff {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))} :
    IsResonatorInclusion s D ↔
      0 < s ∧ s ≤ 1 ∧ TauCeti.PDE.IsBoundedCkHolderDomain 1 s D ∧
        IsConnected D ∧ IsConnected (closure D)ᶜ := by rfl

/-- Positivity $0 < s$ of the Hölder exponent of a resonator inclusion. -/
theorem IsResonatorInclusion.holder_pos {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : 0 < s := h.1

/-- Upper bound $s \le 1$ on the Hölder exponent of a resonator inclusion. -/
theorem IsResonatorInclusion.holder_le_one {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : s ≤ 1 := h.2.1

/-- Every resonator inclusion is a bounded $C^{1,s}$ domain. -/
theorem IsResonatorInclusion.isBoundedCkHolderDomain {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : TauCeti.PDE.IsBoundedCkHolderDomain 1 s D := h.2.2.1

/-- Every resonator inclusion is a bounded Lipschitz domain. -/
theorem IsResonatorInclusion.isBoundedLipschitzDomain {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : MeasureTheory.IsBoundedLipschitzDomain D :=
  h.isBoundedCkHolderDomain.isBoundedLipschitzDomain

/-- Every resonator inclusion is open. -/
theorem IsResonatorInclusion.isOpen {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : IsOpen D := h.isBoundedCkHolderDomain.isOpen

/-- Every resonator inclusion is bounded. -/
theorem IsResonatorInclusion.isBounded {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : Bornology.IsBounded D := h.isBoundedCkHolderDomain.isBounded

/-- Every resonator inclusion is nonempty. -/
theorem IsResonatorInclusion.nonempty {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : D.Nonempty := h.isBoundedCkHolderDomain.nonempty

/-- Every resonator inclusion is connected. -/
theorem IsResonatorInclusion.isConnected {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) : IsConnected D := h.2.2.2.1

/-- The exterior $\mathbb{R}^3 \setminus \overline{D}$ of a resonator inclusion is connected. -/
theorem IsResonatorInclusion.isConnected_compl_closure {s : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (h : IsResonatorInclusion s D) :
    IsConnected (closure D)ᶜ := h.2.2.2.2

/-- Every resonator inclusion has strictly positive surface area. -/
theorem IsResonatorInclusion.euclideanSurfaceMeasure_univ_pos {s : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (h : IsResonatorInclusion s D) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure D univ :=
  (TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    h.isBoundedLipschitzDomain h.nonempty).trans_le (measure_mono (subset_univ _))

/-- Every resonator inclusion has finite surface area. -/
theorem IsResonatorInclusion.euclideanSurfaceMeasure_univ_lt_top {s : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (h : IsResonatorInclusion s D) :
    TauCeti.PDE.euclideanSurfaceMeasure D univ < ⊤ :=
  (isFiniteMeasure_euclideanSurfaceMeasure h.isBoundedLipschitzDomain).measure_univ_lt_top

private lemma isPreconnected_segment_image {p q : EuclideanSpace ℝ (Fin 3)} :
    IsPreconnected ((fun t : ℝ ↦ (1 - t) • p + t • q) '' Icc (0 : ℝ) 1) :=
  (convex_Icc (0 : ℝ) 1).isPreconnected.image _
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn

private lemma isConnected_compl_closedBall_fin_three (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) : IsConnected (closedBall x₀ R)ᶜ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he₀₂_orth : ⟪e₀, e₂⟫_ℝ = 0 := by simp [e₀, e₂, EuclideanSpace.inner_single_right]
  let p_north : EuclideanSpace ℝ (Fin 3) := x₀ + (2 * R) • e₂
  have hp_mem : p_north ∈ (closedBall x₀ R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), he₂_norm, mul_one]; linarith
  refine ⟨⟨p_north, hp_mem⟩, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
  have hconn (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ (closedBall x₀ R)ᶜ) :
      ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
        S ⊆ (closedBall x₀ R)ᶜ ∧ z ∈ S ∧ p_north ∈ S ∧ IsPreconnected S := by
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
    set v := z - x₀
    have hv_pos : 0 < ‖v‖ := hR.trans hz
    let z' : EuclideanSpace ℝ (Fin 3) := x₀ + (1 + 2 * R / ‖v‖) • v
    let w : EuclideanSpace ℝ (Fin 3) := if 0 ≤ v 0 then e₀ else -e₀
    have hw_norm : ‖w‖ = 1 := by dsimp [w]; split_ifs <;> simp [he₀_norm]
    have hw_orth : ⟪w, e₂⟫_ℝ = 0 := by dsimp [w]; split_ifs <;> simp [he₀₂_orth]
    have hvw_nonneg : 0 ≤ ⟪v, w⟫_ℝ := by
      dsimp [w]; split_ifs with hv0
      · simpa [e₀, EuclideanSpace.inner_single_right] using hv0
      · linarith [show ⟪v, -e₀⟫_ℝ = -v 0 by simp [e₀, EuclideanSpace.inner_single_right]]
    let q : EuclideanSpace ℝ (Fin 3) := x₀ + (2 * R) • w
    let S₁ := (fun t : ℝ ↦ (1 - t) • z + t • z') '' Icc (0 : ℝ) 1
    let S₂ := (fun t : ℝ ↦ (1 - t) • z' + t • q) '' Icc (0 : ℝ) 1
    let S₃ := (fun t : ℝ ↦ (1 - t) • q + t • p_north) '' Icc (0 : ℝ) 1
    have hquad (t : ℝ) : (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hS₁_sub : S₁ ⊆ (closedBall x₀ R)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩; rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hvec : ((1 - t) • z + t • z') - x₀ = (1 + t * (2 * R / ‖v‖)) • v := by
        dsimp [z', v]; module
      rw [hvec, norm_smul, Real.norm_of_nonneg (by have := ht.1; positivity)]
      nlinarith [show 0 ≤ t * (2 * R / ‖v‖) * ‖v‖ by have := ht.1; positivity]
    have hS₂_sub : S₂ ⊆ (closedBall x₀ R)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩; rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      set c := 1 + 2 * R / ‖v‖
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have hcv : 2 * R < c * ‖v‖ := by
        dsimp [c]; rw [add_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']; linarith
      have hvec : ((1 - t) • z' + t • q) - x₀ = ((1 - t) * c) • v + (t * (2 * R)) • w := by
        dsimp [z', q]; module
      have hsq : R ^ 2 < ‖((1 - t) • z' + t • q) - x₀‖ ^ 2 := by
        rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hw_norm, one_pow, mul_one,
          real_inner_smul_left, real_inner_smul_right]
        have h1 : 0 ≤ 2 * (((1 - t) * c) * ((t * (2 * R)) * ⟪v, w⟫_ℝ)) := by
          have := ht.1; have := sub_nonneg.mpr ht.2; positivity
        have hcv2 : 4 * R ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by nlinarith
        have h2 : (1 - t) ^ 2 * (4 * R ^ 2) ≤ ((1 - t) * c) ^ 2 * ‖v‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hcv2 (sq_nonneg (1 - t)),
            show ((1 - t) * c) ^ 2 * ‖v‖ ^ 2 = (1 - t) ^ 2 * (c ^ 2 * ‖v‖ ^ 2) by ring]
        nlinarith [hquad t, sq_pos_of_pos hR]
      nlinarith [norm_nonneg (((1 - t) • z' + t • q) - x₀)]
    have hS₃_sub : S₃ ⊆ (closedBall x₀ R)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩; rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      have hvec : ((1 - t) • q + t • p_north) - x₀ =
          ((1 - t) * (2 * R)) • w + (t * (2 * R)) • e₂ := by dsimp [q, p_north]; module
      have hsq : R ^ 2 < ‖((1 - t) • q + t • p_north) - x₀‖ ^ 2 := by
        rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hw_norm, he₂_norm, one_pow, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, hw_orth, mul_zero, mul_zero]
        nlinarith [hquad t, sq_pos_of_pos hR]
      nlinarith [norm_nonneg (((1 - t) • q + t • p_north) - x₀)]
    have h12 : IsPreconnected (S₁ ∪ S₂) := isPreconnected_segment_image.union'
      ⟨z', ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
      isPreconnected_segment_image
    exact ⟨(S₁ ∪ S₂) ∪ S₃, union_subset (union_subset hS₁_sub hS₂_sub) hS₃_sub,
      Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩),
      Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
      h12.union' ⟨q, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩ isPreconnected_segment_image⟩
  obtain ⟨Sx, hSx_sub, hx_Sx, hp_Sx, hSx_pre⟩ := hconn x hx
  obtain ⟨Sy, hSy_sub, hy_Sy, hp_Sy, hSy_pre⟩ := hconn y hy
  exact ⟨Sx ∪ Sy, union_subset hSx_sub hSy_sub, Or.inl hx_Sx, Or.inr hy_Sy,
    hSx_pre.union' ⟨p_north, hp_Sx, hp_Sy⟩ hSy_pre⟩

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^3$ ($R > 0$) is a $C^{1,s}$ resonator
inclusion for all $s \in (0, 1]$. -/
theorem isResonatorInclusion_ball {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : IsResonatorInclusion s (ball x₀ R) := by
  refine ⟨hs₀, hs₁, TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl hs₀.le hs₁ hR x₀,
    (convex_ball x₀ R).isConnected ⟨x₀, mem_ball_self hR⟩, ?_⟩
  rw [closure_ball x₀ hR.ne']
  exact isConnected_compl_closedBall_fin_three x₀ hR

/-- Translation invariance of `LayerPotential.IsResonatorInclusion`. -/
theorem IsResonatorInclusion.translate {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsResonatorInclusion s D) (v : EuclideanSpace ℝ (Fin 3)) :
    IsResonatorInclusion s ((fun x ↦ x + v) '' D) := by
  let Q : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v
  have hQ_eq : (fun x ↦ x + v) = ⇑Q := by ext x; simp [Q, vadd_eq_add, add_comm]
  rw [hQ_eq]
  refine ⟨h.holder_pos, h.holder_le_one,
    (TauCeti.PDE.isBoundedCkHolderDomain_image_iff Q D).mpr h.isBoundedCkHolderDomain,
    h.isConnected.image Q Q.continuous.continuousOn, ?_⟩
  rw [← Q.coe_toHomeomorph, ← Q.toHomeomorph.image_closure, ← Q.toHomeomorph.image_compl,
    Q.coe_toHomeomorph]
  exact h.isConnected_compl_closure.image Q Q.continuous.continuousOn

/-- A finite family $(\Omega_a)_{a \in \iota}$ of subsets of $\mathbb{R}^3$ is a disjoint
resonator family of regularity $C^{1,s}$ if every $\Omega_a$ is a resonator inclusion and the
closures $\overline{\Omega_a}$ are pairwise disjoint. -/
def IsDisjointResonatorFamily {ι : Type*} (s : ℝ)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ a, IsResonatorInclusion s (Ω a)) ∧
    Pairwise fun a b ↦ Disjoint (closure (Ω a)) (closure (Ω b))

/-- Definitional unfolding of `LayerPotential.IsDisjointResonatorFamily`. -/
theorem isDisjointResonatorFamily_def {ι : Type*} (s : ℝ)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    IsDisjointResonatorFamily s Ω =
      ((∀ a, IsResonatorInclusion s (Ω a)) ∧
        Pairwise fun a b ↦ Disjoint (closure (Ω a)) (closure (Ω b))) := by rfl

@[simp, grind =] theorem isDisjointResonatorFamily_iff {ι : Type*} {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} :
    IsDisjointResonatorFamily s Ω ↔
      (∀ a, IsResonatorInclusion s (Ω a)) ∧
        Pairwise fun a b ↦ Disjoint (closure (Ω a)) (closure (Ω b)) := by rfl

/-- Restricting a disjoint resonator family along an injection preserves
`IsDisjointResonatorFamily`. -/
theorem IsDisjointResonatorFamily.comp_injective {ι κ : Type*}
    {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {f : κ → ι} (hf : Function.Injective f) :
    IsDisjointResonatorFamily s (fun k ↦ Ω (f k)) :=
  ⟨fun k ↦ hfam.1 (f k), hfam.2.comp_of_injective hf⟩

/-- Translating every component of a disjoint resonator family by a common vector preserves
`IsDisjointResonatorFamily`. -/
theorem IsDisjointResonatorFamily.translate {ι : Type*} {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsDisjointResonatorFamily s (fun a ↦ (fun x ↦ x + v) '' Ω a) := by
  let Q := (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v).toHomeomorph
  have hQ (S : Set (EuclideanSpace ℝ (Fin 3))) : (fun x ↦ x + v) '' S = Q '' S := by
    ext x; simp [Q, vadd_eq_add, add_comm]
  refine ⟨fun a ↦ (hfam.1 a).translate v, fun a b hab ↦ ?_⟩
  dsimp only; rw [hQ (Ω a), hQ (Ω b), ← Q.image_closure, ← Q.image_closure]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact Set.disjoint_left.mp (hfam.2 hab) hx (Q.injective hxy ▸ hy)

/-- Single-ball resonator family indexed by `Unit`. -/
theorem isDisjointResonatorFamily_single_ball {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsDisjointResonatorFamily s (fun _ : Unit ↦ ball x₀ R) :=
  ⟨fun _ ↦ isResonatorInclusion_ball hs₀ hs₁ hR x₀, fun _ _ h ↦ (h rfl).elim⟩

/-- The frontier of the union of a finite disjoint resonator family equals the union of its
component frontiers. -/
theorem IsDisjointResonatorFamily.frontier_iUnion_eq {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    frontier (⋃ a, Ω a) = ⋃ a, frontier (Ω a) := by
  have hopen_all : IsOpen (⋃ a, Ω a) := isOpen_iUnion fun a ↦ (hfam.1 a).isOpen
  ext x
  simp only [frontier, hopen_all.interior_eq, closure_iUnion_of_finite, Set.mem_sdiff, mem_iUnion]
  refine ⟨fun ⟨⟨a, hxa⟩, hxnot⟩ ↦ ⟨a, hxa, fun hxint ↦ hxnot ⟨a, interior_subset hxint⟩⟩,
    fun ⟨a, hxa, hxnot_int⟩ ↦ ⟨⟨a, hxa⟩, fun ⟨b, hxb⟩ ↦ ?_⟩⟩
  rcases eq_or_ne a b with rfl | hab
  · exact hxnot_int (by rwa [(hfam.1 a).isOpen.interior_eq])
  · exact Set.disjoint_left.mp (hfam.2 hab) hxa (subset_closure hxb)

/-- Pairwise disjointness of the component frontiers in a disjoint resonator family. -/
theorem IsDisjointResonatorFamily.pairwise_disjoint_frontier {ι : Type*} {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    Pairwise fun a b ↦ Disjoint (frontier (Ω a)) (frontier (Ω b)) :=
  fun _ _ hab ↦ (hfam.2 hab).mono frontier_subset_closure frontier_subset_closure

private lemma exists_pos_ball_disjoint_of_compact_disjoint
    {K L : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsClosed L) (hdisj : Disjoint K L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, Disjoint (ball x δ) L := by
  have hsub : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ Disjoint (ball z (2 * r)) L := fun z hz ↦ by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp hL.isOpen_compl z (Set.disjoint_left.mp hdisj hz)
    exact ⟨ε / 2, half_pos hε, by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact Set.disjoint_left.mpr fun y hy hyL ↦ hball hy hyL⟩
  choose r hr_pos hr_disj using fun z : K ↦ hsub z.1 z.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.1 (r z))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  obtain ⟨x₀, hx₀⟩ := hKne
  rcases mem_iUnion₂.mp (ht hx₀) with ⟨z₀, hz₀t, _⟩
  have ht_ne : t.Nonempty := ⟨z₀, hz₀t⟩
  refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hr_pos z, fun x hx ↦ ?_⟩
  rcases mem_iUnion₂.mp (ht hx) with ⟨z, hzt, hxz⟩
  have hle : t.inf' ht_ne r ≤ r z := Finset.inf'_le r hzt
  refine (hr_disj z).mono_left fun y hy ↦ ?_
  rw [mem_ball] at hy hxz ⊢; linarith [dist_triangle y x z.1]

/-- The union $\bigcup_{a \in \iota} \Omega_a$ of a nonempty finite disjoint resonator family of
regularity $C^{1,s}$ is itself a bounded $C^{1,s}$ domain. -/
theorem IsDisjointResonatorFamily.isBoundedCkHolderDomain_iUnion {ι : Type*} [Finite ι]
    [Nonempty ι] {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hfam : IsDisjointResonatorFamily s Ω) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 s (⋃ a, Ω a) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  have hs₀ : 0 < s := (hfam.1 a₀).holder_pos
  have hs₁ : s ≤ 1 := (hfam.1 a₀).holder_le_one
  have hex (a : ι) : ∃ r₀ M : ℝ, MeasureTheory.HasCkHolderBoundary 1 s r₀ M (Ω a) :=
    (TauCeti.PDE.isBoundedCkHolderDomain_iff.mp (hfam.1 a).isBoundedCkHolderDomain).2.2.2
  choose rA MA hckA using hex
  have hrA_pos (a : ι) : 0 < rA a := (MeasureTheory.hasCkHolderBoundary_iff.mp (hckA a)).2.2.2.2.1
  have hMA_pos (a : ι) : 0 < MA a :=
    (MeasureTheory.hasCkHolderBoundary_iff.mp (hckA a)).2.2.2.2.2.1
  have hsep (a : ι) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure (Ω a), Disjoint (ball x δ) (⋃ b ∈ ({a}ᶜ : Set ι), closure (Ω b)) :=
    exists_pos_ball_disjoint_of_compact_disjoint
      (isCompact_of_isClosed_isBounded isClosed_closure (hfam.1 a).isBounded.closure)
      ((hfam.1 a).nonempty.mono subset_closure)
      (Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦ isClosed_closure)
      (Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hfam.2 (Ne.symm (Set.mem_compl_singleton_iff.mp hb)))
  choose δA hδA_pos hδA_disj using hsep
  let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty MA
  have hM'_ge (a : ι) : MA a ≤ M' := Finset.le_sup' MA (Finset.mem_univ a)
  have hM'_pos : 0 < M' := (hMA_pos a₀).trans_le (hM'_ge a₀)
  let rCand (a : ι) : ℝ := min (rA a * ((2 * MA a + 2) / (2 * M' + 2))) (δA a / (2 * M' + 3))
  have hrCand_pos (a : ι) : 0 < rCand a :=
    lt_min (mul_pos (hrA_pos a) (div_pos (by linarith [hMA_pos a]) (by positivity)))
      (div_pos (hδA_pos a) (by positivity))
  let r' : ℝ := Finset.univ.inf' Finset.univ_nonempty rCand
  have hr'_pos : 0 < r' := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hrCand_pos a
  have hr'_le (a : ι) : r' ≤ rCand a := Finset.inf'_le rCand (Finset.mem_univ a)
  rw [TauCeti.PDE.isBoundedCkHolderDomain_iff]
  refine ⟨by omega, Bornology.isBounded_iUnion.mpr fun a ↦ (hfam.1 a).isBounded,
    let ⟨x, hx⟩ := (hfam.1 a₀).nonempty; ⟨x, mem_iUnion.mpr ⟨a₀, hx⟩⟩,
    r', M', MeasureTheory.hasCkHolderBoundary_iff.mpr
      ⟨by omega, le_rfl, hs₀.le, hs₁, hr'_pos, hM'_pos,
        isOpen_iUnion fun a ↦ (hfam.1 a).isOpen, fun z hz ↦ ?_⟩⟩
  rw [hfam.frontier_iUnion_eq, mem_iUnion] at hz; rcases hz with ⟨a, hza⟩
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ :=
    (MeasureTheory.hasCkHolderBoundary_iff.mp (hckA a)).2.2.2.2.2.2.2 z hza
  refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (hM'_ge a),
    fun hs x y ↦ (hhold hs x y).trans (mul_le_mul_of_nonneg_right (hM'_ge a)
      (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
  have hvert_le : (2 * M' + 2) * r' ≤ (2 * MA a + 2) * rA a := by
    have h1 : r' ≤ rA a * ((2 * MA a + 2) / (2 * M' + 2)) := (hr'_le a).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M' + 2)
    have hne_d : (2 * M' + 2 : ℝ) ≠ 0 := by positivity
    calc (2 * M' + 2) * r' ≤ (2 * M' + 2) * (rA a * ((2 * MA a + 2) / (2 * M' + 2))) := h2
      _ = (2 * MA a + 2) * rA a := by field_simp
  have hr'_le_rA : r' ≤ rA a := by nlinarith [hM'_ge a, hr'_pos, hrA_pos a]
  have hcyl_sub : MeasureTheory.boundaryCylinder 3 r' M' ⊆
      MeasureTheory.boundaryCylinder 3 (rA a) (MA a) := fun y hy ↦ by
    rcases MeasureTheory.mem_boundaryCylinder.mp hy with ⟨ht, hv⟩
    exact MeasureTheory.mem_boundaryCylinder.mpr ⟨ht.trans_le hr'_le_rA, hv.trans_le hvert_le⟩
  have hnot_other (y : EuclideanSpace ℝ (Fin 3))
      (hy : y ∈ MeasureTheory.boundaryCylinder 3 r' M') {b : ι} (hb : b ≠ a) :
      C.fromCoord y ∉ closure (Ω b) := by
    rcases MeasureTheory.mem_boundaryCylinder.mp hy with ⟨ht, hv⟩
    have hsq : ‖y‖ ^ 2 < ((2 * M' + 3) * r') ^ 2 := by
      have hy_sq := MeasureTheory.norm_sq_euclideanSplitJoin (by omega : 0 < 3)
        (MeasureTheory.tangentialCoord y) (MeasureTheory.verticalCoord y)
      rw [MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord] at hy_sq
      have ht2 : ‖MeasureTheory.tangentialCoord y‖ ^ 2 < r' ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hr'_pos.le).mpr ht
      have hv2 : (MeasureTheory.verticalCoord y) ^ 2 < ((2 * M' + 2) * r') ^ 2 := by
        rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr hv
      nlinarith [hM'_pos, hr'_pos]
    have hlt2 : (2 * M' + 3) * r' ≤ δA a := by
      have h2 := mul_le_mul_of_nonneg_left ((hr'_le a).trans (min_le_right _ _))
        (by positivity : (0 : ℝ) ≤ 2 * M' + 3)
      have hne_d : (2 * M' + 3 : ℝ) ≠ 0 := by positivity
      exact h2.trans_eq (by field_simp)
    have hball : C.fromCoord y ∈ ball z (δA a) := by
      rw [mem_ball, dist_eq_norm, MeasureTheory.BoundaryGraphChart.fromCoord_apply, hcent,
        add_sub_cancel_left, C.rotation.symm.norm_map]
      exact ((sq_lt_sq₀ (norm_nonneg y) (by positivity)).mp hsq).trans_le hlt2
    exact fun hcl ↦ Set.disjoint_left.mp (hδA_disj a z (frontier_subset_closure hza)) hball
      (mem_iUnion₂.mpr ⟨b, Set.mem_compl_singleton_iff.mpr hb, hcl⟩)
  rcases MeasureTheory.BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm1, hm2⟩
  rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff]; constructor
  · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨⟨b, hfb⟩, hy⟩ ↦ ?_, fun ⟨hy, hp⟩ ↦ ?_⟩
    · rcases eq_or_ne b a with rfl | hba
      · have hmem : y ∈ C.toCoord '' Ω b ∩ MeasureTheory.boundaryCylinder 3 (rA b) (MA b) :=
          ⟨C.mem_image_toCoord.mpr hfb, hcyl_sub hy⟩
        rw [hm1, mem_ofPred_eq] at hmem; exact ⟨hy, hmem.2⟩
      · exact (hnot_other y hy hba (subset_closure hfb)).elim
    · have hmem : y ∈ C.toCoord '' Ω a ∩ MeasureTheory.boundaryCylinder 3 (rA a) (MA a) := by
        rw [hm1]; exact ⟨hcyl_sub hy, hp⟩
      exact ⟨⟨a, C.mem_image_toCoord.mp hmem.1⟩, hy⟩
  · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, hfam.frontier_iUnion_eq, mem_iUnion,
      mem_ofPred_eq]
    refine ⟨fun ⟨⟨b, hfb⟩, hy⟩ ↦ ?_, fun ⟨hy, hp⟩ ↦ ?_⟩
    · rcases eq_or_ne b a with rfl | hba
      · have hmem : y ∈ C.toCoord '' frontier (Ω b) ∩
            MeasureTheory.boundaryCylinder 3 (rA b) (MA b) :=
          ⟨C.mem_image_toCoord.mpr hfb, hcyl_sub hy⟩
        rw [hm2, mem_ofPred_eq] at hmem; exact ⟨hy, hmem.2⟩
      · exact (hnot_other y hy hba (frontier_subset_closure hfb)).elim
    · have hmem : y ∈ C.toCoord '' frontier (Ω a) ∩
          MeasureTheory.boundaryCylinder 3 (rA a) (MA a) := by
        rw [hm2]; exact ⟨hcyl_sub hy, hp⟩
      exact ⟨⟨a, C.mem_image_toCoord.mp hmem.1⟩, hy⟩

/-- Decomposition of the surface measure of a disjoint resonator union into component surface
measures. -/
theorem IsDisjointResonatorFamily.euclideanSurfaceMeasure_iUnion_eq {ι : Type*} [Fintype ι]
    {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    TauCeti.PDE.euclideanSurfaceMeasure (⋃ a, Ω a) =
      ∑ a, TauCeti.PDE.euclideanSurfaceMeasure (Ω a) := by
  ext T hT
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ hT, hfam.frontier_iUnion_eq, inter_iUnion,
    measure_iUnion
      (fun a b hab ↦ (hfam.pairwise_disjoint_frontier hab).mono inter_subset_right
        inter_subset_right)
      (fun a ↦ hT.inter isClosed_frontier.measurableSet),
    tsum_fintype, measure_finset_sum_apply]
  simp_rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ hT]

/-- For any disjoint resonator family, `TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)` is
finite. -/
theorem IsDisjointResonatorFamily.euclideanSurfaceMeasure_iUnion_univ_lt_top {ι : Type*}
    [Finite ι] {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hfam : IsDisjointResonatorFamily s Ω) :
    TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b) univ < ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [hfam.euclideanSurfaceMeasure_iUnion_eq, measure_finset_sum_apply]
  exact ENNReal.sum_lt_top.mpr fun a _ ↦ (hfam.1 a).euclideanSurfaceMeasure_univ_lt_top

/-- Restricting the union surface measure to $\partial\Omega_a$ recovers the $a$-th component
surface measure. -/
theorem IsDisjointResonatorFamily.restrict_euclideanSurfaceMeasure_iUnion_eq {ι : Type*}
    [Finite ι] {s : ℝ} {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)).restrict (frontier (Ω a)) =
      TauCeti.PDE.euclideanSurfaceMeasure (Ω a) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_restrict isClosed_frontier.measurableSet]
  have hsub : frontier (Ω a) ⊆ frontier (⋃ b, Ω b) := by
    rw [hfam.frontier_iUnion_eq]; exact subset_iUnion (fun b ↦ frontier (Ω b)) a
  rw [inter_eq_self_of_subset_left hsub]

/-- Real $L^2(\partial\Omega)$ indicator class $\chi_{\partial\Omega_a}$ of the $a$-th boundary
component of a disjoint resonator family. -/
def componentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)) :=
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)) :=
    ⟨hfam.euclideanSurfaceMeasure_iUnion_univ_lt_top⟩
  ((memLp_const (1 : ℝ)).indicator isClosed_frontier.measurableSet.nullMeasurableSet).toLp
    ((frontier (Ω a)).indicator (fun _ ↦ (1 : ℝ)))

/-- Almost-everywhere evaluation of `LayerPotential.componentIndicatorLp`. -/
theorem coeFn_componentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    (componentIndicatorLp hfam a : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)]
      (frontier (Ω a)).indicator (fun _ ↦ (1 : ℝ)) := by
  rw [componentIndicatorLp]; exact MemLp.coeFn_toLp _

/-- Complex $L^2(\partial\Omega; \mathbb{C})$ indicator class $\chi_{\partial\Omega_a}$ of the
$a$-th boundary component. -/
def complexComponentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)) :=
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)) :=
    ⟨hfam.euclideanSurfaceMeasure_iUnion_univ_lt_top⟩
  ((memLp_const (1 : ℂ)).indicator isClosed_frontier.measurableSet.nullMeasurableSet).toLp
    ((frontier (Ω a)).indicator (fun _ ↦ (1 : ℂ)))

/-- Almost-everywhere evaluation of `LayerPotential.complexComponentIndicatorLp`. -/
theorem coeFn_complexComponentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    (complexComponentIndicatorLp hfam a : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)]
      (frontier (Ω a)).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [complexComponentIndicatorLp]; exact MemLp.coeFn_toLp _

/-- Exact $L^2(\partial\Omega)$ inner product of component indicators: pairwise orthogonal with
squared norm equal to the component surface area $|\partial\Omega_a|$. -/
theorem inner_componentIndicatorLp {ι : Type*} [Finite ι] [DecidableEq ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a b : ι) :
    ⟪componentIndicatorLp hfam a, componentIndicatorLp hfam b⟫_ℝ =
      if a = b then (TauCeti.PDE.euclideanSurfaceMeasure (Ω a)).real univ else 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(componentIndicatorLp hfam a : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        (componentIndicatorLp hfam b : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c)]
      (frontier (Ω a) ∩ frontier (Ω b)).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [coeFn_componentIndicatorLp hfam a, coeFn_componentIndicatorLp hfam b]
      with x hxa hxb
    rw [hxa, hxb]
    by_cases ha : x ∈ frontier (Ω a) <;> by_cases hb : x ∈ frontier (Ω b) <;> simp [ha, hb]
  rw [integral_congr_ae hae,
    integral_indicator (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet)]
  split_ifs with hab
  · subst hab
    rw [inter_self, hfam.restrict_euclideanSurfaceMeasure_iUnion_eq a, integral_const,
      smul_eq_mul, mul_one]
  · simp [Set.disjoint_iff_inter_eq_empty.mp (hfam.pairwise_disjoint_frontier hab)]

/-- Every `componentIndicatorLp hfam a` is nonzero in $L^2(\partial\Omega)$. -/
theorem componentIndicatorLp_ne_zero {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    componentIndicatorLp hfam a ≠ 0 := by
  classical
  intro h0
  have hinner := inner_componentIndicatorLp hfam a a
  simp only [h0, inner_zero_left, ↓reduceIte] at hinner
  have hpos : 0 < (TauCeti.PDE.euclideanSurfaceMeasure (Ω a)).real univ :=
    ENNReal.toReal_pos (hfam.1 a).euclideanSurfaceMeasure_univ_pos.ne'
      (hfam.1 a).euclideanSurfaceMeasure_univ_lt_top.ne
  linarith

/-- Integrating an $L^2(\partial\Omega)$ function against `componentIndicatorLp hfam a` equals its
surface integral over $\partial\Omega_a$. -/
theorem inner_componentIndicatorLp_right {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι)
    (f : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b))) :
    ⟪f, componentIndicatorLp hfam a⟫_ℝ =
      ∫ x, f x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω a) := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(f : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        (componentIndicatorLp hfam a : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b)]
      (frontier (Ω a)).indicator (fun x ↦ f x) := by
    filter_upwards [coeFn_componentIndicatorLp hfam a] with x hx
    rw [hx]; by_cases hxa : x ∈ frontier (Ω a) <;> simp [hxa]
  rw [integral_congr_ae hae, integral_indicator isClosed_frontier.measurableSet,
    hfam.restrict_euclideanSurfaceMeasure_iUnion_eq a]

end ResonatorFamilies

/-! ### 3. Intrinsic Boundary Sobolev Space $H^1(\partial\Omega)$ -/

section BoundaryH1

private def chartGraphMap (C : MeasureTheory.BoundaryGraphChart 3) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  fun y' ↦ C.fromCoord (@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y'))

private def chartRigidEquiv (C : MeasureTheory.BoundaryGraphChart 3) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans
      (TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < 3)).toAffineIsometryEquiv)

private lemma chartGraphMap_eq_symm_normalGraphEmbedding
    (C : MeasureTheory.BoundaryGraphChart 3) (y' : EuclideanSpace ℝ (Fin 2)) :
    chartGraphMap C y' =
      (chartRigidEquiv C).symm (TauCeti.normalGraphEmbedding C.profile y') := by
  have he_symm : ∀ w, (chartRigidEquiv C).symm w =
      C.fromCoord ((TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < 3)).symm w) := fun w ↦ by
    refine (chartRigidEquiv C).symm_apply_eq.mpr ?_
    simp only [chartRigidEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      MeasureTheory.BoundaryGraphChart.fromCoord_apply, vadd_eq_add, neg_add_cancel_left,
      LinearIsometryEquiv.apply_symm_apply]
  dsimp only [chartGraphMap]; rw [he_symm]; congr 1; symm
  rw [TauCeti.PDE.euclideanSplitEquiv_symm_apply, TauCeti.normalGraphEmbedding_fst,
    TauCeti.normalGraphEmbedding_snd]

private lemma ae_chart_pullback_congr {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : g₁ =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω] g₂)
    (C : MeasureTheory.BoundaryGraphChart 3) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hbd : ∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    (fun y' ↦ g₁ (chartGraphMap C y')) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀)]
      fun y' ↦ g₂ (chartGraphMap C y') := by
  have hlip_raw : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖ :=
    fun a b ↦ by
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ hcd.differentiable one_ne_zero x) (fun x _ ↦ hbd x) (mem_univ b) (mem_univ a)
  have hlip : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]; exact hlip_raw a b
  rw [EventuallyEq, ae_iff] at hg ⊢
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg
  let e := chartRigidEquiv C
  have hmp : MeasurePreserving e.symm
      (μHE[(2 : ℕ)] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))
      (μHE[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 3))) :=
    ⟨e.symm.continuous.measurable, by
      rw [e.symm.isometry.map_euclideanHausdorffMeasure, e.symm.surjective.range_eq,
        Measure.restrict_univ]⟩
  have hsub :
      {y' : EuclideanSpace ℝ (Fin 2) | g₁ (chartGraphMap C y') ≠ g₂ (chartGraphMap C y')} ∩
        ball 0 r₀ ⊆ TauCeti.normalGraphEmbedding C.profile ⁻¹' (e.symm ⁻¹' (N ∩ frontier Ω)) := by
    rintro y' ⟨hne, hy'⟩
    rw [mem_preimage, mem_preimage, ← chartGraphMap_eq_symm_normalGraphEmbedding]
    exact ⟨hN_sub hne, C.graphPoint_mem_frontier (by omega) hr₀ hM.le h0 hlip_raw hmatch
      (mem_ball_zero_iff.mp hy')⟩
  rw [Measure.restrict_apply' isOpen_ball.measurableSet]
  refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
  have hle1 := hlip.map_volume_normalGraphEmbedding_le_surfaceMeasure
    (e.symm ⁻¹' (N ∩ frontier Ω))
  have hmeas_pre : MeasurableSet (e.symm ⁻¹' (N ∩ frontier Ω)) :=
    (hN_meas.inter isClosed_frontier.measurableSet).preimage e.symm.continuous.measurable
  rw [Measure.map_apply hlip.normalGraphEmbedding.continuous.measurable hmeas_pre,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp] at hle1
  refine hle1.trans ((Measure.restrict_le_self _).trans ?_)
  rw [hmp.measure_preimage (hN_meas.inter isClosed_frontier.measurableSet).nullMeasurableSet,
    ← TauCeti.PDE.euclideanSurfaceMeasure_apply Ω hN_meas, hN_zero]

/-- Intrinsic real boundary Sobolev membership $f \in H^1(\partial\Omega)$ for
$f \in L^2(\partial\Omega)$: in every $C^1$ local boundary graph chart $(C, r_0, M)$ centered on
$\partial\Omega$ with uniformly bounded slope, the local pullback $y' \mapsto f(\Phi_C(y'))$
belongs to `TauCeti.W1p` ($W^{1,2}(B(0, r_0))$). -/
def MemRealBoundaryH1 (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) : Prop :=
  ∀ (C : MeasureTheory.BoundaryGraphChart 3) (r₀ M : ℝ),
    0 < r₀ → 0 < M → C.center ∈ frontier Ω → C.profile 0 = 0 →
    ContDiff ℝ 1 C.profile →
    (∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M) →
    C.MatchesCylinder r₀ M Ω →
    ∃ u : TauCeti.W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, isOpen_ball⟩ 2,
      (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀)]
        fun y' ↦ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
          (C.fromCoord (@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y')))

/-- Definitional unfolding of `LayerPotential.MemRealBoundaryH1`. -/
theorem memRealBoundaryH1_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    MemRealBoundaryH1 Ω f ↔
      ∀ (C : MeasureTheory.BoundaryGraphChart 3) (r₀ M : ℝ),
        0 < r₀ → 0 < M → C.center ∈ frontier Ω → C.profile 0 = 0 →
        ContDiff ℝ 1 C.profile →
        (∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M) →
        C.MatchesCylinder r₀ M Ω →
        ∃ u : TauCeti.W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, isOpen_ball⟩ 2,
          (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
            volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀)]
            fun y' ↦ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
              (C.fromCoord (@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y'))) := by rfl

/-- Real boundary Sobolev space $H^1(\partial\Omega)$ packaged as an $\mathbb{R}$-submodule of
$L^2(\partial\Omega)$. -/
def realBoundaryH1Submodule (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    Submodule ℝ (Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) where
  carrier := {f | MemRealBoundaryH1 Ω f}
  zero_mem' C r₀ M hr₀ hM _ h0 hcd hbd hmatch := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    refine ⟨0, ?_⟩
    have h1 : (TauCeti.W1p.value (0 : TauCeti.W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, isOpen_ball⟩ 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (ball 0 r₀)] 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    exact h1.trans (ae_chart_pullback_congr
      (Lp.coeFn_zero ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) C hr₀ hM h0 hcd hbd hmatch).symm
  add_mem' {f₁ f₂} hf₁ hf₂ C r₀ M hr₀ hM hc h0 hcd hbd hmatch := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    obtain ⟨u₁, hu₁⟩ := hf₁ C r₀ M hr₀ hM hc h0 hcd hbd hmatch
    obtain ⟨u₂, hu₂⟩ := hf₂ C r₀ M hr₀ hM hc h0 hcd hbd hmatch
    exact ⟨u₁ + u₂, (TauCeti.W1p.value_add_ae u₁ u₂).trans ((hu₁.add hu₂).trans
      (ae_chart_pullback_congr (Lp.coeFn_add f₁ f₂) C hr₀ hM h0 hcd hbd hmatch).symm)⟩
  smul_mem' c {f} hf C r₀ M hr₀ hM hc h0 hcd hbd hmatch := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    obtain ⟨u, hu⟩ := hf C r₀ M hr₀ hM hc h0 hcd hbd hmatch
    exact ⟨c • u, (TauCeti.W1p.value_smul_ae c u).trans ((hu.const_smul c).trans
      (ae_chart_pullback_congr (Lp.coeFn_smul c f) C hr₀ hM h0 hcd hbd hmatch).symm)⟩

@[simp, grind =] theorem mem_realBoundaryH1Submodule_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} :
    f ∈ realBoundaryH1Submodule Ω ↔ MemRealBoundaryH1 Ω f := by rfl

/-- Complex boundary Sobolev membership $f \in H^1(\partial\Omega; \mathbb{C})$, requiring both
real and imaginary parts of $f$ to belong to `MemRealBoundaryH1 Ω`. -/
def MemBoundaryH1 (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) : Prop :=
  MemRealBoundaryH1 Ω (Complex.reCLM.compLp f) ∧
    MemRealBoundaryH1 Ω (Complex.imCLM.compLp f)

/-- Definitional unfolding of `LayerPotential.MemBoundaryH1`. -/
theorem memBoundaryH1_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (f : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    MemBoundaryH1 Ω f =
      (MemRealBoundaryH1 Ω (Complex.reCLM.compLp f) ∧
        MemRealBoundaryH1 Ω (Complex.imCLM.compLp f)) := by rfl

@[simp, grind =] theorem memBoundaryH1_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} :
    MemBoundaryH1 Ω f ↔
      MemRealBoundaryH1 Ω (Complex.reCLM.compLp f) ∧
        MemRealBoundaryH1 Ω (Complex.imCLM.compLp f) := by rfl

private lemma compLp_zero_eq (Ω : Set (EuclideanSpace ℝ (Fin 3))) (L : ℂ →L[ℝ] ℝ) :
    L.compLp (0 : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) = 0 := by
  apply Lp.ext; filter_upwards [L.coeFn_compLp 0, Lp.coeFn_zero ℂ 2 _, Lp.coeFn_zero ℝ 2 _]
    with x h1 h2 h3; rw [h1, h2, h3]; simp

private lemma compLp_add_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))} (L : ℂ →L[ℝ] ℝ)
    (f₁ f₂ : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    L.compLp (f₁ + f₂) = L.compLp f₁ + L.compLp f₂ := by
  apply Lp.ext; filter_upwards [L.coeFn_compLp (f₁ + f₂), Lp.coeFn_add f₁ f₂,
    Lp.coeFn_add (L.compLp f₁) (L.compLp f₂), L.coeFn_compLp f₁, L.coeFn_compLp f₂]
    with x h1 h2 h3 h4 h5; rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, map_add]

/-- Complex boundary Sobolev space $H^1(\partial\Omega; \mathbb{C})$ packaged as a
$\mathbb{C}$-submodule of $L^2(\partial\Omega; \mathbb{C})$. -/
def boundaryH1Submodule (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    Submodule ℂ (Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) where
  carrier := {f | MemBoundaryH1 Ω f}
  zero_mem' := by
    change MemBoundaryH1 Ω 0; rw [memBoundaryH1_iff, compLp_zero_eq, compLp_zero_eq]
    exact ⟨(realBoundaryH1Submodule Ω).zero_mem, (realBoundaryH1Submodule Ω).zero_mem⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    change MemBoundaryH1 Ω (f₁ + f₂); rw [memBoundaryH1_iff, compLp_add_eq, compLp_add_eq]
    exact ⟨(realBoundaryH1Submodule Ω).add_mem hf₁.1 hf₂.1,
      (realBoundaryH1Submodule Ω).add_mem hf₁.2 hf₂.2⟩
  smul_mem' z {f} hf := by
    change MemBoundaryH1 Ω (z • f)
    have hre : Complex.reCLM.compLp (z • f) =
        z.re • Complex.reCLM.compLp f - z.im • Complex.imCLM.compLp f := by
      apply Lp.ext; filter_upwards [Complex.reCLM.coeFn_compLp (z • f), Lp.coeFn_smul z f,
        Lp.coeFn_sub (z.re • Complex.reCLM.compLp f) (z.im • Complex.imCLM.compLp f),
        Lp.coeFn_smul z.re (Complex.reCLM.compLp f), Lp.coeFn_smul z.im (Complex.imCLM.compLp f),
        Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, Pi.sub_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h6, h7]
      simp [Complex.mul_re]
    have him : Complex.imCLM.compLp (z • f) =
        z.re • Complex.imCLM.compLp f + z.im • Complex.reCLM.compLp f := by
      apply Lp.ext; filter_upwards [Complex.imCLM.coeFn_compLp (z • f), Lp.coeFn_smul z f,
        Lp.coeFn_add (z.re • Complex.imCLM.compLp f) (z.im • Complex.reCLM.compLp f),
        Lp.coeFn_smul z.re (Complex.imCLM.compLp f), Lp.coeFn_smul z.im (Complex.reCLM.compLp f),
        Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h6, h7]
      simp [Complex.mul_im]
    rw [memBoundaryH1_iff, hre, him]
    exact ⟨(realBoundaryH1Submodule Ω).sub_mem ((realBoundaryH1Submodule Ω).smul_mem z.re hf.1)
        ((realBoundaryH1Submodule Ω).smul_mem z.im hf.2),
      (realBoundaryH1Submodule Ω).add_mem ((realBoundaryH1Submodule Ω).smul_mem z.re hf.2)
        ((realBoundaryH1Submodule Ω).smul_mem z.im hf.1)⟩

@[simp, grind =] theorem mem_boundaryH1Submodule_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} :
    f ∈ boundaryH1Submodule Ω ↔ MemBoundaryH1 Ω f := by rfl

/-- Every $L^2(\partial\Omega)$ class agreeing a.e. with an ambient $C^1(\mathbb{R}^3)$ function
belongs to `MemRealBoundaryH1 Ω`. -/
theorem memRealBoundaryH1_of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g)
    (hfg : (f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω] g) :
    MemRealBoundaryH1 Ω f := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  intro C r₀ M hr₀ hM _ h0 hcd hbd hmatch
  have hΦ_cd : ContDiff ℝ 1 (chartGraphMap C) := by
    have heq : chartGraphMap C = fun y' ↦ C.center + C.rotation.symm
        (y' 0 • EuclideanSpace.single 0 (1 : ℝ) + y' 1 • EuclideanSpace.single 1 (1 : ℝ) +
          C.profile y' • EuclideanSpace.single 2 (1 : ℝ)) := by
      funext y'; dsimp only [chartGraphMap]; rw [MeasureTheory.BoundaryGraphChart.fromCoord_apply]
      congr 1; apply congrArg C.rotation.symm; ext j
      fin_cases j <;> simp [MeasureTheory.euclideanSplitJoin_apply]
    rw [heq]; exact contDiff_const.add (C.rotation.symm.contDiff.comp
      ((((EuclideanSpace.proj 0).contDiff.smul contDiff_const).add
        ((EuclideanSpace.proj 1).contDiff.smul contDiff_const)).add (hcd.smul contDiff_const)))
  obtain ⟨v, hv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, isOpen_ball⟩) (p := 2)
    isOpen_univ (hg.comp hΦ_cd).contDiffOn
    (isCompact_closedBall _ r₀) ball_subset_closedBall (subset_univ _)
  exact ⟨v, hv.trans (ae_chart_pullback_congr hfg C hr₀ hM h0 hcd hbd hmatch).symm⟩

/-- Every component indicator `componentIndicatorLp hfam a` of a finite disjoint resonator family
belongs to `MemRealBoundaryH1 (⋃ b, Ω b)`. -/
theorem memRealBoundaryH1_componentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    MemRealBoundaryH1 (⋃ b, Ω b) (componentIndicatorLp hfam a) := by
  have hK : IsCompact (closure (Ω a)) :=
    isCompact_of_isClosed_isBounded isClosed_closure (hfam.1 a).isBounded.closure
  let L : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ b ∈ ({a}ᶜ : Set ι), closure (Ω b)
  have hL_closed : IsClosed L :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦ isClosed_closure
  have hKU : closure (Ω a) ⊆ Lᶜ := fun x hx hmem ↦ by
    rcases mem_iUnion₂.mp hmem with ⟨b, hb, hxb⟩
    exact Set.disjoint_left.mp (hfam.2 (Ne.symm (Set.mem_compl_singleton_iff.mp hb))) hx hxb
  obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_supp⟩ :=
    hK.exists_contDiff_cutoff hL_closed.isOpen_compl hKU
  refine memRealBoundaryH1_of_contDiff (hψ_cd.of_le (by simp))
    ((coeFn_componentIndicatorLp hfam a).trans (ae_of_forall_frontier fun x hx ↦ ?_))
  rw [hfam.frontier_iUnion_eq, mem_iUnion] at hx; rcases hx with ⟨b, hxb⟩
  rcases eq_or_ne b a with rfl | hba
  · rw [indicator_of_mem hxb]; exact (interior_subset (hψ_one (frontier_subset_closure hxb))).symm
  · rw [indicator_of_notMem (Set.disjoint_left.mp (hfam.pairwise_disjoint_frontier hba) hxb)]
    by_contra hne
    exact hψ_supp (subset_tsupport ψ (Function.mem_support.mpr (Ne.symm hne)))
      (mem_iUnion₂.mpr ⟨b, Set.mem_compl_singleton_iff.mpr hba, frontier_subset_closure hxb⟩)

/-- Every complex component indicator `complexComponentIndicatorLp hfam a` belongs to
`MemBoundaryH1 (⋃ b, Ω b)`. -/
theorem memBoundaryH1_complexComponentIndicatorLp {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    MemBoundaryH1 (⋃ b, Ω b) (complexComponentIndicatorLp hfam a) := by
  rw [memBoundaryH1_iff]
  have hre : Complex.reCLM.compLp (complexComponentIndicatorLp hfam a) =
      componentIndicatorLp hfam a := by
    apply Lp.ext; filter_upwards [Complex.reCLM.coeFn_compLp (complexComponentIndicatorLp hfam a),
      coeFn_complexComponentIndicatorLp hfam a, coeFn_componentIndicatorLp hfam a] with x h1 h2 h3
    rw [h1, h2, h3]; by_cases hx : x ∈ frontier (Ω a) <;> simp [hx]
  have him : Complex.imCLM.compLp (complexComponentIndicatorLp hfam a) = 0 := by
    apply Lp.ext; filter_upwards [Complex.imCLM.coeFn_compLp (complexComponentIndicatorLp hfam a),
      coeFn_complexComponentIndicatorLp hfam a,
      Lp.coeFn_zero ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ b, Ω b))] with x h1 h2 h3
    rw [h1, h2, h3]; by_cases hx : x ∈ frontier (Ω a) <;> simp [hx]
  rw [hre, him]
  exact ⟨memRealBoundaryH1_componentIndicatorLp hfam a, (realBoundaryH1Submodule _).zero_mem⟩

end BoundaryH1

/-! ### 4. Bounded Symmetric Single-Layer Operator on $L^2(\partial\Omega)$ -/

section SingleLayerOperator

private lemma lintegral_ball_fin_two_inv_norm (r₀ : ℝ) (_hr₀ : 0 < r₀) :
    ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, ENNReal.ofReal ‖y'‖⁻¹ =
      ENNReal.ofReal (2 * Real.pi * r₀) := by
  rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin 2)) r₀ (f := fun y' ↦ ENNReal.ofReal ‖y'‖⁻¹)
    (continuous_norm.measurable.inv.ennreal_ofReal),
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 by simp]
  have hsphere : ∀ r ∈ Ioo (0 : ℝ) r₀,
      ∫⁻ y' in sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal ‖y'‖⁻¹ ∂μHE[1] =
        ENNReal.ofReal (2 * Real.pi) := fun r hr ↦ by
    have hcongr :
        ∫⁻ y' in sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal ‖y'‖⁻¹ ∂μHE[1] =
          ∫⁻ _ in sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ENNReal.ofReal r⁻¹ ∂μHE[1] :=
      setLIntegral_congr_fun isClosed_sphere.measurableSet fun y' hy' ↦ by
        rw [mem_sphere_zero_iff_norm.mp hy']
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ]
    have hs := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 2)) hr.1
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp] at hs; norm_num at hs
    rw [hs, show (2 : ℝ≥0∞) * ENNReal.ofReal Real.pi = ENNReal.ofReal (2 * Real.pi) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le)]
    congr 1; field_simp [hr.1.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo hsphere, setLIntegral_const, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_mul (by positivity)]

private lemma exists_schur_bound_laplaceGreen3D {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    ∃ A : ℝ≥0, ∀ x ∈ frontier Ω,
      ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)|
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω ≤ A := by
  rcases MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases MeasureTheory.hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, hcharts⟩
  have hfin_tot : TauCeti.PDE.euclideanSurfaceMeasure Ω univ < ⊤ :=
    (isFiniteMeasure_euclideanSurfaceMeasure hΩ).measure_univ_lt_top
  set S_tot : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal
  let B_real : ℝ := (M + 1) ^ 2 * (r₀ / 2) + (4 * Real.pi * r₀)⁻¹ * S_tot
  have hB_nn : 0 ≤ B_real := by dsimp [B_real]; positivity
  refine ⟨B_real.toNNReal, fun x hx ↦ ?_⟩
  obtain ⟨C, hcent, h0, hlip_raw, hmatch⟩ := hcharts x hx
  have hlip : LipschitzWith M.toNNReal C.profile :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]; exact hlip_raw a b
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have hfar : ∫⁻ y in (ball x r₀)ᶜ, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ ≤
      ENNReal.ofReal ((4 * Real.pi * r₀)⁻¹ * S_tot) := by
    have hpt : ∀ y ∈ (ball x r₀)ᶜ,
        ENNReal.ofReal |laplaceGreen3D (x - y)| ≤ ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ := by
      intro y hy
      rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
      rw [laplaceGreen3D_eq, abs_neg, abs_inv, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hy (by positivity)))
    calc ∫⁻ y in (ball x r₀)ᶜ, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ
        ≤ ∫⁻ _ in (ball x r₀)ᶜ, ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ ∂σ :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ * σ (ball x r₀)ᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 * Real.pi * r₀)⁻¹ * σ univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = ENNReal.ofReal ((4 * Real.pi * r₀)⁻¹ * S_tot) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_tot.ne]
  have hnear : ∫⁻ y in ball x r₀, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ ≤
      ENNReal.ofReal ((M + 1) ^ 2 * (r₀ / 2)) := by
    let e := chartRigidEquiv C
    let Φ := chartGraphMap C
    have hΦ_meas : Measurable Φ := by
      dsimp only [Φ]
      rw [funext (chartGraphMap_eq_symm_normalGraphEmbedding C)]
      exact e.symm.continuous.measurable.comp hlip.normalGraphEmbedding.continuous.measurable
    have hpatch_sub : ball x r₀ ∩ frontier Ω ⊆ Φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ := by
      intro y hy
      rw [← hcent] at hy
      have hm := hy
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hm
      refine ⟨MeasureTheory.tangentialCoord (C.toCoord y), ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        exact (MeasureTheory.mem_boundaryCylinder.mp
          (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hm.1)).1
      · dsimp [Φ, chartGraphMap]
        rw [← hm.2, MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord (C.toCoord y),
          C.fromCoord_toCoord]
    have hmeas_g : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal |laplaceGreen3D (x - y)| := by
      simp_rw [laplaceGreen3D_eq, abs_neg, abs_inv]; fun_prop
    have hdom : σ.restrict (ball x r₀) ≤
        ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 •
          Measure.map Φ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r₀)) := by
      refine Measure.le_iff.mpr fun T hT ↦ ?_
      rw [Measure.restrict_apply hT,
        TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (hT.inter isOpen_ball.measurableSet),
        _root_.smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hT,
        Measure.restrict_apply' isOpen_ball.measurableSet]
      have hsubT : T ∩ ball x r₀ ∩ frontier Ω ⊆
          e.symm '' (TauCeti.normalGraphEmbedding C.profile '' (Φ ⁻¹' T ∩ ball 0 r₀)) := by
        rintro y ⟨⟨hyT, hyb⟩, hyf⟩
        obtain ⟨y', hy'b, rfl⟩ := hpatch_sub ⟨hyb, hyf⟩
        exact ⟨TauCeti.normalGraphEmbedding C.profile y', ⟨y', ⟨hyT, hy'b⟩, rfl⟩,
          (chartGraphMap_eq_symm_normalGraphEmbedding C y').symm⟩
      calc μHE[(2 : ℕ)] (T ∩ ball x r₀ ∩ frontier Ω)
          ≤ μHE[(2 : ℕ)] (e.symm ''
              (TauCeti.normalGraphEmbedding C.profile '' (Φ ⁻¹' T ∩ ball 0 r₀))) :=
            measure_mono hsubT
        _ = μHE[(2 : ℕ)] (TauCeti.normalGraphEmbedding C.profile '' (Φ ⁻¹' T ∩ ball 0 r₀)) :=
            e.symm.isometry.euclideanHausdorffMeasure_image _
        _ ≤ ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (Φ ⁻¹' T ∩ ball 0 r₀) := by
            simpa using hlip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le
              (Φ ⁻¹' T ∩ ball 0 r₀)
    have hzero_split : @MeasureTheory.euclideanSplitJoin 3 0 0 = 0 := by
      ext i; simp only [MeasureTheory.euclideanSplitJoin_apply, PiLp.zero_apply]
      split_ifs <;> rfl
    calc ∫⁻ y in ball x r₀, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂σ
        ≤ ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)| ∂(((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 •
            Measure.map Φ (volume.restrict (ball 0 r₀))) := lintegral_mono' hdom le_rfl
      _ = ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀,
              ENNReal.ofReal |laplaceGreen3D (x - Φ y')| := by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_g hΦ_meas]
      _ ≤ ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            (ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) r₀, ENNReal.ofReal ‖y'‖⁻¹) := by
          gcongr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono (by fun_prop) fun y' _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [laplaceGreen3D_eq, abs_neg, abs_inv, abs_of_nonneg (by positivity), mul_inv]
          gcongr 1
          by_cases hy0 : y' = 0
          · subst hy0
            simp [Φ, chartGraphMap, MeasureTheory.BoundaryGraphChart.fromCoord_apply, hcent, h0,
              hzero_split]
          · refine inv_anti₀ (norm_pos_iff.mpr hy0) ?_
            have hnorm : ‖x - Φ y'‖ =
                ‖@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y')‖ := by
              rw [norm_sub_rev]; dsimp [Φ, chartGraphMap]
              rw [MeasureTheory.BoundaryGraphChart.fromCoord_apply, hcent, add_sub_cancel_left,
                C.rotation.symm.norm_map]
            rw [hnorm]
            simpa using MeasureTheory.norm_tangentialCoord_le
              (@MeasureTheory.euclideanSplitJoin 3 y' (C.profile y'))
      _ = ENNReal.ofReal ((M + 1) ^ 2 * (r₀ / 2)) := by
          rw [lintegral_ball_fin_two_inv_norm r₀ hr₀,
            show ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (M + 1) by
              rw [ENNReal.coe_add, ENNReal.coe_one, ← ENNReal.ofReal_coe_nnreal,
                Real.coe_toNNReal M hM.le, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add hM.le zero_le_one],
            ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_ne_zero]; ring
  rw [← lintegral_add_compl _ isOpen_ball.measurableSet]
  refine (add_le_add hnear hfar).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show ((B_real.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal B_real by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal B_real hB_nn]]

private lemma measurable_laplaceGreen3D_sub :
    Measurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦ laplaceGreen3D (x - y)) := by
  have heq : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦ laplaceGreen3D (x - y)) =
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        -(4 * Real.pi * ‖p.1 - p.2‖)⁻¹ := by ext p; exact laplaceGreen3D_eq (p.1 - p.2)
  rw [heq]; fun_prop

/-- Bounded single-layer integral operator
$\mathcal{S}_\Omega : L^2(\partial\Omega) \to L^2(\partial\Omega)$ on any bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^3$. -/
def singleLayerOp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure hΩ
  let A : ℝ≥0 := (exists_schur_bound_laplaceGreen3D hΩ).choose
  have hA_spec := (exists_schur_bound_laplaceGreen3D hΩ).choose_spec
  have he (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ₑ = ENNReal.ofReal |c| := by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_smul, Real.norm_eq_abs,
      ContinuousLinearMap.norm_id, mul_one]
  exact TauCeti.integralOperatorLp
    (fun x y ↦ laplaceGreen3D (x - y) • ContinuousLinearMap.id ℝ ℝ) 2
    (measurable_laplaceGreen3D_sub.smul measurable_const).aestronglyMeasurable
    (ae_of_forall_frontier fun x hx ↦ by simp_rw [he]; exact hA_spec x hx)
    (ae_of_forall_frontier fun y hy ↦ by
      simp_rw [he, laplaceGreen3D_sub_comm _ y]; exact hA_spec y hy)

/-- Almost-everywhere boundary integral action of `LayerPotential.singleLayerOp`. -/
theorem coeFn_singleLayerOp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    (singleLayerOp hΩ φ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω]
      fun x ↦ singleLayerPotential3D Ω φ x := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure hΩ
  rw [singleLayerOp]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (K := fun x y ↦
    laplaceGreen3D (x - y) • ContinuousLinearMap.id ℝ ℝ) (p := 2) φ] with x hx
  simpa only [singleLayerPotential3D_def, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using hx

/-- Self-adjointness $\langle \psi, \mathcal{S}_\Omega \varphi \rangle_{L^2(\partial\Omega)} =
\langle \mathcal{S}_\Omega \psi, \varphi \rangle_{L^2(\partial\Omega)}$ of
`LayerPotential.singleLayerOp`. -/
theorem inner_singleLayerOp_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ⟪ψ, singleLayerOp hΩ φ⟫_ℝ = ⟪singleLayerOp hΩ ψ, φ⟫_ℝ := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  obtain ⟨A, hA_spec⟩ := exists_schur_bound_laplaceGreen3D hΩ
  have hk_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal |laplaceGreen3D (x - y)|) :=
    measurable_laplaceGreen3D_sub.norm.ennreal_ofReal
  have hφ_enorm : MemLp (fun y ↦ ‖φ y‖ₑ) 2 σ := by simpa using (Lp.memLp φ).eNorm
  have hψ_enorm : MemLp (fun x ↦ ‖ψ x‖ₑ) 2 σ := by simpa using (Lp.memLp ψ).eNorm
  have hKφ_mem : MemLp (fun x ↦ ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)| * ‖φ y‖ₑ ∂σ) 2 σ :=
    TauCeti.memLp_lintegral_mul hk_meas.aemeasurable hφ_enorm (by norm_num)
      (ae_of_forall_frontier hA_spec)
      (ae_of_forall_frontier fun y hy ↦ by
        simp_rw [laplaceGreen3D_sub_comm _ y]; exact hA_spec y hy)
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ψ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2)) (σ.prod σ) := by
    have hsm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ψ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2)) (σ.prod σ) :=
      (Lp.aestronglyMeasurable ψ).comp_fst.mul
        (measurable_laplaceGreen3D_sub.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable φ).comp_snd)
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hsm.eNorm]
    have hpt (x : EuclideanSpace ℝ (Fin 3)) :
        ∫⁻ y, ‖ψ x * (laplaceGreen3D (x - y) * φ y)‖ₑ ∂σ =
          ‖ψ x‖ₑ * ∫⁻ y, ENNReal.ofReal |laplaceGreen3D (x - y)| * ‖φ y‖ₑ ∂σ := by
      simp_rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (laplaceGreen3D _)]
      exact lintegral_const_mul'' _ ((hk_meas.comp measurable_prodMk_left).aemeasurable.mul
        hφ_enorm.aestronglyMeasurable.aemeasurable)
    simp_rw [hpt]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
      hψ_enorm.aestronglyMeasurable.aemeasurable
      hKφ_mem.aestronglyMeasurable.aemeasurable).trans_lt ?_
    have hlt1 := hψ_enorm.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hψ_enorm.aestronglyMeasurable] at hlt1
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at hlt1
    have hlt2 := hKφ_mem.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hKφ_mem.aestronglyMeasurable] at hlt2
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at hlt2
    exact ENNReal.mul_lt_top hlt1 hlt2
  have hlhs : ⟪ψ, singleLayerOp hΩ φ⟫_ℝ =
      ∫ x, ψ x * (∫ y, laplaceGreen3D (x - y) * φ y ∂σ) ∂σ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_singleLayerOp hΩ φ] with x hx; rw [hx, singleLayerPotential3D_def]
    simp [σ, mul_comm]
  have hrhs : ⟪singleLayerOp hΩ ψ, φ⟫_ℝ =
      ∫ y, φ y * (∫ x, laplaceGreen3D (y - x) * ψ x ∂σ) ∂σ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_singleLayerOp hΩ ψ] with y hy; rw [hy, singleLayerPotential3D_def]
    simp [σ]
  rw [hlhs, hrhs]
  have h1 : (∫ x, ψ x * (∫ y, laplaceGreen3D (x - y) * φ y ∂σ) ∂σ) =
      ∫ p, ψ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2) ∂(σ.prod σ) := by
    rw [integral_prod _ hprod_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (integral_const_mul _ _).symm)
  have h2 : (∫ y, φ y * (∫ x, laplaceGreen3D (y - x) * ψ x ∂σ) ∂σ) =
      ∫ p, ψ p.1 * (laplaceGreen3D (p.1 - p.2) * φ p.2) ∂(σ.prod σ) := by
    rw [integral_prod_symm _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [laplaceGreen3D_sub_comm y x]; ring)
  rw [h1, h2]

/-- Bounded complex single-layer integral operator
$\mathcal{S}_\Omega : L^2(\partial\Omega; \mathbb{C}) \to L^2(\partial\Omega; \mathbb{C})$ on any
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$. -/
def complexSingleLayerOp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) →L[ℂ]
      Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure hΩ
  let A : ℝ≥0 := (exists_schur_bound_laplaceGreen3D hΩ).choose
  have hA_spec := (exists_schur_bound_laplaceGreen3D hΩ).choose_spec
  have he (c : ℝ) : ‖(c : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ₑ = ENNReal.ofReal |c| := by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
  exact TauCeti.integralOperatorLp
    (fun x y ↦ (laplaceGreen3D (x - y) : ℂ) • ContinuousLinearMap.id ℂ ℂ) 2
    ((Complex.continuous_ofReal.measurable.comp measurable_laplaceGreen3D_sub).smul
      measurable_const).aestronglyMeasurable
    (ae_of_forall_frontier fun x hx ↦ by simp_rw [he]; exact hA_spec x hx)
    (ae_of_forall_frontier fun y hy ↦ by
      simp_rw [he, laplaceGreen3D_sub_comm _ y]; exact hA_spec y hy)

/-- Almost-everywhere boundary integral action of `LayerPotential.complexSingleLayerOp`. -/
theorem coeFn_complexSingleLayerOp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (φ : Lp ℂ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    (complexSingleLayerOp hΩ φ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure Ω]
      fun x ↦ complexSingleLayerPotential3D Ω φ x := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure hΩ
  rw [complexSingleLayerOp]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (K := fun x y ↦
    (laplaceGreen3D (x - y) : ℂ) • ContinuousLinearMap.id ℂ ℂ) (p := 2) φ] with x hx
  simpa only [complexSingleLayerPotential3D_def, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using hx

end SingleLayerOperator

/-! ### 5. Exact Sphere Single-Layer Eigenvalues and $L^2$ Non-Invertibility Sharpness -/

section SphereEigenvaluesAndSharpness

/-- Affine parametrization $u \mapsto x_0 + R u$ of $\partial B(x_0, R)$ from $S^2$. -/
def sphereParam (x₀ : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3) :=
  x₀ + R • (u : EuclideanSpace ℝ (Fin 3))

/-- Definitional unfolding of `LayerPotential.sphereParam`. -/
theorem sphereParam_def (x₀ : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereParam x₀ R u = x₀ + R • (u : EuclideanSpace ℝ (Fin 3)) := by rfl

private lemma measurableEmbedding_sphereParam (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) : MeasurableEmbedding (sphereParam x₀ R) := by
  let h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft x₀)
  have heq : sphereParam x₀ R = h ∘ ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) := by
    ext u; simp [sphereParam_def, h]
  rw [heq]
  exact h.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)

/-- Exact identification of `TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)` ($R > 0$) as $R^2$
times the pushforward of `volume.toSphere` along `sphereParam x₀ R`. -/
theorem euclideanSurfaceMeasure_ball_eq_smul_map_toSphere
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R) =
      ENNReal.ofReal (R ^ 2) •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map (sphereParam x₀ R) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_ball x₀ hR.ne',
    TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 2 x₀ hR]
  have hunit := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin 3))
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 by simp] at hunit
  rw [hunit, Measure.map_map (by fun_prop) measurable_subtype_coe, ENNReal.ofReal_pow hR.le]; rfl

/-- Exact surface area $4\pi R^2$ of $\partial B(x_0, R) \subset \mathbb{R}^3$ ($R > 0$). -/
theorem euclideanSurfaceMeasure_ball_real_univ
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)).real univ = 4 * Real.pi * R ^ 2 := by
  rw [Measure.real, euclideanSurfaceMeasure_ball_eq_smul_map_toSphere x₀ hR, _root_.smul_apply,
    Measure.map_apply (measurableEmbedding_sphereParam x₀ hR).measurable MeasurableSet.univ,
    preimage_univ, MvPolynomial.toSphere_volume_fin_three_univ, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]; ring

private lemma integral_laplaceGreen3D_ball_mul_harmonic_pointwise
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier (ball x₀ R))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g (sphereParam x₀ R u) = (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) u) :
    ∫ y, laplaceGreen3D (x - y) * g y ∂TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R) =
      -(R / (2 * (n : ℝ) + 1)) * g x := by
  rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨R⁻¹ • (x - x₀), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx,
        inv_mul_cancel₀ hR.ne']⟩
  have hxu₀ : sphereParam x₀ R u₀ = x := by
    simp [sphereParam_def, u₀, smul_smul, mul_inv_cancel₀ hR.ne']
  rw [euclideanSurfaceMeasure_ball_eq_smul_map_toSphere x₀ hR, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul,
    (measurableEmbedding_sphereParam x₀ hR).integral_map]
  have hker (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      laplaceGreen3D (x - sphereParam x₀ R u) * g (sphereParam x₀ R u) =
        (-2 * R⁻¹) * (MvPolynomial.sphereDoubleLayerKernel u₀ u *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) u) := by
    have hdiff : (x₀ + R • (u₀ : EuclideanSpace ℝ (Fin 3))) -
        (x₀ + R • (u : EuclideanSpace ℝ (Fin 3))) =
        R • ((u₀ : EuclideanSpace ℝ (Fin 3)) - u) := by module
    rw [hg u, ← hxu₀, sphereParam_def, sphereParam_def, hdiff, laplaceGreen3D_eq, norm_smul,
      Real.norm_of_nonneg hR.le, MvPolynomial.sphereDoubleLayerKernel_def]
    field_simp [Real.pi_ne_zero, hR.ne']; ring
  simp_rw [hker]
  rw [integral_const_mul, MvPolynomial.integral_sphereDoubleLayerKernel_mul_harmonic u₀ Y,
    ← hg u₀, hxu₀]
  have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hR.ne', hpos]

/-- Exact pointwise single-layer integral on a sphere in $\mathbb{R}^3$: for every $R > 0$ and
every $x \in \partial B(x_0, R)$, $\int_{\partial B(x_0, R)} G(x - y)\,d\sigma(y) = -R$. -/
theorem integral_laplaceGreen3D_ball_eq_neg_radius
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier (ball x₀ R)) :
    ∫ y, laplaceGreen3D (x - y) ∂TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R) = -R := by
  let Y₀ : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 :=
    ⟨MvPolynomial.sphereEval 1, MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero⟩
  simpa using integral_laplaceGreen3D_ball_mul_harmonic_pointwise x₀ hR Y₀ hx (fun _ ↦ 1)
    (fun u ↦ by simp [Y₀])

/-- Constant-one boundary class $\mathbf{1}_{\partial\Omega} \in L^2(\partial\Omega)$ on any
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$. -/
def boundaryConstOneLp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure hΩ
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Almost-everywhere evaluation of `LayerPotential.boundaryConstOneLp`. -/
theorem coeFn_boundaryConstOneLp {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    (boundaryConstOneLp hΩ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure Ω] fun _ ↦ (1 : ℝ) := by
  rw [boundaryConstOneLp]; exact MemLp.coeFn_toLp _

/-- Action of `singleLayerOp` on the constant-one function on $\partial B(x_0, R)$ ($R > 0$):
$\mathcal{S}_{B(x_0, R)}[\mathbf{1}] = -R\,\mathbf{1}$. -/
theorem singleLayerOp_ball_const_one (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    singleLayerOp (MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR)
        (boundaryConstOneLp (MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR)) =
      (-R) • boundaryConstOneLp (MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR) := by
  let hball := MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR
  apply Lp.ext
  filter_upwards [coeFn_singleLayerOp hball (boundaryConstOneLp hball),
    Lp.coeFn_smul (-R) (boundaryConstOneLp hball), coeFn_boundaryConstOneLp hball,
    ae_of_forall_frontier (Ω := ball x₀ R) (fun _ hx ↦ hx)] with x hx hsmul h1 hx_fr
  rw [hx, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one, singleLayerPotential3D_def]
  have hae : (fun y ↦ laplaceGreen3D (x - y) * boundaryConstOneLp hball y) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)] fun y ↦ laplaceGreen3D (x - y) := by
    filter_upwards [coeFn_boundaryConstOneLp hball] with y hy; rw [hy, mul_one]
  rw [integral_congr_ae hae]; exact integral_laplaceGreen3D_ball_eq_neg_radius x₀ hR hx_fr

/-- **Sharpness ($L^2 \to L^2$ non-invertibility)**: on every sphere $\partial B(x_0, R)$
($R > 0$) in $\mathbb{R}^3$, `singleLayerOp` has no continuous linear left-inverse from
$L^2(\partial B)$ to $L^2(\partial B)$, because its degree-$n$ spherical-harmonic eigenvalues
$-R / (2n + 1)$ accumulate at $0$ as $n \to \infty$. -/
theorem not_exists_leftInverse_singleLayerOp_ball
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ T : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)) →L[ℝ]
        Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)),
      T.comp (singleLayerOp (MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR)) =
        ContinuousLinearMap.id ℝ _ := by
  rintro ⟨T, hT⟩
  let hball := MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)) :=
    isFiniteMeasure_euclideanSurfaceMeasure hball
  obtain ⟨n, hn⟩ := exists_nat_gt (R * ‖T‖)
  let ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := MvPolynomial.zonalHarmonic n ξ
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2 with ⟨p, _, hpY⟩
  let coordMap : Fin 3 → C(EuclideanSpace ℝ (Fin 3), ℝ) := fun i ↦
    ⟨fun y ↦ R⁻¹ * (y i - x₀ i),
      continuous_const.mul ((EuclideanSpace.proj i).continuous.sub continuous_const)⟩
  let G : C(EuclideanSpace ℝ (Fin 3), ℝ) := MvPolynomial.aeval coordMap p
  have hg_memLp : MemLp G 2 (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)) := by
    obtain ⟨C_bd, hC_bd⟩ :=
      (isCompact_sphere x₀ R).exists_bound_of_continuousOn G.continuous.continuousOn
    exact MemLp.of_bound G.continuous.aestronglyMeasurable C_bd
      (ae_of_forall_frontier fun y hy ↦ hC_bd y ((frontier_ball x₀ hR.ne') ▸ hy))
  let fn : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)) := hg_memLp.toLp G
  have hg_param (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      G (sphereParam x₀ R u) = (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) u := by
    have heval : G (sphereParam x₀ R u) =
        MvPolynomial.eval (fun i ↦ coordMap i (sphereParam x₀ R u)) p := by
      dsimp [G]; rw [← ContinuousMap.evalAlgHom_apply ℝ ℝ (sphereParam x₀ R u),
        MvPolynomial.comp_aeval_apply]
      simp only [ContinuousMap.evalAlgHom_apply, MvPolynomial.aeval_eq_eval]
    have hcoord : (fun i ↦ coordMap i (sphereParam x₀ R u)) = fun i ↦ u.1 i := by
      ext i; dsimp [coordMap, sphereParam]; simp [inv_mul_cancel_left₀ hR.ne']
    rw [heval, hcoord, ← MvPolynomial.sphereEval_apply, hpY]
  have hfn_pos : 0 < ‖fn‖ := by
    rw [norm_pos_iff]; intro hfn0
    have hx_pole : sphereParam x₀ R ξ ∈ frontier (ball x₀ R) := by
      rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm, sphereParam_def, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
    have hae0 : (fun y ↦ laplaceGreen3D (sphereParam x₀ R ξ - y) * G y) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hg_memLp.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R))] with y hy hz
      rw [← hy, show fn y = 0 by rw [hfn0]; exact hz, mul_zero]
    have hintY := integral_laplaceGreen3D_ball_mul_harmonic_pointwise x₀ hR Y hx_pole G hg_param
    rw [integral_congr_ae hae0, integral_const, smul_zero, hg_param ξ,
      show (Y : C(_, ℝ)) ξ = 2 * (n : ℝ) + 1 by
        dsimp [Y]; rw [MvPolynomial.zonalHarmonic_apply_self,
          MvPolynomial.finrank_harmonicSubmodule_fin_three]; push_cast; ring] at hintY
    have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos] at hintY; linarith
  have heig : singleLayerOp hball fn = (-(R / (2 * (n : ℝ) + 1))) • fn := by
    apply Lp.ext; filter_upwards [coeFn_singleLayerOp hball fn,
      Lp.coeFn_smul (-(R / (2 * (n : ℝ) + 1))) fn, hg_memLp.coeFn_toLp,
      ae_of_forall_frontier (Ω := ball x₀ R) (fun _ hx ↦ hx)] with x hx hsmul hgx hx_fr
    rw [hx, hsmul, Pi.smul_apply, hgx, smul_eq_mul, singleLayerPotential3D_def,
      integral_congr_ae (hg_memLp.coeFn_toLp.mono fun y hy ↦ by rw [hy])]
    exact integral_laplaceGreen3D_ball_mul_harmonic_pointwise x₀ hR Y hx_fr G hg_param
  have happly : (-(R / (2 * (n : ℝ) + 1))) • T fn = fn := by
    simpa only [ContinuousLinearMap.comp_apply, heig, map_smul, ContinuousLinearMap.id_apply]
      using ContinuousLinearMap.ext_iff.mp hT fn
  have hc := congrArg norm happly
  rw [norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < R / (2 * (n : ℝ) + 1))] at hc
  have hle : ‖fn‖ ≤ (R / (2 * (n : ℝ) + 1)) * (‖T‖ * ‖fn‖) :=
    hc.symm.trans_le (mul_le_mul_of_nonneg_left (T.le_opNorm fn) (by positivity))
  have hpos : 0 < (2 * (n : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  rw [show (2 * (n : ℝ) + 1) * ((R / (2 * (n : ℝ) + 1)) * (‖T‖ * ‖fn‖)) = (R * ‖T‖) * ‖fn‖ by
    field_simp [hpos.ne']] at hmul
  nlinarith

end SphereEigenvaluesAndSharpness

end LayerPotential

end
