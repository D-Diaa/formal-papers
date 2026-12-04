/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SchauderLayerFoundation.Defs

import PaperLib.Analysis.Holder.CkDomainNormal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Topology.MetricSpace.Holder

/-!
# Weakly Singular Surface Kernels and Dyadic-Shell Operator Bounds

Quantitative geometric, measure-theoretic, and Schauder mapping/compactness results for weakly
singular surface integral operators on bounded Lipschitz and $C^{1,\alpha}$ domains
$\Omega \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`):

1. **Tangent-plane superlinear approximation** (`abs_inner_c1OutwardNormal_sub_le_rpow`):
   on a bounded $C^{1,\alpha}$ domain ($0 \le \alpha \le 1$),
   $|\langle \nu_\Omega(y), x - y \rangle| \le C \|x - y\|^{1 + \alpha}$ for all
   $x, y \in \partial\Omega$.
2. **Surface-measure ball growth** (`euclideanSurfaceMeasure_ball_le`): on any bounded Lipschitz
   domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$),
   $\sigma_\Omega(B(x, r)) \le C r^{n - 1}$ uniformly in $x \in \partial\Omega$ and $r \ge 0$.
3. **Dyadic-shell weakly singular integral bounds** (`lintegral_rpow_neg_ball_le` and
   `lintegral_rpow_neg_compl_ball_le`): uniform bounds on
   $\int_{B(x, \delta)} \|x - y\|^{-((n - 1) - \gamma)} \, d\sigma_\Omega(y) \le C_1 \delta^\gamma$
   and $\int_{B(x, \delta)^c} \|x - y\|^{-((n - 1) + s)} \, d\sigma_\Omega(y) \le C_2 \delta^{-s}$.
4. **Calderón–Zygmund / Miranda Hölder mapping and compactness** (`surfaceKernelOpCLM` and
   `isCompactOperator_surfaceKernelOpCLM`): any kernel satisfying
   `IsHolderWeaklySingularKernel n γ η C (frontier Ω) k` defines a bounded linear operator
   $C^\alpha(\partial\Omega) \to C^\beta(\partial\Omega)$ for $0 < \beta < \min(\gamma, \eta)$,
   which is compact as a self-map on $C^\alpha(\partial\Omega)$ when
   $0 < \alpha < \min(\gamma, \eta)$.
## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.surfaceKernelOpCLM`

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_inner_c1OutwardNormal_sub_le_rpow`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.euclideanSurfaceMeasure_ball_le`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.euclideanSurfaceMeasure_singleton`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.lintegral_rpow_neg_ball_le`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.lintegral_rpow_neg_compl_ball_le`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_surfaceKernelOpCLM`

## References

* [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*][gt]
  (1983), Springer-Verlag, Berlin, Chapters 2, 4, and 6.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* C. Miranda, *Partial Differential Equations of Elliptic Type*, 2nd ed., Springer-Verlag, 1970,
  Chapter II.

## Tags

weakly singular kernel, layer potential, Schauder estimate, compact operator, surface measure
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Tangent-Plane Superlinear Approximation on $C^{1,\alpha}$ Domains -/

section TangentPlaneApproximation

private def tanCoordCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord, map_add' := tangentialCoord_add
      map_smul' := fun _ _ ↦ by ext; simp }

private def vertCoordCLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := verticalCoord, map_add' := verticalCoord_add
      map_smul' := fun _ _ ↦ by simp [verticalCoord_apply_of_pos hn] }

private def splitJoinCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n -
    1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ @euclideanSplitJoin n p.1 p.2
      map_add' := fun _ _ ↦ by ext i; by_cases hi : i.1 < n - 1 <;> simp [hi]
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : i.1 < n - 1 <;> simp [hi] }

private def putHeadTailCLM {n : ℕ} (hn : 0 < n) :
    ℝ × EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      map_add' := fun _ _ ↦ by ext i; by_cases hi : i.1 = 0 <;> simp [hi]
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : i.1 = 0 <;> simp [hi] }

private def getHeadTailCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (y ⟨0, hn⟩, WithLp.toLp 2 fun k : Fin (n - 1) ↦ y ⟨k.1 + 1, by omega⟩)
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl }

private def graphChartPhi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  putHeadTailCLM hn
    (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)),
      tangentialCoord (C.toCoord x))

private def graphChartPsi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let ht := getHeadTailCLM hn y
  C.fromCoord (splitJoinCLM n (ht.2, ht.1 + C.profile ht.2))

private lemma graphChartPhi_apply_zero {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphChartPhi hn C x ⟨0, hn⟩ =
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) := by
  simp [graphChartPhi, putHeadTailCLM]

private lemma graphChartPsi_graphChartPhi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : graphChartPsi hn C (graphChartPhi hn C x) = x := by
  have h1 : (getHeadTailCLM hn (graphChartPhi hn C x)).1 =
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) :=
    graphChartPhi_apply_zero hn C x
  have h2 : (getHeadTailCLM hn (graphChartPhi hn C x)).2 = tangentialCoord (C.toCoord x) := by
    ext k; change graphChartPhi hn C x ⟨k.1 + 1, by omega⟩ = _; simp [graphChartPhi, putHeadTailCLM]
  dsimp only [graphChartPsi, splitJoinCLM]; rw [h1, h2, sub_add_cancel]
  exact (congrArg C.fromCoord (euclideanSplitJoin_tangentialCoord_verticalCoord _)).trans
    (C.fromCoord_toCoord x)

private lemma graphChartPhi_graphChartPsi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : graphChartPhi hn C (graphChartPsi hn C y) = y := by
  have hto : C.toCoord (graphChartPsi hn C y) = @euclideanSplitJoin n (getHeadTailCLM hn y).2
      ((getHeadTailCLM hn y).1 + C.profile (getHeadTailCLM hn y).2) := by
    dsimp only [graphChartPsi, splitJoinCLM]; exact C.toCoord_fromCoord _
  have htan : tangentialCoord (C.toCoord (graphChartPsi hn C y)) = (getHeadTailCLM hn y).2 := by
    rw [hto, tangentialCoord_euclideanSplitJoin]
  have hvert : verticalCoord (C.toCoord (graphChartPsi hn C y)) =
      (getHeadTailCLM hn y).1 + C.profile (getHeadTailCLM hn y).2 := by
    rw [hto, verticalCoord_euclideanSplitJoin hn]
  ext i; by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst hi0; rw [graphChartPhi_apply_zero, htan, hvert, add_sub_cancel_right]; rfl
  · simp only [graphChartPhi, putHeadTailCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hi, htan]
    exact congrArg y (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))

private lemma toCoord_contDiff_one {n : ℕ} (C : BoundaryGraphChart n) : ContDiff ℝ 1 C.toCoord := by
  rw [show C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap (x - C.center) from by
    ext x; simp [BoundaryGraphChart.toCoord_apply]]
  exact (C.rotation.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).of_le
    le_top

private lemma graphChartPhi_contDiff {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) : ContDiff ℝ 1 (graphChartPhi hn C) :=
  (putHeadTailCLM hn).contDiff.of_le le_top |>.comp
    ((((vertCoordCLM hn).contDiff.of_le le_top |>.comp (toCoord_contDiff_one C)).sub
      (hcd.comp ((tanCoordCLM n).contDiff.of_le le_top |>.comp (toCoord_contDiff_one C)))).prodMk
      ((tanCoordCLM n).contDiff.of_le le_top |>.comp (toCoord_contDiff_one C)))

private lemma graphChartPsi_contDiff {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) : ContDiff ℝ 1 (graphChartPsi hn C) := by
  have hfrom : ContDiff ℝ 1 C.fromCoord := by
    rw [show C.fromCoord = fun y ↦ C.center + C.rotation.symm.toContinuousLinearMap y from by
      ext y; simp [BoundaryGraphChart.fromCoord_apply]]
    exact (contDiff_const.add C.rotation.symm.toContinuousLinearMap.contDiff).of_le le_top
  have hht : ContDiff ℝ 1 (getHeadTailCLM hn) := (getHeadTailCLM hn).contDiff.of_le le_top
  have h1 : ContDiff ℝ 1 (fun y ↦ (getHeadTailCLM hn y).2) := (contDiff_snd.of_le le_top).comp hht
  exact hfrom.comp ((splitJoinCLM n).contDiff.of_le le_top |>.comp
    (h1.prodMk (((contDiff_fst.of_le le_top).comp hht).add (hcd.comp h1))))

private lemma graphChart_iff_mem {n : ℕ} (hn : 0 < n) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {C : BoundaryGraphChart n}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hcent : C.center = x₀) (hmatch : C.MatchesCylinder r₀ M Ω)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ ball x₀ r₀) :
    w ∈ Ω ↔ 0 < graphChartPhi hn C w ⟨0, hn⟩ := by
  have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM (by rwa [hcent])
  have hmem : C.toCoord w ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M ↔
      C.toCoord w ∈ {z | z ∈ boundaryCylinder n r₀ M ∧
        C.profile (tangentialCoord z) < verticalCoord z} := by
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
  simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at hmem
  rw [graphChartPhi_apply_zero hn C w, sub_pos]
  exact ⟨fun hwΩ ↦ (hmem.mp ⟨hwΩ, hcyl⟩).2, fun hlt ↦ (hmem.mpr ⟨hcyl, hlt⟩).1⟩

private lemma fderiv_graphChartPhi_zero {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ graphChartPhi hn C x ⟨0, hn⟩)
      ((vertCoordCLM hn - (fderiv ℝ C.profile (tangentialCoord (C.toCoord w))).comp
        (tanCoordCLM n)).comp C.rotation.toContinuousLinearMap) w := by
  rw [show (fun x ↦ graphChartPhi hn C x ⟨0, hn⟩) =
      fun x ↦ vertCoordCLM hn (C.toCoord x) - C.profile (tanCoordCLM n (C.toCoord x)) from by
    ext x; exact graphChartPhi_apply_zero hn C x]
  have hto : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap w := by
    rw [show C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap (x - C.center) from by
      ext x; simp [BoundaryGraphChart.toCoord_apply]]
    exact (C.rotation.toContinuousLinearMap.hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const C.center)).congr_fderiv C.rotation.toContinuousLinearMap.comp_id
  refine (((vertCoordCLM hn).hasFDerivAt.comp w hto).sub
    (((hcd.differentiable one_ne_zero _).hasFDerivAt.comp _
      (tanCoordCLM n).hasFDerivAt).comp w hto)).congr_fderiv ?_
  ext v; rfl

private lemma one_le_norm_grad_graphChartPhi_zero {n : ℕ} (hn : 0 < n)
    {C : BoundaryGraphChart n} (hcd : ContDiff ℝ 1 C.profile) (w : EuclideanSpace ℝ (Fin n)) :
    1 ≤ ‖∇ (fun x ↦ graphChartPhi hn C x ⟨0, hn⟩) w‖ := by
  let eLast : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 1
  have heLast : ‖eLast‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euclideanSplitJoin hn, norm_zero]; ring
  let v : EuclideanSpace ℝ (Fin n) := C.rotation.symm eLast
  have hv : ‖v‖ = 1 := by simpa [v, C.rotation.symm.norm_map] using heLast
  have hinner : ⟪∇ (fun x ↦ graphChartPhi hn C x ⟨0, hn⟩) w, v⟫_ℝ = 1 := by
    rw [inner_gradient_left, (fderiv_graphChartPhi_zero hn hcd w).fderiv]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, v,
      LinearIsometryEquiv.apply_symm_apply, eLast]
    change verticalCoord (@euclideanSplitJoin n 0 1) -
      (fderiv ℝ C.profile (tangentialCoord (C.toCoord w)))
        (tangentialCoord (@euclideanSplitJoin n 0 1)) = 1
    simp [verticalCoord_euclideanSplitJoin hn]
  have hcs := abs_real_inner_le_norm (∇ (fun x ↦ graphChartPhi hn C x ⟨0, hn⟩) w) v
  rwa [hinner, abs_one, hv, mul_one] at hcs

/-- On any bounded $C^{1,\alpha}$ domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$,
$\alpha \in [0, 1]$), the normal offset $|\langle \nu_\Omega(y), x - y \rangle|$ vanishes to
order $1 + \alpha$ along $\partial\Omega$:
`∃ C > 0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |⟪ν_Ω y, x - y⟫_ℝ| ≤ C * ‖x - y‖ ^ (1 + (α : ℝ))`. -/
theorem abs_inner_c1OutwardNormal_sub_le_rpow {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C > 0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y,
        x - y⟫_ℝ| ≤ C * ‖x - y‖ ^ (1 + (α : ℝ)) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  by_cases hα0 : (α : ℝ) = 0
  · have hα_eq : α = 0 := NNReal.eq hα0; subst hα_eq
    refine ⟨1, one_pos, fun x _ y hy ↦ ?_⟩
    simp only [NNReal.coe_zero, add_zero, Real.rpow_one, one_mul]
    have hcs := abs_real_inner_le_norm (TauCeti.PDE.c1OutwardNormal hn Ω y) (x - y)
    rwa [TauCeti.PDE.norm_c1OutwardNormal hC1 hy, one_mul] at hcs
  · have hα_pos : 0 < (α : ℝ) := lt_of_le_of_ne α.coe_nonneg (Ne.symm hα0)
    obtain ⟨_, _, _, r₀, M, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
    rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
    refine ⟨max (r₀ ^ (-(α : ℝ))) M + 1, by positivity, fun x hx y hy ↦ ?_⟩
    by_cases hxy : r₀ ≤ ‖x - y‖
    · have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hr₀ hxy
      have h1 : 1 ≤ r₀ ^ (-(α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
        rw [show (1 : ℝ) = r₀ ^ (-(α : ℝ)) * r₀ ^ (α : ℝ) by
          rw [← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀.le hxy α.coe_nonneg)
          (Real.rpow_nonneg hr₀.le _)
      have hpow : ‖x - y‖ ≤ r₀ ^ (-(α : ℝ)) * ‖x - y‖ ^ (1 + (α : ℝ)) := by
        calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
          _ ≤ (r₀ ^ (-(α : ℝ)) * ‖x - y‖ ^ (α : ℝ)) * ‖x - y‖ := by gcongr
          _ = r₀ ^ (-(α : ℝ)) * (‖x - y‖ ^ (1 : ℝ) * ‖x - y‖ ^ (α : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = r₀ ^ (-(α : ℝ)) * ‖x - y‖ ^ (1 + (α : ℝ)) := by rw [← Real.rpow_add hxy_pos]
      have hcs := abs_real_inner_le_norm (TauCeti.PDE.c1OutwardNormal hn Ω y) (x - y)
      rw [TauCeti.PDE.norm_c1OutwardNormal hC1 hy, one_mul] at hcs
      exact hcs.trans (hpow.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)))
    · push Not at hxy
      obtain ⟨C, hcent, h0, hcd, _, hhol, hmatch⟩ := hcharts y hy
      let Φ := graphChartPhi hn C; let Ψ := graphChartPsi hn C
      have hVopen : IsOpen (Ψ ⁻¹' ball C.center r₀) :=
        isOpen_ball.preimage (graphChartPsi_contDiff hn hcd).continuous
      have hΦUV : MapsTo Φ (ball C.center r₀) (Ψ ⁻¹' ball C.center r₀) := fun w hw ↦ by
        change Ψ (Φ w) ∈ ball C.center r₀
        dsimp only [Ψ, Φ]
        rwa [graphChartPsi_graphChartPhi]
      have hνy := TauCeti.PDE.c1OutwardNormal_eq_of_chart hopen isOpen_ball hVopen hΦUV
        (fun _ h ↦ h) (fun w _ ↦ graphChartPsi_graphChartPhi hn C w)
        (fun w _ ↦ graphChartPhi_graphChartPsi hn C w) (graphChartPhi_contDiff hn hcd).contDiffOn
        (graphChartPsi_contDiff hn hcd).contDiffOn
        (fun w hw ↦ graphChart_iff_mem hn hr₀ hM.le rfl hmatch hw) (mem_ball_self hr₀) (hcent ▸ hy)
      rw [hcent] at hνy
      set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Φ z ⟨0, hn⟩
      have hle_fderiv : |⟪TauCeti.PDE.c1OutwardNormal hn Ω y, x - y⟫_ℝ| ≤
          |(fderiv ℝ φ y) (x - y)| := by
        rw [hνy, inner_neg_left, abs_neg, real_inner_smul_left, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inner_gradient_left]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (inv_le_one_of_one_le₀ (one_le_norm_grad_graphChartPhi_zero hn hcd y))
      have hx_ball : x ∈ ball C.center r₀ ∩ frontier Ω :=
        ⟨by rwa [hcent, mem_ball, dist_eq_norm], hx⟩
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hx_ball
      have htan_y : tangentialCoord (C.toCoord y) = 0 := by
        rw [show C.toCoord y = 0 by simp [BoundaryGraphChart.toCoord_apply, hcent]]; ext i; simp
      let u' : EuclideanSpace ℝ (Fin (n - 1)) := tangentialCoord (C.toCoord x)
      have hfd_val : (fderiv ℝ φ y) (x - y) = C.profile u' - (fderiv ℝ C.profile 0) u' := by
        rw [(fderiv_graphChartPhi_zero hn hcd y).fderiv]
        have hrot_sub : C.rotation.toContinuousLinearMap (x - y) = C.toCoord x := by
          rw [BoundaryGraphChart.toCoord_apply, hcent]; rfl
        simp only [ContinuousLinearMap.comp_apply, sub_apply, hrot_sub, htan_y]
        change verticalCoord (C.toCoord x) - (fderiv ℝ C.profile 0) u' =
          C.profile u' - (fderiv ℝ C.profile 0) u'
        rw [hx_ball.2]
      let ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
        fun z' ↦ C.profile z' - (fderiv ℝ C.profile 0) z'
      have hψ_bd : ∀ z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ‖u'‖,
          ‖fderiv ℝ ψ z'‖ ≤ M * ‖u'‖ ^ (α : ℝ) := fun z' hz' ↦ by
        rw [mem_closedBall_zero_iff] at hz'
        have hψd : HasFDerivAt ψ (fderiv ℝ C.profile z' - fderiv ℝ C.profile 0) z' :=
          (hcd.differentiable one_ne_zero z').hasFDerivAt.sub
            (fderiv ℝ C.profile 0).hasFDerivAt
        rw [hψd.fderiv]
        have h1 := hhol hα_pos z' 0; rw [sub_zero] at h1
        refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz' α.coe_nonneg) hM.le)
        rw [show ‖(fderiv ℝ C.profile z' - fderiv ℝ C.profile 0) v‖ =
            ‖(iteratedFDeriv ℝ 1 C.profile z' - iteratedFDeriv ℝ 1 C.profile 0)
              (fun _ : Fin 1 ↦ v)‖ from by simp [iteratedFDeriv_one_apply]]
        calc _ ≤ ‖iteratedFDeriv ℝ 1 C.profile z' - iteratedFDeriv ℝ 1 C.profile 0‖ *
                ∏ _ : Fin 1, ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ (M * ‖z'‖ ^ (α : ℝ)) * ‖v‖ := by
              simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1)))
        ‖u'‖).norm_image_sub_le_of_norm_fderiv_le (fun z' _ ↦
          (hcd.differentiable one_ne_zero z').sub (fderiv ℝ C.profile 0).differentiableAt)
        hψ_bd (mem_closedBall_self (norm_nonneg u')) (mem_closedBall_zero_iff.mpr le_rfl)
      change |ψ u' - ψ 0| ≤ M * ‖u'‖ ^ (α : ℝ) * ‖u' - 0‖ at hmvt
      rw [show ψ 0 = 0 by simp [ψ, h0], show ψ u' = (fderiv ℝ φ y) (x - y) by simp [ψ, hfd_val],
        sub_zero, sub_zero] at hmvt
      have hu'_le : ‖u'‖ ≤ ‖x - y‖ := by
        dsimp [u']; rw [BoundaryGraphChart.toCoord_apply, hcent]
        exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
      have hmvt2 : |(fderiv ℝ φ y) (x - y)| ≤ M * ‖x - y‖ ^ (1 + (α : ℝ)) := by
        calc |(fderiv ℝ φ y) (x - y)| ≤ M * ‖u'‖ ^ (α : ℝ) * ‖u'‖ := hmvt
          _ = M * ‖u'‖ ^ (1 + (α : ℝ)) := by
              by_cases hu0 : u' = 0
              · simp [hu0, Real.zero_rpow (by positivity : 1 + (α : ℝ) ≠ 0)]
              · calc _ = M * (‖u'‖ ^ (1 : ℝ) * ‖u'‖ ^ (α : ℝ)) := by rw [Real.rpow_one]; ring
                  _ = _ := by rw [← Real.rpow_add (norm_pos_iff.mpr hu0)]
          _ ≤ M * ‖x - y‖ ^ (1 + (α : ℝ)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hu'_le (by positivity)) hM.le
      exact hle_fderiv.trans (hmvt2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)))

end TangentPlaneApproximation

/-! ### 2. Surface-Measure Ball Bounds and Dyadic-Shell Integral Estimates -/

section SurfaceMeasureAndDyadicBounds

private lemma isFiniteMeasure_euclideanSurfaceMeasure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  ⟨by rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
      have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
      rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
        inter_self] at hlt⟩

/-- On any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$), the surface
measure of any boundary ball grows at most like $C r^{n - 1}$, uniformly in $x \in \partial\Omega$
and $r \ge 0$. -/
theorem euclideanSurfaceMeasure_ball_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    ∃ C > 0, ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 ≤ r →
      TauCeti.PDE.euclideanSurfaceMeasure Ω (Metric.ball x r) ≤
        ENNReal.ofReal (C * r ^ (n - 1)) := by
  have hd : 0 < n := by omega
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hS_fin : TauCeti.PDE.euclideanSurfaceMeasure Ω univ < ⊤ :=
    (isFiniteMeasure_euclideanSurfaceMeasure hΩ).measure_univ_lt_top
  let S_tot : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal
  rcases MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases MeasureTheory.hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, hcharts⟩
  let ω_sub : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hω_pos : 0 < ω_sub := TauCeti.volume_real_unitBall_pos (n - 1)
  let C_loc : ℝ := (1 + M) ^ (n - 1) * ω_sub
  let C_glob : ℝ := S_tot / r₀ ^ (n - 1)
  refine ⟨max C_loc C_glob + 1, by positivity, fun x hx r hr ↦ ?_⟩
  by_cases hrr₀ : r < r₀
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      obtain ⟨C, hcent, _, hlip, hmatch⟩ := hcharts x hx
      let Φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
        fun y' ↦ C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))
      have hΦ_lip : LipschitzWith (1 + M.toNNReal) Φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm]; dsimp only [Φ]
        rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
          add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map,
          show @euclideanSplitJoin n a (C.profile a) - @euclideanSplitJoin n b (C.profile b) =
            @euclideanSplitJoin n (a - b) (C.profile a - C.profile b) from by
            ext i; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> simp]
        have hsq := norm_sq_euclideanSplitJoin hd (a - b) (C.profile a - C.profile b)
        have hp_sq : (C.profile a - C.profile b) ^ 2 ≤ (M * ‖a - b‖) ^ 2 := by
          rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hlip a b)
        have hle : ‖@euclideanSplitJoin n (a - b) (C.profile a - C.profile b)‖ ≤
            (1 + M) * ‖a - b‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg (a - b)]
        simpa [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal M hM.le] using hle
      have hsub : ball x r ∩ frontier Ω ⊆ Φ '' ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
        intro y ⟨hyb, hyf⟩
        have hyb₀ : y ∈ ball C.center r₀ ∩ frontier Ω :=
          ⟨by rw [hcent]; exact ball_subset_ball hrr₀.le hyb, hyf⟩
        rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hyb₀
        refine ⟨tangentialCoord (C.toCoord y), ?_, ?_⟩
        · rw [mem_ball_zero_iff]; refine (norm_tangentialCoord_le _).trans_lt ?_
          rw [BoundaryGraphChart.toCoord_apply, hcent, C.rotation.norm_map]
          simpa [mem_ball, dist_eq_norm] using hyb
        · dsimp only [Φ]
          rw [← hyb₀.2, euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isOpen_ball.measurableSet]
      have hscale : μHE[n - 1] (Φ '' ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) ≤
          ((1 + M.toNNReal : ℝ≥0) : ℝ≥0∞) ^ (n - 1) *
            μHE[n - 1] (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) := by
        rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (n - 1),
          TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (n - 1)]
        simp only [_root_.smul_apply, smul_eq_mul]
        have hhm := hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (n - 1))
          (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r)
        rw [ENNReal.rpow_natCast] at hhm
        exact (mul_le_mul_of_nonneg_left hhm zero_le).trans_eq (mul_left_comm _ _ _)
      have hvol : μHE[n - 1] (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) =
          ENNReal.ofReal (ω_sub * r ^ (n - 1)) := by
        rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume (n - 1)]
        have hbr := EuclideanSpace.volume_ball (Fin (n - 1)) 0 r
        have hb1 := EuclideanSpace.volume_ball (Fin (n - 1)) 0 1
        simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hbr hb1
        have hvol1 : volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) =
            ENNReal.ofReal ω_sub := by
          dsimp only [ω_sub]
          rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        rw [hbr, ← hb1, hvol1, mul_comm, ← ENNReal.ofReal_pow hr_pos.le,
          ← ENNReal.ofReal_mul hω_pos.le]
      have hK_eq : ((1 + M.toNNReal : ℝ≥0) : ℝ≥0∞) ^ (n - 1) =
          ENNReal.ofReal ((1 + M) ^ (n - 1)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
          NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal M hM.le]
      refine (measure_mono (μ := μHE[n - 1]) hsub).trans (hscale.trans ?_)
      rw [hvol, hK_eq, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left C_loc C_glob).trans (by linarith)) (pow_nonneg hr_pos.le _))
  · push Not at hrr₀
    have hstot : S_tot ≤ C_glob * r ^ (n - 1) := by
      rw [show S_tot = C_glob * r₀ ^ (n - 1) by
        dsimp [C_glob]; field_simp [(pow_pos hr₀ (n - 1)).ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hrr₀ (n - 1))
        (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr₀.le _))
    calc TauCeti.PDE.euclideanSurfaceMeasure Ω (ball x r)
        ≤ TauCeti.PDE.euclideanSurfaceMeasure Ω univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal S_tot := (ENNReal.ofReal_toReal hS_fin.ne).symm
      _ ≤ ENNReal.ofReal ((max C_loc C_glob + 1) * r ^ (n - 1)) := ENNReal.ofReal_le_ofReal
          (hstot.trans (mul_le_mul_of_nonneg_right ((le_max_right C_loc C_glob).trans (by linarith))
            (pow_nonneg hr _)))

/-- Every singleton has `euclideanSurfaceMeasure Ω` zero on a bounded Lipschitz domain in `ℝⁿ`
(`n ≥ 2`). -/
theorem euclideanSurfaceMeasure_singleton {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.euclideanSurfaceMeasure Ω {x} = 0 := by
  by_cases hx : x ∈ frontier Ω
  · obtain ⟨C, hC, hball⟩ := euclideanSurfaceMeasure_ball_le hn hΩ
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨δ, _, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (by positivity : (0 : ℝ≥0∞) < ε)
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ_lt.1
    let r : ℝ := min 1 (δ / C); have hr : 0 < r := lt_min one_pos (div_pos hδ_pos hC)
    calc TauCeti.PDE.euclideanSurfaceMeasure Ω {x}
        ≤ TauCeti.PDE.euclideanSurfaceMeasure Ω (ball x r) :=
          measure_mono fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact mem_ball_self hr
      _ ≤ ENNReal.ofReal (C * r ^ (n - 1)) := hball x hx r hr.le
      _ ≤ ENNReal.ofReal (C * r) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((pow_le_pow_of_le_one hr.le (min_le_left _ _) (by omega)).trans_eq (pow_one r)) hC.le)
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (mul_div_cancel₀ δ hC.ne'))
      _ ≤ ε := hδ_lt.2.le
  · rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (measurableSet_singleton x),
      show ({x} : Set (EuclideanSpace ℝ (Fin n))) ∩ frontier Ω = ∅ from by
        ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hx, measure_empty]

private lemma ball_diff_singleton_subset_dyadic {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (_hδ : 0 < δ) :
    ball x δ \ {x} ⊆ ⋃ k : ℕ, ball x ((2 : ℝ)⁻¹ ^ k * δ) \ ball x ((2 : ℝ)⁻¹ ^ (k + 1) * δ) := by
  intro y ⟨hyb, hyx⟩
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hyx)
  have hlt : ‖x - y‖ < δ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hyb
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * δ) atTop (𝓝 (0 * δ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const δ
  rw [zero_mul] at htend
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k * δ ≤ ‖x - y‖ := (htend.eventually (Iic_mem_nhds hpos)).exists
  let k := Nat.find hex; have hk_le : (2 : ℝ)⁻¹ ^ k * δ ≤ ‖x - y‖ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0; have h0 : k = 0 := by omega
    rw [h0, pow_zero, one_mul] at hk_le; linarith
  refine mem_iUnion.mpr ⟨k - 1, ?_, ?_⟩
  · have hprev : ‖x - y‖ < (2 : ℝ)⁻¹ ^ (k - 1) * δ := by
      by_contra hge; push Not at hge; exact Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one) hge
    simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hprev
  · rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt, show (k - 1) + 1 = k by omega]; exact hk_le

private lemma compl_ball_subset_dyadic {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    (ball x δ)ᶜ ⊆ ⋃ k : ℕ, ball x ((2 : ℝ) ^ (k + 1) * δ) \ ball x ((2 : ℝ) ^ k * δ) := by
  intro y hy
  have hge : δ ≤ ‖x - y‖ := by simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hy
  have hex : ∃ k : ℕ, ‖x - y‖ < (2 : ℝ) ^ k * δ :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hδ).eventually
      (Ioi_mem_atTop ‖x - y‖)).exists
  let k := Nat.find hex; have hk_lt : ‖x - y‖ < (2 : ℝ) ^ k * δ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0; have h0 : k = 0 := by omega
    rw [h0, pow_zero, one_mul] at hk_lt; linarith
  refine mem_iUnion.mpr ⟨k - 1, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, norm_sub_rev, show (k - 1) + 1 = k by omega]; exact hk_lt
  · rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
    by_contra hlt; exact Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one) (not_le.mp hlt)

private lemma dyadic_shell_lintegral_le {n : ℕ} (σ : Measure (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))} {rad R_ball e C : ℝ}
    (hrad : 0 < rad) (he : e ≤ 0)
    (hS : ∀ y ∈ S, rad ≤ ‖x - y‖) (hσ : σ S ≤ ENNReal.ofReal (C * R_ball ^ (n - 1))) :
    ∫⁻ y in S, ENNReal.ofReal (‖x - y‖ ^ e) ∂σ ≤
      ENNReal.ofReal (rad ^ e * (C * R_ball ^ (n - 1))) := by
  calc ∫⁻ y in S, ENNReal.ofReal (‖x - y‖ ^ e) ∂σ
      ≤ ∫⁻ _ in S, ENNReal.ofReal (rad ^ e) ∂σ := setLIntegral_mono measurable_const fun y hy ↦
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hrad (hS y hy) he)
    _ = ENNReal.ofReal (rad ^ e) * σ S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (rad ^ e) * ENNReal.ofReal (C * R_ball ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hσ zero_le
    _ = ENNReal.ofReal (rad ^ e * (C * R_ball ^ (n - 1))) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg hrad.le _)).symm

private lemma tsum_ennreal_ofReal_geometric {A₀ r : ℝ} (hA₀ : 0 ≤ A₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : ℕ → ℝ≥0∞} (hf : ∀ k, f k ≤ ENNReal.ofReal (A₀ * r ^ k)) :
    ∑' k : ℕ, f k ≤ ENNReal.ofReal (A₀ * (1 - r)⁻¹) := by
  have hsum := summable_geometric_of_lt_one hr0 hr1
  refine (tsum_le_tsum hf).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hsum.mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma rpow_two_mul_delta_eq {a b e m δ : ℝ} (hδ : 0 < δ) :
    ((2 : ℝ) ^ a * δ) ^ e * ((2 : ℝ) ^ b * δ) ^ m =
      (2 : ℝ) ^ (a * e + b * m) * δ ^ (e + m) := by
  rw [Real.mul_rpow (by positivity) hδ.le, Real.mul_rpow (by positivity) hδ.le,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
  calc ((2 : ℝ) ^ (a * e) * δ ^ e) * ((2 : ℝ) ^ (b * m) * δ ^ m)
      = ((2 : ℝ) ^ (a * e) * (2 : ℝ) ^ (b * m)) * (δ ^ e * δ ^ m) := by ring
    _ = _ := by rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hδ]

/-- Dyadic-shell local integrability bound for the weakly singular kernel `‖x - y‖^{-(n-1-γ)}`
(`γ > 0`) on `frontier Ω` of any bounded Lipschitz domain (`n ≥ 2`):
`∫⁻ y in ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ_Ω ≤
  ENNReal.ofReal (C₁ * δ ^ γ)`. -/
theorem lintegral_rpow_neg_ball_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₁ > 0, ∀ x ∈ frontier Ω, ∀ δ : ℝ, 0 < δ →
      ∫⁻ y in Metric.ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ)))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤ ENNReal.ofReal (C₁ * δ ^ γ) := by
  obtain ⟨C, hC, hball⟩ := euclideanSurfaceMeasure_ball_le hn hΩ
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  by_cases hγn : γ ≤ (n : ℝ) - 1
  · let r : ℝ := (2 : ℝ) ^ (-γ); have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := by
      dsimp [r]; rw [Real.rpow_neg zero_le_two, inv_lt_one_iff₀]; right
      exact Real.one_lt_rpow one_lt_two hγ
    let C₁ : ℝ := C * (2 : ℝ) ^ ((n : ℝ) - 1 - γ) * (1 - r)⁻¹
    refine ⟨C₁, by dsimp [C₁]; positivity, fun x hx δ hδ ↦ ?_⟩
    have hcongr : ball x δ =ᵐ[σ] ball x δ \ {x} := ae_eq_set.mpr ⟨by
      rw [Set.sdiff_sdiff_cancel_left fun y hy ↦ by
        rw [mem_singleton_iff.mp hy]; exact mem_ball_self hδ]
      exact euclideanSurfaceMeasure_singleton hn hΩ x, by simp⟩
    rw [setLIntegral_congr hcongr]
    let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ ball x ((2 : ℝ)⁻¹ ^ k * δ) \ ball x ((2 : ℝ)⁻¹ ^ (k + 1) * δ)
    have h1 : ∫⁻ y in ball x δ \ {x}, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ ≤
        ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ :=
      (lintegral_mono_set (ball_diff_singleton_subset_dyadic x hδ)).trans (lintegral_iUnion_le A _)
    have hterm : ∀ k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((n : ℝ) - 1 - γ) * δ ^ γ * r ^ k) := fun k ↦ by
      refine (dyadic_shell_lintegral_le σ (x := x) (S := A k) (rad := (2 : ℝ)⁻¹ ^ (k + 1) * δ)
        (R_ball := (2 : ℝ)⁻¹ ^ k * δ) (e := -((n : ℝ) - 1 - γ)) (C := C)
        (by positivity) (by linarith)
        (fun y hy ↦ by have h := hy.2; rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h)
        ((measure_mono Set.sdiff_subset).trans (hball x hx _ (by positivity)))).trans_eq
        (congrArg ENNReal.ofReal ?_)
      have h2_inv : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (-(m : ℝ)) := fun m ↦ by
        rw [← Real.rpow_natCast (2 : ℝ)⁻¹ m, inv_eq_one_div, one_div,
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      dsimp [r]
      rw [h2_inv (k + 1), h2_inv k, Nat.cast_add, Nat.cast_one,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ)) * δ) (n - 1), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one, mul_left_comm, rpow_two_mul_delta_eq hδ,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) k, ← Real.rpow_mul zero_le_two,
        show (-((k : ℝ) + 1) * -((n : ℝ) - 1 - γ) + -(k : ℝ) * ((n : ℝ) - 1)) =
          ((n : ℝ) - 1 - γ) + (-γ * (k : ℝ)) by ring, Real.rpow_add zero_lt_two,
        show -((n : ℝ) - 1 - γ) + ((n : ℝ) - 1) = γ by ring]; ring
    exact h1.trans ((tsum_ennreal_ofReal_geometric (by positivity) hr_nn hr_lt hterm).trans_eq
      (congrArg ENNReal.ofReal (by dsimp [C₁]; ring)))
  · push Not at hγn
    refine ⟨C, hC, fun x hx δ hδ ↦ ?_⟩
    calc ∫⁻ y in ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ
        ≤ ∫⁻ _ in ball x δ, ENNReal.ofReal (δ ^ (-((n : ℝ) - 1 - γ))) ∂σ :=
          setLIntegral_mono measurable_const fun y hy ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
            (norm_nonneg _) (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using
              (mem_ball.mp hy).le) (by linarith))
      _ = ENNReal.ofReal (δ ^ (-((n : ℝ) - 1 - γ))) * σ (ball x δ) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (δ ^ (-((n : ℝ) - 1 - γ))) * ENNReal.ofReal (C * δ ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left (hball x hx δ hδ.le) zero_le
      _ = ENNReal.ofReal (C * δ ^ γ) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
          congr 1; rw [← Real.rpow_natCast δ (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          calc _ = C * (δ ^ (-((n : ℝ) - 1 - γ)) * δ ^ ((n : ℝ) - 1)) := by ring
            _ = _ := by
                rw [← Real.rpow_add hδ]
                congr 1
                ring_nf

/-- Dyadic-shell far-field integrability bound for `‖x - y‖^{-(n-1+s)}` (`s > 0`) on
`frontier Ω` of any bounded Lipschitz domain (`n ≥ 2`):
`∫⁻ y in (ball x δ)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 + s))) ∂σ_Ω ≤
  ENNReal.ofReal (C₂ * δ ^ (-s))`. -/
theorem lintegral_rpow_neg_compl_ball_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {s : ℝ} (hs : 0 < s) :
    ∃ C₂ > 0, ∀ x ∈ frontier Ω, ∀ δ : ℝ, 0 < δ →
      ∫⁻ y in (Metric.ball x δ)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 + s)))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤ ENNReal.ofReal (C₂ * δ ^ (-s)) := by
  obtain ⟨C, hC, hball⟩ := euclideanSurfaceMeasure_ball_le hn hΩ
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  let r : ℝ := (2 : ℝ) ^ (-s); have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    dsimp [r]; rw [Real.rpow_neg zero_le_two, inv_lt_one_iff₀]; right
    exact Real.one_lt_rpow one_lt_two hs
  let C₂ : ℝ := C * (2 : ℝ) ^ (n - 1) * (1 - r)⁻¹
  refine ⟨C₂, by dsimp [C₂]; positivity, fun x hx δ hδ ↦ ?_⟩
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ball x ((2 : ℝ) ^ (k + 1) * δ) \ ball x ((2 : ℝ) ^ k * δ)
  have h1 : ∫⁻ y in (ball x δ)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 + s))) ∂σ ≤
      ∑' k : ℕ, ∫⁻ y in B k, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 + s))) ∂σ :=
    (lintegral_mono_set (compl_ball_subset_dyadic x hδ)).trans (lintegral_iUnion_le B _)
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hterm : ∀ k : ℕ, ∫⁻ y in B k, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 + s))) ∂σ ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (n - 1) * δ ^ (-s) * r ^ k) := fun k ↦ by
    refine (dyadic_shell_lintegral_le σ (x := x) (S := B k) (rad := (2 : ℝ) ^ k * δ)
      (R_ball := (2 : ℝ) ^ (k + 1) * δ) (e := -((n : ℝ) - 1 + s)) (C := C)
      (by positivity) (by linarith)
      (fun y hy ↦ by have h := hy.2; rwa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h)
      ((measure_mono Set.sdiff_subset).trans (hball x hx _ (by positivity)))).trans_eq
      (congrArg ENNReal.ofReal ?_)
    dsimp [r]
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) (k + 1),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * δ) (n - 1),
      Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      mul_left_comm, rpow_two_mul_delta_eq hδ, ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (n - 1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show (k : ℝ) * -((n : ℝ) - 1 + s) + ((k : ℝ) + 1) * ((n : ℝ) - 1) =
        ((n : ℝ) - 1) + (-s * (k : ℝ)) by ring, Real.rpow_add zero_lt_two,
      show -((n : ℝ) - 1 + s) + ((n : ℝ) - 1) = -s by ring]; ring
  exact h1.trans ((tsum_ennreal_ofReal_geometric (by positivity) hr_nn hr_lt hterm).trans_eq
    (congrArg ENNReal.ofReal (by dsimp [C₂]; ring)))

end SurfaceMeasureAndDyadicBounds

/-! ### 3. Weakly Singular Surface Operators on Hölder Spaces and Compactness -/

section WeaklySingularOperators

private lemma isCompact_frontier_of_isBoundedLipschitzDomain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsCompact (frontier Ω) :=
  (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure

private lemma exists_diam_bound_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ‖x - y‖ < D := by
  obtain ⟨R, hR⟩ := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨2 * max R 0 + 1, by linarith [le_max_right R 0], fun x hx y hy ↦ ?_⟩
  have hbd : ∀ z ∈ frontier Ω, ‖z‖ ≤ max R 0 := fun z hz ↦
    (mem_closedBall_zero_iff.mp (closure_minimal hR isClosed_closedBall
      (frontier_subset_closure hz))).trans (le_max_left R 0)
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ max R 0 + max R 0 := add_le_add (hbd x hx) (hbd y hy)
    _ < 2 * max R 0 + 1 := by linarith

private lemma ae_frontier_and_ne {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ᵐ y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω), y ∈ frontier Ω) ∧
    (∀ᵐ y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω), x ≠ y) := by
  refine ⟨?_, ae_iff.mpr ?_⟩
  · rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun _ h ↦ h
  · convert euclideanSurfaceMeasure_singleton hn hΩ x using 2; ext y; simp [eq_comm]

private lemma aestronglyMeasurable_extFrontierFun {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0}
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    AEStronglyMeasurable (HolderPotential.extFrontierFun Ω (fun y ↦ μ y))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  refine (continuousOn_iff_continuous_domRestrict.mpr ?_).aestronglyMeasurable
    isClosed_frontier.measurableSet
  rw [show (frontier Ω).domRestrict (HolderPotential.extFrontierFun Ω (fun y ↦ μ y)) =
      fun y : frontier Ω ↦ μ y from by ext y; exact HolderPotential.extFrontierFun_of_mem _ y.2]
  exact μ.continuous

private lemma aestronglyMeasurable_kernel_slice {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C (frontier Ω) k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    AEStronglyMeasurable (fun y ↦ k x y) (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hcongr : (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier Ω \ {x}) =
      TauCeti.PDE.euclideanSurfaceMeasure Ω := by
    have h1 : TauCeti.PDE.euclideanSurfaceMeasure Ω =
        (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict (frontier Ω) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
        Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
    have h2 : frontier Ω \ {x} =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω] frontier Ω :=
      ae_eq_set.mpr ⟨by simp, measure_mono_null (fun y hy ↦ by
        rw [Set.mem_sdiff] at hy; by_contra hne; exact hy.2 ⟨hy.1, hne⟩)
        (euclideanSurfaceMeasure_singleton hn hΩ x)⟩
    rw [Measure.restrict_congr_set h2, ← h1]
  rw [← hcongr]
  have hcont : ContinuousOn (fun y ↦ k x y) (frontier Ω \ {x}) :=
    hk.continuousOn_offDiag.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
      ⟨hx, hy.1, fun hxy ↦ hy.2 (mem_singleton_iff.mpr hxy.symm)⟩
  exact hcont.aestronglyMeasurable
    (isClosed_frontier.measurableSet.diff (measurableSet_singleton x))

private lemma lintegral_kernel_mul_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C (frontier Ω) k)
    {D C₁ : ℝ} (hD1 : 1 ≤ D) (hD : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ‖x - y‖ < D) (_hC₁ : 0 < C₁)
    (hball_int : ∀ x ∈ frontier Ω, ∀ δ : ℝ, 0 < δ →
      ∫⁻ y in ball x δ, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ)))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤ ENNReal.ofReal (C₁ * δ ^ γ))
    {α : ℝ≥0} (μ : TauCeti.HolderSpace α (frontier Ω) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ∫⁻ y, ‖k x y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤ ENNReal.ofReal (C * C₁ * D ^ γ * ‖μ‖) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  obtain ⟨hfront_ae, hne_ae⟩ := ae_frontier_and_ne hn hΩ x
  have hsub_ae : (fun y ↦ ‖k x y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ) ≤ᵐ[σ]
      fun y ↦ ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) := by
    filter_upwards [hfront_ae, hne_ae] with y hyf hxy
    rw [Real.eNorm_eq_ofReal_abs, abs_mul,
      ← ENNReal.ofReal_mul (mul_nonneg hk.nonneg_bound (norm_nonneg μ))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hμ_le : |HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y| ≤ ‖μ‖ := by
      rw [HolderPotential.extFrontierFun_of_mem _ hyf, ← Real.norm_eq_abs]
      exact TauCeti.HolderSpace.norm_apply_le μ ⟨y, hyf⟩
    calc |k x y| * |HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y|
        ≤ (C * ‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) * ‖μ‖ :=
          mul_le_mul (hk.abs_le hx hyf hxy) hμ_le (abs_nonneg _)
            (mul_nonneg hk.nonneg_bound (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  have hset_eq : ball x D =ᵐ[σ] univ := by
    refine ae_eq_set.mpr ⟨by simp, ?_⟩
    have hnull : σ {y | ¬ y ∈ ball x D} = 0 := ae_iff.mp (by
      filter_upwards [hfront_ae] with y hyf
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hD x hx y hyf)
    exact measure_mono_null (fun y hy ↦ by simp only [Set.mem_sdiff] at hy; exact hy.2) hnull
  have hC_nn := hk.nonneg_bound
  calc ∫⁻ y, ‖k x y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ
      ≤ ∫⁻ y, ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ :=
        lintegral_mono_ae hsub_ae
    _ = ENNReal.ofReal (C * ‖μ‖) *
          ∫⁻ y in ball x D, ENNReal.ofReal (‖x - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ := by
        rw [← setLIntegral_univ, ← setLIntegral_congr hset_eq,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (C₁ * D ^ γ) :=
        mul_le_mul_of_nonneg_left (hball_int x hx D (by linarith)) zero_le
    _ = ENNReal.ofReal (C * C₁ * D ^ γ * ‖μ‖) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC_nn (norm_nonneg μ))]; congr 1; ring

private lemma integrable_kernel_mul_extFrontierFun {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C (frontier Ω) k)
    {α : ℝ≥0} (μ : TauCeti.HolderSpace α (frontier Ω) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    Integrable (fun y ↦ k x y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  obtain ⟨D, hD1, hD⟩ := exists_diam_bound_frontier hΩ
  obtain ⟨C₁, hC₁, hball_int⟩ := lintegral_rpow_neg_ball_le hn hΩ hk.pos_order
  exact ⟨(aestronglyMeasurable_kernel_slice hn hΩ hk hx).mul
    (aestronglyMeasurable_extFrontierFun μ),
    (lintegral_kernel_mul_le hn hΩ hk hD1 hD hC₁ hball_int μ hx).trans_lt ENNReal.ofReal_lt_top⟩

private lemma norm_surfaceKernelIntegral_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsWeaklySingularKernel n γ C (frontier Ω) k) :
    ∃ K₀ ≥ 0, ∀ {α : ℝ≥0} (μ : TauCeti.HolderSpace α (frontier Ω) ℝ)
      {x : EuclideanSpace ℝ (Fin n)}, x ∈ frontier Ω →
      |surfaceKernelIntegral Ω k (fun z ↦ μ z) x| ≤ K₀ * ‖μ‖ := by
  obtain ⟨D, hD1, hD⟩ := exists_diam_bound_frontier hΩ
  obtain ⟨C₁, hC₁, hball_int⟩ := lintegral_rpow_neg_ball_le hn hΩ hk.pos_order
  have hC_nn := hk.nonneg_bound
  refine ⟨C * C₁ * D ^ γ, by positivity, fun {α} μ x hx ↦ ?_⟩
  have hint := integrable_kernel_mul_extFrontierFun hn hΩ hk μ hx
  have hlint := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_kernel_mul_le hn hΩ hk hD1 hD hC₁ hball_int μ hx)
  rw [ENNReal.toReal_ofReal (by positivity)] at hlint
  have hnorm_int : ‖surfaceKernelIntegral Ω k (fun z ↦ μ z) x‖ ≤
      ∫ y, ‖k x y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    rw [surfaceKernelIntegral_def]; exact norm_integral_le_integral_norm _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint.norm.aestronglyMeasurable] at hnorm_int
  have hlint' : (∫⁻ y, ENNReal.ofReal ‖k x y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)).toReal ≤ C * C₁ * D ^ γ * ‖μ‖ := by
    simpa [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using hlint
  simpa [Real.norm_eq_abs] using hnorm_int.trans hlint'

private lemma holder_surfaceKernelIntegral_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ η C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C (frontier Ω) k)
    {β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβlt : (β : ℝ) < min γ η) :
    ∃ K₁ ≥ 0, ∀ {α : ℝ≥0} (μ : TauCeti.HolderSpace α (frontier Ω) ℝ)
      {x₁ x₂ : EuclideanSpace ℝ (Fin n)}, x₁ ∈ frontier Ω → x₂ ∈ frontier Ω →
      |surfaceKernelIntegral Ω k (fun z ↦ μ z) x₁ -
        surfaceKernelIntegral Ω k (fun z ↦ μ z) x₂| ≤ K₁ * ‖μ‖ * ‖x₁ - x₂‖ ^ (β : ℝ) := by
  have hβγ : (β : ℝ) < γ := lt_of_lt_of_le hβlt (min_le_left _ _)
  have hβη : (β : ℝ) < η := lt_of_lt_of_le hβlt (min_le_right _ _)
  let s : ℝ := η - (β : ℝ)
  have hs : 0 < s := sub_pos.mpr hβη
  obtain ⟨D, hD1, hD⟩ := exists_diam_bound_frontier hΩ
  obtain ⟨C₁, _, hball_int⟩ :=
    lintegral_rpow_neg_ball_le hn hΩ hk.toIsWeaklySingularKernel.pos_order
  obtain ⟨C₂, _, hcompl_int⟩ := lintegral_rpow_neg_compl_ball_le hn hΩ hs
  have hC_nn := hk.toIsWeaklySingularKernel.nonneg_bound
  let K₁ : ℝ := C * C₁ * ((2 : ℝ) ^ γ + (3 : ℝ) ^ γ) * D ^ (γ - (β : ℝ)) +
    C * D ^ (γ - (β : ℝ)) * C₂ * (2 : ℝ) ^ (-s)
  refine ⟨K₁, by positivity, fun {α} μ x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  by_cases hx12 : x₁ = x₂
  · subst hx12; simp [Real.zero_rpow hβ0.ne']
  · let r := ‖x₁ - x₂‖
    have hr_pos : 0 < r := norm_sub_pos_iff.mpr hx12
    have hr_lt_D : r < D := hD x₁ hx₁ x₂ hx₂
    let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
    have hint1 := integrable_kernel_mul_extFrontierFun hn hΩ hk.toIsWeaklySingularKernel μ hx₁
    have hint2 := integrable_kernel_mul_extFrontierFun hn hΩ hk.toIsWeaklySingularKernel μ hx₂
    have hint_diff : Integrable
        (fun y ↦ (k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y) σ :=
      (hint1.sub hint2).congr (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
    have hnorm_diff : |surfaceKernelIntegral Ω k (fun z ↦ μ z) x₁ -
        surfaceKernelIntegral Ω k (fun z ↦ μ z) x₂| ≤ (∫⁻ y, ‖(k x₁ y - k x₂ y) *
          HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ).toReal := by
      rw [surfaceKernelIntegral_def, surfaceKernelIntegral_def, ← integral_sub hint1 hint2,
        show (fun y ↦ k x₁ y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y -
          k x₂ y * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y) =
          fun y ↦ (k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y from by
          ext y; ring]
      have h1 := norm_integral_le_integral_norm (μ := σ)
        (fun y ↦ (k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_diff.norm.aestronglyMeasurable] at h1
      simpa [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs] using h1
    obtain ⟨hfront_ae, hne1_ae⟩ := ae_frontier_and_ne hn hΩ x₁
    have hne2_ae := (ae_frontier_and_ne hn hΩ x₂).2
    let B := ball x₁ (2 * r)
    have hμ_le : ∀ {y}, y ∈ frontier Ω → |HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y| ≤ ‖μ‖ :=
      fun hyf ↦ by rw [HolderPotential.extFrontierFun_of_mem _ hyf, ← Real.norm_eq_abs]
                   exact TauCeti.HolderSpace.norm_apply_le μ ⟨_, hyf⟩
    have hnear_le : ∫⁻ y in B, ‖(k x₁ y - k x₂ y) *
          HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ ≤ ENNReal.ofReal
          (C * C₁ * ((2 : ℝ) ^ γ + (3 : ℝ) ^ γ) * D ^ (γ - (β : ℝ)) * ‖μ‖ * r ^ (β : ℝ)) := by
      have hsub_near : ∀ᵐ y ∂(σ.restrict B),
          ‖(k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ≤
            ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (‖x₁ - y‖ ^ (-((n : ℝ) - 1 - γ))) +
              ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (‖x₂ - y‖ ^ (-((n : ℝ) - 1 - γ))) := by
        filter_upwards [ae_restrict_of_ae hfront_ae, ae_restrict_of_ae hne1_ae,
          ae_restrict_of_ae hne2_ae] with y hyf h1y h2y
        rw [Real.eNorm_eq_ofReal_abs, abs_mul,
          ← ENNReal.ofReal_mul (mul_nonneg hC_nn (norm_nonneg μ)),
          ← ENNReal.ofReal_mul (mul_nonneg hC_nn (norm_nonneg μ)),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |k x₁ y - k x₂ y| * |HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y|
            ≤ (|k x₁ y| + |k x₂ y|) * ‖μ‖ :=
              mul_le_mul (abs_sub _ _) (hμ_le hyf) (abs_nonneg _) (by positivity)
          _ ≤ (C * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 - γ)) +
                C * ‖x₂ - y‖ ^ (-((n : ℝ) - 1 - γ))) * ‖μ‖ := mul_le_mul_of_nonneg_right
              (add_le_add (hk.toIsWeaklySingularKernel.abs_le hx₁ hyf h1y)
                (hk.toIsWeaklySingularKernel.abs_le hx₂ hyf h2y)) (norm_nonneg μ)
          _ = _ := by ring
      have hB_sub : B ⊆ ball x₂ (3 * r) := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        calc ‖y - x₂‖ = ‖(y - x₁) + (x₁ - x₂)‖ := by congr 1; abel
          _ ≤ ‖y - x₁‖ + ‖x₁ - x₂‖ := norm_add_le _ _
          _ < 2 * r + r := add_lt_add_of_lt_of_le hy le_rfl
          _ = 3 * r := by ring
      have hr_pow : r ^ γ ≤ D ^ (γ - (β : ℝ)) * r ^ (β : ℝ) := by
        rw [show r ^ γ = r ^ (γ - (β : ℝ)) * r ^ (β : ℝ) by
          rw [← Real.rpow_add hr_pos]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr_pos.le hr_lt_D.le (by linarith))
          (Real.rpow_nonneg hr_pos.le _)
      calc ∫⁻ y in B, ‖(k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ
          ≤ (∫⁻ y in B, ENNReal.ofReal (C * ‖μ‖) *
              ENNReal.ofReal (‖x₁ - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ) +
              (∫⁻ y in B, ENNReal.ofReal (C * ‖μ‖) *
                ENNReal.ofReal (‖x₂ - y‖ ^ (-((n : ℝ) - 1 - γ))) ∂σ) :=
            (lintegral_mono_ae hsub_near).trans_eq (lintegral_add_left (by fun_prop) _)
        _ ≤ ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (C₁ * (2 * r) ^ γ) +
              ENNReal.ofReal (C * ‖μ‖) * ENNReal.ofReal (C₁ * (3 * r) ^ γ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hball_int x₁ hx₁ (2 * r) (by positivity)) zero_le)
              (mul_le_mul_of_nonneg_left ((lintegral_mono_set hB_sub).trans
                (hball_int x₂ hx₂ (3 * r) (by positivity))) zero_le)
        _ = ENNReal.ofReal (C * ‖μ‖ * (C₁ * (2 * r) ^ γ) + C * ‖μ‖ * (C₁ * (3 * r) ^ γ)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (C * C₁ * ((2 : ℝ) ^ γ + (3 : ℝ) ^ γ) * D ^ (γ - (β : ℝ)) *
              ‖μ‖ * r ^ (β : ℝ)) := ENNReal.ofReal_le_ofReal (by
            rw [Real.mul_rpow zero_le_two hr_pos.le, Real.mul_rpow (by norm_num) hr_pos.le]
            calc _ = C * C₁ * ((2 : ℝ) ^ γ + (3 : ℝ) ^ γ) * ‖μ‖ * r ^ γ := by ring
              _ ≤ C * C₁ * ((2 : ℝ) ^ γ + (3 : ℝ) ^ γ) * ‖μ‖ *
                    (D ^ (γ - (β : ℝ)) * r ^ (β : ℝ)) :=
                  mul_le_mul_of_nonneg_left hr_pow (by positivity)
              _ = _ := by ring)
    have hfar_le :
        ∫⁻ y in Bᶜ, ‖(k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ ≤
          ENNReal.ofReal (C * D ^ (γ - (β : ℝ)) * C₂ * (2 : ℝ) ^ (-s) * ‖μ‖ * r ^ (β : ℝ)) := by
      have hsub_far : ∀ᵐ y ∂(σ.restrict Bᶜ),
          ‖(k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ≤
            ENNReal.ofReal (C * r ^ η * D ^ (γ - (β : ℝ)) * ‖μ‖) * ENNReal.ofReal (‖x₁ -
              y‖ ^ (-((n : ℝ) - 1 + s))) := by
        filter_upwards [ae_restrict_of_ae hfront_ae, ae_restrict_of_ae hne1_ae,
          ae_restrict_of_ae hne2_ae,
            ae_restrict_mem isOpen_ball.measurableSet.compl] with y hyf h1y h2y hyB
        have hsep : 2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ := by
          simpa [B, r, mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hyB
        have hy_pos : 0 < ‖x₁ - y‖ := norm_sub_pos_iff.mpr h1y
        have hrpow_y : ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + η - γ)) ≤
          D ^ (γ - (β : ℝ)) * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + s)) := by
          rw [show -((n : ℝ) - 1 + η - γ) = (γ - (β : ℝ)) + (-((n : ℝ) - 1 + s)) by
              dsimp [s]; ring, Real.rpow_add hy_pos]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hy_pos.le (hD x₁ hx₁ y hyf).le (by linarith))
            (Real.rpow_nonneg hy_pos.le _)
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |k x₁ y - k x₂ y| * |HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y|
            ≤ (C * r ^ η * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + η - γ))) * ‖μ‖ :=
              mul_le_mul (hk.diff_le hx₁ hx₂ hyf h1y h2y hsep) (hμ_le hyf) (abs_nonneg _)
                (by positivity)
          _ ≤ (C * r ^ η * (D ^ (γ - (β : ℝ)) * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + s)))) * ‖μ‖ := by
              gcongr
          _ = _ := by ring
      calc ∫⁻ y in Bᶜ, ‖(k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ
          ≤ ENNReal.ofReal (C * r ^ η * D ^ (γ - (β : ℝ)) * ‖μ‖) *
              ∫⁻ y in Bᶜ, ENNReal.ofReal (‖x₁ - y‖ ^ (-((n : ℝ) - 1 + s))) ∂σ :=
            (lintegral_mono_ae hsub_far).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal (C * r ^ η * D ^ (γ - (β : ℝ)) * ‖μ‖) *
              ENNReal.ofReal (C₂ * (2 * r) ^ (-s)) :=
            mul_le_mul_of_nonneg_left (hcompl_int x₁ hx₁ (2 * r) (by positivity)) zero_le
        _ = ENNReal.ofReal (C * D ^ (γ - (β : ℝ)) * C₂ * (2 : ℝ) ^ (-s) * ‖μ‖ * r ^ (β : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr_pos.le]
            congr 1; have hr_prod : r ^ η * r ^ (-s) = r ^ (β : ℝ) := by
              rw [← Real.rpow_add hr_pos]; dsimp [s]; congr 1; ring
            calc _ = C * D ^ (γ - (β : ℝ)) * C₂ * (2 : ℝ) ^ (-s) * ‖μ‖ * (r ^ η * r ^ (-s)) := by
                  ring
              _ = _ := by rw [hr_prod]
    have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top (by
      rw [← lintegral_add_compl _ isOpen_ball.measurableSet]
      refine (add_le_add hnear_le hfar_le).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp [K₁]; ring :
      ∫⁻ y, ‖(k x₁ y - k x₂ y) * HolderPotential.extFrontierFun Ω (fun z ↦ μ z) y‖ₑ ∂σ ≤
        ENNReal.ofReal (K₁ * ‖μ‖ * r ^ (β : ℝ)))
    rw [ENNReal.toReal_ofReal (by positivity)] at hfin; exact hnorm_diff.trans hfin

/-- A kernel satisfying `IsHolderWeaklySingularKernel n γ η C (frontier Ω) k` on a bounded
Lipschitz domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) induces a bounded linear operator
`TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace β (frontier Ω) ℝ` for every
`α : ℝ≥0` and `0 < β < min γ η`. -/
def surfaceKernelOpCLM {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ η C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C (frontier Ω) k)
    (α : ℝ≥0) {β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβlt : (β : ℝ) < min γ η) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace β (frontier Ω) ℝ :=
  let hK₀ := (norm_surfaceKernelIntegral_le hn hΩ hk.toIsWeaklySingularKernel).choose_spec
  let K₀ := (norm_surfaceKernelIntegral_le hn hΩ hk.toIsWeaklySingularKernel).choose
  let hK₁ := (holder_surfaceKernelIntegral_le hn hΩ hk hβ0 hβlt).choose_spec
  let K₁ := (holder_surfaceKernelIntegral_le hn hΩ hk hβ0 hβlt).choose
  let toHolder (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) : TauCeti.HolderSpace β (frontier Ω) ℝ :=
    let f : frontier Ω → ℝ := fun x ↦ surfaceKernelIntegral Ω k (fun z ↦ μ z) x.1
    have hf_hol : HolderWith (K₁ * ‖μ‖).toNNReal β f :=
      holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ by
        rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hK₁.1 (norm_nonneg μ))]
        exact hK₁.2 μ x₁.2 x₂.2)
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.mkOfBound ⟨f, hf_hol.continuous hβ0⟩ (2 * (K₀ * ‖μ‖)) fun x y ↦ by
        rw [Real.dist_eq]; calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
          _ ≤ K₀ * ‖μ‖ + K₀ * ‖μ‖ := add_le_add (hK₀.2 μ x.2) (hK₀.2 μ y.2)
          _ = 2 * (K₀ * ‖μ‖) := by ring) hf_hol.memHolder
  have hto_apply : ∀ μ x, toHolder μ x = surfaceKernelIntegral Ω k (fun z ↦ μ z) x.1 := fun μ x ↦
    TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  LinearMap.mkContinuous
    { toFun := toHolder
      map_add' := fun μ₁ μ₂ ↦ by
        apply TauCeti.HolderSpace.ext; intro x
        rw [TauCeti.HolderSpace.add_apply, hto_apply, hto_apply, hto_apply,
          surfaceKernelIntegral_def, surfaceKernelIntegral_def, surfaceKernelIntegral_def,
          show HolderPotential.extFrontierFun Ω (fun z ↦ (μ₁ + μ₂) z) =
            HolderPotential.extFrontierFun Ω (fun z ↦ μ₁ z) +
              HolderPotential.extFrontierFun Ω (fun z ↦ μ₂ z) from by
            ext z; by_cases hz : z ∈ frontier Ω <;> simp [HolderPotential.extFrontierFun_of_mem,
              HolderPotential.extFrontierFun_of_notMem, hz, TauCeti.HolderSpace.add_apply],
          ← integral_add (integrable_kernel_mul_extFrontierFun hn hΩ
              hk.toIsWeaklySingularKernel μ₁ x.2)
            (integrable_kernel_mul_extFrontierFun hn hΩ hk.toIsWeaklySingularKernel μ₂ x.2)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [Pi.add_apply]; ring)
      map_smul' := fun c μ ↦ by
        apply TauCeti.HolderSpace.ext; intro x
        rw [RingHom.id_apply, TauCeti.HolderSpace.smul_apply, hto_apply, hto_apply, smul_eq_mul,
          show (fun z ↦ (c • μ) z) = c • (fun z ↦ μ z) from by
            ext z; simp [TauCeti.HolderSpace.smul_apply], surfaceKernelIntegral_smul] }
    (K₀ + K₁) (fun μ ↦ by
      change ‖toHolder μ‖ ≤ (K₀ + K₁) * ‖μ‖; rw [TauCeti.HolderSpace.norm_def]
      have hsup : ‖(toHolder μ).toBoundedContinuousFunction‖ ≤ K₀ * ‖μ‖ :=
        (BoundedContinuousFunction.norm_le (mul_nonneg hK₀.1 (norm_nonneg μ))).mpr fun x ↦ by
          rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
          change |toHolder μ x| ≤ K₀ * ‖μ‖; rw [hto_apply]; exact hK₀.2 μ x.2
      have hhol : HolderWith (K₁ * ‖μ‖).toNNReal β ⇑(toHolder μ).toBoundedContinuousFunction :=
        holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ by
          rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
            TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
          change dist (toHolder μ x₁) (toHolder μ x₂) ≤ _
          rw [hto_apply, hto_apply, Real.dist_eq,
            Real.coe_toNNReal _ (mul_nonneg hK₁.1 (norm_nonneg μ))]
          exact hK₁.2 μ x₁.2 x₂.2)
      have hnn : (nnHolderNorm β ⇑(toHolder μ).toBoundedContinuousFunction : ℝ) ≤ K₁ * ‖μ‖ := by
        have h2 : ((nnHolderNorm β ⇑(toHolder μ).toBoundedContinuousFunction : ℝ≥0) : ℝ) ≤
            (((K₁ * ‖μ‖).toNNReal : ℝ≥0) : ℝ) :=
          ENNReal.toNNReal_mono ENNReal.coe_ne_top hhol.eHolderNorm_le
        rwa [Real.coe_toNNReal _ (mul_nonneg hK₁.1 (norm_nonneg μ))] at h2
      linarith)

@[simp]
theorem surfaceKernelOpCLM_apply {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ η C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C (frontier Ω) k)
    {α β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβlt : (β : ℝ) < min γ η)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (x : frontier Ω) :
    surfaceKernelOpCLM hn hΩ hk α hβ0 hβlt μ x =
      surfaceKernelIntegral Ω k (fun z ↦ μ z) x.1 :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- For `0 < α < min γ η`, the weakly singular surface operator `surfaceKernelOpCLM` is a compact
operator on `TauCeti.HolderSpace α (frontier Ω) ℝ`, obtained by factoring through a higher Hölder
exponent `β ∈ (α, min γ η)` and applying `TauCeti.HolderSpace.isCompactOperator_inclusionL`. -/
theorem isCompactOperator_surfaceKernelOpCLM {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {γ η C : ℝ} {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : IsHolderWeaklySingularKernel n γ η C (frontier Ω) k)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hαlt : (α : ℝ) < min γ η) :
    IsCompactOperator ⇑(surfaceKernelOpCLM hn hΩ hk α hα0 hαlt) := by
  have : CompactSpace (frontier Ω) :=
    isCompact_iff_compactSpace.mp (isCompact_frontier_of_isBoundedLipschitzDomain hΩ)
  have hmin_pos : 0 < min γ η := lt_trans hα0 hαlt
  let β : ℝ≥0 := ⟨((α : ℝ) + min γ η) / 2, by positivity⟩
  have hαβ : α < β := by change (α : ℝ) < ((α : ℝ) + min γ η) / 2; linarith
  have hβ0 : 0 < (β : ℝ) := lt_trans hα0 hαβ
  have hβlt : (β : ℝ) < min γ η := by change ((α : ℝ) + min γ η) / 2 < min γ η; linarith
  let Tβ := surfaceKernelOpCLM hn hΩ hk α hβ0 hβlt
  let inc := TauCeti.HolderSpace.inclusionL (X := frontier Ω) (Y := ℝ) hαβ.le
  have hcomp_op : IsCompactOperator ⇑(inc.comp Tβ) :=
    (TauCeti.HolderSpace.isCompactOperator_inclusionL (X := frontier Ω) (Y := ℝ) hαβ).comp_clm Tβ
  rwa [show surfaceKernelOpCLM hn hΩ hk α hα0 hαlt = inc.comp Tβ from by
    ext μ x; simp [inc, Tβ, TauCeti.HolderSpace.inclusionL_apply]]

end WeaklySingularOperators

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
