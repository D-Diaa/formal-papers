/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DualityInterop.FenchelSubdiffBridge
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.BregmanResolvent
public import PaperLib.Optimization.NaturalGradient.FenchelMirror
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Moreau–Yosida, Proximal Resolvent, and Bregman Divergence Bridges

Cross-stack interoperability theorems unifying TauCeti's Moreau–Yosida regularization, PaperLib's
Hilbert Moreau decomposition and monotone-operator resolvents, Bregman resolvents, and
differentiable Bregman divergences with Fenchel–Young gaps and Legendre dual symmetry.

## Main declarations

* **Moreau–Yosida and proximal bridges**:
  `Optimization.MoreauBregmanInterop.moreauEnvelope_eq_tauCeti_moreauYosida`,
  `Optimization.MoreauBregmanInterop.moreauEnvelope_eq_toReal_moreauYosida`,
  `Optimization.MoreauBregmanInterop.moreauYosida_eq_attained_proximalMap`,
  `Optimization.MoreauBregmanInterop.proximalMap_eq_variational_proximalOp`.
* **Proximal-resolvent and Moreau decomposition bridges**:
  `Optimization.MoreauBregmanInterop.prox_eq_subdiffResolvent`,
  `Optimization.MoreauBregmanInterop.setResolvent_subdiff_eq_moreauYosidaResolvent`,
  `Optimization.MoreauBregmanInterop.moreau_conjugate_decomposition_bridge`,
  `Optimization.MoreauBregmanInterop.resolvent_subdiff_conjugate_decomposition`,
  `Optimization.MoreauBregmanInterop.moreau_conjugate_decomposition_one`.
* **Bregman divergence, Fenchel–Young gap, and Legendre dual symmetry**:
  `Optimization.MoreauBregmanInterop.bregmanDiv_eq_fenchelYoungGap`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_innerSL_eq_tauCeti_fenchelYoungGap`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_innerSL_eq_bregmanDivergence`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_innerSL_eq_erealBregmanDiv`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_dual_swap`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_dual_swap_of_strongConvexOn`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_dual_swap_of_strictConvexOn`.
* **Euclidean specialization and Bregman resolvent recovery**:
  `Optimization.MoreauBregmanInterop.bregmanDiv_euclidean_half_norm_sq`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_euclidean_norm_sq_div_two`,
  `Optimization.MoreauBregmanInterop.bregmanResolventReal_half_norm_sq_eq_resolvent`,
  `Optimization.MoreauBregmanInterop.bregmanResolventReal_half_norm_sq_eq_prox`,
  `Optimization.MoreauBregmanInterop.bregmanResolvent_half_norm_sq_eq_prox`.
* **Strong-convexity and smoothness quadratic sandwich**:
  `Optimization.MoreauBregmanInterop.bregmanDiv_lower_of_strongConvexOn`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_upper_of_hasLipschitzGrad`,
  `Optimization.MoreauBregmanInterop.bregmanDiv_sandwich_of_strongConvexOn_hasLipschitzGrad`.
* **Non-vacuity witness**:
  `Optimization.MoreauBregmanInterop.moreau_bregman_quadratic_witness`.
-/

public section

noncomputable section

open Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization.MoreauBregmanInterop

/-! ### Moreau–Yosida Envelope and Proximal Operator Bridges -/

section MoreauProxBridges

/-- On a real Hilbert space `H`, for a proper, epigraph-convex, lower-semicontinuous functional
`φ : H → EReal` and `0 < τ`, coercing the real Moreau envelope `TauCeti.moreauEnvelope φ τ x`
recovers `TauCeti.moreauYosida φ τ x`. -/
theorem moreauEnvelope_eq_tauCeti_moreauYosida {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    ((TauCeti.moreauEnvelope φ τ x : ℝ) : EReal) = TauCeti.moreauYosida φ τ x :=
  TauCeti.coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc hτ x

/-- Unconditional real-part identity connecting `TauCeti.moreauEnvelope` with
`TauCeti.moreauYosida`. -/
theorem moreauEnvelope_eq_toReal_moreauYosida {H : Type*} [NormedAddCommGroup H]
    (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    TauCeti.moreauEnvelope φ τ x = (TauCeti.moreauYosida φ τ x).toReal :=
  TauCeti.moreauEnvelope_def φ τ x

/-- Exact attainment of `TauCeti.moreauYosida φ τ x` at `TauCeti.proximalMap φ τ x` on any real
Hilbert space `H`. -/
theorem moreauYosida_eq_attained_proximalMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.moreauYosida φ τ x =
      φ (TauCeti.proximalMap φ τ x) +
        ((‖x - TauCeti.proximalMap φ τ x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hτ x
  have heq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.mp hmem).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm] at heq
  exact heq.symm

/-- Agreement between `TauCeti.proximalMap` (from `MoreauDecomposition`) and
`VariationalAnalysis.proximalOp` (from `ProximalCalculus`) on any real Hilbert space `H`. -/
theorem proximalMap_eq_variational_proximalOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap φ τ x = VariationalAnalysis.proximalOp φ τ x :=
  (VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
    (TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hφ hconv hlsc hτ x)).symm

end MoreauProxBridges

/-! ### Subdifferential Resolvent and Moreau Decomposition Bridges -/

section ResolventMoreauBridges

/-- **Proximal-resolvent identification**: on a real Hilbert space `H`, for a proper,
epigraph-convex, lower-semicontinuous functional `φ : H → EReal` and `0 < τ`, the proximal map
`TauCeti.proximalMap φ τ x` equals the monotone-operator resolvent
`MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) τ x`. -/
theorem prox_eq_subdiffResolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap φ τ x =
      MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ) x := by
  have hmax := ConvexDualityInterop.subdifferential_isMaximalMonotone_bridge hφ hconv hlsc
  exact (hmax.eq_resolvent_iff_mem (NNReal.coe_pos.mpr hτ)).mpr
    (TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x)

/-- Set-valued resolvent agreement: `MonotoneOperator.setResolvent (∂φ) τ x` coincides with
`TauCeti.moreauYosidaResolvent φ τ x`. -/
theorem setResolvent_subdiff_eq_moreauYosidaResolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    MonotoneOperator.setResolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ) x =
      TauCeti.moreauYosidaResolvent φ τ x := by
  have hmax := ConvexDualityInterop.subdifferential_isMaximalMonotone_bridge hφ hconv hlsc
  rw [hmax.setResolvent_eq_singleton_resolvent (NNReal.coe_pos.mpr hτ) x,
    ← prox_eq_subdiffResolvent hφ hconv hlsc hτ x,
    TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hφ hconv hlsc hτ x]

/-- **Moreau primal–dual decomposition bridge**: for a proper, epigraph-convex,
lower-semicontinuous functional `φ : H → EReal` on a real Hilbert space `H` and `0 < τ`, both
the proximal decomposition `x = prox_{τ φ}(x) + τ • prox_{τ⁻¹ φ*}(τ⁻¹ • x)` and the envelope
identity `e_τ φ(x) + e_{τ⁻¹} φ*(τ⁻¹ • x) = ‖x‖ ^ 2 / (2 * τ)` hold. -/
theorem moreau_conjugate_decomposition_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    x = TauCeti.proximalMap φ τ x +
          (τ : ℝ) • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹
            ((τ : ℝ)⁻¹ • x) ∧
      TauCeti.moreauEnvelope φ τ x +
          TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹
            ((τ : ℝ)⁻¹ • x) =
        ‖x‖ ^ 2 / (2 * (τ : ℝ)) :=
  ⟨TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc hτ x,
   TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate hφ hconv hlsc hτ x⟩

/-- **Resolvent form of Moreau's decomposition**:
`x = J_{τ ∂φ}(x) + τ • J_{τ⁻¹ ∂φ*}(τ⁻¹ • x)` for any proper, epigraph-convex,
lower-semicontinuous `φ : H → EReal` on a real Hilbert space `H` and `0 < τ`. -/
theorem resolvent_subdiff_conjugate_decomposition {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    x = MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ) x +
          (τ : ℝ) • MonotoneOperator.resolvent
            (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) φ))
            (τ : ℝ)⁻¹ ((τ : ℝ)⁻¹ • x) := by
  have hφStar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hφ hconv hlsc
  have hφStar_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) φ
  have hφStar_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ
  have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  rw [← prox_eq_subdiffResolvent hφ hconv hlsc hτ x,
    show (τ : ℝ)⁻¹ = ((τ⁻¹ : ℝ≥0) : ℝ) by rw [NNReal.coe_inv],
    ← prox_eq_subdiffResolvent hφStar_prop hφStar_conv hφStar_lsc hτinv]
  exact TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφ hconv hlsc hτ x

/-- Unit-step (`τ = 1`) specialization of Moreau's primal–dual proximal and envelope
decomposition. -/
theorem moreau_conjugate_decomposition_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (x : H) :
    TauCeti.proximalMap φ 1 x +
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) φ) 1 x = x ∧
      TauCeti.moreauEnvelope φ 1 x +
        TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ H) φ) 1 x = ‖x‖ ^ 2 / 2 :=
  ⟨TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one hφ hconv hlsc x,
   TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate_one hφ hconv hlsc x⟩

end ResolventMoreauBridges

/-! ### Bregman Divergence, Fenchel–Young Gap, and Legendre Dual Symmetry -/

section BregmanFenchelBridges

private lemma flip_innerSL_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y : H) :
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip y = innerSL ℝ y := by
  ext v
  exact real_inner_comm y v

/-- **Bregman divergence as Fenchel–Young gap (bilinear form)**: for any continuous bilinear
pairing `B : X →L[ℝ] Y →L[ℝ] ℝ`, globally convex `Φ : X → ℝ`, and `y : X` with
`HasFDerivAt Φ (B.flip (gradPhi y)) y`, the Bregman divergence `D_Φ(x, y)` equals the
Fenchel–Young gap `Φ x + Φ*(gradPhi y) - B x (gradPhi y)`. -/
theorem bregmanDiv_eq_fenchelYoungGap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    {gradPhi : X → Y} (hconv : ConvexOn ℝ Set.univ Φ) {y : X}
    (hy : HasFDerivAt Φ (B.flip (gradPhi y)) y) (x : X) :
    Optimization.bregmanDiv B Φ gradPhi x y =
      Φ x + Optimization.realBilinFenchelConjugate B Φ (gradPhi y) - B x (gradPhi y) := by
  rw [Optimization.bregmanDiv_def,
    Optimization.realBilinFenchelConjugate_eq_of_hasFDerivAt hconv hy, map_sub, sub_apply]
  ring

/-- **Hilbert-space Bregman divergence as TauCeti Fenchel–Young gap**: for globally convex
`φ : H → ℝ` with gradient `g y` at `y`,
`Optimization.bregmanDiv (innerSL ℝ) φ g x y = φ x + (φ*(g y)).toReal - ⟪x, g y⟫`. -/
theorem bregmanDiv_innerSL_eq_tauCeti_fenchelYoungGap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {g : H → H} (hconv : ConvexOn ℝ Set.univ φ) {y : H}
    (hy : HasFDerivAt φ (innerSL ℝ (g y)) y) (x : H) :
    Optimization.bregmanDiv (innerSL ℝ) φ g x y =
      φ x + (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (φ z : EReal)) (g y)).toReal -
        ⟪x, g y⟫ := by
  have hy' : HasFDerivAt φ ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip (g y)) y := by
    rwa [flip_innerSL_eq]
  rw [bregmanDiv_eq_fenchelYoungGap hconv hy' x, Optimization.realBilinFenchelConjugate_def,
    ConvexDualityInterop.fenchelConjugate_eq_tauCeti_bridge]
  rfl

/-- Agreement between `Optimization.bregmanDiv (innerSL ℝ)` and `bregmanDivergence` when
`HasFDerivAt φ (innerSL ℝ (g y)) y`. -/
theorem bregmanDiv_innerSL_eq_bregmanDivergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {g : H → H} {y : H}
    (hy : HasFDerivAt φ (innerSL ℝ (g y)) y) (x : H) :
    Optimization.bregmanDiv (innerSL ℝ) φ g x y = bregmanDivergence φ x y := by
  rw [Optimization.bregmanDiv_def, hy.bregmanDivergence_eq]
  congr 1
  exact real_inner_comm (g y) (x - y)

/-- Agreement between `Optimization.bregmanDiv (innerSL ℝ)` and
`PaperLib.Optimization.erealBregmanDiv` for a real-valued potential `φ : H → ℝ` with
`HasFDerivAt φ (innerSL ℝ (g y)) y`. -/
theorem bregmanDiv_innerSL_eq_erealBregmanDiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {g : H → H} {y : H}
    (hy : HasFDerivAt φ (innerSL ℝ (g y)) y) (x : H) :
    Optimization.bregmanDiv (innerSL ℝ) φ g x y =
      PaperLib.Optimization.erealBregmanDiv (fun z ↦ (φ z : EReal)) x y := by
  rw [PaperLib.Optimization.erealBregmanDiv_def]
  simpa only [EReal.toReal_coe] using bregmanDiv_innerSL_eq_bregmanDivergence hy x

/-- **Legendre dual symmetry of Bregman divergences (bilinear form)**: if `Φ : X → ℝ` is globally
convex with dual gradients `gradPhi x`, `gradPhi y` at `x, y` and `gradPhiStar (gradPhi x) = x`,
then `D_Φ(x, y) = D_{Φ*}(gradPhi y, gradPhi x)`. -/
theorem bregmanDiv_dual_swap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    {gradPhi : X → Y} {gradPhiStar : Y → X} (hconv : ConvexOn ℝ Set.univ Φ) {x y : X}
    (hx : HasFDerivAt Φ (B.flip (gradPhi x)) x) (hy : HasFDerivAt Φ (B.flip (gradPhi y)) y)
    (hinv : gradPhiStar (gradPhi x) = x) :
    Optimization.bregmanDiv B Φ gradPhi x y =
      Optimization.bregmanDiv B.flip (Optimization.realBilinFenchelConjugate B Φ) gradPhiStar
        (gradPhi y) (gradPhi x) := by
  rw [Optimization.bregmanDiv_def, Optimization.bregmanDiv_def,
    Optimization.realBilinFenchelConjugate_eq_of_hasFDerivAt hconv hx,
    Optimization.realBilinFenchelConjugate_eq_of_hasFDerivAt hconv hy, hinv]
  simp only [ContinuousLinearMap.flip_apply, map_sub, sub_apply]
  ring

/-- **Legendre dual symmetry on arbitrary Hilbert spaces for strongly convex smooth potentials**:
if `φ : H → ℝ` is `μ`-strongly convex (`0 < μ`) and globally Fréchet differentiable on a real
Hilbert space `H`, then `D_φ(x, y) = D_{φ*}(∇φ(y), ∇φ(x))` without any finite-dimensionality
assumption. -/
theorem bregmanDiv_dual_swap_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ φ) (hdiff : Differentiable ℝ φ) (x y : H) :
    let φStar : H → ℝ :=
      fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (φ w : EReal)) z).toReal
    Optimization.bregmanDiv (innerSL ℝ) φ (gradient φ) x y =
      Optimization.bregmanDiv (innerSL ℝ) φStar (gradient φStar) (gradient φ y) (gradient φ x) := by
  intro φStar
  have hconv : ConvexOn ℝ Set.univ φ := hstrong.convexOn (fun r ↦ by positivity)
  have hlsc : LowerSemicontinuous φ := hdiff.continuous.lowerSemicontinuous
  have hconj := ConvexDualityInterop.hasLipschitzGrad_conjugate_of_strongConvexOn hμ hstrong hlsc
  have hfin := hconj.1
  have hLipStar := hconj.2
  have hconvStar : ConvexOn ℝ Set.univ φStar := by
    have hdom : {z : H | TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (φ w : EReal)) z ≠ ⊤} =
        Set.univ := Set.eq_univ_iff_forall.mpr hfin
    simpa [hdom, φStar] using TauCeti.convexOn_toReal_fenchelConjugate_coe φ
  have hφStar_coe : (fun z ↦ (φStar z : EReal)) =
      TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (φ w : EReal)) := by
    ext z
    exact TauCeti.coe_toReal_fenchelConjugate_coe (hfin z)
  have hx_fderiv : HasFDerivAt φ (innerSL ℝ (gradient φ x)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt)
  have hy_fderiv : HasFDerivAt φ (innerSL ℝ (gradient φ y)) y :=
    (hasGradientAt_iff_hasFDerivAt.mp (hdiff y).hasGradientAt)
  have hsub_x : gradient φ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (φ w : EReal)) x :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconv hx_fderiv).mpr rfl
  have hsub_star :
      x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φStar z : EReal)) (gradient φ x) := by
    rw [hφStar_coe]
    have h := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hsub_x
    have hflip : (innerₗ H).flip = innerₗ H := by ext u v; simp [innerₗ_apply_apply]
    rwa [hflip] at h
  have hinv : gradient φStar (gradient φ x) = x :=
    ((TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconvStar
      (hLipStar.hasFDerivAt (gradient φ x))).mp hsub_star).symm
  have hx' : HasFDerivAt φ ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip (gradient φ x)) x := by
    rwa [flip_innerSL_eq]
  have hy' : HasFDerivAt φ ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip (gradient φ y)) y := by
    rwa [flip_innerSL_eq]
  have hswap := bregmanDiv_dual_swap hconv hx' hy' hinv
  have hφStar_eq : Optimization.realBilinFenchelConjugate (innerSL ℝ) φ = φStar := by
    ext z
    rw [Optimization.realBilinFenchelConjugate_def,
      ConvexDualityInterop.fenchelConjugate_eq_tauCeti_bridge]
  have hflipSL : (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip = innerSL ℝ := by
    ext u v
    exact real_inner_comm u v
  simpa [hφStar_eq, hflipSL] using hswap

/-- **Legendre dual symmetry for finite-dimensional strictly convex differentiable potentials**:
combining `LegendreDuality` with `bregmanDiv_dual_swap`, any globally strictly convex,
differentiable potential `φ : V → ℝ` on a finite-dimensional real inner product space satisfies
`D_φ(x, y) = D_{φ*}(∇φ(y), ∇φ(x))`. -/
theorem bregmanDiv_dual_swap_of_strictConvexOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {φ : V → ℝ}
    (hf : StrictConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) (x y : V) :
    let φStar : V → ℝ :=
      fun z ↦ (TauCeti.fenchelConjugate (innerₗ V) (fun w ↦ (φ w : EReal)) z).toReal
    Optimization.bregmanDiv (innerSL ℝ) φ (gradient φ) x y =
      Optimization.bregmanDiv (innerSL ℝ) φStar (gradient φStar) (gradient φ y) (gradient φ x) := by
  intro φStar
  have hx' : HasFDerivAt φ ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).flip (gradient φ x)) x := by
    rw [flip_innerSL_eq]
    exact hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt
  have hy' : HasFDerivAt φ ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).flip (gradient φ y)) y := by
    rw [flip_innerSL_eq]
    exact hasGradientAt_iff_hasFDerivAt.mp (hdiff y).hasGradientAt
  have hinv : gradient φStar (gradient φ x) = x :=
    hf.gradient_fenchelConjugate_gradient hdiff x
  have hswap := bregmanDiv_dual_swap hf.convexOn hx' hy' hinv
  have hφStar_eq : Optimization.realBilinFenchelConjugate (innerSL ℝ) φ = φStar := by
    ext z
    rw [Optimization.realBilinFenchelConjugate_def,
      ConvexDualityInterop.fenchelConjugate_eq_tauCeti_bridge]
  have hflipSL : (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).flip = innerSL ℝ := by
    ext u v
    exact real_inner_comm u v
  simpa [hφStar_eq, hflipSL] using hswap

end BregmanFenchelBridges

/-! ### Euclidean Specialization and Bregman Resolvent Recovery -/

section EuclideanBregmanBridges

private lemma gradient_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) :
    gradient (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have hd : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
    simpa [one_smul] using (TauCeti.hasLipschitzGrad_half_mul_norm_sq zero_le_one).hasFDerivAt x
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

/-- **Euclidean Bregman divergence identity**: for `φ(z) = (1 / 2) * ‖z‖ ^ 2` with `∇φ = id`,
`Optimization.bregmanDiv (innerSL ℝ) φ id x y = (1 / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDiv_euclidean_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    Optimization.bregmanDiv (innerSL ℝ) (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) id x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [Optimization.bregmanDiv_def, id_eq, innerSL_apply_apply, norm_sub_sq_real, inner_sub_left,
    real_inner_self_eq_norm_sq]
  ring

/-- Division form of `bregmanDiv_euclidean_half_norm_sq` for `φ(z) = ‖z‖ ^ 2 / 2`. -/
theorem bregmanDiv_euclidean_norm_sq_div_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    Optimization.bregmanDiv (innerSL ℝ) (fun z : H ↦ ‖z‖ ^ 2 / 2) id x y = ‖x - y‖ ^ 2 / 2 := by
  have h := bregmanDiv_euclidean_half_norm_sq x y
  have hfun : (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun z : H ↦ ‖z‖ ^ 2 / 2 := by
    ext z; ring
  rw [hfun] at h
  linarith

/-- **Euclidean specialization of `bregmanResolventReal`**: for any maximally monotone operator
`M : H → Set H` on a real Hilbert space `H` and `0 < γ`, the real Bregman resolvent of `γ • M`
with Euclidean kernel `h(z) = (1 / 2) * ‖z‖ ^ 2` coincides with `MonotoneOperator.resolvent M γ`. -/
theorem bregmanResolventReal_half_norm_sq_eq_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : H → Set H}
    (hM : MonotoneOperator.IsMaximalMonotone M) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    MonotoneOperator.bregmanResolventReal (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (MonotoneOperator.opSmul γ M) x =
      MonotoneOperator.resolvent M γ x := by
  have hmem_iff : ∀ y : H,
      y ∈ MonotoneOperator.setBregmanResolventReal (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
          (MonotoneOperator.opSmul γ M) x ↔
        y = MonotoneOperator.resolvent M γ x := by
    intro y
    rw [MonotoneOperator.mem_setBregmanResolventReal_iff, gradient_half_norm_sq x,
      gradient_half_norm_sq y, MonotoneOperator.mem_opSmul_iff, hM.eq_resolvent_iff hγ]
    constructor
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, by rw [heq]; abel⟩
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, by rw [← heq]; abel⟩
  have hex : ∃ y : H,
      y ∈ MonotoneOperator.setBregmanResolventReal (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (MonotoneOperator.opSmul γ M) x :=
    ⟨MonotoneOperator.resolvent M γ x, (hmem_iff _).mpr rfl⟩
  exact (hmem_iff _).mp (MonotoneOperator.bregmanResolventReal_spec_of_exists hex)

/-- **Recovering classical `prox` from `bregmanResolventReal`**: for any proper, epigraph-convex,
lower-semicontinuous functional `φ : H → EReal` on a real Hilbert space `H` and `0 < τ`, the
Euclidean Bregman resolvent of `τ • ∂φ` equals `TauCeti.proximalMap φ τ`. -/
theorem bregmanResolventReal_half_norm_sq_eq_prox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    MonotoneOperator.bregmanResolventReal (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (MonotoneOperator.opSmul (τ : ℝ) (TauCeti.subdifferential (innerₗ H) φ)) x =
      TauCeti.proximalMap φ τ x := by
  rw [bregmanResolventReal_half_norm_sq_eq_resolvent
    (ConvexDualityInterop.subdifferential_isMaximalMonotone_bridge hφ hconv hlsc)
    (NNReal.coe_pos.mpr hτ) x,
    ← prox_eq_subdiffResolvent hφ hconv hlsc hτ x]

/-- **Recovering classical `prox` from extended-real `bregmanResolvent`**: for any proper,
epigraph-convex, lower-semicontinuous functional `φ : H → EReal` on a real Hilbert space `H` and
`0 < τ`, the extended-real Bregman resolvent of `τ • ∂φ` with Euclidean kernel
`z ↦ ((1 / 2) * ‖z‖ ^ 2 : EReal)` equals `TauCeti.proximalMap φ τ`. -/
theorem bregmanResolvent_half_norm_sq_eq_prox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    MonotoneOperator.bregmanResolvent (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
        (MonotoneOperator.opSmul (τ : ℝ) (TauCeti.subdifferential (innerₗ H) φ)) x =
      TauCeti.proximalMap φ τ x := by
  have hdom : {z : H | (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊤} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ EReal.coe_ne_top _
  have hmax := ConvexDualityInterop.subdifferential_isMaximalMonotone_bridge hφ hconv hlsc
  have hmem_iff : ∀ y : H,
      y ∈ MonotoneOperator.setBregmanResolvent
          (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
          (MonotoneOperator.opSmul (τ : ℝ) (TauCeti.subdifferential (innerₗ H) φ)) x ↔
        y = TauCeti.proximalMap φ τ x := by
    intro y
    rw [MonotoneOperator.mem_setBregmanResolvent_iff, hdom, interior_univ]
    simp only [mem_univ, true_and, EReal.toReal_coe]
    rw [gradient_half_norm_sq x, gradient_half_norm_sq y, MonotoneOperator.mem_opSmul_iff,
      prox_eq_subdiffResolvent hφ hconv hlsc hτ x, hmax.eq_resolvent_iff (NNReal.coe_pos.mpr hτ)]
    constructor
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, by rw [heq]; abel⟩
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, by rw [← heq]; abel⟩
  have hex : ∃ y : H,
      y ∈ MonotoneOperator.setBregmanResolvent
        (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
        (MonotoneOperator.opSmul (τ : ℝ) (TauCeti.subdifferential (innerₗ H) φ)) x :=
    ⟨TauCeti.proximalMap φ τ x, (hmem_iff _).mpr rfl⟩
  exact (hmem_iff _).mp (MonotoneOperator.bregmanResolvent_spec_of_exists hex)

end EuclideanBregmanBridges

/-! ### Strong-Convexity and Smoothness Bregman Sandwich -/

section BregmanSandwich

/-- Quadratic lower bound `(μ / 2) * ‖x - y‖ ^ 2 ≤ D_φ(x, y)` for a `μ`-strongly convex
differentiable function `φ : H → ℝ`. -/
theorem bregmanDiv_lower_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {φ : H → ℝ} {g : H → H}
    (hstrong : StrongConvexOn Set.univ μ φ) {y : H} (hy : HasFDerivAt φ (innerSL ℝ (g y)) y)
    (x : H) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ Optimization.bregmanDiv (innerSL ℝ) φ g x y := by
  have hlb := hstrong.add_inner_add_half_le_of_hasFDerivAt hy x
  rw [Optimization.bregmanDiv_def, innerSL_apply_apply, real_inner_comm]
  linarith

/-- Quadratic upper bound `D_φ(x, y) ≤ (L / 2) * ‖x - y‖ ^ 2` for an `L`-smooth function
`φ : H → ℝ` (`HasLipschitzGrad L φ g`). -/
theorem bregmanDiv_upper_of_hasLipschitzGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {φ : H → ℝ} {g : H → H}
    (hLip : TauCeti.HasLipschitzGrad L φ g) (x y : H) :
    Optimization.bregmanDiv (innerSL ℝ) φ g x y ≤ (L / 2) * ‖x - y‖ ^ 2 := by
  have hub := hLip.apply_le_add_inner_add_div_norm_sq y x
  rw [Optimization.bregmanDiv_def, innerSL_apply_apply, real_inner_comm]
  linarith

/-- **Strong-convexity and smoothness Bregman sandwich**: for a `μ`-strongly convex, `L`-smooth
function `φ : H → ℝ` on a real inner product space `H`,
`(μ / 2) * ‖x - y‖ ^ 2 ≤ D_φ(x, y) ≤ (L / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDiv_sandwich_of_strongConvexOn_hasLipschitzGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ L : ℝ} {φ : H → ℝ} {g : H → H}
    (hstrong : StrongConvexOn Set.univ μ φ) (hLip : TauCeti.HasLipschitzGrad L φ g) (x y : H) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ Optimization.bregmanDiv (innerSL ℝ) φ g x y ∧
      Optimization.bregmanDiv (innerSL ℝ) φ g x y ≤ (L / 2) * ‖x - y‖ ^ 2 :=
  ⟨bregmanDiv_lower_of_strongConvexOn hstrong (hLip.hasFDerivAt y) x,
   bregmanDiv_upper_of_hasLipschitzGrad hLip x y⟩

end BregmanSandwich

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- **Non-vacuity witness**: on any real Hilbert space `H` and for any `0 < τ`, the Euclidean
quadratic energy `φ(z) = (1 / 2) * ‖z‖ ^ 2` explicitly satisfies the Moreau envelope, proximal
resolvent, Euclidean Bregman resolvent, dual-symmetry, and quadratic sandwich bridges
simultaneously. -/
theorem moreau_bregman_quadratic_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x y : H) :
    let φ : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let φE : H → EReal := fun z ↦ (φ z : EReal)
    MonotoneOperator.bregmanResolventReal φ
        (MonotoneOperator.opSmul (τ : ℝ) (TauCeti.subdifferential (innerₗ H) φE)) x =
        (1 + (τ : ℝ))⁻¹ • x ∧
      MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φE) (τ : ℝ) x =
        (1 + (τ : ℝ))⁻¹ • x ∧
      Optimization.bregmanDiv (innerSL ℝ) φ id x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ Optimization.bregmanDiv (innerSL ℝ) φ id x y ∧
        Optimization.bregmanDiv (innerSL ℝ) φ id x y ≤ (1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by
  intro φ φE
  have hfun : φE = fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext z
    simp only [φE, φ]
    congr 1
    ring
  have hprop : TauCeti.IsProper φE := by
    rw [hfun]; exact TauCeti.isProper_half_norm_sq
  have hconv : Convex ℝ {p : H × ℝ | φE p.1 ≤ p.2} := by
    rw [hfun]; exact TauCeti.convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous φE := by
    rw [hfun]; exact TauCeti.lowerSemicontinuous_half_norm_sq
  have hprox : TauCeti.proximalMap φE τ x = (1 + (τ : ℝ))⁻¹ • x := by
    rw [hfun]; exact TauCeti.proximalMap_half_norm_sq τ x
  refine ⟨?_, ?_, bregmanDiv_euclidean_half_norm_sq x y, ?_⟩
  · rw [bregmanResolventReal_half_norm_sq_eq_prox hprop hconv hlsc hτ x, hprox]
  · rw [← prox_eq_subdiffResolvent hprop hconv hlsc hτ x, hprox]
  · have hstrong : StrongConvexOn Set.univ (1 : ℝ) φ := by
      simpa [φ] using TauCeti.strongConvexOn_half_mul_norm_sq (E := H) 1
    have hLip : TauCeti.HasLipschitzGrad (1 : ℝ) φ id := by
      have h := TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H) zero_le_one
      simpa [φ, one_smul] using h
    exact bregmanDiv_sandwich_of_strongConvexOn_hasLipschitzGrad hstrong hLip x y

end Witnesses

end Optimization.MoreauBregmanInterop
