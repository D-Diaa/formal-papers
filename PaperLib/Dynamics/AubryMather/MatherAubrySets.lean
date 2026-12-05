/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.AubryMather.ClarkeSubdifferential
public import PaperLib.Dynamics.AubryMather.ManePotential
public import PaperLib.Dynamics.WeakKAM.Mather

import PaperLib.Dynamics.WeakKAM.CurveVelocity
import PaperLib.Dynamics.WeakKAM.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Tangent-Bundle Mañé, Aubry, and Mather Sets and Quotient Pseudometric

Develops the tangent-bundle Aubry set `Dynamics.aubrySet`, the tangent-bundle Mañé set
`Dynamics.maneSet`, Mather's symmetrized Peierls pseudometric `Dynamics.matherQuotientDist`, the
Aubry–Mather quotient equivalence relation `Dynamics.matherQuotientSet`, the full inclusion chain
`Dynamics.matherSet I H ⊆ Dynamics.aubrySet I H ⊆ Dynamics.maneSet I H`, and concrete
strict-inclusion and non-vacuity witnesses on the circle `S¹`.

## Main declarations

- `Dynamics.aubrySet`, `Dynamics.aubrySet_def`, `Dynamics.mem_aubrySet_iff`,
  `Dynamics.maneSet`, `Dynamics.maneSet_def`, `Dynamics.mem_maneSet_iff`: tangent-bundle Aubry and
  Mañé sets.
- `Dynamics.matherQuotientDist`, `Dynamics.matherQuotientDist_def`,
  `Dynamics.matherQuotientDist_apply`, `Dynamics.matherQuotientDist_symm`,
  `Dynamics.matherQuotientSet`, `Dynamics.matherQuotientSet_def`,
  `Dynamics.mem_matherQuotientSet_iff`, `Dynamics.matherQuotientSet_symm`,
  `Dynamics.matherQuotientDist_nonneg`, `Dynamics.matherQuotientDist_triangle`,
  `Dynamics.matherQuotientDist_self_eq_zero_iff`,
  `Dynamics.mem_projectedAubrySet_of_matherQuotientDist_eq_zero`,
  `Dynamics.matherQuotientSet_refl`, `Dynamics.matherQuotientSet_trans`: Mather's symmetrized
  Peierls pseudometric and the quotient equivalence relation on `projectedAubrySet I H`.
- `Dynamics.isClosed_aubrySet`, `Dynamics.isCompact_aubrySet`,
  `Dynamics.matherMeasure_support_subset_aubrySet`, `Dynamics.matherSet_subset_aubrySet`,
  `Dynamics.aubrySet_subset_maneSet`, `Dynamics.matherAubry_inclusions`: compactness and the full
  Mather–Aubry–Mañé inclusion hierarchy.
- `Dynamics.aubry_mane_peierls_witness`: concrete non-vacuity and strict-inclusion witness on `S¹`.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

/-! ### Tangent-bundle Mañé, Aubry, and Mather sets and quotient pseudometric -/

section AubryManeMatherDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- The **Aubry set** $\widetilde{\mathcal{A}}(H) \subseteq TM$ consisting of tangent vectors
`z = (x, v)` over `projectedAubrySet I H` calibrated in Clarke's sense by every critical stationary
viscosity subsolution. -/
def aubrySet [IsManifold I 1 M] (H : CotangentBundle I M → ℝ) : Set (TangentBundle I M) :=
  {z : TangentBundle I M | z.1 ∈ projectedAubrySet I H ∧
    ∀ u : M → ℝ, IsStationaryHJSubsolution I H (criticalValue I H) u →
      clarkeDirectionalDeriv I u z = fenchelLagrangianBundle I H z + criticalValue I H}

lemma aubrySet_def [IsManifold I 1 M] (H : CotangentBundle I M → ℝ) :
    aubrySet I H = {z : TangentBundle I M | z.1 ∈ projectedAubrySet I H ∧
      ∀ u : M → ℝ, IsStationaryHJSubsolution I H (criticalValue I H) u →
        clarkeDirectionalDeriv I u z = fenchelLagrangianBundle I H z + criticalValue I H} := by
  rfl

/-- The **Mañé set** $\widetilde{\mathcal{N}}(H) \subseteq TM$ consisting of tangent vectors
`z = (x, v)` over `projectedManeSet I H` calibrated in Clarke's sense by some critical stationary
viscosity subsolution. -/
def maneSet [IsManifold I 1 M] (H : CotangentBundle I M → ℝ) : Set (TangentBundle I M) :=
  {z : TangentBundle I M | z.1 ∈ projectedManeSet I H ∧
    ∃ u : M → ℝ, IsStationaryHJSubsolution I H (criticalValue I H) u ∧
      clarkeDirectionalDeriv I u z = fenchelLagrangianBundle I H z + criticalValue I H}

lemma maneSet_def [IsManifold I 1 M] (H : CotangentBundle I M → ℝ) :
    maneSet I H = {z : TangentBundle I M | z.1 ∈ projectedManeSet I H ∧
      ∃ u : M → ℝ, IsStationaryHJSubsolution I H (criticalValue I H) u ∧
        clarkeDirectionalDeriv I u z = fenchelLagrangianBundle I H z + criticalValue I H} := by
  rfl

/-- Mather's symmetrized Peierls pseudometric $d_M(x, y) := h(x, y) + h(y, x)$ on `M`. -/
def matherQuotientDist (H : CotangentBundle I M → ℝ) (x y : M) : ℝ :=
  peierlsBarrier I H x y + peierlsBarrier I H y x

lemma matherQuotientDist_def (H : CotangentBundle I M → ℝ) :
    matherQuotientDist I H = fun x y ↦ peierlsBarrier I H x y + peierlsBarrier I H y x := by rfl

@[simp, grind =]
lemma matherQuotientDist_apply (H : CotangentBundle I M → ℝ) (x y : M) :
    matherQuotientDist I H x y = peierlsBarrier I H x y + peierlsBarrier I H y x := by rfl

/-- The **Aubry–Mather quotient equivalence relation** on `projectedAubrySet I H`: pairs
`(x, y)` in `projectedAubrySet I H` with `matherQuotientDist I H x y = 0`. -/
def matherQuotientSet (H : CotangentBundle I M → ℝ) : Set (M × M) :=
  {p : M × M | p.1 ∈ projectedAubrySet I H ∧ p.2 ∈ projectedAubrySet I H ∧
    matherQuotientDist I H p.1 p.2 = 0}

lemma matherQuotientSet_def (H : CotangentBundle I M → ℝ) :
    matherQuotientSet I H = {p : M × M | p.1 ∈ projectedAubrySet I H ∧
      p.2 ∈ projectedAubrySet I H ∧ matherQuotientDist I H p.1 p.2 = 0} := by rfl

variable {I}

@[simp, grind =]
lemma mem_aubrySet_iff [IsManifold I 1 M] {H : CotangentBundle I M → ℝ} {z : TangentBundle I M} :
    z ∈ aubrySet I H ↔ z.1 ∈ projectedAubrySet I H ∧
      ∀ u : M → ℝ, IsStationaryHJSubsolution I H (criticalValue I H) u →
        clarkeDirectionalDeriv I u z = fenchelLagrangianBundle I H z + criticalValue I H := Iff.rfl

@[simp, grind =]
lemma mem_maneSet_iff [IsManifold I 1 M] {H : CotangentBundle I M → ℝ} {z : TangentBundle I M} :
    z ∈ maneSet I H ↔ z.1 ∈ projectedManeSet I H ∧
      ∃ u : M → ℝ, IsStationaryHJSubsolution I H (criticalValue I H) u ∧
        clarkeDirectionalDeriv I u z = fenchelLagrangianBundle I H z + criticalValue I H := Iff.rfl

@[simp, grind =]
lemma mem_matherQuotientSet_iff {H : CotangentBundle I M → ℝ} {p : M × M} :
    p ∈ matherQuotientSet I H ↔ p.1 ∈ projectedAubrySet I H ∧ p.2 ∈ projectedAubrySet I H ∧
      matherQuotientDist I H p.1 p.2 = 0 := Iff.rfl

/-- Symmetry of Mather's symmetrized Peierls pseudometric `matherQuotientDist`. -/
theorem matherQuotientDist_symm (H : CotangentBundle I M → ℝ) (x y : M) :
    matherQuotientDist I H x y = matherQuotientDist I H y x := add_comm _ _

/-- Symmetry of `matherQuotientSet I H`. -/
theorem matherQuotientSet_symm {H : CotangentBundle I M → ℝ} {x y : M}
    (hxy : (x, y) ∈ matherQuotientSet I H) : (y, x) ∈ matherQuotientSet I H :=
  ⟨hxy.2.1, hxy.1, (matherQuotientDist_symm H x y).symm.trans hxy.2.2⟩

end AubryManeMatherDefs

section AubryManeMatherBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- `aubrySet I H` is closed in `TangentBundle I M`. -/
theorem isClosed_aubrySet {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsClosed (aubrySet I H) := by
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have heq : aubrySet I H = ((Bundle.TotalSpace.proj : TangentBundle I M → M) ⁻¹'
      projectedAubrySet I H) ∩ ⋂ u : {u : M → ℝ // IsStationaryHJSubsolution I H
        (criticalValue I H) u}, {z : TangentBundle I M |
          fenchelLagrangianBundle I H z + criticalValue I H ≤ clarkeDirectionalDeriv I u.1 z} := by
    ext z; simp only [mem_aubrySet_iff, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq,
      Subtype.forall]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun u hu ↦ (h u hu).ge⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun u hu ↦
      le_antisymm (clarkeDirectionalDeriv_le_fenchelLagrangian_add hH_cont hH_conv hH_sup hu z)
        (h u hu)⟩⟩
  rw [heq]
  refine ((isClosed_projectedAubrySet hH_cont hH_conv hH_sup).preimage
    (FiberBundle.continuous_proj E (TangentSpace I))).inter (isClosed_iInter fun u ↦ ?_)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z₀ hz₀
  let d₀ := clarkeDirectionalDeriv I u.1 z₀
  let L₀ := fenchelLagrangianBundle I H z₀ + criticalValue I H
  have hlt : d₀ < L₀ := not_le.mp hz₀; let α : ℝ := (d₀ + L₀) / 2
  have hU1 : {z : TangentBundle I M | clarkeDirectionalDeriv I u.1 z < α} ∈ 𝓝 z₀ :=
    ((upperSemicontinuous_clarkeDirectionalDeriv
      (lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup u.2)).isOpen_preimage
      α).mem_nhds (by change d₀ < (d₀ + L₀) / 2; linarith)
  have hU2 : {z : TangentBundle I M |
      α < fenchelLagrangianBundle I H z + criticalValue I H} ∈ 𝓝 z₀ :=
    (hL_cont.add continuous_const).continuousAt.tendsto.eventually
      (lt_mem_nhds (by change (d₀ + L₀) / 2 < L₀; linarith))
  filter_upwards [hU1, hU2] with z h1 h2; change ¬ (fenchelLagrangianBundle I H z +
    criticalValue I H ≤ clarkeDirectionalDeriv I u.1 z); linarith

/-- `aubrySet I H` is compact in `TangentBundle I M`. -/
theorem isCompact_aubrySet {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsCompact (aubrySet I H) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases isEmpty_or_nonempty M with hM | _
  · have : IsEmpty (TangentBundle I M) := ⟨fun z ↦ hM.false z.1⟩
    rw [eq_empty_of_isEmpty (aubrySet I H)]; exact isCompact_empty
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  set K : ℝ≥0 := (coercivityBound I H (criticalValue I H)).toNNReal
  obtain ⟨C, hC⟩ := hL_sup.exists_bound hL_cont ((K : ℝ) + 1)
  refine (isCompact_tangentBundle_norm_le (I := I) (M := M)
    (C - criticalValue I H)).of_isClosed_subset
    (isClosed_aubrySet hH_cont hH_conv hH_sup) fun z hz ↦ ?_
  have hD := (mem_aubrySet_iff.mp hz).2 u hu.1
  have hD_le := (le_abs_self _).trans (clarkeDirectionalDeriv_le_mul_norm
    (lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup hu.1) z)
  change ‖z.2‖ ≤ C - criticalValue I H; linarith [hC z]

/-- Every vector in the Aubry set belongs to the Mañé set: `aubrySet I H ⊆ maneSet I H`. -/
theorem aubrySet_subset_maneSet {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    aubrySet I H ⊆ maneSet I H := fun z hz ↦ by
  have : Nonempty M := ⟨z.1⟩
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  exact ⟨projectedAubrySet_subset_projectedManeSet hH_cont hH_conv hH_sup hz.1, u, hu.1,
    hz.2 u hu.1⟩

end AubryManeMatherBasic

section ConvolutionHelpers

private lemma lipschitzWith_normed_convolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μE : Measure E} [μE.IsAddHaarMeasure]
    (ρ : ContDiffBump (0 : E)) {K : ℝ≥0} {u_ext : E → ℝ} (hu : LipschitzWith K u_ext) :
    LipschitzWith K (ρ.normed μE ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μE] u_ext) := by
  have hint : ∀ w : E, Integrable (fun k ↦ ρ.normed μE k * u_ext (w - k)) μE := fun w ↦
    ((ρ.contDiff_normed (n := 0)).continuous.mul
      (hu.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ρ.hasCompactSupport_normed.mul_right
  have hone : ∀ w₁ w₂ : E, (ρ.normed μE ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μE] u_ext) w₁ -
      (ρ.normed μE ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μE] u_ext) w₂ ≤ K * dist w₁ w₂ :=
    fun w₁ w₂ ↦ by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub (hint w₁) (hint w₂)]
      refine (integral_mono ((hint w₁).sub (hint w₂)) (ρ.integrable_normed.mul_const _)
        fun k ↦ ?_).trans_eq (by rw [integral_mul_const, ρ.integral_normed, one_mul])
      dsimp only [Pi.sub_apply]; rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed k)
      simpa [dist_eq_norm] using (le_abs_self _).trans
        ((Real.dist_eq _ _).symm.trans_le (hu.dist_le_mul (w₁ - k) (w₂ - k)))
  exact LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by have hba := hone b a; rw [dist_comm] at hba; linarith, hone a b⟩

private lemma fderiv_normed_convolution_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μE : Measure E} [μE.IsAddHaarMeasure]
    (ρ : ContDiffBump (0 : E)) {u_ext : E → ℝ} (hu_cont : Continuous u_ext)
    {w₀ vE : E} {t₀ B : ℝ} (ht₀ : 0 < t₀)
    (hslope : ∀ k ∈ ball (0 : E) ρ.rOut, ∀ t ∈ Ioo (0 : ℝ) t₀,
      (u_ext (w₀ - k + t • vE) - u_ext (w₀ - k)) / t ≤ B) :
    fderiv ℝ (ρ.normed μE ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μE] u_ext) w₀ vE ≤ B := by
  let u_ρ := ρ.normed μE ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μE] u_ext
  have hu_cd : ContDiff ℝ ∞ u_ρ := ρ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hu_cont.locallyIntegrable
  have hderiv : HasDerivAt (fun t : ℝ ↦ u_ρ (w₀ + t • vE)) (fderiv ℝ u_ρ w₀ vE) 0 := by
    have h1 : HasFDerivAt u_ρ (fderiv ℝ u_ρ w₀) (w₀ + (0 : ℝ) • vE) := by
      rw [zero_smul, add_zero]; exact (hu_cd.differentiable (by simp) w₀).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ)
      ((((hasDerivAt_id' (0 : ℝ)).smul_const vE).const_add w₀).congr_deriv (one_smul ℝ vE))
  refine le_of_tendsto hderiv.tendsto_slope_zero_right
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀) fun t ht ↦ ?_)
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul, inv_mul_eq_div]
  have hint : ∀ w : E, Integrable (fun k ↦ ρ.normed μE k * u_ext (w - k)) μE := fun w ↦
    ((ρ.contDiff_normed (n := 0)).continuous.mul
      (hu_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ρ.hasCompactSupport_normed.mul_right
  have heq : (u_ρ (w₀ + t • vE) - u_ρ w₀) / t =
      ∫ k, ρ.normed μE k * ((u_ext (w₀ - k + t • vE) - u_ext (w₀ - k)) / t) ∂μE := by
    simp only [u_ρ, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hint (w₀ + t • vE)) (hint w₀), div_eq_mul_inv, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only; rw [show w₀ + t • vE - k = w₀ - k + t • vE by abel]; field_simp [ht.1.ne']
  have hint_l : Integrable (fun k ↦ ρ.normed μE k *
      ((u_ext (w₀ - k + t • vE) - u_ext (w₀ - k)) / t)) μE :=
    (((hint (w₀ + t • vE)).sub (hint w₀)).div_const t).congr (ae_of_all _ fun k ↦ by
      simp only [Pi.sub_apply]
      rw [show w₀ + t • vE - k = w₀ - k + t • vE by abel]; field_simp [ht.1.ne'])
  rw [heq]; refine (integral_mono hint_l (ρ.integrable_normed.mul_const B) fun k ↦ ?_).trans_eq
    (by rw [integral_mul_const, ρ.integral_normed, one_mul])
  by_cases hk : k ∈ ball (0 : E) ρ.rOut
  · exact mul_le_mul_of_nonneg_left (hslope k hk t ht) (ρ.nonneg_normed k)
  · simp [show ρ.normed μE k = 0 by rw [← Function.notMem_support, ρ.support_normed_eq]; exact hk]

private lemma curveVelocityLift_extChartAt_symm_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
    {x₀ : M} {w vE : E} {δ s : ℝ}
    (htgt : ball (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target)
    (hsrc : (extChartAt I x₀).symm '' ball (extChartAt I x₀ x₀) δ ⊆ (chartAt H_mod x₀).source)
    (hy : w + s • vE ∈ ball (extChartAt I x₀ x₀) δ) :
    curveVelocityLift I (fun r ↦ (extChartAt I x₀).symm (w + r • vE)) s =
      TotalSpace.mk' E ((extChartAt I x₀).symm (w + s • vE))
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ
          ((extChartAt I x₀).symm (w + s • vE)) vE) := by
  let φ := extChartAt I x₀; let T := trivializationAt E (TangentSpace I) x₀
  let y := w + s • vE; let x := φ.symm y
  have hx : x ∈ (chartAt H_mod x₀).source := hsrc ⟨y, hy, rfl⟩
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm y :=
    ((contMDiffWithinAt_extChartAt_symm_target x₀ (htgt hy)).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (htgt hy))).mdifferentiableAt one_ne_zero
  have hinv : φ ∘ φ.symm =ᶠ[𝓝 y] id := Filter.eventually_of_mem
    ((isOpen_extChartAt_target x₀).mem_nhds (htgt hy)) fun _ h ↦ φ.right_inv h
  have h1 : mfderiv I 𝓘(ℝ, E) φ x ∘L mfderiv 𝓘(ℝ, E) I φ.symm y = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp y (mdifferentiableAt_extChartAt (I := I) hx) hsymm_md,
      hinv.mfderiv_eq, (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (x := y)).mfderiv]; rfl
  have happ : mfderiv I 𝓘(ℝ, E) φ x (mfderiv 𝓘(ℝ, E) I φ.symm y vE) = vE :=
    DFunLike.congr_fun h1 vE
  rw [show φ = extChartAt I x₀ from rfl, ← TangentBundle.continuousLinearMapAt_trivializationAt hx]
    at happ
  have hmf : mfderiv 𝓘(ℝ, E) I φ.symm y (vE : TangentSpace 𝓘(ℝ, E) y) = T.symmL ℝ x vE :=
    (T.symmL_continuousLinearMapAt (show x ∈ T.baseSet from hx) _).symm.trans
      (congrArg (T.symmL ℝ x) happ)
  have hline : HasDerivAt (fun r : ℝ ↦ w + r • vE) vE s :=
    (((hasDerivAt_id' s).smul_const vE).const_add w).congr_deriv (one_smul ℝ _)
  rw [curveVelocityLift_apply]
  exact TotalSpace.ext rfl (heq_of_eq ((hsymm_md.curveVelocity_comp_mfderiv hline).trans hmf))

end ConvolutionHelpers

section AubryManeMatherProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The support of every Mather measure is contained in the tangent-bundle Aubry set
`aubrySet I H`. -/
theorem matherMeasure_support_subset_aubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsMatherMeasure I H μ) :
    (μ : Measure (TangentBundle I M)).support ⊆ aubrySet I H := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have := I.locallyCompactSpace; have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H_mod M
  have : SecondCountableTopology (TangentBundle I M) :=
    TauCeti.FiberBundle.secondCountableTopology_totalSpace
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  set c := criticalValue I H; set L := fenchelLagrangianBundle I H
  intro z₀ hz₀_supp
  refine ⟨projectedMatherSet_subset_projectedAubrySet hH_cont hH_conv hH_sup ⟨z₀, by
    rw [matherSet_def]; exact subset_closure (mem_iUnion₂.mpr ⟨μ, hμ, hz₀_supp⟩), rfl⟩,
    fun u hu ↦ le_antisymm
      (clarkeDirectionalDeriv_le_fenchelLagrangian_add hH_cont hH_conv hH_sup hu z₀) ?_⟩
  by_cases hE : Subsingleton E
  · have _ : Subsingleton E := hE
    have hz_zero : ∀ z : TangentBundle I M, z.2 = 0 := fun z ↦ Subsingleton.elim (α := E) _ _
    have hD0 : clarkeDirectionalDeriv I u z₀ = 0 := by
      rw [show z₀ = TotalSpace.mk' E z₀.1 (0 : TangentSpace I z₀.1) from
        TotalSpace.ext rfl (heq_of_eq (hz_zero z₀)), clarkeDirectionalDeriv_zero_vel]
    have hL_nonneg : ∀ z : TangentBundle I M, 0 ≤ L z + c := fun z ↦
      le_of_forall_pos_le_add fun δ hδ ↦ by
        obtain ⟨v, -, -, hv_H⟩ := exists_contMDiff_approx_of_isStationaryHJSubsolution
          hH_cont hH_conv hH_sup hu hδ
        let p : TangentSpace I z.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) v z.1
        have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z p
        have h0 : p 0 = 0 := map_zero p
        rw [hz_zero z, h0] at hYF; linarith [hv_H z.1]
    rw [hD0]; by_contra hlt; push Not at hlt
    let U : Set (TangentBundle I M) := {z | (L z₀ + c) / 2 < L z + c}
    have hU_open : IsOpen U := isOpen_lt continuous_const (hL_cont.add continuous_const)
    have hm_pos : 0 < (μ : Measure (TangentBundle I M)).real U := ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall z₀).mp hz₀_supp U (hU_open.mem_nhds
        (show (L z₀ + c) / 2 < L z₀ + c by linarith))).ne' (measure_ne_top _ _)
    have hint_Lc : Integrable (fun z ↦ L z + c) (μ : Measure (TangentBundle I M)) :=
      hμ.integrable.add (integrable_const c)
    have hset : ((L z₀ + c) / 2) * (μ : Measure (TangentBundle I M)).real U ≤
        ∫ z in U, (L z + c) ∂(μ : Measure (TangentBundle I M)) := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
        (integrableOn_const (C := (L z₀ + c) / 2)) hint_Lc.integrableOn
        hU_open.measurableSet fun _ hz ↦ hz.le
    have hfull := setIntegral_le_integral (s := U) hint_Lc (ae_of_all _ hL_nonneg)
    rw [hμ.integral_eq_zero] at hfull; nlinarith
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  let x₀ := z₀.1; let φ := extChartAt I x₀; let T := trivializationAt E (TangentSpace I) x₀
  let v₀E : E := T.continuousLinearMapAt ℝ x₀ z₀.2
  have hu_lip := lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH_sup hu
  set K_u : ℝ≥0 := (coercivityBound I H c).toNNReal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M_bd, r₀, t₀, hr₀, ht₀, hM_lt, hM_bd⟩ := exists_clarkeDirectionalDeriv_slope_bound_lt
    hu_lip (by linarith : clarkeDirectionalDeriv I u z₀ < clarkeDirectionalDeriv I u z₀ + ε / 4)
  obtain ⟨r₁, hr₁, C, htgt₁, hLip_symm⟩ := exists_lipschitzOnWith_extChartAt_symm (I := I) x₀
  obtain ⟨D, hD_pos, hD⟩ := eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  have htend : Tendsto φ.symm (𝓝 (φ x₀)) (𝓝 x₀) := by
    simpa only [φ, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using
      (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  obtain ⟨r₂, hr₂, hr₂_D⟩ := Metric.mem_nhds_iff.1 (htend.eventually hD)
  let r : ℝ := min r₀ (min r₁ (r₂ / 2)); have hr : 0 < r := lt_min hr₀ (lt_min hr₁ (half_pos hr₂))
  have htgt : closedBall (φ x₀) r ⊆ φ.target :=
    (closedBall_subset_closedBall (min_le_right _ _ |>.trans (min_le_left _ _))).trans htgt₁
  have hLip_r : LipschitzOnWith C φ.symm (closedBall (φ x₀) r) :=
    hLip_symm.mono (closedBall_subset_closedBall (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hD_le : ∀ w ∈ closedBall (φ x₀) r, ‖T.continuousLinearMapAt ℝ (φ.symm w)‖ ≤ D := fun w hw ↦
    (hr₂_D (closedBall_subset_ball ((min_le_right _ _ |>.trans (min_le_right _ _)).trans_lt
      (half_lt_self hr₂)) hw)).le
  have hsrc_r : ∀ w ∈ closedBall (φ x₀) r, φ.symm w ∈ (chartAt H_mod x₀).source := fun w hw ↦ by
    simpa [φ, extChartAt_source] using φ.map_target (htgt hw)
  obtain ⟨R₁, hR₁, hμ_supp⟩ :=
    exists_support_subset_norm_le_of_isMatherMeasure hH_cont hH_conv hH_sup
  have hsupp_R₁ : ∀ᵐ z ∂(μ : Measure (TangentBundle I M)), ‖z.2‖ ≤ R₁ := ae_iff.2 <|
    measure_mono_null (t := ((μ : Measure (TangentBundle I M)).support)ᶜ)
      (fun z hz hmem ↦ hz (hμ_supp μ hμ hmem)) Measure.measure_compl_support
  obtain ⟨u_ext, hu_ext_lip, hu_ext_eq⟩ := (hu_lip.comp_lipschitzOnWith hLip_r).extend_real
  let χ : SmoothBumpFunction I x₀ := ⟨⟨r / 8, r / 4, by positivity, by linarith⟩,
    inter_subset_left.trans ((closedBall_subset_closedBall (by linarith)).trans htgt)⟩
  let U : Set (TangentBundle I M) := ((Bundle.TotalSpace.proj : TangentBundle I M → M) ⁻¹'
      ((extChartAt I x₀).source ∩ (φ ⁻¹' ball (φ x₀) (r / 8)))) ∩
    ({z | |L z - L z₀| < ε / 8} ∩ (T.source ∩
      (fun z : TangentBundle I M ↦ ((K_u * C : ℝ≥0) : ℝ) * ‖(T z).2 - v₀E‖) ⁻¹' Iio (ε / 8)))
  have hU_open : IsOpen U := (((continuousOn_extChartAt (I := I) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) (isOpen_ball (x := φ x₀) (ε := r / 8))).preimage
      (FiberBundle.continuous_proj E (TangentSpace I))).inter
    ((isOpen_lt (hL_cont.sub continuous_const).abs continuous_const).inter
      ((((continuous_snd.comp_continuousOn T.continuousOn).sub (continuousOn_const (c := v₀E)))
        |>.norm.const_mul ((K_u * C : ℝ≥0) : ℝ)).isOpen_inter_preimage T.open_source
        (isOpen_Iio (a := ε / 8))))
  have hz₀_U : z₀ ∈ U := by
    refine ⟨⟨mem_extChartAt_source x₀, mem_ball_self (by positivity)⟩, by simp [hε],
      by rw [T.source_eq]; exact FiberBundle.mem_baseSet_trivializationAt' x₀, ?_⟩
    rw [mem_preimage, mem_Iio, ← T.continuousLinearMapAt_apply_of_mem ℝ
      (FiberBundle.mem_baseSet_trivializationAt' x₀) z₀.2, sub_self, norm_zero, mul_zero]
    positivity
  set mU : ℝ := (μ : Measure (TangentBundle I M)).real U
  have hm_pos : 0 < mU := ENNReal.toReal_pos ((Measure.mem_support_iff_forall z₀).mp hz₀_supp U
    (hU_open.mem_nhds hz₀_U)).ne' (measure_ne_top _ _)
  let ε' : ℝ := min (ε / 8) (mU * (ε / 8) / 2); have hε' : 0 < ε' := by positivity
  obtain ⟨M_bump, hM_bump⟩ := (isCompact_closedBall (φ x₀) (r / 4)).bddAbove_image
    ((χ.toContDiffBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.continuousOn
  have hM_bump_nn : 0 ≤ max M_bump 0 := le_max_right _ _
  let K_L : Set (E × E) := closedBall (φ x₀) (3 * r / 4) ×ˢ closedBall (0 : E) (D * R₁)
  let F_L : E × E → ℝ := fun q ↦ L (TotalSpace.mk' E (φ.symm q.1) (T.symmL ℝ (φ.symm q.1) q.2))
  have hF_L_cont : ContinuousOn F_L K_L := by
    have hsub_T : ∀ q ∈ K_L, (φ.symm q.1, q.2) ∈ T.baseSet ×ˢ univ := fun q hq ↦
      ⟨hsrc_r _ (closedBall_subset_closedBall (by linarith) hq.1), mem_univ _⟩
    refine hL_cont.comp_continuousOn ((T.continuousOn_symm.comp
      ((((continuousOn_extChartAt_symm x₀).mono
        ((closedBall_subset_closedBall (by linarith)).trans htgt)).comp
        (continuous_fst.continuousOn (s := K_L)) fun _ hq ↦ hq.1).prodMk
        continuous_snd.continuousOn) hsub_T).congr fun q hq ↦
      congrArg (TotalSpace.mk' E (φ.symm q.1)) (T.symmL_apply (R := ℝ) (hsub_T q hq).1 q.2))
  obtain ⟨δ_L, hδ_L_pos, hδ_L⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_closedBall (φ x₀) (3 * r / 4)).prod
      (isCompact_closedBall (0 : E) (D * R₁))).uniformContinuousOn_of_continuous hF_L_cont)
    (ε' / 2) (half_pos hε')
  let η_ρ : ℝ := min (r / 8) (min (δ_L / 2)
    ((ε' / 2) / (((K_u * C : ℝ≥0) : ℝ) * (max M_bump 0 * D * R₁ + 1) + 1)))
  have hη_ρ : 0 < η_ρ := by positivity
  let ρ : ContDiffBump (0 : E) := ⟨η_ρ / 2, η_ρ, half_pos hη_ρ, half_lt_self hη_ρ⟩
  let ε_v : ℝ := min (ε' / 2) ((ε' / 2) / (max M_bump 0 * D * R₁ + 1)); have hε_v : 0 < ε_v := by
    positivity
  obtain ⟨v_glob, hv_glob_cd, hv_glob_close, hv_glob_H⟩ :=
    exists_contMDiff_approx_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu hε_v
  let u_ρ := ρ.normed μE ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μE] u_ext
  have hu_ρ_cd : ContDiff ℝ ∞ u_ρ := ρ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hu_ext_lip.continuous.locallyIntegrable
  have hu_ρ_lip := lipschitzWith_normed_convolution (μE := μE) ρ hu_ext_lip
  have hu_ρ_close : ∀ w ∈ closedBall (φ x₀) r, |u_ρ w - u (φ.symm w)| ≤
      ((K_u * C : ℝ≥0) : ℝ) * η_ρ := fun w hw ↦ by
    dsimp only [u_ρ]; rw [show u (φ.symm w) = u_ext w from hu_ext_eq hw, ← Real.dist_eq]
    exact ContDiffBump.dist_normed_convolution_le hu_ext_lip.continuous.aestronglyMeasurable
      fun y hy ↦ (hu_ext_lip.dist_le_mul y w).trans (mul_le_mul_of_nonneg_left
        (mem_ball.1 hy).le (NNReal.coe_nonneg _))
  let v : M → ℝ := fun x ↦ χ x • u_ρ (φ x) + (1 - χ x) * v_glob x
  have hv_cd : ContMDiff I 𝓘(ℝ) ∞ v := (χ.contMDiff_smul (hu_ρ_cd.contMDiff.comp_contMDiffOn
    (contMDiffOn_extChartAt (I := I) (x := x₀)))).add ((contMDiff_const.sub χ.contMDiff).mul
    hv_glob_cd)
  have hf_nonneg : ∀ z : TangentBundle I M, ‖z.2‖ ≤ R₁ →
      differentialLift I v z ≤ L z + c + 2 * ε' := fun z hz_norm ↦ by
    let dv_glob : TangentSpace I z.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) v_glob z.1
    have hv_glob_le : dv_glob z.2 ≤ L z + c + ε' / 2 := by
      have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup z dv_glob
      have hε_le : ε_v ≤ ε' / 2 := min_le_left _ _; linarith [hv_glob_H z.1]
    by_cases hx_supp : z.1 ∈ tsupport χ
    · obtain ⟨w, ⟨hw_r4, -⟩, hwx⟩ := χ.tsupport_subset_symm_image_closedBall hx_supp
      have hw_r4' : w ∈ closedBall (φ x₀) (r / 4) := hw_r4
      have hx_ch : z.1 ∈ (chartAt H_mod x₀).source := χ.tsupport_subset_chartAt_source hx_supp
      have hx_src : z.1 ∈ φ.source := by simpa [φ, extChartAt_source] using hx_ch
      have hφx : φ z.1 = w := by
        rw [← hwx, φ.right_inv (htgt (closedBall_subset_closedBall (by linarith) hw_r4'))]
      let dχ : TangentSpace I z.1 →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) χ z.1
      let g : TangentSpace I z.1 →L[ℝ] ℝ := fderiv ℝ u_ρ (φ z.1) ∘L T.continuousLinearMapAt ℝ z.1
      have hχ_md : HasMFDerivAt I 𝓘(ℝ) χ z.1 dχ :=
        ((χ.contMDiff.mdifferentiable (by simp)) z.1).hasMFDerivAt
      have hvglob_md : HasMFDerivAt I 𝓘(ℝ) v_glob z.1 dv_glob :=
        ((hv_glob_cd.mdifferentiable (by simp)) z.1).hasMFDerivAt
      have huρ_at : HasMFDerivAt I 𝓘(ℝ) (u_ρ ∘ φ) z.1 g := by
        have h1 := ((hu_ρ_cd.differentiable (by simp) (φ z.1)).hasFDerivAt.hasMFDerivAt).comp z.1
          (mdifferentiableAt_extChartAt (I := I) hx_ch).hasMFDerivAt
        rwa [← TangentBundle.continuousLinearMapAt_trivializationAt hx_ch] at h1
      have hv_raw := (hχ_md.mul huρ_at).add
        ((((hasMFDerivAt_const (1 : ℝ) z.1).sub hχ_md).congr_mfderiv (zero_sub dχ)).mul hvglob_md)
      rw [show (⇑χ * (u_ρ ∘ φ) + ((fun _ : M ↦ (1 : ℝ)) - ⇑χ) * v_glob) = v from
        funext fun x ↦ by simp [v, smul_eq_mul]] at hv_raw
      let vE : E := T.continuousLinearMapAt ℝ z.1 z.2
      have hdiff_v : differentialLift I v z = χ z.1 * fderiv ℝ u_ρ (φ z.1) vE +
          (u_ρ (φ z.1) - v_glob z.1) * dχ z.2 + (1 - χ z.1) * dv_glob z.2 := by
        rw [differentialLift_apply]
        refine (congrArg (fun L : TangentSpace I z.1 →L[ℝ] ℝ ↦ L z.2) hv_raw.mfderiv).trans ?_
        simp only [add_apply, smul_apply, neg_apply, Pi.sub_apply, Function.comp_apply,
          ContinuousLinearMap.comp_apply, g, vE, smul_eq_mul]; ring
      have hvE_norm : ‖vE‖ ≤ D * R₁ := ((T.continuousLinearMapAt ℝ z.1).le_opNorm z.2).trans
        (mul_le_mul (hwx ▸ hD_le w (closedBall_subset_closedBall (by linarith) hw_r4')) hz_norm
          (norm_nonneg _) hD_pos.le)
      have huρ_le : fderiv ℝ u_ρ (φ z.1) vE ≤ L z + c + ε' / 2 := by
        refine fderiv_normed_convolution_apply_le (μE := μE) ρ hu_ext_lip.continuous
          (by positivity : 0 < min ((r / 4) / (D * R₁ + 1)) ((δ_L / 2) / (D * R₁ + 1)))
          fun k hk t ht ↦ ?_
        have h_in_r : ∀ s ∈ Icc (0 : ℝ) t, φ z.1 - k + s • vE ∈ ball (φ x₀) (3 * r / 4) :=
          fun s hs ↦ by
            rw [hφx, mem_ball_iff_norm, show w - k + s • vE - φ x₀ = (w - φ x₀) - k + s • vE by
              abel]
            have h2 : ‖k‖ < r / 8 := (mem_ball_zero_iff.1 hk).trans_le (min_le_left _ _)
            have h4 : s * ‖vE‖ < r / 4 := (mul_le_mul hs.2 (by linarith) (norm_nonneg _)
              ht.1.le).trans_lt ((lt_div_iff₀ (by positivity)).1 (ht.2.trans_le (min_le_left _ _)))
            have hn := (norm_add_le ((w - φ x₀) - k) (s • vE)).trans
              (add_le_add (norm_sub_le _ _) (by rw [norm_smul, Real.norm_of_nonneg hs.1]))
            linarith [mem_closedBall_iff_norm.1 hw_r4']
        let γ : ℝ → M := fun s ↦ φ.symm (φ z.1 - k + s • vE)
        have hLip_γ : LipschitzOnWith (C * ‖vE‖₊) γ (Icc 0 t) :=
          (hLip_r.mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by linarith)))).comp
            (LipschitzWith.of_dist_le_mul fun a b ↦ by
              rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
                ← Real.dist_eq, coe_nnNorm, mul_comm]).lipschitzOnWith fun s hs ↦ h_in_r s hs
        have hdom := (hu.isDominationSubsolution hH_cont hH_conv
          hH_sup).sub_le_curveAction_add_of_lipschitzOnWith hL_cont ht.1.le hLip_γ
        have hact : curveAction I L γ 0 t ≤ (L z + ε' / 2) * t := by
          rw [curveAction_apply]
          have hm := intervalIntegral.integral_mono_on ht.1.le
            (isActionAdmissibleOn_of_lipschitzOnWith hL_cont ht.1.le hLip_γ).2
            (intervalIntegrable_const (c := L z + ε' / 2)) fun s hs ↦ by
              have hcv := curveVelocityLift_extChartAt_symm_line
                (htgt := ball_subset_closedBall.trans htgt)
                (hsrc := fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hsrc_r y (ball_subset_closedBall hy))
                (ball_subset_ball (by linarith) (h_in_r s hs))
              rw [show (fun r ↦ φ.symm (φ z.1 - k + r • vE)) = γ from rfl] at hcv; rw [hcv]
              have hdist_q : dist (φ z.1 - k + s • vE, vE) (φ z.1, vE) < δ_L := by
                rw [Prod.dist_eq, dist_self, dist_eq_norm,
                  show φ z.1 - k + s • vE - φ z.1 = s • vE - k by abel, max_lt_iff]
                have h2 : ‖k‖ < δ_L / 2 :=
                  (mem_ball_zero_iff.1 hk).trans_le ((min_le_right _ _).trans (min_le_left _ _))
                have h3 : s * ‖vE‖ < δ_L / 2 := (mul_le_mul hs.2 (by linarith) (norm_nonneg _)
                  ht.1.le).trans_lt ((lt_div_iff₀ (by positivity)).1 (ht.2.trans_le
                  (min_le_right _ _)))
                refine ⟨(norm_sub_le _ _).trans_lt ?_, hδ_L_pos⟩
                rw [norm_smul, Real.norm_of_nonneg hs.1]; linarith
              have hF_diff := hδ_L (φ z.1 - k + s • vE, vE)
                ⟨ball_subset_closedBall (h_in_r s hs), mem_closedBall_zero_iff.2 hvE_norm⟩
                (φ z.1, vE) ⟨hφx.symm ▸ closedBall_subset_closedBall (by linarith) hw_r4',
                  mem_closedBall_zero_iff.2 hvE_norm⟩ hdist_q
              have hz_eq : TotalSpace.mk' E (φ.symm (φ z.1))
                  (T.symmL ℝ (φ.symm (φ z.1)) vE) = z := by
                rw [φ.left_inv hx_src]; exact TotalSpace.ext rfl
                  (heq_of_eq (T.symmL_continuousLinearMapAt (show z.1 ∈ T.baseSet from hx_ch) z.2))
              dsimp only [F_L] at hF_diff; rw [hz_eq] at hF_diff
              linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hF_diff)).2]
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
          exact hm.trans_eq (mul_comm _ _)
        have h_uext : u_ext (φ z.1 - k + t • vE) - u_ext (φ z.1 - k) = u (γ t) - u (γ 0) := by
          have h0 : φ z.1 - k ∈ ball (φ x₀) (3 * r / 4) := by
            simpa only [zero_smul, add_zero] using h_in_r 0 (left_mem_Icc.2 ht.1.le)
          rw [← hu_ext_eq (closedBall_subset_closedBall (by linarith)
                (ball_subset_closedBall (h_in_r t (right_mem_Icc.2 ht.1.le)))),
              ← hu_ext_eq (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h0))]
          simp [γ]
        rw [h_uext]; refine (div_le_iff₀ ht.1).2 ?_; dsimp only [L, c] at hact
        rw [sub_zero] at hdom; linarith
      have hdχ_le : |dχ z.2| ≤ max M_bump 0 * D * R₁ := by
        have hχ_eq : χ =ᶠ[𝓝 z.1] (χ.toContDiffBump ∘ φ) := χ.eventuallyEq_of_mem_source hx_ch
        have h1 := ((χ.toContDiffBump.contDiff (n := 1)).differentiable one_ne_zero
          (φ z.1)).hasFDerivAt.hasMFDerivAt.comp z.1
          (mdifferentiableAt_extChartAt (I := I) hx_ch).hasMFDerivAt
        rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx_ch] at h1
        have hmf_χ : dχ = fderiv ℝ χ.toContDiffBump (φ z.1) ∘L T.continuousLinearMapAt ℝ z.1 := by
          dsimp only [dχ]; rw [hχ_eq.mfderiv_eq, h1.mfderiv]; rfl
        rw [hmf_χ, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
        exact ((fderiv ℝ χ.toContDiffBump (φ z.1)).le_opNorm vE).trans
          ((mul_le_mul ((hM_bump ⟨φ z.1, hφx.symm ▸ hw_r4', rfl⟩).trans (le_max_left _ _))
            hvE_norm (norm_nonneg _) hM_bump_nn).trans_eq (by ring))
      have hdiff_u : |u_ρ (φ z.1) - v_glob z.1| ≤ ((K_u * C : ℝ≥0) : ℝ) * η_ρ + ε_v := by
        have h1 : |u_ρ (φ z.1) - u z.1| ≤ ((K_u * C : ℝ≥0) : ℝ) * η_ρ := by
          simpa [φ.left_inv hx_src] using hu_ρ_close (φ z.1)
            (hφx.symm ▸ closedBall_subset_closedBall (by linarith) hw_r4')
        exact (abs_sub_le _ (u z.1) _).trans
          (add_le_add h1 (by rw [abs_sub_comm]; exact hv_glob_close z.1))
      have hprod_err : (u_ρ (φ z.1) - v_glob z.1) * dχ z.2 ≤ ε' := by
        have h1 : ((K_u * C : ℝ≥0) : ℝ) * η_ρ * (max M_bump 0 * D * R₁) ≤ ε' / 2 :=
          (show _ ≤ η_ρ * (((K_u * C : ℝ≥0) : ℝ) * (max M_bump 0 * D * R₁ + 1) + 1) by
            nlinarith [NNReal.coe_nonneg (K_u * C), mul_nonneg hM_bump_nn
              (mul_nonneg hD_pos.le hR₁.le)]).trans
            ((le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 : ε_v * (max M_bump 0 * D * R₁) ≤ ε' / 2 :=
          (mul_le_mul_of_nonneg_left (by linarith) hε_v.le).trans
            ((le_div_iff₀ (by positivity)).1 (min_le_right _ _))
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        exact (mul_le_mul hdiff_u hdχ_le (abs_nonneg _) (by positivity)).trans (by linarith)
      have hnn1 : 0 ≤ χ z.1 := χ.nonneg; have hnn2 : 0 ≤ 1 - χ z.1 := sub_nonneg.2 χ.le_one
      rw [hdiff_v]; nlinarith
    · have hev : v =ᶠ[𝓝 z.1] v_glob := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_supp] with y hy
        simp [v, Function.notMem_support.mp fun h ↦ hy (subset_tsupport (⇑χ) h)]
      have hv_at : HasMFDerivAt I 𝓘(ℝ) v z.1 dv_glob :=
        ((hv_glob_cd.mdifferentiable (by simp)) z.1).hasMFDerivAt.congr_of_eventuallyEq hev
      rw [show differentialLift I v z = dv_glob z.2 from
        by rw [differentialLift_apply, hv_at.mfderiv]; rfl]
      linarith
  let f : TangentBundle I M → ℝ := fun z ↦ (L z + c + 2 * ε') - differentialLift I v z
  have hf_ae : 0 ≤ᵐ[(μ : Measure (TangentBundle I M))] f :=
    hsupp_R₁.mono fun z hz ↦ sub_nonneg.2 (hf_nonneg z hz)
  have hint_Lc : Integrable (fun z ↦ L z + c) (μ : Measure (TangentBundle I M)) :=
    hμ.integrable.add (integrable_const c)
  have hint_Lce : Integrable (fun z ↦ L z + c + 2 * ε') (μ : Measure (TangentBundle I M)) :=
    hint_Lc.add (integrable_const _)
  have hint_dv : Integrable (differentialLift I v) (μ : Measure (TangentBundle I M)) :=
    integrable_differentialLift hμ.isClosedMeasure.integrable_norm (hv_cd.of_le (by simp))
  have hf_int : Integrable f (μ : Measure (TangentBundle I M)) := hint_Lce.sub hint_dv
  have hf_integral : ∫ z, f z ∂(μ : Measure (TangentBundle I M)) = 2 * ε' := by
    rw [integral_sub hint_Lce hint_dv,
      hμ.isClosedMeasure.integral_differentialLift_eq_zero (hv_cd.of_le (by simp)), sub_zero,
      integral_add hint_Lc (integrable_const (2 * ε')), hμ.integral_eq_zero, zero_add,
      integral_const, probReal_univ, one_smul]
  have hex_z₁ : ∃ z₁ ∈ U, f z₁ < ε / 4 := by
    by_contra hnot; push Not at hnot
    have hset : (ε / 4) * mU ≤ ∫ z in U, f z ∂(μ : Measure (TangentBundle I M)) := by
      simpa [mU, setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
        (integrableOn_const (C := ε / 4)) hf_int.integrableOn hU_open.measurableSet fun z hz ↦
        hnot z hz
    have hfull := setIntegral_le_integral (s := U) hf_int hf_ae
    have h2e : 2 * ε' ≤ mU * (ε / 8) := by linarith [min_le_right (ε / 8) (mU * (ε / 8) / 2)]
    nlinarith
  obtain ⟨z₁, hz₁U, hf_z₁⟩ := hex_z₁
  have hz₁_ch : z₁.1 ∈ (chartAt H_mod x₀).source := by simpa [extChartAt_source] using hz₁U.1.1
  have hz₁_ball : dist (φ z₁.1) (φ x₀) < r / 8 := mem_ball.1 hz₁U.1.2
  have hv_eq_uρ : v =ᶠ[𝓝 z₁.1] (u_ρ ∘ φ) := by
    filter_upwards [χ.eventuallyEq_one_of_dist_lt hz₁_ch
      (by simpa [φ, dist_eq_norm] using hz₁_ball),
      (chartAt H_mod x₀).open_source.mem_nhds hz₁_ch] with y hy1 _; simp [v, hy1]
  have hmf_v : mfderiv I 𝓘(ℝ) v z₁.1 = fderiv ℝ u_ρ (φ z₁.1) ∘L T.continuousLinearMapAt ℝ z₁.1 := by
    rw [hv_eq_uρ.mfderiv_eq]
    have h1 := ((hu_ρ_cd.differentiable (by simp) (φ z₁.1)).hasFDerivAt.hasMFDerivAt).comp z₁.1
      (mdifferentiableAt_extChartAt (I := I) hz₁_ch).hasMFDerivAt
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hz₁_ch] at h1; exact h1.mfderiv
  have hdiff_z₁ : differentialLift I v z₁ =
      fderiv ℝ u_ρ (φ z₁.1) (T.continuousLinearMapAt ℝ z₁.1 z₁.2) := by
    rw [differentialLift_apply, hmf_v]; rfl
  have huρ_v₀ : fderiv ℝ u_ρ (φ z₁.1) v₀E ≤ M_bd := by
    refine fderiv_normed_convolution_apply_le (μE := μE) ρ hu_ext_lip.continuous
      (by positivity : 0 < min t₀ ((r / 4) / (‖v₀E‖ + 1))) fun k hk t ht ↦ ?_
    have h1_ball : ‖φ z₁.1 - φ x₀‖ < r / 8 := by simpa [dist_eq_norm] using hz₁_ball
    have hk_norm : ‖k‖ < r / 8 := (mem_ball_zero_iff.1 hk).trans_le (min_le_left _ _)
    have hk_r : φ z₁.1 - k ∈ ball (φ x₀) r₀ := by
      rw [mem_ball_iff_norm, show φ z₁.1 - k - φ x₀ = (φ z₁.1 - φ x₀) - k by abel_nf]
      exact (norm_sub_le _ _).trans_lt (by linarith [min_le_left r₀ (min r₁ (r₂ / 2))])
    have h_cb : ∀ s ∈ Icc (0 : ℝ) t, φ z₁.1 - k + s • v₀E ∈ closedBall (φ x₀) r := fun s hs ↦ by
      rw [mem_closedBall_iff_norm, show φ z₁.1 - k + s • v₀E - φ x₀ = (φ z₁.1 - φ x₀) - k + s • v₀E
        by abel_nf]
      have h3 : s * ‖v₀E‖ < r / 4 := (mul_le_mul hs.2 (by linarith) (norm_nonneg _)
        ht.1.le).trans_lt ((lt_div_iff₀ (by positivity)).1 (ht.2.trans_le (min_le_right _ _)))
      have hle := (norm_add_le ((φ z₁.1 - φ x₀) - k) (s • v₀E)).trans
        (add_le_add (norm_sub_le _ _) (by rw [norm_smul, Real.norm_of_nonneg hs.1]))
      linarith
    rw [← hu_ext_eq (h_cb t (right_mem_Icc.2 ht.1.le)),
      ← hu_ext_eq (closedBall_subset_closedBall le_rfl (by simpa using h_cb 0 (left_mem_Icc.2
        ht.1.le)))]
    exact hM_bd (φ z₁.1 - k) hk_r t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hdiff_err : fderiv ℝ u_ρ (φ z₁.1) (T.continuousLinearMapAt ℝ z₁.1 z₁.2) -
      fderiv ℝ u_ρ (φ z₁.1) v₀E < ε / 8 := by
    have hsub_eq : fderiv ℝ u_ρ (φ z₁.1) (T.continuousLinearMapAt ℝ z₁.1 z₁.2) -
        fderiv ℝ u_ρ (φ z₁.1) v₀E = fderiv ℝ u_ρ (φ z₁.1) ((T z₁).2 - v₀E) := by
      rw [← map_sub,
        T.continuousLinearMapAt_apply_of_mem ℝ (show z₁.1 ∈ T.baseSet from hz₁_ch) z₁.2]
    have hle := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((fderiv ℝ u_ρ (φ z₁.1)).le_opNorm ((T z₁).2 - v₀E)))
    have hmul := mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := φ z₁.1) hu_ρ_lip) (norm_nonneg ((T z₁).2 - v₀E))
    have hvel : ((K_u * C : ℝ≥0) : ℝ) * ‖(T z₁).2 - v₀E‖ < ε / 8 := hz₁U.2.2.2
    linarith
  have hLz₀ : |L z₁ - L z₀| < ε / 8 := hz₁U.2.1
  linarith [(abs_lt.mp hLz₀).1, min_le_left (ε / 8) (mU * (ε / 8) / 2)]

/-- **Inclusion of the Mather set in the tangent-bundle Aubry set:**
`matherSet I H ⊆ aubrySet I H`. -/
theorem matherSet_subset_aubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] :
    matherSet I H ⊆ aubrySet I H := by
  rw [matherSet_def]
  exact closure_minimal
    (iUnion₂_subset fun μ hμ ↦ matherMeasure_support_subset_aubrySet hH_cont hH_conv hH_sup hμ)
    (isClosed_aubrySet hH_cont hH_conv hH_sup)

/-- Nonnegativity of Mather's symmetrized Peierls pseudometric `matherQuotientDist`. -/
theorem matherQuotientDist_nonneg {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y : M) : 0 ≤ matherQuotientDist I H x y := by
  rw [matherQuotientDist_apply]
  linarith [peierlsBarrier_triangle hH_cont hH_conv hH_sup x y x,
    peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup x]

/-- Triangle inequality for Mather's symmetrized Peierls pseudometric `matherQuotientDist`. -/
theorem matherQuotientDist_triangle {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y z : M) :
    matherQuotientDist I H x z ≤ matherQuotientDist I H x y + matherQuotientDist I H y z := by
  simp only [matherQuotientDist_apply]
  linarith [peierlsBarrier_triangle hH_cont hH_conv hH_sup x y z,
    peierlsBarrier_triangle hH_cont hH_conv hH_sup z y x]

/-- Diagonal vanishing of `matherQuotientDist` characterizes `projectedAubrySet`. -/
theorem matherQuotientDist_self_eq_zero_iff {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x : M) : matherQuotientDist I H x x = 0 ↔ x ∈ projectedAubrySet I H := by
  have hnn := peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup x
  rw [matherQuotientDist_apply, mem_projectedAubrySet_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any pair with `matherQuotientDist I H x y = 0` has both endpoints in
`projectedAubrySet I H`. -/
theorem mem_projectedAubrySet_of_matherQuotientDist_eq_zero {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_conv : IsFiberConvexHamiltonian I H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) {x y : M}
    (hxy : matherQuotientDist I H x y = 0) :
    x ∈ projectedAubrySet I H ∧ y ∈ projectedAubrySet I H := by
  rw [matherQuotientDist_apply] at hxy
  have hx := peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup x
  have hy := peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup y
  have tx := peierlsBarrier_triangle hH_cont hH_conv hH_sup x y x
  have ty := peierlsBarrier_triangle hH_cont hH_conv hH_sup y x y
  exact ⟨mem_projectedAubrySet_iff.mpr (by linarith), mem_projectedAubrySet_iff.mpr (by linarith)⟩

/-- Reflexivity of `matherQuotientSet I H` on `projectedAubrySet I H`. -/
theorem matherQuotientSet_refl {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {x : M} (hx : x ∈ projectedAubrySet I H) : (x, x) ∈ matherQuotientSet I H :=
  ⟨hx, hx, (matherQuotientDist_self_eq_zero_iff hH_cont hH_conv hH_sup x).mpr hx⟩

/-- Transitivity of `matherQuotientSet I H`. -/
theorem matherQuotientSet_trans {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {x y z : M} (hxy : (x, y) ∈ matherQuotientSet I H)
    (hyz : (y, z) ∈ matherQuotientSet I H) : (x, z) ∈ matherQuotientSet I H := by
  refine ⟨hxy.1, hyz.2.1, le_antisymm ?_ (matherQuotientDist_nonneg hH_cont hH_conv hH_sup x z)⟩
  linarith [matherQuotientDist_triangle hH_cont hH_conv hH_sup x y z, hxy.2.2, hyz.2.2]

/-- **Mather–Aubry–Mañé inclusion synthesis:** bundles the tangent-bundle and projected
inclusions `matherSet ⊆ aubrySet ⊆ maneSet` and `projectedMatherSet ⊆ projectedAubrySet ⊆
projectedManeSet`, projection compatibility, and compactness of `matherSet` and `aubrySet`. -/
theorem matherAubry_inclusions
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] :
    matherSet I H ⊆ aubrySet I H ∧ aubrySet I H ⊆ maneSet I H ∧
      projectedMatherSet I H ⊆ projectedAubrySet I H ∧
      projectedAubrySet I H ⊆ projectedManeSet I H ∧
      Bundle.TotalSpace.proj '' aubrySet I H ⊆ projectedAubrySet I H ∧
      Bundle.TotalSpace.proj '' maneSet I H ⊆ projectedManeSet I H ∧
      IsCompact (matherSet I H) ∧ IsCompact (aubrySet I H) :=
  ⟨matherSet_subset_aubrySet hH_cont hH_conv hH_sup,
    aubrySet_subset_maneSet hH_cont hH_conv hH_sup,
    projectedMatherSet_subset_projectedAubrySet hH_cont hH_conv hH_sup,
    projectedAubrySet_subset_projectedManeSet hH_cont hH_conv hH_sup,
    fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ hz.1, fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ hz.1,
    isCompact_matherSet hH_cont hH_conv hH_sup, isCompact_aubrySet hH_cont hH_conv hH_sup⟩

end AubryManeMatherProperties

/-! ### Non-vacuity and strict-inclusion witnesses -/

section Witnesses

private lemma fenchelLagrangian_half_norm_sq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (V : M → ℝ) (z : TangentBundle I M) :
    fenchelLagrangianBundle I (fun w : CotangentBundle I M ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V w.1) z =
      (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + V z.1 := by
  rw [fenchelLagrangianBundle_apply]
  have hle : ∀ p : TangentSpace I z.1 →L[ℝ] ℝ,
      p z.2 - ((1 / 2 : ℝ) * ‖p‖ ^ 2 - V z.1) ≤ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + V z.1 := fun p ↦ by
    have hp := (le_abs_self (p z.2)).trans ((Real.norm_eq_abs _).symm.trans_le (p.le_opNorm z.2))
    nlinarith [sq_nonneg (‖p‖ - ‖z.2‖)]
  have hbdd : BddAbove (Set.range fun p : TangentSpace I z.1 →L[ℝ] ℝ ↦
      p z.2 - ((1 / 2 : ℝ) * ‖p‖ ^ 2 - V z.1)) := ⟨_, by rintro _ ⟨p, rfl⟩; exact hle p⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨p, hp⟩ ↦ hp ▸ hle p) ?_
  by_cases hz : z.2 = 0
  · refine (le_csSup hbdd ⟨0, rfl⟩).trans_eq' (by simp [hz])
  obtain ⟨q, hqn, hqa⟩ := exists_dual_vector ℝ z.2 (norm_ne_zero_iff.mpr hz)
  refine (le_csSup hbdd ⟨‖z.2‖ • q, rfl⟩).trans_eq' ?_; dsimp only
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hqn, mul_one, smul_apply, smul_eq_mul, hqa,
    RCLike.ofReal_real_eq_id, id_eq, ← sq]; ring

private lemma isFiberConvexHamiltonian_half_norm_sq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (V : M → ℝ) :
    IsFiberConvexHamiltonian I (fun w : CotangentBundle I M ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V w.1) :=
  fun x ↦ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
    have h := (isFiberConvexHamiltonian_half_norm_sq I x).2 (mem_univ p) (mem_univ q) ha hb hab
    dsimp only at h ⊢; simp only [smul_eq_mul] at h ⊢
    nlinarith [show a * V x + b * V x = V x by rw [← add_mul, hab, one_mul]]⟩

private lemma isFiberSuperlinearHamiltonian_half_norm_sq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} {B : ℝ} (hB : 0 ≤ B) (hV : ∀ x : M, V x ≤ B) :
    IsFiberSuperlinearHamiltonian I
      (fun w : CotangentBundle I M ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V w.1) := fun K ↦
  ⟨max 1 (2 * (max K 0 + B)), lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz ↦ by
    have h1 : 1 ≤ ‖z.2‖ := (le_max_left _ _).trans hz
    have h2 : 2 * (max K 0 + B) ≤ ‖z.2‖ := (le_max_right _ _).trans hz
    dsimp only; nlinarith [norm_nonneg z.2, le_max_left K 0, le_max_right K 0, hV z.1]⟩

private lemma dirac_zero_mem_matherSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace (TangentBundle I M)]
    [BorelSpace (TangentBundle I M)] [T2Space (TangentBundle I M)]
    {H : CotangentBundle I M → ℝ} (x₀ : M) (hL0 : fenchelLagrangianBundle I H
      (TotalSpace.mk' E x₀ (0 : TangentSpace I x₀)) + criticalValue I H = 0) :
    TotalSpace.mk' E x₀ (0 : TangentSpace I x₀) ∈ matherSet I H := by
  let z₀ : TangentBundle I M := TotalSpace.mk' E x₀ (0 : TangentSpace I x₀)
  have hmather : IsMatherMeasure I H (diracProba z₀) :=
    ⟨isClosedMeasure_dirac_zero x₀, integrable_dirac (f := fenchelLagrangianBundle I H) (by simp),
      by change ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H) ∂Measure.dirac z₀ = 0
         rw [integral_dirac, hL0]⟩
  have hsupp : z₀ ∈ (diracProba z₀ : Measure (TangentBundle I M)).support := by
    change z₀ ∈ (Measure.dirac z₀).support; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.mp hU
    exact (lt_of_lt_of_le zero_lt_one (by rw [Measure.dirac_apply' _ hVopen.measurableSet,
      Set.indicator_of_mem hzV, Pi.one_apply])).trans_le (measure_mono hVU)
  rw [matherSet_def]; exact subset_closure (mem_iUnion₂.mpr ⟨_, hmather, hsupp⟩)

private lemma peierlsBarrier_ge_of_barrier
    {S : Type*} [MetricSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
    [IsManifold (𝓡 1) ∞ S] [CompactSpace S] [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 1) x)]
    [IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : S ↦ TangentSpace (𝓡 1) x)] [IsRiemannianManifold (𝓡 1) S]
    {H : CotangentBundle (𝓡 1) S → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian (𝓡 1) H) (hH_sup : IsFiberSuperlinearHamiltonian (𝓡 1) H)
    (hcrit : criticalValue (𝓡 1) H = 0) {f : S → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y : S, |f x - f y| ≤ dist x y)
    (hL_nn : ∀ z : TangentBundle (𝓡 1) S, 0 ≤ fenchelLagrangianBundle (𝓡 1) H z)
    {x₀ : S} {a b δ : ℝ} (hδ : 0 < δ) (hba : b < a) (hx₀ : f x₀ ≤ b)
    (hL_low : ∀ z : TangentBundle (𝓡 1) S, f z.1 ≤ a →
      (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + δ ≤ fenchelLagrangianBundle (𝓡 1) H z) :
    min δ (Real.sqrt (2 * δ) * (a - b)) ≤ peierlsBarrier (𝓡 1) H x₀ x₀ := by
  let L := fenchelLagrangianBundle (𝓡 1) H
  have hL_cont : Continuous L := continuous_fenchelLagrangianBundle hH_cont hH_sup
  rw [peierlsBarrier_apply, Filter.liminf_eq]
  refine le_csSup (isCoboundedUnder_ge_minimalAction_add_criticalValue
    hH_cont hH_conv hH_sup x₀ x₀) (eventually_atTop.mpr ⟨1, fun T hT1 ↦ ?_⟩)
  rw [hcrit, zero_mul, add_zero, minimalAction_apply]
  refine le_csInf (nonempty_curveAction_set hL_cont (one_pos.trans_le hT1) x₀ x₀) ?_
  rintro _ ⟨γ, hγ_adm, hγ0, hγT, rfl⟩
  have hγ_cont : ContinuousOn γ (Icc 0 T) := by
    have h := hγ_adm.1.continuousOn'; rwa [uIcc_of_le (zero_le_one.trans hT1)] at h
  by_cases hall : ∀ s ∈ Icc 0 T, f (γ s) ≤ a
  · refine (min_le_left _ _).trans ((le_mul_of_one_le_right hδ.le hT1).trans ?_)
    rw [curveAction_apply]
    have hm := intervalIntegral.integral_mono_on (zero_le_one.trans hT1)
      (intervalIntegrable_const (c := δ)) hγ_adm.2 fun s hs ↦
        (hL_low (curveVelocityLift (𝓡 1) γ s) (by rw [curveVelocityLift_proj]; exact hall s hs))
          |>.trans' (by rw [curveVelocityLift_snd]; exact le_add_of_nonneg_left (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans_eq' (mul_comm _ _)
  · push Not at hall; obtain ⟨s₀, hs₀, hs₀_gt⟩ := hall
    let A : Set ℝ := {s ∈ Icc 0 T | a ≤ f (γ s)}
    have hA_closed : IsClosed A := (hf_cont.continuousOn.comp hγ_cont
      fun _ _ ↦ mem_univ _).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hA_bdd : BddBelow A := ⟨0, fun _ h ↦ h.1.1⟩; let t₁ := sInf A
    have ht₁_mem : t₁ ∈ A := hA_closed.csInf_mem ⟨s₀, hs₀, hs₀_gt.le⟩ hA_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
      have ha_le : a ≤ f (γ 0) := h0 ▸ ht₁_mem.2; rw [hγ0] at ha_le; linarith
    have hadm₁ := isActionAdmissibleOn_mono hγ_adm <| by
      rw [uIcc_of_le ht₁_pos.le, uIcc_of_le (zero_le_one.trans hT1)]
      exact Icc_subset_Icc le_rfl ht₁_mem.1.2
    have hadm₂ := isActionAdmissibleOn_mono hγ_adm <| by
      rw [uIcc_of_le ht₁_mem.1.2, uIcc_of_le (zero_le_one.trans hT1)]
      exact Icc_subset_Icc ht₁_pos.le le_rfl
    have hsplit : curveAction (𝓡 1) L γ 0 T =
        curveAction (𝓡 1) L γ 0 t₁ + curveAction (𝓡 1) L γ t₁ T := by
      simp only [curveAction_apply]
      exact (intervalIntegral.integral_add_adjacent_intervals hadm₁.2 hadm₂.2).symm
    have hact₂_nn : 0 ≤ curveAction (𝓡 1) L γ t₁ T := by
      rw [curveAction_apply]; exact intervalIntegral.integral_nonneg ht₁_mem.1.2 fun _ _ ↦ hL_nn _
    have hIoo_le : ∀ s ∈ Ioo 0 t₁, f (γ s) ≤ a := fun s hs ↦ by
      by_contra hlt; exact absurd (csInf_le hA_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩,
        (not_le.mp hlt).le⟩) (not_le.mpr hs.2)
    have hae_speed : ∀ᵐ s ∂(volume.restrict (Ioc 0 t₁)),
        Real.sqrt (2 * δ) * ‖curveVelocity (𝓡 1) γ s‖ ≤ L (curveVelocityLift (𝓡 1) γ s) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun s hs ↦ ?_
      have hlow := hL_low (curveVelocityLift (𝓡 1) γ s)
        (by rw [curveVelocityLift_proj]; exact hIoo_le s hs)
      change _ ≤ L (curveVelocityLift (𝓡 1) γ s) at hlow
      rw [show ‖(curveVelocityLift (𝓡 1) γ s).2‖ = ‖curveVelocity (𝓡 1) γ s‖ by
        rw [curveVelocityLift_apply]] at hlow
      have hsq : Real.sqrt (2 * δ) ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (‖curveVelocity (𝓡 1) γ s‖ - Real.sqrt (2 * δ))]
    have hact₁_ge : Real.sqrt (2 * δ) * (a - b) ≤ curveAction (𝓡 1) L γ 0 t₁ := by
      have hdist_comp : a - b ≤ dist (γ 0) (γ t₁) :=
        (show a - b ≤ f (γ t₁) - f (γ 0) by rw [hγ0]; linarith [ht₁_mem.2]).trans
          ((le_abs_self _).trans (dist_comm (γ t₁) (γ 0) ▸ hf_lip (γ t₁) (γ 0)))
      have hmon : ∫ s in (0 : ℝ)..t₁, Real.sqrt (2 * δ) * ‖curveVelocity (𝓡 1) γ s‖ ≤
          curveAction (𝓡 1) L γ 0 t₁ := by
        rw [curveAction_apply, intervalIntegral.integral_of_le ht₁_pos.le,
          intervalIntegral.integral_of_le ht₁_pos.le]
        exact integral_mono_ae
          ((hadm₁.1.intervalIntegrable_norm_curveVelocity (I := 𝓡 1)).1.const_mul _)
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁_pos.le |>.mp hadm₁.2) hae_speed
      rw [intervalIntegral.integral_const_mul] at hmon
      exact (mul_le_mul_of_nonneg_left (hdist_comp.trans
        (dist_le_integral_norm_curveVelocity (I := 𝓡 1) ht₁_pos.le hadm₁.1))
        (Real.sqrt_nonneg _)).trans hmon
    refine (min_le_right _ _).trans ?_; linarith

section CircleWitness

private local instance instCircleFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

private local instance instCirclePreconnected : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
  isPreconnected_iff_preconnectedSpace.1 <| IsConnected.isPreconnected <| isConnected_sphere
    (by norm_num [← Module.finrank_eq_rank, Complex.finrank_real_complex]) (0 : ℂ) zero_le_one

private local instance instCircleCompact : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

private local instance instCircleMetricSpace : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)

private local instance instCirclePseudoMetricSpace :
    PseudoMetricSpace (Metric.sphere (0 : ℂ) 1) := instCircleMetricSpace.toPseudoMetricSpace

private local instance instCircleEMetricSpace : EMetricSpace (Metric.sphere (0 : ℂ) 1) :=
  instCircleMetricSpace.toEMetricSpace

private local instance instCirclePseudoEMetricSpace :
    PseudoEMetricSpace (Metric.sphere (0 : ℂ) 1) := instCircleMetricSpace.toPseudoEMetricSpace

private local instance instCircleIsRiemannianManifold :
    IsRiemannianManifold (𝓡 1) (Metric.sphere (0 : ℂ) 1) := ⟨fun _ _ ↦ rfl⟩

private local instance instCircleTangentBundleMeasurable :
    MeasurableSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) := borel _

private local instance instCircleTangentBundleBorel :
    BorelSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) := ⟨rfl⟩

private lemma circle_dist_le (x y : Metric.sphere (0 : ℂ) 1) : dist (x : ℂ) (y : ℂ) ≤ dist x y := by
  rw [dist_edist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top x y) <|
    ((Subtype.edist_eq x y).symm.trans_le (TauCeti.edist_le_riemannianEDist_sphere x y)).trans_eq
      (instCircleIsRiemannianManifold.out x y).symm

private lemma norm_mfderiv_circle_re (x : Metric.sphere (0 : ℂ) 1)
    {L : TangentSpace (𝓡 1) x →L[ℝ] ℝ}
    (hL : L = mfderiv (𝓡 1) 𝓘(ℝ) (fun y : Metric.sphere (0 : ℂ) 1 ↦ y.1.re) x) :
    ‖L‖ = |x.1.im| := by
  let S : Type := Metric.sphere (0 : ℂ) 1
  have hcoe_cd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : S → ℂ) := contMDiff_coe_sphere
  have hre : ∀ v : TangentSpace (𝓡 1) x, L v = (mvfderiv (𝓡 1) ((↑) : S → ℂ) x v).re := fun v ↦
    have hm : mfderiv (𝓡 1) 𝓘(ℝ) (fun y : S ↦ y.1.re) x =
        Complex.reCLM ∘L mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : S → ℂ) x :=
      (Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x
        (hcoe_cd.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    (congrArg (fun M : TangentSpace (𝓡 1) x →L[ℝ] ℝ ↦ M v) (hL.trans hm)).trans
      (congrArg Complex.re (mvfderiv_apply_eq_mfderiv_apply ((↑) : S → ℂ) x v).symm)
  have hx_sq : x.1.re ^ 2 + x.1.im ^ 2 = 1 := by
    have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v ↦ ?_) ?_
  · rw [Real.norm_eq_abs, hre v]; set w := mvfderiv (𝓡 1) ((↑) : S → ℂ) x v
    have horth : x.1.re * w.re + x.1.im * w.im = 0 := by
      have h := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) x v
      change inner ℝ (x : ℂ) w = 0 at h; rw [Complex.inner, Complex.mul_re] at h
      simp only [Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at h; linarith
    have hws : w.re ^ 2 + w.im ^ 2 = ‖v‖ ^ 2 := by
      have h := congrArg (· ^ 2) (TauCeti.norm_tangentSpace_sphere x v).symm
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
    have hsq_eq : w.re ^ 2 = (‖v‖ * |x.1.im|) ^ 2 := by
      have h2 : w.re * x.1.re = -(x.1.im * w.im) := by linarith [horth]
      calc w.re ^ 2 = w.re ^ 2 * (x.1.re ^ 2 + x.1.im ^ 2) := by rw [hx_sq, mul_one]
        _ = (w.re * x.1.re) ^ 2 + w.re ^ 2 * x.1.im ^ 2 := by ring
        _ = (-(x.1.im * w.im)) ^ 2 + w.re ^ 2 * x.1.im ^ 2 := by rw [h2]
        _ = (w.re ^ 2 + w.im ^ 2) * x.1.im ^ 2 := by ring
        _ = (‖v‖ * |x.1.im|) ^ 2 := by rw [hws, mul_pow, sq_abs]
    exact le_of_sq_le_sq ((sq_abs _).le.trans (by rw [hsq_eq, mul_comm]))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  · let u_perp : ℂ := Complex.I * x.1
    have hu_orth : u_perp ∈ (ℝ ∙ (x : ℂ))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; simp [u_perp, Complex.inner]; ring
    let v₁ : TangentSpace (𝓡 1) x := (TauCeti.sphereTangentEquiv x).symm ⟨u_perp, hu_orth⟩
    have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, u_perp, mem_sphere_zero_iff_norm.1 x.2]
    have hv₁_val : mvfderiv (𝓡 1) ((↑) : S → ℂ) x v₁ = u_perp :=
      (mvfderiv_apply_eq_mfderiv_apply ((↑) : S → ℂ) x v₁).trans
        ((TauCeti.coe_sphereTangentEquiv_apply x v₁).symm.trans (congrArg Subtype.val
          ((TauCeti.sphereTangentEquiv x).apply_symm_apply ⟨u_perp, hu_orth⟩)))
    have hnorm_v₁ : ‖L v₁‖ ≤ ‖L‖ := by simpa [hv₁_norm] using L.le_opNorm v₁
    rw [Real.norm_eq_abs, hre v₁, hv₁_val] at hnorm_v₁; simpa [u_perp] using hnorm_v₁

private lemma witness_doubleWell_circle :
    let S : Type := Metric.sphere (0 : ℂ) 1
    let x₀ : S := ⟨1, by simp⟩; let x₁ : S := ⟨-1, by simp⟩; let x₂ : S := ⟨Complex.I, by simp⟩
    let H₃ : CotangentBundle (𝓡 1) S → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - z.1.1.im ^ 2
    Continuous H₃ ∧ IsFiberConvexHamiltonian (𝓡 1) H₃ ∧ IsFiberSuperlinearHamiltonian (𝓡 1) H₃ ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ (0 : TangentSpace (𝓡 1) x₀) ∈
        matherSet (𝓡 1) H₃ ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₁ (0 : TangentSpace (𝓡 1) x₁) ∈
        matherSet (𝓡 1) H₃ ∧
      0 < matherQuotientDist (𝓡 1) H₃ x₀ x₁ ∧ (x₀, x₁) ∉ matherQuotientSet (𝓡 1) H₃ ∧
      ∃ γ : ℝ → S, x₂ = γ 0 ∧ IsSemiStaticCurve (𝓡 1) H₃ γ ∧ ¬ IsStaticCurve (𝓡 1) H₃ γ ∧
        x₂ ∈ projectedManeSet (𝓡 1) H₃ ∧ x₂ ∉ projectedAubrySet (𝓡 1) H₃ ∧
        curveVelocityLift (𝓡 1) γ 0 ∈ maneSet (𝓡 1) H₃ ∧
        curveVelocityLift (𝓡 1) γ 0 ∉ aubrySet (𝓡 1) H₃ := by
  let S : Type := Metric.sphere (0 : ℂ) 1
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ⊤ (EuclideanSpace ℝ (Fin 1))
      (fun x : S ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have _ := instContRiem.of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)
  have _ := instContRiem.toIsContinuousRiemannianBundle
  have : IsManifold (𝓡 1) ∞ S := IsManifold.of_le (n := ⊤) le_top
  have : T2Space (TangentBundle (𝓡 1) S) := TauCeti.FiberBundle.t2Space_totalSpace
  let x₀ : S := ⟨1, by simp⟩; let x₁ : S := ⟨-1, by simp⟩; let x₂ : S := ⟨Complex.I, by simp⟩
  let V₃ : S → ℝ := fun x ↦ x.1.im ^ 2
  let H₃ : CotangentBundle (𝓡 1) S → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - V₃ z.1
  have hcoe_cd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : S → ℂ) := contMDiff_coe_sphere
  have hcoe_cont : Continuous ((↑) : S → ℂ) := hcoe_cd.continuous
  have hre_cd : ContMDiff (𝓡 1) 𝓘(ℝ) 1 (fun x : S ↦ x.1.re) :=
    (Complex.reCLM.contDiff.contMDiff.comp hcoe_cd).of_le (by simp)
  have hH₃_cont : Continuous H₃ := (continuous_const.mul
    ((TauCeti.CotangentBundle.continuous_norm_snd (I := 𝓡 1) (M := S)).pow 2)).sub
    (((Complex.continuous_im.comp hcoe_cont).pow 2).comp (FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (fun x : S ↦ TangentSpace (𝓡 1) x →L[ℝ] ℝ)))
  have hH₃_conv := isFiberConvexHamiltonian_half_norm_sq_sub (𝓡 1) V₃
  have hH₃_sup : IsFiberSuperlinearHamiltonian (𝓡 1) H₃ :=
    isFiberSuperlinearHamiltonian_half_norm_sq_sub (𝓡 1) (B := 1) zero_le_one fun x ↦ by
      have h1 := (Complex.abs_im_le_norm x.1).trans_eq (mem_sphere_zero_iff_norm.1 x.2)
      simpa [V₃, sq_abs] using sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  let uPos : S → ℝ := fun x ↦ Real.sqrt 2 * x.1.re
  let uNeg : S → ℝ := fun x ↦ -Real.sqrt 2 * x.1.re
  have huPos_cd : ContMDiff (𝓡 1) 𝓘(ℝ) 1 uPos := contMDiff_const.mul hre_cd
  have hsol_const : ∀ c : ℝ, c ^ 2 = 2 →
      IsStationaryHJSolution (𝓡 1) H₃ 0 (fun y : S ↦ c * y.1.re) := fun c hc ↦
    (isStationaryHJSolution_iff_of_contMDiff (φ := fun y : S ↦ c * y.1.re)
      (contMDiff_const.mul hre_cd)).mpr fun x ↦ by
      let L₀ : TangentSpace (𝓡 1) x →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ) (fun y : S ↦ y.1.re) x
      have hmf : (mfderiv (𝓡 1) 𝓘(ℝ) (fun y : S ↦ c * y.1.re) x :
          TangentSpace (𝓡 1) x →L[ℝ] ℝ) = c • L₀ :=
        (((hre_cd x).mdifferentiableAt one_ne_zero).hasMFDerivAt.const_smul c).mfderiv
      dsimp only [H₃, V₃]; rw [hmf, norm_smul, Real.norm_eq_abs, norm_mfderiv_circle_re x rfl,
        mul_pow, sq_abs, sq_abs, hc]; ring
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsol_uPos : IsStationaryHJSolution (𝓡 1) H₃ 0 uPos := hsol_const (Real.sqrt 2) hr2
  have hsol_uNeg : IsStationaryHJSolution (𝓡 1) H₃ 0 uNeg :=
    hsol_const (-Real.sqrt 2) (by rw [neg_sq]; exact hr2)
  have hcrit₃ : criticalValue (𝓡 1) H₃ = 0 :=
    criticalValue_eq_of_isStationaryHJSolution (I := 𝓡 1) hH₃_cont hH₃_sup hsol_uPos
  have hm_pt : ∀ x : S, x.1.im = 0 →
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x (0 : TangentSpace (𝓡 1) x) ∈
        matherSet (𝓡 1) H₃ := fun x hx ↦ dirac_zero_mem_matherSet x <| by
    rw [show H₃ = fun w : CotangentBundle (𝓡 1) S ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V₃ w.1 from rfl,
      fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₃, hcrit₃]; simp [V₃, hx]
  have hm₃₀ := hm_pt x₀ (by simp [x₀]); have hm₃₁ := hm_pt x₁ (by simp [x₁])
  have hqd₃_pos : 0 < matherQuotientDist (𝓡 1) H₃ x₀ x₁ := by
    have h1 := sub_le_peierlsBarrier_of_isStationaryHJSubsolution hH₃_cont hH₃_conv hH₃_sup
      (hcrit₃ ▸ hsol_uNeg.1) x₀ x₁
    have h2 := sub_le_peierlsBarrier_of_isStationaryHJSubsolution hH₃_cont hH₃_conv hH₃_sup
      (hcrit₃ ▸ hsol_uPos.1) x₁ x₀
    have hu1 : uNeg x₁ - uNeg x₀ = 2 * Real.sqrt 2 := by simp [uNeg, x₀, x₁]; ring
    have hu2 : uPos x₀ - uPos x₁ = 2 * Real.sqrt 2 := by simp [uPos, x₀, x₁]; ring
    rw [matherQuotientDist_apply]; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hx₂_not_aubry₃ : x₂ ∉ projectedAubrySet (𝓡 1) H₃ := by
    rw [mem_projectedAubrySet_iff]
    have hge := peierlsBarrier_ge_of_barrier hH₃_cont hH₃_conv hH₃_sup hcrit₃
      (f := fun x : S ↦ -x.1.im) (Complex.continuous_im.comp hcoe_cont).neg
      (fun x y ↦ by
        have h1 : |-x.1.im - -y.1.im| = |(y.1 - x.1).im| := by rw [Complex.sub_im]; congr 1; ring
        exact h1.symm ▸ ((Complex.abs_im_le_norm (y.1 - x.1)).trans_eq
          (by rw [← dist_eq_norm, dist_comm])).trans (circle_dist_le x y))
      (fun z ↦ by
        rw [show fenchelLagrangianBundle (𝓡 1) H₃ z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + V₃ z.1 from
          fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₃ z]; positivity)
      (x₀ := x₂) (a := (-1 / 2 : ℝ)) (b := -1) (δ := 1 / 4) (by norm_num) (by norm_num)
      (by simp [x₂]) fun z hz ↦ by
        have hL := fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₃ z
        have hsq : (1 / 4 : ℝ) ≤ z.1.1.im ^ 2 := by
          nlinarith [show (1 / 2 : ℝ) ≤ z.1.1.im by linarith]
        dsimp only [H₃, V₃] at hL ⊢; rw [hL]; linarith
    have hmin_pos : 0 < min (1 / 4 : ℝ) (Real.sqrt (2 * (1 / 4)) * (-1 / 2 - -1)) :=
      lt_min (by norm_num) (mul_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num))
    linarith
  let γC : ℝ → ℂ := fun t ↦ ⟨Real.tanh (Real.sqrt 2 * t), (Real.cosh (Real.sqrt 2 * t))⁻¹⟩
  have h1sub : ∀ t : ℝ, Real.tanh (Real.sqrt 2 * t) ^ 2 +
      (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 = 1 := fun t ↦ by
    have h := Real.one_sub_tanh_sq (Real.sqrt 2 * t); rw [one_div, ← inv_pow] at h; linarith
  have hγC_sphere : ∀ t : ℝ, γC t ∈ Metric.sphere (0 : ℂ) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg (γC t)), Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]; dsimp only [γC]; rw [h1sub t, Real.sqrt_one]
  let γ : ℝ → S := Set.codRestrict γC (Metric.sphere (0 : ℂ) 1) hγC_sphere
  have hγ0 : x₂ = γ 0 := Subtype.ext <| Complex.ext (by simp [γ, γC, x₂]) (by simp [γ, γC, x₂])
  have hγC_eq : γC = fun t ↦ Real.tanh (Real.sqrt 2 * t) • (1 : ℂ) +
      (Real.cosh (Real.sqrt 2 * t))⁻¹ • Complex.I := funext fun t ↦ by
    apply Complex.ext <;> simp only [γC, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  have hγ_cd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 γ :=
    (((Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)).smul_const (1 : ℂ)).add
      (((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv
        fun t ↦ (Real.cosh_pos _).ne').smul_const Complex.I)).contMDiff.congr
      (fun t ↦ congrFun hγC_eq t) |>.codRestrict_sphere (n := 1) hγC_sphere
  have hγC_deriv : ∀ t : ℝ, HasDerivAt γC ((Real.sqrt 2 / Real.cosh (Real.sqrt 2 * t) ^ 2) •
      (1 : ℂ) + (-Real.sqrt 2 * Real.tanh (Real.sqrt 2 * t) *
        (Real.cosh (Real.sqrt 2 * t))⁻¹) • Complex.I) t := fun t ↦ by
    have harg := (hasDerivAt_id t).const_mul (Real.sqrt 2) |>.congr_deriv (mul_one _)
    have ht := (Real.hasDerivAt_tanh (Real.sqrt 2 * t)).comp t harg
    have hc := (Real.hasDerivAt_inv_cosh (Real.sqrt 2 * t)).comp t harg
    rw [hγC_eq]; refine ((ht.smul_const (1 : ℂ)).add (hc.smul_const Complex.I)).congr_deriv ?_
    congr 1; · congr 1; ring
    · congr 1; ring
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity (𝓡 1) γ t‖ = Real.sqrt 2 * (γC t).im := fun t ↦ by
    have heq_vel := (TauCeti.Manifold.hasDerivAt_comp_curve ((hcoe_cd (γ t)).mdifferentiableAt
      (by simp)) (TauCeti.Manifold.hasMFDerivAt_curveVelocity
      ((hγ_cd t).mdifferentiableAt one_ne_zero))).unique (hγC_deriv t)
    rw [TauCeti.norm_tangentSpace_sphere (γ t) (curveVelocity (𝓡 1) γ t), heq_vel]
    set d := (Real.sqrt 2 / Real.cosh (Real.sqrt 2 * t) ^ 2) • (1 : ℂ) + (-Real.sqrt 2 *
      Real.tanh (Real.sqrt 2 * t) * (Real.cosh (Real.sqrt 2 * t))⁻¹) • Complex.I
    have hd_re : d.re = Real.sqrt 2 / Real.cosh (Real.sqrt 2 * t) ^ 2 := by
      simp only [d, Complex.add_re, Complex.smul_re, Complex.one_re, Complex.I_re, smul_eq_mul,
        mul_one, mul_zero, add_zero]
    have hd_im : d.im =
        -Real.sqrt 2 * Real.tanh (Real.sqrt 2 * t) * (Real.cosh (Real.sqrt 2 * t))⁻¹ := by
      simp only [d, Complex.add_im, Complex.smul_im, Complex.one_im, Complex.I_im, smul_eq_mul,
        mul_zero, mul_one, zero_add]
    have hd_sq : ‖d‖ ^ 2 = (Real.sqrt 2 * (γC t).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hd_re, hd_im]; dsimp only [γC]
      calc (Real.sqrt 2 / Real.cosh (Real.sqrt 2 * t) ^ 2) ^ 2 +
            (-Real.sqrt 2 * Real.tanh (Real.sqrt 2 * t) * (Real.cosh (Real.sqrt 2 * t))⁻¹) ^ 2
          = Real.sqrt 2 ^ 2 * (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 *
              ((Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 + Real.tanh (Real.sqrt 2 * t) ^ 2) := by
            rw [div_eq_mul_inv, ← inv_pow]; ring
        _ = (Real.sqrt 2 * (Real.cosh (Real.sqrt 2 * t))⁻¹) ^ 2 := by
            rw [add_comm, h1sub t, mul_one, mul_pow]
    rw [← Real.sqrt_sq (norm_nonneg d), hd_sq,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (inv_pos.2 (Real.cosh_pos _)).le)]
  have hL_γ : ∀ t : ℝ, fenchelLagrangianBundle (𝓡 1) H₃ (curveVelocityLift (𝓡 1) γ t) =
      2 * (γC t).im ^ 2 := fun t ↦ by
    rw [fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₃, curveVelocityLift_snd,
      curveVelocityLift_proj]
    change (1 / 2 : ℝ) * ‖curveVelocity (𝓡 1) γ t‖ ^ 2 + (γC t).im ^ 2 = 2 * (γC t).im ^ 2
    rw [hγ_speed t, mul_pow, hr2]; ring
  have huPos_γ_deriv : ∀ t : ℝ, HasDerivAt (uPos ∘ γ) (2 * (γC t).im ^ 2) t := fun t ↦ by
    refine (((Real.hasDerivAt_tanh (Real.sqrt 2 * t)).comp t (by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)).congr_deriv
      ?_
    dsimp only [γC]; rw [one_div, ← inv_pow]
    linear_combination (Real.cosh (Real.sqrt 2 * t))⁻¹ ^ 2 * hr2
  have hγ_adm : ∀ a b : ℝ, a ≤ b →
      IsActionAdmissibleOn (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H₃) γ a b := fun a b hab ↦
    let ⟨_, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t _ ↦
      let ⟨r, hr, C, hL⟩ := TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
        (hγ_cd t)
      ⟨C, ball t r, nhdsWithin_le_nhds (ball_mem_nhds t hr), hL⟩
    isActionAdmissibleOn_of_lipschitzOnWith (continuous_fenchelLagrangianBundle hH₃_cont hH₃_sup)
      hab hLip
  have hγ_cal : IsGlobalCalibratedCurve (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H₃)
      (criticalValue (𝓡 1) H₃) uPos γ := isGlobalCalibratedCurve_iff.2 fun a b hab ↦ by
    refine ⟨hγ_adm a b hab, ?_⟩; rw [curveAction_apply, hcrit₃, zero_mul, add_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ huPos_γ_deriv t)
      (by simpa only [hL_γ] using (hγ_adm a b hab).2)
    simpa only [hL_γ, Function.comp_apply] using hftc.symm
  have hγ_semi : IsSemiStaticCurve (𝓡 1) H₃ γ :=
    hγ_cal.isSemiStaticCurve hH₃_cont hH₃_conv hH₃_sup (hcrit₃ ▸ hsol_uPos.1)
  have hx₂_mane : x₂ ∈ projectedManeSet (𝓡 1) H₃ :=
    mem_projectedManeSet_iff.2 ⟨γ, hγ_semi, hγ0.symm⟩
  have hvel_mane : curveVelocityLift (𝓡 1) γ 0 ∈ maneSet (𝓡 1) H₃ := by
    refine ⟨by rw [curveVelocityLift_proj, ← hγ0]; exact hx₂_mane, uPos, hcrit₃ ▸ hsol_uPos.1,
      le_antisymm (clarkeDirectionalDeriv_le_fenchelLagrangian_add hH₃_cont hH₃_conv hH₃_sup
        (hcrit₃ ▸ hsol_uPos.1) _) ?_⟩
    obtain ⟨_, hK⟩ := huPos_cd.lipschitz_of_compact
    let p₀ : TangentSpace (𝓡 1) (γ 0) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ) uPos (γ 0)
    have hp₀ : HasMFDerivAt (𝓡 1) 𝓘(ℝ) uPos (γ 0) p₀ :=
      ((huPos_cd (γ 0)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hle := le_clarkeDirectionalDeriv_of_hasMFDerivAt hK
      (z := TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) (γ 0) (curveVelocity (𝓡 1) γ 0)) hp₀
    have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve ((huPos_cd (γ 0)).mdifferentiableAt
      one_ne_zero) (TauCeti.Manifold.hasMFDerivAt_curveVelocity
        ((hγ_cd 0).mdifferentiableAt one_ne_zero))
    have heq_d : p₀ (curveVelocity (𝓡 1) γ 0) = 2 * (γC 0).im ^ 2 :=
      (mvfderiv_apply_eq_mfderiv_apply uPos (γ 0) (curveVelocity (𝓡 1) γ 0)).symm.trans
        (hcomp.unique (huPos_γ_deriv 0))
    dsimp only at hle; rw [heq_d, ← hL_γ 0, ← curveVelocityLift_apply] at hle
    rw [hcrit₃, add_zero]; exact hle
  exact ⟨hH₃_cont, hH₃_conv, hH₃_sup, hm₃₀, hm₃₁, hqd₃_pos, fun h ↦ hqd₃_pos.ne' h.2.2,
    γ, hγ0, hγ_semi, fun hstat ↦ hx₂_not_aubry₃ (hγ0 ▸ hstat.mem_projectedAubrySet hH₃_cont
      hH₃_conv hH₃_sup 0), hx₂_mane, hx₂_not_aubry₃, hvel_mane,
    fun hmem ↦ hx₂_not_aubry₃ (by
      have h := hmem.1; rw [curveVelocityLift_proj, ← hγ0] at h; exact h)⟩

/-- Concrete non-vacuity and strict-inclusion witness on `S¹ = Metric.sphere (0 : ℂ) 1` unifying
free kinetic flow (`H₁`), single-well pendulum (`H₂`), and double-well heteroclinic (`H₃`):
1. `H₁(x, p) = (1/2)‖p‖^2`: `(x₀, 0) ∈ matherSet`, `v₀ ≠ 0 → (x₀, v₀) ∉ maneSet`,
   `manePotential H₁ x y = 0`, `matherQuotientDist H₁ x y = 0`, and backward calibrated curves;
2. `H₂(x, p) = (1/2)‖p‖^2 - (1 - x.1.re)`: `(1, 0) ∈ matherSet`, `-1 ∉ projectedAubrySet`,
   and `(-1, 0) ∉ aubrySet`;
3. `H₃(x, p) = (1/2)‖p‖^2 - x.1.im^2`: `(1, 0), (-1, 0) ∈ matherSet`,
   `0 < matherQuotientDist H₃ 1 (-1)` (`(1, -1) ∉ matherQuotientSet`), and the heteroclinic `γ`
   through `I` is semi-static (`I ∈ projectedManeSet`, `curveVelocityLift (𝓡 1) γ 0 ∈ maneSet`)
   while `I ∉ projectedAubrySet`, `curveVelocityLift (𝓡 1) γ 0 ∉ aubrySet`, and `¬ IsStaticCurve`
   (witnessing `aubrySet ⊊ maneSet` and `projectedAubrySet ⊊ projectedManeSet`). -/
theorem aubry_mane_peierls_witness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ⊤ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ⊤ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M) (_ : Nonempty M)
      (_ : MeasurableSpace (TangentBundle (𝓡 1) M)) (_ : BorelSpace (TangentBundle (𝓡 1) M))
      (H₁ H₂ H₃ : CotangentBundle (𝓡 1) M → ℝ) (x₀ x₁ x₂ : M)
      (v₀ : TangentSpace (𝓡 1) x₀) (γ : ℝ → M),
      Continuous H₁ ∧ IsFiberConvexHamiltonian (𝓡 1) H₁ ∧
        IsFiberSuperlinearHamiltonian (𝓡 1) H₁ ∧
      Continuous H₂ ∧ IsFiberConvexHamiltonian (𝓡 1) H₂ ∧
        IsFiberSuperlinearHamiltonian (𝓡 1) H₂ ∧
      Continuous H₃ ∧ IsFiberConvexHamiltonian (𝓡 1) H₃ ∧
        IsFiberSuperlinearHamiltonian (𝓡 1) H₃ ∧
      v₀ ≠ 0 ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀
        (0 : TangentSpace (𝓡 1) x₀) ∈ matherSet (𝓡 1) H₁ ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀ ∉ maneSet (𝓡 1) H₁ ∧
      (∀ x y : M, manePotential (𝓡 1) H₁ x y = 0 ∧ matherQuotientDist (𝓡 1) H₁ x y = 0 ∧
        (x, y) ∈ matherQuotientSet (𝓡 1) H₁) ∧
      (∀ x : M, ∃ γ₁ : ℝ → M, γ₁ 0 = x ∧
        IsBackwardCalibratedCurve (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H₁)
          (criticalValue (𝓡 1) H₁) (fun _ ↦ 0) γ₁) ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀
        (0 : TangentSpace (𝓡 1) x₀) ∈ matherSet (𝓡 1) H₂ ∧
      x₁ ∉ projectedAubrySet (𝓡 1) H₂ ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₁
        (0 : TangentSpace (𝓡 1) x₁) ∉ aubrySet (𝓡 1) H₂ ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀
        (0 : TangentSpace (𝓡 1) x₀) ∈ matherSet (𝓡 1) H₃ ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₁
        (0 : TangentSpace (𝓡 1) x₁) ∈ matherSet (𝓡 1) H₃ ∧
      0 < matherQuotientDist (𝓡 1) H₃ x₀ x₁ ∧
      (x₀, x₁) ∉ matherQuotientSet (𝓡 1) H₃ ∧
      x₂ = γ 0 ∧ IsSemiStaticCurve (𝓡 1) H₃ γ ∧ ¬ IsStaticCurve (𝓡 1) H₃ γ ∧
      x₂ ∈ projectedManeSet (𝓡 1) H₃ ∧ x₂ ∉ projectedAubrySet (𝓡 1) H₃ ∧
      curveVelocityLift (𝓡 1) γ 0 ∈ maneSet (𝓡 1) H₃ ∧
      curveVelocityLift (𝓡 1) γ 0 ∉ aubrySet (𝓡 1) H₃ := by
  let S : Type := Metric.sphere (0 : ℂ) 1
  let x₀ : S := ⟨1, by simp⟩; let x₁ : S := ⟨-1, by simp⟩; let x₂ : S := ⟨Complex.I, by simp⟩
  have hne : Nonempty S := ⟨x₀⟩
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ⊤ (EuclideanSpace ℝ (Fin 1))
      (fun x : S ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have _ := instContRiem.of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)
  have _ := instContRiem.toIsContinuousRiemannianBundle
  have : IsManifold (𝓡 1) ∞ S := IsManifold.of_le (n := ⊤) le_top
  have : T2Space (TangentBundle (𝓡 1) S) := TauCeti.FiberBundle.t2Space_totalSpace
  have hcoe_cont : Continuous ((↑) : S → ℂ) :=
    (contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : S → ℂ)).continuous
  have hmf0 : ∀ x : S, (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x
      (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : S ↦ (0 : ℝ)) x) : CotangentBundle (𝓡 1) S) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x 0 := fun x ↦
    CotangentBundle.ext rfl fun v ↦ by rw [(hasMFDerivAt_const (0 : ℝ) x).mfderiv]; rfl
  let H₁ : CotangentBundle (𝓡 1) S → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  let V₂ : S → ℝ := fun x ↦ 1 - x.1.re
  let H₂ : CotangentBundle (𝓡 1) S → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - V₂ z.1
  let H₃ : CotangentBundle (𝓡 1) S → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - z.1.1.im ^ 2
  have hH₁_cont : Continuous H₁ := continuous_const.mul
    ((TauCeti.CotangentBundle.continuous_norm_snd (I := 𝓡 1) (M := S)).pow 2)
  have hH₁_conv := isFiberConvexHamiltonian_half_norm_sq (𝓡 1) (M := S)
  have hH₁_sup := isFiberSuperlinearHamiltonian_half_norm_sq (𝓡 1) (M := S)
  have hH₂_cont : Continuous H₂ := hH₁_cont.sub
    ((continuous_const.sub (Complex.continuous_re.comp hcoe_cont)).comp (FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (fun x : S ↦ TangentSpace (𝓡 1) x →L[ℝ] ℝ)))
  have hH₂_conv := isFiberConvexHamiltonian_half_norm_sq_sub (𝓡 1) V₂
  have hH₂_sup : IsFiberSuperlinearHamiltonian (𝓡 1) H₂ :=
    isFiberSuperlinearHamiltonian_half_norm_sq_sub (𝓡 1) (B := 2) (by norm_num) fun x ↦ by
      have h1 := (Complex.abs_re_le_norm x.1).trans_eq (mem_sphere_zero_iff_norm.1 x.2)
      dsimp only [V₂]; linarith [(abs_le.mp h1).1]
  have hm_zero : ∀ (V : S → ℝ) (x : S),
      criticalValue (𝓡 1) (fun w : CotangentBundle (𝓡 1) S ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V w.1) =
        0 → V x = 0 → TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x (0 : TangentSpace (𝓡 1) x) ∈
        matherSet (𝓡 1) (fun w : CotangentBundle (𝓡 1) S ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V w.1) :=
    fun V x hcr hVx ↦ dirac_zero_mem_matherSet x <| by
      rw [fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V, hcr, hVx]; simp
  let e := trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) x₀
  let u₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let v₀ : TangentSpace (𝓡 1) x₀ := e.symmL ℝ x₀ u₁
  have hv₀_ne : v₀ ≠ 0 := fun h ↦
    (fun h0 ↦ by simpa [u₁] using congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) h0) <| by
      simpa [v₀, e.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x₀) u₁]
        using congrArg (e.continuousLinearMapAt ℝ x₀) h
  have hsol₁ : IsStationaryHJSolution (𝓡 1) H₁ 0 (fun _ ↦ 0) :=
    (isStationaryHJSolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by rw [hmf0 x]; simp [H₁]
  have hcrit₁ : criticalValue (𝓡 1) H₁ = 0 :=
    criticalValue_eq_of_isStationaryHJSolution (I := 𝓡 1) hH₁_cont hH₁_sup hsol₁
  have hm₁ : TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ (0 : TangentSpace (𝓡 1) x₀) ∈
      matherSet (𝓡 1) H₁ :=
    have hH₁_eq : H₁ = fun w : CotangentBundle (𝓡 1) S ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - (0 : ℝ) :=
      funext fun _ ↦ by simp [H₁]
    hH₁_eq ▸ hm_zero (fun _ ↦ 0) x₀ (hH₁_eq ▸ hcrit₁) rfl
  have hnot_mane₁ : TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀ ∉ maneSet (𝓡 1) H₁ := by
    intro hmem; obtain ⟨-, u, hu, hcl⟩ := mem_maneSet_iff.mp hmem
    have hcb : coercivityBound (𝓡 1) H₁ (criticalValue (𝓡 1) H₁) = 0 := by
      rw [coercivityBound_apply, hcrit₁]
      have hset : {r : ℝ | ∃ z : CotangentBundle (𝓡 1) S, H₁ z ≤ 0 ∧ ‖z.2‖ = r} = {0} := by
        ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun ⟨z, hz, hr⟩ ↦ hr ▸ sq_eq_zero_iff.mp (le_antisymm (by dsimp [H₁] at hz; linarith)
          (sq_nonneg _)), fun hr ↦ ⟨TotalSpace.mk' _ x₀ 0, by simp [H₁], by simp [hr]⟩⟩
      rw [hset, csSup_singleton]
    have hD_le := (le_abs_self _).trans (clarkeDirectionalDeriv_le_mul_norm
      (lipschitzWith_coercivityBound_of_isStationaryHJSubsolution hH₁_sup hu)
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀))
    rw [hcb, Real.toNNReal_zero, NNReal.coe_zero, zero_mul] at hD_le
    have hL_val : fenchelLagrangianBundle (𝓡 1) H₁
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀) = (1 / 2 : ℝ) * ‖v₀‖ ^ 2 := by
      simpa [H₁] using fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) (fun _ : S ↦ (0 : ℝ))
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ v₀)
    rw [hcl, hL_val, hcrit₁, add_zero] at hD_le; linarith [sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)]
  have hpeierls₁ : ∀ x y : S, peierlsBarrier (𝓡 1) H₁ x y = 0 := fun x y ↦ by
    have hlow := sub_le_peierlsBarrier_of_isStationaryHJSubsolution hH₁_cont hH₁_conv hH₁_sup
      (hcrit₁ ▸ hsol₁.1) x y
    rw [sub_self] at hlow; refine le_antisymm ?_ hlow
    have hL₁_cont := continuous_fenchelLagrangianBundle hH₁_cont hH₁_sup
    have hL₁_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH₁_cont hH₁_sup
    rw [peierlsBarrier_apply, Filter.liminf_eq]
    refine csSup_le ⟨0, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩ fun b hb ↦ ?_
    · have hsub := (sub_le_manePotential_of_isStationaryHJSubsolution hH₁_cont hH₁_conv hH₁_sup
        (hcrit₁ ▸ hsol₁.1) x y).trans (manePotential_le_minimalAction_add hH₁_cont hH₁_conv
        hH₁_sup (one_pos.trans_le ht) x y)
      simpa only [sub_self, hcrit₁, zero_mul, add_zero] using hsub
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let T : ℝ := max 1 ((dist x y ^ 2 + 1) / ε)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hb; let t₀ : ℝ := max T N
      have ht₀ : 0 < t₀ := one_pos.trans_le ((le_max_left _ _).trans (le_max_left T N))
      have hgeo := minimalAction_le_geodesic_bound hL₁_cont hL₁_sup ht₀ (x := x) (y := y)
        (M_L := (1 / 2 : ℝ) * (dist x y / t₀) ^ 2) fun z hz ↦ by
          have hL := fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) (fun _ : S ↦ (0 : ℝ)) z
          rw [show H₁ = fun w : CotangentBundle (𝓡 1) S ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - (0 : ℝ) from
            funext fun _ ↦ by simp [H₁], hL, add_zero]
          exact mul_le_mul_of_nonneg_left (sq_le_sq' (by
            linarith [norm_nonneg z.2, div_nonneg (dist_nonneg (x := x) (y := y)) ht₀.le]) hz)
            (by norm_num)
      have h2 : dist x y ^ 2 + 1 ≤ t₀ * ε :=
        (div_le_iff₀ hε).1 ((le_max_right _ _).trans (le_max_left T N))
      have hmul : t₀ * ((1 / 2 : ℝ) * (dist x y / t₀) ^ 2) ≤ ε := by
        rw [show t₀ * ((1 / 2 : ℝ) * (dist x y / t₀) ^ 2) = dist x y ^ 2 / (2 * t₀) by
          field_simp [ht₀.ne'], div_le_iff₀ (by positivity)]; nlinarith
      have hb_le := hN t₀ (le_max_right T N); rw [hcrit₁, zero_mul, add_zero] at hb_le; linarith
  have hquot₁ : ∀ x y : S, manePotential (𝓡 1) H₁ x y = 0 ∧
      matherQuotientDist (𝓡 1) H₁ x y = 0 ∧ (x, y) ∈ matherQuotientSet (𝓡 1) H₁ := fun x y ↦ by
    have hlow := sub_le_manePotential_of_isStationaryHJSubsolution hH₁_cont hH₁_conv hH₁_sup
      (hcrit₁ ▸ hsol₁.1) x y; rw [sub_self] at hlow
    have hmp0 := le_antisymm
      ((manePotential_le_peierlsBarrier hH₁_cont hH₁_conv hH₁_sup x y).trans_eq (hpeierls₁ x y))
      hlow
    have hqd0 : matherQuotientDist (𝓡 1) H₁ x y = 0 := by
      rw [matherQuotientDist_apply, hpeierls₁ x y, hpeierls₁ y x, add_zero]
    exact ⟨hmp0, hqd0, mem_projectedAubrySet_iff.mpr (hpeierls₁ x x),
      mem_projectedAubrySet_iff.mpr (hpeierls₁ y y), hqd0⟩
  have hback₁ : ∀ x : S, ∃ γ₁ : ℝ → S, γ₁ 0 = x ∧
      IsBackwardCalibratedCurve (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H₁)
        (criticalValue (𝓡 1) H₁) (fun _ ↦ 0) γ₁ :=
    ((isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve
      hH₁_cont hH₁_conv hH₁_sup).mp (hcrit₁.symm ▸ hsol₁)).2
  have hsub₂ : IsStationaryHJSubsolution (𝓡 1) H₂ 0 (fun _ ↦ 0) :=
    (isStationaryHJSubsolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
      rw [hmf0 x]; dsimp only [H₂, V₂]; simp only [norm_zero, zero_pow two_ne_zero, mul_zero,
        zero_sub]
      linarith [(abs_le.mp ((Complex.abs_re_le_norm x.1).trans_eq
        (mem_sphere_zero_iff_norm.1 x.2))).2]
  have hcrit₂ : criticalValue (𝓡 1) H₂ = 0 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨μ, hμ, _, _, hμ_int, _, _⟩ :=
        exists_isClosedMeasure_integral_fenchelLagrangian_eq_neg_criticalValue
          hH₂_cont hH₂_conv hH₂_sup
      linarith [neg_le_integral_fenchelLagrangian_of_isClosedMeasure hH₂_cont hH₂_conv hH₂_sup
        hsub₂ hμ hμ_int]
    · obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH₂_cont hH₂_sup
      have hint := neg_le_integral_fenchelLagrangian_of_isClosedMeasure hH₂_cont hH₂_conv hH₂_sup
        hu.1 (isClosedMeasure_dirac_zero x₀) (integrable_dirac (by simp))
      have hL0 := fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₂
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ 0)
      change -criticalValue (𝓡 1) H₂ ≤
        ∫ z, fenchelLagrangianBundle (𝓡 1) H₂ z ∂Measure.dirac _ at hint
      rw [integral_dirac, show H₂ = fun w : CotangentBundle (𝓡 1) S ↦
        (1 / 2 : ℝ) * ‖w.2‖ ^ 2 - V₂ w.1 from rfl, hL0] at hint
      simp only [V₂, x₀, norm_zero, zero_pow two_ne_zero, mul_zero, Complex.one_re, sub_self,
        add_zero] at hint; linarith
  have hm₂ : TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₀ (0 : TangentSpace (𝓡 1) x₀) ∈
      matherSet (𝓡 1) H₂ := hm_zero V₂ x₀ hcrit₂ (by simp [V₂, x₀])
  have hx₁_not_aubry₂ : x₁ ∉ projectedAubrySet (𝓡 1) H₂ := by
    rw [mem_projectedAubrySet_iff]
    have hge := peierlsBarrier_ge_of_barrier hH₂_cont hH₂_conv hH₂_sup hcrit₂
      (f := fun x : S ↦ x.1.re) (Complex.continuous_re.comp hcoe_cont)
      (fun x y ↦ ((Complex.abs_re_le_norm (x.1 - y.1)).trans_eq (by simp [dist_eq_norm])).trans
        (circle_dist_le x y))
      (fun z ↦ by
        rw [show fenchelLagrangianBundle (𝓡 1) H₂ z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + V₂ z.1 from
          fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₂ z]
        have h1 := (Complex.abs_re_le_norm z.1.1).trans_eq (mem_sphere_zero_iff_norm.1 z.1.2)
        dsimp only [V₂]; linarith [(abs_le.mp h1).2, sq_nonneg ‖z.2‖])
      (x₀ := x₁) (a := (0 : ℝ)) (b := -1) (δ := 1) one_pos (by norm_num) (by simp [x₁])
      fun z _ ↦ by
        rw [show fenchelLagrangianBundle (𝓡 1) H₂ z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + V₂ z.1 from
          fenchelLagrangian_half_norm_sq_sub (I := 𝓡 1) V₂ z]; dsimp only [V₂]; linarith
    have hmin_pos : 0 < min (1 : ℝ) (Real.sqrt (2 * 1) * (0 - -1)) :=
      lt_min one_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num))
    linarith
  have hz₁_not_aubry₂ : TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x₁
      (0 : TangentSpace (𝓡 1) x₁) ∉ aubrySet (𝓡 1) H₂ := fun h ↦ hx₁_not_aubry₂ h.1
  obtain ⟨hH₃_cont, hH₃_conv, hH₃_sup, hm₃₀, hm₃₁, hqd₃_pos, hnot_quot₃, γ, hγ0, hγ_semi,
      hγ_not_stat, hx₂_mane, hx₂_not_aubry₃, hvel_mane, hvel_not_aubry⟩ :=
    witness_doubleWell_circle
  exact ⟨S, instCircleMetricSpace, inferInstance, inferInstance, inferInstance, instContRiem,
    instCircleIsRiemannianManifold, inferInstance, hne, inferInstance, inferInstance, H₁, H₂, H₃,
    x₀, x₁, x₂, v₀, γ, hH₁_cont, hH₁_conv, hH₁_sup, hH₂_cont, hH₂_conv, hH₂_sup, hH₃_cont,
    hH₃_conv, hH₃_sup, hv₀_ne, hm₁, hnot_mane₁, hquot₁, hback₁, hm₂, hx₁_not_aubry₂,
    hz₁_not_aubry₂, hm₃₀, hm₃₁, hqd₃_pos, hnot_quot₃, hγ0, hγ_semi, hγ_not_stat, hx₂_mane,
    hx₂_not_aubry₃, hvel_mane, hvel_not_aubry⟩

end CircleWitness

end Witnesses

end Dynamics

end
