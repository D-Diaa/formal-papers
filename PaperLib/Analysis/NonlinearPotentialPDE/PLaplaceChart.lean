/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceRegularity

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceLinearized
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Test Equivalence and Chart Pullback for Gradient-Dependent `p`-Laplace Equations

Develops the weak formulation, smooth test-function equivalence, and basis-aligned Euclidean chart
pullback for `C^1` weak solutions of `-Δ_p v = F(v, ‖∇v‖)` on an open subset `Ω` of a
boundaryless smooth Riemannian manifold.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.IsWeakPLaplaceGradSolOn`
  (+ `isWeakPLaplaceGradSolOn_def`, `isWeakPLaplaceGradSolOn_iff`,
  `IsWeakPLaplaceGradSolOn.mono`, `isWeakPLaplaceGradSolOn_const_of_eq_zero`,
  `eq_zero_of_isWeakPLaplaceGradSolOn_const`, `IsWeakPLaplaceGradSolOn.isWeakPLaplaceSolOn`,
  `isWeakPLaplaceSolOn_iff_isWeakPLaplaceGradSolOn`).
* `PaperLib.Analysis.NonlinearPotentialPDE.isWeakPLaplaceGradSolOn_iff_contMDiff_infty`:
  equivalence between testing against compactly supported `C^1` test functions and compactly
  supported `C^∞` test functions (`1 ≤ p`).
* `PaperLib.Analysis.NonlinearPotentialPDE.`
  `exists_chart_weakMetricPLaplace_of_isWeakPLaplaceGradSolOn`:
  local Euclidean chart pullback of the Riemannian metric, volume density, gradient norm, weak
  equation on concentric balls, and pointwise coordinate divergence formula for `pLaplaceBeltrami`.
-/

public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace PaperLib.Analysis.NonlinearPotentialPDE
open TauCeti TauCeti.Manifold TauCeti.PDE

/-! ### 1. Weak Gradient-Dependent `p`-Laplace Solutions on Open Subsets -/

section WeakPLaplaceGradSolOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M]
  [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A `C^1` function `v : M → ℝ` is a weak solution of `-Δ_p v = F(v, ‖∇v‖)` on `Ω ⊆ M` if for
every compactly supported `C^1` test function `ψ : M → ℝ` with `tsupport ψ ⊆ Ω`, both the flux
pairing and reaction pairing are integrable on `Ω` and satisfy the weak divergence identity with
respect to the Riemannian volume measure. -/
def IsWeakPLaplaceGradSolOn (p : ℝ) (F : ℝ → ℝ → ℝ) (Ω : Set M) (v : M → ℝ) : Prop :=
  ContMDiffOn I 𝓘(ℝ) 1 v Ω ∧
  ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    IntegrableOn (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x))
      Ω (riemannianVolume I M) ∧
    IntegrableOn (fun x ↦ F (v x) ‖mgradient I v x‖ * ψ x) Ω (riemannianVolume I M) ∧
    ∫ x in Ω, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x) ∂riemannianVolume I M =
      ∫ x in Ω, F (v x) ‖mgradient I v x‖ * ψ x ∂riemannianVolume I M

/-- Definitional unfolding of `IsWeakPLaplaceGradSolOn`. -/
theorem isWeakPLaplaceGradSolOn_def (p : ℝ) (F : ℝ → ℝ → ℝ) (Ω : Set M) (v : M → ℝ) :
    IsWeakPLaplaceGradSolOn I p F Ω v = (ContMDiffOn I 𝓘(ℝ) 1 v Ω ∧
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        IntegrableOn (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x))
          Ω (riemannianVolume I M) ∧
        IntegrableOn (fun x ↦ F (v x) ‖mgradient I v x‖ * ψ x) Ω (riemannianVolume I M) ∧
        ∫ x in Ω, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)
            ∂riemannianVolume I M =
          ∫ x in Ω, F (v x) ‖mgradient I v x‖ * ψ x ∂riemannianVolume I M) := by rfl

/-- Definitional characterization of `IsWeakPLaplaceGradSolOn`. -/
@[grind =]
theorem isWeakPLaplaceGradSolOn_iff (p : ℝ) (F : ℝ → ℝ → ℝ) (Ω : Set M) (v : M → ℝ) :
    IsWeakPLaplaceGradSolOn I p F Ω v ↔ ContMDiffOn I 𝓘(ℝ) 1 v Ω ∧
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        IntegrableOn (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x))
          Ω (riemannianVolume I M) ∧
        IntegrableOn (fun x ↦ F (v x) ‖mgradient I v x‖ * ψ x) Ω (riemannianVolume I M) ∧
        ∫ x in Ω, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)
            ∂riemannianVolume I M =
          ∫ x in Ω, F (v x) ‖mgradient I v x‖ * ψ x ∂riemannianVolume I M := by rfl

/-- Every gradient-dependent weak solution with `F s _ = h s` satisfies
`TauCeti.Manifold.IsWeakPLaplaceSolOn`. -/
theorem IsWeakPLaplaceGradSolOn.isWeakPLaplaceSolOn {p : ℝ} {h : ℝ → ℝ} {Ω : Set M}
    {v : M → ℝ} (hv : IsWeakPLaplaceGradSolOn I p (fun s _ ↦ h s) Ω v) :
    TauCeti.Manifold.IsWeakPLaplaceSolOn I p h Ω v :=
  (TauCeti.Manifold.isWeakPLaplaceSolOn_iff I p h Ω v).mpr
    ⟨hv.1, fun ψ hψ hψc hψs ↦ (hv.2 ψ hψ hψc hψs).2.2⟩

/-- Any constant `c` with `F c 0 = 0` is a weak solution of `-Δ_p v = F(v, ‖∇v‖)`. -/
theorem isWeakPLaplaceGradSolOn_const_of_eq_zero {p c : ℝ} {F : ℝ → ℝ → ℝ} {Ω : Set M}
    (hc : F c 0 = 0) : IsWeakPLaplaceGradSolOn I p F Ω (Function.const M c) :=
  ⟨contMDiffOn_const, fun _ _ _ _ ↦ by
    rw [show Function.const M c = fun _ ↦ c from rfl]
    simp [mgradient_const, hc]⟩

/-- If a constant `c` is a weak solution on a nonempty open `Ω`, then `F c 0 = 0`. -/
theorem eq_zero_of_isWeakPLaplaceGradSolOn_const [T2Space M] [I.Boundaryless] {p c : ℝ}
    {F : ℝ → ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hv : IsWeakPLaplaceGradSolOn I p F Ω (Function.const M c)) : F c 0 = 0 :=
  TauCeti.Manifold.eq_zero_of_isWeakPLaplaceSolOn_const I (p := p) (c := c) (h := fun s ↦ F s 0)
    hΩ hne <| (TauCeti.Manifold.isWeakPLaplaceSolOn_iff ..).mpr ⟨hv.1, fun ψ hψ hψc hψs ↦ by
      simpa [show Function.const M c = fun _ ↦ c from rfl, mgradient_const] using
        (hv.2 ψ hψ hψc hψs).2.2⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_eq_zero_of_notMem_tsupport {g : M → ℝ} {x : M} (hx : x ∉ tsupport g) :
    mgradient I g x = 0 := by
  rw [mgradient_def, (notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans mvfderiv_zero]
  exact LinearIsometryEquiv.map_zero _

private lemma setIntegral_weak_eq_full_of_tsupport {p : ℝ} {G₀ v ψ : M → ℝ} {U : Set M}
    (hsupp : tsupport ψ ⊆ U) :
    (∫ x in U, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x) ∂riemannianVolume I M =
      ∫ x in U, G₀ x * ψ x ∂riemannianVolume I M) ↔
    (∫ x, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x) ∂riemannianVolume I M =
      ∫ x, G₀ x * ψ x ∂riemannianVolume I M) := by
  have hz : ∀ x ∉ U, ψ x = 0 ∧ mgradient I ψ x = 0 := fun x hx ↦
    ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm),
      mgradient_eq_zero_of_notMem_tsupport I fun hm ↦ hx (hsupp hm)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [(hz x hx).2, inner_zero_right],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [(hz x hx).1, mul_zero]]

private lemma setIntegral_weak_eq_of_tsupport_subset {p : ℝ} {G₀ v ψ : M → ℝ} {U W : Set M}
    (hU : tsupport ψ ⊆ U) (hW : tsupport ψ ⊆ W)
    (h : ∫ x in U, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)
        ∂riemannianVolume I M = ∫ x in U, G₀ x * ψ x ∂riemannianVolume I M) :
    ∫ x in W, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x) ∂riemannianVolume I M =
      ∫ x in W, G₀ x * ψ x ∂riemannianVolume I M :=
  (setIntegral_weak_eq_full_of_tsupport I hW).mpr
    ((setIntegral_weak_eq_full_of_tsupport I hU).mp h)
end WeakPLaplaceGradSolOn

/-- A weak solution of `-Δ_p v = F(v, ‖∇v‖)` on `Ω` restricts to any subset `Ω' ⊆ Ω`. -/
theorem IsWeakPLaplaceGradSolOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℝ} {F : ℝ → ℝ → ℝ}
    {Ω Ω' : Set M} {v : M → ℝ} (hv : IsWeakPLaplaceGradSolOn I p F Ω v) (hsub : Ω' ⊆ Ω) :
    IsWeakPLaplaceGradSolOn I p F Ω' v :=
  ⟨hv.1.mono hsub, fun ψ hψ hψc hψs ↦
    have h := hv.2 ψ hψ hψc (hψs.trans hsub)
    ⟨h.1.mono_set hsub, h.2.1.mono_set hsub,
      setIntegral_weak_eq_of_tsupport_subset I (hψs.trans hsub) hψs h.2.2⟩⟩

/-! ### 2. Basis-Aligned Coordinate Metric, Volume Bridge, and Divergence Bridge -/

section CoordMetric
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
private abbrev stdVec {m : ℕ} (i : Fin (m + 1)) : Euc m := EuclideanSpace.single i (1 : ℝ)
private lemma eq_sum_stdVec {m : ℕ} (ξ : Euc m) : ξ = ∑ i : Fin (m + 1), ξ i • stdVec i := by
  ext j; simp [stdVec, Finset.sum_apply, Pi.single_apply]
private lemma gradient_apply_eq_fderiv_stdVec {m : ℕ} {g : Euc m → ℝ} {y : Euc m}
    (hg : DifferentiableAt ℝ g y) (i : Fin (m + 1)) : ∇ g y i = fderiv ℝ g y (stdVec i) := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply, stdVec, EuclideanSpace.inner_single_right]; simp
private lemma norm_rpow_eq_sq_rpow_div_two {V : Type*} [SeminormedAddCommGroup V] (u : V)
    (q : ℝ) : ‖u‖ ^ q = (‖u‖ ^ 2) ^ (q / 2) := by
  rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]; congr 1; push_cast; ring

section CoordEquiv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
private def coordEquiv : E ≃L[ℝ] Euc m :=
  (((Module.finBasis ℝ E).reindex (finCongr hm)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm).toContinuousLinearEquiv
private lemma coordEquiv_apply_eq_repr (v : E) (k : Fin (Module.finrank ℝ E)) :
    coordEquiv hm v (finCongr hm k) = (Module.finBasis ℝ E).repr v k := by simp [coordEquiv]
private lemma coordEquiv_finBasis (k : Fin (Module.finrank ℝ E)) :
    coordEquiv hm (Module.finBasis ℝ E k) = stdVec (finCongr hm k) := by
  ext j; conv_lhs => rw [← (finCongr hm).apply_symm_apply j]
  rw [coordEquiv_apply_eq_repr, Module.Basis.repr_self, Finsupp.single_apply,
    show stdVec (finCongr hm k) j = if j = finCongr hm k then 1 else 0 by simp [stdVec]]
  congr 1; exact propext (by rw [Equiv.eq_symm_apply, eq_comm])
private lemma coordEquiv_symm_stdVec (i : Fin (m + 1)) :
    (coordEquiv hm).symm (stdVec i) = Module.finBasis ℝ E ((finCongr hm).symm i) :=
  (coordEquiv hm).injective <| by
    rw [(coordEquiv hm).apply_symm_apply, coordEquiv_finBasis, Equiv.apply_symm_apply]
private lemma tsupport_comp_coordEquiv (g : Euc m → ℝ) :
    tsupport (g ∘ coordEquiv hm) = (coordEquiv hm).symm '' tsupport g := by
  let e := coordEquiv hm
  rw [show g ∘ e = g ∘ e.toHomeomorph from rfl, tsupport_comp_eq_preimage _ e.toHomeomorph]
  ext z; exact ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩,
    fun ⟨y, hy, hyz⟩ ↦ by simpa [e, ← hyz] using hy⟩
end CoordEquiv

section LocalPt
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
private abbrev localPt {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M) (y : Euc m) : M :=
  (extChartAt I α).symm ((coordEquiv hm).symm y)
private abbrev localOrigin {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M) : Euc m :=
  coordEquiv hm (extChartAt I α α)
private abbrev localChartBall {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M) (y₁ : Euc m)
    (r : ℝ) : Set M :=
  (extChartAt I α).source ∩ (extChartAt I α) ⁻¹' ((coordEquiv hm).symm '' ball y₁ r)
private lemma coordEquiv_extChartAt_localPt {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {y : Euc m} (hy : (coordEquiv hm).symm y ∈ (extChartAt I α).target) :
    coordEquiv hm (extChartAt I α (localPt I hm α y)) = y := by
  dsimp only [localPt]; rw [(extChartAt I α).right_inv hy, (coordEquiv hm).apply_symm_apply]
private lemma symm_mem_target_of_subset_image {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {S : Set (Euc m)} (hS : S ⊆ (coordEquiv hm) '' (extChartAt I α).target) {y : Euc m}
    (hy : y ∈ S) : (coordEquiv hm).symm y ∈ (extChartAt I α).target := by
  obtain ⟨z, _, rfl⟩ := hS hy; rwa [(coordEquiv hm).symm_apply_apply]
private lemma localPt_mem_of_subset_image_inter {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {S : Set (Euc m)} {V : Set M}
    (hS : S ⊆ (coordEquiv hm) '' ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' V))
    {y : Euc m} (hy : y ∈ S) : localPt I hm α y ∈ V := by
  obtain ⟨z, ⟨_, hzV⟩, rfl⟩ := hS hy; dsimp only [localPt]; rwa [(coordEquiv hm).symm_apply_apply]
private lemma isOpen_localChartBall {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (y₁ : Euc m) (r : ℝ) : IsOpen (localChartBall I hm α y₁ r) :=
  isOpen_extChartAt_preimage' α ((coordEquiv hm).symm.toHomeomorph.isOpenMap _ isOpen_ball)
private lemma localChartBall_subset_chartSource {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (y₁ : Euc m) (r : ℝ) : localChartBall I hm α y₁ r ⊆ (chartAt H α).source :=
  (extChartAt_source (I := I) (x := α)).symm ▸ inter_subset_left
private lemma image_localChartBall {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {y₁ : Euc m} {r : ℝ}
    (hb : ∀ y ∈ ball y₁ r, (coordEquiv hm).symm y ∈ (extChartAt I α).target) :
    (coordEquiv hm) '' ((extChartAt I α) '' localChartBall I hm α y₁ r) = ball y₁ r := by
  rw [localChartBall, PartialEquiv.image_source_inter_eq',
    PartialEquiv.target_inter_inv_preimage_preimage,
    inter_eq_right.mpr (by rintro _ ⟨y, hy, rfl⟩; exact hb y hy)]; ext y; simp
private lemma localChartBall_subset_of_ball {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {y₁ : Euc m} {r : ℝ} {V : Set M} (hV : ∀ y ∈ ball y₁ r, localPt I hm α y ∈ V) :
    localChartBall I hm α y₁ r ⊆ V := fun x ⟨hxs, y, hy, hye⟩ ↦ by
  rw [show x = localPt I hm α y by dsimp only [localPt]; rw [hye, (extChartAt I α).left_inv hxs]]
  exact hV y hy
private lemma exists_closedBall_subset_chart_inter [I.Boundaryless] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {V : Set M} (hV : IsOpen V) {x : M} (hx : x ∈ V) :
    ∃ r > 0, closedBall (localOrigin I hm x) (2 * r) ⊆
      (coordEquiv hm) '' ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V) := by
  let φ := extChartAt I x; let e := coordEquiv hm
  obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp (e.toHomeomorph.isOpenMap _
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hV))
    (localOrigin I hm x) ⟨φ x, ⟨mem_extChartAt_target x, by
      change φ.symm (φ x) ∈ V; rwa [φ.left_inv (mem_extChartAt_source x)]⟩, rfl⟩
  exact ⟨r₁ / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
private lemma comp_localPt_eventuallyEq {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {x : M} (hx : x ∈ (extChartAt I α).source) (f : M → ℝ) :
    f =ᶠ[𝓝 x] ((fun y ↦ f (localPt I hm α y)) ∘ coordEquiv hm) ∘ extChartAt I α := by
  filter_upwards [(isOpen_extChartAt_source α).mem_nhds hx] with z hz
  change f z = f ((extChartAt I α).symm ((coordEquiv hm).symm (coordEquiv hm (extChartAt I α z))))
  rw [(coordEquiv hm).symm_apply_apply, (extChartAt I α).left_inv hz]
private lemma tsupport_lift_subset_chartBall {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {y₀ : Euc m} {r : ℝ} (hb : ∀ y ∈ ball y₀ r, (coordEquiv hm).symm y ∈ (extChartAt I α).target)
    {gE : Euc m → ℝ} (hgE : tsupport gE ⊆ ball y₀ r) {gM : M → ℝ}
    (hgM : tsupport gM ⊆ (extChartAt I α).symm '' tsupport (gE ∘ coordEquiv hm)) :
    tsupport gM ⊆ localChartBall I hm α y₀ r := fun _ hx ↦ by
  obtain ⟨_, hz, rfl⟩ := hgM hx; rw [tsupport_comp_coordEquiv hm gE] at hz
  obtain ⟨y, hy, rfl⟩ := hz; have hyt := hb y (hgE hy)
  refine ⟨(extChartAt I α).map_target hyt, ?_⟩
  change (extChartAt I α) ((extChartAt I α).symm ((coordEquiv hm).symm y)) ∈
    (coordEquiv hm).symm '' ball y₀ r
  rw [(extChartAt I α).right_inv hyt]; exact ⟨y, hgE hy, rfl⟩
end LocalPt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
local instance instManifoldOne_PLapChart : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
local instance instManifoldTwo_PLapChart : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
local instance instManifoldOneAddOne_PLapChart : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)
local instance instManifoldTopAddOne_PLapChart : IsManifold I ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)
private lemma le_infty_add_one {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) : n + 1 ≤ (∞ : ℕ∞ω) := by
  cases n with | top => exact absurd hn (by simp) | coe a => cases a <;> simp
omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma contDiffOn_comp_localPt {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (α : M) {S : Set (Euc m)} {U : Set M} {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) n f U)
    (hS : ∀ y ∈ S, (coordEquiv hm).symm y ∈ (extChartAt I α).target)
    (hSU : ∀ y ∈ S, localPt I hm α y ∈ U) : ContDiffOn ℝ n (fun y ↦ f (localPt I hm α y)) S := by
  have _ : IsManifold I n M := IsManifold.of_le hn
  have _ : IsManifold I (n + 1) M := IsManifold.of_le (le_infty_add_one hn)
  exact contMDiffOn_iff_contDiffOn.mp <| hf.comp ((contMDiffOn_extChartAt_symm (I := I) (n := n)
    α).comp ((coordEquiv hm).symm.contDiff (n := n)).contDiffOn.contMDiffOn hS) hSU
private lemma addHaar_finBasis_eq_map_coordEquiv {m : ℕ} (hm : Module.finrank ℝ E = m + 1) :
    let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
    let _ : BorelSpace E := extChartAtBorelSpaceE
    (Module.finBasis ℝ E).addHaar = Measure.map (coordEquiv hm).symm volume := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE; dsimp only
  let e := coordEquiv hm; let b := (Module.finBasis ℝ E).reindex (finCongr hm)
  rw [← Module.Basis.addHaar_reindex (Module.finBasis ℝ E) (finCongr hm)]
  change b.addHaar = _; rw [← (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).addHaar_eq_volume,
    ← show b.map e.toLinearEquiv = (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis from
      Module.Basis.eq_of_apply_eq fun i ↦ by simp [b, e, coordEquiv_finBasis],
    ← Module.Basis.map_addHaar b e, Measure.map_map e.symm.continuous.measurable
      e.continuous.measurable]; simp [e]
private lemma setIntegral_riemannianVolume_eq_volume_coord [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source) (hs' : MeasurableSet s) (f : M → F) :
    ∫ x in s, f x ∂riemannianVolume I M = ∫ y in (coordEquiv hm) '' ((extChartAt I α) '' s),
      chartVolumeDensity (I := I) α (localPt I hm α y) • f (localPt I hm α y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE; let e := coordEquiv hm
  rw [setIntegral_riemannianVolume_of_subset hs hs']
  have hmap := e.toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := (Module.finBasis ℝ E).addHaar) (s := e '' ((extChartAt I α) '' s))
    (g := fun y ↦ chartVolumeDensity (I := I) α (localPt I hm α y) • f (localPt I hm α y))
  rw [show e.toHomeomorph ⁻¹' (e '' ((extChartAt I α) '' s)) = (extChartAt I α) '' s by
      ext z; simp [e],
    show Measure.map e.toHomeomorph (Module.finBasis ℝ E).addHaar = volume by
      rw [addHaar_finBasis_eq_map_coordEquiv hm, show (e.toHomeomorph : E → Euc m) = e from rfl,
        Measure.map_map e.continuous.measurable e.symm.continuous.measurable]; simp [e]] at hmap
  simpa only [ContinuousLinearEquiv.coe_toHomeomorph, localPt, show ∀ x : E,
    (coordEquiv hm).symm (e x) = x from fun x ↦ e.symm_apply_apply x] using hmap.symm
private lemma setLIntegral_riemannianVolume_eq_volume_coord [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source)
    (hs' : MeasurableSet s) (f : M → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂riemannianVolume I M = ∫⁻ y in (coordEquiv hm) '' ((extChartAt I α) '' s),
      ENNReal.ofReal (chartVolumeDensity (I := I) α (localPt I hm α y)) *
        f (localPt I hm α y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE; let e := coordEquiv hm
  rw [setLIntegral_riemannianVolume_of_subset hs hs', addHaar_finBasis_eq_map_coordEquiv hm]
  have hemb := e.symm.toHomeomorph.measurableEmbedding
  rw [show (e.symm : Euc m → E) = e.symm.toHomeomorph from rfl, hemb.restrict_map,
    hemb.lintegral_map, show e.symm.toHomeomorph ⁻¹' ((extChartAt I α) '' s) =
      e '' ((extChartAt I α) '' s) by ext y; exact ⟨fun hy ↦ ⟨e.symm y, hy,
      e.apply_symm_apply y⟩, fun ⟨z, hz, hzy⟩ ↦ by simpa [e, ← hzy] using hz⟩]; rfl

section LocalFrame
variable {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
private def localFrame (α : M) (i : Fin (m + 1)) (x : M) : TangentSpace I x :=
  chartLocalFrame (I := I) α ((finCongr hm).symm i) x
private def localGram (α : M) (x : M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (chartGramMatrix (I := I) α x).submatrix (finCongr hm).symm (finCongr hm).symm
private def localInvGram (α : M) (x : M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (chartInvGramMatrix (I := I) α x).submatrix (finCongr hm).symm (finCongr hm).symm
private lemma localInvGram_mul (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) :
    localInvGram (I := I) hm α x * localGram (I := I) hm α x = 1 := by
  ext i j; simp only [localInvGram, localGram, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.one_apply]
  have h := congrFun (congrFun (chartInvGramMatrix_mul_chartGramMatrix (I := I) α
    ((extChartAt_source I α).symm ▸ hx)) ((finCongr hm).symm i)) ((finCongr hm).symm j)
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  exact (Equiv.sum_comp (finCongr hm).symm (fun y ↦ chartInvGramMatrix (I := I) α x
    ((finCongr hm).symm i) y * chartGramMatrix (I := I) α x y ((finCongr hm).symm j))).trans
    (by simpa [Equiv.symm_apply_eq] using h)
private lemma localInvGram_transpose (α : M) (x : M) :
    (localInvGram (I := I) hm α x)ᵀ = localInvGram (I := I) hm α x := by
  have hG : (chartGramMatrix (I := I) α x)ᵀ = chartGramMatrix (I := I) α x := by
    ext k l; simp [chartGramMatrix_apply, real_inner_comm]
  ext i j; simp only [localInvGram, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← Matrix.transpose_apply (chartInvGramMatrix (I := I) α x), chartInvGramMatrix_def,
    Matrix.transpose_nonsing_inv, hG]
private def localCovec (α x : M) (v : TangentSpace I x) : Euc m :=
  WithLp.toLp 2 fun i ↦ inner ℝ v (localFrame (I := I) hm α i x)
private lemma localCovec_zero (α x : M) : localCovec (I := I) hm α x 0 = 0 := by
  ext i; simp [localCovec]
omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_extChartAt_symmL_general (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (w : E) :
    mvfderiv I (extChartAt I α) x ((trivializationAt E (TangentSpace I) α).symmL ℝ x w) = w := by
  have hxs : x ∈ (chartAt H α).source := (extChartAt_source I α).symm ▸ hx
  have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxs
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] E ↦ L ((trivializationAt E
    (TangentSpace I) α).symmL ℝ x w)) (TangentBundle.continuousLinearMapAt_trivializationAt
    hxs).symm).trans ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL hxb w)
private lemma localCovec_mgradient_eq_gradient (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    {f : M → ℝ} {F : Euc m → ℝ} (hF : DifferentiableAt ℝ F (coordEquiv hm (extChartAt I α x)))
    (heq : f =ᶠ[𝓝 x] (F ∘ coordEquiv hm) ∘ extChartAt I α) :
    localCovec (I := I) hm α x (mgradient I f x) = ∇ F (coordEquiv hm (extChartAt I α x)) := by
  have hxs : x ∈ (chartAt H α).source := (extChartAt_source I α).symm ▸ hx
  have hφd := (contMDiffAt_extChartAt' (I := I) (n := 1) hxs).mdifferentiableAt one_ne_zero
  ext i; change inner ℝ (mgradient I f x) (localFrame (I := I) hm α i x) = _
  rw [inner_mgradient, heq.mvfderiv_eq, localFrame, chartLocalFrame_eq_symmL,
    mvfderiv_comp_apply_of_differentiableAt (hF.comp _ (coordEquiv hm).differentiableAt) hφd,
    mvfderiv_extChartAt_symmL_general α hx, (hF.hasFDerivAt.comp (extChartAt I α x)
      (coordEquiv hm).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordEquiv_finBasis, Equiv.apply_symm_apply,
    gradient_apply_eq_fderiv_stdVec hF]
private def localMetricOp (α : M) (y : Euc m) : Euc m →L[ℝ] Euc m :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), localInvGram (I := I) hm α (localPt I hm α y) i j •
    (innerSL ℝ (stdVec j)).smulRight (stdVec i)
private lemma localMetricOp_apply (α : M) (y ξ : Euc m) (i : Fin (m + 1)) :
    localMetricOp (I := I) hm α y ξ i =
      ∑ j : Fin (m + 1), localInvGram (I := I) hm α (localPt I hm α y) i j * ξ j := by
  dsimp only [localMetricOp]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stdVec,
    EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_apply, starRingEnd_apply,
    star_one, one_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq]; simp
private lemma localMetricOp_isSymmetric (α : M) (y : Euc m) :
    (localMetricOp (I := I) hm α y).toLinearMap.IsSymmetric := by
  intro ξ η; rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ContinuousLinearMap.coe_coe, localMetricOp_apply, star_trivial,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.transpose_apply (localInvGram (I := I) hm α _), localInvGram_transpose]; ring
private lemma localCovec_symmL_localMetricOp (α : M) {y : Euc m}
    (hy : (coordEquiv hm).symm y ∈ (extChartAt I α).target) (ξ : Euc m) :
    localCovec (I := I) hm α (localPt I hm α y)
      ((trivializationAt E (TangentSpace I) α).symmL ℝ (localPt I hm α y)
        ((coordEquiv hm).symm (localMetricOp (I := I) hm α y ξ))) = ξ := by
  let x := localPt I hm α y; let T := trivializationAt E (TangentSpace I) α
  have hxs := (extChartAt I α).map_target hy; ext j; set η := localMetricOp (I := I) hm α y ξ
  change inner ℝ (T.symmL ℝ x ((coordEquiv hm).symm η)) (localFrame (I := I) hm α j x) = ξ j
  conv_lhs => rw [eq_sum_stdVec η, map_sum, map_sum, sum_inner]
  have h1 : ∀ i, η i = ∑ k, localInvGram (I := I) hm α x k i * ξ k := fun i ↦ by
    simp only [η, localMetricOp_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.transpose_apply (localInvGram (I := I) hm α x), localInvGram_transpose]
  have h2 := fun k ↦ congrFun (congrFun (localInvGram_mul (I := I) hm α (x := x) hxs) k) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at h2
  calc ∑ i, inner ℝ (T.symmL ℝ x ((coordEquiv hm).symm (η i • stdVec i)))
          (localFrame (I := I) hm α j x)
      = ∑ i, η i * localGram (I := I) hm α x i j := Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, map_smul, real_inner_smul_left, coordEquiv_symm_stdVec,
            ← chartLocalFrame_eq_symmL (I := I) α x ((finCongr hm).symm i)]
          simp [localGram, localFrame, chartGramMatrix_apply]
    _ = ∑ k, ξ k * (∑ i, localInvGram (I := I) hm α x k i * localGram (I := I) hm α x i j) := by
        simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ξ j := by simp [h2]
private lemma symmL_localMetricOp_localCovec (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) α).symmL ℝ x ((coordEquiv hm).symm
      (localMetricOp (I := I) hm α (coordEquiv hm (extChartAt I α x))
        (localCovec (I := I) hm α x v))) = v := by
  let T := trivializationAt E (TangentSpace I) α
  have hxb : x ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hx
  refine InnerProductSpace.ext_inner_right_basis
    (T.basisAt ((Module.finBasis ℝ E).reindex (finCongr hm)) hxb) fun j ↦ ?_
  have hcov := localCovec_symmL_localMetricOp (I := I) hm α
    (y := coordEquiv hm (extChartAt I α x))
    (by rw [(coordEquiv hm).symm_apply_apply]; exact (extChartAt I α).map_source hx)
    (localCovec (I := I) hm α x v)
  rw [show localPt I hm α (coordEquiv hm (extChartAt I α x)) = x by
    dsimp only [localPt]; rw [(coordEquiv hm).symm_apply_apply, (extChartAt I α).left_inv hx]]
    at hcov
  rw [show (T.basisAt ((Module.finBasis ℝ E).reindex (finCongr hm)) hxb) j = localFrame (I := I)
    hm α j x by simp [T, localFrame, TauCeti.Manifold.basisAt_apply, chartLocalFrame_eq_symmL]]
  simpa only [localCovec] using congrArg (fun ξ : Euc m ↦ ξ j) hcov
private lemma inner_eq_localMetricOp (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (v w : TangentSpace I x) :
    inner ℝ v w = ⟪localMetricOp (I := I) hm α (coordEquiv hm (extChartAt I α x))
      (localCovec (I := I) hm α x v), localCovec (I := I) hm α x w⟫_ℝ := by
  have hinn : ∀ (u : TangentSpace I x) (z : Euc m), ⟪localCovec (I := I) hm α x u, z⟫_ℝ =
      inner ℝ u ((trivializationAt E (TangentSpace I) α).symmL ℝ x ((coordEquiv hm).symm z)) := by
    intro u z; conv_rhs => rw [eq_sum_stdVec z, map_sum, map_sum, inner_sum]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_right, star_trivial, coordEquiv_symm_stdVec]
    simp only [localCovec, localFrame, chartLocalFrame_eq_symmL]
  symm; conv_lhs => rw [real_inner_comm]
  rw [hinn, symmL_localMetricOp_localCovec (I := I) hm α hx v, real_inner_comm]
end LocalFrame

section RegularLocalMetric
private lemma contDiffOn_localMetricOp_of_le {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (α : M) :
    ContDiffOn ℝ n (localMetricOp (I := I) hm α)
      ((coordEquiv hm) '' (extChartAt I α).target) := by
  have _ : IsManifold I n M := IsManifold.of_le hn
  have _ : IsManifold I (n + 1) M := IsManifold.of_le (le_infty_add_one hn)
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  have hinv := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := n) α ((finCongr hm).symm i)
    ((finCongr hm).symm j)
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at hinv
  exact (contDiffOn_comp_localPt (I := I) hn hm α hinv
    (fun _ hy ↦ symm_mem_target_of_subset_image I hm α Subset.rfl hy) fun _ hy ↦
    (extChartAt I α).map_target (symm_mem_target_of_subset_image I hm α Subset.rfl hy)).smul
    contDiffOn_const
private lemma contDiffOn_chartVolumeDensity_coord_of_le {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (α : M) :
    ContDiffOn ℝ n (fun y ↦ chartVolumeDensity (I := I) α (localPt I hm α y))
      ((coordEquiv hm) '' (extChartAt I α).target) := by
  have _ : IsManifold I n M := IsManifold.of_le hn
  have _ : IsManifold I (n + 1) M := IsManifold.of_le (le_infty_add_one hn)
  have hmd := contMDiffOn_chartVolumeDensity (I := I) (n := n) (M := M) α
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at hmd
  exact contDiffOn_comp_localPt (I := I) hn hm α hmd
    (fun _ hy ↦ symm_mem_target_of_subset_image I hm α Subset.rfl hy) fun _ hy ↦
    (extChartAt I α).map_target (symm_mem_target_of_subset_image I hm α Subset.rfl hy)
private lemma exists_uniformBounds_localMetric
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (α : M) {K : Set (Euc m)} (hK : IsCompact K)
    (hKt : K ⊆ (coordEquiv hm) '' (extChartAt I α).target) :
    ∃ (m_ρ M_ρ m_G M_G : ℝ), 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
      (∀ y ∈ K, m_ρ ≤ chartVolumeDensity (I := I) α (localPt I hm α y) ∧
        chartVolumeDensity (I := I) α (localPt I hm α y) ≤ M_ρ) ∧
      (∀ y ∈ K, ∀ ξ : Euc m, m_G * ‖ξ‖ ^ 2 ≤ ⟪localMetricOp (I := I) hm α y ξ, ξ⟫_ℝ ∧
        ⟪localMetricOp (I := I) hm α y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) := by
  have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  let ρ : Euc m → ℝ := fun y ↦ chartVolumeDensity (I := I) α (localPt I hm α y)
  let G := localMetricOp (I := I) hm α; let S : Set (Euc m) := sphere 0 1
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, 1, 1, one_pos, le_rfl, one_pos, le_rfl, fun _ h ↦ h.elim, fun _ h _ ↦ h.elim⟩
  have hρc := (contDiffOn_chartVolumeDensity_coord_of_le (I := I) (n := 0) (by simp) hm
    α).continuousOn.mono hKt
  obtain ⟨y_min, hy_min, hρ_min⟩ := hK.exists_isMinOn hKne hρc
  obtain ⟨y_max, hy_max, hρ_max⟩ := hK.exists_isMaxOn hKne hρc
  have hmem_t := fun {y} (hy : y ∈ K) ↦ symm_mem_target_of_subset_image I hm α hKt hy
  have hρ_pos : 0 < ρ y_min := chartVolumeDensity_pos (I := I) α <| by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I α).map_target (hmem_t hy_min)
  have hSne : S.Nonempty := ⟨stdVec 0, mem_sphere_zero_iff_norm.mpr (by simp [stdVec])⟩
  let q : Euc m × Euc m → ℝ := fun p ↦ ⟪G p.1 p.2, p.2⟫_ℝ
  have hq_cont : ContinuousOn q (K ×ˢ S) := ((((contDiffOn_localMetricOp_of_le (I := I) (n := 0)
    (by simp) hm α).continuousOn.mono hKt).comp continuous_fst.continuousOn
    mapsTo_fst_prod).clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  obtain ⟨p₁, hp₁, hq_min⟩ :=
    (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hKne.prod hSne) hq_cont
  obtain ⟨p₂, hp₂, hq_max⟩ :=
    (hK.prod (isCompact_sphere 0 1)).exists_isMaxOn (hKne.prod hSne) hq_cont
  have hq_pos : 0 < q p₁ := by
    let w : TangentSpace I (localPt I hm α p₁.1) :=
      (trivializationAt E (TangentSpace I) α).symmL ℝ (localPt I hm α p₁.1)
        ((coordEquiv hm).symm (localMetricOp (I := I) hm α p₁.1 p₁.2))
    have hcov_w := localCovec_symmL_localMetricOp (I := I) hm α (hmem_t hp₁.1) p₁.2
    have hq_eq : ‖w‖ ^ 2 = q p₁ := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_localMetricOp (I := I) hm α
        ((extChartAt I α).map_target (hmem_t hp₁.1)),
        coordEquiv_extChartAt_localPt I hm α (hmem_t hp₁.1), hcov_w]
    rw [← hq_eq]; refine sq_pos_of_pos (norm_pos_iff.mpr fun hw0 ↦ ?_)
    have h2 : p₁.2 = 0 := by rw [← hcov_w]; exact (congrArg _ hw0).trans (localCovec_zero ..)
    exact one_ne_zero ((mem_sphere_zero_iff_norm.mp hp₁.2).symm.trans (by rw [h2, norm_zero]))
  refine ⟨ρ y_min, ρ y_max, q p₁, q p₂, hρ_pos, hρ_min hy_max, hq_pos, hq_min hp₂,
    fun y hy ↦ ⟨hρ_min hy, hρ_max hy⟩, fun y hy ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [map_zero]
  have hpos := norm_pos_iff.mpr hξ
  have hmem : (y, ‖ξ‖⁻¹ • ξ) ∈ K ×ˢ S := ⟨hy, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
  have hscal : q (y, ‖ξ‖⁻¹ • ξ) * ‖ξ‖ ^ 2 = ⟪G y ξ, ξ⟫_ℝ := by
    dsimp only [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    exact (fun a b (ha : a ≠ 0) ↦ by field_simp [ha]) ‖ξ‖ ⟪G y ξ, ξ⟫_ℝ hpos.ne'
  exact ⟨(mul_le_mul_of_nonneg_right (hq_min hmem) (sq_nonneg ‖ξ‖)).trans_eq hscal,
    hscal.symm.trans_le (mul_le_mul_of_nonneg_right (hq_max hmem) (sq_nonneg ‖ξ‖))⟩
end RegularLocalMetric

section SmoothLocalMetric
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
local instance instContRiem_PLapChart :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
local instance instContMDiffRiemOne_PLapChart :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
private lemma coord_div_eq_chartVolumeDensity_mul_pLaplaceBeltrami [I.Boundaryless]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {p : ℝ} (α : M) {x : M}
    (hx : x ∈ (extChartAt I α).source) {v : M → ℝ} {vE : Euc m → ℝ}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) (hg : mgradient I v x ≠ 0)
    (hv_eq : v =ᶠ[𝓝 x] (vE ∘ coordEquiv hm) ∘ extChartAt I α)
    (hvE_cd : ContDiffAt ℝ 2 vE (coordEquiv hm (extChartAt I α x))) :
    ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ ⟪chartVolumeDensity (I := I) α (localPt I hm α y) •
        metricPLaplaceVec p (localMetricOp (I := I) hm α y) (∇ vE y), stdVec i⟫_ℝ)
      (coordEquiv hm (extChartAt I α x)) (stdVec i) =
      chartVolumeDensity (I := I) α x * pLaplaceBeltrami I p v x := by
  let φ := extChartAt I α; let e := coordEquiv hm; let T := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E; have hxs : x ∈ (chartAt H α).source :=
    (extChartAt_source I α).symm ▸ hx
  have hxb : x ∈ T.baseSet := by simpa only [T, TangentBundle.trivializationAt_baseSet] using hxs
  let g := mgradient I v; let s : M → ℝ := fun z ↦ inner ℝ (g z) (g z)
  let h_r : M → ℝ := fun z ↦ s z ^ ((p - 2) / 2); let X := fun z ↦ pLaplaceVec p (g z)
  have hg_cd := contMDiffAt_mgradient (I := I) (n := 1)
    (by simpa only [one_add_one_eq_two] using hv)
  have hg_md := hg_cd.mdifferentiableAt one_ne_zero
  have hs_cd : ContMDiffAt I 𝓘(ℝ) 1 s x := ContMDiffAt.inner_bundle (IB := I) (F := E)
    (E := fun z : M ↦ TangentSpace I z) (b := id) hg_cd hg_cd
  have hs_md := hs_cd.mdifferentiableAt one_ne_zero; have hnorm_pos := norm_pos_iff.mpr hg
  have hsx : s x = ‖g x‖ ^ (2 : ℝ) := by
    change inner ℝ (g x) (g x) = _; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
  have hsx_pos : 0 < s x := by rw [hsx]; positivity
  have hpow_d : HasDerivAt (fun t : ℝ ↦ t ^ ((p - 2) / 2))
      (((p - 2) / 2) * s x ^ ((p - 2) / 2 - 1)) (s x) := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := s x) (Or.inl hsx_pos.ne')
  have hXg : X = h_r • g := funext fun z ↦ by
    change pLaplaceVec p (g z) = h_r z • g z; dsimp only [h_r, s]
    rw [pLaplaceVec_def, norm_rpow_eq_sq_rpow_div_two, ← real_inner_self_eq_norm_sq]
  have hX_md : MDifferentiableAt I I.tangent (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)) x := by
    rw [hXg]
    exact (((Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2)
      (Or.inl hsx_pos.ne')).contMDiffAt.comp x hs_cd).smul_section hg_cd).mdifferentiableAt
      one_ne_zero
  have hdiv_eq : divergence I X x = pLaplaceBeltrami I p v x := by
    have hmc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
      (M := M)).isMetricCompatible.mvfderiv_inner_eq (extend E (g x)) hg_md hg_md
    simp only [extend_apply_self] at hmc
    have hds : mvfderiv I s x (g x) = 2 * hessian I v x (g x) (g x) := by
      change mvfderiv I (fun z ↦ inner ℝ (g z) (g z)) x (g x) = _
      rw [hmc, real_inner_comm (g x), ← two_mul, hessian_def, real_inner_comm]
    have hdh : mvfderiv I h_r x (g x) =
        ((p - 2) / 2) * s x ^ ((p - 2) / 2 - 1) * mvfderiv I s x (g x) := by
      have hc := mvfderiv_comp_apply_of_differentiableAt hpow_d.differentiableAt hs_md (g x)
      rwa [hpow_d.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_comm] at hc
    rw [hXg, divergence_smul_function I h_r g x
          (hpow_d.differentiableAt.mdifferentiableAt.comp x hs_md) hg_md,
        hdh, hds, ← laplaceBeltrami_def, pLaplaceBeltrami_def,
        show h_r x = ‖g x‖ ^ (p - 2) by
          dsimp only [h_r]; rw [hsx, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring,
        show s x ^ ((p - 2) / 2 - 1) = ‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2 by
          rw [hsx, ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_natCast ‖g x‖ 2,
            ← Real.rpow_sub hnorm_pos]; congr 1; push_cast; ring]
    change ‖g x‖ ^ (p - 2) * laplaceBeltrami I v x + (p - 2) / 2 * (‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2) *
        (2 * hessian I v x (g x) (g x)) = ‖g x‖ ^ (p - 2) * (laplaceBeltrami I v x +
        (p - 2) * (hessian I v x (g x) (g x) / ‖g x‖ ^ 2)); ring
  let F_vec : Euc m → Euc m := fun y ↦ chartVolumeDensity (I := I) α (localPt I hm α y) •
    metricPLaplaceVec p (localMetricOp (I := I) hm α y) (∇ vE y)
  have hF_diff : DifferentiableAt ℝ F_vec (e (φ x)) := by
    have ht_nhds : e '' φ.target ∈ 𝓝 (e (φ x)) := (e.toHomeomorph.isOpenMap _
      (isOpen_extChartAt_target α)).mem_nhds ⟨φ x, φ.map_source hx, rfl⟩
    have hGd := ((contDiffOn_localMetricOp_of_le (I := I) (n := ∞) le_rfl hm α).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt ht_nhds
    have hgd : ContDiffAt ℝ 1 (∇ vE) (e (φ x)) := ((InnerProductSpace.toDual ℝ
      (Euc m)).symm.contDiff.contDiffAt.comp (e (φ x)) (hvE_cd.fderiv_right (m := 1)
        (by norm_num))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hq_pos : 0 < ⟪localMetricOp (I := I) hm α (e (φ x)) (∇ vE (e (φ x))),
        ∇ vE (e (φ x))⟫_ℝ := by
      rw [← localCovec_mgradient_eq_gradient (I := I) hm α hx (hvE_cd.differentiableAt
          (by norm_num)) hv_eq, ← inner_eq_localMetricOp (I := I) hm α hx,
        real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hnorm_pos
    have hρd := ((contDiffOn_chartVolumeDensity_coord_of_le (I := I) (n := ∞) le_rfl hm α).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt ht_nhds
    exact (hρd.smul ((((Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2)
        (Or.inl hq_pos.ne')).comp (e (φ x)) ((hGd.clm_apply hgd).inner ℝ hgd)).smul
        (hGd.clm_apply hgd)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ metricPLaplaceVec_def p _ _))).differentiableAt one_ne_zero
  have hev_F : ∀ᶠ z in 𝓝 x, ∀ k : Fin (Module.finrank ℝ E),
      chartVolumeDensity (I := I) α z * T.localFrameCoeff I b k z (X z) =
        ⟪F_vec (e (φ z)), stdVec (finCongr hm k)⟫_ℝ := by
    have heφ_cont : ContinuousAt (fun z ↦ e (φ z)) x := e.continuous.continuousAt.comp
      ((continuousOn_extChartAt α).continuousAt ((isOpen_extChartAt_source α).mem_nhds hx))
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hx, heφ_cont.eventually
      ((hvE_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)),
      hv_eq.eventually_nhds] with z hzs hzd hzeq k
    have hzb : z ∈ T.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    have hcov := localCovec_mgradient_eq_gradient (I := I) hm α hzs hzd hzeq
    have hgm : mgradient I v z = T.symmL ℝ z (e.symm (localMetricOp (I := I) hm α (e (φ z))
        (∇ vE (e (φ z))))) := by
      rw [← hcov]; exact (symmL_localMetricOp_localCovec (I := I) hm α hzs _).symm
    have hnv : ‖mgradient I v z‖ ^ (p - 2) = ⟪localMetricOp (I := I) hm α (e (φ z))
        (∇ vE (e (φ z))), ∇ vE (e (φ z))⟫_ℝ ^ ((p - 2) / 2) := by
      rw [norm_rpow_eq_sq_rpow_div_two, ← real_inner_self_eq_norm_sq,
        inner_eq_localMetricOp (I := I) hm α hzs, hcov]
    have hv0 : e (T.continuousLinearMapAt ℝ z (X z)) =
        metricPLaplaceVec p (localMetricOp (I := I) hm α (e (φ z))) (∇ vE (e (φ z))) := by
      dsimp only [X, g]; rw [pLaplaceVec_def, metricPLaplaceVec_def, hnv, map_smul]
      conv_lhs => rw [hgm]; rw [T.continuousLinearMapAt_symmL hzb, map_smul, e.apply_symm_apply]
    rw [T.localFrameCoeff_eq_coeff (I := I) hzb,
      ← T.continuousLinearMapAt_apply_of_mem ℝ hzb (X z), ← coordEquiv_apply_eq_repr hm _ k, hv0]
    dsimp only [F_vec, stdVec, localPt]; rw [e.symm_apply_apply, φ.left_inv hzs,
      real_inner_smul_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial]
  have hφd := (contMDiffAt_extChartAt' (I := I) (n := 1) hxs).mdifferentiableAt one_ne_zero
  rw [← hdiv_eq, chartVolumeDensity_mul_divergence (I := I) α hxb hX_md,
    ← Equiv.sum_comp (finCongr hm)]
  symm; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgk_d : DifferentiableAt ℝ (fun y ↦ ⟪F_vec y, stdVec (finCongr hm k)⟫_ℝ) (e (φ x)) :=
    ((innerSL ℝ (stdVec (finCongr hm k))).differentiableAt.comp (e (φ x)) hF_diff
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (real_inner_comm (F_vec y) _).symm))
  have hev_k : (fun z ↦ chartVolumeDensity (I := I) α z * T.localFrameCoeff I b k z (X z)) =ᶠ[𝓝 x]
      ((fun y ↦ ⟪F_vec y, stdVec (finCongr hm k)⟫_ℝ) ∘ e) ∘ φ := hev_F.mono fun z hz ↦ hz k
  rw [hev_k.mvfderiv_eq, chartLocalFrame_eq_symmL,
    mvfderiv_comp_apply_of_differentiableAt (hgk_d.comp (φ x) e.differentiableAt) hφd,
    mvfderiv_extChartAt_symmL_general α hx, (hgk_d.hasFDerivAt.comp (φ x) e.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coordEquiv_finBasis]
end SmoothLocalMetric
end CoordMetric

/-! ### 3. Smooth Compactly Supported Test Equivalence -/

section SmoothTestEquiv
open scoped Convolution Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

local instance instContMDiffRiemZero_SmoothTest :
    IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
  Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero

omit [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_finset_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, MDifferentiable I 𝓘(ℝ) (f i)) (x : M) :
    mgradient I (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, mgradient I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mgradient_const]
  | @insert a s ha ih =>
    have hfs : MDifferentiable I 𝓘(ℝ) (fun z ↦ ∑ i ∈ s, f i z) := fun z ↦ by
      rw [show (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, f i from
        funext fun _ ↦ (Finset.sum_apply ..).symm]
      exact MDifferentiableAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) z
    simp only [Finset.sum_insert ha]; change mgradient I (f a + fun z ↦ ∑ i ∈ s, f i z) x = _
    rw [mgradient_add (hf a (Finset.mem_insert_self a s)) hfs, Pi.add_apply,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_pLaplaceVec_le_max_rpow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp : 1 ≤ p) (ξ : V) :
    ‖pLaplaceVec p ξ‖ ≤ (max 1 ‖ξ‖) ^ (p - 1) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [pLaplaceVec_zero, norm_zero]; exact Real.rpow_nonneg (by positivity) _
  · have hpos := norm_pos_iff.mpr hξ
    rw [pLaplaceVec_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring]
    exact Real.rpow_le_rpow hpos.le (le_max_right _ _) (sub_nonneg.mpr hp)

omit [I.Boundaryless] in
private lemma integrableOn_inner_pLaplaceVec_mgradient {p : ℝ} (hp : 1 ≤ p) {Ω : Set M}
    (hΩ : IsOpen Ω) {v φ : M → ℝ} (hv : ContMDiffOn I 𝓘(ℝ) 1 v Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I φ x))
      Ω (riemannianVolume I M) := by
  let μ := riemannianVolume I M; let K := tsupport φ; have hK : IsCompact K := hφc
  obtain ⟨σ, hσ_cd, hσ_one, -, hσ_tsupp, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset (I := I) hK hΩ hφs
  have hvK : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ σ x * v x) := contMDiff_of_tsupport fun x hx ↦
    ((hσ_cd.of_le (by simp)).contMDiffAt (x := x)).mul
      (hv.contMDiffAt (hΩ.mem_nhds (hσ_tsupp (tsupport_mul_subset_left hx))))
  have hgv_eq : ∀ x ∈ K, mgradient I v x = mgradient I (fun x ↦ σ x * v x) x := fun x hx ↦ by
    have hev : v =ᶠ[𝓝 x] (fun x ↦ σ x * v x) :=
      (hσ_one.filter_mono (nhds_le_nhdsSet hx)).mono fun z hz ↦ by dsimp only; rw [hz, one_mul]
    rw [mgradient_def, mgradient_def, hev.mvfderiv_eq]
  have hnorm_v : ContinuousOn (fun x ↦ ‖mgradient I v x‖) K :=
    (continuous_norm_mgradient (I := I) hvK).continuousOn.congr fun x hx ↦
      congrArg norm (hgv_eq x hx)
  let f : M → ℝ := fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I φ x)
  have hf_aesm_K : AEStronglyMeasurable f (μ.restrict K) :=
    (((measurable_id.pow_const (p - 2)).comp_aemeasurable (hnorm_v.aestronglyMeasurable
      hK.isClosed.measurableSet).aemeasurable).aestronglyMeasurable.mul
      (((continuous_inner_mgradient (I := I) hvK hφ).continuousOn.congr (fun x hx ↦ by
        dsimp only; rw [hgv_eq x hx]) : ContinuousOn
          (fun x ↦ inner ℝ (mgradient I v x) (mgradient I φ x)) K).aestronglyMeasurable
        hK.isClosed.measurableSet)).congr (Eventually.of_forall fun x ↦ by
      change ‖mgradient I v x‖ ^ (p - 2) * inner ℝ (mgradient I v x) (mgradient I φ x) = f x
      dsimp only [f]; rw [pLaplaceVec_def, real_inner_smul_left])
  obtain ⟨M_v, hMv⟩ := hK.exists_bound_of_continuousOn hnorm_v
  obtain ⟨M_φ, hMφ⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm_mgradient (I := I) hφ).continuousOn
  have hf_int_K : IntegrableOn f K μ := by
    refine (integrableOn_const (C := (max 1 M_v) ^ (p - 1) * max 0 M_φ)
      hK.measure_lt_top.ne).mono' hf_aesm_K ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    have h1 : ‖pLaplaceVec p (mgradient I v x)‖ ≤ (max 1 M_v) ^ (p - 1) :=
      (norm_pLaplaceVec_le_max_rpow hp _).trans <| Real.rpow_le_rpow (by positivity)
        (max_le (le_max_left _ _) ((by simpa using hMv x hx : ‖mgradient I v x‖ ≤ M_v).trans
          (le_max_right _ _))) (sub_nonneg.mpr hp)
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1
      ((by simpa using hMφ x hx : ‖mgradient I φ x‖ ≤ M_φ).trans (le_max_right _ _))
      (norm_nonneg _) (Real.rpow_nonneg (by positivity) (p - 1)))
  refine (((integrable_indicator_iff hK.isClosed.measurableSet).mpr hf_int_K).congr
    (Eventually.of_forall fun x ↦ ?_)).integrableOn
  by_cases hx : x ∈ K; · exact indicator_of_mem hx f
  · rw [indicator_of_notMem hx, mgradient_eq_zero_of_notMem_tsupport I hx, inner_zero_right]

omit [I.Boundaryless] in
/-- Equivalence between `TauCeti.Manifold.IsWeakPLaplaceSolOn` and `IsWeakPLaplaceGradSolOn`
(`F s _ = h s`) when `1 ≤ p`, `Ω` is open, and `x ↦ h (v x)` is locally integrable on `Ω`. -/
theorem isWeakPLaplaceSolOn_iff_isWeakPLaplaceGradSolOn {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ}
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ}
    (hhv : LocallyIntegrableOn (fun x ↦ h (v x)) Ω (riemannianVolume I M)) :
    TauCeti.Manifold.IsWeakPLaplaceSolOn I p h Ω v ↔
      IsWeakPLaplaceGradSolOn I p (fun s _ ↦ h s) Ω v := by
  refine ⟨fun hv ↦ ?_, IsWeakPLaplaceGradSolOn.isWeakPLaplaceSolOn I⟩
  rw [TauCeti.Manifold.isWeakPLaplaceSolOn_iff] at hv
  refine (isWeakPLaplaceGradSolOn_iff I p (fun s _ ↦ h s) Ω v).mpr
    ⟨hv.1, fun ψ hψ hψc hψs ↦ ?_⟩
  refine ⟨integrableOn_inner_pLaplaceVec_mgradient I hp hΩ hv.1 hψ hψc hψs, ?_, hv.2 ψ hψ hψc hψs⟩
  let K := tsupport ψ; have hK : IsCompact K := hψc
  have hK_int : IntegrableOn (fun x ↦ h (v x)) K (riemannianVolume I M) :=
    hhv.integrableOn_compact_subset hψs hK
  obtain ⟨M_ψ, hMψ⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hK_mul : IntegrableOn (fun x ↦ h (v x) * ψ x) K (riemannianVolume I M) := by
    refine (hK_int.norm.mul_const (max 0 M_ψ)).mono'
      (hK_int.aestronglyMeasurable.mul
        (hψ.continuous.continuousOn.aestronglyMeasurable hK.isClosed.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hMψ x hx).trans (le_max_right _ _)) (abs_nonneg _)
  refine (((integrable_indicator_iff hK.isClosed.measurableSet).mpr hK_mul).congr
    (Eventually.of_forall fun x ↦ ?_)).integrableOn
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx (fun x ↦ h (v x) * ψ x)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]

omit [I.Boundaryless] [T2Space M] in
private lemma coord_weak_integrals_eq {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {p : ℝ}
    {G₀ v : M → ℝ} {x₀ : M} {R₀ r : ℝ}
    (hcb_tgt : closedBall (localOrigin I hm x₀) R₀ ⊆ (coordEquiv hm) '' (extChartAt I x₀).target)
    (hvE_cd : ContDiffOn ℝ 1 (fun y ↦ v (localPt I hm x₀ y)) (ball (localOrigin I hm x₀) R₀))
    (hrR₀ : r ≤ R₀) {gM : M → ℝ} {gE : Euc m → ℝ}
    (hgE_diff : ∀ y ∈ ball (localOrigin I hm x₀) r, DifferentiableAt ℝ gE y)
    (hgM_pull : ∀ z ∈ (extChartAt I x₀).target, gM ((extChartAt I x₀).symm z) =
      gE (coordEquiv hm z)) :
    let U := localChartBall I hm x₀ (localOrigin I hm x₀) r
    let ρ := fun y ↦ chartVolumeDensity (I := I) x₀ (localPt I hm x₀ y)
    let G := localMetricOp (I := I) hm x₀; let vE := fun y ↦ v (localPt I hm x₀ y)
    (∫ x in U, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I gM x)
        ∂riemannianVolume I M =
      ∫ y in ball (localOrigin I hm x₀) r, ⟪ρ y • metricPLaplaceVec p (G y) (∇ vE y), ∇ gE y⟫_ℝ) ∧
    (∫ x in U, G₀ x * gM x ∂riemannianVolume I M =
      ∫ y in ball (localOrigin I hm x₀) r, (ρ y * G₀ (localPt I hm x₀ y)) * gE y) := by
  let e := coordEquiv hm; let φ := extChartAt I x₀; let y₀ := localOrigin I hm x₀
  let vE := fun y ↦ v (localPt I hm x₀ y); let U := localChartBall I hm x₀ y₀ r
  have hball_t := fun {y} (hy : y ∈ closedBall y₀ R₀) ↦
    symm_mem_target_of_subset_image I hm x₀ hcb_tgt hy
  have hU_sub := localChartBall_subset_chartSource (I := I) hm x₀ y₀ r
  have hU_meas := (isOpen_localChartBall (I := I) hm x₀ y₀ r).measurableSet
  have himg := image_localChartBall (I := I) hm x₀ fun _ hy ↦
    hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
  have hgrad_pull : ∀ {f : M → ℝ} {fE : Euc m → ℝ} {y}, y ∈ ball y₀ R₀ →
      DifferentiableAt ℝ fE y → (∀ z ∈ φ.target, f (φ.symm z) = fE (e z)) →
      localCovec (I := I) hm x₀ (localPt I hm x₀ y) (mgradient I f (localPt I hm x₀ y)) =
        ∇ fE y := fun {f fE y} hy hfEd hpull ↦ by
    have hyt := hball_t (ball_subset_closedBall hy); have hxs := φ.map_target hyt
    have hright := coordEquiv_extChartAt_localPt I hm x₀ hyt
    have hcg := localCovec_mgradient_eq_gradient (I := I) hm x₀ (f := f) hxs (by rwa [hright]) <|
      by filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxs] with z hz
         change f z = fE (e (φ z)); rw [← hpull (φ z) (φ.map_source hz), φ.left_inv hz]
    rwa [hright] at hcg
  refine ⟨?_, ?_⟩
  · rw [setIntegral_riemannianVolume_eq_volume_coord (I := I) hm hU_sub hU_meas, himg]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hyR := ball_subset_ball hrR₀ hy; have hyt := hball_t (ball_subset_closedBall hyR)
    have hxs := φ.map_target hyt; let x := localPt I hm x₀ y
    let g_v := mgradient I v x; let g_ψ := mgradient I gM x
    have h2 : inner ℝ (pLaplaceVec p g_v) g_ψ =
        ⟪metricPLaplaceVec p (localMetricOp (I := I) hm x₀ (e (φ x)))
          (localCovec (I := I) hm x₀ x g_v), localCovec (I := I) hm x₀ x g_ψ⟫_ℝ := by
      rw [pLaplaceVec_def, metricPLaplaceVec_def, real_inner_smul_left, real_inner_smul_left,
        inner_eq_localMetricOp (I := I) hm x₀ hxs g_v g_ψ, norm_rpow_eq_sq_rpow_div_two,
        ← real_inner_self_eq_norm_sq, inner_eq_localMetricOp (I := I) hm x₀ hxs g_v g_v]
    rw [coordEquiv_extChartAt_localPt I hm x₀ hyt, hgrad_pull hyR ((hvE_cd.differentiableOn
        one_ne_zero y hyR).differentiableAt (isOpen_ball.mem_nhds hyR))
        (fun z _ ↦ congrArg (v ∘ φ.symm) (e.symm_apply_apply z).symm),
      hgrad_pull hyR (hgE_diff y hy) hgM_pull] at h2
    rw [smul_eq_mul, real_inner_smul_left, h2]
  · rw [setIntegral_riemannianVolume_eq_volume_coord (I := I) hm hU_sub hU_meas, himg]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have h1 := hgM_pull (e.symm y) (hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy)))
    rw [e.apply_symm_apply] at h1; rw [smul_eq_mul, h1]; ring

omit [I.Boundaryless] [T2Space M] in
private lemma integrableOn_coord_ball {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {α : M}
    {y₁ : Euc m} {δ : ℝ} (hcb : closedBall y₁ δ ⊆ (coordEquiv hm) '' (extChartAt I α).target)
    {G₀ : M → ℝ} (hInt : IntegrableOn G₀ (localChartBall I hm α y₁ δ) (riemannianVolume I M)) :
    IntegrableOn (fun y ↦ chartVolumeDensity (I := I) α (localPt I hm α y) *
      G₀ (localPt I hm α y)) (ball y₁ δ) volume := by
  classical
  let e := coordEquiv hm; let φ := extChartAt I α; let O := ball y₁ δ
  let U := localChartBall I hm α y₁ δ; let μ := riemannianVolume I M
  have hOt := fun {y} (hy : y ∈ O) ↦
    symm_mem_target_of_subset_image I hm α (ball_subset_closedBall.trans hcb) hy
  have hU_sub := localChartBall_subset_chartSource (I := I) hm α y₁ δ
  have hU_open := isOpen_localChartBall (I := I) hm α y₁ δ
  obtain ⟨m_ρ, _, _, _, hmρ, _, _, _, hρ_b, _⟩ :=
    exists_uniformBounds_localMetric (I := I) hm α (isCompact_closedBall y₁ δ) hcb
  let j : Euc m → M := fun y ↦ if y ∈ O then localPt I hm α y else α
  have hmeas_j : Measurable j := ContinuousOn.measurable_piecewise
    ((continuousOn_extChartAt_symm α).comp e.symm.continuous.continuousOn fun _ hy ↦ hOt hy)
    continuousOn_const measurableSet_ball
  have hqmp : QuasiMeasurePreserving j (volume.restrict O) (μ.restrict U) := by
    refine ⟨hmeas_j.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
    rw [Measure.map_apply hmeas_j hS, Measure.restrict_apply (hmeas_j hS)]
    rw [Measure.restrict_apply hS] at hS0; let A := j ⁻¹' S ∩ O
    have hA_sub : A ⊆ e '' (φ '' (S ∩ U)) := fun y ⟨hyS, hyO⟩ ↦ by
      have hyt := hOt hyO; have hxU : localPt I hm α y ∈ U := ⟨φ.map_target hyt, by
        change φ (φ.symm (e.symm y)) ∈ e.symm '' O; rw [φ.right_inv hyt]; exact ⟨y, hyO, rfl⟩⟩
      exact ⟨φ (localPt I hm α y), ⟨localPt I hm α y, ⟨by simpa [j, hyO] using hyS, hxU⟩, rfl⟩,
        coordEquiv_extChartAt_localPt I hm α hyt⟩
    have hle : ENNReal.ofReal m_ρ * volume A ≤ ∫⁻ x in S ∩ U, 1 ∂μ := by
      rw [setLIntegral_riemannianVolume_eq_volume_coord (I := I) hm
        (inter_subset_right.trans hU_sub) (hS.inter hU_open.measurableSet), ← setLIntegral_const]
      refine (setLIntegral_mono' ((hmeas_j hS).inter measurableSet_ball) fun y hy ↦ ?_).trans
        (lintegral_mono_set hA_sub)
      rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hρ_b y (ball_subset_closedBall hy.2)).1
    rw [setLIntegral_one, hS0] at hle; exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp
      hle)).resolve_left (ENNReal.ofReal_pos.mpr hmρ).ne'
  have hρ_aesm := ((contDiffOn_chartVolumeDensity_coord_of_le (I := I) (n := 0) (by simp) hm
    α).continuousOn.mono (ball_subset_closedBall.trans hcb)).aestronglyMeasurable
    (μ := volume) measurableSet_ball
  refine ⟨(hρ_aesm.mul (hInt.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).congr (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    dsimp only [Pi.mul_apply, Function.comp_apply, j]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlin := setLIntegral_riemannianVolume_eq_volume_coord (I := I) hm hU_sub
    hU_open.measurableSet (fun x ↦ ENNReal.ofReal ‖G₀ x‖)
  rw [image_localChartBall (I := I) hm α fun _ hy ↦ hOt hy] at hlin
  rw [show (∫⁻ y in O, ENNReal.ofReal ‖chartVolumeDensity (I := I) α (localPt I hm α y) *
        G₀ (localPt I hm α y)‖) = ∫⁻ y in O, ENNReal.ofReal (chartVolumeDensity (I := I) α
        (localPt I hm α y)) * ENNReal.ofReal ‖G₀ (localPt I hm α y)‖ by
    refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (chartVolumeDensity_nonneg _ _),
      ENNReal.ofReal_mul (chartVolumeDensity_nonneg _ _)], ← hlin]
  exact (hasFiniteIntegral_iff_norm G₀).mp hInt.hasFiniteIntegral

private lemma norm_metricPLaplaceVec_le_of_one_le {m : ℕ} {p m_G M_G : ℝ} (hp : 1 ≤ p)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) {T : Euc m →L[ℝ] Euc m} (hSym : T.toLinearMap.IsSymmetric)
    (hGe : ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ ∧ ⟪T ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) (ξ : Euc m) :
    ‖metricPLaplaceVec p T ξ‖ ≤
      max (m_G ^ ((p - 2) / 2)) (M_G ^ ((p - 2) / 2)) * M_G * (max 1 ‖ξ‖) ^ (p - 1) := by
  have hMG0 := hmG.le.trans hMG
  have hTop := opNorm_le_of_isSymmetric_quadratic_le hmG hMG hSym (fun η ↦ (hGe η).1)
    (fun η ↦ (hGe η).2)
  let cG := max (m_G ^ ((p - 2) / 2)) (M_G ^ ((p - 2) / 2))
  have hmax0 : 0 ≤ cG := le_trans (Real.rpow_nonneg hmG.le _) (le_max_left _ _)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [metricPLaplaceVec_def, map_zero, inner_zero_left, smul_zero, norm_zero]; positivity
  · have hpos := norm_pos_iff.mpr hξ; have hq_lo := mul_pos hmG (sq_pos_of_pos hpos)
    have hq_pos := hq_lo.trans_le (hGe ξ).1
    have hrpow_le : ⟪T ξ, ξ⟫_ℝ ^ ((p - 2) / 2) ≤ cG * ‖ξ‖ ^ (p - 2) := by
      rcases le_or_gt 2 p with hp2 | hp2
      · refine (Real.rpow_le_rpow hq_pos.le (hGe ξ).2 (by linarith)).trans ?_
        rw [Real.mul_rpow hMG0 (sq_nonneg _), ← norm_rpow_eq_sq_rpow_div_two]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpos.le _)
      · refine (Real.rpow_le_rpow_of_nonpos hq_lo (hGe ξ).1 (by linarith)).trans ?_
        rw [Real.mul_rpow hmG.le (sq_nonneg _), ← norm_rpow_eq_sq_rpow_div_two]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _)
    have hTξ := (T.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hTop hpos.le)
    rw [metricPLaplaceVec_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    refine (mul_le_mul hrpow_le hTξ (norm_nonneg _)
      (mul_nonneg hmax0 (Real.rpow_nonneg hpos.le _))).trans ?_
    rw [show (cG * ‖ξ‖ ^ (p - 2)) * (M_G * ‖ξ‖) = cG * M_G * (‖ξ‖ ^ (p - 2) * ‖ξ‖) by ring,
      ← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le (le_max_right _ _) (sub_nonneg.mpr hp)) (mul_nonneg hmax0 hMG0)

private lemma weak_integral_of_tsupport_subset_chart_ball {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {p : ℝ} (hp : 1 ≤ p) {G₀ v : M → ℝ} {V : Set M}
    (hv : ContMDiffOn I 𝓘(ℝ) 1 v V) (hG_int : IntegrableOn G₀ V (riemannianVolume I M))
    (h_smooth : ∀ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η → HasCompactSupport η → tsupport η ⊆ V →
      ∫ x in V, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I η x)
          ∂riemannianVolume I M = ∫ x in V, G₀ x * η x ∂riemannianVolume I M)
    {x₀ : M} {r : ℝ} (hr : 0 < r) (hcb : closedBall (localOrigin I hm x₀) (2 * r) ⊆
      (coordEquiv hm) '' ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' V))
    {ψ₀ : M → ℝ} (hψ₀ : ContMDiff I 𝓘(ℝ) 1 ψ₀)
    (hψ₀s : tsupport ψ₀ ⊆ localChartBall I hm x₀ (localOrigin I hm x₀) r) :
    ∫ x in V, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ₀ x) ∂riemannianVolume I M =
      ∫ x in V, G₀ x * ψ₀ x ∂riemannianVolume I M := by
  classical
  let e := coordEquiv hm; let φ := extChartAt I x₀; let y₀ := localOrigin I hm x₀
  let vE : Euc m → ℝ := fun y ↦ v (localPt I hm x₀ y); let G := localMetricOp (I := I) hm x₀
  let ρ : Euc m → ℝ := fun y ↦ chartVolumeDensity (I := I) x₀ (localPt I hm x₀ y)
  have hcb_tgt : closedBall y₀ (2 * r) ⊆ e '' φ.target := hcb.trans (image_mono inter_subset_left)
  have hcb_V := fun y (hy : y ∈ closedBall y₀ (2 * r)) ↦
    localPt_mem_of_subset_image_inter I hm x₀ hcb hy
  have hball_t := fun {y} (hy : y ∈ closedBall y₀ (2 * r)) ↦
    symm_mem_target_of_subset_image I hm x₀ hcb_tgt hy
  have hvE_cd : ContDiffOn ℝ 1 vE (ball y₀ (2 * r)) := contDiffOn_comp_localPt (I := I) (by simp)
    hm x₀ hv (fun _ hy ↦ hball_t (ball_subset_closedBall hy))
    (fun y hy ↦ hcb_V y (ball_subset_closedBall hy))
  let bE : ContDiffBump y₀ := ⟨r, 3 * r / 2, hr, by linarith⟩
  let w : Euc m → ℝ := fun y ↦ bE y * ψ₀ (localPt I hm x₀ y)
  have hbE_not : ∀ {y}, y ∉ closedBall y₀ (2 * r) → y ∉ tsupport bE := fun {y} hy h ↦
    hy (closedBall_subset_closedBall (by dsimp [bE]; linarith) (bE.tsupport_eq ▸ h))
  have hw_cd : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : e.symm y ∈ φ.target
    · have hnhds := (e.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target x₀)).mem_nhds
        ⟨e.symm y, hy, e.apply_symm_apply y⟩
      exact bE.contDiffAt.mul ((contDiffOn_comp_localPt (I := I) (n := 1) (by simp) hm x₀
        (S := e '' φ.target) hψ₀.contMDiffOn (fun _ hy' ↦ symm_mem_target_of_subset_image I hm x₀
          Subset.rfl hy') (fun _ _ ↦ mem_univ _)).contDiffAt hnhds)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport bE).isOpen_compl.mem_nhds
        (hbE_not fun h ↦ hy (hball_t h))] with z hz
      dsimp only [w]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hpt_supp : ∀ {z}, z ∈ φ.target → φ.symm z ∈ tsupport ψ₀ → e z ∈ ball y₀ r :=
    fun {z} hz hs ↦ by
      obtain ⟨_, u, hu, hue⟩ := hψ₀s hs
      simpa [e, (by simpa [e] using congrArg e ((φ.right_inv hz).symm.trans hue.symm) : e z = u)]
        using hu
  have hw_supp : Function.support w ⊆ ball y₀ r := fun y hy ↦ by_contra fun hyr ↦ hy <| by
    dsimp only [w]; by_cases hy2 : y ∈ closedBall y₀ (2 * r)
    · have h0 : ψ₀ (localPt I hm x₀ y) = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦
        hyr (by simpa [e] using hpt_supp (hball_t hy2) hs)
      rw [h0, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (hbE_not hy2), zero_mul]
  have hw_ts_cb : tsupport w ⊆ closedBall y₀ r :=
    closure_minimal (hw_supp.trans ball_subset_closedBall) isClosed_closedBall
  have hwc : HasCompactSupport w :=
    (isCompact_closedBall y₀ r).of_isClosed_subset (isClosed_tsupport w) hw_ts_cb
  have hψ₀_pull : ∀ z ∈ φ.target, ψ₀ (φ.symm z) = w (e z) := fun z hz ↦ by
    dsimp only [w, localPt]; rw [e.symm_apply_apply]; by_cases hez : e z ∈ ball y₀ r
    · rw [bE.one_of_mem_closedBall (ball_subset_closedBall hez), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hez (hpt_supp hz h)), mul_zero]
  let r₇₄ := 7 * r / 4; have hr₇₄_le : r₇₄ ≤ 2 * r := by dsimp only [r₇₄]; linarith
  obtain ⟨w_k, K_lim, hK_lim, hK_sub, hwk_props, hwk_lim⟩ :=
    hw_cd.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hwc
      (isOpen_ball (x := y₀) (ε := r₇₄))
      (hw_ts_cb.trans (closedBall_subset_ball (by dsimp [r₇₄]; linarith)))
  let U₇₄ := localChartBall I hm x₀ y₀ r₇₄
  have hsub_U₇₄ : U₇₄ ⊆ V := localChartBall_subset_of_ball (I := I) hm x₀ fun y hy ↦
    hcb_V y (ball_subset_closedBall (ball_subset_ball hr₇₄_le hy))
  let W : Euc m → Euc m := fun y ↦ ρ y • metricPLaplaceVec p (G y) (∇ vE y)
  let f : Euc m → ℝ := fun y ↦ ρ y * G₀ (localPt I hm x₀ y)
  have hwk_eq : ∀ k, ∫ y in ball y₀ r₇₄, ⟪W y, ∇ (w_k k) y⟫_ℝ =
      ∫ y in ball y₀ r₇₄, f y * w_k k y := fun k ↦ by
    obtain ⟨η, hη_cd, hη_comp, hη_tsupp, hη_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq
      (I := I) (n := ∞) (c := x₀) (w := w_k k ∘ e) ((hwk_props k).1.comp e.contDiff)
      (HasCompactSupport.comp_homeomorph
        (hK_lim.of_isClosed_subset (isClosed_tsupport _) (hwk_props k).2) e.toHomeomorph) <| by
        rw [tsupport_comp_coordEquiv]; rintro _ ⟨y, hy, rfl⟩
        exact hball_t (ball_subset_closedBall (ball_subset_ball hr₇₄_le
          (hK_sub ((hwk_props k).2 hy))))
    have hη_in_U₇₄ := tsupport_lift_subset_chartBall I hm x₀
      (fun _ hy ↦ hball_t (ball_subset_closedBall (ball_subset_ball hr₇₄_le hy)))
      ((hwk_props k).2.trans hK_sub) hη_tsupp
    obtain ⟨hL, hR⟩ := coord_weak_integrals_eq I hm (p := p) (G₀ := G₀) hcb_tgt hvE_cd hr₇₄_le
      (gM := η) (gE := w_k k) (fun _ _ ↦ ((hwk_props k).1.differentiable
        (by simp)).differentiableAt) (fun z hz ↦ by simpa using hη_eq z hz)
    exact hL.symm.trans ((setIntegral_weak_eq_of_tsupport_subset I (hη_in_U₇₄.trans hsub_U₇₄)
      hη_in_U₇₄ (h_smooth η hη_cd hη_comp (hη_in_U₇₄.trans hsub_U₇₄))).trans hR)
  obtain ⟨M_w0, hMw0⟩ := hwc.isCompact.exists_bound_of_continuousOn hw_cd.continuous.continuousOn
  obtain ⟨M_dw0, hMdw0⟩ := (hwc.fderiv ℝ).isCompact.exists_bound_of_continuousOn
    (hw_cd.continuous_fderiv one_ne_zero).continuousOn
  let M_w := max 0 M_w0 + 1; let M_dw := max 0 M_dw0 + 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendstoUniformlyOn_iff.mp
    ((hwk_lim 0 (by simp)).tendstoUniformlyOn (s := ball y₀ r₇₄)) 1 one_pos)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendstoUniformlyOn_iff.mp
    ((hwk_lim 1 (by simp)).tendstoUniformlyOn (s := ball y₀ r₇₄)) 1 one_pos)
  let N := max N₀ N₁
  have hwk_bnd : ∀ k ≥ N, ∀ y ∈ ball y₀ r₇₄, ‖w_k k y‖ ≤ M_w := fun k hk y hy ↦ by
    have h0 : ‖iteratedFDeriv ℝ 0 (w_k k) y - iteratedFDeriv ℝ 0 w y‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]; exact (hN₀ k (le_trans (le_max_left _ _) hk) y hy).le
    have h0' := (norm_sub_norm_le _ _).trans h0
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h0'
    have hw_b : ‖w y‖ ≤ max 0 M_w0 := if hz : y ∈ tsupport w then (hMw0 y hz).trans (le_max_right
      _ _) else by rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_left _ _
    linarith
  have hgwk_bnd : ∀ k ≥ N, ∀ y ∈ ball y₀ r₇₄, ‖∇ (w_k k) y‖ ≤ M_dw := fun k hk y hy ↦ by
    have h1 : ‖iteratedFDeriv ℝ 1 (w_k k) y - iteratedFDeriv ℝ 1 w y‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]; exact (hN₁ k (le_trans (le_max_right _ _) hk) y hy).le
    have h1' := (norm_sub_norm_le _ _).trans h1
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1'
    have hdw_b : ‖fderiv ℝ w y‖ ≤ max 0 M_dw0 := if hz : y ∈ tsupport (fderiv ℝ w) then
      (hMdw0 y hz).trans (le_max_right _ _)
      else by rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_left _ _
    rw [gradient, LinearIsometryEquiv.norm_map]; linarith
  have hgrad_pt : ∀ y, Tendsto (fun k ↦ ∇ (w_k k) y) atTop (𝓝 (∇ w y)) := fun y ↦ by
    have hΦ_eq : ∀ g : Euc m → ℝ, DifferentiableAt ℝ g y → ∇ g y = (InnerProductSpace.toDual ℝ
        (Euc m)).symm (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (iteratedFDeriv ℝ 1 g y)) :=
      fun g hg ↦ by
        rw [gradient, (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).fderiv]
        congr 1; ext v; simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    simp_rw [fun k ↦ hΦ_eq (w_k k) ((hwk_props k).1.differentiable (by simp) y),
      hΦ_eq w (hw_cd.differentiable one_ne_zero y)]
    exact ((InnerProductSpace.toDual ℝ (Euc m)).symm.continuous.comp
      (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).continuous).continuousAt.tendsto.comp
        ((hwk_lim 1 (by simp)).tendsto_at y)
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩ :=
    exists_uniformBounds_localMetric (I := I) hm x₀ (isCompact_closedBall y₀ r₇₄)
      ((closedBall_subset_closedBall hr₇₄_le).trans hcb_tgt)
  have hgvE_cont : ContinuousOn (∇ vE) (ball y₀ (2 * r)) := (InnerProductSpace.toDual ℝ
    (Euc m)).symm.continuous.comp_continuousOn
    (hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨M_gv, hMgv⟩ := (isCompact_closedBall y₀ r₇₄).exists_bound_of_continuousOn
    (hgvE_cont.mono (closedBall_subset_ball (by dsimp only [r₇₄]; linarith)))
  have hball_tgt := (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₇₄_le)).trans
    hcb_tgt
  have hW_aesm : AEStronglyMeasurable W (volume.restrict (ball y₀ r₇₄)) :=
    (((contDiffOn_chartVolumeDensity_coord_of_le (I := I) (n := 0) (by simp) hm
      x₀).continuousOn.mono hball_tgt).aestronglyMeasurable measurableSet_ball).smul
      (aestronglyMeasurable_metricPLaplaceVec (((contDiffOn_localMetricOp_of_le (I := I) (n := 0)
        (by simp) hm x₀).continuousOn.mono hball_tgt).aestronglyMeasurable measurableSet_ball)
        ((hgvE_cont.mono (ball_subset_ball hr₇₄_le)).aestronglyMeasurable measurableSet_ball))
  let C_W := M_ρ * (max (m_G ^ ((p - 2) / 2)) (M_G ^ ((p - 2) / 2)) * M_G *
    (max 1 M_gv) ^ (p - 1))
  have hMρ0 := hmρ.le.trans hMρ; have hMG0 := hmG.le.trans hMG
  have hC_W0 : 0 ≤ C_W := mul_nonneg hMρ0 (mul_nonneg (mul_nonneg (le_trans (Real.rpow_nonneg
    hmG.le _) (le_max_left _ _)) hMG0) (Real.rpow_nonneg (by positivity) _))
  have hW_bnd : ∀ y ∈ ball y₀ r₇₄, ‖W y‖ ≤ C_W := fun y hy ↦ by
    have hcb_y := ball_subset_closedBall hy; have hρy := hρ_b y hcb_y
    dsimp only [W, C_W]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hmρ.trans_le hρy.1)]
    exact mul_le_mul hρy.2 ((norm_metricPLaplaceVec_le_of_one_le hp hmG hMG
      (localMetricOp_isSymmetric (I := I) hm x₀ y) (hG_e y hcb_y) (∇ vE y)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (max_le (le_max_left _ _) ((hMgv y hcb_y).trans (le_max_right _ _))) (sub_nonneg.mpr hp))
        (mul_nonneg (le_trans (Real.rpow_nonneg hmG.le _) (le_max_left _ _)) hMG0))
      (norm_nonneg _) hMρ0
  have hLHS_lim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball y₀ r₇₄))
    (F := fun k y ↦ ⟪W y, ∇ (w_k (k + N)) y⟫_ℝ) (f := fun y ↦ ⟪W y, ∇ w y⟫_ℝ)
    (fun _ ↦ C_W * M_dw) (fun k ↦ hW_aesm.inner (((hwk_props (k + N)).1.continuous_gradient
      (by simp)).continuousOn.aestronglyMeasurable measurableSet_ball))
    (integrableOn_const measure_ball_lt_top.ne) (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hW_bnd y hy)
        (hgwk_bnd _ (Nat.le_add_left _ _) y hy) (norm_nonneg _) hC_W0))
    (Eventually.of_forall fun y ↦
      Tendsto.inner tendsto_const_nhds ((hgrad_pt y).comp (tendsto_add_atTop_nat N)))
  have hf_int := integrableOn_coord_ball I hm
    ((closedBall_subset_closedBall hr₇₄_le).trans hcb_tgt) (hG_int.mono_set hsub_U₇₄)
  have hRHS_lim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball y₀ r₇₄))
    (F := fun k y ↦ f y * w_k (k + N) y) (f := fun y ↦ f y * w y)
    (fun y ↦ ‖f y‖ * M_w) (fun k ↦ hf_int.aestronglyMeasurable.mul
      ((hwk_props (k + N)).1.continuous.continuousOn.aestronglyMeasurable measurableSet_ball))
    (hf_int.norm.mul_const M_w) (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hwk_bnd _ (Nat.le_add_left _ _) y hy) (norm_nonneg _))
    (Eventually.of_forall fun y ↦ tendsto_const_nhds.mul <| by
      simpa only [Function.comp_def, continuousMultilinearCurryFin0_apply,
        iteratedFDeriv_zero_apply] using (continuousMultilinearCurryFin0 ℝ (Euc m)
          ℝ).continuous.continuousAt.tendsto.comp (((hwk_lim 0 (by simp)).tendsto_at y).comp
            (tendsto_add_atTop_nat N)))
  have hcoord_eq : ∫ y in ball y₀ r₇₄, ⟪W y, ∇ w y⟫_ℝ = ∫ y in ball y₀ r₇₄, f y * w y :=
    tendsto_nhds_unique hLHS_lim (by simpa only [hwk_eq] using hRHS_lim)
  obtain ⟨hL_w, hR_w⟩ := coord_weak_integrals_eq I hm (p := p) (G₀ := G₀) hcb_tgt hvE_cd hr₇₄_le
    (gM := ψ₀) (gE := w) (fun _ _ ↦ (hw_cd.differentiable one_ne_zero).differentiableAt) hψ₀_pull
  have hψ₀_in_U₇₄ : tsupport ψ₀ ⊆ U₇₄ := hψ₀s.trans <| inter_subset_inter_right _
    (preimage_mono (image_mono (ball_subset_ball (by dsimp only [r₇₄]; linarith))))
  exact setIntegral_weak_eq_of_tsupport_subset I hψ₀_in_U₇₄ (hψ₀_in_U₇₄.trans hsub_U₇₄)
    (hL_w.trans (hcoord_eq.trans hR_w.symm))

private lemma weak_integral_of_integrableOn_of_contMDiff_infty {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {p : ℝ} (hp : 1 ≤ p) {G₀ v : M → ℝ} {V : Set M}
    (hV : IsOpen V) (hv : ContMDiffOn I 𝓘(ℝ) 1 v V)
    (hG_int : IntegrableOn G₀ V (riemannianVolume I M))
    (h_smooth : ∀ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η → HasCompactSupport η → tsupport η ⊆ V →
      ∫ x in V, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I η x)
          ∂riemannianVolume I M = ∫ x in V, G₀ x * η x ∂riemannianVolume I M)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ V) :
    ∫ x in V, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x) ∂riemannianVolume I M =
      ∫ x in V, G₀ x * ψ x ∂riemannianVolume I M := by
  classical
  let e := coordEquiv hm; let K := tsupport ψ; have hK : IsCompact K := hψc
  choose r_f hr_pos hr_cb using fun x : K ↦
    exists_closedBall_subset_chart_inter (I := I) hm hV (hψs x.2)
  let U : M → Set M := fun x ↦ if hx : x ∈ K then
    localChartBall I hm x (localOrigin I hm x) (r_f ⟨x, hx⟩) else univ
  have hU_nhds : ∀ x ∈ K, U x ∈ 𝓝 x := fun x hx ↦ by
    simp only [U, hx, ↓reduceDIte]; exact (isOpen_localChartBall (I := I) hm x _ _).mem_nhds
      ⟨mem_extChartAt_source x, localOrigin I hm x, mem_ball_self (hr_pos ⟨x, hx⟩),
        e.symm_apply_apply _⟩
  obtain ⟨ι, hfin, fs, hsub⟩ :=
    IsCompact.exists_smoothBumpCovering_isSubordinate (I := I) hK hU_nhds
  let _ : Fintype ι := hfin; let pou := fs.toSmoothPartitionOfUnity
  let ψ_i : ι → M → ℝ := fun i x ↦ pou i x * ψ x
  have hψi_cd : ∀ i, ContMDiff I 𝓘(ℝ) 1 (ψ_i i) :=
    fun i ↦ ((pou i).contMDiff.of_le (by simp)).mul hψ
  have hψi_supp : ∀ i, tsupport (ψ_i i) ⊆ U (fs.c i) := fun i ↦
    (tsupport_mul_subset_left (f := pou i) (g := ψ)).trans
      ((closure_mono (fs.support_toSmoothPartitionOfUnity_subset i)).trans (hsub i))
  have hU_sub_V : ∀ i, U (fs.c i) ⊆ V := fun i ↦ by
    have hci : fs.c i ∈ K := fs.c_mem' i; simp only [U, hci, ↓reduceDIte]
    exact localChartBall_subset_of_ball (I := I) hm (fs.c i) fun _ hy ↦
      localPt_mem_of_subset_image_inter I hm (fs.c i) (hr_cb ⟨fs.c i, hci⟩)
        (ball_subset_closedBall (ball_subset_ball (by linarith [hr_pos ⟨fs.c i, hci⟩]) hy))
  have hψ_sum' : ψ = fun x ↦ ∑ i ∈ Finset.univ, ψ_i i x := funext fun x ↦ by
    dsimp only [ψ_i]; rw [← Finset.sum_mul]; by_cases hx : x ∈ K
    · have h1 := pou.sum_eq_one hx; rw [finsum_eq_sum_of_fintype] at h1; rw [h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hLHS_sum : ∫ x in V, inner ℝ (pLaplaceVec p (mgradient I v x))
      (mgradient I ψ x) ∂riemannianVolume I M = ∑ i ∈ Finset.univ, ∫ x in V, inner ℝ
      (pLaplaceVec p (mgradient I v x)) (mgradient I (ψ_i i) x) ∂riemannianVolume I M := by
    rw [show (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)) = fun x ↦
        ∑ i ∈ Finset.univ, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I (ψ_i i) x) from
      funext fun x ↦ by conv_lhs => rw [hψ_sum', mgradient_finset_sum I Finset.univ
        (fun i _ ↦ (hψi_cd i).mdifferentiable one_ne_zero) x, inner_sum]]
    exact integral_finsetSum Finset.univ fun i _ ↦ integrableOn_inner_pLaplaceVec_mgradient I
      hp hV hv (hψi_cd i) hψc.mul_left ((hψi_supp i).trans (hU_sub_V i))
  have hRHS_sum : ∫ x in V, G₀ x * ψ x ∂riemannianVolume I M =
      ∑ i ∈ Finset.univ, ∫ x in V, G₀ x * ψ_i i x ∂riemannianVolume I M := by
    rw [show (fun x ↦ G₀ x * ψ x) = fun x ↦ ∑ i ∈ Finset.univ, G₀ x * ψ_i i x from
      funext fun x ↦ by conv_lhs => rw [hψ_sum']; simp [Finset.mul_sum]]
    refine integral_finsetSum Finset.univ fun i _ ↦ ?_
    obtain ⟨M_i, hMi⟩ := (hψc.mul_left : HasCompactSupport (ψ_i i)).isCompact
      |>.exists_bound_of_continuousOn (hψi_cd i).continuous.continuousOn
    refine (hG_int.norm.mul_const (max 0 M_i)).mono' (hG_int.aestronglyMeasurable.mul
      ((hψi_cd i).continuous.continuousOn.aestronglyMeasurable hV.measurableSet)) ?_
    filter_upwards with x; rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hx : x ∈ tsupport (ψ_i i); · exact (hMi x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left _ _
  rw [hLHS_sum, hRHS_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : fs.c i ∈ K := fs.c_mem' i
  exact weak_integral_of_tsupport_subset_chart_ball I hm hp hv hG_int h_smooth
    (hr_pos ⟨fs.c i, hci⟩) (hr_cb ⟨fs.c i, hci⟩) (hψi_cd i)
    (by simpa only [U, hci, ↓reduceDIte] using hψi_supp i)

/-- **Smooth test-function equivalence for `IsWeakPLaplaceGradSolOn`**: for `1 ≤ p` and an open
subset `Ω` of a smooth boundaryless Hausdorff Lindelöf Riemannian manifold, testing the weak
gradient-dependent `p`-Laplace equation against compactly supported `C^1` functions in `Ω` is
equivalent to testing against compactly supported `C^∞` functions in `Ω`. -/
theorem isWeakPLaplaceGradSolOn_iff_contMDiff_infty {p : ℝ} (hp : 1 ≤ p) {F : ℝ → ℝ → ℝ}
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} :
    IsWeakPLaplaceGradSolOn I p F Ω v ↔ ContMDiffOn I 𝓘(ℝ) 1 v Ω ∧
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        IntegrableOn (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x))
          Ω (riemannianVolume I M) ∧
        IntegrableOn (fun x ↦ F (v x) ‖mgradient I v x‖ * ψ x) Ω (riemannianVolume I M) ∧
        ∫ x in Ω, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)
            ∂riemannianVolume I M =
          ∫ x in Ω, F (v x) ‖mgradient I v x‖ * ψ x ∂riemannianVolume I M := by
  rw [isWeakPLaplaceGradSolOn_iff]
  refine ⟨fun ⟨hv1, hv2⟩ ↦ ⟨hv1, fun ψ hψ hψc hψs ↦ hv2 ψ (hψ.of_le (by simp)) hψc hψs⟩,
    fun ⟨hv1, h_smooth⟩ ↦ ⟨hv1, fun ψ hψ hψc hψs ↦ ?_⟩⟩
  rcases eq_or_ne (Module.finrank ℝ E) 0 with h0 | hne
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    refine h_smooth ψ (fun x ↦ (contMDiffAt_const (c := ψ x)).congr_of_eventuallyEq ?_) hψc hψs
    filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds
      (mem_extChartAt_source x)] with z hz
    rw [← (extChartAt I x).left_inv hz, Subsingleton.elim (extChartAt I x z) (extChartAt I x x),
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  let μ := riemannianVolume I M; let G₀ : M → ℝ := fun x ↦ F (v x) ‖mgradient I v x‖
  obtain ⟨σ, hσ_cd, hσ_one, hσ_comp, hσ_tsupp, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset (I := I) hψc hΩ hψs
  let V := interior {x | σ x = 1} ∩ Ω; have hV_open : IsOpen V := isOpen_interior.inter hΩ
  have hKV : tsupport ψ ⊆ V := fun x hx ↦
    ⟨mem_interior_iff_mem_nhds.mpr (hσ_one.filter_mono (nhds_le_nhdsSet hx)), hψs hx⟩
  have hVΩ : V ⊆ Ω := inter_subset_right
  have hIntσ : IntegrableOn (fun x ↦ G₀ x * σ x) Ω μ :=
    (h_smooth σ hσ_cd hσ_comp hσ_tsupp).2.1
  have hIntV : IntegrableOn G₀ V μ :=
    (hIntσ.mono_set hVΩ).congr_fun
      (fun x hx ↦ by dsimp only; rw [interior_subset hx.1, mul_one]) hV_open.measurableSet
  have hInt_flux : IntegrableOn (fun x ↦ inner ℝ (pLaplaceVec p (mgradient I v x))
      (mgradient I ψ x)) Ω μ :=
    integrableOn_inner_pLaplaceVec_mgradient I hp hΩ hv1 hψ hψc hψs
  have hInt_react : IntegrableOn (fun x ↦ G₀ x * ψ x) Ω μ := by
    obtain ⟨M_ψ, hMψ⟩ := hψc.isCompact.exists_bound_of_continuousOn hψ.continuous.continuousOn
    refine (hIntσ.norm.mul_const (max 0 M_ψ)).mono'
      ((hIntσ.aestronglyMeasurable.mul
        (hψ.continuous.continuousOn.aestronglyMeasurable hΩ.measurableSet)).congr
        (Eventually.of_forall fun x ↦ ?_))
      ?_
    · simp only [Pi.mul_apply]
      by_cases hx : x ∈ tsupport ψ
      · rw [interior_subset (hKV hx).1, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      by_cases hx : x ∈ tsupport ψ
      · rw [interior_subset (hKV hx).1, mul_one]
        exact mul_le_mul_of_nonneg_left ((hMψ x hx).trans (le_max_right _ _)) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, mul_zero]
        positivity
  have h_smooth_V : ∀ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η → HasCompactSupport η → tsupport η ⊆ V →
      ∫ x in V, inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I η x) ∂μ =
        ∫ x in V, G₀ x * η x ∂μ := fun η hη hηc hηs ↦
    setIntegral_weak_eq_of_tsupport_subset I (hηs.trans hVΩ) hηs
      (h_smooth η hη hηc (hηs.trans hVΩ)).2.2
  exact ⟨hInt_flux, hInt_react, setIntegral_weak_eq_of_tsupport_subset I hKV (hKV.trans hVΩ)
    (weak_integral_of_integrableOn_of_contMDiff_infty I hm hp hV_open (hv1.mono hVΩ)
      hIntV h_smooth_V hψ hψc hKV)⟩
end SmoothTestEquiv

/-! ### 4. Basis-Aligned Chart Pullback -/

section ChartPullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiem_Pullback :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **Chart pullback of a weak gradient-dependent Riemannian `p`-Laplace solution**: around any
point `x₀ ∈ Ω` of an open set `Ω` in a boundaryless smooth Riemannian `(m + 1)`-manifold, a weak
solution `v` of `-Δ_p v = F(v, ‖∇v‖)` pulls back to a `C¹` function `vE` on a Euclidean ball
`ball y₀ R` satisfying the metric gradient norm and nonvanishing identities, the divergence-form
metric `p`-Laplace equation against `𝓓(ball y₀ r)` for all `r ≤ R`, and the coordinate divergence
formula for `pLaplaceBeltrami` at `C²` noncritical points. -/
theorem exists_chart_weakMetricPLaplace_of_isWeakPLaplaceGradSolOn
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {p : ℝ} {F : ℝ → ℝ → ℝ} {Ω : Set M}
    (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceGradSolOn I p F Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (R : ℝ)
      (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (G : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))),
      let y₀ := e (extChartAt I x₀ x₀); let vE := fun y ↦ v ((extChartAt I x₀).symm (e.symm y))
      0 < R ∧ closedBall y₀ R ⊆ e '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall y₀ R, (extChartAt I x₀).symm (e.symm y) ∈ Ω) ∧
      ContDiffOn ℝ ∞ ρ (ball y₀ R) ∧ ContDiffOn ℝ ∞ G (ball y₀ R) ∧
      (∀ y ∈ ball y₀ R, (G y).toLinearMap.IsSymmetric) ∧
      (∃ m_ρ M_ρ m_G M_G : ℝ, 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
        (∀ y ∈ closedBall y₀ R, m_ρ ≤ ρ y ∧ ρ y ≤ M_ρ) ∧
        (∀ y ∈ closedBall y₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ ∧
          ⟪G y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)) ∧
      ContDiffOn ℝ 1 vE (ball y₀ R) ∧
      (∀ y ∈ ball y₀ R, ‖mgradient I v ((extChartAt I x₀).symm (e.symm y))‖ =
        Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ) ∧
      (∀ y ∈ ball y₀ R, mgradient I v ((extChartAt I x₀).symm (e.symm y)) = 0 ↔ ∇ vE y = 0) ∧
      (∀ y ∈ ball y₀ R, ContDiffAt ℝ 2 vE y →
        mgradient I v ((extChartAt I x₀).symm (e.symm y)) ≠ 0 →
        ∑ i : Fin (m + 1), fderiv ℝ (fun z ↦ ⟪ρ z • metricPLaplaceVec p (G z) (∇ vE z),
          EuclideanSpace.single i 1⟫_ℝ) y (EuclideanSpace.single i 1) =
          ρ y * pLaplaceBeltrami I p v ((extChartAt I x₀).symm (e.symm y))) ∧
      ∀ {r : ℝ}, r ≤ R → ∀ ψ : 𝓓(⟨ball y₀ r, isOpen_ball⟩, ℝ),
        IntegrableOn (fun y ↦ ⟪ρ y • metricPLaplaceVec p (G y) (∇ vE y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ) (ball y₀ r) volume ∧
        IntegrableOn (fun y ↦ (ρ y * F (vE y) (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)) * ψ y)
          (ball y₀ r) volume ∧
        ∫ y in ball y₀ r, ⟪ρ y • metricPLaplaceVec p (G y) (∇ vE y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball y₀ r, (ρ y * F (vE y) (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)) * ψ y := by
  rw [isWeakPLaplaceGradSolOn_iff] at hv
  let e := coordEquiv hm; let φ := extChartAt I x₀; let y₀ := localOrigin I hm x₀
  let vE := fun y ↦ v (localPt I hm x₀ y); let G := localMetricOp (I := I) hm x₀
  let ρ : Euc m → ℝ := fun y ↦ chartVolumeDensity (I := I) x₀ (localPt I hm x₀ y)
  obtain ⟨r₀, hr₀, hcb_sub⟩ := exists_closedBall_subset_chart_inter (I := I) hm hΩ hx₀
  let R₀ := 2 * r₀; have hR₀ : 0 < R₀ := by positivity
  have hcb_tgt : closedBall y₀ R₀ ⊆ e '' φ.target := hcb_sub.trans (image_mono inter_subset_left)
  have hcb_Ω := fun y (hy : y ∈ closedBall y₀ R₀) ↦
    localPt_mem_of_subset_image_inter I hm x₀ hcb_sub hy
  have hball_t := fun {y} (hy : y ∈ closedBall y₀ R₀) ↦
    symm_mem_target_of_subset_image I hm x₀ hcb_tgt hy
  have hvE_cd : ContDiffOn ℝ 1 vE (ball y₀ R₀) := contDiffOn_comp_localPt (I := I) (by simp) hm
    x₀ hv.1 (fun _ hy ↦ hball_t (ball_subset_closedBall hy))
    (fun y hy ↦ hcb_Ω y (ball_subset_closedBall hy))
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩ :=
    exists_uniformBounds_localMetric (I := I) hm x₀ (isCompact_closedBall y₀ R₀) hcb_tgt
  have hnorm_eq : ∀ y ∈ ball y₀ R₀,
      ‖mgradient I v (localPt I hm x₀ y)‖ = Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ := fun y hy ↦ by
    have hyt := hball_t (ball_subset_closedBall hy); have hxs := φ.map_target hyt
    have hright := coordEquiv_extChartAt_localPt I hm x₀ hyt
    have hvE_d : DifferentiableAt ℝ vE (e (φ (localPt I hm x₀ y))) := by
      rw [hright]
      exact (hvE_cd.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    have hcov := localCovec_mgradient_eq_gradient (I := I) hm x₀ (f := v) hxs hvE_d
      (comp_localPt_eventuallyEq I hm x₀ hxs v)
    have h1 := inner_eq_localMetricOp (I := I) hm x₀ hxs
      (mgradient I v (localPt I hm x₀ y)) (mgradient I v (localPt I hm x₀ y))
    rw [hcov, hright, real_inner_self_eq_norm_sq] at h1; rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hzero_iff : ∀ y ∈ ball y₀ R₀,
      mgradient I v (localPt I hm x₀ y) = 0 ↔ ∇ vE y = 0 := fun y hy ↦ by
    rw [← norm_eq_zero, hnorm_eq y hy, Real.sqrt_eq_zero (le_trans (by positivity)
      (hG_e y (ball_subset_closedBall hy) (∇ vE y)).1)]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero, inner_zero_left]⟩
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
      ((hG_e y (ball_subset_closedBall hy) (∇ vE y)).1.trans_eq h0) hmG) (sq_nonneg _)))
  have hdiv_bridge : ∀ y ∈ ball y₀ R₀, ContDiffAt ℝ 2 vE y →
      mgradient I v (localPt I hm x₀ y) ≠ 0 →
      ∑ i : Fin (m + 1), fderiv ℝ (fun z ↦ ⟪ρ z • metricPLaplaceVec p (G z) (∇ vE z),
        EuclideanSpace.single i 1⟫_ℝ) y (EuclideanSpace.single i 1) =
        ρ y * pLaplaceBeltrami I p v (localPt I hm x₀ y) := fun y hy hvE2 hg_ne ↦ by
    have hyt := hball_t (ball_subset_closedBall hy); let x := localPt I hm x₀ y
    have hxs : x ∈ φ.source := φ.map_target hyt
    have hright : e (φ x) = y := coordEquiv_extChartAt_localPt I hm x₀ hyt
    have hv_eq := comp_localPt_eventuallyEq I hm x₀ hxs v
    have hvE2' : ContDiffAt ℝ 2 vE (e (φ x)) := by rwa [hright]
    have hv_cd2 := ((hvE2'.comp (φ x) e.contDiff.contDiffAt).contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := I) (n := 2)
        (by rwa [← extChartAt_source (I := I)]))).congr_of_eventuallyEq hv_eq
    have hcd := coord_div_eq_chartVolumeDensity_mul_pLaplaceBeltrami (I := I) (p := p)
      hm x₀ hxs hv_cd2 hg_ne hv_eq hvE2'
    rwa [show coordEquiv hm (extChartAt I x₀ x) = y from hright] at hcd
  refine ⟨e, R₀, ρ, G, hR₀, hcb_tgt, hcb_Ω,
    (contDiffOn_chartVolumeDensity_coord_of_le (I := I) (n := ∞) le_rfl hm x₀).mono
      (ball_subset_closedBall.trans hcb_tgt),
    (contDiffOn_localMetricOp_of_le (I := I) (n := ∞) le_rfl hm x₀).mono
      (ball_subset_closedBall.trans hcb_tgt),
    fun y _ ↦ localMetricOp_isSymmetric (I := I) hm x₀ y,
    ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩,
    hvE_cd, hnorm_eq, hzero_iff, hdiv_bridge, fun {r} hrR₀ ψ ↦ ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · refine ⟨?_, ?_, ?_⟩ <;> simp [ball_eq_empty.mpr hr0]
  let wE : E → ℝ := (ψ : Euc m → ℝ) ∘ e
  obtain ⟨ψM, hψM_cd, hψM_comp, hψM_tsupp, hψM_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := 1) (c := x₀) (w := wE)
      ((ψ.contDiff.of_le (by simp)).comp e.contDiff)
      (ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph) <| by
        rw [tsupport_comp_coordEquiv]; rintro _ ⟨y, hy, rfl⟩
        exact hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ (ψ.tsupport_subset hy)))
  have hsub_UΩ : localChartBall I hm x₀ y₀ r ⊆ Ω := localChartBall_subset_of_ball (I := I) hm x₀
    fun y hy ↦ hcb_Ω y (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
  have hψM_in_U := tsupport_lift_subset_chartBall I hm x₀
    (fun _ hy ↦ hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy)))
    ψ.tsupport_subset hψM_tsupp
  have hvψ := hv.2 ψM hψM_cd hψM_comp (hψM_in_U.trans hsub_UΩ)
  have h_flux_int : IntegrableOn (fun y ↦ ⟪ρ y • metricPLaplaceVec p (G y) (∇ vE y),
      ∇ (ψ : Euc m → ℝ) y⟫_ℝ) (ball y₀ r) volume := by
    have hcb_r : closedBall y₀ r ⊆ e '' φ.target :=
      (closedBall_subset_closedBall hrR₀).trans hcb_tgt
    have hInt_flux_U := integrableOn_coord_ball I hm hcb_r (hvψ.1.mono_set hsub_UΩ)
    refine hInt_flux_U.congr_fun (fun y hy ↦ ?_) measurableSet_ball
    have hyR := ball_subset_ball hrR₀ hy; have hyt := hball_t (ball_subset_closedBall hyR)
    have hxs := φ.map_target hyt; let x := localPt I hm x₀ y
    have hright := coordEquiv_extChartAt_localPt I hm x₀ hyt
    have hgrad_pull : ∀ {q : M → ℝ} {qE : Euc m → ℝ},
        DifferentiableAt ℝ qE y → (∀ z ∈ φ.target, q (φ.symm z) = qE (e z)) →
        localCovec (I := I) hm x₀ x (mgradient I q x) = ∇ qE y := fun {q qE} hqEd hpull ↦ by
      have hcg := localCovec_mgradient_eq_gradient (I := I) hm x₀ (f := q) hxs (by rwa [hright]) <|
        by filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxs] with z hz
           change q z = qE (e (φ z)); rw [← hpull (φ z) (φ.map_source hz), φ.left_inv hz]
      rwa [hright] at hcg
    have h2 : inner ℝ (pLaplaceVec p (mgradient I v x)) (mgradient I ψM x) =
        ⟪metricPLaplaceVec p (G y) (∇ vE y), ∇ (ψ : Euc m → ℝ) y⟫_ℝ := by
      rw [pLaplaceVec_def, metricPLaplaceVec_def, real_inner_smul_left, real_inner_smul_left,
        inner_eq_localMetricOp (I := I) hm x₀ hxs (mgradient I v x) (mgradient I ψM x),
        norm_rpow_eq_sq_rpow_div_two, ← real_inner_self_eq_norm_sq,
        inner_eq_localMetricOp (I := I) hm x₀ hxs (mgradient I v x) (mgradient I v x), hright,
        hgrad_pull ((hvE_cd.differentiableOn one_ne_zero y hyR).differentiableAt
          (isOpen_ball.mem_nhds hyR)) (fun z _ ↦ congrArg (v ∘ φ.symm) (e.symm_apply_apply z).symm),
        hgrad_pull ((ψ.contDiff.differentiable (by simp)).differentiableAt)
          (fun z hz ↦ by simpa [wE, φ] using hψM_eq z hz)]
    dsimp only [ρ]; rw [real_inner_smul_left, h2]
  have h_react_int : IntegrableOn (fun y ↦ (ρ y * F (vE y)
      (Real.sqrt ⟪G y (∇ vE y), ∇ vE y⟫_ℝ)) * ψ y) (ball y₀ r) volume := by
    have hcb_r : closedBall y₀ r ⊆ e '' φ.target :=
      (closedBall_subset_closedBall hrR₀).trans hcb_tgt
    have hInt_U := integrableOn_coord_ball I hm hcb_r (hvψ.2.1.mono_set hsub_UΩ)
    refine hInt_U.congr_fun (fun y hy ↦ ?_) measurableSet_ball
    have h1 : ψM ((extChartAt I x₀).symm (e.symm y)) = ψ y := by
      simpa [wE] using hψM_eq (e.symm y)
        (hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy)))
    dsimp only [ρ, vE, localPt]
    rw [← hnorm_eq y (ball_subset_ball hrR₀ hy), ← mul_assoc, h1]
  obtain ⟨hL, hR⟩ := coord_weak_integrals_eq I hm (p := p)
    (G₀ := fun x ↦ F (v x) ‖mgradient I v x‖) hcb_tgt hvE_cd hrR₀ (gM := ψM) (gE := ψ)
    (fun _ _ ↦ (ψ.contDiff.differentiable (by simp)).differentiableAt)
    (fun z hz ↦ by simpa [wE] using hψM_eq z hz)
  refine ⟨h_flux_int, h_react_int, ?_⟩
  refine (hL.symm.trans ((setIntegral_weak_eq_of_tsupport_subset I (hψM_in_U.trans hsub_UΩ)
    hψM_in_U hvψ.2.2).trans hR)).trans
    (setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_)
  rw [hnorm_eq y (ball_subset_ball hrR₀ hy)]
end ChartPullback

example :
    ∃ (g : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x))
      (hg : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)),
      @IsWeakPLaplaceGradSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg 2 (fun _ t ↦ t) Set.univ
        (fun _ ↦ 0) ∧
      ¬ @IsWeakPLaplaceGradSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg 2 (fun _ t ↦ t + 1)
        Set.univ (fun _ ↦ 0) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact ⟨inferInstance, inferInstance, isWeakPLaplaceGradSolOn_const_of_eq_zero 𝓘(ℝ, ℝ) rfl,
    fun hsol ↦ by
      have h0 := eq_zero_of_isWeakPLaplaceGradSolOn_const 𝓘(ℝ, ℝ) isOpen_univ Set.univ_nonempty hsol
      norm_num at h0⟩

end PaperLib.Analysis.NonlinearPotentialPDE
end
