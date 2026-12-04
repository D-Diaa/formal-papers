/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryElliptic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
import PaperLib.Analysis.EllipticPDE.SchauderDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Subsequential Compactness for Semilinear Dirichlet Elliptic Solutions on Manifolds with Boundary

Intrinsic Riemannian Hölder and local `C^{2,α}` regularity predicates on smooth Riemannian
`(n + 1)`-manifolds with boundary modeled on `EuclideanHalfSpace (n + 1)`, together with the global
`C²_loc(M^\circ) ∩ C⁰(M)` subsequential compactness theorem for uniformly bounded solutions of
`-Δ_g u_k + h u_k = V_k u_k^{q-1}` (`q > 2`, uniformly Hölder `V_k`).

## Main declarations

* `TauCeti.Manifold.IsRiemannianHolderWith`, `TauCeti.Manifold.isRiemannianHolderWith_def`,
  `TauCeti.Manifold.IsLocC2Alpha`, `TauCeti.Manifold.isLocC2Alpha_def`,
  `TauCeti.Manifold.isLocC2Alpha_of_contMDiff_three`, `TauCeti.Manifold.isLocC2Alpha_of_le`,
  `TauCeti.Manifold.exists_holderOnWith_comp_extChartAt_symm_of_isRiemannianHolderWith`.
* `TauCeti.Manifold.exists_c2_interior_uniform_subseq_of_dirichlet_semilinear`.
-/

noncomputable section
public section

open Bundle Filter InnerProductSpace Manifold Matrix MeasureTheory Metric Set Topology
open TopologicalSpace TauCeti.Manifold TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace
open scoped Topology

namespace TauCeti.Manifold

/-! ### 1. Intrinsic Riemannian Hölder and local `C^{2,α}` predicates -/

section Predicates

variable {M : Type*} [TopologicalSpace M]

/-- A real-valued function `f` on a Riemannian manifold with boundary modeled on `𝓡∂ (n + 1)` is
intrinsically `α`-Hölder with constant `A` if `edist (f x) (f y) ≤ A · d_g(x, y)^α`. -/
def IsRiemannianHolderWith (n : ℕ) [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] (A α : ℝ≥0) (f : M → ℝ) : Prop :=
  ∀ x y : M, edist (f x) (f y) ≤ (A : ℝ≥0∞) * Manifold.riemannianEDist (𝓡∂ (n + 1)) x y ^ (α : ℝ)

/-- Unfolding characterization of `IsRiemannianHolderWith`. -/
theorem isRiemannianHolderWith_def (n : ℕ) [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] (A α : ℝ≥0) (f : M → ℝ) :
    IsRiemannianHolderWith n A α f ↔
      ∀ x y : M, edist (f x) (f y) ≤
        (A : ℝ≥0∞) * Manifold.riemannianEDist (𝓡∂ (n + 1)) x y ^ (α : ℝ) := by rfl

/-- A function `u : M → ℝ` is locally `C^{2,α}` on the interior of a manifold with boundary
modeled on `𝓡∂ (n + 1)` if it is globally `C²` on `M` and `D²(u ∘ φ_p⁻¹)` is `α`-Hölder on every
compact subset of `halfSpaceInteriorTarget p`. -/
def IsLocC2Alpha (n : ℕ) [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    (α : ℝ≥0) (u : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u ∧
    ∀ (p : M) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      IsCompact S → S ⊆ halfSpaceInteriorTarget (n := n) p →
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm)) S

/-- Unfolding characterization of `IsLocC2Alpha`. -/
theorem isLocC2Alpha_def (n : ℕ) [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    (α : ℝ≥0) (u : M → ℝ) :
    IsLocC2Alpha n α u ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u ∧
        ∀ (p : M) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          IsCompact S → S ⊆ halfSpaceInteriorTarget (n := n) p →
          ∃ K : ℝ≥0, HolderOnWith K α
            (iteratedFDeriv ℝ 2 (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm)) S := by rfl

end Predicates

section PredicateLemmas

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma halfSpaceInteriorTarget_subset_target [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    (p : M) : halfSpaceInteriorTarget (n := n) p ⊆ (extChartAt (𝓡∂ (n + 1)) p).target :=
  fun _ hz ↦ (mem_halfSpaceInteriorTarget.mp hz).1

private lemma mem_chart_source_of_mem_halfSpaceInteriorTarget
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {p : M} {z : E}
    (hz : z ∈ halfSpaceInteriorTarget (n := n) p) :
    (extChartAt (𝓡∂ (n + 1)) p).symm z ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source := by
  simpa only [extChartAt_source] using
    (extChartAt (𝓡∂ (n + 1)) p).map_target (halfSpaceInteriorTarget_subset_target p hz)

private lemma interior_extChartAt_target_eq [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (p : M) :
    interior (extChartAt (𝓡∂ (n + 1)) p).target = halfSpaceInteriorTarget (n := n) p := by
  have hopen : IsOpen ((𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) p).target) :=
    (chartAt (EuclideanHalfSpace (n + 1)) p).open_target.preimage (𝓡∂ (n + 1)).continuous_invFun
  rw [extChartAt_target, interior_inter, hopen.interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace (n + 1)]
  ext w; simp only [mem_halfSpaceInteriorTarget, extChartAt_target, mem_inter_iff, mem_ofPred_eq,
    range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun ⟨hwO, hw⟩ ↦ ⟨⟨hwO, hw.le⟩, hw⟩, fun ⟨⟨hwO, _⟩, hw⟩ ↦ ⟨hwO, hw⟩⟩

private lemma mem_interior_of_mem_halfSpaceInteriorTarget
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {p : M} {z : E} (hz : z ∈ halfSpaceInteriorTarget (n := n) p) :
    (extChartAt (𝓡∂ (n + 1)) p).symm z ∈ (𝓡∂ (n + 1)).interior M := by
  rw [ModelWithCorners.interior, mem_ofPred_eq,
    (𝓡∂ (n + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
      (mem_chart_source_of_mem_halfSpaceInteriorTarget hz)]
  change extChartAt (𝓡∂ (n + 1)) p ((extChartAt (𝓡∂ (n + 1)) p).symm z) ∈
    interior (extChartAt (𝓡∂ (n + 1)) p).target
  rwa [interior_extChartAt_target_eq p,
    (extChartAt (𝓡∂ (n + 1)) p).right_inv (halfSpaceInteriorTarget_subset_target p hz)]

private lemma holderOnWith_of_le_of_dist_le_const {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {S : Set X} {f : X → Y} {K D α β : ℝ≥0} (hβα : β ≤ α)
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hf : HolderOnWith K α f S) :
    HolderOnWith (K * D ^ ((α : ℝ) - β)) β f S :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hβα' : (0 : ℝ) ≤ (α : ℝ) - β := sub_nonneg.2 (by exact_mod_cast hβα)
    calc dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α : ℝ) := hf.dist_le hx hy
      _ = (K : ℝ) * (dist x y ^ ((α : ℝ) - β) * dist x y ^ (β : ℝ)) := by
          rw [← Real.rpow_add_of_nonneg dist_nonneg hβα' β.coe_nonneg, sub_add_cancel]
      _ ≤ ((K * D ^ ((α : ℝ) - β) : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ) := by
          rw [NNReal.coe_mul, NNReal.coe_rpow, mul_assoc]; gcongr; exact hD x hx y hy

private lemma holderOnWith_of_contDiffOn_one_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U S : Set E} {g : E → F} {α : ℝ≥0}
    (hα1 : α ≤ 1) (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) (hg : ContDiffOn ℝ 1 g U) :
    ∃ K : ℝ≥0, HolderOnWith K α g S := by
  obtain ⟨r, hr, hrsub⟩ := hS.exists_cthickening_subset_open hU hSU
  have hKcomp : IsCompact (cthickening r S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hS.isBounded.cthickening
  obtain ⟨N₀, hN₀⟩ := hKcomp.exists_bound_of_continuousOn (hg.continuousOn.mono hrsub)
  obtain ⟨N₁, hN₁⟩ := hKcomp.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hrsub)
  let δ : ℝ≥0 := ⟨r / 3, by positivity⟩
  have hδ : (0 : ℝ≥0) < δ := by exact_mod_cast (show (0 : ℝ) < r / 3 by positivity)
  have h2δ : thickening (2 * (δ : ℝ)) S ⊆ cthickening r S :=
    (thickening_subset_cthickening _ S).trans
      (cthickening_mono (by change 2 * (r / 3) ≤ r; linarith) S)
  exact ⟨_, (TauCeti.holderOnWith_thickening_of_norm_fderiv_le (Ω := thickening (2 * (δ : ℝ)) S)
    (K := S) (N₀ := N₀.toNNReal) (N₁ := N₁.toNNReal) hδ hα1 isOpen_thickening subset_rfl
    ((hg.mono (h2δ.trans hrsub)).differentiableOn one_ne_zero)
    (fun x hx ↦ (hN₀ x (h2δ hx)).trans (Real.le_coe_toNNReal N₀))
    (fun x hx ↦ (hN₁ x (h2δ hx)).trans (Real.le_coe_toNNReal N₁))).mono
      (self_subset_thickening (by exact_mod_cast hδ) S)⟩

private lemma contDiffOn_comp_extChartAt_symm_interior
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {k : ℕ∞} {u : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k u) (p : M) :
    ContDiffOn ℝ k (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm) (halfSpaceInteriorTarget (n := n) p) :=
  contMDiffOn_iff_contDiffOn.mp <| hu.comp_contMDiffOn <|
    ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) p).of_le
      (WithTop.coe_le_coe.mpr le_top)).mono (halfSpaceInteriorTarget_subset_target p)

/-- Every `C³` function on a smooth manifold with boundary is locally `C^{2,α}` on the interior
for every `α ≤ 1`. -/
theorem isLocC2Alpha_of_contMDiff_three [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] {α : ℝ≥0} (hα1 : α ≤ 1) {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 3 u) : IsLocC2Alpha n α u := by
  refine ⟨hu.of_le (by norm_cast), fun p S hS hSsub ↦ ?_⟩
  have hU := isOpen_halfSpaceInteriorTarget (n := n) p
  obtain ⟨K, hK⟩ := holderOnWith_of_contDiffOn_one_of_isCompact hα1 hU hS hSsub
    (((contDiffOn_comp_extChartAt_symm_interior hu p).fderiv_of_isOpen hU (m := 2)
      (by norm_num)).fderiv_of_isOpen hU (m := 1) (by norm_num))
  exact ⟨K, (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mp hK⟩

/-- Local `C^{2,α}` regularity is downward-monotone in the Hölder exponent `α`. -/
theorem isLocC2Alpha_of_le [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {α β : ℝ≥0} (hβα : β ≤ α) {u : M → ℝ} (hu : IsLocC2Alpha n α u) : IsLocC2Alpha n β u :=
  ⟨hu.1, fun p S hS hSsub ↦ by
    obtain ⟨K, hK⟩ := hu.2 p S hS hSsub
    obtain ⟨C, hC⟩ := hS.isBounded.subset_closedBall (0 : E)
    exact ⟨_, holderOnWith_of_le_of_dist_le_const (D := (max 0 (2 * C)).toNNReal) hβα
      (fun x hx y hy ↦ (show dist x y ≤ 2 * C by
        linarith [dist_triangle_right x y (0 : E), mem_closedBall.mp (hC hx),
          mem_closedBall.mp (hC hy)]).trans ((le_max_right 0 _).trans (Real.le_coe_toNNReal _)))
      hK⟩⟩

private lemma not_continuous_indicator_singleton [T2Space M] [ConnectedSpace M] [Nontrivial M]
    (x₀ : M) : ¬ Continuous (Set.indicator {x₀} fun _ : M ↦ (1 : ℝ)) := fun hc ↦ by
  have hopen : IsOpen ({x₀} : Set M) := by
    have hpre : (Set.indicator {x₀} fun _ : M ↦ (1 : ℝ)) ⁻¹' Set.Ioi (0 : ℝ) = {x₀} := by
      ext y; by_cases hy : y = x₀ <;> simp [hy]
    exact hpre ▸ isOpen_Ioi.preimage hc
  rcases isClopen_iff.mp ⟨isClosed_singleton, hopen⟩ with h | h
  · exact Set.singleton_ne_empty x₀ h
  · obtain ⟨y, hy⟩ := exists_ne x₀
    exact hy (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ y))

/-- **Non-tautology negative witness for `IsLocC2Alpha`**: on any connected Hausdorff nontrivial
manifold with boundary, the indicator of a singleton is discontinuous and hence not locally
`C^{2,α}`. -/
theorem not_isLocC2Alpha_indicator_singleton [T2Space M] [ConnectedSpace M] [Nontrivial M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (x₀ : M) (α : ℝ≥0) :
    ¬ IsLocC2Alpha n α (Set.indicator {x₀} fun _ : M ↦ (1 : ℝ)) := fun hu ↦
  not_continuous_indicator_singleton x₀ hu.1.continuous

/-- **Non-tautology negative witness for `IsRiemannianHolderWith`**: on any connected Hausdorff
nontrivial `C¹` Riemannian manifold with boundary, the indicator of a singleton fails intrinsic
Riemannian `α`-Hölder continuity for every `α > 0`. -/
theorem not_isRiemannianHolderWith_indicator_singleton [T2Space M] [ConnectedSpace M] [Nontrivial M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (x₀ : M) {A α : ℝ≥0} (hα : 0 < α) :
    ¬ IsRiemannianHolderWith n A α (Set.indicator {x₀} fun _ : M ↦ (1 : ℝ)) := fun h ↦ by
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡∂ (n + 1)) M
  exact not_continuous_indicator_singleton x₀
    (HolderWith.continuous (C := A) (r := α) (fun x y ↦ h x y) hα)

/-- **Chart pullback of intrinsic Riemannian Hölder functions.** On any compact subset `S` of the
interior slice `halfSpaceInteriorTarget p` of a half-space chart on a Hausdorff preconnected smooth
Riemannian manifold with boundary, there exists a uniform Lipschitz factor `L : ℝ≥0` (depending
only on `M`, the metric, `p`, and `S`) such that every intrinsically `(A, α)`-Hölder function `f`
pulls back to an `(A · L^α, α)`-Hölder function on `S`. -/
theorem exists_holderOnWith_comp_extChartAt_symm_of_isRiemannianHolderWith
    [T2Space M] [PreconnectedSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ E (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (p : M) {S : Set E} (hS : IsCompact S) (hSsub : S ⊆ halfSpaceInteriorTarget (n := n) p) :
    ∃ L : ℝ≥0, ∀ {A α : ℝ≥0} {f : M → ℝ}, IsRiemannianHolderWith n A α f →
      HolderOnWith (A * L ^ (α : ℝ)) α (f ∘ (extChartAt (𝓡∂ (n + 1)) p).symm) S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) M
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric (𝓡∂ (n + 1)) M
  let φ := extChartAt (𝓡∂ (n + 1)) p
  have hsymm_c1 : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ (n + 1)) 1 φ.symm (halfSpaceInteriorTarget (n := n) p) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) p).of_le
      (WithTop.coe_le_coe.mpr le_top)).mono (halfSpaceInteriorTarget_subset_target p)
  choose r hr C hClip using fun x : S ↦
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
      (hsymm_c1.contMDiffAt ((isOpen_halfSpaceInteriorTarget p).mem_nhds (hSsub x.2)))
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : S ↦ ball x.1 (r x / 2))
    (fun _ ↦ isOpen_ball) (fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (half_pos (hr _))⟩)
  have htne : t.Nonempty := by
    obtain ⟨a, ha⟩ := hSne; obtain ⟨x, hxt, -⟩ := mem_iUnion₂.mp (ht ha); exact ⟨x, hxt⟩
  let δ : ℝ := t.inf' htne fun x ↦ r x / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff htne).mpr fun x _ ↦ half_pos (hr x)
  have hφc : ContinuousOn φ.symm S :=
    (continuousOn_extChartAt_symm p).mono (hSsub.trans (halfSpaceInteriorTarget_subset_target p))
  obtain ⟨D, hD⟩ := (hS.prod hS).exists_bound_of_continuousOn
    (continuous_dist.comp_continuousOn (hφc.prodMap hφc))
  let L : ℝ≥0 := max (t.sup C) (D.toNNReal / δ.toNNReal)
  have hL_lip : LipschitzOnWith L φ.symm S := fun a ha b hb ↦ by
    by_cases hab : dist a b < δ
    · obtain ⟨x, hxt, hax⟩ := mem_iUnion₂.mp (ht ha)
      have hrx : δ ≤ r x / 2 := Finset.inf'_le (f := fun y ↦ r y / 2) hxt
      exact (hClip x (ball_subset_ball (by linarith [hr x]) hax) (by
        rw [mem_ball] at hax ⊢; linarith [dist_triangle b a x.1, dist_comm b a])).trans
        (by gcongr; exact (Finset.le_sup hxt).trans (le_max_left _ _))
    · push Not at hab
      have hba : dist (φ.symm a) (φ.symm b) ≤ D := by
        simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hD (a, b) ⟨ha, hb⟩
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal <|
        calc dist (φ.symm a) (φ.symm b) ≤ (D.toNNReal : ℝ) := hba.trans (Real.le_coe_toNNReal D)
          _ = ((D.toNNReal / δ.toNNReal : ℝ≥0) : ℝ) * δ := by
              push_cast; rw [Real.coe_toNNReal δ hδ.le, div_mul_cancel₀ _ hδ.ne']
          _ ≤ (L : ℝ) * dist a b := by
              gcongr; exact_mod_cast le_max_right (t.sup C) (D.toNNReal / δ.toNNReal)
  refine ⟨L, fun {A α f} hf a ha b hb ↦ ?_⟩
  calc edist (f (φ.symm a)) (f (φ.symm b))
      ≤ (A : ℝ≥0∞) * edist (φ.symm a) (φ.symm b) ^ (α : ℝ) := hf _ _
    _ ≤ (A : ℝ≥0∞) * ((L : ℝ≥0∞) * edist a b) ^ (α : ℝ) := by gcongr; exact hL_lip ha hb
    _ = ((A * L ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) * edist a b ^ (α : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ α.coe_nonneg, ← mul_assoc, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg]

end PredicateLemmas

/-! ### 2. Weak formulation and De Giorgi–Schauder interior bootstrap on chart balls -/

section InteriorBootstrap

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma integral_matrixBilinearForm_gradient_eq_neg_divMatrixGradient
    {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {g : E → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ a y i j) Ω) (hg : ContDiffOn ℝ 2 g Ω) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x, matrixBilinearForm (a x) (∇ (ψ : E → ℝ) x) (∇ g x) =
      -∫ x, ψ x * divMatrixGradient a g x := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let q : Fin (n + 1) → E → ℝ := fun i y ↦ matrixBilinearForm (a y) (b i) (∇ g y)
  have hq : ∀ i, ContDiffOn ℝ 1 (q i) Ω := fun i ↦ by
    rw [show q i = fun y ↦ ∑ j, a y i j * fderiv ℝ g y (b j) from funext fun y ↦ by
      dsimp only [q]; rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
      simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_eq_single i]
      · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
        simp only [PiLp.single_apply, ite_true, one_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
      · intro k _ hki; change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0
        rw [show (EuclideanSpace.single i (1 : ℝ)) k = 0 by simp [hki], zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim]
    exact ContDiffOn.sum fun j _ ↦
      (ha i j).mul ((hg.fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const)
  have hqd : ∀ i, LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (q i) x (b i)) Ω volume := fun i ↦
    (((hq i).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const).congr
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (Ω.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv) |>.locallyIntegrableOn Ω.isOpen.measurableSet
  have hqweak : ∀ i, HasWeakLineDerivOn volume Ω (q i) (fun x ↦ lineDeriv ℝ (q i) x (b i)) (b i) :=
    fun i ↦ hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq i).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) (hqd i)
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (Ω.isOpen.mem_nhds hx)).lineDifferentiableAt.hasLineDerivAt)
  calc ∫ x, matrixBilinearForm (a x) (∇ (ψ : E → ℝ) x) (∇ g x)
      = ∑ i, ∫ x, lineDeriv ℝ (ψ : E → ℝ) x (b i) * q i x := by
        rw [← integral_finsetSum _ fun i _ ↦ by
          simpa only [smul_eq_mul] using
            integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn ψ (b i)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hψd : ∀ v, lineDeriv ℝ (ψ : E → ℝ) x v = fderiv ℝ (ψ : E → ℝ) x v := fun v ↦
          (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        simpa only [hψd, ← inner_gradient_left] using
          (sum_inner_mul_matrixBilinearForm (A := a x) (∇ (ψ : E → ℝ) x) (∇ g x)).symm
    _ = -∫ x, ψ x * divMatrixGradient a g x := by
        simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul ψ]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ ψ.integrable_smul (hqd i))]
        simp only [Finset.mul_sum, divMatrixGradient_def, b, q, smul_eq_mul]

private lemma energyFormH1_eq_setIntegral_of_divMatrixGradient
    {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {g F : E → ℝ} {U : W1p volume Ω 2}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ a y i j) Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hF2 : MemLp F 2 (volume.restrict Ω)) (hUgrad : W1p.gradient U =ᵐ[volume.restrict Ω] ∇ g)
    (hFeq : ∀ z ∈ (Ω : Set E), -divMatrixGradient a g z = F z) :
    ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 U (v : W1p volume Ω 2) =
      ∫ z in Ω, F z * W1p.value (v : W1p volume Ω 2) z := fun v ↦
  ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hF2.toLp F) U).2 fun ψ ↦ by
    change energyFormH1 a 0 0 U _ = _; rw [energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ z in Ω, matrixBilinearForm (a z)
          (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) z) (W1p.gradient U z) =
        ∫ z, matrixBilinearForm (a z) (∇ (ψ : E → ℝ) z) (∇ g z) :=
      (integral_congr_ae <| by
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ, hUgrad]
          with z hψz hUz
        rw [W1p.gradient_ofTestFunctionₗ, hψz, hUz]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          simp [gradient, fderiv_of_notMem_tsupport ℝ fun hz' ↦ hz (ψ.tsupport_subset hz')])
    rw [h1, integral_matrixBilinearForm_gradient_eq_neg_divMatrixGradient ha hg ψ, ← integral_neg,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [ψ.zero_on_compl hz]]
    refine integral_congr_ae ?_
    filter_upwards [hF2.coeFn_toLp, self_mem_ae_restrict Ω.isOpen.measurableSet] with z hzF hzΩ
    rw [hzF, ← hFeq z hzΩ]; ring) v |>.trans
    (integral_congr_ae (hF2.coeFn_toLp.mono fun z hzF ↦ by dsimp only; rw [hzF]))

private lemma abs_rpow_sub_rpow_le {q : ℝ} (hq : 2 < q) {M₀ : ℝ≥0} {s t : ℝ}
    (hs0 : 0 ≤ s) (hsM : s ≤ M₀) (ht0 : 0 ≤ t) (htM : t ≤ M₀) :
    |s ^ (q - 1) - t ^ (q - 1)| ≤ ((q - 1) * (M₀ : ℝ) ^ (q - 2)) * |s - t| := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) (M₀ : ℝ),
      HasDerivWithinAt (fun y : ℝ ↦ y ^ (q - 1)) ((q - 1) * x ^ (q - 2)) (Icc 0 (M₀ : ℝ)) x :=
    fun x _ ↦ by
      simpa only [show q - 1 - 1 = q - 2 by ring] using
        (Real.hasDerivAt_rpow_const (x := x) (p := q - 1) (Or.inr (by linarith))).hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) (M₀ : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h1 (fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith))
      ⟨ht0, htM⟩ ⟨hs0, hsM⟩

private lemma holderOnWith_mul_real {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f g : X → ℝ} {Kf Kg Mf Mg α : ℝ≥0} (hf : HolderOnWith Kf α f S) (hg : HolderOnWith Kg α g S)
    (hMf : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hMg : ∀ x ∈ S, ‖g x‖ ≤ Mg) :
    HolderOnWith (Mf * Kg + Mg * Kf) α (fun x ↦ f x * g x) S :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ hf hg hMf hMg).mono_const <|
    mul_le_of_le_one_left zero_le <| by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by simp [Real.norm_eq_abs]

private lemma degiorgi_const_le_of_bounds {x₀ : E} {r : ℝ} (hr : 0 < r)
    {C₀ lamD CF : ℝ} (hC₀ : 0 ≤ C₀) (hlamD : 0 < lamD) (hCF : 0 ≤ CF) {γ M₀ rExp : ℝ≥0}
    {U : W1p volume (⟨ball x₀ (4 * r), isOpen_ball⟩ : Opens E) 2} {ũ F : E → ℝ}
    (hUval : W1p.value U =ᵐ[volume.restrict (ball x₀ (4 * r))] ũ)
    (hũ : ∀ z, 0 ≤ ũ z ∧ ũ z ≤ M₀)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (ball x₀ (4 * r))))
    (hF : ∀ z ∈ ball x₀ (4 * r), ‖F z‖ ≤ CF) :
    (C₀ * r ^ (-(γ : ℝ)) *
      (r ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * √(∫ y in ball x₀ (4 * r), W1p.value U y ^ 2) +
        r ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (rExp : ℝ)) *
          (eLpNorm F rExp (volume.restrict (ball x₀ (4 * r)))).toReal / lamD)).toNNReal ≤
    (C₀ * r ^ (-(γ : ℝ)) *
      (r ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * ((M₀ : ℝ) * √(volume.real (ball x₀ (4 * r)))) +
        r ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (rExp : ℝ)) *
          (CF * (volume (ball x₀ (4 * r)) ^ (1 / (rExp : ℝ))).toReal) / lamD)).toNNReal := by
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ (4 * r))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hL2 : √(∫ y in ball x₀ (4 * r), W1p.value U y ^ 2) ≤
      (M₀ : ℝ) * √(volume.real (ball x₀ (4 * r))) :=
    (Real.sqrt_le_sqrt (y := (M₀ : ℝ) ^ 2 * volume.real (ball x₀ (4 * r))) <| by
      rw [show (M₀ : ℝ) ^ 2 * volume.real (ball x₀ (4 * r)) =
          ∫ _ in ball x₀ (4 * r), (M₀ : ℝ) ^ 2 by rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine integral_mono_ae (Lp.memLp (W1p.value U)).integrable_sq (integrable_const _) ?_
      filter_upwards [hUval] with y hy; rw [hy]; exact pow_le_pow_left₀ (hũ y).1 (hũ y).2 2
    ).trans_eq <| by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq M₀.coe_nonneg]
  have hLr : (eLpNorm F rExp (volume.restrict (ball x₀ (4 * r)))).toReal ≤
      CF * (volume (ball x₀ (4 * r)) ^ (1 / (rExp : ℝ))).toReal := by
    have hle := eLpNorm_le_of_ae_bound (p := (rExp : ℝ≥0∞)) hF_meas
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (ae_of_all _ hF))
    rw [Measure.restrict_apply_univ] at hle
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne) ENNReal.ofReal_ne_top)
      hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCF, ENNReal.coe_toReal] at hto
    rw [one_div]; linarith
  refine Real.toNNReal_mono ?_; gcongr

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

private theorem exists_uniform_degiorgi_holder_on_ball (p : M) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ (4 * r) ⊆ halfSpaceInteriorTarget (n := n) p)
    {h : M → ℝ} (hh : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 h)
    {q : ℝ} (hq : 2 < q) (M₀ b : ℝ≥0) :
    ∃ (γ C_DG : ℝ≥0), 0 < γ ∧ γ ≤ 1 ∧
      ∀ {u V : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u → Continuous V →
        (∀ x, 0 ≤ u x ∧ u x ≤ M₀) → (∀ x, 0 ≤ V x ∧ V x ≤ b) →
        (∀ x ∈ (𝓡∂ (n + 1)).interior M,
          -laplaceBeltrami (𝓡∂ (n + 1)) u x + h x * u x = V x * (u x) ^ (q - 1)) →
        HolderOnWith C_DG γ (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm) (closedBall x₀ (2 * r)) := by
  let φ := extChartAt (𝓡∂ (n + 1)) p; let Ω : Opens E := ⟨ball x₀ (4 * r), isOpen_ball⟩
  have hKsub_t := hball.trans (halfSpaceInteriorTarget_subset_target p)
  have hΩK : (Ω : Set E) ⊆ closedBall x₀ (4 * r) := ball_subset_closedBall
  have hΩint : (Ω : Set E) ⊆ halfSpaceInteriorTarget (n := n) p := hΩK.trans hball
  obtain ⟨-, -, -, -, -, -, -, -, -, lamD, LamD, hUED⟩ :=
    exists_halfSpace_elliptic_bounds_on_compact p (isCompact_closedBall x₀ (4 * r)) hKsub_t
  have hUEΩ := hUED.mono_set hΩK
  have hA_c1 : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ halfSpaceChartDivMatrix p z i j) Ω := fun i j ↦
    ((contDiffOn_halfSpaceChartDivMatrix_entry (n := n) p i j).of_le (by simp)).mono
      (hΩK.trans hKsub_t)
  have hA_meas : AEStronglyMeasurable (halfSpaceChartDivMatrix p) (volume.restrict (Ω : Set E)) :=
    ContinuousOn.aestronglyMeasurable (β := Fin (n + 1) → Fin (n + 1) → ℝ)
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hA_c1 i j).continuousOn)
      Ω.isOpen.measurableSet
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hUEΩ.upper_nonneg hA_meas aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hz η ξ ↦ hUEΩ.upper_bound hz η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨Cρ, hCρ⟩ := (isCompact_closedBall x₀ (4 * r)).exists_bound_of_continuousOn
    ((contDiffOn_halfSpaceChartDensity p).continuousOn.mono hKsub_t)
  have hh_cont : ContinuousOn (h ∘ φ.symm) (closedBall x₀ (4 * r)) :=
    hh.continuous.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hKsub_t)
  obtain ⟨Ch, hCh⟩ := (isCompact_closedBall x₀ (4 * r)).exists_bound_of_continuousOn hh_cont
  let CF : ℝ := max 0 Cρ * ((b : ℝ) * (M₀ : ℝ) ^ (q - 1) + max 0 Ch * (M₀ : ℝ))
  let rExp : ℝ≥0 := (n + 2 : ℕ)
  obtain ⟨γ, C₀, hγ0, hγ1, hC₀, hDG⟩ := exists_holderOnWith_preciseRepresentative_of_memLp
    (mu := volume) (ι := Fin (n + 1)) (lam := lamD) (Lam := LamD)
    (by dsimp [rExp]; exact_mod_cast (show 1 < n + 2 by omega) : (1 : ℝ≥0) < rExp)
    (by simp only [Fintype.card_fin, rExp, NNReal.coe_natCast]; push_cast; linarith)
  let C_DG : ℝ≥0 := (C₀ * r ^ (-(γ : ℝ)) *
    (r ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * ((M₀ : ℝ) * √(volume.real (ball x₀ (4 * r)))) +
      r ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (rExp : ℝ)) *
        (CF * (volume (ball x₀ (4 * r)) ^ (1 / (rExp : ℝ))).toReal) / lamD)).toNNReal
  refine ⟨γ, C_DG, hγ0, hγ1, fun {u V} hu hV hu_bnds hV_bnds hpde ↦ ?_⟩
  let ũ : E → ℝ := u ∘ φ.symm; have hũ_c2 := contDiffOn_comp_extChartAt_symm_interior hu p
  obtain ⟨U, hUval, hUgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) (isOpen_halfSpaceInteriorTarget p)
    (hũ_c2.of_le one_le_two) (isCompact_closedBall x₀ (4 * r)) hΩK hball
  let F : E → ℝ := fun z ↦
    halfSpaceChartDensity p z * (V (φ.symm z) * (ũ z) ^ (q - 1) - h (φ.symm z) * ũ z)
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ω : Set E)) :=
    ((((contDiffOn_halfSpaceChartDensity p).continuousOn.mono hKsub_t).mul
      (((hV.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hKsub_t)).mul
        ((Real.continuous_rpow_const (by linarith : 0 ≤ q - 1)).comp_continuousOn
          (hũ_c2.continuousOn.mono hball))).sub
        (hh_cont.mul (hũ_c2.continuousOn.mono hball)))).mono hΩK).aestronglyMeasurable
      Ω.isOpen.measurableSet
  have hF_le : ∀ z ∈ ball x₀ (4 * r), ‖F z‖ ≤ CF := fun z hz ↦ by
    have hρz : |halfSpaceChartDensity p z| ≤ max 0 Cρ := (show |halfSpaceChartDensity p z| ≤ Cρ
      from by simpa [Real.norm_eq_abs] using hCρ z (hΩK hz)).trans (le_max_right 0 Cρ)
    have hhz : |h (φ.symm z)| ≤ max 0 Ch := (show |h (φ.symm z)| ≤ Ch from by
      simpa [Real.norm_eq_abs] using hCh z (hΩK hz)).trans (le_max_right 0 Ch)
    have huz := hu_bnds (φ.symm z); have hVz := hV_bnds (φ.symm z)
    rw [Real.norm_eq_abs]; dsimp only [F, ũ, Function.comp_apply]; rw [abs_mul]
    refine (mul_le_mul hρz (abs_sub _ _) (abs_nonneg _) (le_max_left 0 Cρ)).trans <|
      mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (le_max_left 0 Cρ)
    · rw [abs_mul, abs_of_nonneg hVz.1, abs_of_nonneg (Real.rpow_nonneg huz.1 _)]
      exact mul_le_mul hVz.2 (Real.rpow_le_rpow huz.1 huz.2 (by linarith))
        (Real.rpow_nonneg huz.1 _) b.coe_nonneg
    · rw [abs_mul, abs_of_nonneg huz.1]; exact mul_le_mul hhz huz.2 huz.1 (le_max_left 0 Ch)
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hF_memLp : ∀ s : ℝ≥0∞, MemLp F s (volume.restrict Ω) := fun s ↦
    MemLp.of_bound hF_meas CF ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ hF_le))
  have hF_eq : ∀ z ∈ (Ω : Set E), -divMatrixGradient (halfSpaceChartDivMatrix p) ũ z = F z :=
    fun z hz ↦ by
      have hdiv := halfSpace_chartDensity_mul_laplaceBeltrami_eq_divMatrixGradient p (hΩint hz)
        (hu (φ.symm z))
      have hp := hpde (φ.symm z) (mem_interior_of_mem_halfSpaceInteriorTarget (hΩint hz))
      dsimp only [F, ũ, Function.comp_apply]; rw [← hdiv]
      linarith [congrArg (halfSpaceChartDensity p z * ·) hp]
  have hhol_pr := hDG (K := closedBall x₀ (2 * r)) hUEΩ hA_meas (hF_memLp rExp)
    (energyFormH1_eq_setIntegral_of_divMatrixGradient hA_c1 (hũ_c2.mono hΩint) hcoeff
      (hF_memLp 2) hUgrad hF_eq) hr <| by
    rw [cthickening_closedBall hr.le (by positivity)]; exact closedBall_subset_ball (by linarith)
  have hpr_eq : EqOn (preciseRepresentative volume (W1p.value U)) ũ (closedBall x₀ (2 * r)) :=
    (eqOn_preciseRepresentative_of_continuousOn Ω.isOpen (W1p.hasWeakFDerivOn U).locallyIntegrableOn
      hUval (hũ_c2.continuousOn.mono hΩint)).mono (closedBall_subset_ball (by linarith))
  have hconst_le := degiorgi_const_le_of_bounds (n := n) (γ := γ) (rExp := rExp) hr hC₀.le
    hUEΩ.pos (by positivity : 0 ≤ CF) hUval (fun z ↦ hu_bnds (φ.symm z)) hF_meas hF_le
  exact fun x hx y hy ↦ by
    change edist (ũ x) (ũ y) ≤ _
    rw [← hpr_eq hx, ← hpr_eq hy]; exact (hhol_pr.mono_const hconst_le) x hx y hy

private theorem exists_uniform_c2alpha_on_chart_ball [T2Space M] [PreconnectedSpace M]
    (p : M) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ (4 * r) ⊆ halfSpaceInteriorTarget (n := n) p)
    {h : M → ℝ} (hh : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 h)
    {α : ℝ≥0} (hα : 0 < α) {q : ℝ} (hq : 2 < q) (M₀ b A : ℝ≥0) :
    ∃ (β B : ℝ≥0), 0 < β ∧
      ∀ {u V : M → ℝ}, IsLocC2Alpha n α u →
        (∀ x, 0 ≤ u x ∧ u x ≤ M₀) → (∀ x, 0 ≤ V x ∧ V x ≤ b) →
        IsRiemannianHolderWith n A α V → Continuous V →
        (∀ x ∈ (𝓡∂ (n + 1)).interior M,
          -laplaceBeltrami (𝓡∂ (n + 1)) u x + h x * u x = V x * (u x) ^ (q - 1)) →
        ContDiffOn ℝ 2 (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm) (ball x₀ (2 * r)) ∧
        (∀ z ∈ closedBall x₀ r, |u ((extChartAt (𝓡∂ (n + 1)) p).symm z)| ≤ B) ∧
        (∀ z ∈ closedBall x₀ r, ‖fderiv ℝ (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm) z‖ ≤ B) ∧
        (∀ z ∈ closedBall x₀ r,
          ‖iteratedFDeriv ℝ 2 (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm) z‖ ≤ B) ∧
        HolderOnWith B β (iteratedFDeriv ℝ 2 (u ∘ (extChartAt (𝓡∂ (n + 1)) p).symm))
          (closedBall x₀ r) := by
  let φ := extChartAt (𝓡∂ (n + 1)) p; let K₂ := closedBall x₀ (2 * r)
  have hK₂_sub : K₂ ⊆ halfSpaceInteriorTarget (n := n) p :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  have hU := isOpen_halfSpaceInteriorTarget (n := n) p
  obtain ⟨γ, C_DG, hγ0, -, hDG⟩ := exists_uniform_degiorgi_holder_on_ball p hr hball hh hq M₀ b
  let β : ℝ≥0 := min (min α γ) (1 / 2)
  have hβ0 : 0 < β := lt_min (lt_min hα hγ0) (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hβα : β ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hβγ : β ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨lam, Lam, Mb₀, -, -, -, hUE, -, hb_norm, -⟩ :=
    exists_halfSpace_elliptic_bounds_on_compact p (isCompact_closedBall x₀ (2 * r))
      (hK₂_sub.trans (halfSpaceInteriorTarget_subset_target p))
  choose Ka_fn hKa_fn using fun i j : Fin (n + 1) ↦
    holderOnWith_of_contDiffOn_one_of_isCompact hβ1.le hU (isCompact_closedBall x₀ (2 * r)) hK₂_sub
      (((contDiffOn_halfSpaceChartMetricInv_entry p i j).of_le (by simp)).mono
        (halfSpaceInteriorTarget_subset_target p))
  let Ka : ℝ≥0 := Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ Ka_fn i j
  obtain ⟨Kb, hKb⟩ := holderOnWith_of_contDiffOn_one_of_isCompact hβ1.le hU
    (isCompact_closedBall x₀ (2 * r)) hK₂_sub ((contDiffOn_halfSpaceChartDrift_interior p).of_le
      (by simp))
  have hh_c1 := contDiffOn_comp_extChartAt_symm_interior hh p
  obtain ⟨Kh, hKh⟩ := holderOnWith_of_contDiffOn_one_of_isCompact hβ1.le hU
    (isCompact_closedBall x₀ (2 * r)) hK₂_sub hh_c1
  obtain ⟨Mh₀, hMh₀⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
    (hh_c1.continuousOn.mono hK₂_sub)
  obtain ⟨LV, hLV⟩ := exists_holderOnWith_comp_extChartAt_symm_of_isRiemannianHolderWith p
    (isCompact_closedBall x₀ (2 * r)) hK₂_sub
  let D₂ : ℝ≥0 := (4 * r).toNNReal
  have hD₂ : ∀ x ∈ K₂, ∀ y ∈ K₂, dist x y ≤ (D₂ : ℝ) := fun x hx y hy ↦
    (by linarith [dist_triangle_right x y x₀, mem_closedBall.mp hx, mem_closedBall.mp hy] :
      dist x y ≤ 4 * r).trans (Real.le_coe_toNNReal _)
  let Ku : ℝ≥0 := C_DG * D₂ ^ ((γ : ℝ) - β); let KV : ℝ≥0 := (A * LV ^ (α : ℝ)) * D₂ ^ ((α : ℝ) - β)
  let Lpow : ℝ≥0 := ((q - 1) * (M₀ : ℝ) ^ (q - 2)).toNNReal
  let K_rhs : ℝ≥0 :=
    (Mh₀.toNNReal * Ku + M₀ * Kh) + (b * (Lpow * Ku) + ((M₀ : ℝ) ^ (q - 1)).toNNReal * KV)
  obtain ⟨C, -, hSchauder⟩ := exists_c2alpha_interior_bounds_of_sum_smul_fderiv_fderiv_add_fderiv
    (n := n) hβ0 hβ1 lam Lam hr Ka Mb₀.toNNReal Kb
  let B : ℝ≥0 := max M₀ (C * ((M₀ : ℝ) + K_rhs)).toNNReal
  refine ⟨β, B, hβ0, fun {u V} hu_reg hu_bnds hV_bnds hV_hol hV_cont hpde ↦ ?_⟩
  let ũ : E → ℝ := u ∘ φ.symm
  have hũ_c2 : ContDiffOn ℝ 2 ũ (ball x₀ (2 * r)) :=
    (contDiffOn_comp_extChartAt_symm_interior hu_reg.1 p).mono
      (ball_subset_closedBall.trans hK₂_sub)
  have hũ_β : HolderOnWith Ku β ũ K₂ :=
    holderOnWith_of_le_of_dist_le_const hβγ hD₂ (hDG hu_reg.1 hV_cont hu_bnds hV_bnds hpde)
  have hpow_β : HolderOnWith (Lpow * Ku) β (fun z ↦ (ũ z) ^ (q - 1)) K₂ :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [Real.dist_eq]
      calc |(ũ x) ^ (q - 1) - (ũ y) ^ (q - 1)|
          ≤ ((q - 1) * (M₀ : ℝ) ^ (q - 2)) * |ũ x - ũ y| :=
            abs_rpow_sub_rpow_le hq (hu_bnds (φ.symm x)).1 (hu_bnds (φ.symm x)).2
              (hu_bnds (φ.symm y)).1 (hu_bnds (φ.symm y)).2
        _ ≤ (Lpow : ℝ) * ((Ku : ℝ) * dist x y ^ (β : ℝ)) := by
            gcongr; · exact Real.le_coe_toNNReal _
            · simpa only [Real.dist_eq] using hũ_β.dist_le hx hy
        _ = ((Lpow * Ku : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ) := by push_cast; ring
  have hterm1 := holderOnWith_mul_real hKh hũ_β
    (fun z hz ↦ (hMh₀ z hz).trans (Real.le_coe_toNNReal _)) (fun z _ ↦ by
      dsimp only [ũ, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_bnds (φ.symm z)).1]; exact (hu_bnds (φ.symm z)).2)
  have hterm2 := holderOnWith_mul_real (holderOnWith_of_le_of_dist_le_const hβα hD₂ (hLV hV_hol))
    hpow_β (fun z _ ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (hV_bnds (φ.symm z)).1]; exact (hV_bnds (φ.symm z)).2)
    (fun z _ ↦ by
      dsimp only [ũ, Function.comp_apply]; have huz := hu_bnds (φ.symm z)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg huz.1 _)]
      exact (Real.rpow_le_rpow huz.1 huz.2 (by linarith)).trans (Real.le_coe_toNNReal _))
  have hLu_eq : ∀ z ∈ ball x₀ (2 * r), ∑ i, ∑ j, halfSpaceChartMetricInv p z i j •
        fderiv ℝ (fderiv ℝ ũ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ ũ z (halfSpaceChartDrift p z) =
      h (φ.symm z) * ũ z - V (φ.symm z) * (ũ z) ^ (q - 1) := fun z hz ↦ by
    have hz_int := hK₂_sub (ball_subset_closedBall hz)
    have hnondiv := halfSpace_laplaceBeltrami_eq_nondivergence p hz_int (hu_reg.1 (φ.symm z))
    have hp := hpde (φ.symm z) (mem_interior_of_mem_halfSpaceInteriorTarget hz_int)
    simp only [smul_eq_mul]; rw [← hnondiv]; dsimp only [ũ, Function.comp_apply]; linarith
  obtain ⟨hD2_hol, hD1_bnd, hD2_bnd⟩ := hSchauder (hUE.mono_set ball_subset_closedBall)
    (fun i j ↦ ((hKa_fn i j).mono ball_subset_closedBall).mono_const
      ((Finset.le_sup (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun j ↦ Ka_fn i j) (Finset.mem_univ i))))
    (fun z hz ↦ (hb_norm z (ball_subset_closedBall hz)).trans (Real.le_coe_toNNReal _))
    (hKb.mono ball_subset_closedBall) hũ_c2 (fun z _ ↦ by
      dsimp only [ũ, Function.comp_apply]
      rw [abs_of_nonneg (hu_bnds (φ.symm z)).1]; exact (hu_bnds (φ.symm z)).2)
    (fun ρ hρ ↦ (isLocC2Alpha_of_le hβα hu_reg).2 p (closedBall x₀ ρ) (isCompact_closedBall x₀ ρ)
      ((closedBall_subset_closedBall hρ.le).trans hK₂_sub)) (fun x hx y hy ↦ by
      dsimp only; rw [hLu_eq x hx, hLu_eq y hy]
      exact (hterm1.sub hterm2).mono ball_subset_closedBall x hx y hy)
  have hB_ge : C * ((M₀ : ℝ) + K_rhs) ≤ (B : ℝ) :=
    (Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right M₀ _)
  refine ⟨hũ_c2, fun z _ ↦ by
      rw [abs_of_nonneg (hu_bnds (φ.symm z)).1]
      exact (hu_bnds (φ.symm z)).2.trans (by exact_mod_cast le_max_left M₀ _),
    fun z hz ↦ (hD1_bnd z hz).trans hB_ge, fun z hz ↦ (hD2_bnd z hz).trans hB_ge,
    hD2_hol.mono_const (le_max_right M₀ _)⟩

end InteriorBootstrap

/-! ### 3. Countable interior cover, Cantor diagonal, and global compactness -/

section CoverAndDiagonal

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem exists_countable_interior_chart_ball_cover {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] :
    ∃ (P : ℕ → M) (X : ℕ → E) (R : ℕ → ℝ), (∀ i, 0 < R i) ∧
      (∀ i, closedBall (X i) (4 * R i) ⊆ halfSpaceInteriorTarget (n := n) (P i)) ∧
      ∀ y ∈ (𝓡∂ (n + 1)).interior M,
        ∃ i, y ∈ (extChartAt (𝓡∂ (n + 1)) (P i)).symm '' ball (X i) (R i) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ (chartAt (EuclideanHalfSpace (n + 1)) p).source)
    (fun p ↦ (chartAt (EuclideanHalfSpace (n + 1)) p).open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  let toE : (Fin (n + 1) → ℚ) → E := fun q ↦ WithLp.toLp 2 (fun j ↦ (q j : ℝ))
  let Idx := { t : {p // p ∈ s} × (Fin (n + 1) → ℚ) × ℕ //
    closedBall (toE t.2.1) (4 * (1 / (t.2.2 + 1 : ℝ))) ⊆
      halfSpaceInteriorTarget (n := n) t.1.1 }
  have hcover : ∀ y ∈ (𝓡∂ (n + 1)).interior M, ∃ t : Idx,
      y ∈ (extChartAt (𝓡∂ (n + 1)) t.1.1.1).symm '' ball (toE t.1.2.1) (1 / (t.1.2.2 + 1 : ℝ)) := by
    intro y hy; obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    have hyp_e : y ∈ (extChartAt (𝓡∂ (n + 1)) p).source := by rwa [extChartAt_source]
    let z := extChartAt (𝓡∂ (n + 1)) p y
    have hz_int : z ∈ halfSpaceInteriorTarget (n := n) p := by
      rw [← interior_extChartAt_target_eq p]
      exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ p) hyp).mp hy
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (isOpen_halfSpaceInteriorTarget p) z hz_int
    obtain ⟨m, hm⟩ := exists_nat_gt (5 / δ)
    have h5m : 5 * (1 / (m + 1 : ℝ)) < δ := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hδ).mp hm]
    have hq_ex : ∀ j : Fin (n + 1), ∃ r : ℚ,
        |(r : ℝ) - z j| < 1 / ((n + 1 : ℝ) * (m + 1 : ℝ)) := fun j ↦ by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (sub_lt_self (z j) (by positivity : 0 < 1 / ((n + 1 : ℝ) * (m + 1 : ℝ))))
      exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_ex
    have hdist_qz : dist (toE q) z < 1 / (m + 1 : ℝ) := by
      rw [dist_eq_norm, show toE q - z =
          ∑ j : Fin (n + 1), ((q j : ℝ) - z j) • EuclideanSpace.single j 1 by
        ext j; simp [toE, Pi.single_apply]]
      calc ‖∑ j : Fin (n + 1), ((q j : ℝ) - z j) • EuclideanSpace.single j (1 : ℝ)‖
          ≤ ∑ j : Fin (n + 1), |(q j : ℝ) - z j| := (norm_sum_le _ _).trans_eq <|
            Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ < ∑ _j : Fin (n + 1), (1 / ((n + 1 : ℝ) * (m + 1 : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hq j
        _ = 1 / (m + 1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]
    exact ⟨⟨⟨⟨p, hp⟩, q, m⟩, fun w hw ↦ hδsub <| by
        rw [mem_ball]; linarith [dist_triangle w (toE q) z, mem_closedBall.mp hw]⟩,
      z, by rwa [mem_ball, dist_comm], (extChartAt (𝓡∂ (n + 1)) p).left_inv hyp_e⟩
  have : Nonempty Idx := let ⟨y, hy⟩ := (dense_interior_of_halfSpace (n := n) (M := M)).nonempty
    let ⟨t, _⟩ := hcover y hy; ⟨t⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Idx
  refine ⟨fun i ↦ (enum i).1.1.1, fun i ↦ toE (enum i).1.2.1,
    fun i ↦ 1 / ((enum i).1.2.2 + 1 : ℝ), fun i ↦ by positivity, fun i ↦ (enum i).2, fun y hy ↦ ?_⟩
  obtain ⟨t, ht⟩ := hcover y hy; obtain ⟨i, rfl⟩ := henum t; exact ⟨i, ht⟩

private theorem exists_cantor_c2_subseq {X : ℕ → E} {R : ℕ → ℝ} (hR : ∀ i, 0 < R i)
    {f : ℕ → ℕ → E → ℝ}
    (hbnd : ∀ i, ∃ (β B : ℝ≥0), 0 < β ∧
      (∀ k, ContDiffOn ℝ 2 (f i k) (ball (X i) (2 * R i))) ∧
      (∀ k, ∀ z ∈ closedBall (X i) (R i), |f i k z| ≤ B) ∧
      (∀ k, ∀ z ∈ closedBall (X i) (R i), ‖fderiv ℝ (f i k) z‖ ≤ B) ∧
      (∀ k, ∀ z ∈ closedBall (X i) (R i), ‖iteratedFDeriv ℝ 2 (f i k) z‖ ≤ B) ∧
      (∀ k, HolderOnWith B β (iteratedFDeriv ℝ 2 (f i k)) (closedBall (X i) (R i)))) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, ∃ (v : E → ℝ) (v₁ : E → E →L[ℝ] ℝ) (v₂ : E → E →L[ℝ] E →L[ℝ] ℝ),
        ContinuousOn v (closedBall (X i) (R i)) ∧ ContDiffOn ℝ 2 v (ball (X i) (R i)) ∧
        TendstoUniformlyOn (fun k ↦ f i (φ k)) v atTop (closedBall (X i) (R i)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (f i (φ k))) v₁ atTop (closedBall (X i) (R i)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (f i (φ k)))) v₂ atTop
          (closedBall (X i) (R i)) ∧
        ∀ z ∈ ball (X i) (R i), fderiv ℝ v z = v₁ z ∧ fderiv ℝ (fderiv ℝ v) z = v₂ z := by
  choose β B hβ hc2 h0 h1 h2 hhol using hbnd
  choose τ_step v_step v1_step v2_step hτ_mono hv_cont hv_c2 hv0 hv1 hv2 hvd using
    fun (i : ℕ) (σ : ℕ → ℕ) ↦ exists_c2_subseq_of_uniform_c2alpha_ball (hβ i) (hR i)
      (fun k ↦ hc2 i (σ k)) (fun k ↦ h0 i (σ k)) (fun k ↦ h1 i (σ k)) (fun k ↦ h2 i (σ k))
      (fun k ↦ hhol i (σ k))
  let chain : ℕ → ℕ → ℕ := Nat.rec id (fun i prev ↦ prev ∘ τ_step i prev)
  have hchain_mono : ∀ i, StrictMono (chain i) := fun i ↦
    Nat.rec strictMono_id (fun j ih ↦ ih.comp (hτ_mono j (chain j))) i
  have hchain_sub : ∀ i j, i ≤ j → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ chain j = chain i ∘ ρ := by
    intro i j hij; induction hij with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ρ, hρ, hm⟩ := ih
      exact ⟨ρ ∘ τ_step m (chain m), hρ.comp (hτ_mono m (chain m)), by
        change chain m ∘ τ_step m (chain m) = _; rw [hm]; rfl⟩
  let φ : ℕ → ℕ := fun k ↦ chain (k + 1) k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    hchain_mono (k + 1) (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((hτ_mono (k + 1) (chain (k + 1))).id_le (k + 1)))
  have hdiag : ∀ {F : Type} [PseudoMetricSpace F] (i : ℕ) (g : ℕ → E → F) (lim : E → F) (S : Set E),
      TendstoUniformlyOn (fun k ↦ g (chain (i + 1) k)) lim atTop S →
      TendstoUniformlyOn (fun k ↦ g (φ k)) lim atTop S := fun i g lim S hlim ↦ by
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim ε hε)
    refine eventually_atTop.mpr ⟨max i N, fun k hk z hz ↦ ?_⟩
    obtain ⟨ρ, hρ, hceq⟩ :=
      hchain_sub (i + 1) (k + 1) (Nat.succ_le_succ ((le_max_left i N).trans hk))
    rw [show φ k = chain (i + 1) (ρ k) from congrFun hceq k]
    exact hN (ρ k) (((le_max_right i N).trans hk).trans (hρ.id_le k)) z hz
  exact ⟨φ, hφ_mono, fun i ↦ ⟨v_step i (chain i), v1_step i (chain i), v2_step i (chain i),
    hv_cont i (chain i), hv_c2 i (chain i), hdiag i (f i) _ _ (hv0 i (chain i)),
    hdiag i (fun m ↦ fderiv ℝ (f i m)) _ _ (hv1 i (chain i)),
    hdiag i (fun m ↦ fderiv ℝ (fderiv ℝ (f i m))) _ _ (hv2 i (chain i)), hvd i (chain i)⟩⟩

end CoverAndDiagonal

section MainTheorem

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem exists_tendstoUniformly_subseq_of_isRiemannianHolderWith
    {A α b : ℝ≥0} (hα : 0 < α) {V : ℕ → M → ℝ} (hV0 : ∀ k x, 0 ≤ V k x)
    (hVb : ∀ k x, V k x ≤ b) (hV_hol : ∀ k, IsRiemannianHolderWith n A α (V k)) :
    (∀ k, Continuous (V k)) ∧ ∃ (φ : ℕ → ℕ) (VLim : M → ℝ),
      StrictMono φ ∧ Continuous VLim ∧ TendstoUniformly (fun k ↦ V (φ k)) VLim atTop := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric (𝓡∂ (n + 1)) M
  have hVk : ∀ k, HolderWith A α (V k) := fun k x y ↦ hV_hol k x y
  let W (k : ℕ) : BoundedContinuousFunction M ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨V k, (hVk k).continuous hα⟩
  have hEqui : Equicontinuous ((↑) : range W → M → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (A : ℝ) * t ^ (α : ℝ))
    · have hc : Continuous (fun t : ℝ ↦ (A : ℝ) * t ^ (α : ℝ)) :=
        continuous_const.mul (Real.continuous_rpow_const α.coe_nonneg)
      simpa only [Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', mul_zero] using hc.tendsto 0
    · intro x y ⟨_, k, rfl⟩; exact (hVk k).dist_le x y
  obtain ⟨q, -, φ, hφ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) b)
    (isCompact_closedBall _ _) (range W) (fun _ x ⟨k, hk⟩ ↦ by
      rw [← hk, mem_closedBall_zero_iff, Real.norm_eq_abs]
      change |V k x| ≤ b; rw [abs_of_nonneg (hV0 k x)]; exact hVb k x) hEqui).tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨fun k ↦ (hVk k).continuous hα, φ, q, hφ, q.continuous,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩

/-- **Global `C²_loc(M^\circ) ∩ C⁰(M)` subsequential compactness for semilinear Dirichlet elliptic
solutions on a compact connected Riemannian manifold with boundary.**
Let `(u_k, V_k)` be locally `C^{2,α}` nonnegative solutions of `-Δ_g u_k + h u_k = V_k u_k^{q-1}`
in `M^\circ` with `u_k = 0` on `∂M`, uniformly bounded `0 ≤ u_k ≤ M₀`, `0 ≤ V_k ≤ b`, and uniformly
`α`-Hölder `V_k` (`α > 0`, `q > 2`, `h ∈ C¹(M)`). Then a subsequence converges uniformly on `M`
(and in `C²_loc` on `M^\circ`) to a continuous `(uLim, VLim)` with `uLim ∈ C²(M^\circ)`,
`uLim = 0` on `∂M`, solving `-Δ_g uLim + h uLim = VLim uLim^{q-1}` in `M^\circ`. -/
theorem exists_c2_interior_uniform_subseq_of_dirichlet_semilinear
    {h : M → ℝ} (hh : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 h)
    {α : ℝ≥0} (hα : 0 < α) {q : ℝ} (hq : 2 < q) {M₀ b A : ℝ≥0} {u V : ℕ → M → ℝ}
    (hu_reg : ∀ k, IsLocC2Alpha n α (u k))
    (hu_nonneg : ∀ k x, 0 ≤ u k x) (hu_le : ∀ k x, u k x ≤ M₀)
    (hu_bdry : ∀ k, ∀ z ∈ (𝓡∂ (n + 1)).boundary M, u k z = 0)
    (hV_nonneg : ∀ k x, 0 ≤ V k x) (hV_le : ∀ k x, V k x ≤ b)
    (hV_hol : ∀ k, IsRiemannianHolderWith n A α (V k))
    (hpde : ∀ k, ∀ x ∈ (𝓡∂ (n + 1)).interior M,
      -laplaceBeltrami (𝓡∂ (n + 1)) (u k) x + h x * u k x = V k x * (u k x) ^ (q - 1)) :
    ∃ (φ : ℕ → ℕ) (uLim VLim : M → ℝ),
      StrictMono φ ∧ Continuous uLim ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 uLim ((𝓡∂ (n + 1)).interior M) ∧ Continuous VLim ∧
      (∀ x, 0 ≤ VLim x ∧ VLim x ≤ b) ∧ (∀ x, 0 ≤ uLim x ∧ uLim x ≤ M₀) ∧
      (∀ z ∈ (𝓡∂ (n + 1)).boundary M, uLim z = 0) ∧
      TendstoUniformly (fun k ↦ u (φ k)) uLim atTop ∧
      TendstoUniformly (fun k ↦ V (φ k)) VLim atTop ∧
      ∀ x ∈ (𝓡∂ (n + 1)).interior M,
        -laplaceBeltrami (𝓡∂ (n + 1)) uLim x + h x * uLim x = VLim x * (uLim x) ^ (q - 1) := by
  obtain ⟨hV_cont, φ₀, VLim, hφ₀, hVLim_cont, hVLim_unif⟩ :=
    exists_tendstoUniformly_subseq_of_isRiemannianHolderWith (n := n) hα hV_nonneg hV_le hV_hol
  obtain ⟨P, X, R, hR, h4sub, hcover⟩ :=
    exists_countable_interior_chart_ball_cover (n := n) (M := M)
  obtain ⟨ψ, hψ, hball_lim⟩ := exists_cantor_c2_subseq
    (f := fun i k ↦ u (φ₀ k) ∘ (extChartAt (𝓡∂ (n + 1)) (P i)).symm) hR fun i ↦ by
    obtain ⟨β, B, hβ, hest⟩ :=
      exists_uniform_c2alpha_on_chart_ball (P i) (hR i) (h4sub i) hh hα hq M₀ b A
    have hres := fun k ↦ hest (hu_reg (φ₀ k)) (fun x ↦ ⟨hu_nonneg (φ₀ k) x, hu_le (φ₀ k) x⟩)
      (fun x ↦ ⟨hV_nonneg (φ₀ k) x, hV_le (φ₀ k) x⟩) (hV_hol (φ₀ k)) (hV_cont (φ₀ k))
      (hpde (φ₀ k))
    exact ⟨β, B, hβ, fun k ↦ (hres k).1, fun k ↦ (hres k).2.1, fun k ↦ (hres k).2.2.1,
      fun k ↦ (hres k).2.2.2.1, fun k ↦ (hres k).2.2.2.2⟩
  choose v v₁ v₂ _ hv_c2 hv_unif hv1_unif hv2_unif hvd using hball_lim
  let φ : ℕ → ℕ := φ₀ ∘ ψ; let uLim : M → ℝ := fun x ↦ limUnder atTop (fun k ↦ u (φ k) x)
  have hV_unif : TendstoUniformly (fun k ↦ V (φ k)) VLim atTop :=
    fun U hU ↦ hψ.tendsto_atTop.eventually (hVLim_unif U hU)
  have hu_tendsto : ∀ x : M, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (uLim x)) := fun x ↦ by
    by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
    · obtain ⟨i, z, hz, rfl⟩ := hcover x hx
      exact tendsto_nhds_limUnder ⟨v i z, (hv_unif i).tendsto_at (ball_subset_closedBall hz)⟩
    · have hbd := ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hx
      exact tendsto_nhds_limUnder ⟨0, by simp only [hu_bdry _ x hbd]; exact tendsto_const_nhds⟩
  have huLim_eq_v : ∀ i, ∀ z ∈ closedBall (X i) (R i),
      uLim ((extChartAt (𝓡∂ (n + 1)) (P i)).symm z) = v i z := fun i z hz ↦
    tendsto_nhds_unique (hu_tendsto _) ((hv_unif i).tendsto_at hz)
  have huLim_bnds : ∀ x, 0 ≤ uLim x ∧ uLim x ≤ M₀ := fun x ↦
    ⟨ge_of_tendsto' (hu_tendsto x) fun k ↦ hu_nonneg (φ k) x,
     le_of_tendsto' (hu_tendsto x) fun k ↦ hu_le (φ k) x⟩
  have hball_eq_ev : ∀ i, ∀ z ∈ ball (X i) (R i),
      uLim ∘ (extChartAt (𝓡∂ (n + 1)) (P i)).symm =ᶠ[𝓝 z] v i := fun i z hz ↦
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      huLim_eq_v i w (ball_subset_closedBall hw)
  have hz4 : ∀ {i z}, z ∈ ball (X i) (R i) → z ∈ halfSpaceInteriorTarget (n := n) (P i) :=
    fun {i _} hz ↦ h4sub i (ball_subset_closedBall (ball_subset_ball (by linarith [hR i]) hz))
  let W : ℕ → Set M := fun i ↦ (chartAt (EuclideanHalfSpace (n + 1)) (P i)).source ∩
    (extChartAt (𝓡∂ (n + 1)) (P i)) ⁻¹' ball (X i) (R i)
  have hW_mem : ∀ {i z}, z ∈ ball (X i) (R i) → (extChartAt (𝓡∂ (n + 1)) (P i)).symm z ∈ W i :=
    fun {i z} hz ↦ ⟨mem_chart_source_of_mem_halfSpaceInteriorTarget (hz4 hz), by
      change extChartAt (𝓡∂ (n + 1)) (P i) ((extChartAt (𝓡∂ (n + 1)) (P i)).symm z) ∈ ball (X i) _
      rwa [(extChartAt (𝓡∂ (n + 1)) (P i)).right_inv (halfSpaceInteriorTarget_subset_target _
        (hz4 hz))]⟩
  have huLim_c2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 uLim ((𝓡∂ (n + 1)).interior M) := fun x hx ↦ by
    obtain ⟨i, z, hz, rfl⟩ := hcover x hx; let φi := extChartAt (𝓡∂ (n + 1)) (P i)
    have hev : uLim =ᶠ[𝓝 (φi.symm z)] v i ∘ φi :=
      (isOpen_extChartAt_preimage (I := 𝓡∂ (n + 1)) (P i) isOpen_ball).mem_nhds (hW_mem hz)
        |> Filter.eventually_of_mem <| fun y hy ↦ by
          have h1 := huLim_eq_v i (φi y) (ball_subset_closedBall hy.2)
          rwa [φi.left_inv (by rw [extChartAt_source]; exact hy.1)] at h1
    have hv_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (v i) (φi (φi.symm z)) := by
      rw [φi.right_inv (halfSpaceInteriorTarget_subset_target _ (hz4 hz))]
      exact contMDiffAt_iff_contDiffAt.mpr ((hv_c2 i).contDiffAt (isOpen_ball.mem_nhds hz))
    exact ((hv_at.comp (φi.symm z) ((contMDiffAt_extChartAt' (I := 𝓡∂ (n + 1))
      (mem_chart_source_of_mem_halfSpaceInteriorTarget (hz4 hz))).of_le
      (WithTop.coe_le_coe.mpr le_top))).congr_of_eventuallyEq hev).contMDiffWithinAt
  have huLim_pde : ∀ x ∈ (𝓡∂ (n + 1)).interior M,
      -laplaceBeltrami (𝓡∂ (n + 1)) uLim x + h x * uLim x = VLim x * (uLim x) ^ (q - 1) := by
    intro x hx; obtain ⟨i, z, hz, rfl⟩ := hcover x hx; let φi := extChartAt (𝓡∂ (n + 1)) (P i)
    have hD1 : Tendsto (fun k ↦ fderiv ℝ (u (φ k) ∘ φi.symm) z) atTop
        (𝓝 (fderiv ℝ (uLim ∘ φi.symm) z)) := by
      rw [(hball_eq_ev i z hz).fderiv_eq, (hvd i z hz).1]
      exact (hv1_unif i).tendsto_at (ball_subset_closedBall hz)
    have hD2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k) ∘ φi.symm)) z) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (uLim ∘ φi.symm)) z)) := by
      rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        (hball_eq_ev i w hw).fderiv_eq).fderiv_eq, (hvd i z hz).2]
      exact (hv2_unif i).tendsto_at (ball_subset_closedBall hz)
    have hΔ : Tendsto (fun k ↦ laplaceBeltrami (𝓡∂ (n + 1)) (u (φ k)) (φi.symm z)) atTop
        (𝓝 (laplaceBeltrami (𝓡∂ (n + 1)) uLim (φi.symm z))) := by
      rw [show (fun k ↦ laplaceBeltrami (𝓡∂ (n + 1)) (u (φ k)) (φi.symm z)) = fun k ↦
          ∑ a, ∑ c, halfSpaceChartMetricInv (P i) z a c * fderiv ℝ (fderiv ℝ (u (φ k) ∘ φi.symm)) z
            (EuclideanSpace.single a 1) (EuclideanSpace.single c 1) +
            fderiv ℝ (u (φ k) ∘ φi.symm) z (halfSpaceChartDrift (P i) z) from funext fun k ↦
          halfSpace_laplaceBeltrami_eq_nondivergence (P i) (hz4 hz) ((hu_reg (φ k)).1 (φi.symm z)),
        halfSpace_laplaceBeltrami_eq_nondivergence (P i) (hz4 hz)
          (huLim_c2.contMDiffAt ((isOpen_halfSpace_interior (n := n)).mem_nhds hx))]
      exact (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun c _ ↦ tendsto_const_nhds.mul
        ((((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c 1)).continuous.comp
          (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single a 1)).continuous).tendsto _).comp
          hD2)).add (((ContinuousLinearMap.apply ℝ ℝ (halfSpaceChartDrift (P i) z)).continuous
            |>.tendsto _).comp hD1)
    have hlhs := hΔ.neg.add ((tendsto_const_nhds (x := h (φi.symm z))).mul (hu_tendsto (φi.symm z)))
    rw [show (fun k ↦ -laplaceBeltrami (𝓡∂ (n + 1)) (u (φ k)) (φi.symm z) +
          h (φi.symm z) * u (φ k) (φi.symm z)) =
        fun k ↦ V (φ k) (φi.symm z) * (u (φ k) (φi.symm z)) ^ (q - 1) from
      funext fun k ↦ hpde (φ k) (φi.symm z) hx] at hlhs
    exact tendsto_nhds_unique hlhs <| (hV_unif.tendsto_at (φi.symm z)).mul
      (((Real.continuous_rpow_const (by linarith : 0 ≤ q - 1)).tendsto _).comp (hu_tendsto _))
  obtain ⟨H₀, hH₀⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuous.continuousOn
  let F : ℝ := max 0 H₀ * (M₀ : ℝ) + (b : ℝ) * (M₀ : ℝ) ^ (q - 1)
  have hlap_lb : ∀ k, ∀ x ∈ (𝓡∂ (n + 1)).interior M,
      -F ≤ laplaceBeltrami (𝓡∂ (n + 1)) (u (φ k)) x := fun k x hx ↦ by
    have h2 : -(h x * u (φ k) x) ≤ max 0 H₀ * (M₀ : ℝ) := (neg_le_abs _).trans <| by
      rw [abs_mul, abs_of_nonneg (hu_nonneg (φ k) x)]
      exact mul_le_mul ((show |h x| ≤ H₀ from by simpa [Real.norm_eq_abs] using hH₀ x (mem_univ x))
        |>.trans (le_max_right 0 H₀)) (hu_le (φ k) x) (hu_nonneg (φ k) x) (le_max_left 0 H₀)
    have h3 : V (φ k) x * (u (φ k) x) ^ (q - 1) ≤ (b : ℝ) * (M₀ : ℝ) ^ (q - 1) :=
      mul_le_mul (hV_le (φ k) x) (Real.rpow_le_rpow (hu_nonneg (φ k) x) (hu_le (φ k) x)
        (by linarith)) (Real.rpow_nonneg (hu_nonneg (φ k) x) _) b.coe_nonneg
    dsimp only [F]; linarith [hpde (φ k) x hx]
  have hu_unif : TendstoUniformly (fun k ↦ u (φ k)) uLim atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    choose Ub hUb_open hUb_mem hUb_le using fun p : {p : M // p ∈ (𝓡∂ (n + 1)).boundary M} ↦
      exists_boundary_barrier_nhds_le p.2 (by positivity : (0 : ℝ) < (M₀ : ℝ) + 1)
        (by positivity : 0 ≤ F) (by positivity : 0 < ε / 3)
    let Ubdry : Set M := ⋃ p : {p : M // p ∈ (𝓡∂ (n + 1)).boundary M}, Ub p
    have hUbdry_le : ∀ k, ∀ x ∈ Ubdry, u (φ k) x ≤ ε / 3 := fun k x hx ↦
      let ⟨p, hp⟩ := mem_iUnion.mp hx
      hUb_le p (u (φ k)) (hu_reg (φ k)).1.continuous (hu_reg (φ k)).1.contMDiffOn
        (fun y ↦ ⟨hu_nonneg (φ k) y, (hu_le (φ k) y).trans (by linarith)⟩)
        (hu_bdry (φ k)) (hlap_lb k) x hp
    obtain ⟨t, ht⟩ := (isOpen_iUnion hUb_open).isClosed_compl.isCompact.elim_finite_subcover W
      (fun i ↦ isOpen_extChartAt_preimage (I := 𝓡∂ (n + 1)) (P i) isOpen_ball) fun x hx ↦ by
        have hx_int : x ∈ (𝓡∂ (n + 1)).interior M := by
          by_contra hnot
          have hbd := ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hnot
          exact hx (mem_iUnion.mpr ⟨⟨x, hbd⟩, hUb_mem ⟨x, hbd⟩⟩)
        obtain ⟨i, z, hz, rfl⟩ := hcover x hx_int; exact mem_iUnion.mpr ⟨i, hW_mem hz⟩
    choose Ni hNi using fun i : ℕ ↦
      eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hv_unif i)) ε hε)
    refine eventually_atTop.mpr ⟨t.sup Ni, fun k hk x ↦ ?_⟩
    by_cases hx : x ∈ Ubdry
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(huLim_bnds x).1, hu_nonneg (φ k) x,
        hUbdry_le k x hx, le_of_tendsto' (hu_tendsto x) fun m ↦ hUbdry_le m x hx]
    · obtain ⟨i, hit, hxW⟩ := mem_iUnion₂.mp (ht hx)
      have hx_src : x ∈ (extChartAt (𝓡∂ (n + 1)) (P i)).source := by
        rw [extChartAt_source]; exact hxW.1
      have h1 := hNi i k ((Finset.le_sup hit).trans hk) (extChartAt (𝓡∂ (n + 1)) (P i) x)
        (ball_subset_closedBall hxW.2)
      rw [← huLim_eq_v i _ (ball_subset_closedBall hxW.2)] at h1
      simpa only [φ, Function.comp_apply, (extChartAt (𝓡∂ (n + 1)) (P i)).left_inv hx_src] using h1
  exact ⟨φ, uLim, VLim, hφ₀.comp hψ,
    hu_unif.continuous (Eventually.of_forall fun k ↦ (hu_reg (φ k)).1.continuous).frequently,
    huLim_c2, hVLim_cont,
    fun x ↦ ⟨ge_of_tendsto' (hV_unif.tendsto_at x) fun k ↦ hV_nonneg (φ k) x,
      le_of_tendsto' (hV_unif.tendsto_at x) fun k ↦ hV_le (φ k) x⟩,
    huLim_bnds, fun z hz ↦ tendsto_nhds_unique (hu_tendsto z)
      (by simp only [hu_bdry _ z hz]; exact tendsto_const_nhds), hu_unif, hV_unif, huLim_pde⟩

end MainTheorem

end TauCeti.Manifold
