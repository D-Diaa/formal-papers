module

public import PaperLib.Analysis.MetricGraph.Sobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Sobolev.HalfLine
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Star Graphs and Point-Function Sobolev Spaces on Finite Metric Graphs

This module constructs the canonical $m$-ray star graph `MetricGraph.starGraph` and develops
global, local, compactly supported, and smooth compactly supported point-function Sobolev spaces on
general finite metric multigraphs `G : MetricGraph V BEdge Ray`, together with a `FormDomain` bridge
when `Ray = Empty`:

1. **Canonical $m$-ray star graph (`MetricGraph.starGraph`)**: connectedness, finiteness (`0 < m`),
   `Fact` instances, and exact shortest-path distance formulas.
2. **Point-function Sobolev spaces and graph integrals**: `IsGraphH1`, `IsGraphH1Loc`,
   `IsGraphH1Compact`, `graphH1CompactSubmodule`, `IsGraphSmoothCompact`, `graphIntegralFn`,
   `graphDerivL2Sq`, edge/ray continuity lifting (`continuous_of_continuousOn_edge_ray`),
   derivative identification, and decay at infinity along every ray (`IsGraphH1.tendsto_ray_zero`).
3. **Rayless `FormDomain` bridge**: embedding `G.FormDomain D` into `G.IsGraphH1` and
   `G.IsGraphH1Compact` via `FormDomain.toPointFun`, identifying `graphIntegralFn` and
   `graphDerivL2Sq` with `‖toL2 u‖^2` and `‖toDerivL2 u‖^2`.
4. **Compact-support and FTC helpers on metric graphs**: `exists_ray_vanish_of_hasCompactSupport`,
   `hasCompactSupport_of_vanish_ray`, `memLp_two_of_continuousOn_vanish_Ioi`,
   `setIntegral_Ioi_eq_Ioo_of_ae_zero`, `integrableOn_Ioi_of_continuousOn_tendsto_zero`,
   `ae_hasDerivAt_of_ftc_Ioo`, `ae_hasDerivAt_of_ftc_Ioi`, `contDiffOn_one_ftc`.

## Main declarations

- `MetricGraph.starGraph`, `MetricGraph.isPreconnected_starGraph`,
  `MetricGraph.isConnected_starGraph`, `MetricGraph.hasPosInfEdgeLen_starGraph`,
  `MetricGraph.isFiniteGraph_starGraph`, `MetricGraph.not_isFiniteGraph_starGraph_zero`,
  `MetricGraph.dist_starGraph_vertex_rayMap`, `MetricGraph.dist_starGraph_rayMap_same`,
  `MetricGraph.dist_starGraph_rayMap_ne`
- `MetricGraph.IsGraphH1`, `MetricGraph.IsGraphH1Loc`, `MetricGraph.IsGraphH1Compact`,
  `MetricGraph.graphH1CompactSubmodule`, `MetricGraph.IsGraphSmoothCompact`,
  `MetricGraph.IsGraphSmoothCompact.isGraphH1Compact`, `MetricGraph.graphIntegralFn`,
  `MetricGraph.graphDerivL2Sq`, `MetricGraph.IsGraphH1.deriv_edge_ae_eq`,
  `MetricGraph.IsGraphH1.deriv_ray_ae_eq`, `MetricGraph.IsGraphH1.tendsto_ray_zero`,
  `MetricGraph.continuous_of_continuousOn_edge_ray`
- `MetricGraph.FormDomain.continuous_toPointFun`, `MetricGraph.FormDomain.isGraphH1_toPointFun`,
  `MetricGraph.FormDomain.isGraphH1Compact_toPointFun`,
  `MetricGraph.FormDomain.graphIntegralFn_sq_toPointFun`,
  `MetricGraph.FormDomain.graphDerivL2Sq_toPointFun`

## Source correspondence

- Chang--Jeanjean--Soave, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 711--740:
  - Section 4 (`\label{sec: blow-up}`), $\mathcal{G}_m$: `MetricGraph.starGraph`.
  - Graph spaces $H^1(\mathcal{G})$, $H^1_{\mathrm{loc}}(\mathcal{G})$,
    $H^1(\mathcal{G}) \cap C_c(\mathcal{G})$: `MetricGraph.IsGraphH1`,
    `MetricGraph.IsGraphH1Loc`, `MetricGraph.IsGraphH1Compact`,
    `MetricGraph.graphH1CompactSubmodule`.
-/

@[expose] public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

/-! ### 1. Canonical $m$-ray star graph `starGraph` -/

section StarGraph

/-- Canonical $m$-ray star graph with center vertex `()`, no bounded edges, and `m` rays. -/
def starGraph (m : ℕ) : MetricGraph Unit Empty (Fin m) :=
  ⟨Empty.elim, Empty.elim, Empty.elim, fun _ ↦ ()⟩

lemma starGraph_def (m : ℕ) :
    starGraph m = ⟨Empty.elim, Empty.elim, Empty.elim, fun _ ↦ ()⟩ := rfl

@[simp, grind =]
lemma starGraph_rayOrigin (m : ℕ) (i : Fin m) : (starGraph m).rayOrigin i = () := rfl

/-- `starGraph m` is walk-preconnected. -/
theorem isPreconnected_starGraph (m : ℕ) : (starGraph m).IsPreconnected := fun u v ↦ by
  cases u; cases v; exact ⟨.nil ()⟩

/-- `starGraph m` is connected. -/
theorem isConnected_starGraph (m : ℕ) : (starGraph m).IsConnected :=
  ⟨⟨()⟩, isPreconnected_starGraph m⟩

/-- `starGraph m` has positive infimal edge length (vacuously, having no bounded edges). -/
theorem hasPosInfEdgeLen_starGraph (m : ℕ) : (starGraph m).HasPosInfEdgeLen :=
  ⟨1, zero_lt_one, fun e ↦ e.elim⟩

/-- For `0 < m`, `starGraph m` is in `IsFiniteGraph`. -/
theorem isFiniteGraph_starGraph {m : ℕ} (hm : 0 < m) : (starGraph m).IsFiniteGraph :=
  (isFiniteGraph_iff_connected_and_finite_edges _).mpr
    ⟨isConnected_starGraph m, ⟨.inr ⟨0, hm⟩⟩, inferInstance, inferInstance⟩

/-- `starGraph 0` is not in `IsFiniteGraph` because it has no edges or rays. -/
theorem not_isFiniteGraph_starGraph_zero : ¬ (starGraph 0).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  rintro ⟨_, ⟨e | r⟩, _, _⟩
  exacts [e.elim, Fin.elim0 r]

/-- `Fact` instance witnessing walk-preconnectedness of `starGraph m`. -/
instance instFactIsPreconnectedStarGraph (m : ℕ) : Fact (starGraph m).IsPreconnected :=
  ⟨isPreconnected_starGraph m⟩

/-- `Fact` instance witnessing positive infimal edge length of `starGraph m`. -/
instance instFactHasPosInfEdgeLenStarGraph (m : ℕ) : Fact (starGraph m).HasPosInfEdgeLen :=
  ⟨hasPosInfEdgeLen_starGraph m⟩

/-- Distance from `()` to `(starGraph m).rayMap i s` (`s ≥ 0`) equals `s`. -/
theorem dist_starGraph_vertex_rayMap (m : ℕ) (i : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    dist (Point.vertex () : (starGraph m).Point) ((starGraph m).rayMap i s) = s := by
  rw [← (starGraph m).rayMap_zero i, (starGraph m).dist_rayMap_eq_abs_sub i le_rfl hs,
    sub_zero, abs_of_nonneg hs]

/-- Distance along a single ray `i` of `starGraph m` for `0 ≤ s, t`. -/
theorem dist_starGraph_rayMap_same (m : ℕ) (i : Fin m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist ((starGraph m).rayMap i s) ((starGraph m).rayMap i t) = |t - s| :=
  (starGraph m).dist_rayMap_eq_abs_sub i hs ht

/-- Distance between points on distinct rays `i ≠ j` of `starGraph m` (`0 ≤ s, t`):
`dist ((starGraph m).rayMap i s) ((starGraph m).rayMap j t) = s + t`. -/
theorem dist_starGraph_rayMap_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : dist ((starGraph m).rayMap i s) ((starGraph m).rayMap j t) = s + t := by
  refine le_antisymm ?_ ?_
  · calc dist ((starGraph m).rayMap i s) ((starGraph m).rayMap j t)
      _ ≤ dist ((starGraph m).rayMap i s) (.vertex ()) +
            dist (.vertex () : (starGraph m).Point) ((starGraph m).rayMap j t) :=
          dist_triangle _ _ _
      _ = s + t := by
          rw [dist_comm, dist_starGraph_vertex_rayMap m i hs, dist_starGraph_vertex_rayMap m j ht]
  · classical
    let f : (starGraph m).Point → ℝ :=
      (starGraph m).mkFun (fun _ ↦ 0) (fun e ↦ e.elim) (fun r u ↦ if r = i then u else -u)
    have hfR : ∀ r : Fin m, ∀ u ≥ 0, f ((starGraph m).rayMap r u) = if r = i then u else -u :=
      fun r u hu ↦ (starGraph m).mkFun_rayMap _ _ _ r (by split_ifs <;> simp) hu
    have hbound := (starGraph m).abs_sub_le_dist_of_edge_ray_lipschitz
      (f := f) (fun e ↦ e.elim)
      (fun r u₁ hu₁ u₂ hu₂ ↦ by
        rw [hfR r u₁ hu₁, hfR r u₂ hu₂]; split_ifs
        · exact le_rfl
        · rw [show -u₂ - -u₁ = -(u₂ - u₁) by ring, abs_neg])
      ((starGraph m).rayMap i s) ((starGraph m).rayMap j t)
    have hfi : f ((starGraph m).rayMap i s) = s := by rw [hfR i s hs]; simp
    have hfj : f ((starGraph m).rayMap j t) = -t := by rw [hfR j t ht]; simp [hij.symm]
    rwa [hfi, hfj, show -t - s = -(s + t) by ring, abs_neg,
      abs_of_nonneg (add_nonneg hs ht)] at hbound

end StarGraph

/-! ### 2. Point-function Sobolev spaces, graph integrals, and `FormDomain` bridge -/

section PointSobolevDefs

variable {V BEdge Ray : Type*}

/-- Point-function Sobolev space $H^1(\mathcal{G})$: globally continuous, edgewise FTC $L^2$
derivative, and raywise $L^2(0, \infty)$ value and FTC derivative. -/
def IsGraphH1 (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (u : G.Point → ℝ) : Prop :=
  Continuous u ∧
    (∀ e : BEdge, ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧
      ∀ x ∈ Icc 0 (G.edgeLen e), ∀ y ∈ Icc 0 (G.edgeLen e),
        u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
    (∀ r : Ray, MemLp (fun t ↦ u (G.rayMap r t)) 2 (volume.restrict (Ioi 0)) ∧
      ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi 0)) ∧ ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
        u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t)

lemma isGraphH1_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (u : G.Point → ℝ) :
    G.IsGraphH1 u = (Continuous u ∧ (∀ e : BEdge, ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧ ∀ x ∈ Icc 0 (G.edgeLen e),
        ∀ y ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
      (∀ r : Ray, MemLp (fun t ↦ u (G.rayMap r t)) 2 (volume.restrict (Ioi 0)) ∧ ∃ g : ℝ → ℝ,
        MemLp g 2 (volume.restrict (Ioi 0)) ∧ ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
          u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t)) := rfl

@[grind =]
lemma isGraphH1_iff (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (u : G.Point → ℝ) :
    G.IsGraphH1 u ↔ Continuous u ∧ (∀ e : BEdge, ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧ ∀ x ∈ Icc 0 (G.edgeLen e),
        ∀ y ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
      (∀ r : Ray, MemLp (fun t ↦ u (G.rayMap r t)) 2 (volume.restrict (Ioi 0)) ∧ ∃ g : ℝ → ℝ,
        MemLp g 2 (volume.restrict (Ioi 0)) ∧ ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
          u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t) := Iff.rfl

/-- Local point-function Sobolev space $H^1_{\mathrm{loc}}(\mathcal{G})$. -/
def IsGraphH1Loc (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (u : G.Point → ℝ) : Prop :=
  Continuous u ∧
    (∀ e : BEdge, ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧
      ∀ x ∈ Icc 0 (G.edgeLen e), ∀ y ∈ Icc 0 (G.edgeLen e),
        u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
    (∀ r : Ray, ∃ g : ℝ → ℝ, (∀ R > 0, MemLp g 2 (volume.restrict (Ioo 0 R))) ∧
      ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
        u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t)

lemma isGraphH1Loc_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (u : G.Point → ℝ) :
    G.IsGraphH1Loc u = (Continuous u ∧ (∀ e : BEdge, ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧ ∀ x ∈ Icc 0 (G.edgeLen e),
        ∀ y ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
      (∀ r : Ray, ∃ g : ℝ → ℝ, (∀ R > 0, MemLp g 2 (volume.restrict (Ioo 0 R))) ∧
        ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
          u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t)) := rfl

@[grind =]
lemma isGraphH1Loc_iff (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (u : G.Point → ℝ) :
    G.IsGraphH1Loc u ↔ Continuous u ∧ (∀ e : BEdge, ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧ ∀ x ∈ Icc 0 (G.edgeLen e),
        ∀ y ∈ Icc 0 (G.edgeLen e), u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
      (∀ r : Ray, ∃ g : ℝ → ℝ, (∀ R > 0, MemLp g 2 (volume.restrict (Ioo 0 R))) ∧
        ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
          u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t) := Iff.rfl

/-- Compactly supported point-function Sobolev space $H^1(\mathcal{G}) \cap C_c(\mathcal{G})$. -/
def IsGraphH1Compact (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (u : G.Point → ℝ) : Prop := G.IsGraphH1 u ∧ HasCompactSupport u

lemma isGraphH1Compact_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (u : G.Point → ℝ) : G.IsGraphH1Compact u = (G.IsGraphH1 u ∧ HasCompactSupport u) := rfl

@[grind =]
lemma isGraphH1Compact_iff (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (u : G.Point → ℝ) : G.IsGraphH1Compact u ↔ G.IsGraphH1 u ∧ HasCompactSupport u := Iff.rfl

/-- Edgewise $C^\infty$ compactly supported test functions on `G`. -/
def IsGraphSmoothCompact (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (φ : G.Point → ℝ) : Prop :=
  Continuous φ ∧ HasCompactSupport φ ∧
    (∀ e : BEdge, ContDiffOn ℝ ∞ (fun t ↦ φ (G.edgeMap e t)) (Icc 0 (G.edgeLen e))) ∧
    (∀ r : Ray, ContDiffOn ℝ ∞ (fun t ↦ φ (G.rayMap r t)) (Ici 0))

lemma isGraphSmoothCompact_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (φ : G.Point → ℝ) : G.IsGraphSmoothCompact φ = (Continuous φ ∧ HasCompactSupport φ ∧
      (∀ e : BEdge, ContDiffOn ℝ ∞ (fun t ↦ φ (G.edgeMap e t)) (Icc 0 (G.edgeLen e))) ∧
      (∀ r : Ray, ContDiffOn ℝ ∞ (fun t ↦ φ (G.rayMap r t)) (Ici 0))) := rfl

@[grind =]
lemma isGraphSmoothCompact_iff (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (φ : G.Point → ℝ) : G.IsGraphSmoothCompact φ ↔ Continuous φ ∧ HasCompactSupport φ ∧
      (∀ e : BEdge, ContDiffOn ℝ ∞ (fun t ↦ φ (G.edgeMap e t)) (Icc 0 (G.edgeLen e))) ∧
      (∀ r : Ray, ContDiffOn ℝ ∞ (fun t ↦ φ (G.rayMap r t)) (Ici 0)) := Iff.rfl

/-- Global graph integral $\int_{\mathcal{G}} f\,dx$ summing edge and ray Lebesgue integrals. -/
noncomputable def graphIntegralFn (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (f : G.Point → ℝ) : ℝ :=
  (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e), f (G.edgeMap e t)) +
    (∑ r : Ray, ∫ t in Ioi (0 : ℝ), f (G.rayMap r t))

lemma graphIntegralFn_def (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (f : G.Point → ℝ) : G.graphIntegralFn f =
      (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e), f (G.edgeMap e t)) +
        (∑ r : Ray, ∫ t in Ioi (0 : ℝ), f (G.rayMap r t)) := rfl

/-- Global graph Dirichlet energy $\int_{\mathcal{G}} |u'|^2\,dx$. -/
noncomputable def graphDerivL2Sq (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (u : G.Point → ℝ) : ℝ :=
  (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ u (G.edgeMap e s)) t) ^ 2) +
    (∑ r : Ray, ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ u (G.rayMap r s)) t) ^ 2)

lemma graphDerivL2Sq_def (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (u : G.Point → ℝ) : G.graphDerivL2Sq u =
      (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ u (G.edgeMap e s)) t) ^ 2) +
        (∑ r : Ray, ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ u (G.rayMap r s)) t) ^ 2) := rfl

end PointSobolevDefs

section PointSobolevHelpers

variable {V BEdge Ray : Type*}

/-- Interval integrability on `[x, y] ⊆ [a, b]` from `MemLp g 2 (Ioo a b)`. -/
lemma intervalIntegrable_of_memLp_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable g volume x y := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hg.integrable one_le_two)).mono_set
    (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx) (uIcc_of_le hab ▸ hy))

private lemma intervalIntegrable_of_memLp_Ioi {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable g volume x y := by
  let R : ℝ := max x y + 1
  exact intervalIntegrable_of_memLp_Ioo (by positivity : (0 : ℝ) ≤ R)
    (hg.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1) le_rfl))
    ⟨hx, (le_max_left x y).trans (le_add_of_nonneg_right zero_le_one)⟩
    ⟨hy, (le_max_right x y).trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Almost-everywhere differentiability on `(a, b)` from an FTC identity
`f y - f x = ∫ t in x..y, g t`. -/
lemma ae_hasDerivAt_of_ftc_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f y - f x = ∫ t in x..y, g t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt f (g t) t := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg.ae_hasDerivAt_integral] with t ht htIoo
  refine ((ht (uIcc_of_le hab ▸ Ioo_subset_Icc_self htIoo) a left_mem_uIcc).const_add
    (f a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
  linarith [hftc a (left_mem_Icc.mpr hab) s (Ioo_subset_Icc_self hs)]

/-- Almost-everywhere identification `deriv f = g` on `(a, b)` from an FTC identity. -/
lemma deriv_eq_ae_of_ftc_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f y - f x = ∫ t in x..y, g t) :
    deriv f =ᵐ[volume.restrict (Ioo a b)] g :=
  (ae_hasDerivAt_of_ftc_Ioo hab hg hftc).mono fun _ ht ↦ ht.deriv

/-- Almost-everywhere differentiability on `(0, ∞)` from a half-line FTC identity. -/
lemma ae_hasDerivAt_of_ftc_Ioi {f g : ℝ → ℝ}
    (hg : ∀ R > 0, MemLp g 2 (volume.restrict (Ioo 0 R)))
    (hftc : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), f y - f x = ∫ t in x..y, g t) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt f (g t) t := by
  have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, ht, hn.trans (lt_add_one _)⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hcov, ae_restrict_iUnion_iff]; intro n
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact ae_hasDerivAt_of_ftc_Ioo hR.le (intervalIntegrable_of_memLp_Ioo hR.le (hg _ hR)
    (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le)) (fun x hx y hy ↦ hftc x hx.1 y hy.1)

/-- Absolute continuity on `[a, b]` from an FTC identity. -/
lemma absolutelyContinuousOnInterval_of_ftc {ψ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ψ y - ψ x = ∫ t in x..y, g t) :
    AbsolutelyContinuousOnInterval ψ a b := by
  have hconst := (LipschitzWith.const (ψ a)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := a) (b := b)
  refine (hconst.add (hg.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc)).congr fun t ht ↦ ?_
  simp only [Pi.add_apply]; linarith [hftc a (left_mem_Icc.mpr hab) t (uIcc_of_le hab ▸ ht)]

/-- A compactly supported function on `G` vanishes outside some positive radius along any ray. -/
lemma exists_ray_vanish_of_hasCompactSupport (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] {φ : G.Point → ℝ} (hφ : HasCompactSupport φ) (r : Ray) :
    ∃ R > 0, ∀ t ≥ R, φ (G.rayMap r t) = 0 := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨B, hB⟩ := (hφ.image (continuous_const.dist continuous_id :
      Continuous fun x : G.Point ↦ dist (.vertex (G.rayOrigin r)) x)).bddAbove
    refine ⟨max B 1 + 1, by positivity, fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
    have hle : dist (Point.vertex (G.rayOrigin r) : G.Point) (G.rayMap r t) ≤ B :=
      hB ⟨G.rayMap r t, hmem, rfl⟩
    rw [← G.rayMap_zero r, G.dist_rayMap_eq_abs_sub r le_rfl (by linarith [le_max_right B 1]),
      sub_zero, abs_of_nonneg (by linarith [le_max_right B 1])] at hle
    linarith [le_max_left B 1]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun t _ ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])⟩

/-- Any function on a finite metric graph that vanishes beyond radius `R` on every ray has
compact support. -/
lemma hasCompactSupport_of_vanish_ray [Finite V] [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {φ : G.Point → ℝ} (R : ℝ) (hvan : ∀ r : Ray, ∀ t ≥ R, φ (G.rayMap r t) = 0) :
    HasCompactSupport φ := by
  let K : Set G.Point := Set.range Point.vertex ∪ (⋃ e : BEdge, G.closedEdgeSet e) ∪
    (⋃ r : Ray, G.rayMap r '' Icc 0 R)
  have hK : IsCompact K := ((Set.finite_range _).isCompact.union
    (isCompact_iUnion G.isCompact_closedEdgeSet)).union
      (isCompact_iUnion fun r ↦ isCompact_Icc.image (G.continuous_rayMap r))
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  cases x with
  | vertex v => exact Or.inl (Or.inl ⟨v, rfl⟩)
  | edge e t =>
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨e, G.openEdgeSet_subset_closedEdgeSet e ⟨t, rfl⟩⟩))
  | ray r t =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨r, t.1, ⟨t.2.le, ?_⟩, G.rayMap_coe_Ioi r t⟩)
      by_contra hlt; push Not at hlt
      exact hx (by simpa [G.rayMap_coe_Ioi r t] using hvan r t.1 hlt.le)

private lemma Ioi_eq_Ioo_union_Ici {R : ℝ} (hR : 0 < R) : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := by
  ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
  exact ⟨fun ht ↦ (lt_or_ge t R).imp (fun h ↦ ⟨ht, h⟩) id,
    fun h ↦ h.elim And.left (fun ht ↦ hR.trans_le ht)⟩

/-- `MemLp f 2 (Ioi 0)` for a function continuous on `[0, max R 0 + 1]` and vanishing on
`[R, ∞)`. -/
lemma memLp_two_of_continuousOn_vanish_Ioi {f : ℝ → ℝ} {R : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 (max R 0 + 1))) (hf_van : ∀ t ≥ R, f t = 0) :
    MemLp f 2 (volume.restrict (Ioi 0)) := by
  let R' := max R 0 + 1
  have hunion : Ioi (0 : ℝ) = Ioo 0 R' ∪ Ici R' := Ioi_eq_Ioo_union_Ici (by positivity)
  have h1 : IntegrableOn (fun t ↦ (f t) ^ 2) (Ioo 0 R') volume :=
    ((hf_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun t ↦ (f t) ^ 2) (Ici R') volume :=
    integrableOn_zero.congr_fun_ae ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
      simp [hf_van t (by linarith [le_max_left R 0, mem_Ici.mp ht])])
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    rw [hunion, Measure.restrict_union
      (Set.disjoint_left.mpr fun _ (h₁ : _ ∈ Ioo 0 R') (h₂ : _ ∈ Ici R') ↦ not_lt_of_ge h₂ h₁.2)
      measurableSet_Ici]
    exact ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).add_measure
      (aestronglyMeasurable_zero.congr ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦
        (hf_van t (by linarith [le_max_left R 0, mem_Ici.mp ht])).symm))
  exact (memLp_two_iff_integrable_sq hmeas).mpr (by rw [hunion]; exact h1.union h2)

/-- Half-line integrability and reduction to `Ioo 0 R` when `F = 0` a.e. on `Ioi R`. -/
lemma setIntegral_Ioi_eq_Ioo_of_ae_zero {F : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hF_int : IntegrableOn F (Ioo 0 R) volume)
    (hF_zero : ∀ᵐ t ∂volume.restrict (Ioi R), F t = 0) :
    IntegrableOn F (Ioi 0) volume ∧ ∫ t in Ioi (0 : ℝ), F t = ∫ t in Ioo 0 R, F t := by
  have hIci_zero : F =ᵐ[volume.restrict (Ici R)] 0 := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hIci_int : IntegrableOn F (Ici R) volume := integrableOn_zero.congr_fun_ae hIci_zero.symm
  have hunion := Ioi_eq_Ioo_union_Ici hR
  refine ⟨by rw [hunion]; exact hF_int.union hIci_int, ?_⟩
  rw [hunion, setIntegral_union
    (Set.disjoint_left.mpr fun _ (h₁ : _ ∈ Ioo 0 R) (h₂ : _ ∈ Ici R) ↦ not_lt_of_ge h₂ h₁.2)
    measurableSet_Ici hF_int hIci_int, integral_congr_ae hIci_zero, Pi.zero_def, integral_zero,
    add_zero]

/-- For `2 ≤ p`, a continuous `L^2(0, ∞)` function tending to `0` at `+∞` lies in `L^p(0, ∞)`. -/
lemma integrableOn_Ioi_of_continuousOn_tendsto_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_lim : Tendsto f atTop (𝓝 0))
    (hf_lp : MemLp f 2 (volume.restrict (Ioi 0))) {p : ℝ} (hp : 2 ≤ p) :
    IntegrableOn (fun t ↦ |f t| ^ p) (Ioi 0) volume := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hf_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono (fun _ (ht : _ ∈ Icc 0 (max T₀ 0)) ↦ ht.1))
  let M : ℝ := max M₀ 1
  have hbound : ∀ t ≥ 0, |f t| ≤ M := fun t ht ↦ by
    rcases le_or_gt t (max T₀ 0) with htT | hTt
    · exact (hM₀ t ⟨ht, htT⟩).trans (le_max_left M₀ 1)
    · have h1 := hT₀ t ((le_max_left T₀ 0).trans hTt.le)
      rw [Real.dist_eq, sub_zero] at h1; exact h1.le.trans (le_max_right M₀ 1)
  have hmeas : AEStronglyMeasurable (fun t ↦ |f t| ^ p) (volume.restrict (Ioi 0)) :=
    ((hf_cont.mono Ioi_subset_Ici_self).abs.rpow_const
      (fun _ _ ↦ Or.inr (by linarith))).aestronglyMeasurable measurableSet_Ioi
  refine (hf_lp.integrable_sq.const_mul (M ^ (p - 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hpow : |f t| ^ p = |f t| ^ (p - 2) * (f t) ^ 2 := by
    by_cases hft : f t = 0
    · simp [hft, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← sq_abs (f t), ← Real.rpow_natCast |f t| 2, Nat.cast_ofNat,
        ← Real.rpow_add (abs_pos.mpr hft), sub_add_cancel]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hbound t (mem_Ioi.mp ht).le) (sub_nonneg.mpr hp))
    (sq_nonneg _)

end PointSobolevHelpers

section PointSobolevAPI

variable {V BEdge Ray : Type*}

private lemma continuousOn_Icc_endpoint_ball {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {c : ℝ} (hc : c ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc a b, |s - c| < δ → |f s - f c| < ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp hf c hc ε hε
  exact ⟨δ, hδ, fun s hs hlt ↦ by simpa [Real.dist_eq] using hcont s hs hlt⟩

private lemma dist_vertex_eq_of_lt (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {ℓ₀ : ℝ} (hℓ₀_pos : 0 < ℓ₀) (hℓ₀ : ∀ e, ℓ₀ ≤ G.edgeLen e) {w v : V}
    (hw : dist (Point.vertex w : G.Point) (.vertex v) < ℓ₀) : w = v :=
  by_contra fun hne ↦
    hw.not_ge (by rw [dist_comm]; exact G.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ (Ne.symm hne))

/-- Global continuity on `G.Point` follows from closed-edge and closed-ray continuity on finite
graphs. -/
theorem continuous_of_continuousOn_edge_ray [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {f : G.Point → ℝ}
    (hedge : ∀ e : BEdge, ContinuousOn (fun t ↦ f (G.edgeMap e t)) (Icc 0 (G.edgeLen e)))
    (hray : ∀ r : Ray, ContinuousOn (fun t ↦ f (G.rayMap r t)) (Ici 0)) :
    Continuous f := by
  classical
  rw [Metric.continuous_iff]
  intro x ε hε
  cases x with
  | edge e t =>
      let d : ℝ := min t.1 (G.edgeLen e - t.1)
      have hd : 0 < d := lt_min t.2.1 (sub_pos.mpr t.2.2)
      obtain ⟨η, hη, hcont⟩ := continuousOn_Icc_endpoint_ball (hedge e) (Ioo_subset_Icc_self t.2) hε
      refine ⟨min η (d / 2), lt_min hη (half_pos hd), fun y hy ↦ ?_⟩
      have hyE : y ∈ G.openEdgeSet e := by
        by_contra hnot; rw [dist_comm] at hy
        linarith [G.min_le_dist_edge_of_notMem_openEdgeSet e t hnot,
          hy.trans_le (min_le_right η (d / 2))]
      obtain ⟨s, rfl⟩ := hyE
      have hdl : min |t.1 - s.1| (G.edgeLen e - |t.1 - s.1| +
          dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) : ℝ) < min η (d / 2) := by
        rw [← G.dist_edgeMap_eq_min e (Ioo_subset_Icc_self s.2) (Ioo_subset_Icc_self t.2)]
        simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t] using hy
      have hdet : min η (d / 2) ≤ G.edgeLen e - |t.1 - s.1| +
          dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) := by
        have hlen : d / 2 ≤ G.edgeLen e - |t.1 - s.1| := by
          rcases le_total s.1 t.1 with hst | hts
          · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
            linarith [s.2.1, min_le_right t.1 (G.edgeLen e - t.1), hd]
          · rw [abs_of_nonpos (sub_nonpos.mpr hts)]
            linarith [s.2.2, min_le_left t.1 (G.edgeLen e - t.1), hd]
        exact (min_le_right η (d / 2)).trans (hlen.trans (le_add_of_nonneg_right dist_nonneg))
      rcases min_lt_iff.mp hdl with hch | hbad
      · simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_coe_Ioo e t, Real.dist_eq] using
          hcont s.1 (Ioo_subset_Icc_self s.2)
            (by rw [abs_sub_comm]; exact hch.trans_le (min_le_left η (d / 2)))
      · linarith
  | ray r t =>
      obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.mp (hray r) t.1 t.2.le ε hε
      refine ⟨min η t.1, lt_min hη t.2, fun y hy ↦ ?_⟩
      have hyR : y ∈ G.openRaySet r := by
        by_contra hnot; rw [dist_comm] at hy
        linarith [G.le_dist_ray_of_notMem_openRaySet r t hnot, hy.trans_le (min_le_right η t.1)]
      obtain ⟨s, rfl⟩ := hyR
      have hdl : |t.1 - s.1| < min η t.1 := by
        rw [← G.dist_rayMap_eq_abs_sub r s.2.le t.2.le]
        simpa [G.rayMap_coe_Ioi r s, G.rayMap_coe_Ioi r t] using hy
      simpa [G.rayMap_coe_Ioi r s, G.rayMap_coe_Ioi r t, Real.dist_eq] using
        hcont s.1 s.2.le
          (by simpa [Real.dist_eq, abs_sub_comm] using hdl.trans_le (min_le_left η t.1))
  | vertex v =>
      obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Fact.out (p := G.HasPosInfEdgeLen)
      have hsrc : ∀ e : BEdge, ∃ δ > 0, G.src e = v →
          ∀ s ∈ Icc 0 (G.edgeLen e), s < δ → |f (G.edgeMap e s) - f (.vertex v)| < ε := fun e ↦
        if hs : G.src e = v then
          let ⟨δ, hδ, hc⟩ := continuousOn_Icc_endpoint_ball (hedge e)
            (left_mem_Icc.mpr (G.edgeLen_nonneg e)) hε
          ⟨δ, hδ, fun _ s hsI hlt ↦ by
            simpa [G.edgeMap_zero, hs, sub_zero, abs_of_nonneg hsI.1] using
              hc s hsI (by simpa [abs_of_nonneg hsI.1] using hlt)⟩
        else ⟨1, zero_lt_one, fun h ↦ absurd h hs⟩
      have htgt : ∀ e : BEdge, ∃ δ > 0, G.tgt e = v →
          ∀ s ∈ Icc 0 (G.edgeLen e), G.edgeLen e - s < δ →
            |f (G.edgeMap e s) - f (.vertex v)| < ε := fun e ↦
        if ht : G.tgt e = v then
          let ⟨δ, hδ, hc⟩ := continuousOn_Icc_endpoint_ball (hedge e)
            (right_mem_Icc.mpr (G.edgeLen_nonneg e)) hε
          ⟨δ, hδ, fun _ s hsI hlt ↦ by
            simpa [G.edgeMap_edgeLen, ht] using
              hc s hsI (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsI.2)]; exact hlt)⟩
        else ⟨1, zero_lt_one, fun h ↦ absurd h ht⟩
      have hray' : ∀ r : Ray, ∃ δ > 0, G.rayOrigin r = v →
          ∀ s ≥ 0, s < δ → |f (G.rayMap r s) - f (.vertex v)| < ε := fun r ↦
        if hr : G.rayOrigin r = v then
          let ⟨δ, hδ, hc⟩ := Metric.continuousOn_iff.mp (hray r) 0 le_rfl ε hε
          ⟨δ, hδ, fun _ s hs hlt ↦ by
            simpa [G.rayMap_zero, hr, Real.dist_eq] using
              hc s hs (by simpa [Real.dist_eq, abs_of_nonneg hs] using hlt)⟩
        else ⟨1, zero_lt_one, fun h ↦ absurd h hr⟩
      choose δ₁ hδ₁_pos hδ₁ using hsrc; choose δ₂ hδ₂_pos hδ₂ using htgt
      choose δ₃ hδ₃_pos hδ₃ using hray'
      let _ := Fintype.ofFinite BEdge; let _ := Fintype.ofFinite Ray
      let rad : Option (BEdge ⊕ BEdge ⊕ Ray) → ℝ
        | none => ℓ₀ / 2 | some (.inl e) => δ₁ e
        | some (.inr (.inl e)) => δ₂ e | some (.inr (.inr r)) => δ₃ r
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty rad
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]; rintro (_ | e | e | r) _
        exacts [half_pos hℓ₀_pos, hδ₁_pos e, hδ₂_pos e, hδ₃_pos r]
      have hδ_half : δ ≤ ℓ₀ / 2 := Finset.inf'_le rad (Finset.mem_univ none)
      refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
      cases y with
      | vertex w =>
          obtain rfl := dist_vertex_eq_of_lt G hℓ₀_pos hℓ₀
            (hy.trans_le (hδ_half.trans (by linarith)))
          simpa using hε
      | edge e s =>
          have hinf : min s.1 (G.edgeLen e - s.1) < δ := by
            simpa [G.infDist_edge_vertexSet] using (Metric.infDist_le_dist_of_mem
              (G.vertex_mem_vertexSet v) (x := (Point.edge e s : G.Point))).trans_lt hy
          rcases min_lt_iff.mp hinf with hs_lt | hs_lt
          · have hsrc_d : dist (Point.edge e s : G.Point) (.vertex (G.src e)) ≤ s.1 := by
              simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_zero, abs_of_pos s.2.1] using
                G.dist_edgeMap_le e s.1 0
            have htri : dist (Point.vertex (G.src e) : G.Point) (.vertex v) < ℓ₀ := by
              linarith [dist_triangle (Point.vertex (G.src e) : G.Point) (.edge e s) (.vertex v),
                dist_comm (Point.vertex (G.src e) : G.Point) (.edge e s)]
            simpa [G.edgeMap_coe_Ioo e s, Real.dist_eq] using
              hδ₁ e (dist_vertex_eq_of_lt G hℓ₀_pos hℓ₀ htri) s.1 (Ioo_subset_Icc_self s.2)
                (hs_lt.trans_le (Finset.inf'_le rad
                  (Finset.mem_univ (some (.inl e) : Option (BEdge ⊕ BEdge ⊕ Ray)))))
          · have htgt_d : dist (Point.edge e s : G.Point) (.vertex (G.tgt e)) ≤
                G.edgeLen e - s.1 := by
              simpa [G.edgeMap_coe_Ioo e s, G.edgeMap_edgeLen,
                abs_of_pos (sub_pos.mpr s.2.2)] using G.dist_edgeMap_le e s.1 (G.edgeLen e)
            have htri : dist (Point.vertex (G.tgt e) : G.Point) (.vertex v) < ℓ₀ := by
              linarith [dist_triangle (Point.vertex (G.tgt e) : G.Point) (.edge e s) (.vertex v),
                dist_comm (Point.vertex (G.tgt e) : G.Point) (.edge e s)]
            simpa [G.edgeMap_coe_Ioo e s, Real.dist_eq] using
              hδ₂ e (dist_vertex_eq_of_lt G hℓ₀_pos hℓ₀ htri) s.1 (Ioo_subset_Icc_self s.2)
                (hs_lt.trans_le (Finset.inf'_le rad
                  (Finset.mem_univ (some (.inr (.inl e)) : Option (BEdge ⊕ BEdge ⊕ Ray)))))
      | ray r s =>
          have hs_lt : s.1 < δ := by
            simpa [G.infDist_ray_vertexSet] using (Metric.infDist_le_dist_of_mem
              (G.vertex_mem_vertexSet v) (x := (Point.ray r s : G.Point))).trans_lt hy
          have horg_d : dist (Point.ray r s : G.Point) (.vertex (G.rayOrigin r)) ≤ s.1 := by
            simpa [G.rayMap_coe_Ioi r s, G.rayMap_zero, abs_of_pos s.2] using
              G.dist_rayMap_le r s.1 0
          have htri : dist (Point.vertex (G.rayOrigin r) : G.Point) (.vertex v) < ℓ₀ := by
            linarith [dist_triangle (Point.vertex (G.rayOrigin r) : G.Point) (.ray r s) (.vertex v),
              dist_comm (Point.vertex (G.rayOrigin r) : G.Point) (.ray r s)]
          simpa [G.rayMap_coe_Ioi r s, Real.dist_eq] using
            hδ₃ r (dist_vertex_eq_of_lt G hℓ₀_pos hℓ₀ htri) s.1 s.2.le
              (hs_lt.trans_le (Finset.inf'_le rad
                (Finset.mem_univ (some (.inr (.inr r)) : Option (BEdge ⊕ BEdge ⊕ Ray)))))

end PointSobolevAPI

section PreconnectedSobolev

variable {V BEdge Ray : Type*}

/-- The zero function belongs to `G.IsGraphH1`. -/
theorem isGraphH1_zero (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] :
    G.IsGraphH1 0 :=
  ⟨continuous_zero, fun _ ↦ ⟨0, MemLp.zero, fun _ _ _ _ ↦ by simp⟩,
   fun _ ↦ ⟨MemLp.zero, 0, MemLp.zero, fun _ _ _ _ ↦ by simp⟩⟩

section AlgebraicH1

variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

/-- Every `IsGraphH1` function belongs to `IsGraphH1Loc`. -/
theorem IsGraphH1.isGraphH1Loc {u : G.Point → ℝ} (hu : G.IsGraphH1 u) : G.IsGraphH1Loc u :=
  ⟨hu.1, hu.2.1, fun r ↦ by
    obtain ⟨_, g, hg_lp, hg_ftc⟩ := hu.2.2 r
    exact ⟨g, fun R _ ↦ hg_lp.mono_measure
      (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1) le_rfl), hg_ftc⟩⟩

/-- `G.IsGraphH1` is closed under addition. -/
theorem IsGraphH1.add {u v : G.Point → ℝ} (hu : G.IsGraphH1 u) (hv : G.IsGraphH1 v) :
    G.IsGraphH1 (u + v) := by
  refine ⟨hu.1.add hv.1, fun e ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨g₁, hg₁_lp, hg₁_ftc⟩ := hu.2.1 e
    obtain ⟨g₂, hg₂_lp, hg₂_ftc⟩ := hv.2.1 e
    refine ⟨g₁ + g₂, hg₁_lp.add hg₂_lp, fun x hx y hy ↦ ?_⟩
    simp only [Pi.add_apply, intervalIntegral.integral_add
      (intervalIntegrable_of_memLp_Ioo (G.edgeLen_nonneg e) hg₁_lp hx hy)
      (intervalIntegrable_of_memLp_Ioo (G.edgeLen_nonneg e) hg₂_lp hx hy)]
    linarith [hg₁_ftc x hx y hy, hg₂_ftc x hx y hy]
  · obtain ⟨hu_lp, g₁, hg₁_lp, hg₁_ftc⟩ := hu.2.2 r
    obtain ⟨hv_lp, g₂, hg₂_lp, hg₂_ftc⟩ := hv.2.2 r
    refine ⟨hu_lp.add hv_lp, g₁ + g₂, hg₁_lp.add hg₂_lp, fun x hx y hy ↦ ?_⟩
    simp only [Pi.add_apply, intervalIntegral.integral_add
      (intervalIntegrable_of_memLp_Ioi hg₁_lp hx hy)
      (intervalIntegrable_of_memLp_Ioi hg₂_lp hx hy)]
    linarith [hg₁_ftc x hx y hy, hg₂_ftc x hx y hy]

/-- `G.IsGraphH1` is closed under scalar multiplication. -/
theorem IsGraphH1.smul {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (c : ℝ) :
    G.IsGraphH1 (c • u) := by
  refine ⟨hu.1.const_smul c, fun e ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨g, hg_lp, hg_ftc⟩ := hu.2.1 e
    refine ⟨c • g, hg_lp.const_smul c, fun x hx y hy ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    rw [← mul_sub, hg_ftc x hx y hy]
  · obtain ⟨hu_lp, g, hg_lp, hg_ftc⟩ := hu.2.2 r
    refine ⟨hu_lp.const_smul c, c • g, hg_lp.const_smul c, fun x hx y hy ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    rw [← mul_sub, hg_ftc x hx y hy]

/-- `G.IsGraphH1` is closed under negation. -/
theorem IsGraphH1.neg {u : G.Point → ℝ} (hu : G.IsGraphH1 u) : G.IsGraphH1 (-u) := by
  simpa using hu.smul (-1)

/-- `G.IsGraphH1` is closed under subtraction. -/
theorem IsGraphH1.sub {u v : G.Point → ℝ} (hu : G.IsGraphH1 u) (hv : G.IsGraphH1 v) :
    G.IsGraphH1 (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- `G.IsGraphH1Compact u` implies `G.IsGraphH1 u`. -/
lemma IsGraphH1Compact.isGraphH1 {u : G.Point → ℝ} (hu : G.IsGraphH1Compact u) : G.IsGraphH1 u :=
  hu.1

/-- `G.IsGraphH1Compact u` implies `HasCompactSupport u`. -/
lemma IsGraphH1Compact.hasCompactSupport {u : G.Point → ℝ} (hu : G.IsGraphH1Compact u) :
    HasCompactSupport u := hu.2

end AlgebraicH1

/-- Linear subspace $H^1(\mathcal{G}) \cap C_c(\mathcal{G}) \le (\mathcal{G} \to \mathbb{R})$ of
compactly supported $H^1$ functions on `G`. -/
def graphH1CompactSubmodule (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] :
    Submodule ℝ (G.Point → ℝ) where
  carrier := {u | G.IsGraphH1Compact u}
  zero_mem' := ⟨isGraphH1_zero G, HasCompactSupport.zero⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' c _ hu := ⟨hu.1.smul c, hu.2.smul_left⟩

lemma graphH1CompactSubmodule_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] :
    (G.graphH1CompactSubmodule : Set (G.Point → ℝ)) = {u | G.IsGraphH1Compact u} := rfl

section DerivAndDecay

variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

@[simp, grind =]
lemma mem_graphH1CompactSubmodule_iff {u : G.Point → ℝ} :
    u ∈ G.graphH1CompactSubmodule ↔ G.IsGraphH1Compact u := Iff.rfl

/-- Fundamental theorem of calculus on `S` for `C^1` functions via `derivWithin f S`. -/
lemma contDiffOn_one_ftc {f : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ 1 f S) {x y : ℝ} (hsub : uIcc x y ⊆ S) :
    f y - f x = ∫ t in x..y, derivWithin f S t := by
  have hg := hf.continuousOn_derivWithin hS le_rfl
  have hd := hf.differentiableOn one_ne_zero
  have hle : ∀ a b, a ≤ b → uIcc a b ⊆ S → f b - f a = ∫ t in a..b, derivWithin f S t := by
    intro a b hab hIcc
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.continuousOn.mono (uIcc_of_le hab ▸ hIcc)) (fun t ht ↦ ?_)
      ((hg.mono (uIcc_of_le hab ▸ hIcc)).intervalIntegrable_of_Icc hab)
    exact (hd t (hIcc (uIcc_of_le hab ▸ Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) (uIcc_of_le hab ▸ hIcc))
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy hsub
  · rw [intervalIntegral.integral_symm, ← hle y x hyx (uIcc_comm x y ▸ hsub)]; ring

/-- Every edgewise smooth compactly supported function belongs to `IsGraphH1Compact`. -/
theorem IsGraphSmoothCompact.isGraphH1Compact {φ : G.Point → ℝ} (hφ : G.IsGraphSmoothCompact φ) :
    G.IsGraphH1Compact φ := by
  refine ⟨⟨hφ.1, fun e ↦ ?_, fun r ↦ ?_⟩, hφ.2.1⟩
  · let f : ℝ → ℝ := fun t ↦ φ (G.edgeMap e t)
    have hf1 : ContDiffOn ℝ 1 f (Icc 0 (G.edgeLen e)) :=
      (hφ.2.2.1 e).of_le (by simp)
    have hcont : ContinuousOn (derivWithin f (Icc 0 (G.edgeLen e))) (Icc 0 (G.edgeLen e)) :=
      hf1.continuousOn_derivWithin (uniqueDiffOn_Icc (G.edgeLen_pos e)) le_rfl
    exact ⟨derivWithin f (Icc 0 (G.edgeLen e)),
      hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2,
      fun x hx y hy ↦ contDiffOn_one_ftc (uniqueDiffOn_Icc (G.edgeLen_pos e)) hf1
        (uIcc_subset_Icc hx hy)⟩
  · obtain ⟨R, _, hvan⟩ := exists_ray_vanish_of_hasCompactSupport G hφ.2.1 r
    let f : ℝ → ℝ := fun t ↦ φ (G.rayMap r t)
    have hf1 : ContDiffOn ℝ 1 f (Ici 0) := (hφ.2.2.2 r).of_le (by simp)
    have hg_cont := hf1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
    have hdiff := hf1.differentiableOn one_ne_zero
    have hg_van : ∀ t ≥ R + 1, derivWithin f (Ici 0) t = 0 := fun t ht ↦ by
      have ht0 : (0 : ℝ) < t := by linarith
      have h0 : f =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds (by linarith : R < t)] with s hs; exact hvan s (le_of_lt hs)
      exact ((hdiff t ht0.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht0)).deriv.symm.trans
        (h0.deriv_eq.trans (by simp))
    refine ⟨memLp_two_of_continuousOn_vanish_Ioi
      ((hφ.2.2.2 r).continuousOn.mono fun _ (ht : _ ∈ Icc 0 (max R 0 + 1)) ↦ ht.1) hvan,
      derivWithin f (Ici 0), memLp_two_of_continuousOn_vanish_Ioi
        (hg_cont.mono fun _ (ht : _ ∈ Icc 0 (max (R + 1) 0 + 1)) ↦ ht.1) hg_van,
      fun x hx y hy ↦ contDiffOn_one_ftc (uniqueDiffOn_Ici 0) hf1
        (fun _ ht ↦ (le_min hx hy).trans ht.1)⟩

/-- Every edgewise smooth compactly supported function belongs to `G.graphH1CompactSubmodule`. -/
lemma IsGraphSmoothCompact.mem_graphH1CompactSubmodule {φ : G.Point → ℝ}
    (hφ : G.IsGraphSmoothCompact φ) : φ ∈ G.graphH1CompactSubmodule :=
  hφ.isGraphH1Compact

/-- Almost-everywhere identification of the classical edge derivative with the weak derivative `g`
for `u` in `IsGraphH1`. -/
theorem IsGraphH1.deriv_edge_ae_eq {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (e : BEdge) :
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo 0 (G.edgeLen e))) ∧
      (∀ x ∈ Icc 0 (G.edgeLen e), ∀ y ∈ Icc 0 (G.edgeLen e),
        u (G.edgeMap e y) - u (G.edgeMap e x) = ∫ t in x..y, g t) ∧
      deriv (fun s ↦ u (G.edgeMap e s)) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] g := by
  obtain ⟨g, hg_lp, hg_ftc⟩ := hu.2.1 e
  exact ⟨g, hg_lp, hg_ftc, deriv_eq_ae_of_ftc_Ioo (G.edgeLen_nonneg e)
    (intervalIntegrable_of_memLp_Ioo (G.edgeLen_nonneg e) hg_lp
      (left_mem_Icc.mpr (G.edgeLen_nonneg e)) (right_mem_Icc.mpr (G.edgeLen_nonneg e))) hg_ftc⟩

/-- Almost-everywhere identification of the classical ray derivative with the weak derivative `g`
for `u` in `IsGraphH1`. -/
theorem IsGraphH1.deriv_ray_ae_eq {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (r : Ray) :
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi 0)) ∧
      (∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
        u (G.rayMap r y) - u (G.rayMap r x) = ∫ t in x..y, g t) ∧
      deriv (fun s ↦ u (G.rayMap r s)) =ᵐ[volume.restrict (Ioi 0)] g := by
  obtain ⟨_, g, hg_lp, hg_ftc⟩ := hu.2.2 r
  exact ⟨g, hg_lp, hg_ftc, (ae_hasDerivAt_of_ftc_Ioi
    (fun R _ ↦ hg_lp.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1) le_rfl))
    hg_ftc).mono fun _ ht ↦ ht.deriv⟩

/-- For `u` in `IsGraphH1` and bounded edge `e`, `deriv (fun s ↦ u (G.edgeMap e s))` is in
`L^2(0, \ell_e)`. -/
theorem IsGraphH1.memLp_deriv_edge {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (e : BEdge) :
    MemLp (deriv (fun s ↦ u (G.edgeMap e s))) 2 (volume.restrict (Ioo 0 (G.edgeLen e))) := by
  obtain ⟨_, hg_lp, _, hae⟩ := hu.deriv_edge_ae_eq e; exact hg_lp.ae_eq hae.symm

/-- For `u` in `IsGraphH1` and ray `r`, `deriv (fun s ↦ u (G.rayMap r s))` is in `L^2(0, ∞)`. -/
theorem IsGraphH1.memLp_deriv_ray {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (r : Ray) :
    MemLp (deriv (fun s ↦ u (G.rayMap r s))) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨_, hg_lp, _, hae⟩ := hu.deriv_ray_ae_eq r; exact hg_lp.ae_eq hae.symm

/-- Almost-everywhere differentiability of `t ↦ u (G.edgeMap e t)` on `(0, \ell_e)` for `u` in
`IsGraphH1`. -/
theorem IsGraphH1.ae_hasDerivAt_edge {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (e : BEdge) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (G.edgeLen e)),
      HasDerivAt (fun s ↦ u (G.edgeMap e s)) (deriv (fun s ↦ u (G.edgeMap e s)) t) t := by
  obtain ⟨g, hg_lp, hg_ftc, hae⟩ := hu.deriv_edge_ae_eq e
  filter_upwards [ae_hasDerivAt_of_ftc_Ioo (G.edgeLen_nonneg e)
    (intervalIntegrable_of_memLp_Ioo (G.edgeLen_nonneg e) hg_lp
      (left_mem_Icc.mpr (G.edgeLen_nonneg e)) (right_mem_Icc.mpr (G.edgeLen_nonneg e))) hg_ftc,
    hae] with t ht hteq
  rwa [hteq]

/-- Almost-everywhere differentiability of `t ↦ u (G.rayMap r t)` on `(0, ∞)` for `u` in
`IsGraphH1`. -/
theorem IsGraphH1.ae_hasDerivAt_ray {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (r : Ray) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasDerivAt (fun s ↦ u (G.rayMap r s)) (deriv (fun s ↦ u (G.rayMap r s)) t) t := by
  obtain ⟨g, hg_lp, hg_ftc, hae⟩ := hu.deriv_ray_ae_eq r
  filter_upwards [ae_hasDerivAt_of_ftc_Ioi
    (fun R _ ↦ hg_lp.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1) le_rfl))
    hg_ftc, hae] with t ht hteq
  rwa [hteq]

/-- Every `u` in `IsGraphH1` vanishes at infinity along every ray `r`:
`u (G.rayMap r t) → 0` as `t → ∞`. -/
theorem IsGraphH1.tendsto_ray_zero {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (r : Ray) :
    Tendsto (fun t ↦ u (G.rayMap r t)) atTop (𝓝 0) := by
  obtain ⟨hu_lp, g, hg_lp, hg_ftc⟩ := hu.2.2 r
  exact TauCeti.W1p.tendsto_atTop_of_halfLineFTC
    (hu.1.comp (G.continuous_rayMap r)).continuousOn hu_lp hg_lp
    fun a b ha hab ↦ hg_ftc a ha b (ha.trans hab)

end DerivAndDecay

end PreconnectedSobolev

section GraphIntegralProperties

variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray)

lemma graphIntegralFn_zero : G.graphIntegralFn 0 = 0 := by
  simp [graphIntegralFn_def]

lemma graphIntegralFn_smul (c : ℝ) (f : G.Point → ℝ) :
    G.graphIntegralFn (c • f) = c * G.graphIntegralFn f := by
  simp only [graphIntegralFn_def, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    ← Finset.mul_sum, mul_add]

theorem graphIntegralFn_nonneg {f : G.Point → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ G.graphIntegralFn f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ hf _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ hf _)

lemma graphDerivL2Sq_zero : G.graphDerivL2Sq 0 = 0 := by
  simp [graphDerivL2Sq_def]

lemma graphDerivL2Sq_smul (c : ℝ) (u : G.Point → ℝ) :
    G.graphDerivL2Sq (c • u) = c ^ 2 * G.graphDerivL2Sq u := by
  have hmul : ∀ (f : ℝ → ℝ) (t : ℝ),
      (deriv (fun s ↦ c * f s) t) ^ 2 = c ^ 2 * (deriv f t) ^ 2 := fun f t ↦ by
    rw [deriv_const_mul_field]; ring
  simp only [graphDerivL2Sq_def, Pi.smul_apply, smul_eq_mul, hmul, integral_const_mul,
    ← Finset.mul_sum, mul_add]

theorem graphDerivL2Sq_nonneg (u : G.Point → ℝ) : 0 ≤ G.graphDerivL2Sq u :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

end GraphIntegralProperties

/-! #### Bridge from `FormDomain` (when `Ray = Empty`) to `IsGraphH1` / `IsGraphH1Compact` -/

namespace FormDomain

section Bridge

variable {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {D : Set V}

/-- Every `u : G.FormDomain D` defines a globally continuous point function `toPointFun u`. -/
theorem continuous_toPointFun [Finite BEdge] [Fact G.IsPreconnected] (u : G.FormDomain D) :
    Continuous (toPointFun u) :=
  continuous_of_continuousOn_edge_ray G
    (fun e ↦ (continuousOn_edgeRep u e).congr fun _ ht ↦ toPointFun_edgeMap u e ht)
    (fun r ↦ r.elim)

/-- Every `u : G.FormDomain D` belongs to `G.IsGraphH1` via `FormDomain.toPointFun`. -/
theorem isGraphH1_toPointFun [Finite BEdge] [Fact G.IsPreconnected] (u : G.FormDomain D) :
    G.IsGraphH1 (toPointFun u) := by
  refine ⟨continuous_toPointFun u, fun e ↦ ?_, fun r ↦ r.elim⟩
  refine ⟨toDerivL2 u e, Lp.memLp _, fun x hx y hy ↦ ?_⟩
  rw [toPointFun_edgeMap u e hx, toPointFun_edgeMap u e hy,
    edgeRep_sub_eq_intervalIntegral u e hy hx]

/-- Every `u : G.FormDomain D` belongs to `G.IsGraphH1Compact` via `FormDomain.toPointFun`. -/
theorem isGraphH1Compact_toPointFun [Finite BEdge] [Fact G.IsPreconnected] (u : G.FormDomain D) :
    G.IsGraphH1Compact (toPointFun u) := by
  refine ⟨isGraphH1_toPointFun u, ?_⟩
  by_cases hV : Nonempty V
  · have : Fact G.IsConnected := ⟨⟨hV, Fact.out⟩⟩
    have : Fact G.IsCompactGraph := ⟨⟨inferInstance, inferInstance⟩⟩
    have : CompactSpace G.Point := compactSpace_of_isCompactGraph G
    exact HasCompactSupport.of_compactSpace _
  · rw [not_nonempty_iff] at hV
    have hE : IsEmpty G.Point := ⟨fun x ↦ hV.false (match x with
      | .vertex v => v | .edge e _ => G.src e | .ray r _ => r.elim)⟩
    have : CompactSpace G.Point := Finite.compactSpace
    exact HasCompactSupport.of_compactSpace _

/-- On a rayless finite-edge graph, `graphIntegralFn (u^2)` equals `‖toL2 u‖^2`. -/
theorem graphIntegralFn_sq_toPointFun [Fintype BEdge] (u : G.FormDomain D) :
    G.graphIntegralFn (fun x ↦ (toPointFun u x) ^ 2) = ‖toL2 u‖ ^ 2 := by
  rw [graphIntegralFn_def, Fintype.sum_empty (ι := Empty), add_zero, norm_sq_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hae : (fun t ↦ (toPointFun u (G.edgeMap e t)) ^ 2) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      fun t ↦ (toL2 u e t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, (toL2_ae_eq_edgeRep u e).symm]
      with t ht hL2
    rw [toPointFun_edgeMap u e (Ioo_subset_Icc_self ht), hL2]
  exact integral_congr_ae hae

/-- On a rayless finite-edge graph, `graphDerivL2Sq (toPointFun u)` equals `‖toDerivL2 u‖^2`. -/
theorem graphDerivL2Sq_toPointFun [Fintype BEdge] (u : G.FormDomain D) :
    G.graphDerivL2Sq (toPointFun u) = ‖toDerivL2 u‖ ^ 2 := by
  rw [graphDerivL2Sq_def, Fintype.sum_empty (ι := Empty), add_zero, norm_sq_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hderiv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL (G.edgeLen_pos e) (u.1 e)
  have hae : (fun t ↦ (deriv (fun s ↦ toPointFun u (G.edgeMap e s)) t) ^ 2) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e))] fun t ↦ (toDerivL2 u e t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hderiv] with t htIoo ht
    have hfun : edgeRep u e = fun s ↦ TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)
        (u.1 e) (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) s) := by
      ext s; rw [edgeRep_def, edgeRepMap_apply, edgeH1RepMap_def]
    have hd_rep : HasDerivAt (edgeRep u e) (toDerivL2 u e t) t := by
      rw [hfun, toDerivL2_apply]
      exact ht (uIoc_of_le (G.edgeLen_nonneg e) ▸ Ioo_subset_Ioc_self htIoo)
    have heq : (fun s ↦ toPointFun u (G.edgeMap e s)) =ᶠ[𝓝 t] edgeRep u e := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      exact toPointFun_edgeMap u e (Ioo_subset_Icc_self hs)
    exact congrArg (· ^ 2) (hd_rep.congr_of_eventuallyEq heq).deriv
  exact integral_congr_ae hae

end Bridge

end FormDomain

end MetricGraph
