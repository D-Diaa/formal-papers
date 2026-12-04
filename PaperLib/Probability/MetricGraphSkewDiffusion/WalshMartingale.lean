module

public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.MetricGraphSkewDiffusion.KirchhoffOperator

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Martingale.Basic

/-!
# Walsh Spider Observables, Bounded Kirchhoff Martingale Problems, and Star Exit Calculus

Walsh spider coordinates, classical and bounded ($C^2_b$) star Kirchhoff domains, bridges to
`InKirchhoffDomain` / `graphDiffusionOp`, Stroock–Varadhan radial intertwining, smooth radial-cutoff
localization for Walsh angular martingales, symmetric two-ray Brownian realizations, and star exit /
mean-exit-time potentials (`PaperLib.Real`, `PaperLib.MetricGraph`, `PaperLib.ProbabilityTheory`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Even-function derivative symmetry -/

namespace PaperLib.Real
/-- Any even function $g : \mathbb{R} \to \mathbb{R}$ satisfies $g'(0) = 0$. -/
theorem deriv_zero_of_even {g : ℝ → ℝ} (hg : Function.Even g) : deriv g 0 = 0 := by
  have h := deriv_comp_neg g 0; rw [funext hg, neg_zero] at h; linarith
private lemma odd_deriv_of_even {g : ℝ → ℝ} (hg : Function.Even g) : Function.Odd (deriv g) :=
  fun x ↦ by simpa only [funext hg, neg_neg] using deriv_comp_neg g (-x)
/-- The second derivative of an even function $g : \mathbb{R} \to \mathbb{R}$ is even. -/
theorem even_deriv_deriv_of_even {g : ℝ → ℝ} (hg : Function.Even g) :
    Function.Even (deriv (deriv g)) := fun x ↦ by
  have h := deriv_comp_neg (deriv g) x
  rw [show (fun y ↦ deriv g (-y)) = -deriv g from funext (odd_deriv_of_even hg),
    deriv.neg, neg_inj] at h; exact h.symm
end PaperLib.Real

private lemma apply_abs_of_even {g : ℝ → ℝ} (hg : Function.Even g) (x : ℝ) : g |x| = g x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exact hg x

/-! ### 2. Star metric graph, radial projection, ray coordinates, and Walsh angular observables -/

namespace PaperLib.MetricGraph

open _root_.MetricGraph

/-- Canonical star metric multigraph $\mathcal{S}_\iota$ with vertex `()` (`Unit`), no bounded
edges (`Empty`), and rays indexed by `ι`. -/
@[expose] def starMetricGraph (ι : Type*) : _root_.MetricGraph Unit Empty ι :=
  ⟨Empty.elim, Empty.elim, Empty.elim, fun _ ↦ ()⟩
/-- Definitional unfolding of `PaperLib.MetricGraph.starMetricGraph`. -/
lemma starMetricGraph_def (ι : Type*) :
    starMetricGraph ι = ⟨Empty.elim, Empty.elim, Empty.elim, fun _ ↦ ()⟩ := by rfl
/-- The edge-source map of `starMetricGraph ι` is `Empty.elim`. -/
@[simp, grind =] lemma starMetricGraph_src (ι : Type*) : (starMetricGraph ι).src = Empty.elim := by
  rfl
/-- The edge-target map of `starMetricGraph ι` is `Empty.elim`. -/
@[simp, grind =] lemma starMetricGraph_tgt (ι : Type*) : (starMetricGraph ι).tgt = Empty.elim := by
  rfl
/-- The positive edge-length map of `starMetricGraph ι` is `Empty.elim`. -/
@[simp, grind =] lemma starMetricGraph_edgeLenPos (ι : Type*) :
    (starMetricGraph ι).edgeLenPos = Empty.elim := by rfl
/-- Every ray of `starMetricGraph ι` originates at the unique vertex `()`. -/
@[simp, grind =] lemma starMetricGraph_rayOrigin (ι : Type*) (i : ι) :
    (starMetricGraph ι).rayOrigin i = () := by rfl

section UniqueVertexConnected
variable {V BEdge ι : Type*} [Unique V] (G : _root_.MetricGraph V BEdge ι)
/-- Any metric multigraph with a unique vertex is walk-preconnected. -/
theorem isPreconnected_of_unique_vertex : G.IsPreconnected := fun u v ↦
  ⟨(Subsingleton.elim u v) ▸ Walk.nil u⟩
/-- Any metric multigraph with a unique vertex is connected. -/
theorem isConnected_of_unique_vertex : G.IsConnected :=
  ⟨inferInstance, isPreconnected_of_unique_vertex G⟩
/-- Scoped `Fact G.IsConnected` instance when `V` has a unique element. -/
scoped instance instFactIsConnectedOfUniqueVertex : Fact G.IsConnected :=
  ⟨isConnected_of_unique_vertex G⟩
end UniqueVertexConnected

/-- `starMetricGraph ι` is walk-preconnected for every ray index type `ι`. -/
theorem isPreconnected_starMetricGraph (ι : Type*) : (starMetricGraph ι).IsPreconnected :=
  isPreconnected_of_unique_vertex (starMetricGraph ι)
/-- `starMetricGraph ι` is connected for every ray index type `ι`. -/
theorem isConnected_starMetricGraph (ι : Type*) : (starMetricGraph ι).IsConnected :=
  isConnected_of_unique_vertex (starMetricGraph ι)
/-- `starMetricGraph ι` has positive infimal bounded-edge length. -/
theorem hasPosInfEdgeLen_starMetricGraph (ι : Type*) : (starMetricGraph ι).HasPosInfEdgeLen :=
  (starMetricGraph ι).hasPosInfEdgeLen_of_finite
/-- Scoped `Fact` instance witnessing walk-preconnectedness of `starMetricGraph ι`. -/
scoped instance instFactIsPreconnectedStarMetricGraph (ι : Type*) :
    Fact (starMetricGraph ι).IsPreconnected := inferInstance
/-- Scoped `Fact` instance witnessing positive infimal edge length of `starMetricGraph ι`. -/
scoped instance instFactHasPosInfEdgeLenStarMetricGraph (ι : Type*) :
    Fact (starMetricGraph ι).HasPosInfEdgeLen := inferInstance
/-- Scoped nontriviality instance on `G.Point` whenever `V` and `ι` are nonempty. -/
scoped instance instNontrivialPointOfNonemptyRay {V BEdge ι : Type*} [Nonempty V] [Nonempty ι]
    (G : _root_.MetricGraph V BEdge ι) : Nontrivial G.Point := by
  obtain ⟨v⟩ := ‹Nonempty V›; obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨⟨.vertex v, G.rayMap i 1, fun h ↦ ?_⟩⟩; rw [G.rayMap_of_pos i zero_lt_one] at h; cases h

section GeneralCarrierCoords
variable {V BEdge ι : Type*} (G : _root_.MetricGraph V BEdge ι)
/-- Individual ray coordinate $\xi_i$ (`r.1` on ray `i`, else `0`). -/
noncomputable def starRayCoord (i : ι) : G.Point → ℝ
  | .vertex _ | .edge _ _ => 0
  | .ray j r => by classical exact if j = i then r.1 else 0
/-- Casewise unfolding of `starRayCoord`. -/
lemma starRayCoord_def (i : ι) (x : G.Point) : starRayCoord G i x = match x with
    | .vertex _ | .edge _ _ => 0
    | .ray j r => by classical exact if j = i then r.1 else 0 := by cases x <;> rfl
/-- `starRayCoord` vanishes at every vertex. -/
@[simp, grind =] lemma starRayCoord_vertex (i : ι) (v : V) : starRayCoord G i (.vertex v) = 0 := by
  rw [starRayCoord_def]
/-- `starRayCoord` vanishes on every open bounded edge. -/
@[simp, grind =] lemma starRayCoord_edge (i : ι) (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    starRayCoord G i (.edge e t) = 0 := by rw [starRayCoord_def]
/-- Along its own open ray `i`, `starRayCoord i` returns the radial coordinate `r.1`. -/
@[simp, grind =] lemma starRayCoord_ray_self (i : ι) (r : Set.Ioi (0 : ℝ)) :
    starRayCoord G i (.ray i r) = r.1 := by rw [starRayCoord_def]; simp
/-- Along any distinct open ray `j ≠ i`, `starRayCoord i` vanishes. -/
lemma starRayCoord_ray_of_ne {i j : ι} (hij : j ≠ i) (r : Set.Ioi (0 : ℝ)) :
    starRayCoord G i (.ray j r) = 0 := by rw [starRayCoord_def]; simp [hij]
/-- Along ray `i` for `0 ≤ r`, `starRayCoord G i (G.rayMap i r) = r`. -/
@[simp, grind =] theorem starRayCoord_rayMap_self (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    starRayCoord G i (G.rayMap i r) = r := by
  rcases eq_or_lt_of_le hr with rfl | hp; · simp
  rw [G.rayMap_of_pos i hp, starRayCoord_ray_self]
/-- Along any ray `j ≠ i`, `starRayCoord G i (G.rayMap j r) = 0` for all `r : ℝ`. -/
theorem starRayCoord_rayMap_of_ne {i j : ι} (hij : j ≠ i) (r : ℝ) :
    starRayCoord G i (G.rayMap j r) = 0 := by
  by_cases hr : r ≤ 0; · rw [G.rayMap_of_le_zero j hr, starRayCoord_vertex]
  rw [G.rayMap_of_pos j (not_le.mp hr), starRayCoord_ray_of_ne G hij]
/-- Kronecker-delta formula for `starRayCoord G i (G.rayMap j r)` when `0 ≤ r`. -/
theorem starRayCoord_rayMap (i j : ι) {r : ℝ} (hr : 0 ≤ r) :
    starRayCoord G i (G.rayMap j r) = by classical exact if i = j then r else 0 := by
  classical
  by_cases hij : i = j
  · subst hij; simp [starRayCoord_rayMap_self G i hr]
  · simp [hij, starRayCoord_rayMap_of_ne G (Ne.symm hij) r]
/-- `starRayCoord G i` is everywhere nonnegative. -/
theorem starRayCoord_nonneg (i : ι) (x : G.Point) : 0 ≤ starRayCoord G i x := by
  classical
  cases x with
  | vertex _ | edge _ _ => exact le_rfl
  | ray j r =>
    by_cases hij : j = i
    · subst hij; rw [starRayCoord_ray_self]; exact r.2.le
    · rw [starRayCoord_ray_of_ne G hij]
/-- Every ray coordinate is dominated by the radial distance `G.starRadial`. -/
theorem starRayCoord_le_starRadial (i : ι) (x : G.Point) :
    starRayCoord G i x ≤ G.starRadial x := by
  classical
  cases x with
  | vertex _ | edge _ _ => exact le_rfl
  | ray j r =>
    by_cases hij : j = i
    · subst hij; simp
    · rw [starRayCoord_ray_of_ne G hij, starRadial_ray]; exact r.2.le
/-- Summing `starRayCoord G i x` over finite `ι` recovers `G.starRadial x`. -/
theorem sum_starRayCoord [Fintype ι] (x : G.Point) :
    ∑ i : ι, starRayCoord G i x = G.starRadial x := by
  classical
  cases x with
  | vertex _ | edge _ _ => simp
  | ray j r =>
    have hterm (i : ι) : starRayCoord G i (.ray j r) = if i = j then r.1 else 0 := by
      by_cases hij : i = j; · subst hij; simp
      simp [hij, starRayCoord_ray_of_ne G (Ne.symm hij)]
    simp [hterm]
/-- Walsh $p$-centered angular coordinate observable $\eta_{p,i}(x) = \xi_i(x) - p_i\,\rho(x)$. -/
noncomputable def walshAngularObs (p : ι → ℝ) (i : ι) (x : G.Point) : ℝ :=
  starRayCoord G i x - p i * G.starRadial x
/-- Functional unfolding of `walshAngularObs`. -/
lemma walshAngularObs_def (p : ι → ℝ) (i : ι) :
    walshAngularObs G p i = fun x ↦ starRayCoord G i x - p i * G.starRadial x := by rfl
/-- Pointwise evaluation of `walshAngularObs`. -/
@[simp, grind =] lemma walshAngularObs_apply (p : ι → ℝ) (i : ι) (x : G.Point) :
    walshAngularObs G p i x = starRayCoord G i x - p i * G.starRadial x := by rfl
/-- `walshAngularObs` vanishes at every vertex. -/
lemma walshAngularObs_vertex (p : ι → ℝ) (i : ι) (v : V) :
    walshAngularObs G p i (.vertex v) = 0 := by simp
/-- Raywise linear formula $\eta_{p,i}(\iota_j(r)) = (\delta_{i,j} - p_i)\,r$ for `0 ≤ r`. -/
theorem walshAngularObs_rayMap (p : ι → ℝ) (i j : ι) {r : ℝ} (hr : 0 ≤ r) :
    walshAngularObs G p i (G.rayMap j r) =
      ((by classical exact if i = j then (1 : ℝ) else 0) - p i) * r := by
  classical
  rw [walshAngularObs_apply, starRayCoord_rayMap G i j hr, G.starRadial_rayMap j hr]
  split_ifs <;> ring
/-- Linear radial domination $|\eta_{p,i}(x)| \le (1 + |p_i|)\,\rho(x)$ everywhere on `G.Point`. -/
theorem abs_walshAngularObs_le (p : ι → ℝ) (i : ι) (x : G.Point) :
    |walshAngularObs G p i x| ≤ (1 + |p i|) * G.starRadial x := by
  rw [walshAngularObs_apply]
  calc |starRayCoord G i x - p i * G.starRadial x|
      ≤ |starRayCoord G i x| + |p i * G.starRadial x| := abs_sub _ _
    _ = starRayCoord G i x + |p i| * G.starRadial x := by
        rw [abs_of_nonneg (starRayCoord_nonneg G i x), abs_mul,
          abs_of_nonneg (G.starRadial_nonneg x)]
    _ ≤ G.starRadial x + |p i| * G.starRadial x := by gcongr; exact starRayCoord_le_starRadial G i x
    _ = (1 + |p i|) * G.starRadial x := by ring
/-- When `∑ i, p i = 1`, the centered angular observables satisfy `∑ i, η_{p,i}(x) = 0`. -/
theorem sum_walshAngularObs [Fintype ι] {p : ι → ℝ} (hp : ∑ i : ι, p i = 1) (x : G.Point) :
    ∑ i : ι, walshAngularObs G p i x = 0 := by
  simp_rw [walshAngularObs_apply, Finset.sum_sub_distrib, sum_starRayCoord G x,
    ← Finset.sum_mul, hp, one_mul, sub_self]
/-- Outward right-hand derivative $\partial_j u(o) = (D^+ (u \circ \iota_j))(0)$ along ray `j`. -/
noncomputable def rayOutwardDeriv (u : G.Point → ℝ) (j : ι) : ℝ :=
  derivWithin (fun r ↦ u (G.rayMap j r)) (Set.Ici 0) 0
/-- Definitional unfolding of `rayOutwardDeriv`. -/
lemma rayOutwardDeriv_def (u : G.Point → ℝ) (j : ι) :
    rayOutwardDeriv G u j = derivWithin (fun r ↦ u (G.rayMap j r)) (Set.Ici 0) 0 := by rfl
/-- Evaluation of `rayOutwardDeriv G u j` via a profile `U` differentiable at `0` on `[0, +∞)`. -/
theorem rayOutwardDeriv_of_eq_on_Ici {u : G.Point → ℝ} {j : ι} {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U 0) (hu : ∀ r ≥ 0, u (G.rayMap j r) = U r) :
    rayOutwardDeriv G u j = deriv U 0 := by
  rw [rayOutwardDeriv_def, derivWithin_congr (fun r hr ↦ hu r hr) (hu 0 le_rfl)]
  exact hU.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 (by simp))
private lemma derivWithin_derivWithin_rayMap_of_eq_on_Ici {u : G.Point → ℝ} {j : ι} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hu : ∀ r ≥ 0, u (G.rayMap j r) = U r) {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) r =
      deriv (deriv U) r := by
  have h1 : Set.EqOn (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (deriv U) (Set.Ici 0) :=
    fun t ht ↦ by
      rw [derivWithin_congr (fun s hs ↦ hu s hs) (hu t ht)]
      exact ((hU.differentiable two_ne_zero t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ici 0 t ht)
  rw [derivWithin_congr h1 (h1 hr)]
  exact ((hU.differentiable_deriv_two r).hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 r hr)
private lemma deriv_deriv_rayMap_of_eq_on_Ici {u : G.Point → ℝ} {j : ι} {U : ℝ → ℝ}
    (hu : ∀ s ≥ 0, u (G.rayMap j s) = U s) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s ↦ u (G.rayMap j s))) r = deriv (deriv U) r :=
  (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun _ hs ↦ hu _ hs.le).deriv.deriv_eq
/-- Outward ray derivative `rayOutwardDeriv G (walshAngularObs G p i) j = δ_{i,j} - p i`. -/
theorem rayOutwardDeriv_walshAngularObs (p : ι → ℝ) (i j : ι) :
    rayOutwardDeriv G (walshAngularObs G p i) j =
      (by classical exact if i = j then (1 : ℝ) else 0) - p i := by
  classical
  let c : ℝ := (if i = j then (1 : ℝ) else 0) - p i
  have hd : HasDerivAt (fun r : ℝ ↦ c * r) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  rw [rayOutwardDeriv_of_eq_on_Ici G hd.differentiableAt
    (fun r hr ↦ walshAngularObs_rayMap G p i j hr), hd.deriv]
end GeneralCarrierCoords

section StarKirchhoffDomainDefs
variable {V BEdge ι : Type*} [Fintype ι] (G : _root_.MetricGraph V BEdge ι)
/-- $p$-weighted star Kirchhoff flux $\sum_{j \in \iota} p_j\,\partial_j u(o)$ on a star graph. -/
noncomputable def starKirchhoffFlux (p : ι → ℝ) (u : G.Point → ℝ) : ℝ :=
  ∑ j : ι, p j * rayOutwardDeriv G u j
/-- Definitional unfolding of `starKirchhoffFlux`. -/
lemma starKirchhoffFlux_def (p : ι → ℝ) (u : G.Point → ℝ) :
    starKirchhoffFlux G p u = ∑ j : ι, p j * rayOutwardDeriv G u j := by rfl
/-- Classical $p$-weighted Kirchhoff $C^2$ test-function domain on a finite-ray star graph. -/
@[expose] def IsStarKirchhoffTestFun (p : ι → ℝ) (u : G.Point → ℝ) : Prop :=
  (∀ j : ι, ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ ∀ r ≥ 0, u (G.rayMap j r) = U r) ∧
  (∃ Λ : ℝ, ∀ j : ι, (1 / 2 : ℝ) *
    derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0 = Λ) ∧
  starKirchhoffFlux G p u = 0
/-- Characterization of membership in `IsStarKirchhoffTestFun`. -/
lemma isStarKirchhoffTestFun_iff {p : ι → ℝ} {u : G.Point → ℝ} :
    IsStarKirchhoffTestFun G p u ↔
      (∀ j : ι, ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ ∀ r ≥ 0, u (G.rayMap j r) = U r) ∧
      (∃ Λ : ℝ, ∀ j : ι, (1 / 2 : ℝ) *
        derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0 = Λ) ∧
      starKirchhoffFlux G p u = 0 := Iff.rfl
/-- Bounded $p$-weighted Kirchhoff $C^2_b$ test-function domain on a star metric graph. -/
@[expose] def IsStarKirchhoffBoundedTestFun (p : ι → ℝ) (u : G.Point → ℝ) : Prop :=
  (∀ j : ι, ∃ U : ℝ → ℝ, IsContDiffTwoBounded U ∧ ∀ r ≥ 0, u (G.rayMap j r) = U r) ∧
  (∃ Λ : ℝ, ∀ j : ι, (1 / 2 : ℝ) *
    derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0 = Λ) ∧
  starKirchhoffFlux G p u = 0
/-- Every bounded $C^2_b$ star Kirchhoff test function belongs to `IsStarKirchhoffTestFun`. -/
theorem IsStarKirchhoffBoundedTestFun.isStarKirchhoffTestFun {p : ι → ℝ} {u : G.Point → ℝ}
    (hu : IsStarKirchhoffBoundedTestFun G p u) : IsStarKirchhoffTestFun G p u :=
  ⟨fun j ↦ let ⟨U, hU, heq⟩ := hu.1 j; ⟨U, hU.contDiff, heq⟩, hu.2.1, hu.2.2⟩
/-- Choice-free piecewise half-Laplacian $\mathcal{L}_p u$ on a finite-ray star metric graph. -/
noncomputable def starLaplacian [IsEmpty BEdge] (p : ι → ℝ) (u : G.Point → ℝ) : G.Point → ℝ
  | .vertex _ => ∑ j : ι, p j * ((1 / 2 : ℝ) *
      derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0)
  | .edge e _ => isEmptyElim e
  | .ray j r => (1 / 2 : ℝ) * deriv (deriv (fun s ↦ u (G.rayMap j s))) r.1
/-- Casewise unfolding of `starLaplacian`. -/
lemma starLaplacian_def [IsEmpty BEdge] (p : ι → ℝ) (u : G.Point → ℝ) (x : G.Point) :
    starLaplacian G p u x = match x with
      | .vertex _ => ∑ j : ι, p j * ((1 / 2 : ℝ) *
          derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0)
      | .edge e _ => isEmptyElim e
      | .ray j r => (1 / 2 : ℝ) * deriv (deriv (fun s ↦ u (G.rayMap j s))) r.1 := by
  cases x <;> rfl
/-- Evaluation of `starLaplacian` at a vertex. -/
@[simp, grind =] lemma starLaplacian_vertex [IsEmpty BEdge] (p : ι → ℝ) (u : G.Point → ℝ)
    (v : V) : starLaplacian G p u (.vertex v) = ∑ j : ι, p j * ((1 / 2 : ℝ) *
      derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0) := by
  rw [starLaplacian_def]
/-- Evaluation of `starLaplacian` at an interior ray point `.ray j r`. -/
@[simp, grind =] lemma starLaplacian_ray [IsEmpty BEdge] (p : ι → ℝ) (u : G.Point → ℝ) (j : ι)
    (r : Set.Ioi (0 : ℝ)) : starLaplacian G p u (.ray j r) =
      (1 / 2 : ℝ) * deriv (deriv (fun s ↦ u (G.rayMap j s))) r.1 := by rw [starLaplacian_def]
/-- Common boundary value `Λ` gives `starLaplacian G p u (.vertex v) = Λ` when `∑ j, p j = 1`. -/
theorem starLaplacian_vertex_eq_of_common [IsEmpty BEdge] {p : ι → ℝ} {u : G.Point → ℝ} {Λ : ℝ}
    (hp : ∑ j : ι, p j = 1) (hΛ : ∀ j : ι, (1 / 2 : ℝ) *
      derivWithin (derivWithin (fun s ↦ u (G.rayMap j s)) (Set.Ici 0)) (Set.Ici 0) 0 = Λ)
    (v : V) : starLaplacian G p u (.vertex v) = Λ := by
  rw [starLaplacian_vertex]; simp_rw [hΛ, ← Finset.sum_mul, hp, one_mul]
/-- Uniform bounds on `u`, its ray profiles and derivatives, and `starLaplacian G p u`. -/
theorem IsStarKirchhoffBoundedTestFun.exists_uniform_bounds [Unique V] [IsEmpty BEdge]
    {p : ι → ℝ} {u : G.Point → ℝ} (hu : IsStarKirchhoffBoundedTestFun G p u) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (∀ x : G.Point, |u x| ≤ C₀) ∧
      (∀ j : ι, ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ (∀ r ≥ 0, u (G.rayMap j r) = U r) ∧
        (∀ r, |U r| ≤ C₀) ∧ (∀ r, |deriv U r| ≤ C₁) ∧ (∀ r, |deriv (deriv U) r| ≤ C₂)) ∧
      (∀ x : G.Point, |starLaplacian G p u x| ≤ (1 / 2 : ℝ) * (1 + ∑ j : ι, |p j|) * C₂) := by
  choose U hU hU_eq using hu.1; choose M₀ hM₀ using fun j ↦ (hU j).2.1
  choose M₁ hM₁ using fun j ↦ (hU j).2.2.1; choose M₂ hM₂ using fun j ↦ (hU j).2.2.2
  let C₀ := |u (.vertex default)| + ∑ j : ι, |M₀ j|
  have hle (M : ι → ℝ) (j : ι) : M j ≤ ∑ k : ι, |M k| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k)) (Finset.mem_univ j))
  have h0 (j) : M₀ j ≤ C₀ := (hle M₀ j).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hC₂_nn : 0 ≤ ∑ j : ι, |M₂ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp_nn : 0 ≤ ∑ k : ι, |p k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C₀, ∑ j : ι, |M₁ j|, ∑ j : ι, |M₂ j|, by positivity,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, hC₂_nn, fun x ↦ ?_,
    fun j ↦ ⟨U j, (hU j).contDiff, hU_eq j, fun r ↦ (hM₀ j r).trans (h0 j),
      fun r ↦ (hM₁ j r).trans (hle M₁ j), fun r ↦ (hM₂ j r).trans (hle M₂ j)⟩, fun x ↦ ?_⟩
  · cases x with
    | vertex v => rw [Subsingleton.elim v default]; exact le_add_of_nonneg_right (by positivity)
    | edge e _ => exact False.elim (IsEmpty.false e)
    | ray j r =>
      rw [← G.rayMap_of_pos j r.2, hU_eq j r.1 r.2.le]; exact (hM₀ j r.1).trans (h0 j)
  · cases x with
    | vertex _ =>
      rw [starLaplacian_vertex]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun j ↦ |p j| * ((1 / 2 : ℝ) * ∑ k : ι, |M₂ k|)) fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul]; nlinarith))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hU j).contDiff (hU_eq j) le_rfl]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hM₂ j 0).trans (hle M₂ j)) (by norm_num)) (abs_nonneg _)
    | edge e _ => exact False.elim (IsEmpty.false e)
    | ray j r =>
      rw [starLaplacian_ray, deriv_deriv_rayMap_of_eq_on_Ici G (hU_eq j) r.2,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hm := (hM₂ j r.1).trans (hle M₂ j); nlinarith
/-- When `∑ j, p j = 1`, $\eta_{p,i}$ has zero $p$-weighted Kirchhoff flux at the vertex. -/
theorem starKirchhoffFlux_walshAngularObs {p : ι → ℝ} (hp : ∑ j : ι, p j = 1) (i : ι) :
    starKirchhoffFlux G p (walshAngularObs G p i) = 0 := by
  classical
  rw [starKirchhoffFlux_def]
  simp_rw [rayOutwardDeriv_walshAngularObs G p i, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]; simp
private lemma deriv_deriv_linear_zero (c r : ℝ) : deriv (deriv (fun s : ℝ ↦ c * s)) r = 0 := by
  rw [show deriv (fun s : ℝ ↦ c * s) = fun _ ↦ c from
    funext fun s ↦ ((hasDerivAt_id s).const_mul c).deriv.trans (mul_one c), deriv_const]
/-- When `∑ j, p j = 1`, $\eta_{p,i}$ belongs to `IsStarKirchhoffTestFun G p`. -/
theorem isStarKirchhoffTestFun_walshAngularObs {p : ι → ℝ} (hp : ∑ j : ι, p j = 1) (i : ι) :
    IsStarKirchhoffTestFun G p (walshAngularObs G p i) := by
  classical
  refine ⟨fun j ↦ ⟨fun r ↦ ((if i = j then (1 : ℝ) else 0) - p i) * r,
    contDiff_const.mul contDiff_id, fun r hr ↦ walshAngularObs_rayMap G p i j hr⟩,
    ⟨0, fun j ↦ ?_⟩, starKirchhoffFlux_walshAngularObs G hp i⟩
  rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G
    (U := fun r ↦ ((if i = j then (1 : ℝ) else 0) - p i) * r) (contDiff_const.mul contDiff_id)
    (fun r hr ↦ walshAngularObs_rayMap G p i j hr) le_rfl, deriv_deriv_linear_zero, mul_zero]
/-- Every Walsh angular observable $\eta_{p,i}$ is globally harmonic for `starLaplacian G p`. -/
theorem starLaplacian_walshAngularObs [IsEmpty BEdge] (p : ι → ℝ) (i : ι) :
    starLaplacian G p (walshAngularObs G p i) = 0 := by
  classical
  ext x; cases x with
  | vertex _ =>
    rw [starLaplacian_vertex, Pi.zero_apply, Finset.sum_eq_zero]
    intro j _; rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G
      (U := fun r ↦ ((if i = j then (1 : ℝ) else 0) - p i) * r) (contDiff_const.mul contDiff_id)
      (fun r hr ↦ walshAngularObs_rayMap G p i j hr) le_rfl, deriv_deriv_linear_zero]; simp
  | edge e _ => exact False.elim (IsEmpty.false e)
  | ray j r =>
    rw [starLaplacian_ray, Pi.zero_apply, deriv_deriv_rayMap_of_eq_on_Ici G
      (fun s hs ↦ walshAngularObs_rayMap G p i j hs) r.2, deriv_deriv_linear_zero, mul_zero]
end StarKirchhoffDomainDefs

section StarMetricAndHarmonicObs
variable {V BEdge ι : Type*} [Unique V] [IsEmpty BEdge] (G : _root_.MetricGraph V BEdge ι)
/-- Shortest-path ray distance on any `[Unique V] [IsEmpty BEdge]` star metric multigraph. -/
theorem dist_rayMap_of_unique_vertex (i j : ι) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (G.rayMap i r) (G.rayMap j s) = by classical exact if i = j then |r - s| else r + s := by
  classical
  split_ifs with hij
  · subst hij; rw [G.dist_rayMap_eq_abs_sub i hr hs, abs_sub_comm]
  · refine le_antisymm ?_ ?_
    · have hpt (k) {t : ℝ} (ht : 0 ≤ t) : dist (.vertex default) (G.rayMap k t) = t := by
        rw [show (Point.vertex default : G.Point) = G.rayMap k 0 from by
          rw [G.rayMap_zero, Subsingleton.elim default (G.rayOrigin k)],
          G.dist_rayMap_eq_abs_sub k le_rfl ht, sub_zero, abs_of_nonneg ht]
      exact (dist_triangle _ (.vertex default) _).trans_eq (by rw [dist_comm, hpt i hr, hpt j hs])
    · let f : G.Point → ℝ := fun x ↦ G.starRadial x - 2 * starRayCoord G i x
      have hlip := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := f) isEmptyElim
        (fun k u hu v hv ↦ by
          dsimp only [f]; by_cases hki : k = i
          · subst hki; simp [G.starRadial_rayMap _ hv, G.starRadial_rayMap _ hu,
              starRayCoord_rayMap_self _ _ hv, starRayCoord_rayMap_self _ _ hu,
              show v - 2 * v - (u - 2 * u) = u - v by ring, abs_sub_comm]
          · simp [G.starRadial_rayMap _ hv, G.starRadial_rayMap _ hu,
              starRayCoord_rayMap_of_ne G hki, abs_sub_comm]) (G.rayMap i r) (G.rayMap j s)
      dsimp only [f] at hlip
      rw [G.starRadial_rayMap j hs, starRayCoord_rayMap_of_ne G (Ne.symm hij) s,
        G.starRadial_rayMap i hr, starRayCoord_rayMap_self G i hr,
        show s - 2 * 0 - (r - 2 * r) = r + s by ring, abs_of_nonneg (add_nonneg hr hs)] at hlip
      exact hlip
/-- On any star metric multigraph, `G.starRadial` is `1`-Lipschitz. -/
theorem lipschitzWith_one_starRadial : LipschitzWith 1 G.starRadial :=
  G.lipschitzWith_one_of_edge_ray_lipschitz isEmptyElim fun i s hs t ht ↦ by
    rw [G.starRadial_rayMap i ht, G.starRadial_rayMap i hs]
/-- Continuity of `G.starRadial` on `G.Point`. -/
theorem continuous_starRadial : Continuous G.starRadial :=
  (lipschitzWith_one_starRadial G).continuous
/-- On any star metric multigraph, each `starRayCoord G i` is `1`-Lipschitz. -/
theorem lipschitzWith_one_starRayCoord (i : ι) : LipschitzWith 1 (starRayCoord G i) :=
  G.lipschitzWith_one_of_edge_ray_lipschitz isEmptyElim fun j s hs t ht ↦ by
    classical
    by_cases hij : j = i
    · subst hij; rw [starRayCoord_rayMap_self G j ht, starRayCoord_rayMap_self G j hs]
    · simp [starRayCoord_rayMap_of_ne G hij]
/-- Continuity of `starRayCoord G i` on `G.Point`. -/
theorem continuous_starRayCoord (i : ι) : Continuous (starRayCoord G i) :=
  (lipschitzWith_one_starRayCoord G i).continuous
/-- Continuity of Walsh's centered angular observable `walshAngularObs G p i` on `G.Point`. -/
theorem continuous_walshAngularObs (p : ι → ℝ) (i : ι) : Continuous (walshAngularObs G p i) :=
  (continuous_starRayCoord G i).sub (continuous_const.mul (continuous_starRadial G))
end StarMetricAndHarmonicObs

/-- Shortest-path ray distance on `starMetricGraph ι` (`|r - s|` if `i = j`, `r + s` if `i ≠ j`). -/
theorem dist_starMetricGraph_rayMap {ι : Type*} (i j : ι) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist ((starMetricGraph ι).rayMap i r) ((starMetricGraph ι).rayMap j s) =
      by classical exact if i = j then |r - s| else r + s :=
  dist_rayMap_of_unique_vertex (starMetricGraph ι) i j hr hs

/-! ### 3. Even radial lifts, smooth radial cutoff localization, and martingale intertwining -/

section RadialIntertwining
variable {V BEdge ι : Type*} (G : _root_.MetricGraph V BEdge ι)
/-- For even `g` differentiable at `0`, `g ∘ G.starRadial` has zero outward ray derivative. -/
theorem rayOutwardDeriv_comp_starRadial_of_even {g : ℝ → ℝ} (heven : Function.Even g)
    (hg : DifferentiableAt ℝ g 0) (j : ι) : rayOutwardDeriv G (g ∘ G.starRadial) j = 0 :=
  (rayOutwardDeriv_of_eq_on_Ici G hg fun r hr ↦ by
    simp [Function.comp_apply, G.starRadial_rayMap j hr]).trans
    (PaperLib.Real.deriv_zero_of_even heven)
variable [Fintype ι]
/-- For any even $g$ differentiable at `0`, $g \circ \rho$ has zero $p$-weighted Kirchhoff flux. -/
theorem starKirchhoffFlux_comp_starRadial_of_even (p : ι → ℝ) {g : ℝ → ℝ}
    (heven : Function.Even g) (hg : DifferentiableAt ℝ g 0) :
    starKirchhoffFlux G p (g ∘ G.starRadial) = 0 := by
  rw [starKirchhoffFlux_def]; simp [rayOutwardDeriv_comp_starRadial_of_even G heven hg]
/-- Every even $g \in C^2(\mathbb{R})$ lifts along `G.starRadial` into `IsStarKirchhoffTestFun`. -/
theorem isStarKirchhoffTestFun_comp_starRadial_of_even (p : ι → ℝ) {g : ℝ → ℝ}
    (heven : Function.Even g) (hg : ContDiff ℝ 2 g) :
    IsStarKirchhoffTestFun G p (g ∘ G.starRadial) :=
  ⟨fun j ↦ ⟨g, hg, fun r hr ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hr]⟩,
    ⟨(1 / 2 : ℝ) * deriv (deriv g) 0, fun j ↦ by
      rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G hg
        (fun r hr ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hr]) le_rfl]⟩,
    starKirchhoffFlux_comp_starRadial_of_even G p heven (hg.differentiable two_ne_zero 0)⟩
/-- Every even $g \in C^2_b(\mathbb{R})$ lifts into `IsStarKirchhoffBoundedTestFun`. -/
theorem isStarKirchhoffBoundedTestFun_comp_starRadial_of_even (p : ι → ℝ) {g : ℝ → ℝ}
    (heven : Function.Even g) (hg : IsContDiffTwoBounded g) :
    IsStarKirchhoffBoundedTestFun G p (g ∘ G.starRadial) :=
  ⟨fun j ↦ ⟨g, hg, fun r hr ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hr]⟩,
    ⟨(1 / 2 : ℝ) * deriv (deriv g) 0, fun j ↦ by
      rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G hg.contDiff
        (fun r hr ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hr]) le_rfl]⟩,
    starKirchhoffFlux_comp_starRadial_of_even G p heven (hg.contDiff.differentiable two_ne_zero 0)⟩
/-- Generator intertwining `starLaplacian G p (g ∘ G.starRadial) x = (1/2) g''(G.starRadial x)`
for $g \in C^2(\mathbb{R})$ when `∑ j, p j = 1`. -/
theorem starLaplacian_comp_starRadial [IsEmpty BEdge] {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : G.Point) :
    starLaplacian G p (g ∘ G.starRadial) x = diffusionGenerator 0 1 g (G.starRadial x) := by
  cases x with
  | vertex v =>
    rw [starLaplacian_vertex_eq_of_common G hp (fun j ↦ by
        rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G (U := g) hg
          (fun r hr ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hr]) le_rfl]) v,
      starRadial_vertex, diffusionGenerator_zero_drift, Pi.one_apply, mul_one]
  | edge e _ => exact False.elim (IsEmpty.false e)
  | ray j r =>
    rw [starLaplacian_ray, starRadial_ray, diffusionGenerator_zero_drift, Pi.one_apply, mul_one,
      deriv_deriv_rayMap_of_eq_on_Ici G (U := g)
        (fun s hs ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hs]) r.2]
end RadialIntertwining

section SmoothRadialCutoff
private noncomputable def unitRadialCutoff (r : ℝ) : ℝ :=
  r * Real.smoothTransition (2 - r) * Real.smoothTransition (2 + r)
private lemma contDiff_unitRadialCutoff : ContDiff ℝ (⊤ : ℕ∞) unitRadialCutoff :=
  (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
private lemma unitRadialCutoff_eq_self {r : ℝ} (hr : |r| ≤ 1) : unitRadialCutoff r = r := by
  have h := abs_le.mp hr
  simp [unitRadialCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - r),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + r)]
private lemma unitRadialCutoff_eq_zero {r : ℝ} (hr : 2 ≤ |r|) : unitRadialCutoff r = 0 := by
  rcases le_abs.mp hr with h | h
  · simp [unitRadialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - r ≤ 0)]
  · simp [unitRadialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + r ≤ 0)]
private lemma exists_bound_iteratedDeriv_unitRadialCutoff (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |iteratedDeriv m unitRadialCutoff r| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_unitRadialCutoff.continuous_iteratedDeriv m (by simp)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r ↦ ?_⟩
  by_cases hr : |r| ≤ 2
  · exact (by simpa [Real.norm_eq_abs] using hM r (abs_le.mp hr) :
      |iteratedDeriv m unitRadialCutoff r| ≤ M).trans (le_max_left _ _)
  · have hev : unitRadialCutoff =ᶠ[𝓝 r] 0 := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.mp hr)) fun _ hx ↦
        unitRadialCutoff_eq_zero hx.le
    rw [hev.iteratedDeriv_eq m]; simp
private noncomputable def scaledRadialCutoff (R r : ℝ) : ℝ := R * unitRadialCutoff (r / R)
private lemma contDiff_scaledRadialCutoff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledRadialCutoff R) :=
  contDiff_const.mul (contDiff_unitRadialCutoff.comp (contDiff_id.div_const R))
private lemma scaledRadialCutoff_eventuallyEq_id {R : ℝ} (hR : 0 < R) (c : ℝ) :
    (fun r ↦ c * scaledRadialCutoff R r) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ c * r := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with r hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
  rw [scaledRadialCutoff, unitRadialCutoff_eq_self
    (by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hr.le), mul_div_cancel₀ r hR.ne']
private lemma deriv_scaledRadialCutoff {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (scaledRadialCutoff R) r = deriv unitRadialCutoff (r / R) := by
  have h := ((contDiff_unitRadialCutoff.differentiable (by simp) (r / R)).hasDerivAt).comp r
    ((hasDerivAt_id r).div_const R)
  exact ((h.const_mul R).congr_deriv (by field_simp [hR.ne'])).deriv
private lemma deriv_deriv_scaledRadialCutoff {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (deriv (scaledRadialCutoff R)) r = R⁻¹ * deriv (deriv unitRadialCutoff) (r / R) := by
  rw [show deriv (scaledRadialCutoff R) = fun s ↦ deriv unitRadialCutoff (s / R) from
    funext (deriv_scaledRadialCutoff hR)]
  have h :=
    (contDiff_unitRadialCutoff.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_deriv_two
  have hd := ((h (r / R)).hasDerivAt.comp r ((hasDerivAt_id r).div_const R)).deriv
  exact hd.trans (by ring)
private lemma isContDiffTwoBounded_scaledRadialCutoff {R : ℝ} (hR : 0 < R) :
    IsContDiffTwoBounded (scaledRadialCutoff R) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_bound_iteratedDeriv_unitRadialCutoff 0
  obtain ⟨C₁, _, hC₁⟩ := exists_bound_iteratedDeriv_unitRadialCutoff 1
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_iteratedDeriv_unitRadialCutoff 2
  refine ⟨(contDiff_scaledRadialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top),
    ⟨R * C₀, fun r ↦ ?_⟩,
    ⟨C₁, fun r ↦ by rw [deriv_scaledRadialCutoff hR]; simpa [iteratedDeriv_one] using hC₁ _⟩,
    ⟨R⁻¹ * C₂, fun r ↦ ?_⟩⟩
  · change |R * unitRadialCutoff (r / R)| ≤ R * C₀; rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (by simpa [iteratedDeriv_zero] using hC₀ _) hR.le
  · rw [deriv_deriv_scaledRadialCutoff hR, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hC₂ _) (inv_nonneg.mpr hR.le)

variable {V BEdge ι : Type*} (G : _root_.MetricGraph V BEdge ι)
/-- Smooth radial-cutoff truncation of Walsh's angular observable $\eta_{p,i}$ at radius `R`. -/
noncomputable def walshAngularCutoff (p : ι → ℝ) (i : ι) (R : ℝ) (x : G.Point) : ℝ :=
  walshAngularObs G p i x * Real.smoothTransition (2 - G.starRadial x / R)
private lemma walshAngularCutoff_rayMap (p : ι → ℝ) (i j : ι) {R r : ℝ} (hR : 0 < R)
    (hr : 0 ≤ r) : walshAngularCutoff G p i R (G.rayMap j r) =
      ((by classical exact if i = j then (1 : ℝ) else 0) - p i) * scaledRadialCutoff R r := by
  classical
  have h1 : 1 ≤ 2 + r / R := by linarith [div_nonneg hr hR.le]
  rw [walshAngularCutoff, walshAngularObs_rayMap G p i j hr, G.starRadial_rayMap j hr,
    scaledRadialCutoff, unitRadialCutoff, Real.smoothTransition.one_of_one_le h1, mul_one]
  field_simp [hR.ne']
/-- Pointwise radial domination `|walshAngularCutoff G p i R x| ≤ |walshAngularObs G p i x|`. -/
theorem abs_walshAngularCutoff_le (p : ι → ℝ) (i : ι) (R : ℝ) (x : G.Point) :
    |walshAngularCutoff G p i R x| ≤ |walshAngularObs G p i x| := by
  rw [walshAngularCutoff, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
/-- Inside the closed ball `G.starRadial x ≤ R`, `walshAngularCutoff` equals `walshAngularObs`. -/
theorem walshAngularCutoff_eq_of_starRadial_le (p : ι → ℝ) (i : ι) {R : ℝ} (hR : 0 < R)
    {x : G.Point} (hx : G.starRadial x ≤ R) :
    walshAngularCutoff G p i R x = walshAngularObs G p i x := by
  have hdiv : G.starRadial x / R ≤ 1 := (div_le_one hR).mpr hx
  rw [walshAngularCutoff, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

variable [Fintype ι]
/-- For `R > 0` and `∑ j, p j = 1`, `walshAngularCutoff G p i R` is a bounded star test function. -/
theorem isStarKirchhoffBoundedTestFun_walshAngularCutoff {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    (i : ι) {R : ℝ} (hR : 0 < R) :
    IsStarKirchhoffBoundedTestFun G p (walshAngularCutoff G p i R) := by
  classical
  have hprof (j : ι) : IsContDiffTwoBounded
      (fun r ↦ ((if i = j then (1 : ℝ) else 0) - p i) * scaledRadialCutoff R r) := by
    convert (isContDiffTwoBounded_scaledRadialCutoff hR).smul _ using 1
  refine ⟨fun j ↦ ⟨_, hprof j, fun r hr ↦ walshAngularCutoff_rayMap G p i j hR hr⟩,
    ⟨0, fun j ↦ by
      rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hprof j).contDiff
        (fun r hr ↦ walshAngularCutoff_rayMap G p i j hR hr) le_rfl,
        (scaledRadialCutoff_eventuallyEq_id hR _).deriv.deriv_eq, deriv_deriv_linear_zero,
        mul_zero]⟩, ?_⟩
  rw [starKirchhoffFlux_def]
  have hout (j : ι) : rayOutwardDeriv G (walshAngularCutoff G p i R) j =
      (if i = j then (1 : ℝ) else 0) - p i := by
    rw [rayOutwardDeriv_of_eq_on_Ici G ((hprof j).contDiff.differentiable two_ne_zero 0)
      (fun r hr ↦ walshAngularCutoff_rayMap G p i j hR hr),
      (scaledRadialCutoff_eventuallyEq_id hR _).deriv_eq]; simp
  simp_rw [hout, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ]; simp
/-- Uniform $O(1 / R)$ decay of `starLaplacian G p (walshAngularCutoff G p i R) x`. -/
theorem exists_abs_starLaplacian_walshAngularCutoff_le [IsEmpty BEdge] (p : ι → ℝ) (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ x : G.Point,
      |starLaplacian G p (walshAngularCutoff G p i R) x| ≤ C / R := by
  classical
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_bound_iteratedDeriv_unitRadialCutoff 2
  refine ⟨(1 / 2 : ℝ) * (1 + |p i|) * C₂, by positivity, fun {R} hR x ↦ ?_⟩
  cases x with
  | vertex _ =>
    rw [starLaplacian_vertex, Finset.sum_eq_zero]
    · rw [abs_zero]; positivity
    · intro j _; rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici G
          (contDiff_const.mul ((contDiff_scaledRadialCutoff R).of_le
            (WithTop.coe_le_coe.mpr le_top)))
          (fun r hr ↦ walshAngularCutoff_rayMap G p i j hR hr) le_rfl,
        (scaledRadialCutoff_eventuallyEq_id hR _).deriv.deriv_eq, deriv_deriv_linear_zero]; norm_num
  | edge e _ => exact False.elim (IsEmpty.false e)
  | ray j r =>
    let c : ℝ := (if i = j then (1 : ℝ) else 0) - p i
    have hc_le : |c| ≤ 1 + |p i| := (abs_sub _ _).trans (by split_ifs <;> norm_num)
    have hdd : deriv (deriv (fun s ↦ c * scaledRadialCutoff R s)) r.1 =
        c * (R⁻¹ * deriv (deriv unitRadialCutoff) (r.1 / R)) := by
      rw [show deriv (fun s ↦ c * scaledRadialCutoff R s) =
            fun s ↦ c * deriv (scaledRadialCutoff R) s from funext fun s ↦ deriv_const_mul c
              ((contDiff_scaledRadialCutoff R).differentiable (by simp) s),
        deriv_const_mul c ((contDiff_scaledRadialCutoff R).of_le
          (WithTop.coe_le_coe.mpr le_top) |>.differentiable_deriv_two r.1),
        deriv_deriv_scaledRadialCutoff hR r.1]
    rw [starLaplacian_ray, deriv_deriv_rayMap_of_eq_on_Ici G
        (U := fun s ↦ c * scaledRadialCutoff R s)
        (fun s hs ↦ walshAngularCutoff_rayMap G p i j hR hs) r.2,
      hdd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hR)]
    calc (1 / 2 : ℝ) * (|c| * (R⁻¹ * |deriv (deriv unitRadialCutoff) (r.1 / R)|))
        ≤ (1 / 2 : ℝ) * ((1 + |p i|) * (R⁻¹ * C₂)) := by
            gcongr; simpa [iteratedDeriv_succ, iteratedDeriv_one] using hC₂ _
      _ = (1 / 2 : ℝ) * (1 + |p i|) * C₂ / R := by ring
end SmoothRadialCutoff

section MartingaleIntertwining
variable {V BEdge ι : Type*} [IsEmpty BEdge] [Fintype ι] (G : _root_.MetricGraph V BEdge ι)
/-- Centered martingale property of `t ↦ η_{p,i}(X t ω) - η_{p,i}(X 0 ω)` derived from the
bounded $C^2_b$ Kirchhoff martingale problem via smooth cutoff localization and radial `L¹`. -/
theorem martingale_walshAngularObs_sub_initial {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point}
    (hX : IsMartingaleProblemSolution (starLaplacian G p)
      {f | IsStarKirchhoffBoundedTestFun G p f} ℱ X P)
    (hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ G.starRadial (X t ω)) P) (i : ι) :
    Martingale (fun t ω ↦ walshAngularObs G p i (X t ω) - walshAngularObs G p i (X 0 ω)) ℱ P := by
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_pos (n) : 0 < R n := by positivity
  let f (n) := walshAngularCutoff G p i (R n)
  let M (n) := dynkinProcess (starLaplacian G p) X (f n)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ walshAngularObs G p i (X t ω) - walshAngularObs G p i (X 0 ω)
  have hM_mg (n) : Martingale (M n) ℱ P :=
    hX.martingale_dynkinProcess (isStarKirchhoffBoundedTestFun_walshAngularCutoff G hp i (hR_pos n))
  obtain ⟨C, hC_nn, hC_lap⟩ := exists_abs_starLaplacian_walshAngularCutoff_le G p i
  have hI_bd (n) (t : ℝ≥0) (ω) : |∫ s in (0 : ℝ)..(t : ℝ),
      starLaplacian G p (f n) (X s.toNNReal ω)| ≤ C * (t : ℝ) / R n := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := C / R n) (f := fun s ↦ starLaplacian G p (f n) (X s.toNNReal ω)) fun s _ ↦ by
        simpa [Real.norm_eq_abs] using hC_lap (hR_pos n) (X s.toNNReal ω)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at h; exact h.trans_eq (by ring)
  have hM_ten (t ω) : Tendsto (fun n ↦ M n t ω) atTop (𝓝 (Y t ω)) := by
    have hft (u) : Tendsto (fun n ↦ f n (X u ω)) atTop (𝓝 (walshAngularObs G p i (X u ω))) :=
      tendsto_const_nhds.congr' <| by
        obtain ⟨N, _⟩ := exists_nat_gt (G.starRadial (X u ω))
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        exact (walshAngularCutoff_eq_of_starRadial_le G p i (hR_pos n)
          (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; dsimp only [R]; linarith)).symm
    have hI0 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        starLaplacian G p (f n) (X s.toNNReal ω)) atTop (𝓝 0) := squeeze_zero_norm
      (fun n ↦ by simpa [Real.norm_eq_abs] using hI_bd n t ω)
      (by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [M, Y, dynkinProcess_apply] using ((hft t).sub (hft 0)).sub hI0
  have hY_adp : StronglyAdapted ℱ Y := fun t ↦ stronglyMeasurable_of_tendsto atTop
    (fun n ↦ (hM_mg n).stronglyAdapted t) (tendsto_pi_nhds.mpr (hM_ten t))
  have hdom (t : ℝ≥0) : Integrable (fun ω ↦ (1 + |p i|) * G.starRadial (X t ω) +
      (1 + |p i|) * G.starRadial (X 0 ω) + C * (t : ℝ)) P :=
    (((hint t).const_mul _).add ((hint 0).const_mul _)).add (integrable_const _)
  have hY_int (t) : Integrable (Y t) P := (hdom t).mono'
    ((hY_adp t).mono (ℱ.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_walshAngularObs_le G p i (X t ω),
        abs_walshAngularObs_le G p i (X 0 ω), mul_nonneg hC_nn t.coe_nonneg,
        abs_sub (walshAngularObs G p i (X t ω)) (walshAngularObs G p i (X 0 ω))])
  refine (hY_adp.martingale_iff_setIntegral_eq hY_int).mpr fun s t hst A hA ↦ ?_
  have htend (u) : Tendsto (fun n ↦ ∫ ω in A, M n u ω ∂P) atTop (𝓝 (∫ ω in A, Y u ω ∂P)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (((hM_mg n).stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable.restrict)
      (hdom u).integrableOn (fun n ↦ ae_of_all _ fun ω ↦ by
        dsimp only [M]; rw [Real.norm_eq_abs, dynkinProcess_apply]
        have h1 := (abs_walshAngularCutoff_le G p i (R n) (X u ω)).trans
          (abs_walshAngularObs_le G p i _)
        have h2 := (abs_walshAngularCutoff_le G p i (R n) (X 0 ω)).trans
          (abs_walshAngularObs_le G p i _)
        have h3 := (hI_bd n u ω).trans
          (div_le_self (mul_nonneg hC_nn u.coe_nonneg) (by dsimp only [R]; linarith))
        linarith [abs_sub (f n (X u ω) - f n (X 0 ω)) (∫ s in (0 : ℝ)..(u : ℝ),
          starLaplacian G p (f n) (X s.toNNReal ω)), abs_sub (f n (X u ω)) (f n (X 0 ω))])
      (ae_of_all _ (hM_ten u))
  exact (tendsto_nhds_unique ((show (fun n ↦ ∫ ω in A, M n t ω ∂P) = fun n ↦
    ∫ ω in A, M n s ω ∂P from funext fun n ↦ ((hM_mg n).setIntegral_eq hst hA).symm) ▸
      htend t) (htend s)).symm
/-- Martingale property of `t ↦ walshAngularObs G p i (X t ω)` under radial `L¹` integrability. -/
theorem martingale_walshAngularObs_comp {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point}
    (hX : IsMartingaleProblemSolution (starLaplacian G p)
      {f | IsStarKirchhoffBoundedTestFun G p f} ℱ X P)
    (i : ι) (hadp : StronglyAdapted ℱ (fun t ω ↦ walshAngularObs G p i (X t ω)))
    (hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ G.starRadial (X t ω)) P) :
    Martingale (fun t ω ↦ walshAngularObs G p i (X t ω)) ℱ P := by
  have h0 : Integrable (fun ω ↦ walshAngularObs G p i (X 0 ω)) P :=
    ((hint 0).const_mul (1 + |p i|)).mono' ((hadp 0).mono (ℱ.le 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_walshAngularObs_le G p i (X 0 ω))
  refine ((martingale_walshAngularObs_sub_initial G hp hX hint i).add
    (martingale_const_fun ℱ P (hadp 0) h0)).congr hadp fun t ↦ ae_of_all _ fun ω ↦ ?_
  change (walshAngularObs G p i (X t ω) - walshAngularObs G p i (X 0 ω)) +
    walshAngularObs G p i (X 0 ω) = walshAngularObs G p i (X t ω); ring
/-- Pushing a bounded star Kirchhoff martingale-problem solution forward along `G.starRadial`. -/
theorem isMartingaleProblemSolution_starRadial_comp {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point}
    (hX : IsMartingaleProblemSolution (starLaplacian G p)
      {f | IsStarKirchhoffBoundedTestFun G p f} ℱ X P) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {g | Function.Even g ∧ IsContDiffTwoBounded g} ℱ (fun t ω ↦ G.starRadial (X t ω)) P :=
  hX.map G.starRadial
    (fun _ hg ↦ isStarKirchhoffBoundedTestFun_comp_starRadial_of_even G p hg.1 hg.2)
    fun _ hg ↦ funext (starLaplacian_comp_starRadial G hp hg.2.contDiff)
end MartingaleIntertwining

section KirchhoffOperatorBridges
variable {V BEdge ι : Type*} (G : _root_.MetricGraph V BEdge ι)
/-- Bounded $C^2_b$ Kirchhoff domain $\mathcal{D}_{\mathrm{K}, b}(\mathcal{G}; b, a, \alpha)$. -/
@[expose] def InKirchhoffBoundedDomain (bE aE : BEdge → ℝ → ℝ) (bR aR : ι → ℝ → ℝ)
    (α : (v : V) → G.IncidHalfEdge v → ℝ) (u : G.Point → ℝ) : Prop :=
  (∃ UE : BEdge → ℝ → ℝ, ∃ UR : ι → ℝ → ℝ, ∃ Λ : V → ℝ,
    (∀ e, IsContDiffTwoBounded (UE e) ∧ ∀ t ∈ Set.Icc 0 (G.edgeLen e), u (G.edgeMap e t) = UE e t) ∧
    (∀ r, IsContDiffTwoBounded (UR r) ∧ ∀ t ≥ 0, u (G.rayMap r t) = UR r t) ∧
    (∀ e, diffusionGenerator (bE e) (aE e) (UE e) 0 = Λ (G.src e) ∧
      diffusionGenerator (bE e) (aE e) (UE e) (G.edgeLen e) = Λ (G.tgt e)) ∧
    (∀ r, diffusionGenerator (bR r) (aR r) (UR r) 0 = Λ (G.rayOrigin r))) ∧
  ∀ v : V, G.kirchhoffFlux (α v) u = 0
/-- Every function in `InKirchhoffBoundedDomain` belongs to `G.InKirchhoffDomain`. -/
theorem InKirchhoffBoundedDomain.inKirchhoffDomain {bE aE : BEdge → ℝ → ℝ} {bR aR : ι → ℝ → ℝ}
    {α : (v : V) → G.IncidHalfEdge v → ℝ} {u : G.Point → ℝ}
    (hu : InKirchhoffBoundedDomain G bE aE bR aR α u) :
    G.InKirchhoffDomain bE aE bR aR α u :=
  let ⟨⟨UE, UR, Λ, hUE, hUR, hΛE, hΛR⟩, hflux⟩ := hu
  ⟨⟨UE, UR, Λ, fun e ↦ ⟨(hUE e).1.contDiff, (hUE e).2⟩,
    fun r ↦ ⟨(hUR r).1.contDiff, (hUR r).2⟩, hΛE, hΛR⟩, hflux⟩
/-- Outward half-edge derivative along an attached ray coincides with `rayOutwardDeriv G`. -/
@[simp, grind =] theorem outwardDeriv_ray_eq_rayOutwardDeriv (u : G.Point → ℝ) {v : V} (j : ι)
    (hj : G.rayOrigin j = v) : G.outwardDeriv u (.ray j hj) = rayOutwardDeriv G u j := by
  rw [outwardDeriv_def, halfEdgeProfile_def, rayOutwardDeriv_def]; simp only [halfEdgeChart_ray]

section StarKirchhoffEquivalence
variable [Unique V] [IsEmpty BEdge]
/-- Canonical bijection between incident half-edges at `v` and rays `ι` on a star metric graph. -/
@[expose] def starIncidHalfEdgeEquiv (v : V) : G.IncidHalfEdge v ≃ ι where
  toFun | .outEdge e _ | .inEdge e _ => isEmptyElim e | .ray j _ => j
  invFun j := .ray j (Subsingleton.elim _ _)
  left_inv h := by cases h with
    | outEdge e _ | inEdge e _ => exact False.elim (IsEmpty.false e) | ray j _ => rfl
  right_inv _ := rfl
/-- Casewise unfolding of `starIncidHalfEdgeEquiv`. -/
lemma starIncidHalfEdgeEquiv_def (v : V) (h : G.IncidHalfEdge v) :
    starIncidHalfEdgeEquiv G v h = match h with
      | .outEdge e _ | .inEdge e _ => isEmptyElim e | .ray j _ => j := by cases h <;> rfl
/-- `starIncidHalfEdgeEquiv` maps an incident ray half-edge `.ray j hj` to `j`. -/
@[simp, grind =] lemma starIncidHalfEdgeEquiv_ray {v : V} (j : ι) (hj : G.rayOrigin j = v) :
    starIncidHalfEdgeEquiv G v (.ray j hj) = j := rfl
/-- The inverse of `starIncidHalfEdgeEquiv` maps ray index `j` to `.ray j _`. -/
@[simp, grind =] lemma starIncidHalfEdgeEquiv_symm_apply (v : V) (j : ι) :
    (starIncidHalfEdgeEquiv G v).symm j = .ray j (Subsingleton.elim _ _) := rfl
/-- On a finite-ray star graph, `G.kirchhoffFlux (G.halfEdgeWeight 0 p) = starKirchhoffFlux G p`. -/
@[simp, grind =] theorem kirchhoffFlux_halfEdgeWeight_eq_starKirchhoffFlux [Fintype ι] (p : ι → ℝ)
    (u : G.Point → ℝ) (v : V) :
    G.kirchhoffFlux (G.halfEdgeWeight (v := v) 0 p) u = starKirchhoffFlux G p u := by
  rw [kirchhoffFlux_def, starKirchhoffFlux_def,
    ← finsum_comp_equiv (starIncidHalfEdgeEquiv G v).symm, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starIncidHalfEdgeEquiv_symm_apply, halfEdgeWeight_ray, outwardDeriv_ray_eq_rayOutwardDeriv]
/-- Equivalence between `G.InKirchhoffDomain` and `IsStarKirchhoffTestFun G p`. -/
theorem inKirchhoffDomain_iff_isStarKirchhoffTestFun [Fintype ι] (p : ι → ℝ) (u : G.Point → ℝ) :
    G.InKirchhoffDomain 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (fun v ↦ G.halfEdgeWeight (v := v) 0 p) u ↔ IsStarKirchhoffTestFun G p u := by
  rw [inKirchhoffDomain_iff, isStarKirchhoffTestFun_iff]
  refine ⟨fun ⟨⟨_, UR, Λ, _, hUR, _, hΛR⟩, hflux⟩ ↦ ⟨fun j ↦ ⟨UR j, hUR j⟩, ⟨Λ default, fun j ↦ by
      have hj := hΛR j; rw [Subsingleton.elim (G.rayOrigin j) default, Pi.zero_apply,
        diffusionGenerator_zero_drift, mul_one] at hj
      rwa [derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hUR j).1 (hUR j).2 le_rfl]⟩,
    by simpa using hflux default⟩, fun ⟨hU, ⟨Λ, hΛ⟩, hflux⟩ ↦ ?_⟩
  choose UR hUR using hU; refine ⟨⟨isEmptyElim, UR, fun _ ↦ Λ, fun e ↦ isEmptyElim e, hUR,
    fun e ↦ isEmptyElim e, fun j ↦ by
      rw [Pi.zero_apply, diffusionGenerator_zero_drift, mul_one,
        ← derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hUR j).1 (hUR j).2 le_rfl, hΛ j]⟩,
    fun _ ↦ by simp [hflux]⟩
/-- Equivalence between `InKirchhoffBoundedDomain G` and `IsStarKirchhoffBoundedTestFun G p`. -/
theorem inKirchhoffBoundedDomain_iff_isStarKirchhoffBoundedTestFun [Fintype ι] (p : ι → ℝ)
    (u : G.Point → ℝ) :
    InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (fun v ↦ G.halfEdgeWeight (v := v) 0 p) u ↔ IsStarKirchhoffBoundedTestFun G p u := by
  rw [InKirchhoffBoundedDomain, IsStarKirchhoffBoundedTestFun]
  refine ⟨fun ⟨⟨_, UR, Λ, _, hUR, _, hΛR⟩, hflux⟩ ↦ ⟨fun j ↦ ⟨UR j, hUR j⟩, ⟨Λ default, fun j ↦ by
      have hj := hΛR j; rw [Subsingleton.elim (G.rayOrigin j) default, Pi.zero_apply,
        diffusionGenerator_zero_drift, mul_one] at hj
      rwa [derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hUR j).1.contDiff (hUR j).2 le_rfl]⟩,
    by simpa using hflux default⟩, fun ⟨hU, ⟨Λ, hΛ⟩, hflux⟩ ↦ ?_⟩
  choose UR hUR using hU; refine ⟨⟨isEmptyElim, UR, fun _ ↦ Λ, fun e ↦ isEmptyElim e, hUR,
    fun e ↦ isEmptyElim e, fun j ↦ by
      rw [Pi.zero_apply, diffusionGenerator_zero_drift, mul_one,
        ← derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hUR j).1.contDiff (hUR j).2 le_rfl,
        hΛ j]⟩, fun _ ↦ by simp [hflux]⟩
/-- When `∑ j, p j = 1`, `G.graphDiffusionOp` equals `starLaplacian G p` on star test functions. -/
theorem graphDiffusionOp_eq_starLaplacian [Fintype ι] {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    {u : G.Point → ℝ} (hu : IsStarKirchhoffTestFun G p u) :
    G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1) u = starLaplacian G p u := by
  have hne : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hp
  obtain ⟨j₀⟩ := hne; obtain ⟨hU, ⟨Λ, hΛ⟩, _⟩ := hu; choose UR hUR using hU
  ext x; cases x with
  | vertex v =>
    rw [G.graphDiffusionOp_vertex_of_compatible 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
        (UE := isEmptyElim) (UR := UR) (Λ := fun _ ↦ Λ) (fun e ↦ isEmptyElim e) hUR
        (fun e ↦ isEmptyElim e) (fun j ↦ by
          rw [Pi.zero_apply, diffusionGenerator_zero_drift, mul_one,
            ← derivWithin_derivWithin_rayMap_of_eq_on_Ici G (hUR j).1 (hUR j).2 le_rfl, hΛ j])
        ⟨.ray j₀ (Subsingleton.elim _ _)⟩, starLaplacian_vertex_eq_of_common G hp hΛ v]
  | edge e _ => exact False.elim (IsEmpty.false e)
  | ray j r => simp [graphDiffusionOp_ray, starLaplacian_ray]
/-- When `∑ j, p j = 1`, `walshAngularObs G p i` belongs to `G.InKirchhoffDomain`. -/
theorem inKirchhoffDomain_walshAngularObs [Fintype ι] {p : ι → ℝ} (hp : ∑ j : ι, p j = 1) (i : ι) :
    G.InKirchhoffDomain 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (fun v ↦ G.halfEdgeWeight (v := v) 0 p) (walshAngularObs G p i) :=
  (inKirchhoffDomain_iff_isStarKirchhoffTestFun G p _).mpr
    (isStarKirchhoffTestFun_walshAngularObs G hp i)
/-- Every Walsh angular observable `walshAngularObs G p i` is harmonic for `G.graphDiffusionOp`. -/
theorem graphDiffusionOp_walshAngularObs [Fintype ι] {p : ι → ℝ} (hp : ∑ j : ι, p j = 1) (i : ι) :
    G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1) (walshAngularObs G p i) = 0 := by
  rw [graphDiffusionOp_eq_starLaplacian G hp (isStarKirchhoffTestFun_walshAngularObs G hp i),
    starLaplacian_walshAngularObs G p i]
/-- Every even $g \in C^2(\mathbb{R})$ lifts along `G.starRadial` into `G.InKirchhoffDomain`. -/
theorem inKirchhoffDomain_comp_starRadial_of_even [Finite ι] (p : ι → ℝ) {g : ℝ → ℝ}
    (heven : Function.Even g) (hg : ContDiff ℝ 2 g) :
    G.InKirchhoffDomain 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (fun v ↦ G.halfEdgeWeight (v := v) 0 p) (g ∘ G.starRadial) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (inKirchhoffDomain_iff_isStarKirchhoffTestFun G p _).mpr
    (isStarKirchhoffTestFun_comp_starRadial_of_even G p heven hg)
/-- Every even $g \in C^2_b(\mathbb{R})$ lifts into `InKirchhoffBoundedDomain G`. -/
theorem inKirchhoffBoundedDomain_comp_starRadial_of_even [Finite ι] (p : ι → ℝ) {g : ℝ → ℝ}
    (heven : Function.Even g) (hg : IsContDiffTwoBounded g) :
    InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (fun v ↦ G.halfEdgeWeight (v := v) 0 p) (g ∘ G.starRadial) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (inKirchhoffBoundedDomain_iff_isStarKirchhoffBoundedTestFun G p _).mpr
    (isStarKirchhoffBoundedTestFun_comp_starRadial_of_even G p heven hg)
/-- Generator intertwining `G.graphDiffusionOp ... (g ∘ G.starRadial) = (1/2) g'' ∘ ρ`. -/
theorem graphDiffusionOp_comp_starRadial [Nonempty ι] {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : G.Point) : G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1) (g ∘ G.starRadial) x =
      diffusionGenerator 0 1 g (G.starRadial x) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  cases x with
  | vertex _ =>
    rw [G.graphDiffusionOp_vertex_of_compatible 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (UE := isEmptyElim) (UR := fun _ ↦ g) (Λ := fun _ ↦ diffusionGenerator 0 1 g 0)
      (fun e ↦ isEmptyElim e)
      (fun j ↦ ⟨hg, fun r hr ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hr]⟩)
      (fun e ↦ isEmptyElim e) (fun _ ↦ by simp) ⟨.ray j₀ (Subsingleton.elim _ _)⟩,
      starRadial_vertex]
  | edge e _ => exact False.elim (IsEmpty.false e)
  | ray j r =>
    rw [graphDiffusionOp_ray, starRadial_ray, Pi.zero_apply, diffusionGenerator_zero_drift,
      mul_one, diffusionGenerator_zero_drift, Pi.one_apply, mul_one,
      deriv_deriv_rayMap_of_eq_on_Ici G (U := g)
        (fun s hs ↦ by simp [Function.comp_apply, G.starRadial_rayMap j hs]) r.2]
/-- Equivalence between bounded `graphDiffusionOp` and `starLaplacian` martingale problems. -/
theorem isMartingaleProblemSolution_kirchhoff_bounded_iff [Fintype ι] {p : ι → ℝ}
    (hp : ∑ j : ι, p j = 1) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point} :
    IsMartingaleProblemSolution (G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1))
      {f | InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
        (fun v ↦ G.halfEdgeWeight (v := v) 0 p) f} ℱ X P ↔
      IsMartingaleProblemSolution (starLaplacian G p)
        {f | IsStarKirchhoffBoundedTestFun G p f} ℱ X P := by
  rw [show {f | InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
      (fun v ↦ G.halfEdgeWeight (v := v) 0 p) f} = {f | IsStarKirchhoffBoundedTestFun G p f} from
    Set.ext fun f ↦ inKirchhoffBoundedDomain_iff_isStarKirchhoffBoundedTestFun G p f]
  exact ⟨fun hX ↦ hX.congr_op fun _ hf ↦
      graphDiffusionOp_eq_starLaplacian G hp hf.isStarKirchhoffTestFun,
    fun hX ↦ hX.congr_op fun _ hf ↦
      (graphDiffusionOp_eq_starLaplacian G hp hf.isStarKirchhoffTestFun).symm⟩
/-- Centered martingale `t ↦ η_{p,i}(X t ω) - η_{p,i}(X 0 ω)` for `(graphDiffusionOp, C^2_b)`. -/
theorem martingale_walshAngularObs_sub_initial_kirchhoff [Fintype ι] {p : ι → ℝ}
    (hp : ∑ j : ι, p j = 1) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point}
    (hX : IsMartingaleProblemSolution (G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1))
      {f | InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
        (fun v ↦ G.halfEdgeWeight (v := v) 0 p) f} ℱ X P)
    (hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ G.starRadial (X t ω)) P) (i : ι) :
    Martingale (fun t ω ↦ walshAngularObs G p i (X t ω) - walshAngularObs G p i (X 0 ω)) ℱ P :=
  martingale_walshAngularObs_sub_initial G hp
    ((isMartingaleProblemSolution_kirchhoff_bounded_iff G hp).mp hX) hint i
/-- Martingale property of `t ↦ η_{p,i}(X t ω)` for `(graphDiffusionOp, C^2_b)`. -/
theorem martingale_walshAngularObs_comp_kirchhoff [Fintype ι] {p : ι → ℝ} (hp : ∑ j : ι, p j = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point}
    (hX : IsMartingaleProblemSolution (G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1))
      {f | InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
        (fun v ↦ G.halfEdgeWeight (v := v) 0 p) f} ℱ X P)
    (i : ι) (hadp : StronglyAdapted ℱ (fun t ω ↦ walshAngularObs G p i (X t ω)))
    (hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ G.starRadial (X t ω)) P) :
    Martingale (fun t ω ↦ walshAngularObs G p i (X t ω)) ℱ P :=
  martingale_walshAngularObs_comp G hp
    ((isMartingaleProblemSolution_kirchhoff_bounded_iff G hp).mp hX) i hadp hint
/-- Pushing `(graphDiffusionOp, InKirchhoffBoundedDomain)` forward along `G.starRadial`. -/
theorem isMartingaleProblemSolution_starRadial_comp_kirchhoff [Finite ι] [Nonempty ι] {p : ι → ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → G.Point}
    (hX : IsMartingaleProblemSolution (G.graphDiffusionOp 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1))
      {f | InKirchhoffBoundedDomain G 0 (fun _ _ ↦ 1) 0 (fun _ _ ↦ 1)
        (fun v ↦ G.halfEdgeWeight (v := v) 0 p) f} ℱ X P) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {g | Function.Even g ∧ IsContDiffTwoBounded g} ℱ (fun t ω ↦ G.starRadial (X t ω)) P :=
  hX.map G.starRadial (fun _ hg ↦ inKirchhoffBoundedDomain_comp_starRadial_of_even G p hg.1 hg.2)
    fun _ hg ↦ funext (graphDiffusionOp_comp_starRadial G hg.2.contDiff)
end StarKirchhoffEquivalence
end KirchhoffOperatorBridges

section SymmetricTwoRayRealization
/-- Identification of `ℝ` with `starMetricGraph Bool` (`x ≥ 0` on `true`, `x < 0` on `false`). -/
@[expose] noncomputable def realToStarBool (x : ℝ) : (starMetricGraph Bool).Point :=
  if 0 ≤ x then (starMetricGraph Bool).rayMap true x else (starMetricGraph Bool).rayMap false (-x)
private lemma hasDerivAt_glued_zero {f₁ f₂ : ℝ → ℝ} (hf₁ : Differentiable ℝ f₁)
    (hf₂ : Differentiable ℝ f₂) (h0 : f₁ 0 = f₂ 0) (hd0 : deriv f₁ 0 = deriv f₂ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ if 0 ≤ y then f₁ y else f₂ y)
      (if 0 ≤ x then deriv f₁ x else deriv f₂ x) x := by
  let g : ℝ → ℝ := fun y ↦ if 0 ≤ y then f₁ y else f₂ y
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [not_le.mpr hx, ↓reduceIte]; exact (hf₂ x).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy))
  · simp only [le_rfl, ↓reduceIte]
    have hR : HasDerivWithinAt g (deriv f₁ 0) (Set.Ici 0) 0 :=
      (hf₁ 0).hasDerivAt.hasDerivWithinAt.congr (fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hL : HasDerivWithinAt g (deriv f₁ 0) (Set.Iic 0) 0 :=
      hd0 ▸ (hf₂ 0).hasDerivAt.hasDerivWithinAt.congr (fun y hy ↦ by
        rcases eq_or_lt_of_le hy with rfl | hlt; · simp [g, h0]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)) (by simp [g, h0])
    have hu := hL.union hR; rw [Set.Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
  · simp only [hx.le, ↓reduceIte]; exact (hf₁ x).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hy.le h)
private lemma isContDiffTwoBounded_comp_realToStarBool {u : (starMetricGraph Bool).Point → ℝ}
    (hu : IsStarKirchhoffBoundedTestFun (starMetricGraph Bool) (fun _ ↦ 1 / 2) u) :
    IsContDiffTwoBounded (u ∘ realToStarBool) ∧ ∀ x : ℝ, diffusionGenerator 0 1
      (u ∘ realToStarBool) x =
      starLaplacian (starMetricGraph Bool) (fun _ ↦ 1 / 2) u (realToStarBool x) := by
  obtain ⟨hU, ⟨Λ, hΛ⟩, hflux⟩ := hu
  obtain ⟨U₁, hU₁, hU₁_eq⟩ := hU true; obtain ⟨U₂, hU₂, hU₂_eq⟩ := hU false
  let f₂ := fun y ↦ U₂ (-y); have hf₂ : ContDiff ℝ 2 f₂ := hU₂.contDiff.comp contDiff_neg
  have hcomp : u ∘ realToStarBool = fun y ↦ if 0 ≤ y then U₁ y else f₂ y := by
    ext y; dsimp only [Function.comp_apply, realToStarBool, f₂]
    split_ifs with hy; exacts [hU₁_eq y hy, hU₂_eq (-y) (by linarith)]
  have h0 : U₁ 0 = f₂ 0 := by
    have h1 := hU₁_eq 0 le_rfl; have h2 := hU₂_eq 0 le_rfl
    rw [(starMetricGraph Bool).rayMap_zero, starMetricGraph_rayOrigin] at h1 h2
    simpa [f₂] using h1.symm.trans h2
  have hdf₂ (y) : deriv f₂ y = -deriv U₂ (-y) := deriv_comp_neg U₂ y
  have hddf₂ (y) : deriv (deriv f₂) y = deriv (deriv U₂) (-y) := by
    rw [show deriv f₂ = fun s ↦ -(deriv U₂ (-s)) from funext hdf₂]
    exact (((hU₂.contDiff.differentiable_deriv_two (-y)).hasDerivAt.comp y
      (hasDerivAt_neg y)).neg.congr_deriv (by ring)).deriv
  have hd0 : deriv U₁ 0 = deriv f₂ 0 := by
    rw [starKirchhoffFlux_def, Fintype.sum_bool,
      rayOutwardDeriv_of_eq_on_Ici _ (hU₁.contDiff.differentiable two_ne_zero 0) hU₁_eq,
      rayOutwardDeriv_of_eq_on_Ici _ (hU₂.contDiff.differentiable two_ne_zero 0) hU₂_eq] at hflux
    rw [hdf₂ 0, neg_zero]; linarith
  have hdd0 : deriv (deriv U₁) 0 = deriv (deriv f₂) 0 := by
    have h1 := hΛ true; have h2 := hΛ false
    rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici _ hU₁.contDiff hU₁_eq le_rfl] at h1
    rw [derivWithin_derivWithin_rayMap_of_eq_on_Ici _ hU₂.contDiff hU₂_eq le_rfl] at h2
    rw [hddf₂ 0, neg_zero]; linarith
  have hd1 (x) := hcomp ▸ hasDerivAt_glued_zero (hU₁.contDiff.differentiable two_ne_zero)
    (hf₂.differentiable two_ne_zero) h0 hd0 x
  have hd1_eq : deriv (u ∘ realToStarBool) = fun x ↦ if 0 ≤ x then deriv U₁ x else deriv f₂ x :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 (x) := hd1_eq ▸ hasDerivAt_glued_zero hU₁.contDiff.differentiable_deriv_two
    hf₂.differentiable_deriv_two hd0 hdd0 x
  have hd2_eq : deriv (deriv (u ∘ realToStarBool)) =
      fun x ↦ if 0 ≤ x then deriv (deriv U₁) x else deriv (deriv f₂) x :=
    funext fun x ↦ (hd2 x).deriv
  have hU₁_cd := hU₁.contDiff; have hU₁_c := hU₁.continuous_deriv_deriv
  have hU₂_c := hU₂.continuous_deriv_deriv
  obtain ⟨_, ⟨C₀₁, hC₀₁⟩, ⟨C₁₁, hC₁₁⟩, ⟨C₂₁, hC₂₁⟩⟩ := hU₁
  obtain ⟨_, ⟨C₀₂, hC₀₂⟩, ⟨C₁₂, hC₁₂⟩, ⟨C₂₂, hC₂₂⟩⟩ := hU₂
  refine ⟨⟨?_,
    ⟨max C₀₁ C₀₂, fun x ↦ by
      rw [hcomp]; dsimp only; split_ifs
      exacts [(hC₀₁ x).trans (le_max_left _ _), (hC₀₂ (-x)).trans (le_max_right _ _)]⟩,
    ⟨max C₁₁ C₁₂, fun x ↦ by
      rw [hd1_eq]; dsimp only; split_ifs
      · exact (hC₁₁ x).trans (le_max_left _ _)
      · rw [hdf₂, abs_neg]; exact (hC₁₂ (-x)).trans (le_max_right _ _)⟩,
    ⟨max C₂₁ C₂₂, fun x ↦ by
      rw [hd2_eq]; dsimp only; split_ifs
      · exact (hC₂₁ x).trans (le_max_left _ _)
      · rw [hddf₂]; exact (hC₂₂ (-x)).trans (le_max_right _ _)⟩⟩, fun x ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hd2 x).differentiableAt, hd2_eq ▸ Continuous.if_le hU₁_c
        (by rw [show deriv (deriv f₂) = fun y ↦ deriv (deriv U₂) (-y) from funext hddf₂]
            exact hU₂_c.comp continuous_neg)
        continuous_const continuous_id fun y hy ↦ by rw [← hy, hdd0]⟩⟩
  · rw [diffusionGenerator_zero_drift, Pi.one_apply, mul_one, hd2_eq]; dsimp only
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [not_le.mpr hx, ↓reduceIte, realToStarBool,
        (starMetricGraph Bool).rayMap_of_pos false (neg_pos.mpr hx), starLaplacian_ray,
        deriv_deriv_rayMap_of_eq_on_Ici _ hU₂_eq (neg_pos.mpr hx), hddf₂]
    · simp only [le_rfl, ↓reduceIte, realToStarBool, (starMetricGraph Bool).rayMap_zero]
      rw [starLaplacian_vertex_eq_of_common _ (by rw [Fintype.sum_bool]; norm_num) hΛ,
        ← hΛ true, derivWithin_derivWithin_rayMap_of_eq_on_Ici _ hU₁_cd hU₁_eq le_rfl]
    · simp only [hx.le, ↓reduceIte, realToStarBool, (starMetricGraph Bool).rayMap_of_pos true hx,
        starLaplacian_ray, deriv_deriv_rayMap_of_eq_on_Ici _ hU₁_eq hx]
/-- Folding a `(diffusionGenerator 0 1, C^2_b)` solution onto `starMetricGraph Bool`. -/
theorem isMartingaleProblemSolution_starMetricGraph_bool
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {g | IsContDiffTwoBounded g} ℱ B P) :
    IsMartingaleProblemSolution (starLaplacian (starMetricGraph Bool) (fun _ ↦ 1 / 2))
      {f | IsStarKirchhoffBoundedTestFun (starMetricGraph Bool) (fun _ ↦ 1 / 2) f}
      ℱ (fun t ω ↦ realToStarBool (B t ω)) P :=
  hB.map realToStarBool (fun _ hu ↦ (isContDiffTwoBounded_comp_realToStarBool hu).1)
    fun _ hu ↦ funext (isContDiffTwoBounded_comp_realToStarBool hu).2
/-- Walsh Brownian motion realization on `starMetricGraph Bool` from a pre-Brownian motion `B`. -/
theorem isMartingaleProblemSolution_starMetricGraph_bool_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P) (hprog : IsStronglyProgressive ℱ B) :
    IsMartingaleProblemSolution (starLaplacian (starMetricGraph Bool) (fun _ ↦ 1 / 2))
      {f | IsStarKirchhoffBoundedTestFun (starMetricGraph Bool) (fun _ ↦ 1 / 2) f}
      ℱ (fun t ω ↦ realToStarBool (B t ω)) P :=
  isMartingaleProblemSolution_starMetricGraph_bool
    (isMartingaleProblemSolution_preBrownian hB hprog)
end SymmetricTwoRayRealization
end PaperLib.MetricGraph

/-! ### 4. Reflected half-line martingale problem for $|B_t|$ -/

namespace PaperLib.ProbabilityTheory
/-- Reflected diffusion intertwining for `t ↦ |B t ω|` on even $C^2_b(\mathbb{R})$ functions. -/
theorem isMartingaleProblemSolution_abs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsMartingaleProblemSolution (diffusionGenerator 0 1) {g | IsContDiffTwoBounded g} ℱ B P) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {g | Function.Even g ∧ IsContDiffTwoBounded g} ℱ (fun t ω ↦ |B t ω|) P := by
  refine hB.map abs (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · rw [show g ∘ abs = g from funext (apply_abs_of_even hg.1)]; exact hg.2
  · rw [show g ∘ abs = g from funext (apply_abs_of_even hg.1)]
    ext x; simp only [Function.comp_apply, diffusionGenerator_zero_drift, Pi.one_apply, mul_one]
    rw [apply_abs_of_even (PaperLib.Real.even_deriv_deriv_of_even hg.1) x]
/-- Reflected Brownian realization for `|B_t|` on even $C^2_b(\mathbb{R})$. -/
theorem isMartingaleProblemSolution_abs_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P) (hprog : IsStronglyProgressive ℱ B) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {g | Function.Even g ∧ IsContDiffTwoBounded g} ℱ (fun t ω ↦ |B t ω|) P :=
  isMartingaleProblemSolution_abs (isMartingaleProblemSolution_preBrownian hB hprog)
end PaperLib.ProbabilityTheory

/-! ### 5. Star harmonic exit profiles, mean-exit-time potentials, and uniqueness -/

namespace PaperLib.MetricGraph
open _root_.MetricGraph

section ODEUniquenessHelpers
private lemma quadratic_on_Icc_of_second_deriv_neg_two {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_cont : ContinuousOn f (Set.Icc 0 R)) (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 R))
    (hf_d2_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo 0 R))
    (hf_d2 : ∀ r ∈ Set.Ioo 0 R, (1 / 2 : ℝ) * deriv (deriv f) r = -1) :
    ∀ r ∈ Set.Icc 0 R, f r = f 0 + (f R - f 0) * (r / R) + r * (R - r) := by
  let q : ℝ → ℝ := fun r ↦ r * (R - r)
  have hq1 (r) : HasDerivAt q (R - 2 * r) r :=
    ((hasDerivAt_id r).mul ((hasDerivAt_const r R).sub (hasDerivAt_id r))).congr_deriv
      (by dsimp; ring)
  have hq2 (r) : HasDerivAt (fun x : ℝ ↦ R - 2 * x) (-2) r :=
    ((hasDerivAt_const r R).sub (by simpa using (hasDerivAt_id r).const_mul 2)).congr_deriv
      (by ring)
  let d : ℝ → ℝ := fun r ↦ f r - q r
  have hd1 (x) (hx : x ∈ Set.Ioo 0 R) : HasDerivAt d (deriv f x - (R - 2 * x)) x :=
    (hf_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt.sub (hq1 x)
  have hd2 (x) (hx : x ∈ Set.Ioo 0 R) : HasDerivAt (deriv d) 0 x :=
    (((hf_d2_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt.sub
      (hq2 x)).congr_deriv (by linarith [hf_d2 x hx])).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hd1 y hy).deriv)
  intro r hr
  have haff := eq_affine_on_Icc_of_second_deriv_eq_zero (f := d) hR
    (hf_cont.sub (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))
    (fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd2 x hx).deriv) r hr
  dsimp only [d, q] at haff; linarith
private lemma derivWithin_Ici_zero_of_eq_on_Icc {f L : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (heq : ∀ r ∈ Set.Icc 0 R, f r = L r) {L' : ℝ} (hL : HasDerivAt L L' 0) :
    derivWithin f (Set.Ici 0) 0 = L' := by
  have hev : f =ᶠ[nhdsWithin 0 (Set.Ici 0)] L := Filter.eventually_of_mem
    (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hR)) self_mem_nhdsWithin) fun r hr ↦
      heq r ⟨hr.2, hr.1.le⟩
  rw [hev.derivWithin_eq (heq 0 ⟨le_rfl, hR.le⟩)]
  exact hL.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 (by simp))
end ODEUniquenessHelpers

section StarExitDefsAndPotentials
variable {V BEdge ι : Type*} (G : _root_.MetricGraph V BEdge ι)
/-- Truncated open star ball `G.vertexSet ∪ ⋃ j, G.rayMap j '' Set.Ico 0 (R j)`. -/
noncomputable def starOpenBall (R : ι → ℝ) : Set G.Point :=
  G.vertexSet ∪ ⋃ j : ι, G.rayMap j '' Set.Ico 0 (R j)
/-- Definitional unfolding of `starOpenBall`. -/
lemma starOpenBall_def (R : ι → ℝ) :
    starOpenBall G R = G.vertexSet ∪ ⋃ j : ι, G.rayMap j '' Set.Ico 0 (R j) := by rfl
/-- Every vertex belongs to `starOpenBall G R`. -/
@[simp] lemma vertex_mem_starOpenBall (R : ι → ℝ) (v : V) : .vertex v ∈ starOpenBall G R := by
  rw [starOpenBall_def]; exact Or.inl (G.vertex_mem_vertexSet v)
/-- An open-ray point `.ray j r` belongs to `starOpenBall G R` iff `r.1 < R j`. -/
@[simp, grind =] lemma ray_mem_starOpenBall_iff (R : ι → ℝ) (j : ι) (r : Set.Ioi (0 : ℝ)) :
    (Point.ray j r : G.Point) ∈ starOpenBall G R ↔ r.1 < R j := by
  rw [starOpenBall_def]
  refine ⟨fun hx ↦ ?_, fun hr ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, r.1, ⟨r.2.le, hr⟩,
    G.rayMap_coe_Ioi j r⟩)⟩
  rcases hx with ⟨v, hv⟩ | hx; · cases hv
  obtain ⟨k, s, hs, hks⟩ := Set.mem_iUnion.mp hx
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [G.rayMap_zero] at hks; cases hks
  · rw [G.rayMap_of_pos k hs_pos] at hks; injection hks with hk hval
    subst hk; exact (Subtype.mk.inj hval) ▸ hs.2
/-- Raymap characterization of `starOpenBall G R` for `0 ≤ r` when `0 < R j`. -/
theorem rayMap_mem_starOpenBall_iff {R : ι → ℝ} (hR : ∀ j, 0 < R j) (j : ι) {r : ℝ} (hr : 0 ≤ r) :
    G.rayMap j r ∈ starOpenBall G R ↔ r < R j := by
  rcases eq_or_lt_of_le hr with rfl | hp; · simp [hR j]
  rw [G.rayMap_of_pos j hp, ray_mem_starOpenBall_iff G R j ⟨r, hp⟩]
end StarExitDefsAndPotentials

/-- Origin exit probability $h_{p, R, i}(o) = \frac{p_i / R_i}{\sum_{k \in \iota} p_k / R_k}$. -/
noncomputable def starExitOriginVal {ι : Type*} [Fintype ι] (p R : ι → ℝ) (i : ι) : ℝ :=
  (p i / R i) / ∑ k : ι, p k / R k
/-- Functional unfolding of `starExitOriginVal`. -/
lemma starExitOriginVal_def {ι : Type*} [Fintype ι] (p R : ι → ℝ) :
    starExitOriginVal p R = fun i ↦ (p i / R i) / ∑ k : ι, p k / R k := by rfl
/-- Pointwise evaluation of `starExitOriginVal`. -/
@[simp, grind =] lemma starExitOriginVal_apply {ι : Type*} [Fintype ι] (p R : ι → ℝ) (i : ι) :
    starExitOriginVal p R i = (p i / R i) / ∑ k : ι, p k / R k := by rfl
/-- Equal-radius reduction `starExitOriginVal p (fun _ ↦ R₀) i = p i` when `∑ k, p k = 1`. -/
theorem starExitOriginVal_const_radius {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∑ k : ι, p k = 1) {R₀ : ℝ} (hR₀ : 0 < R₀) (i : ι) :
    starExitOriginVal p (fun _ ↦ R₀) i = p i := by
  rw [starExitOriginVal_apply, ← Finset.sum_div, hp, div_div_div_cancel_right₀ hR₀.ne', div_one]
/-- Origin mean exit time $w_{p, R}(o) = \frac{\sum_k p_k R_k}{\sum_k p_k / R_k}$. -/
noncomputable def starMeanExitOriginVal {ι : Type*} [Fintype ι] (p R : ι → ℝ) : ℝ :=
  (∑ k : ι, p k * R k) / ∑ k : ι, p k / R k
/-- Functional unfolding of `starMeanExitOriginVal`. -/
lemma starMeanExitOriginVal_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    starMeanExitOriginVal p = fun R ↦ (∑ k : ι, p k * R k) / ∑ k : ι, p k / R k := by rfl
/-- Pointwise evaluation of `starMeanExitOriginVal`. -/
@[simp, grind =] lemma starMeanExitOriginVal_apply {ι : Type*} [Fintype ι] (p R : ι → ℝ) :
    starMeanExitOriginVal p R = (∑ k : ι, p k * R k) / ∑ k : ι, p k / R k := by rfl

section StarExitTheorems
variable {V BEdge ι : Type*} [Fintype ι] (G : _root_.MetricGraph V BEdge ι)
/-- Star harmonic exit profile $h_{p, R, i}$ interpolating `starExitOriginVal p R i` to $\delta$. -/
noncomputable def starHarmonicExit (p R : ι → ℝ) (i : ι) : G.Point → ℝ
  | .vertex _ | .edge _ _ => starExitOriginVal p R i
  | .ray j r => starExitOriginVal p R i +
      ((by classical exact if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) *
        (min r.1 (R j) / R j)
/-- Casewise unfolding of `starHarmonicExit`. -/
lemma starHarmonicExit_def (p R : ι → ℝ) (i : ι) (x : G.Point) :
    starHarmonicExit G p R i x = match x with
      | .vertex _ | .edge _ _ => starExitOriginVal p R i
      | .ray j r => starExitOriginVal p R i +
          ((by classical exact if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) *
            (min r.1 (R j) / R j) := by cases x <;> rfl
/-- Evaluation of `starHarmonicExit` at a vertex returns `starExitOriginVal p R i`. -/
@[simp, grind =] lemma starHarmonicExit_vertex (p R : ι → ℝ) (i : ι) (v : V) :
    starHarmonicExit G p R i (.vertex v) = starExitOriginVal p R i := by rw [starHarmonicExit_def]
/-- Evaluation of `starHarmonicExit` at an interior ray point `.ray j r`. -/
@[simp, grind =] lemma starHarmonicExit_ray (p R : ι → ℝ) (i j : ι) (r : Set.Ioi (0 : ℝ)) :
    starHarmonicExit G p R i (.ray j r) = starExitOriginVal p R i +
      ((by classical exact if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) *
        (min r.1 (R j) / R j) := by rw [starHarmonicExit_def]
/-- Closed-ray formula for `starHarmonicExit G p R i (G.rayMap j r)` when `0 ≤ r` and `0 < R j`. -/
theorem starHarmonicExit_rayMap (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k) (i j : ι)
    {r : ℝ} (hr : 0 ≤ r) : starHarmonicExit G p R i (G.rayMap j r) = starExitOriginVal p R i +
      ((by classical exact if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) *
        (min r (R j) / R j) := by
  rcases eq_or_lt_of_le hr with rfl | hp; · simp [min_eq_left (hR j).le]
  rw [G.rayMap_of_pos j hp, starHarmonicExit_ray]
/-- Affine formula on `[0, R j]` for `starHarmonicExit G p R i (G.rayMap j r)`. -/
theorem starHarmonicExit_rayMap_of_le (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k) (i j : ι)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R j) :
    starHarmonicExit G p R i (G.rayMap j r) = starExitOriginVal p R i +
      ((by classical exact if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) *
        (r / R j) := by rw [starHarmonicExit_rayMap G p hR i j hr0, min_eq_left hrR]
/-- Boundary condition $h_{p, R, i}(\iota_j(R_j)) = \delta_{i,j}$ at every ray exit threshold. -/
@[simp, grind =] theorem starHarmonicExit_rayMap_self (p : ι → ℝ) {R : ι → ℝ}
    (hR : ∀ k, 0 < R k) (i j : ι) : starHarmonicExit G p R i (G.rayMap j (R j)) =
      by classical exact if i = j then (1 : ℝ) else 0 := by
  rw [starHarmonicExit_rayMap_of_le G p hR i j (hR j).le le_rfl, div_self (hR j).ne', mul_one,
    add_sub_cancel]
private lemma starExitSum_pos {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hR : ∀ k, 0 < R k)
    (hpos : ∃ k, 0 < p k) : 0 < ∑ k : ι, p k / R k :=
  let ⟨k₀, hk₀⟩ := hpos
  Finset.sum_pos' (fun k _ ↦ div_nonneg (hp k) (hR k).le)
    ⟨k₀, Finset.mem_univ k₀, div_pos hk₀ (hR k₀)⟩
/-- `starHarmonicExit G p R i` takes values in `[0, 1]` everywhere on `G.Point`. -/
theorem starHarmonicExit_mem_Icc {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hR : ∀ k, 0 < R k)
    (hpos : ∃ k, 0 < p k) (i : ι) (x : G.Point) : starHarmonicExit G p R i x ∈ Set.Icc 0 1 := by
  have hden := starExitSum_pos hp hR hpos
  have hc : starExitOriginVal p R i ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (div_nonneg (hp i) (hR i).le) hden.le, (div_le_one hden).mpr
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (hp k) (hR k).le) (Finset.mem_univ i))⟩
  cases x with
  | vertex _ | edge _ _ => rw [starHarmonicExit_def]; exact hc
  | ray j r =>
    classical
    rw [starHarmonicExit_ray]
    set t := min r.1 (R j) / R j; set δ : ℝ := if i = j then 1 else 0
    have ht0 : 0 ≤ t := div_nonneg (le_min r.2.le (hR j).le) (hR j).le
    have ht1 : t ≤ 1 := (div_le_one (hR j)).mpr (min_le_right _ _)
    have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [δ]; split_ifs <;> norm_num
    rw [show starExitOriginVal p R i + (δ - starExitOriginVal p R i) * t =
      (1 - t) * starExitOriginVal p R i + t * δ by ring]
    exact ⟨by nlinarith [hc.1, hδ.1], by nlinarith [hc.2, hδ.2]⟩
/-- Partition of unity $\sum_{i \in \iota} h_{p, R, i}(x) = 1$ everywhere on `G.Point`. -/
theorem sum_starHarmonicExit {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hR : ∀ k, 0 < R k)
    (hpos : ∃ k, 0 < p k) (x : G.Point) : ∑ i : ι, starHarmonicExit G p R i x = 1 := by
  have hsum_c : ∑ i : ι, starExitOriginVal p R i = 1 := by
    simp_rw [starExitOriginVal_apply, ← Finset.sum_div, div_self (starExitSum_pos hp hR hpos).ne']
  cases x with
  | vertex _ | edge _ _ => simp_rw [starHarmonicExit_def]; exact hsum_c
  | ray j r =>
    classical
    simp_rw [starHarmonicExit_ray, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hsum_c, Finset.sum_ite_eq', Finset.mem_univ]; simp
/-- Interior harmonicity $\frac{1}{2} (h_{p, R, i} \circ \iota_j)''(r) = 0$ on `(0, R j)`. -/
theorem half_deriv_deriv_starHarmonicExit_rayMap (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k)
    (i j : ι) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R j)) :
    (1 / 2 : ℝ) * deriv (deriv (fun s ↦ starHarmonicExit G p R i (G.rayMap j s))) r = 0 := by
  classical
  let c₀ := starExitOriginVal p R i; let m := ((if i = j then (1 : ℝ) else 0) - c₀) / R j
  have hev : (fun s ↦ starHarmonicExit G p R i (G.rayMap j s)) =ᶠ[nhds r] fun s ↦ c₀ + m * s :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ by
      dsimp only; rw [starHarmonicExit_rayMap_of_le G p hR i j hs.1.le hs.2.le]; dsimp [c₀, m]; ring
  rw [hev.deriv.deriv_eq, show deriv (fun s : ℝ ↦ c₀ + m * s) = fun _ ↦ m from funext fun s ↦
    (((hasDerivAt_id s).const_mul m).const_add c₀).deriv.trans (mul_one m), deriv_const, mul_zero]
private lemma hasDerivAt_ray_affine (c₀ δ Rj : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + (δ - c₀) * (s / Rj)) ((δ - c₀) / Rj) 0 :=
  ((((hasDerivAt_id (0 : ℝ)).div_const Rj).const_mul (δ - c₀)).const_add c₀).congr_deriv
    (by simp; ring)
/-- Outward derivative of `starHarmonicExit G p R i` along ray `j` at `0`. -/
theorem rayOutwardDeriv_starHarmonicExit (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k) (i j : ι) :
    rayOutwardDeriv G (starHarmonicExit G p R i) j =
      ((by classical exact if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) / R j := by
  classical
  exact derivWithin_Ici_zero_of_eq_on_Icc (hR j)
    (fun _ hr ↦ starHarmonicExit_rayMap_of_le G p hR i j hr.1 hr.2) (hasDerivAt_ray_affine _ _ _)
/-- Exact $p$-weighted Kirchhoff law $\mathcal{K}_p(h_{p, R, i}) = 0$ at the star vertex. -/
theorem starKirchhoffFlux_starHarmonicExit {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hR : ∀ k, 0 < R k)
    (hpos : ∃ k, 0 < p k) (i : ι) :
    starKirchhoffFlux G p (starHarmonicExit G p R i) = 0 := by
  classical
  rw [starKirchhoffFlux_def]
  simp_rw [rayOutwardDeriv_starHarmonicExit G p hR i,
    show ∀ j, p j * (((if i = j then (1 : ℝ) else 0) - starExitOriginVal p R i) / R j) =
      (if i = j then p j / R j else 0) - starExitOriginVal p R i * (p j / R j) from
      fun j ↦ by split_ifs <;> ring, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ← Finset.mul_sum, starExitOriginVal_apply, div_mul_cancel₀ _ (starExitSum_pos hp hR hpos).ne']
  simp
/-- Uniqueness of star harmonic exit profiles on `[0, R j]`. -/
theorem eq_starHarmonicExit_of_harmonic_kirchhoff [Unique V] {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hR : ∀ k, 0 < R k) (hpos : ∃ k, 0 < p k) {i : ι} {u : G.Point → ℝ}
    (hcont : ∀ k, ContinuousOn (fun r ↦ u (G.rayMap k r)) (Set.Icc 0 (R k)))
    (hd1 : ∀ k, DifferentiableOn ℝ (fun r ↦ u (G.rayMap k r)) (Set.Ioo 0 (R k)))
    (hd2_diff : ∀ k, DifferentiableOn ℝ (deriv (fun r ↦ u (G.rayMap k r))) (Set.Ioo 0 (R k)))
    (hharm : ∀ k, ∀ r ∈ Set.Ioo 0 (R k), deriv (deriv (fun s ↦ u (G.rayMap k s))) r = 0)
    (hkirch : starKirchhoffFlux G p u = 0)
    (hbdy : ∀ k, u (G.rayMap k (R k)) = by classical exact if i = k then 1 else 0)
    (j : ι) {r : ℝ} (hr : r ∈ Set.Icc 0 (R j)) :
    u (G.rayMap j r) = starHarmonicExit G p R i (G.rayMap j r) := by
  classical
  let u₀ : ℝ := u (.vertex default)
  have haff (k) {s} (hs : s ∈ Set.Icc 0 (R k)) :
      u (G.rayMap k s) = u₀ + ((if i = k then (1 : ℝ) else 0) - u₀) * (s / R k) := by
    have h := eq_affine_on_Icc_of_second_deriv_eq_zero (hR k) (hcont k) (hd1 k) (hd2_diff k)
      (hharm k) s hs
    rwa [G.rayMap_zero, Subsingleton.elim (G.rayOrigin k) default, hbdy k] at h
  have hout (k) : rayOutwardDeriv G u k = ((if i = k then (1 : ℝ) else 0) - u₀) / R k :=
    derivWithin_Ici_zero_of_eq_on_Icc (hR k) (fun s hs ↦ haff k hs) (hasDerivAt_ray_affine _ _ _)
  have hflux : starKirchhoffFlux G p u = (p i / R i) - u₀ * ∑ k : ι, p k / R k := by
    rw [starKirchhoffFlux_def]; simp_rw [hout,
      show ∀ k, p k * (((if i = k then (1 : ℝ) else 0) - u₀) / R k) =
        (if i = k then p k / R k else 0) - u₀ * (p k / R k) from fun k ↦ by split_ifs <;> ring,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ← Finset.mul_sum]; simp
  have hu₀_eq : u₀ = starExitOriginVal p R i := by
    rw [starExitOriginVal_apply, eq_div_iff (starExitSum_pos hp hR hpos).ne']; linarith
  rw [haff j hr, hu₀_eq, starHarmonicExit_rayMap_of_le G p hR i j hr.1 hr.2]
/-- Star quadratic mean-exit-time potential $w_{p, R}$ on `starOpenBall G R` (clamped outside). -/
noncomputable def starMeanExitPotential (p R : ι → ℝ) : G.Point → ℝ
  | .vertex _ | .edge _ _ => starMeanExitOriginVal p R
  | .ray j r => starMeanExitOriginVal p R * (1 - min r.1 (R j) / R j) +
      min r.1 (R j) * (R j - min r.1 (R j))
/-- Casewise unfolding of `starMeanExitPotential`. -/
lemma starMeanExitPotential_def (p R : ι → ℝ) (x : G.Point) :
    starMeanExitPotential G p R x = match x with
      | .vertex _ | .edge _ _ => starMeanExitOriginVal p R
      | .ray j r => starMeanExitOriginVal p R * (1 - min r.1 (R j) / R j) +
          min r.1 (R j) * (R j - min r.1 (R j)) := by cases x <;> rfl
/-- Evaluation of `starMeanExitPotential` at a vertex returns `starMeanExitOriginVal p R`. -/
@[simp, grind =] lemma starMeanExitPotential_vertex (p R : ι → ℝ) (v : V) :
    starMeanExitPotential G p R (.vertex v) = starMeanExitOriginVal p R := by
  rw [starMeanExitPotential_def]
/-- Evaluation of `starMeanExitPotential` at an interior ray point `.ray j r`. -/
@[simp, grind =] lemma starMeanExitPotential_ray (p R : ι → ℝ) (j : ι) (r : Set.Ioi (0 : ℝ)) :
    starMeanExitPotential G p R (.ray j r) = starMeanExitOriginVal p R * (1 - min r.1 (R j) / R j) +
      min r.1 (R j) * (R j - min r.1 (R j)) := by rw [starMeanExitPotential_def]
/-- Closed-ray formula for `starMeanExitPotential G p R (G.rayMap j r)` for `0 ≤ r`. -/
theorem starMeanExitPotential_rayMap (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k) (j : ι)
    {r : ℝ} (hr : 0 ≤ r) : starMeanExitPotential G p R (G.rayMap j r) =
      starMeanExitOriginVal p R * (1 - min r (R j) / R j) + min r (R j) * (R j - min r (R j)) := by
  rcases eq_or_lt_of_le hr with rfl | hp; · simp [min_eq_left (hR j).le]
  rw [G.rayMap_of_pos j hp, starMeanExitPotential_ray]
/-- Quadratic formula on `[0, R j]` for `starMeanExitPotential G p R (G.rayMap j r)`. -/
theorem starMeanExitPotential_rayMap_of_le (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k) (j : ι)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R j) : starMeanExitPotential G p R (G.rayMap j r) =
      starMeanExitOriginVal p R * (1 - r / R j) + r * (R j - r) := by
  rw [starMeanExitPotential_rayMap G p hR j hr0, min_eq_left hrR]
/-- Boundary vanishing $w_{p, R}(\iota_j(R_j)) = 0$ at every ray exit threshold. -/
@[simp, grind =] theorem starMeanExitPotential_rayMap_self (p : ι → ℝ) {R : ι → ℝ}
    (hR : ∀ k, 0 < R k) (j : ι) : starMeanExitPotential G p R (G.rayMap j (R j)) = 0 := by
  rw [starMeanExitPotential_rayMap_of_le G p hR j (hR j).le le_rfl, div_self (hR j).ne']; ring
/-- Strict positivity $w_{p, R}(\iota_j(r)) > 0$ on `[0, R j)` under nonzero `p ≥ 0` and `R > 0`. -/
theorem starMeanExitPotential_pos {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hR : ∀ k, 0 < R k)
    (hpos : ∃ k, 0 < p k) (j : ι) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R j) :
    0 < starMeanExitPotential G p R (G.rayMap j r) := by
  obtain ⟨k₀, hk₀⟩ := hpos
  have hw0 : 0 < starMeanExitOriginVal p R := div_pos
    (Finset.sum_pos' (fun k _ ↦ mul_nonneg (hp k) (hR k).le)
      ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (hR k₀)⟩) (starExitSum_pos hp hR ⟨k₀, hk₀⟩)
  rw [starMeanExitPotential_rayMap_of_le G p hR j hr0 hrR.le]
  linarith [mul_pos hw0 (sub_pos.mpr ((div_lt_one (hR j)).mpr hrR)),
    mul_nonneg hr0 (sub_nonneg.mpr hrR.le)]
/-- Interior Poisson equation $\frac{1}{2} (w_{p, R} \circ \iota_j)''(r) = -1$ on `(0, R j)`. -/
theorem half_deriv_deriv_starMeanExitPotential_rayMap (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k)
    (j : ι) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R j)) :
    (1 / 2 : ℝ) * deriv (deriv (fun s ↦ starMeanExitPotential G p R (G.rayMap j s))) r = -1 := by
  let w₀ := starMeanExitOriginVal p R; let a := R j - w₀ / R j
  have hev : (fun s ↦ starMeanExitPotential G p R (G.rayMap j s)) =ᶠ[nhds r]
      fun s ↦ w₀ + a * s - s ^ 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ by
      dsimp only; rw [starMeanExitPotential_rayMap_of_le G p hR j hs.1.le hs.2.le]
      dsimp [a, w₀]; ring
  have hd1 : deriv (fun s ↦ w₀ + a * s - s ^ 2) = fun s ↦ a - 2 * s := funext fun s ↦
    (((((hasDerivAt_id s).const_mul a).const_add w₀).congr_deriv (by simp)).sub
      (by simpa using hasDerivAt_pow 2 s)).deriv
  have hd2 : deriv (fun s : ℝ ↦ a - 2 * s) r = -2 :=
    ((hasDerivAt_const r a).sub (by simpa using (hasDerivAt_id r).const_mul 2)).deriv.trans
      (by ring)
  rw [hev.deriv.deriv_eq, hd1, hd2]; ring
private lemma hasDerivAt_ray_quad (w₀ Rj : ℝ) :
    HasDerivAt (fun s : ℝ ↦ w₀ * (1 - s / Rj) + s * (Rj - s)) (Rj - w₀ / Rj) 0 :=
  ((((hasDerivAt_const (0 : ℝ) 1).sub ((hasDerivAt_id (0 : ℝ)).div_const Rj)).const_mul w₀).add
    ((hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_const (0 : ℝ) Rj).sub (hasDerivAt_id 0)))).congr_deriv
    (by simp; ring)
/-- Outward derivative of `starMeanExitPotential G p R` along ray `j` at `0`. -/
theorem rayOutwardDeriv_starMeanExitPotential (p : ι → ℝ) {R : ι → ℝ} (hR : ∀ k, 0 < R k) (j : ι) :
    rayOutwardDeriv G (starMeanExitPotential G p R) j = R j - starMeanExitOriginVal p R / R j :=
  derivWithin_Ici_zero_of_eq_on_Icc (hR j)
    (fun _ hs ↦ starMeanExitPotential_rayMap_of_le G p hR j hs.1 hs.2) (hasDerivAt_ray_quad _ _)
/-- Exact $p$-weighted Kirchhoff law $\mathcal{K}_p(w_{p, R}) = 0$ at the star vertex. -/
theorem starKirchhoffFlux_starMeanExitPotential {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hR : ∀ k, 0 < R k) (hpos : ∃ k, 0 < p k) :
    starKirchhoffFlux G p (starMeanExitPotential G p R) = 0 := by
  rw [starKirchhoffFlux_def]; simp_rw [rayOutwardDeriv_starMeanExitPotential G p hR,
    show ∀ j, p j * (R j - starMeanExitOriginVal p R / R j) =
      p j * R j - starMeanExitOriginVal p R * (p j / R j) from fun j ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, starMeanExitOriginVal_apply,
    div_mul_cancel₀ _ (starExitSum_pos hp hR hpos).ne', sub_self]
/-- Symmetric-radius reduction $w_{p, (\equiv R_0)}(\iota_j(r)) = R_0^2 - r^2$ on `[0, R₀]`. -/
theorem starMeanExitPotential_const_radius {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hpos : ∃ k, 0 < p k) {R₀ : ℝ} (hR₀ : 0 < R₀) (j : ι) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R₀) :
    starMeanExitPotential G p (fun _ ↦ R₀) (G.rayMap j r) = R₀ ^ 2 - r ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := hpos
  have hsp : ∑ k : ι, p k ≠ 0 :=
    (Finset.sum_pos' (fun k _ ↦ hp k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩).ne'
  have hw0 : starMeanExitOriginVal p (fun _ ↦ R₀) = R₀ ^ 2 := by
    rw [starMeanExitOriginVal_apply, ← Finset.sum_mul, ← Finset.sum_div]; field_simp [hsp, hR₀.ne']
  rw [starMeanExitPotential_rayMap_of_le G p (fun _ ↦ hR₀) j hr0 hrR, hw0]
  field_simp [hR₀.ne']; ring
/-- Uniqueness of the star mean-exit-time potential on `[0, R j]`. -/
theorem eq_starMeanExitPotential_of_poisson_kirchhoff [Unique V] {p R : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hR : ∀ k, 0 < R k) (hpos : ∃ k, 0 < p k) {u : G.Point → ℝ}
    (hcont : ∀ k, ContinuousOn (fun r ↦ u (G.rayMap k r)) (Set.Icc 0 (R k)))
    (hd1 : ∀ k, DifferentiableOn ℝ (fun r ↦ u (G.rayMap k r)) (Set.Ioo 0 (R k)))
    (hd2_diff : ∀ k, DifferentiableOn ℝ (deriv (fun r ↦ u (G.rayMap k r))) (Set.Ioo 0 (R k)))
    (hpois : ∀ k, ∀ r ∈ Set.Ioo 0 (R k),
      (1 / 2 : ℝ) * deriv (deriv (fun s ↦ u (G.rayMap k s))) r = -1)
    (hkirch : starKirchhoffFlux G p u = 0) (hbdy : ∀ k, u (G.rayMap k (R k)) = 0)
    (j : ι) {r : ℝ} (hr : r ∈ Set.Icc 0 (R j)) :
    u (G.rayMap j r) = starMeanExitPotential G p R (G.rayMap j r) := by
  let u₀ : ℝ := u (.vertex default)
  have hquad (k) {s} (hs : s ∈ Set.Icc 0 (R k)) :
      u (G.rayMap k s) = u₀ * (1 - s / R k) + s * (R k - s) := by
    have h := quadratic_on_Icc_of_second_deriv_neg_two (hR k) (hcont k) (hd1 k) (hd2_diff k)
      (hpois k) s hs
    rw [G.rayMap_zero, Subsingleton.elim (G.rayOrigin k) default, hbdy k] at h
    linarith [show u₀ + (0 - u₀) * (s / R k) = u₀ * (1 - s / R k) by ring]
  have hout (k) : rayOutwardDeriv G u k = R k - u₀ / R k :=
    derivWithin_Ici_zero_of_eq_on_Icc (hR k) (fun s hs ↦ hquad k hs) (hasDerivAt_ray_quad _ _)
  have hflux : starKirchhoffFlux G p u = (∑ k : ι, p k * R k) - u₀ * ∑ k : ι, p k / R k := by
    rw [starKirchhoffFlux_def]; simp_rw [hout,
      show ∀ k, p k * (R k - u₀ / R k) = p k * R k - u₀ * (p k / R k) from fun k ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hu₀_eq : u₀ = starMeanExitOriginVal p R := by
    rw [starMeanExitOriginVal_apply, eq_div_iff (starExitSum_pos hp hR hpos).ne']; linarith
  rw [hquad j hr, hu₀_eq, starMeanExitPotential_rayMap_of_le G p hR j hr.1 hr.2]
end StarExitTheorems

/-! ### 6. Separating rapid-drainage witness and nontrivial test-domain witnesses -/

/-- Asymmetric star-exit and rapid-drainage separation on `Bool`. -/
theorem exists_starMeanExitOriginVal_gt_max_weighted_sq_and_lt_sq :
    (∃ p R : Bool → ℝ, (∀ b, 0 < p b) ∧ (∑ b : Bool, p b = 1) ∧ (∀ b, 0 < R b) ∧
      max (p true * R true ^ 2) (p false * R false ^ 2) < starMeanExitOriginVal p R) ∧
    (∀ L : ℝ, 2 ≤ L →
      let p : Bool → ℝ := fun b ↦ if b then 9 / 10 else 1 / 10
      let R : Bool → ℝ := fun b ↦ if b then L else 1 / 10
      (∀ b, 0 < p b) ∧ (∑ b : Bool, p b = 1) ∧ (∀ b, 0 < R b) ∧
        starMeanExitOriginVal p R < L ∧ L < p true * R true ^ 2) := by
  refine ⟨⟨fun b ↦ if b then 1 / 25 else 24 / 25, fun b ↦ if b then 5 else 1,
    fun b ↦ by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num,
    fun b ↦ by cases b <;> norm_num, by
      rw [starMeanExitOriginVal_apply, Fintype.sum_bool, Fintype.sum_bool]; norm_num⟩,
    fun L hL ↦ ⟨fun b ↦ by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num,
      fun b ↦ Bool.rec (by norm_num) (by dsimp; linarith) b, ?_, by dsimp; nlinarith⟩⟩
  rw [starMeanExitOriginVal_apply, Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]; rw [div_lt_iff₀ (by positivity)]
  have hL0 : L ≠ 0 := by linarith
  linarith [show L * (9 / 10 / L + 1 / 10 / (1 / 10)) = 9 / 10 + L by field_simp [hL0]]
/-- Nontrivial positive witness for `IsStarKirchhoffBoundedTestFun` on `starMetricGraph Bool`. -/
theorem exists_isStarKirchhoffBoundedTestFun_nontrivial :
    Nontrivial (starMetricGraph Bool).Point ∧ ∃ (p : Bool → ℝ)
      (u : (starMetricGraph Bool).Point → ℝ), (∀ b, 0 < p b) ∧ (∑ b : Bool, p b = 1) ∧
      u (.vertex ()) ≠ u ((starMetricGraph Bool).rayMap true 1) ∧
      IsStarKirchhoffBoundedTestFun (starMetricGraph Bool) p u := by
  have hp : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num
  refine ⟨inferInstance, fun _ ↦ 1 / 2, walshAngularCutoff _ (fun _ ↦ 1 / 2) true 1,
    fun _ ↦ by norm_num, hp, ?_,
    isStarKirchhoffBoundedTestFun_walshAngularCutoff _ hp true zero_lt_one⟩
  rw [walshAngularCutoff_eq_of_starRadial_le _ _ true zero_lt_one
      (by rw [(starMetricGraph Bool).starRadial_vertex]; exact zero_le_one),
    walshAngularCutoff_eq_of_starRadial_le _ _ true zero_lt_one
      (by rw [(starMetricGraph Bool).starRadial_rayMap true zero_le_one]),
    walshAngularObs_vertex, walshAngularObs_rayMap _ _ true true zero_le_one]; norm_num
/-- Strict separation between `IsStarKirchhoffTestFun` and `IsStarKirchhoffBoundedTestFun`. -/
theorem exists_isStarKirchhoffTestFun_not_bounded :
    ∃ (p : Bool → ℝ) (u : (starMetricGraph Bool).Point → ℝ),
      (∀ b, 0 < p b) ∧ (∑ b : Bool, p b = 1) ∧
      IsStarKirchhoffTestFun (starMetricGraph Bool) p u ∧
      ¬ IsStarKirchhoffBoundedTestFun (starMetricGraph Bool) p u := by
  refine ⟨fun _ ↦ 1 / 2, (fun r : ℝ ↦ r ^ 2) ∘ (starMetricGraph Bool).starRadial,
    fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num,
    isStarKirchhoffTestFun_comp_starRadial_of_even _ _ (fun r ↦ neg_sq r) (contDiff_id.pow 2),
    fun hbdd ↦ ?_⟩
  obtain ⟨U, hU, hU_eq⟩ := hbdd.1 true; obtain ⟨C, hC⟩ := hU.2.1
  let r : ℝ := max C 0 + 1; have hbd := hC r; have hval := hU_eq r (by positivity)
  simp only [Function.comp_apply] at hval
  rw [(starMetricGraph Bool).starRadial_rayMap true (by positivity)] at hval
  rw [← hval, abs_of_nonneg (sq_nonneg r)] at hbd; nlinarith [le_max_left C 0, le_max_right C 0]
/-- Nontrivial negative witness for `IsStarKirchhoffTestFun` on `starMetricGraph Bool`. -/
theorem exists_not_isStarKirchhoffTestFun_nontrivial :
    Nontrivial (starMetricGraph Bool).Point ∧ ∃ (p : Bool → ℝ)
      (u : (starMetricGraph Bool).Point → ℝ), (∀ b, 0 < p b) ∧ (∑ b : Bool, p b = 1) ∧
      Continuous u ∧ ¬ IsStarKirchhoffTestFun (starMetricGraph Bool) p u := by
  have hp : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num
  refine ⟨inferInstance, fun _ ↦ 1 / 2, (starMetricGraph Bool).starRadial, fun _ ↦ by norm_num, hp,
    continuous_starRadial _, fun htest ↦ ?_⟩
  have hout (b : Bool) : rayOutwardDeriv (starMetricGraph Bool)
      (starMetricGraph Bool).starRadial b = 1 := by
    rw [rayOutwardDeriv_of_eq_on_Ici _ differentiableAt_id
      (fun _ hr ↦ (starMetricGraph Bool).starRadial_rayMap b hr), deriv_id]
  have hflux : starKirchhoffFlux (starMetricGraph Bool) (fun _ ↦ 1 / 2)
      (starMetricGraph Bool).starRadial = 1 := by
    rw [starKirchhoffFlux_def]; simp_rw [hout, mul_one, hp]
  linarith [htest.2.2, hflux]

end PaperLib.MetricGraph
