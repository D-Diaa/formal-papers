module

public import PaperLib.Geometry.Horofunction.Projection
public import PaperLib.Topology.Compactification.Poset
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Regularity Along Geodesics and the Visual Compactification from Every Point

This module develops first-order distance regularity along geodesics and the diagonal visual
compactification from every basepoint on proper, uniquely geodesic, straight metric spaces $(X, d)$:
the $C^1$-along-geodesics and constant distance variation properties, the directional first
variation of distance, the all-point visual compactification
`Metric.allVisualCompactification X` built via `TopologicalSpace.HausdorffCompactification.piSup`,
the continuous comparison morphism from the horofunction compactification, the directional
differentiability of horofunctions along geodesics, the canonical isomorphism between the
horofunction compactification and the visual compactification from every point, the resulting
characterization of filter convergence, and concrete `[Nontrivial]` witnesses on real inner product
spaces (including `EuclideanSpace ℝ (Fin 2)`) and `WithLp ⊤ (ℝ × ℝ)`.

## Main declarations

- `Metric.HasC1DistAlongGeodesics`, `Metric.HasC1DistAlongGeodesics.hasDerivAt_dist_of_ne`,
  `Metric.HasC1DistAlongGeodesics.continuousAt_deriv_dist_of_ne`,
  `Metric.HasConstantDistVariation`, `Metric.HasConstantDistVariation.deriv_dist_apply_ray`,
  `Metric.HasConstantDistVariation.deriv_dist_eq_ofPoint_one`, `Metric.dirDistVariation`,
  `Metric.hasDerivAt_dist_of_dirDistVariation`, `Metric.dirDistVariation_eq_of_ofPoint_eq`.
- `Metric.allVisualCompactification`, `Metric.allVisualProjHom`,
  `Metric.visualCompactification_le_allVisualCompactification`,
  `Metric.horofunctionToAllVisualHom`,
  `Metric.allVisualCompactification_le_horofunctionCompactification`,
  `Metric.tendsto_allVisualEmb_iff_forall`, `Metric.exists_tendsto_allVisualEmb_iff`.
- `Metric.hasDerivAt_horofunction_comp_isIsometricLine`,
  `Metric.hasDerivAt_horofunction_comp_line`,
  `Metric.hasDerivAt_horofunction_comp_isIsometricLine_at`,
  `Metric.deriv_horofunction_comp_eq_of_mem_horoFiber`.
- `Metric.injective_horofunctionToAllVisualHom`, `Metric.horofunctionEquivAllVisual`,
  `Metric.exists_tendsto_horofunctionEmb_iff_forall_exists_tendsto_visualEmb`,
  `Metric.exists_tendsto_horoboundary_iff_forall_exists_tendsto_visualBoundary`.
- `Metric.instHasC1DistAlongGeodesicsInnerProduct`,
  `Metric.instHasConstantDistVariationInnerProduct`, `Metric.dirDistVariation_innerProduct`,
  `Metric.horofunctionEquivAllVisualEuclideanTwo`,
  `Metric.not_hasC1DistAlongGeodesics_linftyProd`,
  `Metric.not_hasConstantDistVariation_linftyProd`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped RealInnerProductSpace

namespace Metric

/-! ### Distance differentiability along geodesics and constant distance variation -/

section DistanceRegularity

/-- A metric space is *$C^1$ along geodesics* if for every bi-infinite unit-speed geodesic
$\alpha : \mathbb{R} \to X$, the distance function $s \mapsto d(\alpha(s), p)$ is differentiable at
every $t \in \mathbb{R}$ with $p \ne \alpha(t)$, and the derivative $(t, p) \mapsto
\left.\frac{d}{ds} d(\alpha(s), p)\right|_{s=t}$ is jointly continuous on
$\{(t, p) \in \mathbb{R} \times X \mid p \ne \alpha(t)\}$. -/
class HasC1DistAlongGeodesics (X : Type*) [MetricSpace X] : Prop where
  /-- Distance along a bi-infinite geodesic is differentiable away from the geodesic. -/
  differentiableAt_dist_of_ne : ∀ {α : ℝ → X}, IsIsometricLine α →
    ∀ {t : ℝ} {p : X}, p ≠ α t → DifferentiableAt ℝ (fun s ↦ dist (α s) p) t
  /-- The derivative of distance along a bi-infinite geodesic is jointly continuous away from the
  diagonal $\{(t, \alpha(t))\}$. -/
  continuousOn_deriv_dist : ∀ {α : ℝ → X}, IsIsometricLine α →
    ContinuousOn (fun q : ℝ × X ↦ deriv (fun s ↦ dist (α s) q.2) q.1)
      {q : ℝ × X | q.2 ≠ α q.1}

/-- A metric space has *constant distance variation* if for every $x \in X$, every bi-infinite
unit-speed geodesic $\alpha$ with $\alpha(0) = x$, and every geodesic ray $\eta$ starting at $x$,
existence and value of $\left.\frac{d}{du} d(\alpha(u), \eta(s))\right|_{u=0}$ are independent of
$s > 0$. -/
class HasConstantDistVariation (X : Type*) [MetricSpace X] : Prop where
  /-- Differentiability of $u \mapsto d(\alpha(u), \eta(s))$ at $0$ is independent of $s > 0$. -/
  differentiableAt_dist_ray_iff : ∀ {x : X} {α : ℝ → X}, IsIsometricLine α → α 0 = x →
    ∀ (η : GeodesicRay x) {s : ℝ} (hs : 0 < s),
      DifferentiableAt ℝ (fun u ↦ dist (α u) (η ⟨s, hs.le⟩)) 0 ↔
        DifferentiableAt ℝ (fun u ↦ dist (α u) (η ⟨1, zero_le_one⟩)) 0
  /-- The derivative $\left.\frac{d}{du} d(\alpha(u), \eta(s))\right|_{u=0}$ is independent of
  $s > 0$. -/
  deriv_dist_ray_eq : ∀ {x : X} {α : ℝ → X}, IsIsometricLine α → α 0 = x →
    ∀ (η : GeodesicRay x) {s : ℝ} (hs : 0 < s),
      deriv (fun u ↦ dist (α u) (η ⟨s, hs.le⟩)) 0 =
        deriv (fun u ↦ dist (α u) (η ⟨1, zero_le_one⟩)) 0

private lemma isIsometricLine_shift {X : Type*} [PseudoMetricSpace X] {α : ℝ → X}
    (hα : IsIsometricLine α) (r : ℝ) : IsIsometricLine (fun u : ℝ ↦ α (r + u)) :=
  isIsometricLine_iff.mpr fun s t ↦ by
    rw [isIsometricLine_iff.mp hα (r + s) (r + t), add_sub_add_left_eq_sub]

private lemma deriv_shift_zero {f : ℝ → ℝ} (t : ℝ) :
    deriv (fun u : ℝ ↦ f (t + u)) 0 = deriv f t := by
  have h : (fun u : ℝ ↦ f (t + u)) = fun u : ℝ ↦ f (u + t) := funext fun u ↦ by rw [add_comm]
  rw [h, deriv_comp_add_const, zero_add]

section C1API
variable {X : Type*} [MetricSpace X] [HasC1DistAlongGeodesics X]

/-- Explicit `HasDerivAt` form of `HasC1DistAlongGeodesics.differentiableAt_dist_of_ne`. -/
theorem HasC1DistAlongGeodesics.hasDerivAt_dist_of_ne {α : ℝ → X} (hα : IsIsometricLine α)
    {t : ℝ} {p : X} (hp : p ≠ α t) :
    HasDerivAt (fun s : ℝ ↦ dist (α s) p) (deriv (fun s : ℝ ↦ dist (α s) p) t) t :=
  (HasC1DistAlongGeodesics.differentiableAt_dist_of_ne hα hp).hasDerivAt

/-- Pointwise continuity of $(t, p) \mapsto \left.\frac{d}{ds} d(\alpha(s), p)\right|_{s=t}$ at
every off-geodesic pair $(t, p)$ with $p \ne \alpha(t)$. -/
theorem HasC1DistAlongGeodesics.continuousAt_deriv_dist_of_ne {α : ℝ → X} (hα : IsIsometricLine α)
    {t : ℝ} {p : X} (hp : p ≠ α t) :
    ContinuousAt (fun q : ℝ × X ↦ deriv (fun s ↦ dist (α s) q.2) q.1) (t, p) := by
  have hopen : IsOpen {q : ℝ × X | q.2 ≠ α q.1} :=
    isOpen_ne_fun continuous_snd
      ((isIsometricLine_iff_isometry.mp hα).continuous.comp continuous_fst)
  exact (HasC1DistAlongGeodesics.continuousOn_deriv_dist hα).continuousAt (hopen.mem_nhds hp)

end C1API

section ConstVarAPI
variable {X : Type*} [MetricSpace X] [HasConstantDistVariation X]

/-- Constant distance variation at an arbitrary parameter $t \in \mathbb{R}$ along a bi-infinite
geodesic $\alpha$ and a ray $\eta$ emanating from $\alpha(t)$. -/
theorem HasConstantDistVariation.deriv_dist_apply_ray {α : ℝ → X} (hα : IsIsometricLine α)
    (t : ℝ) (η : GeodesicRay (α t)) {r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ ↦ dist (α s) (η ⟨r, hr.le⟩)) t =
      deriv (fun s : ℝ ↦ dist (α s) (η ⟨1, zero_le_one⟩)) t := by
  rw [← deriv_shift_zero (f := fun s ↦ dist (α s) (η ⟨r, hr.le⟩)) t,
    ← deriv_shift_zero (f := fun s ↦ dist (α s) (η ⟨1, zero_le_one⟩)) t]
  exact HasConstantDistVariation.deriv_dist_ray_eq (isIsometricLine_shift hα t) (by simp) η hr

/-- In a straight space with constant distance variation, the derivative of $s \mapsto d(\alpha(s),
y)$ at $t$ equals its value with $y$ replaced by the unit-distance point on the ray from
$\alpha(t)$ through $y$. -/
theorem HasConstantDistVariation.deriv_dist_eq_ofPoint_one [IsStraightSpace X]
    {α : ℝ → X} (hα : IsIsometricLine α) (t : ℝ) {y : X} (hy : y ≠ α t) :
    deriv (fun s : ℝ ↦ dist (α s) y) t =
      deriv (fun s : ℝ ↦ dist (α s) (GeodesicRay.ofPoint (α t) y hy ⟨1, zero_le_one⟩)) t := by
  simpa only [GeodesicRay.ofPoint_apply_dist (α t) y hy] using
    HasConstantDistVariation.deriv_dist_apply_ray hα t (GeodesicRay.ofPoint (α t) y hy)
      (dist_pos.mpr hy.symm)

end ConstVarAPI

section DirDistVariation
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

/-- The directional first variation of distance at $p \in X$ along a geodesic ray $\gamma$ with
respect to a target ray $\eta$, defined by
$\left.\frac{d}{dt} d(\gamma(t), \eta(1))\right|_{t=0}$. -/
noncomputable def dirDistVariation (p : X) (η γ : GeodesicRay p) : ℝ :=
  deriv (fun t : ℝ ↦ dist (γ.line t) (η ⟨1, zero_le_one⟩)) 0

theorem dirDistVariation_def (p : X) (η γ : GeodesicRay p) :
    dirDistVariation p η γ = deriv (fun t : ℝ ↦ dist (γ.line t) (η ⟨1, zero_le_one⟩)) 0 := rfl

private lemma ofPoint_apply_one_congr {a b y : X} (hab : a = b) (ha : y ≠ a) (hb : y ≠ b) :
    GeodesicRay.ofPoint a y ha ⟨1, zero_le_one⟩ = GeodesicRay.ofPoint b y hb ⟨1, zero_le_one⟩ := by
  subst hab; rfl

/-- Under $C^1$ regularity along geodesics and constant distance variation, the derivative of
$t \mapsto d(\gamma(t), y)$ at $0$ equals `dirDistVariation p (GeodesicRay.ofPoint p y hyp) γ`. -/
theorem hasDerivAt_dist_of_dirDistVariation [HasC1DistAlongGeodesics X] [HasConstantDistVariation X]
    {p y : X} (hyp : y ≠ p) (γ : GeodesicRay p) :
    HasDerivAt (fun t : ℝ ↦ dist (γ.line t) y)
      (dirDistVariation p (GeodesicRay.ofPoint p y hyp) γ) 0 := by
  have hne : y ≠ γ.line 0 := by rwa [γ.line_zero]
  have hd := HasC1DistAlongGeodesics.hasDerivAt_dist_of_ne γ.isIsometricLine_line hne
  rwa [HasConstantDistVariation.deriv_dist_eq_ofPoint_one γ.isIsometricLine_line 0 hne,
    ofPoint_apply_one_congr γ.line_zero hne hyp] at hd

/-- Constant distance variation implies that the distance derivative along $\gamma$ at $0$ depends
only on the initial ray direction from $p$ to $y$. -/
theorem dirDistVariation_eq_of_ofPoint_eq [HasConstantDistVariation X] {p y₁ y₂ : X}
    (h₁ : y₁ ≠ p) (h₂ : y₂ ≠ p) (hray : GeodesicRay.ofPoint p y₁ h₁ = GeodesicRay.ofPoint p y₂ h₂)
    (γ : GeodesicRay p) :
    deriv (fun t : ℝ ↦ dist (γ.line t) y₁) 0 = deriv (fun t : ℝ ↦ dist (γ.line t) y₂) 0 := by
  have hne₁ : y₁ ≠ γ.line 0 := by rwa [γ.line_zero]
  have hne₂ : y₂ ≠ γ.line 0 := by rwa [γ.line_zero]
  rw [HasConstantDistVariation.deriv_dist_eq_ofPoint_one γ.isIsometricLine_line 0 hne₁,
    HasConstantDistVariation.deriv_dist_eq_ofPoint_one γ.isIsometricLine_line 0 hne₂,
    ofPoint_apply_one_congr γ.line_zero hne₁ h₁,
    ofPoint_apply_one_congr γ.line_zero hne₂ h₂, hray]

end DirDistVariation

end DistanceRegularity

/-! ### The visual compactification from every point -/

section AllVisual
variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsStraightSpace X]

variable (X) in
/-- The *visual compactification of $X$ from every point*, realized as the diagonal Tychonoff
supremum `TopologicalSpace.HausdorffCompactification.piSup (fun p : X ↦ visualCompactification p)`
inside $\prod_{p \in X} \overline{X}_p^v$. -/
noncomputable def allVisualCompactification [Nonempty X] :
    TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.piSup (fun p : X ↦ visualCompactification p)

variable (X) in
theorem allVisualCompactification_def [Nonempty X] :
    allVisualCompactification X =
      TopologicalSpace.HausdorffCompactification.piSup (fun p : X ↦ visualCompactification p) :=
  rfl

/-- Canonical coordinate projection morphism from `allVisualCompactification X` onto
`visualCompactification p`. -/
noncomputable def allVisualProjHom [Nonempty X] (p : X) :
    (allVisualCompactification X).Hom (visualCompactification p) :=
  TopologicalSpace.HausdorffCompactification.piSupProjHom (fun q : X ↦ visualCompactification q) p

theorem allVisualProjHom_def [Nonempty X] (p : X) :
    allVisualProjHom p =
      TopologicalSpace.HausdorffCompactification.piSupProjHom
        (fun q : X ↦ visualCompactification q) p := rfl

theorem allVisualProjHom_emb [Nonempty X] (p x : X) :
    allVisualProjHom p ((allVisualCompactification X).emb x) = visualEmb p x := rfl

/-- The all-point visual compactification dominates every single-basepoint visual
compactification. -/
theorem visualCompactification_le_allVisualCompactification [Nonempty X] (p : X) :
    visualCompactification p ≤ allVisualCompactification X :=
  TopologicalSpace.HausdorffCompactification.le_piSup (fun q : X ↦ visualCompactification q) p

/-- The canonical compactification morphism
$\widetilde{\Pi}_b : \overline{X}_b^h \to \overline{X}^V$ recording the visual projection at every
basepoint $p \in X$. -/
noncomputable def horofunctionToAllVisualHom [Nonempty X] (b : X) :
    (horofunctionCompactification b).Hom (allVisualCompactification X) :=
  TopologicalSpace.HausdorffCompactification.piSupLiftHom
    (F := fun p : X ↦ visualCompactification p)
    fun p ↦ (horofunctionToVisualHom p).comp (horofunctionCompactificationEquiv b p).toHom

theorem horofunctionToAllVisualHom_def [Nonempty X] (b : X) :
    horofunctionToAllVisualHom b =
      TopologicalSpace.HausdorffCompactification.piSupLiftHom
        (F := fun p : X ↦ visualCompactification p)
        fun p ↦ (horofunctionToVisualHom p).comp (horofunctionCompactificationEquiv b p).toHom :=
  rfl

@[simp, grind =] theorem allVisualProjHom_horofunctionToAllVisualHom [Nonempty X] (b p : X)
    (ξ : horofunctionCompactification b) :
    allVisualProjHom p (horofunctionToAllVisualHom b ξ) =
      horoVisualProj p (horofunctionChangeBase b p ξ) := rfl

/-- The horofunction compactification always dominates the all-point visual compactification. -/
theorem allVisualCompactification_le_horofunctionCompactification [Nonempty X] (b : X) :
    allVisualCompactification X ≤ horofunctionCompactification b :=
  ⟨horofunctionToAllVisualHom b⟩

/-- Convergence to a prescribed limit $z$ in `allVisualCompactification X` is equivalent to
coordinatewise convergence to `allVisualProjHom p z` in every `VisualCompactification p`. -/
theorem tendsto_allVisualEmb_iff_forall [Nonempty X] {ι : Type*} {l : Filter ι} {f : ι → X}
    {z : allVisualCompactification X} :
    Tendsto ((allVisualCompactification X).emb ∘ f) l (𝓝 z) ↔
      ∀ p : X, Tendsto (visualEmb p ∘ f) l (𝓝 (allVisualProjHom p z)) :=
  tendsto_subtype_rng.trans tendsto_pi_nhds

/-- A filter converges in `allVisualCompactification X` if and only if its image under `visualEmb p`
converges in `VisualCompactification p` for every basepoint $p \in X$. -/
theorem exists_tendsto_allVisualEmb_iff [Nonempty X] {ι : Type*} {l : Filter ι} {f : ι → X} :
    (∃ z : allVisualCompactification X,
      Tendsto ((allVisualCompactification X).emb ∘ f) l (𝓝 z)) ↔
      ∀ p : X, ∃ q : VisualCompactification p, Tendsto (visualEmb p ∘ f) l (𝓝 q) := by
  refine ⟨fun ⟨z, hz⟩ p ↦ ⟨allVisualProjHom p z, tendsto_allVisualEmb_iff_forall.mp hz p⟩,
    fun h ↦ ?_⟩
  rcases eq_or_neBot l with rfl | hl
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨(allVisualCompactification X).emb x₀, tendsto_bot⟩
  · choose q hq using h
    have hpi : Tendsto (fun i ↦ TopologicalSpace.HausdorffCompactification.piDiagonal
        (fun p : X ↦ visualCompactification p) (f i)) l (𝓝 q) :=
      tendsto_pi_nhds.mpr hq
    have hmem : q ∈ closure (Set.range (TopologicalSpace.HausdorffCompactification.piDiagonal
        (fun p : X ↦ visualCompactification p))) :=
      mem_closure_of_tendsto hpi (Eventually.of_forall fun i ↦ ⟨f i, rfl⟩)
    exact ⟨⟨q, hmem⟩, tendsto_subtype_rng.mpr hpi⟩

end AllVisual

/-! ### First derivative of horofunctions along geodesics -/

section FirstDerivative
variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsStraightSpace X]

private lemma isOptimalGeodesic_of_mem_horoFiber {b : X} {γ : GeodesicRay b}
    {ξ : HorofunctionCompactification b} (hξ : ξ ∈ horoFiber b γ) :
    IsOptimalGeodesic b ξ γ := by
  have hξb := horoFiber_subset_horoboundary b γ hξ
  have hopt : optimalRay b ξ hξb = γ := injective_visualBoundaryEmb b
    ((horoVisualProj_of_mem_horoboundary hξb).symm.trans (mem_horoFiber_iff.mp hξ))
  simpa only [hopt] using isOptimalGeodesic_optimalRay hξb

/-- Arzelà–Ascoli convergence of bi-infinite isometric lines in a proper straight space: if a
sequence of isometric lines converges at times $0$ and $1$ to points $p_0 \ne p_1$, then it
converges pointwise on all of $\mathbb{R}$ to the unique isometric line through $p_0$ and $p_1$. -/
private lemma tendsto_isIsometricLine_of_tendsto_zero_one {ℓs : ℕ → ℝ → X}
    (hℓs : ∀ k, IsIsometricLine (ℓs k)) {p₀ p₁ : X}
    (h0 : Tendsto (fun k ↦ ℓs k 0) atTop (𝓝 p₀))
    (h1 : Tendsto (fun k ↦ ℓs k 1) atTop (𝓝 p₁)) (s : ℝ) :
    ∃ hp : p₀ ≠ p₁, Tendsto (fun k ↦ ℓs k s) atTop
      (𝓝 (IsStraightSpace.geodesicLine p₀ p₁ hp s)) := by
  have hd01 : dist p₀ p₁ = 1 :=
    tendsto_nhds_unique (h0.dist h1) (by simp [isIsometricLine_iff.mp (hℓs _) 0 1])
  have hp : p₀ ≠ p₁ := fun h ↦ by rw [h, dist_self] at hd01; exact zero_ne_one hd01
  refine ⟨hp, ?_⟩
  let ℓ : ℝ → X := IsStraightSpace.geodesicLine p₀ p₁ hp
  have hℓ_iso := IsStraightSpace.isIsometricLine_geodesicLine p₀ p₁ hp
  have hℓ0 : ℓ 0 = p₀ := IsStraightSpace.geodesicLine_zero p₀ p₁ hp
  have hℓ1 : ℓ 1 = p₁ := by rw [← hd01]; exact IsStraightSpace.geodesicLine_dist p₀ p₁ hp
  set R : ℝ := max 1 |s|
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left 1 |s|)
  have hR_le : -R ≤ R := by linarith
  let u₀ : Icc (-R) R := ⟨0, by linarith, hR_pos.le⟩
  let u₁ : Icc (-R) R := ⟨1, by linarith, le_max_left 1 |s|⟩
  let a : Icc (-R) R := ⟨-R, left_mem_Icc.mpr hR_le⟩
  let c : Icc (-R) R := ⟨R, right_mem_Icc.mpr hR_le⟩
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall p₀).mp (isBounded_range_of_tendsto _ h0)
  let F : ℕ → C(Icc (-R) R, X) := fun k ↦
    ⟨fun u ↦ ℓs k u.1, (isIsometricLine_iff_isometry.mp (hℓs k)).continuous.comp
      continuous_subtype_val⟩
  let F₀ : C(Icc (-R) R, X) :=
    ⟨fun u ↦ ℓ u.1, (isIsometricLine_iff_isometry.mp hℓ_iso).continuous.comp continuous_subtype_val⟩
  have hK : IsCompact (closure (Set.range F)) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (fun u ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun v hv k ↦ ?_⟩)
      fun u ↦ ⟨closedBall p₀ (R + M), isCompact_closedBall p₀ (R + M), fun k ↦ ?_⟩
    · change dist (ℓs k u.1) (ℓs k v.1) < ε
      rw [isIsometricLine_iff.mp (hℓs k) u.1 v.1, abs_sub_comm]
      simpa only [Subtype.dist_eq, Real.dist_eq] using hv
    · change dist (ℓs k u.1) p₀ ≤ R + M
      have htri := dist_triangle (ℓs k u.1) (ℓs k 0) p₀
      rw [isIsometricLine_iff.mp (hℓs k) u.1 0, sub_zero] at htri
      linarith [abs_le.mpr u.2, mem_closedBall.mp (hM ⟨k, rfl⟩)]
  have hF_lim : Tendsto F atTop (𝓝 F₀) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k ↦ subset_closure ⟨k, rfl⟩) fun φ _ hφ ↦ ?_
    have hφ_dist : ∀ u v : Icc (-R) R, dist (φ u) (φ v) = |(u : ℝ) - v| := fun u v ↦ by
      have hcl := hφ.continuousAt_comp (f := fun g : C(Icc (-R) R, X) ↦ dist (g u) (g v))
        ((continuous_eval_const u).dist (continuous_eval_const v)).continuousAt
      exact isClosed_singleton.mem_of_mapClusterPt hcl <|
        Eventually.of_forall fun k ↦ isIsometricLine_iff.mp (hℓs k) u.1 v.1
    have hφ0 : φ u₀ = p₀ := eq_of_nhds_neBot <| ClusterPt.mono
      (hφ.continuousAt_comp (f := fun g : C(Icc (-R) R, X) ↦ g u₀)
        (continuous_eval_const u₀).continuousAt) h0
    have hφ1 : φ u₁ = p₁ := eq_of_nhds_neBot <| ClusterPt.mono
      (hφ.continuousAt_comp (f := fun g : C(Icc (-R) R, X) ↦ g u₁)
        (continuous_eval_const u₁).continuousAt) h1
    have hdR : dist (φ a) (φ c) = 2 * R := by
      have hd := hφ_dist a c
      rw [show (a : ℝ) - c = -(2 * R) by dsimp [a, c]; ring, abs_neg,
        abs_of_pos (by positivity)] at hd; exact hd
    have hne : φ a ≠ φ c := fun h ↦ by rw [h, dist_self] at hdR; linarith
    let ℓ' : ℝ → X := fun u ↦ IsStraightSpace.geodesicLine (φ a) (φ c) hne (u + R)
    have hℓ'_iso : IsIsometricLine ℓ' := isIsometricLine_iff.mpr fun u v ↦ by
      rw [IsStraightSpace.dist_geodesicLine, add_sub_add_right_eq_sub]
    have hseg₁ : TauCeti.IsGeodesicSegment
        (fun w ↦ φ (projIcc (-R) R hR_le (AffineMap.lineMap (-R) R w))) (φ a) (φ c) := by
      refine ⟨by simp [AffineMap.lineMap_apply_zero, a], by simp [AffineMap.lineMap_apply_one, c],
        fun u hu v hv ↦ ?_⟩
      have hlu := (convex_Icc (-R) R).lineMap_mem a.2 c.2 hu
      have hlv := (convex_Icc (-R) R).lineMap_mem a.2 c.2 hv
      rw [hφ_dist, projIcc_of_mem hR_le hlu, projIcc_of_mem hR_le hlv, hdR, ← Real.dist_eq,
        dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith : -R - R ≤ 0)]; ring_nf
    have hseg₂ : TauCeti.IsGeodesicSegment
        (fun w ↦ ℓ' (AffineMap.lineMap (-R) R w)) (φ a) (φ c) := by
      simpa only [ℓ', neg_add_cancel, IsStraightSpace.geodesicLine_zero,
        show R + R = dist (φ a) (φ c) by linarith, IsStraightSpace.geodesicLine_dist] using
        hℓ'_iso.isGeodesicSegment_comp_lineMap (-R) R
    have hagree : ∀ u : Icc (-R) R, φ u = ℓ' u.1 := fun u ↦ by
      set w : ℝ := (u.1 + R) / (2 * R)
      have hw : w ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [u.2.1]) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [u.2.2])⟩
      have hlm : AffineMap.lineMap (-R) R w = u.1 := by
        rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; dsimp [w]
        field_simp [hR_pos.ne']; ring
      simpa only [hlm, projIcc_of_mem hR_le u.2] using
        IsUniquelyGeodesicSpace.unique_geodesic hseg₁ hseg₂ w hw
    have hℓ'_eq : ℓ' = ℓ := IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one
      hℓ'_iso hℓ_iso ((hagree u₀).symm.trans (hφ0.trans hℓ0.symm))
      ((hagree u₁).symm.trans (hφ1.trans hℓ1.symm))
    exact ContinuousMap.ext fun u ↦ (hagree u).trans (congrFun hℓ'_eq u.1)
  exact ((continuous_eval_const ⟨s, abs_le.mp (le_max_right 1 |s|)⟩).tendsto F₀).comp hF_lim

/-- Common cluster-point compactness lemma: a sequence of rays `rs k : GeodesicRay (α (ts k))`
with `ts k ∈ [-1, 1]` converging to `T` converges at time `1` to the optimal ray of `ξ` at `α T`
provided every pointwise isometric-line limit of a subsequence is optimal for `ξ` at `α T`. -/
private lemma tendsto_ray_one_to_optimalRay_one {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) {α : ℝ → X} (hα : IsIsometricLine α) (hα0 : α 0 = b)
    {ts : ℕ → ℝ} {T : ℝ} (hts_mem : ∀ k, ts k ∈ Icc (-1 : ℝ) 1)
    (hts_lim : Tendsto ts atTop (𝓝 T)) (rs : ∀ k, GeodesicRay (α (ts k)))
    (hopt : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (β : GeodesicRay (α T)),
      (∀ s : ℝ, Tendsto (fun k ↦ (rs (ψ k)).line s) atTop (𝓝 (β.line s))) →
      IsOptimalGeodesic (α T) (horofunctionChangeBase b (α T) ξ) β) :
    Tendsto (fun k ↦ (rs k) ⟨1, zero_le_one⟩) atTop
      (𝓝 ((optimalRay (α T) (horofunctionChangeBase b (α T) ξ)
        ((horofunctionChangeBase_mem_horoboundary_iff b (α T) ξ).mpr hξ)) ⟨1, zero_le_one⟩)) := by
  have hmem_ball : ∀ k, (rs k) ⟨1, zero_le_one⟩ ∈ closedBall b 2 := fun k ↦ by
    rw [mem_closedBall]
    have h2 : dist (α (ts k)) b = |ts k| := by
      simpa only [hα0, sub_zero] using isIsometricLine_iff.mp hα (ts k) 0
    linarith [dist_triangle ((rs k) ⟨1, zero_le_one⟩) (α (ts k)) b,
      (rs k).dist_apply_base ⟨1, zero_le_one⟩, abs_le.mpr (hts_mem k)]
  refine (isCompact_closedBall b 2).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmem_ball) fun p _ hp ↦ ?_
  obtain ⟨ψ, hψ_strict, hψ_lim⟩ := MapClusterPt.tendsto_subseq hp
  have hα_lim : Tendsto (fun k ↦ α (ts (ψ k))) atTop (𝓝 (α T)) :=
    ((isIsometricLine_iff_isometry.mp hα).continuous.tendsto T).comp
      (hts_lim.comp hψ_strict.tendsto_atTop)
  let ℓs : ℕ → ℝ → X := fun k ↦ (rs (ψ k)).line
  have hℓs_iso : ∀ k, IsIsometricLine (ℓs k) := fun k ↦ (rs (ψ k)).isIsometricLine_line
  have hℓs0 : Tendsto (fun k ↦ ℓs k 0) atTop (𝓝 (α T)) := by
    simpa only [ℓs, GeodesicRay.line_zero] using hα_lim
  have hℓs1 : Tendsto (fun k ↦ ℓs k 1) atTop (𝓝 p) := by
    simpa only [ℓs, GeodesicRay.line_one, Function.comp_def] using hψ_lim
  obtain ⟨hne, _⟩ := tendsto_isIsometricLine_of_tendsto_zero_one hℓs_iso hℓs0 hℓs1 0
  let β : GeodesicRay (α T) := GeodesicRay.ofPoint (α T) p hne.symm
  have hβ_dist : dist (α T) p = 1 := tendsto_nhds_unique (hα_lim.dist hψ_lim) <| by
    simpa only [Function.comp_apply, GeodesicRay.dist_base_apply] using
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hβ_one : β ⟨1, zero_le_one⟩ = p := by
    simpa only [show (⟨1, zero_le_one⟩ : Ici (0 : ℝ)) = ⟨dist (α T) p, dist_nonneg⟩ from
      Subtype.ext hβ_dist.symm] using GeodesicRay.ofPoint_apply_dist (α T) p hne.symm
  have hβ_lim : ∀ s : ℝ, Tendsto (fun k ↦ (rs (ψ k)).line s) atTop (𝓝 (β.line s)) := fun s ↦ by
    obtain ⟨_, hℓs_s⟩ := tendsto_isIsometricLine_of_tendsto_zero_one hℓs_iso hℓs0 hℓs1 s
    simpa only [β, GeodesicRay.ofPoint_line] using hℓs_s
  rw [← hβ_one, optimalRay_unique _ (hopt ψ hψ_strict β hβ_lim)]

private lemma tendsto_ofPoint_one_to_optimalRay_one {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) {α : ℝ → X} (hα : IsIsometricLine α) (hα0 : α 0 = b)
    {y : ℕ → X} (hy_lim : Tendsto (horofunctionEmb b ∘ y) atTop (𝓝 ξ))
    {ts : ℕ → ℝ} {T : ℝ} (hts_mem : ∀ k, ts k ∈ Icc (-1 : ℝ) 1)
    (hts_lim : Tendsto ts atTop (𝓝 T)) (hy_ne : ∀ k, y k ≠ α (ts k)) :
    Tendsto (fun k ↦ (GeodesicRay.ofPoint (α (ts k)) (y k) (hy_ne k)) ⟨1, zero_le_one⟩) atTop
      (𝓝 ((optimalRay (α T) (horofunctionChangeBase b (α T) ξ)
        ((horofunctionChangeBase_mem_horoboundary_iff b (α T) ξ).mpr hξ)) ⟨1, zero_le_one⟩)) := by
  have hdist_top := tendsto_dist_atTop_of_tendsto_horoboundary hy_lim hξ
  refine tendsto_ray_one_to_optimalRay_one hξ hα hα0 hts_mem hts_lim
    (fun k ↦ GeodesicRay.ofPoint (α (ts k)) (y k) (hy_ne k)) fun ψ hψ_strict β hβ_lim s ↦ ?_
  have hα_lim : Tendsto (fun k ↦ α (ts (ψ k))) atTop (𝓝 (α T)) :=
    ((isIsometricLine_iff_isometry.mp hα).continuous.tendsto T).comp
      (hts_lim.comp hψ_strict.tendsto_atTop)
  let ℓs : ℕ → ℝ → X := fun k ↦ (GeodesicRay.ofPoint (α (ts (ψ k))) (y (ψ k)) (hy_ne (ψ k))).line
  have hpt : Tendsto (fun k ↦ dist (β.line s) (y (ψ k)) - dist (α T) (y (ψ k))) atTop
      (𝓝 ((horofunctionChangeBase b (α T) ξ).1 (β.line s))) :=
    (((((continuous_eval_const (β.line s)).comp continuous_subtype_val).tendsto _).comp
      (hy_lim.comp hψ_strict.tendsto_atTop)).sub
      ((((continuous_eval_const (α T)).comp continuous_subtype_val).tendsto _).comp
        (hy_lim.comp hψ_strict.tendsto_atTop))).congr fun k ↦ by
      simp only [Function.comp_apply, horofunctionEmb_apply]; ring
  refine tendsto_nhds_unique hpt ?_
  have ha_lim : Tendsto (fun k ↦ dist (β.line s) (ℓs k s) + dist (α T) (α (ts (ψ k))))
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendsto_iff_dist_tendsto_zero.mp (hβ_lim s)).congr fun k ↦ dist_comm _ _).add
        ((tendsto_iff_dist_tendsto_zero.mp hα_lim).congr fun k ↦ dist_comm _ _)
  have hdiff_zero : Tendsto (fun k ↦ (dist (β.line s) (y (ψ k)) - dist (α T) (y (ψ k))) - (-s))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k ↦ dist (β.line s) (ℓs k s) + dist (α T) (α (ts (ψ k))))
      ?_ ha_lim
    filter_upwards [(hdist_top.comp hψ_strict.tendsto_atTop) (Ioi_mem_atTop (s + 1))] with k hk
    have hαb : dist b (α (ts (ψ k))) ≤ 1 := by
      have h := isIsometricLine_iff.mp hα 0 (ts (ψ k))
      rw [hα0, zero_sub, abs_neg] at h; rw [h]; exact abs_le.mpr (hts_mem (ψ k))
    have hdy : s < dist (α (ts (ψ k))) (y (ψ k)) := by
      have hk' : s + 1 < dist b (y (ψ k)) := hk
      linarith [dist_triangle b (α (ts (ψ k))) (y (ψ k))]
    have hline_y : ℓs k (dist (α (ts (ψ k))) (y (ψ k))) = y (ψ k) := by
      dsimp only [ℓs]; rw [GeodesicRay.line_of_nonneg _ dist_nonneg]
      exact GeodesicRay.ofPoint_apply_dist _ _ _
    have hd_ell : dist (ℓs k s) (y (ψ k)) - dist (α (ts (ψ k))) (y (ψ k)) = -s := by
      have h1 : dist (ℓs k s) (y (ψ k)) = dist (α (ts (ψ k))) (y (ψ k)) - s := by
        nth_rw 1 [← hline_y]
        rw [isIsometricLine_iff.mp (GeodesicRay.isIsometricLine_line _) s _,
          abs_of_nonpos (sub_nonpos.mpr hdy.le)]; ring
      linarith
    rw [Real.norm_eq_abs, show dist (β.line s) (y (ψ k)) - dist (α T) (y (ψ k)) - -s =
      (dist (β.line s) (y (ψ k)) - dist (ℓs k s) (y (ψ k))) -
        (dist (α T) (y (ψ k)) - dist (α (ts (ψ k))) (y (ψ k))) by rw [← hd_ell]; ring]
    linarith [abs_sub (dist (β.line s) (y (ψ k)) - dist (ℓs k s) (y (ψ k)))
        (dist (α T) (y (ψ k)) - dist (α (ts (ψ k))) (y (ψ k))),
      abs_dist_sub_le (β.line s) (ℓs k s) (y (ψ k)),
      abs_dist_sub_le (α T) (α (ts (ψ k))) (y (ψ k))]
  simpa only [zero_add, sub_add_cancel] using hdiff_zero.add (tendsto_const_nhds (x := -s))

private lemma tendsto_optimalRay_one {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) {α : ℝ → X} (hα : IsIsometricLine α) (hα0 : α 0 = b)
    {ts : ℕ → ℝ} {T : ℝ} (hts_mem : ∀ k, ts k ∈ Icc (-1 : ℝ) 1)
    (hts_lim : Tendsto ts atTop (𝓝 T)) :
    Tendsto (fun k ↦ (optimalRay (α (ts k)) (horofunctionChangeBase b (α (ts k)) ξ)
        ((horofunctionChangeBase_mem_horoboundary_iff b (α (ts k)) ξ).mpr hξ)) ⟨1, zero_le_one⟩)
      atTop
      (𝓝 ((optimalRay (α T) (horofunctionChangeBase b (α T) ξ)
        ((horofunctionChangeBase_mem_horoboundary_iff b (α T) ξ).mpr hξ)) ⟨1, zero_le_one⟩)) := by
  let r : ∀ k, GeodesicRay (α (ts k)) := fun k ↦
    optimalRay (α (ts k)) (horofunctionChangeBase b (α (ts k)) ξ)
      ((horofunctionChangeBase_mem_horoboundary_iff b (α (ts k)) ξ).mpr hξ)
  refine tendsto_ray_one_to_optimalRay_one hξ hα hα0 hts_mem hts_lim r
    fun ψ hψ_strict β hβ_lim s ↦ ?_
  have hα_lim : Tendsto (fun k ↦ α (ts (ψ k))) atTop (𝓝 (α T)) :=
    ((isIsometricLine_iff_isometry.mp hα).continuous.tendsto T).comp
      (hts_lim.comp hψ_strict.tendsto_atTop)
  have hlim_ξ : Tendsto (fun k ↦ ξ.1 ((r (ψ k)).line s) - ξ.1 (α (ts (ψ k))))
      atTop (𝓝 (ξ.1 (β.line s) - ξ.1 (α T))) :=
    (ξ.1.continuous.tendsto (β.line s) |>.comp (hβ_lim s)).sub
      (ξ.1.continuous.tendsto (α T) |>.comp hα_lim)
  have hconst : ∀ k, ξ.1 ((r (ψ k)).line s) - ξ.1 (α (ts (ψ k))) = -s := fun k ↦
    isOptimalGeodesic_optimalRay
      ((horofunctionChangeBase_mem_horoboundary_iff b (α (ts (ψ k))) ξ).mpr hξ) s
  exact tendsto_nhds_unique hlim_ξ (by simpa only [hconst] using tendsto_const_nhds)

variable [HasC1DistAlongGeodesics X] [HasConstantDistVariation X]

private lemma hasDerivAt_horofunction_comp_of_zero {b : X} {γ : GeodesicRay b}
    {α : ℝ → X} (hα : IsIsometricLine α) (hα0 : α 0 = b)
    {ξ : HorofunctionCompactification b} (hξ : ξ ∈ horoFiber b γ) :
    HasDerivAt (fun t : ℝ ↦ ξ.1 (α t))
      (deriv (fun s : ℝ ↦ dist (α s) (γ ⟨1, zero_le_one⟩)) 0) 0 := by
  have hξb : ξ ∈ Horoboundary b := horoFiber_subset_horoboundary b γ hξ
  obtain ⟨y₀, hy₀_mem, hy₀_lim⟩ := mem_closure_iff_seq_limit.mp (denseRange_horofunctionEmb b ξ)
  choose x₀ hx₀ using hy₀_mem
  have hx₀_lim : Tendsto (horofunctionEmb b ∘ x₀) atTop (𝓝 ξ) := by
    simpa only [Function.comp_def, hx₀] using hy₀_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_dist_atTop_of_tendsto_horoboundary hx₀_lim hξb) (Ioi_mem_atTop (2 : ℝ)))
  let x : ℕ → X := fun n ↦ x₀ (n + N)
  have hx_lim : Tendsto (horofunctionEmb b ∘ x) atTop (𝓝 ξ) :=
    hx₀_lim.comp (tendsto_add_atTop_nat N)
  have hx_ne : ∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1, x n ≠ α t := fun n t ht heq ↦ by
    have hαt : dist b (α t) = |t| := by
      simpa only [hα0, zero_sub, abs_neg] using isIsometricLine_iff.mp hα 0 t
    have hgt : 2 < dist b (x n) := hN (n + N) (Nat.le_add_left N n)
    rw [heq, hαt] at hgt; linarith [abs_le.mpr ht]
  let fn : ℕ → ℝ → ℝ := fun n t ↦ (horofunctionEmb b (x n)).1 (α t)
  let gn : ℕ → ℝ → ℝ := fun n t ↦ deriv (fun s : ℝ ↦ dist (α s) (x n)) t
  let η : ∀ t : ℝ, GeodesicRay (α t) := fun t ↦ optimalRay (α t) (horofunctionChangeBase b (α t) ξ)
    ((horofunctionChangeBase_mem_horoboundary_iff b (α t) ξ).mpr hξb)
  let g : ℝ → ℝ := fun t ↦ deriv (fun s : ℝ ↦ dist (α s) ((η t) ⟨1, zero_le_one⟩)) t
  have hfn_deriv : ∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fn n) (gn n t) t := fun n t ht ↦ by
    simpa only [fn, horofunctionEmb_apply, sub_zero] using
      (HasC1DistAlongGeodesics.hasDerivAt_dist_of_ne hα (hx_ne n t ht)).sub_const (dist b (x n))
  have hunif : TendstoUniformlyOn gn g atTop (Icc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; by_contra hnot
    have hfreq : ∀ k : ℕ, ∃ n ≥ k, ∃ t ∈ Icc (-1 : ℝ) 1, ε ≤ dist (g t) (gn n t) := fun k ↦ by
      by_contra hall; push Not at hall
      exact hnot (Filter.eventually_atTop.mpr ⟨k, hall⟩)
    choose n_of hn_ge t_of ht_mem hdist_ge using hfreq
    let φ : ℕ → ℕ := Nat.rec (n_of 0) fun _ prev ↦ n_of (prev + 1)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hn_ge (φ k + 1))
    let tk : ℕ → ℝ := fun k ↦ Nat.casesOn k (t_of 0) fun j ↦ t_of (φ j + 1)
    have htk_mem : ∀ k, tk k ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
      cases k with | zero => exact ht_mem 0 | succ j => exact ht_mem (φ j + 1)
    have htk_ge : ∀ k, ε ≤ dist (g (tk k)) (gn (φ k) (tk k)) := fun k ↦ by
      cases k with | zero => exact hdist_ge 0 | succ j => exact hdist_ge (φ j + 1)
    obtain ⟨T, _, ψ, hψ_strict, htk_lim⟩ := isCompact_Icc.tendsto_subseq htk_mem
    let t' : ℕ → ℝ := fun k ↦ tk (ψ k)
    let y : ℕ → X := fun k ↦ x (φ (ψ k))
    have hy_ne : ∀ k, y k ≠ α (t' k) := fun k ↦ hx_ne (φ (ψ k)) (t' k) (htk_mem (ψ k))
    have h1 := tendsto_ofPoint_one_to_optimalRay_one hξb hα hα0
      (hx_lim.comp (hφ_strict.comp hψ_strict).tendsto_atTop) (fun k ↦ htk_mem (ψ k)) htk_lim hy_ne
    have h2 := tendsto_optimalRay_one hξb hα hα0 (fun k ↦ htk_mem (ψ k)) htk_lim
    have hcont := HasC1DistAlongGeodesics.continuousAt_deriv_dist_of_ne hα
      (η T).base_ne_apply_one.symm
    have hgn_lim : Tendsto (fun k ↦ gn (φ (ψ k)) (t' k)) atTop (𝓝 (g T)) :=
      (hcont.tendsto.comp (htk_lim.prodMk_nhds h1)).congr fun k ↦
        (HasConstantDistVariation.deriv_dist_eq_ofPoint_one hα (t' k) (hy_ne k)).symm
    have hg_lim : Tendsto (fun k ↦ g (t' k)) atTop (𝓝 (g T)) :=
      hcont.tendsto.comp (htk_lim.prodMk_nhds h2)
    have hdist_zero : Tendsto (fun k ↦ dist (g (t' k)) (gn (φ (ψ k)) (t' k))) atTop (𝓝 0) := by
      simpa only [dist_self] using hg_lim.dist hgn_lim
    obtain ⟨k, hk⟩ := (hdist_zero.eventually (Iio_mem_nhds hε)).exists
    exact not_lt.mpr (htk_ge (ψ k)) hk
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ ξ.1 (α t)) (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hunif.mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun n t ht ↦ hfn_deriv n t (Ioo_subset_Icc_self ht))
      (fun t _ ↦
        (((continuous_eval_const (α t)).comp continuous_subtype_val).tendsto _).comp hx_lim)
      ⟨by norm_num, by norm_num⟩
  have hη0_one : (η 0) ⟨1, zero_le_one⟩ = γ ⟨1, zero_le_one⟩ := by
    let γ₀ := GeodesicRay.ofLine γ.isIsometricLine_line (γ.line_zero.trans hα0.symm)
    have hline : γ₀.line = γ.line :=
      IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one γ₀.isIsometricLine_line
        γ.isIsometricLine_line (by rw [GeodesicRay.line_zero, hα0, γ.line_zero])
        (by rw [GeodesicRay.line_one, GeodesicRay.ofLine_apply, γ.line_one])
    have hη_eq : η 0 = γ₀ := (optimalRay_unique _ fun s ↦ by
      simp only [horofunctionChangeBase_apply, hα0, HorofunctionCompactification.val_apply_base,
        sub_zero, hline]
      exact isOptimalGeodesic_of_mem_horoFiber hξ s).symm
    rw [hη_eq, GeodesicRay.ofLine_apply, γ.line_one]
  simpa only [g, hη0_one] using hderiv0

/-- **First derivative of horofunctions along geodesics**: for any horofunction
$\xi \in \Pi_b^{-1}(\gamma)$ and any bi-infinite geodesic $\alpha$ passing through $\gamma(r_0)$ at
$0$, $t \mapsto \xi(\alpha(t))$ is differentiable at $0$ with derivative
$\left.\frac{d}{ds} d(\alpha(s), \gamma(r_0 + 1))\right|_{s=0}$. -/
theorem hasDerivAt_horofunction_comp_isIsometricLine {b : X} {γ : GeodesicRay b}
    {α : ℝ → X} (hα : IsIsometricLine α) {r₀ : ℝ} (hα0 : α 0 = γ.line r₀)
    {ξ : HorofunctionCompactification b} (hξ : ξ ∈ horoFiber b γ) :
    HasDerivAt (fun t : ℝ ↦ ξ.1 (α t))
      (deriv (fun s : ℝ ↦ dist (α s) (γ.line (r₀ + 1))) 0) 0 := by
  have hγ_opt := isOptimalGeodesic_of_mem_horoFiber hξ
  let b' : X := γ.line r₀
  let γ' : GeodesicRay b' := GeodesicRay.ofLine (isIsometricLine_shift γ.isIsometricLine_line r₀)
    (by simp [b'])
  let ξ' : HorofunctionCompactification b' := horofunctionChangeBase b b' ξ
  have hξ'b : ξ' ∈ Horoboundary b' :=
    (horofunctionChangeBase_mem_horoboundary_iff b b' ξ).mpr (horoFiber_subset_horoboundary b γ hξ)
  have hγ'_line : γ'.line = fun s : ℝ ↦ γ.line (r₀ + s) :=
    IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one γ'.isIsometricLine_line
      (isIsometricLine_shift γ.isIsometricLine_line r₀) (by simp [γ', b']) (by simp [γ'])
  have hγ'_opt : IsOptimalGeodesic b' ξ' γ' := fun s ↦ by
    simp only [ξ', horofunctionChangeBase_apply, hγ'_line, b', hγ_opt (r₀ + s), hγ_opt r₀]; ring
  have hξ'_fib : ξ' ∈ horoFiber b' γ' := by
    rw [mem_horoFiber_iff, horoVisualProj_of_mem_horoboundary hξ'b,
      ← optimalRay_unique hξ'b hγ'_opt]
  have hd := hasDerivAt_horofunction_comp_of_zero hα hα0 hξ'_fib
  have hγ'_one : γ' ⟨1, zero_le_one⟩ = γ.line (r₀ + 1) := rfl
  rw [hγ'_one] at hd
  simpa only [ξ', horofunctionChangeBase_apply, sub_add_cancel] using hd.add_const (ξ.1 b')

/-- Directional derivative of a boundary horofunction $\xi \in \partial_h X_b$ along any geodesic
ray $\gamma$ starting at any point $p \in X$, expressed via `dirDistVariation` and the unique
optimal ray for $\xi$ at $p$. -/
theorem hasDerivAt_horofunction_comp_line {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) (p : X) (γ : GeodesicRay p) :
    HasDerivAt (fun t : ℝ ↦ ξ.1 (γ.line t))
      (dirDistVariation p
        (optimalRay p (horofunctionChangeBase b p ξ)
          ((horofunctionChangeBase_mem_horoboundary_iff b p ξ).mpr hξ)) γ) 0 := by
  have hξp := (horofunctionChangeBase_mem_horoboundary_iff b p ξ).mpr hξ
  have hfib : horofunctionChangeBase b p ξ ∈ horoFiber p (optimalRay p _ hξp) := by
    rw [mem_horoFiber_iff, horoVisualProj_of_mem_horoboundary hξp]
  have hd := hasDerivAt_horofunction_comp_of_zero γ.isIsometricLine_line γ.line_zero hfib
  simpa only [horofunctionChangeBase_apply, sub_add_cancel, dirDistVariation_def] using
    hd.add_const (ξ.1 p)

/-- Derivative of a boundary horofunction $\xi \in \partial_h X_b$ along a bi-infinite geodesic
$\alpha$ at an arbitrary time $t \in \mathbb{R}$, determined solely by the optimal ray of $\xi$ at
$\alpha(t)$. -/
theorem hasDerivAt_horofunction_comp_isIsometricLine_at {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) {α : ℝ → X} (hα : IsIsometricLine α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ξ.1 (α s))
      (deriv (fun s : ℝ ↦ dist (α s)
        ((optimalRay (α t) (horofunctionChangeBase b (α t) ξ)
          ((horofunctionChangeBase_mem_horoboundary_iff b (α t) ξ).mpr hξ)) ⟨1, zero_le_one⟩)) t)
      t := by
  let ξt := horofunctionChangeBase b (α t) ξ
  have hξt := (horofunctionChangeBase_mem_horoboundary_iff b (α t) ξ).mpr hξ
  let ηt := optimalRay (α t) ξt hξt
  have hfib : ξt ∈ horoFiber (α t) ηt := by
    rw [mem_horoFiber_iff, horoVisualProj_of_mem_horoboundary hξt]
  have hd0 : HasDerivAt (fun u : ℝ ↦ ξt.1 (α (t + u)))
      (deriv (fun u : ℝ ↦ dist (α (t + u)) (ηt ⟨1, zero_le_one⟩)) 0) (t - t) := by
    simpa only [sub_self] using
      hasDerivAt_horofunction_comp_of_zero (isIsometricLine_shift hα t) (by simp) hfib
  have hd1 := hd0.comp (h := fun s : ℝ ↦ s - t) t ((hasDerivAt_id t).sub_const t)
  rw [mul_one, deriv_shift_zero (f := fun s ↦ dist (α s) (ηt ⟨1, zero_le_one⟩)) t] at hd1
  have hfn : (fun s : ℝ ↦ ξt.1 (α (t + (s - t))) + ξ.1 (α t)) = fun s : ℝ ↦ ξ.1 (α s) :=
    funext fun s ↦ by simp only [ξt, horofunctionChangeBase_apply, add_sub_cancel, sub_add_cancel]
  simpa only [Function.comp_def, hfn] using hd1.add_const (ξ.1 (α t))

/-- Any two horofunctions in the same visual fiber $\Pi_b^{-1}(\gamma)$ have the same directional
derivative at $0$ along any bi-infinite geodesic meeting $\gamma$. -/
theorem deriv_horofunction_comp_eq_of_mem_horoFiber {b : X} {γ : GeodesicRay b}
    {α : ℝ → X} (hα : IsIsometricLine α) {r₀ : ℝ} (hα0 : α 0 = γ.line r₀)
    {ξ₁ ξ₂ : HorofunctionCompactification b} (h₁ : ξ₁ ∈ horoFiber b γ) (h₂ : ξ₂ ∈ horoFiber b γ) :
    deriv (fun t : ℝ ↦ ξ₁.1 (α t)) 0 = deriv (fun t : ℝ ↦ ξ₂.1 (α t)) 0 :=
  ((hasDerivAt_horofunction_comp_isIsometricLine hα hα0 h₁).deriv).trans
    ((hasDerivAt_horofunction_comp_isIsometricLine hα hα0 h₂).deriv).symm

end FirstDerivative

/-! ### Equivalence of horofunction and all-visual compactifications -/

section AllVisualEquiv
variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsStraightSpace X]
  [HasC1DistAlongGeodesics X] [HasConstantDistVariation X]

/-- **Injectivity of the all-point visual projection**: if two horofunctions have the same visual
projection from every basepoint $p \in X$, then they are equal. -/
theorem injective_horofunctionToAllVisualHom [Nonempty X] (b : X) :
    Function.Injective (horofunctionToAllVisualHom b) := by
  rw [(horofunctionToAllVisualHom b).injective_iff_injective_remainderMap]
  rintro ⟨ξ₁, hξ₁⟩ ⟨ξ₂, hξ₂⟩ heq
  have hproj : ∀ p : X, horoVisualProj p (horofunctionChangeBase b p ξ₁) =
      horoVisualProj p (horofunctionChangeBase b p ξ₂) := fun p ↦
    congrArg (allVisualProjHom p ∘ Subtype.val) heq
  refine Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
  by_cases hxb : x = b
  · subst hxb; exact (HorofunctionCompactification.val_apply_base ξ₁).trans
      (HorofunctionCompactification.val_apply_base ξ₂).symm
  · let α : ℝ → X := IsStraightSpace.geodesicLine b x (Ne.symm hxb)
    have hα : IsIsometricLine α := IsStraightSpace.isIsometricLine_geodesicLine b x (Ne.symm hxb)
    have hdiff0 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ξ₁.1 (α s) - ξ₂.1 (α s)) 0 t := fun t ↦ by
      have h1 := hasDerivAt_horofunction_comp_isIsometricLine_at hξ₁ hα t
      have h2 := hasDerivAt_horofunction_comp_isIsometricLine_at hξ₂ hα t
      have hopt : optimalRay (α t) (horofunctionChangeBase b (α t) ξ₁)
          ((horofunctionChangeBase_mem_horoboundary_iff b (α t) ξ₁).mpr hξ₁) =
          optimalRay (α t) (horofunctionChangeBase b (α t) ξ₂)
            ((horofunctionChangeBase_mem_horoboundary_iff b (α t) ξ₂).mpr hξ₂) := by
        apply injective_visualBoundaryEmb (α t)
        rw [← horoVisualProj_of_mem_horoboundary, ← horoVisualProj_of_mem_horoboundary]
        exact hproj (α t)
      rw [hopt] at h1
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      exact hsub
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdiff0 t).differentiableAt)
      (fun t ↦ (hdiff0 t).deriv) (dist b x) 0
    have hα0 : α 0 = b := IsStraightSpace.geodesicLine_zero b x (Ne.symm hxb)
    have hαr : α (dist b x) = x := IsStraightSpace.geodesicLine_dist b x (Ne.symm hxb)
    rw [hα0, hαr, HorofunctionCompactification.val_apply_base ξ₁,
      HorofunctionCompactification.val_apply_base ξ₂, sub_self] at hconst
    exact sub_eq_zero.mp hconst

/-- **Equivalence of the horofunction compactification and the all-point visual compactification**:
on a proper straight metric space that is $C^1$ along geodesics and has constant distance
variation, `horofunctionToAllVisualHom b` is an isomorphism of Hausdorff compactifications. -/
noncomputable def horofunctionEquivAllVisual [Nonempty X] (b : X) :
    (horofunctionCompactification b).Equiv (allVisualCompactification X) :=
  (horofunctionToAllVisualHom b).toEquivOfInjective (injective_horofunctionToAllVisualHom b)

@[simp, grind =] theorem horofunctionEquivAllVisual_apply [Nonempty X] (b : X)
    (ξ : horofunctionCompactification b) :
    horofunctionEquivAllVisual b ξ = horofunctionToAllVisualHom b ξ := rfl

theorem allVisualProjHom_horofunctionEquivAllVisual [Nonempty X] (b p : X)
    (ξ : horofunctionCompactification b) :
    allVisualProjHom p (horofunctionEquivAllVisual b ξ) =
      horoVisualProj p (horofunctionChangeBase b p ξ) := rfl

/-- **Convergence characterization**: a filter in $X$ converges in `HorofunctionCompactification b`
if and only if it converges in `VisualCompactification p` for every basepoint $p \in X$. -/
theorem exists_tendsto_horofunctionEmb_iff_forall_exists_tendsto_visualEmb [Nonempty X]
    {ι : Type*} {l : Filter ι} {f : ι → X} (b : X) :
    (∃ ξ : HorofunctionCompactification b, Tendsto (horofunctionEmb b ∘ f) l (𝓝 ξ)) ↔
      ∀ p : X, ∃ q : VisualCompactification p, Tendsto (visualEmb p ∘ f) l (𝓝 q) := by
  let e := horofunctionEquivAllVisual b
  rw [← exists_tendsto_allVisualEmb_iff (l := l) (f := f)]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨e ξ, ((e.toHomeomorph.continuous.tendsto ξ).comp hξ).congr fun i ↦
      e.apply_emb (f i)⟩,
    fun ⟨z, hz⟩ ↦ ⟨e.symm z, ((e.symm.toHomeomorph.continuous.tendsto z).comp hz).congr fun i ↦
      e.symm.apply_emb (f i)⟩⟩

/-- **Boundary convergence characterization**: a nontrivial filter in $X$ converges to a boundary
horofunction in `Horoboundary b` if and only if it converges to a visual boundary point in
`VisualCompactification p` for every basepoint $p \in X$. -/
theorem exists_tendsto_horoboundary_iff_forall_exists_tendsto_visualBoundary [Nonempty X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → X} (b : X) :
    (∃ ξ ∈ Horoboundary b, Tendsto (horofunctionEmb b ∘ f) l (𝓝 ξ)) ↔
      ∀ p : X, ∃ γ : GeodesicRay p,
        Tendsto (visualEmb p ∘ f) l (𝓝 (visualBoundaryEmb p γ)) := by
  refine ⟨fun ⟨ξ, hξ, hlim⟩ p ↦ ?_, fun h ↦ ?_⟩
  · have hlim_p : Tendsto (horofunctionEmb p ∘ f) l (𝓝 (horofunctionChangeBase b p ξ)) :=
      (((horofunctionChangeBase b p).continuous.tendsto ξ).comp hlim).congr fun i ↦
        horofunctionChangeBase_horofunctionEmb b p (f i)
    have hξp := (horofunctionChangeBase_mem_horoboundary_iff b p ξ).mpr hξ
    exact ⟨optimalRay p _ hξp, tendsto_visualEmb_optimalRay_of_tendsto_horofunctionEmb hlim_p hξp⟩
  · obtain ⟨ξ, hlim⟩ := (exists_tendsto_horofunctionEmb_iff_forall_exists_tendsto_visualEmb b).mpr
      fun p ↦ let ⟨γ, hγ⟩ := h p; ⟨visualBoundaryEmb p γ, hγ⟩
    refine ⟨ξ, ?_, hlim⟩
    rintro ⟨x, rfl⟩
    obtain ⟨γ, hγ⟩ := h b
    have hvis_x : Tendsto (visualEmb b ∘ f) l (𝓝 (visualEmb b x)) := by
      have hcomp := ((continuous_horoVisualProj b).tendsto (horofunctionEmb b x)).comp hlim
      rw [horoVisualProj_horofunctionEmb] at hcomp
      exact hcomp.congr fun i ↦ horoVisualProj_horofunctionEmb b (f i)
    exact (range_visualBoundaryEmb_eq_compl_range_visualEmb b).subset ⟨γ, rfl⟩
      ⟨x, (tendsto_nhds_unique hγ hvis_x).symm⟩

end AllVisualEquiv

/-! ### Concrete `[Nontrivial]` witnesses and negative counterexamples -/

section InnerProductWitness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isIsometricLine_eq_add_smul {α : ℝ → E} (hα : IsIsometricLine α) (s : ℝ) :
    α s = α 0 + s • (α 1 - α 0) := by
  have hnorm : ‖α 1 - α 0‖ = 1 := by
    rw [← dist_eq_norm, isIsometricLine_iff.mp hα 1 0, sub_zero, abs_one]
  let ℓ : ℝ → E := fun t ↦ α 0 + t • (α 1 - α 0)
  have hℓ : IsIsometricLine ℓ := isIsometricLine_iff.mpr fun u v ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hnorm,
      mul_one]
  exact congrFun (IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one hα hℓ
    (by simp [ℓ]) (by simp [ℓ])) s

private lemma hasDerivAt_dist_isIsometricLine_innerProduct {α : ℝ → E} (hα : IsIsometricLine α)
    {t : ℝ} {p : E} (hp : p ≠ α t) :
    HasDerivAt (fun s : ℝ ↦ dist (α s) p) (⟪α t - p, α 1 - α 0⟫ / ‖α t - p‖) t := by
  set v : E := α 1 - α 0
  have hv : ‖v‖ = 1 := by
    rw [← dist_eq_norm, isIsometricLine_iff.mp hα 1 0, sub_zero, abs_one]
  have hsq : ∀ s : ℝ, ‖α s - p‖ ^ 2 =
      ‖α t - p‖ ^ 2 + 2 * (s - t) * ⟪α t - p, v⟫ + (s - t) ^ 2 := fun s ↦ by
    have hdiff : α s - p = (α t - p) + (s - t) • v := by
      rw [isIsometricLine_eq_add_smul hα s, isIsometricLine_eq_add_smul hα t]; module
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
      real_inner_smul_right]; ring
  have hd_sq : HasDerivAt (fun s : ℝ ↦ ‖α s - p‖ ^ 2) (2 * ⟪α t - p, v⟫) t := by
    have hid : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h1 : HasDerivAt (fun s : ℝ ↦ ‖α t - p‖ ^ 2 + 2 * (s - t) * ⟪α t - p, v⟫ + (s - t) ^ 2)
        (0 + 2 * 1 * ⟪α t - p, v⟫ + 2 * (t - t) ^ 1 * 1) t :=
      ((hasDerivAt_const t _).add ((hid.const_mul 2).mul_const _)).add (hid.pow 2)
    rw [show (0 : ℝ) + 2 * 1 * ⟪α t - p, v⟫ + 2 * (t - t) ^ 1 * 1 = 2 * ⟪α t - p, v⟫ by ring] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hsq)
  have hpos : 0 < ‖α t - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have hd_sqrt := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp t hd_sq
  have hfn : (fun s : ℝ ↦ √(‖α s - p‖ ^ 2)) = fun s : ℝ ↦ dist (α s) p :=
    funext fun s ↦ by rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  rw [Function.comp_def, hfn, Real.sqrt_sq (norm_nonneg _),
    show 1 / (2 * ‖α t - p‖) * (2 * ⟪α t - p, v⟫) = ⟪α t - p, v⟫ / ‖α t - p‖ by
      field_simp [hpos.ne']] at hd_sqrt
  exact hd_sqrt

omit [InnerProductSpace ℝ E] in
private lemma ray_apply_ne_base {x : E} (η : GeodesicRay x) {s : ℝ} (hs : 0 < s) :
    η ⟨s, hs.le⟩ ≠ x := fun h ↦ by
  have hd := η.dist_apply_base ⟨s, hs.le⟩; rw [h, dist_self] at hd; linarith

/-- Every real inner product space is $C^1$ along geodesics. -/
instance instHasC1DistAlongGeodesicsInnerProduct : HasC1DistAlongGeodesics E where
  differentiableAt_dist_of_ne {_} hα {_ _} hp :=
    (hasDerivAt_dist_isIsometricLine_innerProduct hα hp).differentiableAt
  continuousOn_deriv_dist {α} hα := by
    have hsub : Continuous (fun q : ℝ × E ↦ α q.1 - q.2) :=
      ((isIsometricLine_iff_isometry.mp hα).continuous.comp continuous_fst).sub continuous_snd
    exact (((hsub.inner continuous_const).continuousOn).div hsub.norm.continuousOn
      fun q hq ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hq))).congr fun q hq ↦
        (hasDerivAt_dist_isIsometricLine_innerProduct hα hq).deriv

/-- Every real inner product space has constant distance variation. -/
instance instHasConstantDistVariationInnerProduct : HasConstantDistVariation E where
  differentiableAt_dist_ray_iff {_ _} hα hα0 η {_} hs :=
    ⟨fun _ ↦ (hasDerivAt_dist_isIsometricLine_innerProduct hα
        (by rw [hα0]; exact η.base_ne_apply_one.symm)).differentiableAt,
      fun _ ↦ (hasDerivAt_dist_isIsometricLine_innerProduct hα
        (by rw [hα0]; exact ray_apply_ne_base η hs)).differentiableAt⟩
  deriv_dist_ray_eq {x α} hα hα0 η {s} hs := by
    rw [(hasDerivAt_dist_isIsometricLine_innerProduct hα
        (by rw [hα0]; exact ray_apply_ne_base η hs)).deriv,
      (hasDerivAt_dist_isIsometricLine_innerProduct hα
        (by rw [hα0]; exact η.base_ne_apply_one.symm)).deriv]
    have hηs : η ⟨s, hs.le⟩ = x + s • (η.line 1 - x) := by
      change η.1 ⟨s, hs.le⟩ = _
      rw [← η.line_of_nonneg hs.le, isIsometricLine_eq_add_smul η.isIsometricLine_line s,
        η.line_zero]
    have hη1 : η ⟨1, zero_le_one⟩ = x + (1 : ℝ) • (η.line 1 - x) := by
      rw [one_smul, add_sub_cancel, η.line_one]
    have hw : ‖η.line 1 - x‖ = 1 := by
      rw [← dist_eq_norm, η.line_one, η.dist_apply_base ⟨1, zero_le_one⟩]
    rw [hα0, hηs, hη1, show x - (x + s • (η.line 1 - x)) = (-s) • (η.line 1 - x) by module,
      show x - (x + (1 : ℝ) • (η.line 1 - x)) = (-1 : ℝ) • (η.line 1 - x) by module,
      real_inner_smul_left, real_inner_smul_left, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_neg, abs_of_pos hs, abs_one, hw, mul_one, mul_one]
    field_simp [hs.ne']

/-- Explicit inner-product formula for `dirDistVariation` on a real inner product space:
`dirDistVariation p η γ = -⟪η.line 1 - p, γ.line 1 - p⟫`. -/
theorem dirDistVariation_innerProduct (p : E) (η γ : GeodesicRay p) :
    dirDistVariation p η γ = -⟪η.line 1 - p, γ.line 1 - p⟫ := by
  have hne : η ⟨1, zero_le_one⟩ ≠ γ.line 0 := by rw [γ.line_zero]; exact η.base_ne_apply_one.symm
  rw [dirDistVariation_def,
    (hasDerivAt_dist_isIsometricLine_innerProduct γ.isIsometricLine_line hne).deriv,
    γ.line_zero, ← η.line_one,
    show ‖p - η.line 1‖ = 1 by rw [← dist_eq_norm, η.line_one, η.dist_base_apply ⟨1, zero_le_one⟩],
    div_one, show p - η.line 1 = -(η.line 1 - p) by abel, inner_neg_left]

end InnerProductWitness

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` instantiation of the horofunction–all-visual equivalence on the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def horofunctionEquivAllVisualEuclideanTwo :
    (horofunctionCompactification (0 : EuclideanSpace ℝ (Fin 2))).Equiv
      (allVisualCompactification (EuclideanSpace ℝ (Fin 2))) :=
  horofunctionEquivAllVisual (0 : EuclideanSpace ℝ (Fin 2))

private lemma not_differentiableAt_max_one_at_one :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ max |s| 1) 1 := fun hd ↦ by
  have hright : HasDerivWithinAt (fun s : ℝ ↦ max |s| 1) 1 (Ici 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr
      (fun s (hs : 1 ≤ s) ↦ by rw [abs_of_nonneg (zero_le_one.trans hs), max_eq_left hs]; rfl)
      (by simp)
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ max |s| 1) 0 (Icc 0 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
      (fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ by rw [abs_of_nonneg hs.1, max_eq_right hs.2]) (by simp)
  have h1 := ((hd.hasDerivAt.hasDerivWithinAt (s := Ici 1)).derivWithin
    (uniqueDiffWithinAt_Ici (1 : ℝ))).symm.trans (hright.derivWithin (uniqueDiffWithinAt_Ici 1))
  have h0 := ((hd.hasDerivAt.hasDerivWithinAt (s := Icc 0 1)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))).symm.trans
    (hleft.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)))
  exact one_ne_zero (h1.symm.trans h0)

/-- Negative witness: `WithLp ⊤ (ℝ × ℝ)` is not $C^1$ along geodesics, since along
$\alpha(s) = (s, 0)$ the distance to $p = (0, 1) \ne \alpha(1)$ is $\max(|s|, 1)$, which is not
differentiable at $s = 1$. -/
theorem not_hasC1DistAlongGeodesics_linftyProd :
    ¬ HasC1DistAlongGeodesics (WithLp ⊤ (ℝ × ℝ)) := fun hc1 ↦ by
  let α : ℝ → WithLp ⊤ (ℝ × ℝ) := fun s ↦ WithLp.toLp ⊤ (s, (0 : ℝ))
  let p : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((0 : ℝ), 1)
  have hα : IsIsometricLine α := isIsometricLine_iff.mpr fun s t ↦ by
    rw [WithLp.prod_dist_eq_sup]; simp [α, Real.dist_eq]
  have hne : p ≠ α 1 := fun h ↦ by
    have h1 := congrArg (fun z : WithLp ⊤ (ℝ × ℝ) ↦ (WithLp.ofLp z).1) h; norm_num [p, α] at h1
  have hfn : (fun s : ℝ ↦ dist (α s) p) = fun s : ℝ ↦ max |s| 1 := funext fun s ↦ by
    rw [WithLp.prod_dist_eq_sup]; simp [α, p, Real.dist_eq]
  exact not_differentiableAt_max_one_at_one
    (hfn ▸ HasC1DistAlongGeodesics.differentiableAt_dist_of_ne hα hne)

/-- Negative witness: `WithLp ⊤ (ℝ × ℝ)` does not have constant distance variation, since along
$\alpha(u) = (0, u)$ and the bent unit-speed ray $\eta(s) = (s, \min(s, 1))$,
$u \mapsto d(\alpha(u), \eta(s))$ is differentiable at $0$ for $s = 2$ (locally constant $2$) but
not for $s = 1$ (where it equals $\max(1, |u - 1|)$). -/
theorem not_hasConstantDistVariation_linftyProd :
    ¬ HasConstantDistVariation (WithLp ⊤ (ℝ × ℝ)) := fun hcv ↦ by
  let o : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((0 : ℝ), (0 : ℝ))
  let α : ℝ → WithLp ⊤ (ℝ × ℝ) := fun u ↦ WithLp.toLp ⊤ ((0 : ℝ), u)
  have hα : IsIsometricLine α := isIsometricLine_iff.mpr fun s t ↦ by
    rw [WithLp.prod_dist_eq_sup]; simp [α, Real.dist_eq]
  let η : GeodesicRay o :=
    ⟨⟨fun t : Ici (0 : ℝ) ↦ WithLp.toLp ⊤ ((t : ℝ), min (t : ℝ) 1),
      (WithLp.prod_continuous_toLp ⊤ ℝ ℝ).comp
        (continuous_subtype_val.prodMk (continuous_subtype_val.min continuous_const))⟩,
      by apply WithLp.ofLp_injective ⊤; simp [o], fun s t ↦ by
        rw [WithLp.prod_dist_eq_sup]
        change max |(s : ℝ) - (t : ℝ)| |min (s : ℝ) 1 - min (t : ℝ) 1| = |(s : ℝ) - (t : ℝ)|
        refine max_eq_left ?_
        rcases le_total (s : ℝ) 1 with hs | hs <;> rcases le_total (t : ℝ) 1 with ht | ht
        · simp [min_eq_left hs, min_eq_left ht]
        · rw [min_eq_left hs, min_eq_right ht, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right hs, min_eq_left ht, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · simp [min_eq_right hs, min_eq_right ht]⟩
  have hd2 : DifferentiableAt ℝ (fun u : ℝ ↦ dist (α u) (η ⟨2, by norm_num⟩)) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with u hu
    rw [show dist (α u) (η ⟨2, by norm_num⟩) = max |(0 : ℝ) - 2| |u - min (2 : ℝ) 1| from
      WithLp.prod_dist_eq_sup _ _, show min (2 : ℝ) 1 = 1 by norm_num,
      show |(0 : ℝ) - 2| = 2 by norm_num]
    exact max_eq_left (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hd1 : DifferentiableAt ℝ (fun u : ℝ ↦ dist (α u) (η ⟨1, zero_le_one⟩)) (1 - 1) := by
    simpa only [sub_self] using
      (HasConstantDistVariation.differentiableAt_dist_ray_iff hα rfl η
        (by norm_num : (0 : ℝ) < 2)).mp hd2
  have hfn1 : (fun s : ℝ ↦ max |s| 1) = fun s : ℝ ↦ dist (α (1 - s)) (η ⟨1, zero_le_one⟩) :=
    funext fun s ↦ by
      rw [show dist (α (1 - s)) (η ⟨1, zero_le_one⟩) = max |(0 : ℝ) - 1| |(1 - s) - min (1 : ℝ) 1|
        from WithLp.prod_dist_eq_sup _ _,
        show |(0 : ℝ) - 1| = 1 by norm_num, min_self, sub_sub_cancel_left, abs_neg, max_comm]
  exact not_differentiableAt_max_one_at_one <|
    hfn1 ▸ hd1.comp (1 : ℝ) ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id)

end ConcreteWitnesses

end Metric
