module

public import PaperLib.Geometry.Metric.MorseStability
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.UniformSpace.Compact

/-!
# Logarithmic Metric Transforms, Coarse Ultrametricity, and Quasi-Geodesics

Given a pseudometric space $(X, d)$, its logarithmic metric transform $\mathrm{LogMetric}(X)$ is
the same underlying set and topology equipped with the concave-rescaled distance
$d_{\log}(x, y) = \log(1 + d(x, y))$. This construction turns arbitrary pseudometric spaces into
$(\log 2)$-coarsely ultrametric, and hence $(\log 2)$-Gromov hyperbolic, spaces while preserving
the topology, bounded sets, and total variation (arc length) of all continuous curves. At the same
time, $\mathrm{LogMetric}(X)$ is never geodesic when $X$ is a nontrivial metric space, and destroys
quasi-geodesic connectivity whenever $X$ is unbounded and geodesic.

## Main declarations

- `Metric.LogMetric`, `Metric.toLogMetric`, `Metric.ofLogMetric`, `Metric.toLogMetricHomeomorph`:
  type synonym for the logarithmic metric transform and its canonical homeomorphism with $X$.
- `Metric.instPseudoMetricSpaceLogMetric`, `Metric.instMetricSpaceLogMetric`: pseudometric and
  metric space structures on `Metric.LogMetric X` with distance $\log(1 + \mathrm{dist}(x, y))$ and
  definitionally compatible topology.
- `Metric.dist_toLogMetric`, `Metric.dist_ofLogMetric`, `Metric.edist_toLogMetric`,
  `Metric.closedBall_toLogMetric`, `Metric.closedBall_ofLogMetric`,
  `Metric.isBounded_logMetric_iff`, `Metric.isBounded_univ_logMetric_iff`: distance, extended
  distance, closed ball, and bornological boundedness API for `Metric.LogMetric`.
- `Metric.IsCoarselyUltrametricWith`, `Metric.IsCoarselyUltrametric`,
  `Metric.IsCoarselyUltrametricWith.isGromovHyperbolicWith`,
  `Metric.IsCoarselyUltrametric.toIsGromovHyperbolic`: $\delta$-coarse ultrametricity and its
  implication to Gromov $\delta$-hyperbolicity.
- `Metric.isCoarselyUltrametricWith_logMetric`, `Metric.isGromovHyperbolicWith_logMetric`,
  `Metric.instIsGromovHyperbolicLogMetric`: $(\log 2)$-coarse ultrametricity and $(\log 2)$-Gromov
  hyperbolicity of `Metric.LogMetric X`.
- `Metric.eVariationOn_toLogMetric_eq_of_continuousOn`, `Metric.not_isGeodesicSpace_logMetric`:
  invariance of total variation along continuous curves under `Metric.toLogMetric` and failure of
  geodesicity of `Metric.LogMetric X` whenever $X$ is a nontrivial metric space.
- `Metric.IsQuasiGeodesicWith`, `Metric.IsQuasiGeodesicSpace`,
  `Metric.exists_tame_quasiGeodesic_logMetric`, `Metric.not_isQuasiGeodesicWith_logMetric`,
  `Metric.not_isQuasiGeodesicSpace_logMetric`: $(L, C)$-quasi-geodesic spaces, polygonal
  taming of `Metric.IsQuasiGeodesic` curves in `Metric.LogMetric X` for geodesic $X$, and failure of
  quasi-geodesic connectivity when $X$ is unbounded.
-/

@[expose] public section

open Set Bornology
open scoped ENNReal NNReal Topology

namespace Metric

universe u

/-! ### Logarithmic Metric Transform -/

section LogMetricDefs

/-- Type synonym equipping a pseudometric space $X$ with the logarithmic metric
$d_{\log}(x, y) = \log(1 + \mathrm{dist}(x, y))$. -/
def LogMetric (X : Type u) : Type u := X

/-- The canonical bijection from $X$ to `Metric.LogMetric X`. -/
def toLogMetric {X : Type u} : X ≃ LogMetric X := Equiv.refl X

/-- The canonical bijection from `Metric.LogMetric X` to $X$. -/
def ofLogMetric {X : Type u} : LogMetric X ≃ X := Equiv.refl X

@[simp]
theorem toLogMetric_symm_eq {X : Type u} :
    (toLogMetric : X ≃ LogMetric X).symm = ofLogMetric :=
  rfl

@[simp]
theorem ofLogMetric_symm_eq {X : Type u} :
    (ofLogMetric : LogMetric X ≃ X).symm = toLogMetric :=
  rfl

@[simp]
theorem toLogMetric_ofLogMetric {X : Type u} (x : LogMetric X) :
    toLogMetric (ofLogMetric x) = x :=
  rfl

@[simp]
theorem ofLogMetric_toLogMetric {X : Type u} (x : X) :
    ofLogMetric (toLogMetric x) = x :=
  rfl

theorem toLogMetric_inj {X : Type u} {x y : X} :
    toLogMetric x = toLogMetric y ↔ x = y :=
  toLogMetric.injective.eq_iff

theorem ofLogMetric_inj {X : Type u} {x y : LogMetric X} :
    ofLogMetric x = ofLogMetric y ↔ x = y :=
  ofLogMetric.injective.eq_iff

/-- `Metric.LogMetric X` carries the topology induced from $X$ along `Metric.ofLogMetric`. -/
instance instTopologicalSpaceLogMetric {X : Type u} [TopologicalSpace X] :
    TopologicalSpace (LogMetric X) :=
  TopologicalSpace.induced ofLogMetric ‹TopologicalSpace X›

/-- The canonical homeomorphism between $X$ and `Metric.LogMetric X`. -/
def toLogMetricHomeomorph {X : Type u} [TopologicalSpace X] : X ≃ₜ LogMetric X where
  toEquiv := toLogMetric
  continuous_toFun := continuous_induced_rng.2 continuous_id
  continuous_invFun := continuous_induced_dom

@[simp]
theorem coe_toLogMetricHomeomorph {X : Type u} [TopologicalSpace X] :
    (toLogMetricHomeomorph : X → LogMetric X) = toLogMetric :=
  rfl

@[simp]
theorem coe_toLogMetricHomeomorph_symm {X : Type u} [TopologicalSpace X] :
    (toLogMetricHomeomorph.symm : LogMetric X → X) = ofLogMetric :=
  rfl

end LogMetricDefs

end Metric

end

public section

open Set Bornology
open scoped ENNReal NNReal Topology

namespace Metric

section LogMetricMetric

/-- Triangle inequality for $\log(1 + \cdot)$ on nonnegative reals. -/
lemma log_one_add_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a ≤ b + c) :
    Real.log (1 + a) ≤ Real.log (1 + b) + Real.log (1 + c) := by
  have hb1 : 0 < 1 + b := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hmul : 1 + a ≤ (1 + b) * (1 + c) := by
    nlinarith [mul_nonneg hb hc]
  calc
    Real.log (1 + a) ≤ Real.log ((1 + b) * (1 + c)) :=
      Real.log_le_log (by linarith) hmul
    _ = Real.log (1 + b) + Real.log (1 + c) :=
      Real.log_mul hb1.ne' hc1.ne'

/-- Open-set characterization for `Metric.LogMetric X` in terms of logarithmic balls. -/
lemma logMetric_isOpen_iff {X : Type*} [PseudoMetricSpace X] (s : Set (LogMetric X)) :
    IsOpen s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y : LogMetric X,
        Real.log (1 + dist (ofLogMetric x) (ofLogMetric y)) < ε → y ∈ s := by
  have hopen : IsOpen s ↔ IsOpen (ofLogMetric ⁻¹' s : Set X) := by
    change (∃ u : Set X, IsOpen u ∧ ofLogMetric ⁻¹' u = s) ↔ IsOpen (ofLogMetric ⁻¹' s : Set X)
    refine ⟨?_, fun hs ↦ ⟨(ofLogMetric ⁻¹' s : Set X), hs, rfl⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact hu
  rw [hopen, Metric.isOpen_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨δ, hδ, hsub⟩ := h (ofLogMetric x) hx
    refine ⟨Real.log (1 + δ), Real.log_pos (by linarith), fun y hy ↦ ?_⟩
    have hpos : 0 < 1 + dist (ofLogMetric x) (ofLogMetric y) := by positivity
    have hlt := (Real.log_lt_iff_lt_exp hpos).1 hy
    rw [Real.exp_log (by positivity)] at hlt
    have hyb : ofLogMetric y ∈ Metric.ball (ofLogMetric x) δ := by
      rw [Metric.mem_ball, dist_comm]; linarith
    exact hsub hyb
  · obtain ⟨ε, hε, hsub⟩ := h (toLogMetric x) hx
    refine ⟨Real.exp ε - 1, sub_pos.2 (Real.one_lt_exp_iff.2 hε), fun y hy ↦ ?_⟩
    have hdy :
        dist (ofLogMetric (toLogMetric x)) (ofLogMetric (toLogMetric y)) < Real.exp ε - 1 := by
      simpa [Metric.mem_ball, dist_comm] using hy
    have hpos : 0 < 1 + dist (ofLogMetric (toLogMetric x)) (ofLogMetric (toLogMetric y)) := by
      positivity
    exact hsub (toLogMetric y) ((Real.log_lt_iff_lt_exp hpos).2 (by linarith))

/-- The pseudometric space structure on `Metric.LogMetric X` with distance
$\log(1 + \mathrm{dist}(x, y))$ and topology definitionally equal to that of $X$. -/
noncomputable instance instPseudoMetricSpaceLogMetric {X : Type*} [PseudoMetricSpace X] :
    PseudoMetricSpace (LogMetric X) :=
  PseudoMetricSpace.ofDistTopology
    (fun x y ↦ Real.log (1 + dist (ofLogMetric x) (ofLogMetric y)))
    (fun x ↦ by simp)
    (fun x y ↦ by simp [dist_comm])
    (fun x y z ↦ log_one_add_triangle dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _))
    logMetric_isOpen_iff

/-- The metric space structure on `Metric.LogMetric X` induced by a metric space $X$. -/
noncomputable instance instMetricSpaceLogMetric {X : Type*} [MetricSpace X] :
    MetricSpace (LogMetric X) :=
  MetricSpace.ofDistTopology
    (fun x y ↦ Real.log (1 + dist (ofLogMetric x) (ofLogMetric y)))
    (fun x ↦ by simp)
    (fun x y ↦ by simp [dist_comm])
    (fun x y z ↦ log_one_add_triangle dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _))
    logMetric_isOpen_iff
    (fun x y h ↦ by
      have hpos : 0 < 1 + dist (ofLogMetric x) (ofLogMetric y) := by positivity
      have hexp : 1 + dist (ofLogMetric x) (ofLogMetric y) = 1 := by
        have := congrArg Real.exp h
        rwa [Real.exp_log hpos, Real.exp_zero] at this
      have hd : dist (ofLogMetric x) (ofLogMetric y) = 0 := by linarith
      exact ofLogMetric_inj.1 (eq_of_dist_eq_zero hd))

section API

variable {X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
theorem dist_toLogMetric (x y : X) :
    dist (toLogMetric x) (toLogMetric y) = Real.log (1 + dist x y) :=
  rfl

@[simp, grind =]
theorem dist_ofLogMetric (x y : LogMetric X) :
    dist (ofLogMetric x) (ofLogMetric y) = Real.exp (dist x y) - 1 := by
  have hd : dist x y = Real.log (1 + dist (ofLogMetric x) (ofLogMetric y)) := rfl
  rw [hd, Real.exp_log (by positivity), add_sub_cancel_left]

@[simp, grind =]
theorem edist_toLogMetric (x y : X) :
    edist (toLogMetric x) (toLogMetric y) = ENNReal.ofReal (Real.log (1 + dist x y)) := by
  rw [edist_dist, dist_toLogMetric]

@[simp, grind =]
theorem closedBall_toLogMetric {x : X} {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall (toLogMetric x) (Real.log (1 + r)) =
      toLogMetric '' Metric.closedBall x r := by
  ext y
  simp only [Metric.mem_closedBall, mem_image]
  constructor
  · intro hy
    refine ⟨ofLogMetric y, ?_, toLogMetric_ofLogMetric y⟩
    have hlog : Real.log (1 + dist (ofLogMetric y) x) ≤ Real.log (1 + r) := hy
    have hle := (Real.log_le_log_iff (by positivity) (by linarith)).1 hlog
    linarith
  · rintro ⟨z, hz, rfl⟩
    rw [dist_toLogMetric]
    exact Real.log_le_log (by positivity) (by linarith [dist_comm z x])

@[simp, grind =]
theorem closedBall_ofLogMetric {x : LogMetric X} {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall (ofLogMetric x) (Real.exp r - 1) = ofLogMetric '' Metric.closedBall x r := by
  have hexp_nonneg : 0 ≤ Real.exp r - 1 := sub_nonneg.2 (Real.one_le_exp hr)
  ext y
  simp only [Metric.mem_closedBall, mem_image]
  constructor
  · intro hy
    refine ⟨toLogMetric y, ?_, ofLogMetric_toLogMetric y⟩
    have hxeq : x = toLogMetric (ofLogMetric x) := (toLogMetric_ofLogMetric x).symm
    rw [hxeq, dist_toLogMetric]
    exact (Real.log_le_iff_le_exp (by positivity)).2 (by linarith [dist_comm y (ofLogMetric x)])
  · rintro ⟨z, hz, rfl⟩
    have hlog : Real.log (1 + dist (ofLogMetric z) (ofLogMetric x)) ≤ r := hz
    have hle := (Real.log_le_iff_le_exp (by positivity)).1 hlog
    linarith [hexp_nonneg]

@[simp, grind =]
theorem isBounded_logMetric_iff {s : Set X} :
    Bornology.IsBounded (toLogMetric '' s) ↔ Bornology.IsBounded s := by
  simp only [Metric.isBounded_iff, forall_mem_image, dist_toLogMetric]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.exp C - 1, fun x hx y hy ↦ ?_⟩
    have hle := (Real.log_le_iff_le_exp (by positivity)).1 (hC hx hy)
    linarith
  · rintro ⟨C, hC⟩
    refine ⟨Real.log (1 + max C 0), fun x hx y hy ↦ ?_⟩
    exact Real.log_le_log (by positivity) (by linarith [hC hx hy, le_max_left C 0])

variable (X) in
@[simp]
theorem isBounded_univ_logMetric_iff :
    Bornology.IsBounded (Set.univ : Set (LogMetric X)) ↔
      Bornology.IsBounded (Set.univ : Set X) := by
  have huniv : (toLogMetric '' (Set.univ : Set X)) = Set.univ :=
    Set.image_univ_of_surjective toLogMetric.surjective
  rw [← huniv, isBounded_logMetric_iff]

end API

end LogMetricMetric

/-! ### Coarse Ultrametricity and Gromov Hyperbolicity -/

section CoarseUltrametric

/-- A pseudometric space $X$ is $\delta$-coarsely ultrametric if $\delta \ge 0$ and
$\mathrm{dist}(x, y) \le \max(\mathrm{dist}(x, z), \mathrm{dist}(y, z)) + \delta$ for all
$x, y, z \in X$. -/
@[expose] def IsCoarselyUltrametricWith (δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ δ ∧ ∀ x y z : X, dist x y ≤ max (dist x z) (dist y z) + δ

/-- A pseudometric space $X$ is coarsely ultrametric if it is $\delta$-coarsely ultrametric for
some $\delta \in \mathbb{R}$. -/
class IsCoarselyUltrametric (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a coarse ultrametric defect $\delta \in \mathbb{R}$ for $X$. -/
  exists_isCoarselyUltrametricWith : ∃ δ : ℝ, IsCoarselyUltrametricWith δ X

/-- Equational unfolding of `Metric.IsCoarselyUltrametricWith`. -/
theorem isCoarselyUltrametricWith_def (δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsCoarselyUltrametricWith δ X =
      (0 ≤ δ ∧ ∀ x y z : X, dist x y ≤ max (dist x z) (dist y z) + δ) :=
  rfl

variable {δ δ' : ℝ} {X : Type*} [PseudoMetricSpace X]

theorem isCoarselyUltrametricWith_iff :
    IsCoarselyUltrametricWith δ X ↔
      0 ≤ δ ∧ ∀ x y z : X, dist x y ≤ max (dist x z) (dist y z) + δ :=
  Iff.rfl

variable (X) in
/-- A pseudometric space $X$ satisfies `Metric.IsCoarselyUltrametric` if and only if it satisfies
`Metric.IsCoarselyUltrametricWith δ X` for some $\delta \in \mathbb{R}$. -/
theorem isCoarselyUltrametric_iff :
    IsCoarselyUltrametric X ↔ ∃ δ : ℝ, IsCoarselyUltrametricWith δ X :=
  ⟨fun h ↦ h.exists_isCoarselyUltrametricWith, fun h ↦ ⟨h⟩⟩

/-- The coarse ultrametric defect $\delta$ is nonnegative. -/
theorem IsCoarselyUltrametricWith.nonneg (h : IsCoarselyUltrametricWith δ X) : 0 ≤ δ :=
  h.1

/-- Monotonicity of $\delta$-coarse ultrametricity in the constant $\delta$. -/
theorem IsCoarselyUltrametricWith.mono (hδ : δ ≤ δ') (h : IsCoarselyUltrametricWith δ X) :
    IsCoarselyUltrametricWith δ' X :=
  ⟨h.nonneg.trans hδ, fun x y z ↦ (h.2 x y z).trans (by linarith)⟩

/-- Every $\delta$-coarsely ultrametric pseudometric space is coarsely ultrametric. -/
theorem IsCoarselyUltrametricWith.isCoarselyUltrametric (h : IsCoarselyUltrametricWith δ X) :
    IsCoarselyUltrametric X :=
  ⟨⟨δ, h⟩⟩

/-- Every $\delta$-coarsely ultrametric pseudometric space is Gromov $\delta$-hyperbolic. -/
theorem IsCoarselyUltrametricWith.isGromovHyperbolicWith (h : IsCoarselyUltrametricWith δ X) :
    IsGromovHyperbolicWith δ X := by
  rw [isGromovHyperbolicWith_iff_four_point]
  refine ⟨h.nonneg, fun x y z w ↦ ?_⟩
  have h1 : dist x y ≤ dist x z + δ ∨ dist x y ≤ dist y z + δ := by
    simpa only [← sub_le_iff_le_add, le_max_iff] using sub_le_iff_le_add.2 (h.2 x y z)
  have h2 : dist z w ≤ dist y z + δ ∨ dist z w ≤ dist y w + δ := by
    simpa only [← sub_le_iff_le_add, le_max_iff, dist_comm z y, dist_comm w y] using
      sub_le_iff_le_add.2 (h.2 z w y)
  have h3 : dist x y ≤ dist x w + δ ∨ dist x y ≤ dist y w + δ := by
    simpa only [← sub_le_iff_le_add, le_max_iff] using sub_le_iff_le_add.2 (h.2 x y w)
  have h4 : dist z w ≤ dist x z + δ ∨ dist z w ≤ dist x w + δ := by
    simpa only [← sub_le_iff_le_add, le_max_iff, dist_comm z x, dist_comm w x] using
      sub_le_iff_le_add.2 (h.2 z w x)
  rw [← max_add_add_right, le_max_iff]
  by_contra! hlt
  rcases hlt with ⟨hlt₁, hlt₂⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith

/-- Every coarsely ultrametric pseudometric space is Gromov hyperbolic. -/
instance (priority := low) IsCoarselyUltrametric.toIsGromovHyperbolic
    [IsCoarselyUltrametric X] : IsGromovHyperbolic X := by
  rcases IsCoarselyUltrametric.exists_isCoarselyUltrametricWith (X := X) with ⟨δ, hδ⟩
  exact hδ.isGromovHyperbolicWith.isGromovHyperbolic

variable (X) in
/-- For every pseudometric space $X$, `Metric.LogMetric X` is $(\log 2)$-coarsely
ultrametric. -/
theorem isCoarselyUltrametricWith_logMetric :
    IsCoarselyUltrametricWith (Real.log 2) (LogMetric X) := by
  refine ⟨Real.log_nonneg one_le_two, fun x y z ↦ ?_⟩
  let a := dist (ofLogMetric x) (ofLogMetric y)
  let b := dist (ofLogMetric x) (ofLogMetric z)
  let c := dist (ofLogMetric y) (ofLogMetric z)
  have habc : a ≤ b + c := dist_triangle_right _ _ _
  have hmul : 1 + a ≤ 2 * (1 + max b c) := by
    have : a ≤ 2 * max b c := by linarith [le_max_left b c, le_max_right b c]
    linarith [le_max_left b c]
  have hlog_max : Real.log (1 + max b c) ≤ max (Real.log (1 + b)) (Real.log (1 + c)) := by
    rcases le_total b c with hbc | hbc
    · rw [max_eq_right hbc]
      exact le_max_right _ _
    · rw [max_eq_left hbc]
      exact le_max_left _ _
  have hd_xy : dist x y = Real.log (1 + a) := by
    rw [← toLogMetric_ofLogMetric x, ← toLogMetric_ofLogMetric y, dist_toLogMetric]
  have hd_xz : dist x z = Real.log (1 + b) := by
    rw [← toLogMetric_ofLogMetric x, ← toLogMetric_ofLogMetric z, dist_toLogMetric]
  have hd_yz : dist y z = Real.log (1 + c) := by
    rw [← toLogMetric_ofLogMetric y, ← toLogMetric_ofLogMetric z, dist_toLogMetric]
  calc
    dist x y = Real.log (1 + a) := hd_xy
    _ ≤ Real.log (2 * (1 + max b c)) := Real.log_le_log (by positivity) hmul
    _ = Real.log 2 + Real.log (1 + max b c) :=
      Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (dist x z) (dist y z) + Real.log 2 := by
      rw [hd_xz, hd_yz]
      linarith

variable (X) in
/-- For every pseudometric space $X$, `Metric.LogMetric X` is $(\log 2)$-Gromov hyperbolic. -/
theorem isGromovHyperbolicWith_logMetric :
    IsGromovHyperbolicWith (Real.log 2) (LogMetric X) :=
  (isCoarselyUltrametricWith_logMetric X).isGromovHyperbolicWith

/-- Every logarithmic metric space `Metric.LogMetric X` is Gromov hyperbolic. -/
instance instIsGromovHyperbolicLogMetric :
    IsGromovHyperbolic (LogMetric X) :=
  (isGromovHyperbolicWith_logMetric X).isGromovHyperbolic

end CoarseUltrametric

/-! ### Arc-Length Invariance and Non-Geodesicity -/

section ArcLength

private lemma mul_le_log_one_add {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 ≤ x) (hxδ : x ≤ α⁻¹ - 1) :
    α * x ≤ Real.log (1 + x) := by
  have hx1 : 0 < 1 + x := by linarith
  have hαx1 : α * (1 + x) ≤ 1 := by
    calc
      α * (1 + x) ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hα0.le
      _ = 1 := mul_inv_cancel₀ hα0.ne'
  have hprod : 1 ≤ (1 - α * x) * (1 + x) := by
    have : 0 ≤ x * (1 - α * (1 + x)) := mul_nonneg hx0 (by linarith)
    linarith
  have hexp_neg : 1 - α * x ≤ Real.exp (-(α * x)) := by
    linarith [Real.add_one_le_exp (-(α * x))]
  have hexp1 : 1 ≤ Real.exp (-(α * x)) * (1 + x) :=
    hprod.trans (mul_le_mul_of_nonneg_right hexp_neg hx1.le)
  have hexp : Real.exp (α * x) ≤ 1 + x := by
    calc
      Real.exp (α * x) = Real.exp (α * x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (α * x) * (Real.exp (-(α * x)) * (1 + x)) :=
        mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
      _ = (Real.exp (α * x) * Real.exp (-(α * x))) * (1 + x) := by ring
      _ = 1 + x := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  calc
    α * x = Real.log (Real.exp (α * x)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 + x) := Real.log_le_log (Real.exp_pos _) hexp

private lemma eVariationOn_toLogMetric_le {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ → X) (s : Set ℝ) :
    eVariationOn (toLogMetric ∘ γ) s ≤ eVariationOn γ s := by
  refine iSup_le fun ⟨n, u, hu, us⟩ ↦ ?_
  refine le_trans ?_ (eVariationOn.sum_le (n := n) hu us)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Function.comp_apply, edist_dist, dist_toLogMetric]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < 1 + dist (γ (u (i + 1))) (γ (u i)) := by positivity
  linarith [Real.log_le_sub_one_of_pos hpos]

private lemma ofReal_mul_eVariationOn_le_toLogMetric {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ} (hab : a < b) {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc a b))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal α * eVariationOn γ (Set.Icc a b) ≤
      eVariationOn (toLogMetric ∘ γ) (Set.Icc a b) := by
  have hδ : 0 < α⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hα0).2 hα1)
  have hunif : UniformContinuousOn γ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuousOn_iff.1 hunif (α⁻¹ - 1) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < M := by positivity
  have hstep : (b - a) / M < η := by
    rw [div_lt_iff₀ hMpos]
    have hlt : b - a < (N : ℝ) * η := (div_lt_iff₀ hη).1 hN
    have hMcast : (N : ℝ) ≤ M := by simp [M]
    nlinarith
  let grid : ℕ → ℝ := fun k ↦ a + (k : ℝ) / (M : ℝ) * (b - a)
  have hgrid_mono : Monotone grid := fun i j hij ↦ by
    dsimp [grid]
    gcongr
  have hgrid0 : grid 0 = a := by simp [grid]
  have hgridM : grid M = b := by
    dsimp [grid]
    rw [div_self hMpos.ne', one_mul, add_sub_cancel]
  have hsub_bound : ∀ k < M,
      ENNReal.ofReal α * eVariationOn γ (Set.Icc (grid k) (grid (k + 1))) ≤
        eVariationOn (toLogMetric ∘ γ) (Set.Icc (grid k) (grid (k + 1))) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ M := by exact_mod_cast hk.le
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hk
    have hgk_nonneg : 0 ≤ (k : ℝ) / (M : ℝ) * (b - a) := by positivity
    have hgk1_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) * (b - a) := by positivity
    have hgk_mem : grid k ∈ Set.Icc a b := ⟨by dsimp [grid]; linarith, by
      dsimp [grid]
      have : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).2 hk_le
      nlinarith⟩
    have hgk1_mem : grid (k + 1) ∈ Set.Icc a b := ⟨by dsimp [grid]; linarith, by
      dsimp [grid]
      have : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).2 hk1_le
      nlinarith⟩
    have hdiff : grid (k + 1) - grid k < η := by
      have heq : grid (k + 1) - grid k = (b - a) / M := by
        dsimp [grid]
        push_cast
        ring
      rw [heq]
      exact hstep
    rw [eVariationOn, ENNReal.mul_iSup]
    refine iSup_le fun ⟨m, u, hu, us⟩ ↦ ?_
    refine le_trans ?_ (eVariationOn.sum_le (n := m) hu us)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui1 : u (i + 1) ∈ Set.Icc a b :=
      ⟨hgk_mem.1.trans (us (i + 1)).1, (us (i + 1)).2.trans hgk1_mem.2⟩
    have hui : u i ∈ Set.Icc a b :=
      ⟨hgk_mem.1.trans (us i).1, (us i).2.trans hgk1_mem.2⟩
    have hdu : dist (u (i + 1)) (u i) < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hu (Nat.le_succ i)))]
      linarith [(us (i + 1)).2, (us i).1]
    have hdγ : dist (γ (u (i + 1))) (γ (u i)) ≤ α⁻¹ - 1 :=
      (hη_dist _ hui1 _ hui hdu).le
    simp only [Function.comp_apply, edist_dist, dist_toLogMetric]
    rw [← ENNReal.ofReal_mul hα0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_log_one_add hα0 hα1 dist_nonneg hdγ)
  calc
    ENNReal.ofReal α * eVariationOn γ (Set.Icc a b)
      = ENNReal.ofReal α *
          ∑ k ∈ Finset.range M, eVariationOn γ (Set.Icc (grid k) (grid (k + 1))) := by
        rw [eVariationOn.sum' γ hgrid_mono, hgrid0, hgridM]
    _ = ∑ k ∈ Finset.range M,
          ENNReal.ofReal α * eVariationOn γ (Set.Icc (grid k) (grid (k + 1))) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range M,
          eVariationOn (toLogMetric ∘ γ) (Set.Icc (grid k) (grid (k + 1))) :=
        Finset.sum_le_sum fun k hk ↦ hsub_bound k (Finset.mem_range.1 hk)
    _ = eVariationOn (toLogMetric ∘ γ) (Set.Icc a b) := by
        rw [eVariationOn.sum' (toLogMetric ∘ γ) hgrid_mono, hgrid0, hgridM]

/-- Total variation (arc length) along any continuous curve is preserved by `Metric.toLogMetric`. -/
theorem eVariationOn_toLogMetric_eq_of_continuousOn {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc a b)) :
    eVariationOn (toLogMetric ∘ γ) (Set.Icc a b) = eVariationOn γ (Set.Icc a b) := by
  refine le_antisymm (eVariationOn_toLogMetric_le γ (Set.Icc a b)) ?_
  rcases hab.eq_or_lt with rfl | hlt
  · simp [eVariationOn.subsingleton]
  by_contra! hlt_var
  obtain ⟨r, hr_pos, hr_lt, hr_gt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt_var
  have hfin : eVariationOn (toLogMetric ∘ γ) (Set.Icc a b) ≠ ⊤ := ne_top_of_lt hr_lt
  set w : ℝ := (eVariationOn (toLogMetric ∘ γ) (Set.Icc a b)).toReal
  have hw_nonneg : 0 ≤ w := ENNReal.toReal_nonneg
  have hrpos : 0 < r := by
    by_contra! hr0
    have : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos hr0
    rw [this] at hr_lt
    exact not_lt_of_ge bot_le hr_lt
  have hwr : w < r := by
    rw [← ENNReal.ofReal_toReal hfin] at hr_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hrpos).1 hr_lt
  let α : ℝ := (w + r) / (2 * r)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by linarith)]
    linarith
  have hkey := ofReal_mul_eVariationOn_le_toLogMetric hlt hγ hα0 hα1
  have hstep1 : ENNReal.ofReal (α * r) ≤ ENNReal.ofReal α * eVariationOn γ (Set.Icc a b) := by
    rw [ENNReal.ofReal_mul hα0.le]
    exact mul_le_mul_of_nonneg_left hr_gt.le (by positivity)
  have hstep2 : eVariationOn (toLogMetric ∘ γ) (Set.Icc a b) < ENNReal.ofReal (α * r) := by
    rw [← ENNReal.ofReal_toReal hfin]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    dsimp [α, w]
    calc
      (eVariationOn (toLogMetric ∘ γ) (Set.Icc a b)).toReal <
          ((eVariationOn (toLogMetric ∘ γ) (Set.Icc a b)).toReal + r) / 2 := by linarith
      _ = (w + r) / (2 * r) * r := by
          dsimp [w]
          field_simp [hrpos.ne']
  exact (hstep2.trans_le (hstep1.trans hkey)).false

/-- If $X$ is a nontrivial metric space, then `Metric.LogMetric X` is not a geodesic space. -/
theorem not_isGeodesicSpace_logMetric (X : Type*) [MetricSpace X] [Nontrivial X] :
    ¬ TauCeti.IsGeodesicSpace (LogMetric X) := by
  intro hgeo
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨γ, hγ⟩ := hgeo.exists_isGeodesicSegment (toLogMetric x) (toLogMetric y)
  let γ₀ : ℝ → X := ofLogMetric ∘ γ
  have hγ₀ : ContinuousOn γ₀ (Set.Icc 0 1) :=
    toLogMetricHomeomorph.symm.continuous.comp_continuousOn hγ.continuousOn
  have heq_comp : toLogMetric ∘ γ₀ = γ := by
    ext t
    exact toLogMetric_ofLogMetric (γ t)
  have hvar_eq : eVariationOn γ (Set.Icc 0 1) = eVariationOn γ₀ (Set.Icc 0 1) := by
    rw [← heq_comp]
    exact eVariationOn_toLogMetric_eq_of_continuousOn zero_le_one hγ₀
  have hvar_ge : ENNReal.ofReal (dist x y) ≤ eVariationOn γ₀ (Set.Icc 0 1) := by
    have h0 : γ₀ 0 = x := by
      change ofLogMetric (γ 0) = x
      rw [hγ.source, ofLogMetric_toLogMetric]
    have h1 : γ₀ 1 = y := by
      change ofLogMetric (γ 1) = y
      rw [hγ.target, ofLogMetric_toLogMetric]
    rw [← h0, ← h1, ← edist_dist]
    exact eVariationOn.edist_le γ₀ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hle : ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (Real.log (1 + dist x y)) := by
    rw [← edist_toLogMetric, ← hγ.eVariationOn_eq, hvar_eq]
    exact hvar_ge
  have hdpos : 0 < dist x y := dist_pos.2 hxy
  have hlog_ge : dist x y ≤ Real.log (1 + dist x y) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by linarith))).1 hle
  have hlog_lt : Real.log (1 + dist x y) < dist x y := by
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + dist x y) (by linarith)]
  linarith

end ArcLength

/-! ### Quasi-Geodesics, Taming Lemma, and Non-Quasi-Geodesicity -/

section QuasiGeodesic

/-- A pseudometric space $X$ is $(L, C)$-quasi-geodesic if $1 \le L$, $0 \le C$, and every pair of
points $x, y \in X$ is joined by an $(L, C)$-quasi-geodesic (`Metric.IsQuasiGeodesic`) on $[0, T]$
for some $T \ge 0$. -/
@[expose] def IsQuasiGeodesicWith (L C : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  1 ≤ L ∧ 0 ≤ C ∧
    ∀ x y : X, ∃ (T : ℝ) (γ : ℝ → X),
      0 ≤ T ∧ IsQuasiGeodesic L C γ 0 T ∧ γ 0 = x ∧ γ T = y

/-- A pseudometric space $X$ is quasi-geodesic if it is $(L, C)$-quasi-geodesic for some
$L, C \in \mathbb{R}$. -/
class IsQuasiGeodesicSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of quasi-geodesic constants $L, C \in \mathbb{R}$ for $X$. -/
  exists_isQuasiGeodesicWith : ∃ L C : ℝ, IsQuasiGeodesicWith L C X

/-- Equational unfolding of `Metric.IsQuasiGeodesicWith`. -/
theorem isQuasiGeodesicWith_def (L C : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsQuasiGeodesicWith L C X =
      (1 ≤ L ∧ 0 ≤ C ∧
        ∀ x y : X, ∃ (T : ℝ) (γ : ℝ → X),
          0 ≤ T ∧ IsQuasiGeodesic L C γ 0 T ∧ γ 0 = x ∧ γ T = y) :=
  rfl

section QuasiGeodesicAPI

variable {X : Type*} [PseudoMetricSpace X] {L C : ℝ}

theorem isQuasiGeodesicWith_iff :
    IsQuasiGeodesicWith L C X ↔
      1 ≤ L ∧ 0 ≤ C ∧
        ∀ x y : X, ∃ (T : ℝ) (γ : ℝ → X),
          0 ≤ T ∧ IsQuasiGeodesic L C γ 0 T ∧ γ 0 = x ∧ γ T = y :=
  Iff.rfl

variable (X) in
/-- A pseudometric space $X$ satisfies `Metric.IsQuasiGeodesicSpace` if and only if it satisfies
`Metric.IsQuasiGeodesicWith L C X` for some $L, C \in \mathbb{R}$. -/
theorem isQuasiGeodesicSpace_iff :
    IsQuasiGeodesicSpace X ↔ ∃ L C : ℝ, IsQuasiGeodesicWith L C X :=
  ⟨fun h ↦ h.exists_isQuasiGeodesicWith, fun h ↦ ⟨h⟩⟩

/-- Every $(L, C)$-quasi-geodesic pseudometric space is quasi-geodesic. -/
theorem IsQuasiGeodesicWith.isQuasiGeodesicSpace (h : IsQuasiGeodesicWith L C X) :
    IsQuasiGeodesicSpace X :=
  ⟨⟨L, C, h⟩⟩

end QuasiGeodesicAPI

section Taming

private noncomputable def tameParam {X : Type*}
    (g : ℕ → ℝ → X) (s : ℕ → ℝ) (i : ℕ) (t : ℝ) : LogMetric X :=
  toLogMetric (g i (if s i = s (i + 1) then 0 else (t - s i) / (s (i + 1) - s i)))

private lemma tameParam_continuousOn {X : Type*} [PseudoMetricSpace X]
    {g : ℕ → ℝ → X} {s : ℕ → ℝ} {i : ℕ}
    (hg : TauCeti.IsGeodesicSegment (g i) (g i 0) (g i 1)) (hs : s i ≤ s (i + 1)) :
    ContinuousOn (tameParam g s i) (Set.Icc (s i) (s (i + 1))) := by
  by_cases heq : s i = s (i + 1)
  · have hconst : EqOn (tameParam g s i) (fun _ ↦ toLogMetric (g i 0))
        (Set.Icc (s i) (s (i + 1))) := fun t _ ↦ by
      simp [tameParam, heq]
    exact continuousOn_const.congr hconst
  · have hlt : s i < s (i + 1) := lt_of_le_of_ne hs heq
    let φ : ℝ → ℝ := fun t ↦ (t - s i) / (s (i + 1) - s i)
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_maps : MapsTo φ (Set.Icc (s i) (s (i + 1))) (Set.Icc 0 1) := by
      rintro t ⟨ht0, ht1⟩
      refine ⟨div_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hs), ?_⟩
      exact (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right ht1 _)
    have heq' : EqOn (tameParam g s i) (toLogMetric ∘ g i ∘ φ)
        (Set.Icc (s i) (s (i + 1))) := fun t _ ↦ by
      simp [tameParam, φ, heq]
    exact (toLogMetricHomeomorph.continuous.comp_continuousOn
      (hg.continuousOn.comp hφ_cont.continuousOn hφ_maps)).congr heq'

private lemma tameParam_left {X : Type*}
    (g : ℕ → ℝ → X) (s : ℕ → ℝ) (i : ℕ) :
    tameParam g s i (s i) = toLogMetric (g i 0) := by
  simp [tameParam]

private lemma tameParam_right {X : Type*}
    {g : ℕ → ℝ → X} {s : ℕ → ℝ} {i : ℕ} (hg01 : s i = s (i + 1) → g i 0 = g i 1) :
    tameParam g s i (s (i + 1)) = toLogMetric (g i 1) := by
  by_cases heq : s i = s (i + 1)
  · simp [tameParam, heq, hg01 heq]
  · simp [tameParam, heq, div_self (sub_ne_zero.2 (Ne.symm heq))]

private lemma tameParam_dist_left_le {X : Type*} [PseudoMetricSpace X]
    {g : ℕ → ℝ → X} {s : ℕ → ℝ} {i : ℕ}
    (hg : TauCeti.IsGeodesicSegment (g i) (g i 0) (g i 1)) (hs : s i ≤ s (i + 1))
    {t : ℝ} (ht : t ∈ Set.Icc (s i) (s (i + 1))) :
    dist (tameParam g s i t) (toLogMetric (g i 0)) ≤
      dist (toLogMetric (g i 0)) (toLogMetric (g i 1)) := by
  by_cases heq : s i = s (i + 1)
  · simp only [tameParam, heq, ↓reduceIte, dist_self, dist_toLogMetric]
    exact Real.log_nonneg (by linarith [dist_nonneg (x := g i 0) (y := g i 1)])
  · have hlt : s i < s (i + 1) := lt_of_le_of_ne hs heq
    let θ : ℝ := (t - s i) / (s (i + 1) - s i)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hs)
    have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right ht.2 _)
    have hdX : dist (g i θ) (g i 0) ≤ dist (g i 0) (g i 1) := by
      rw [dist_comm, hg.dist_source_apply ⟨hθ0, hθ1⟩]
      nlinarith [dist_nonneg (x := g i 0) (y := g i 1)]
    have heq' : tameParam g s i t = toLogMetric (g i θ) := by simp [tameParam, θ, heq]
    rw [heq', dist_toLogMetric, dist_toLogMetric]
    exact Real.log_le_log (by positivity) (by linarith)

private lemma tameParam_eVariationOn_eq {X : Type*} [PseudoMetricSpace X]
    {g : ℕ → ℝ → X} {s : ℕ → ℝ} {i : ℕ}
    (hg : TauCeti.IsGeodesicSegment (g i) (g i 0) (g i 1)) (hs : s i ≤ s (i + 1))
    (hg01 : s i = s (i + 1) → g i 0 = g i 1) :
    eVariationOn (tameParam g s i) (Set.Icc (s i) (s (i + 1))) =
      edist (g i 0) (g i 1) := by
  by_cases heq : s i = s (i + 1)
  · rw [heq, eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl),
      hg01 heq, edist_self]
  · have hlt : s i < s (i + 1) := lt_of_le_of_ne hs heq
    let φ : ℝ → ℝ := fun t ↦ (t - s i) / (s (i + 1) - s i)
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_mono : MonotoneOn φ (Set.Icc (s i) (s (i + 1))) := fun u _ v _ huv ↦
      div_le_div_of_nonneg_right (sub_le_sub_right huv _) (sub_nonneg.2 hs)
    have hφ_maps : MapsTo φ (Set.Icc (s i) (s (i + 1))) (Set.Icc 0 1) := by
      rintro t ⟨ht0, ht1⟩
      exact ⟨div_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hs),
        (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right ht1 _)⟩
    have hφ_img : φ '' Set.Icc (s i) (s (i + 1)) = Set.Icc 0 1 := by
      refine hφ_maps.image_subset.antisymm ?_
      have h0 : φ (s i) = 0 := by simp [φ]
      have h1 : φ (s (i + 1)) = 1 := by simp [φ, div_self (sub_ne_zero.2 (Ne.symm heq))]
      rw [← h0, ← h1]
      exact intermediate_value_Icc hs hφ_cont.continuousOn
    have heq' : EqOn (tameParam g s i) (toLogMetric ∘ (g i ∘ φ))
        (Set.Icc (s i) (s (i + 1))) := fun t _ ↦ by
      simp [tameParam, φ, heq]
    rw [eVariationOn.congr heq',
      eVariationOn_toLogMetric_eq_of_continuousOn hs
        (hg.continuousOn.comp hφ_cont.continuousOn hφ_maps),
      eVariationOn.comp_eq_of_monotoneOn (g i) φ hφ_mono, hφ_img, hg.eVariationOn_eq]

private lemma eVariationOn_piecewise_union {X : Type*} [PseudoMetricSpace X]
    {γ' : ℝ → X} {s : ℕ → ℝ} (hs : Monotone s) :
    ∀ m : ℕ, eVariationOn γ' (Set.Icc (s 0) (s m)) =
      ∑ i ∈ Finset.range m, eVariationOn γ' (Set.Icc (s i) (s (i + 1)))
  | 0 => by simp [eVariationOn.subsingleton]
  | m + 1 => by
    rw [Finset.sum_range_succ, ← eVariationOn_piecewise_union hs m]
    have h := eVariationOn.Icc_add_Icc γ' (s := Set.univ) (hs (Nat.zero_le m))
      (hs (Nat.le_succ m)) (mem_univ _)
    simpa only [univ_inter] using h.symm

private lemma continuousOn_piecewise_union {X : Type*} [TopologicalSpace X]
    {γ' : ℝ → X} {s : ℕ → ℝ} (hs : Monotone s) :
    ∀ m : ℕ, (∀ i < m, ContinuousOn γ' (Set.Icc (s i) (s (i + 1)))) →
      ContinuousOn γ' (Set.Icc (s 0) (s m))
  | 0, _ => by
    have : Set.Icc (s 0) (s 0) = {s 0} := Set.Icc_self (s 0)
    rw [this]
    exact continuousOn_singleton _ _
  | m + 1, h => by
    have h0m : s 0 ≤ s m := hs (Nat.zero_le m)
    have hmm1 : s m ≤ s (m + 1) := hs (Nat.le_succ m)
    have hunion : Set.Icc (s 0) (s (m + 1)) =
        Set.Icc (s 0) (s m) ∪ Set.Icc (s m) (s (m + 1)) :=
      (Set.Icc_union_Icc_eq_Icc h0m hmm1).symm
    rw [hunion]
    exact (continuousOn_piecewise_union hs m fun i hi ↦
      h i (Nat.lt_succ_of_lt hi)).union_of_isClosed (h m (Nat.lt_succ_self m))
      isClosed_Icc isClosed_Icc

/-- **Taming lemma for quasi-geodesics in `Metric.LogMetric X`:** every $(L, C)$-quasi-geodesic
$\gamma : [a, b] \to \mathrm{LogMetric}(X)$ into the logarithmic transform of a geodesic
pseudometric space $X$ can be replaced by a continuous, bounded-variation
$(L, 3(L + C))$-quasi-geodesic $\gamma'$ with the same endpoints, Hausdorff distance at most
$L + C$ from $\gamma$, and linear length control on every subinterval. -/
theorem exists_tame_quasiGeodesic_logMetric {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {L C a b : ℝ} {γ : ℝ → LogMetric X}
    (hγ : IsQuasiGeodesic L C γ a b) :
    ∃ γ' : ℝ → LogMetric X,
      ContinuousOn γ' (Set.Icc a b) ∧
      eVariationOn γ' (Set.Icc a b) < ⊤ ∧
      IsQuasiGeodesic L (3 * (L + C)) γ' a b ∧
      γ' a = γ a ∧
      γ' b = γ b ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        eVariationOn γ' (Set.Icc s t) ≤
          ENNReal.ofReal
            (L * (Real.exp (L + C) - 1) * dist (γ' s) (γ' t) +
              (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1))) ∧
      Metric.hausdorffEDist (γ '' Set.Icc a b) (γ' '' Set.Icc a b) ≤ ENNReal.ofReal (L + C) := by
  classical
  obtain ⟨hab, hL, hC, hγ_dist⟩ := hγ
  have hLC : 0 ≤ L + C := by linarith
  have hE : 0 ≤ Real.exp (L + C) - 1 := sub_nonneg.2 (Real.one_le_exp hLC)
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨γ, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · rw [Set.Icc_self]
      exact continuousOn_singleton _ _
    · rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl)]
      exact ENNReal.zero_lt_top
    · refine ⟨le_rfl, hL, by linarith, fun s hs t ht ↦ ?_⟩
      have hsa : s = a := le_antisymm hs.2 hs.1
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hsa hta
      simp only [sub_self, abs_zero, mul_zero, zero_sub, zero_add, dist_self]
      constructor <;> linarith
    · intro s hs t ht
      have hsa : s = a := le_antisymm hs.2 hs.1
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hsa hta
      rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl)]
      simp
    · rw [Metric.hausdorffEDist_self]
      simp
  let k₀ : ℤ := ⌊a⌋
  let k₁ : ℤ := ⌈b⌉
  have hk₀_le : (k₀ : ℝ) ≤ a := Int.floor_le a
  have hlt_k₁1 : (k₁ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  have hle_k₁ : b ≤ (k₁ : ℝ) := Int.le_ceil b
  have hk₀_lt_k₁ : k₀ < k₁ := by
    by_contra! hle
    have : (k₁ : ℝ) ≤ (k₀ : ℝ) := Int.cast_le.2 hle
    linarith
  let m : ℕ := (k₁ - k₀).toNat
  have hm_pos : 0 < m := by omega
  have hm_cast : (k₀ : ℝ) + (m : ℝ) = (k₁ : ℝ) := by
    exact_mod_cast (show k₀ + (m : ℤ) = k₁ by omega)
  let s : ℕ → ℝ := fun i ↦ max a (min b ((k₀ : ℝ) + (i : ℝ)))
  have hs_mono : Monotone s := fun i j hij ↦ by
    dsimp [s]
    have : (k₀ : ℝ) + (i : ℝ) ≤ (k₀ : ℝ) + (j : ℝ) := by gcongr
    exact max_le_max_left a (min_le_min_left b this)
  have hs_zero : s 0 = a := by
    dsimp [s]
    simp [min_eq_right (hk₀_le.trans hab), max_eq_left hk₀_le]
  have hs_m : s m = b := by
    dsimp [s]
    rw [hm_cast, min_eq_left hle_k₁, max_eq_right hab]
  have hs_mem : ∀ i : ℕ, s i ∈ Set.Icc a b := fun i ↦ by
    dsimp [s]
    refine ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  have hs_step : ∀ i : ℕ, s (i + 1) - s i ≤ 1 := fun i ↦ by
    dsimp [s]
    have hmin : min b ((k₀ : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤ min b ((k₀ : ℝ) + (i : ℝ)) + 1 := by
      rcases le_total b ((k₀ : ℝ) + (i : ℝ)) with hbi | hbi
      · rw [min_eq_left hbi]
        exact (min_le_left b _).trans (by linarith)
      · rw [min_eq_right hbi]
        have hstep1 : (k₀ : ℝ) + ((i + 1 : ℕ) : ℝ) = (k₀ : ℝ) + (i : ℝ) + 1 := by
          push_cast
          ring
        exact (min_le_right b _).trans hstep1.le
    have hmax1 : min b ((k₀ : ℝ) + (i : ℝ)) + 1 ≤
        max a (min b ((k₀ : ℝ) + (i : ℝ))) + 1 := by
      linarith [le_max_right a (min b ((k₀ : ℝ) + (i : ℝ)))]
    have hmax : max a (min b ((k₀ : ℝ) + ((i + 1 : ℕ) : ℝ))) ≤
        max a (min b ((k₀ : ℝ) + (i : ℝ))) + 1 := by
      refine max_le ?_ (hmin.trans hmax1)
      linarith [le_max_left a (min b ((k₀ : ℝ) + (i : ℝ)))]
    linarith
  have hs_formula : ∀ {i : ℕ}, 1 ≤ i → i ≤ m - 1 → s i = (k₀ : ℝ) + (i : ℝ) := by
    intro i hi1 him
    have hi_le : (i : ℝ) ≤ (m : ℝ) - 1 := by
      have : i + 1 ≤ m := by omega
      have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hlo : a < (k₀ : ℝ) + (i : ℝ) := by
      have hlt_a : a < (k₀ : ℝ) + 1 := Int.lt_floor_add_one a
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      linarith
    have hhi : (k₀ : ℝ) + (i : ℝ) < b := by linarith
    dsimp [s]
    rw [min_eq_right hhi.le, max_eq_right hlo.le]
  choose g_raw hg_raw0 using fun i : ℕ ↦
    TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (ofLogMetric (γ (s i)))
      (ofLogMetric (γ (s (i + 1))))
  let g : ℕ → ℝ → X := fun i ↦
    if s i = s (i + 1) then fun _ ↦ ofLogMetric (γ (s i)) else g_raw i
  have hg_raw : ∀ i : ℕ,
      TauCeti.IsGeodesicSegment (g i) (ofLogMetric (γ (s i))) (ofLogMetric (γ (s (i + 1)))) := by
    intro i
    dsimp [g]
    split_ifs with heq
    · rw [heq]
      exact TauCeti.isGeodesicSegment_const _
    · exact hg_raw0 i
  have hg : ∀ i : ℕ, TauCeti.IsGeodesicSegment (g i) (g i 0) (g i 1) := fun i ↦ by
    have h := hg_raw i
    rwa [h.source, h.target]
  have hg01 : ∀ i : ℕ, s i = s (i + 1) → g i 0 = g i 1 := fun i heq ↦ by
    simp [g, heq]
  let idxSet : ℝ → Finset ℕ := fun t ↦ (Finset.range m).filter (fun i ↦ s i ≤ t)
  have hidxSet_ne : ∀ {t : ℝ}, t ∈ Set.Icc a b → (idxSet t).Nonempty := fun {t} ht ↦
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm_pos, hs_zero ▸ ht.1⟩⟩
  let idx : ℝ → ℕ := fun t ↦ if ht : t ∈ Set.Icc a b then (idxSet t).max' (hidxSet_ne ht) else 0
  have hidx_lt : ∀ {t : ℝ}, t ∈ Set.Icc a b → idx t < m := fun {t} ht ↦ by
    have hmem : idx t ∈ idxSet t := by
      simp only [idx, ht, ↓reduceDIte]
      exact Finset.max'_mem (idxSet t) (hidxSet_ne ht)
    exact Finset.mem_range.1 (Finset.mem_filter.1 hmem).1
  have hidx_le : ∀ {t : ℝ}, t ∈ Set.Icc a b → s (idx t) ≤ t := fun {t} ht ↦ by
    have hmem : idx t ∈ idxSet t := by
      simp only [idx, ht, ↓reduceDIte]
      exact Finset.max'_mem (idxSet t) (hidxSet_ne ht)
    exact (Finset.mem_filter.1 hmem).2
  have hidx_right : ∀ {t : ℝ}, t ∈ Set.Icc a b → t ≤ s (idx t + 1) := fun {t} ht ↦ by
    by_cases htop : idx t + 1 = m
    · rw [htop, hs_m]
      exact ht.2
    · by_contra! hlt_t
      have hmem1 : idx t + 1 ∈ idxSet t :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hidx_lt ht; omega), hlt_t.le⟩
      have hle_max : idx t + 1 ≤ idx t := by
        have := Finset.le_max' (idxSet t) (idx t + 1) hmem1
        simpa only [idx, ht, ↓reduceDIte] using this
      omega
  let γ' : ℝ → LogMetric X := fun t ↦ tameParam g s (idx t) t
  have hγ'_node : ∀ {j : ℕ}, j ≤ m → γ' (s j) = γ (s j) := by
    intro j hj
    have hsj_mem : s j ∈ Set.Icc a b := hs_mem j
    let k : ℕ := idx (s j)
    have hi_le : s k ≤ s j := hidx_le hsj_mem
    have hj_le : s j ≤ s (k + 1) := hidx_right hsj_mem
    rcases hi_le.eq_or_lt with heq | hlt_i
    · have hleft := tameParam_left g s k
      dsimp [γ']
      change tameParam g s k (s j) = γ (s j)
      rw [← heq, hleft, (hg_raw k).source, toLogMetric_ofLogMetric]
    · have hij : k < j := by
        by_contra! hle
        exact hlt_i.not_ge (hs_mono hle)
      have hj_eq : s j = s (k + 1) :=
        hj_le.antisymm (hs_mono (Nat.succ_le_of_lt hij))
      have hright := tameParam_right (hg01 k)
      dsimp [γ']
      change tameParam g s k (s j) = γ (s j)
      rw [hj_eq, hright, (hg_raw k).target, toLogMetric_ofLogMetric]
  have hγ'_seg : ∀ {i : ℕ}, i < m → EqOn γ' (tameParam g s i) (Set.Icc (s i) (s (i + 1))) := by
    intro i hi t ht
    rcases ht.1.eq_or_lt with rfl | hlt1
    · rw [hγ'_node hi.le, tameParam_left, (hg_raw i).source, toLogMetric_ofLogMetric]
    · rcases ht.2.eq_or_lt with rfl | hlt2
      · rw [hγ'_node (Nat.succ_le_of_lt hi), tameParam_right (hg01 i), (hg_raw i).target,
          toLogMetric_ofLogMetric]
      · have ht_mem : t ∈ Set.Icc a b :=
          ⟨(hs_mem i).1.trans hlt1.le, hlt2.le.trans (hs_mem (i + 1)).2⟩
        have hidx_eq : idx t = i := by
          have hi_in : i ∈ idxSet t :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hlt1.le⟩
          have hge : i ≤ idx t := by
            have := Finset.le_max' (idxSet t) i hi_in
            simpa only [idx, ht_mem, ↓reduceDIte] using this
          have hle : idx t ≤ i := by
            by_contra! hgt
            have : s (i + 1) ≤ t := (hs_mono (Nat.succ_le_of_lt hgt)).trans (hidx_le ht_mem)
            linarith
          exact le_antisymm hle hge
        simp [γ', hidx_eq]
  have hγ'_cont : ContinuousOn γ' (Set.Icc a b) := by
    rw [← hs_zero, ← hs_m]
    exact continuousOn_piecewise_union hs_mono m fun i hi ↦
      (tameParam_continuousOn (hg i) (hs_mono (Nat.le_succ i))).congr (hγ'_seg hi)
  have hγ'_sub_var : ∀ {i : ℕ}, i < m →
      eVariationOn γ' (Set.Icc (s i) (s (i + 1))) ≤ ENNReal.ofReal (Real.exp (L + C) - 1) := by
    intro i hi
    rw [eVariationOn.congr (hγ'_seg hi),
      tameParam_eVariationOn_eq (hg i) (hs_mono (Nat.le_succ i)) (hg01 i),
      (hg_raw i).source, (hg_raw i).target, edist_dist, dist_ofLogMetric]
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
    have hd := (hγ_dist _ (hs_mem i) _ (hs_mem (i + 1))).2
    rw [abs_of_nonpos (sub_nonpos.2 (hs_mono (Nat.le_succ i))), neg_sub] at hd
    nlinarith [hs_step i]
  have hγ'_var_lt_top : eVariationOn γ' (Set.Icc a b) < ⊤ := by
    rw [← hs_zero, ← hs_m, eVariationOn_piecewise_union hs_mono m]
    calc
      ∑ i ∈ Finset.range m, eVariationOn γ' (Set.Icc (s i) (s (i + 1)))
        ≤ ∑ _i ∈ Finset.range m, ENNReal.ofReal (Real.exp (L + C) - 1) :=
          Finset.sum_le_sum fun i hi ↦ hγ'_sub_var (Finset.mem_range.1 hi)
      _ = m * ENNReal.ofReal (Real.exp (L + C) - 1) := by simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) ENNReal.ofReal_lt_top
  let snap : ℝ → ℝ := fun t ↦ s (idx t)
  have hsnap_mem : ∀ {t : ℝ}, t ∈ Set.Icc a b → snap t ∈ Set.Icc a b := fun {t} ht ↦
    hs_mem (idx t)
  have hsnap_diff : ∀ {t : ℝ}, t ∈ Set.Icc a b → 0 ≤ t - snap t ∧ t - snap t ≤ 1 := fun {t} ht ↦
    ⟨sub_nonneg.2 (hidx_le ht), by linarith [hidx_right ht, hs_step (idx t)]⟩
  have hγ'_snap : ∀ {t : ℝ}, t ∈ Set.Icc a b → γ' (snap t) = γ (snap t) := fun {t} ht ↦
    hγ'_node (hidx_lt ht).le
  have hdist_snap : ∀ {t : ℝ}, t ∈ Set.Icc a b → dist (γ' t) (γ (snap t)) ≤ L + C := by
    intro t ht
    have hi := hidx_lt ht
    have ht_seg : t ∈ Set.Icc (s (idx t)) (s (idx t + 1)) := ⟨hidx_le ht, hidx_right ht⟩
    have h1 : dist (γ' t) (γ (snap t)) ≤ dist (γ (s (idx t))) (γ (s (idx t + 1))) := by
      have h := tameParam_dist_left_le (hg (idx t)) (hs_mono (Nat.le_succ _)) ht_seg
      rwa [← hγ'_seg hi ht_seg, (hg_raw (idx t)).source, (hg_raw (idx t)).target,
        toLogMetric_ofLogMetric, toLogMetric_ofLogMetric] at h
    have h2 : dist (γ (s (idx t))) (γ (s (idx t + 1))) ≤ L + C := by
      have hd := (hγ_dist _ (hs_mem (idx t)) _ (hs_mem (idx t + 1))).2
      rw [abs_of_nonpos (sub_nonpos.2 (hs_mono (Nat.le_succ _))), neg_sub] at hd
      nlinarith [hs_step (idx t)]
    exact h1.trans h2
  have hsnap_abs : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      |snap u - snap v| ≤ |u - v| + 1 ∧ |u - v| ≤ |snap u - snap v| + 1 := by
    intro u v hu hv
    obtain ⟨hu0, hu1⟩ := hsnap_diff hu
    obtain ⟨hv0, hv1⟩ := hsnap_diff hv
    have herr : |(snap u - snap v) - (u - v)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · calc
        |snap u - snap v| = |(u - v) + ((snap u - snap v) - (u - v))| := by ring_nf
        _ ≤ |u - v| + |(snap u - snap v) - (u - v)| := abs_add_le _ _
        _ ≤ |u - v| + 1 := by linarith
    · calc
        |u - v| = |(snap u - snap v) - ((snap u - snap v) - (u - v))| := by ring_nf
        _ ≤ |snap u - snap v| + |(snap u - snap v) - (u - v)| := abs_sub _ _
        _ ≤ |snap u - snap v| + 1 := by linarith
  have hγ'_qg : IsQuasiGeodesic L (3 * (L + C)) γ' a b := by
    refine ⟨hab, hL, by linarith, fun u hu v hv ↦ ?_⟩
    obtain ⟨hsu, hsu'⟩ := hsnap_abs hu hv
    obtain ⟨hlo_γ, hhi_γ⟩ := hγ_dist (snap u) (hsnap_mem hu) (snap v) (hsnap_mem hv)
    have hdu := hdist_snap hu
    have hdv := hdist_snap hv
    have hLpos : 0 < L := by linarith
    have hLinv_le : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hL).trans hL
    have htri1 : dist (γ (snap u)) (γ (snap v)) ≤
        dist (γ' u) (γ' v) + dist (γ' u) (γ (snap u)) + dist (γ' v) (γ (snap v)) := by
      have h1 := dist_triangle (γ (snap u)) (γ' u) (γ' v)
      have h2 := dist_triangle (γ (snap u)) (γ' v) (γ (snap v))
      rw [dist_comm (γ (snap u)) (γ' u)] at h1
      linarith
    have htri2 : dist (γ' u) (γ' v) ≤
        dist (γ' u) (γ (snap u)) + dist (γ (snap u)) (γ (snap v)) +
          dist (γ' v) (γ (snap v)) := by
      have h1 := dist_triangle (γ' u) (γ (snap u)) (γ (snap v))
      have h2 := dist_triangle (γ' u) (γ (snap v)) (γ' v)
      rw [dist_comm (γ (snap v)) (γ' v)] at h2
      linarith
    refine ⟨?_, ?_⟩
    · have hmul : L⁻¹ * |u - v| ≤ L⁻¹ * |snap u - snap v| + L⁻¹ := by
        have := mul_le_mul_of_nonneg_left hsu' (inv_nonneg.2 hLpos.le)
        linarith
      linarith
    · have hmul : L * |snap u - snap v| ≤ L * |u - v| + L := by
        have := mul_le_mul_of_nonneg_left hsu hLpos.le
        linarith
      linarith
  have hγ'_tame : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      eVariationOn γ' (Set.Icc u v) ≤
        ENNReal.ofReal
          (L * (Real.exp (L + C) - 1) * dist (γ' u) (γ' v) +
            (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1)) := by
    intro u hu v hv
    rcases le_total v u with hvu | huv
    · rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge hvu)]
      simp
    rcases huv.eq_or_lt with rfl | huv_lt
    · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
      simp
    let i := idx u
    let j := idx v
    have hij : i ≤ j := by
      by_contra! hji
      have : v ≤ u := (hidx_right hv).trans ((hs_mono (Nat.succ_le_of_lt hji)).trans (hidx_le hu))
      linarith
    have hcount : ((j + 1 - i : ℕ) : ℝ) ≤ L * dist (γ' u) (γ' v) + (L * (3 * (L + C)) + 4) := by
      have hsub_ij : ((j - i : ℕ) : ℝ) ≤ |u - v| + 1 := by
        rcases hij.eq_or_lt with heq | hlt_ij
        · simp [heq]
          linarith [abs_nonneg (u - v)]
        · have hj1 : 1 ≤ j := by omega
          have hjm : j ≤ m - 1 := by have := hidx_lt hv; omega
          have hsj_eq : s j = (k₀ : ℝ) + (j : ℝ) := hs_formula hj1 hjm
          have hsi1_eq : s (i + 1) = (k₀ : ℝ) + ((i + 1 : ℕ) : ℝ) :=
            hs_formula (by omega) (by omega)
          have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
          have hvu_abs : v - u ≤ |u - v| :=
            (le_abs_self (v - u)).trans_eq (abs_sub_comm v u)
          have hle_step : (j : ℝ) - (i : ℝ) ≤ (v - u) + 1 := by
            have hsj_le_v : s j ≤ v := hidx_le hv
            have hu_le_si1 : u ≤ s (i + 1) := hidx_right hu
            have hcast_i1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
            linarith
          rw [hcast]
          linarith
      have huv_bound : |u - v| ≤ L * dist (γ' u) (γ' v) + L * (3 * (L + C)) := by
        have hlo := (hγ'_qg.2.2.2 u hu v hv).1
        have hLpos : 0 < L := by linarith
        have := mul_le_mul_of_nonneg_left
          (show L⁻¹ * |u - v| ≤ dist (γ' u) (γ' v) + 3 * (L + C) by linarith) hLpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at this
        linarith
      have hcast1 : ((j + 1 - i : ℕ) : ℝ) = ((j - i : ℕ) : ℝ) + 1 := by
        have : j + 1 - i = (j - i) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      linarith
    have hsub_icc : Set.Icc u v ⊆ Set.Icc (s i) (s (j + 1)) :=
      Set.Icc_subset_Icc (hidx_le hu) (hidx_right hv)
    let shift : ℕ → ℝ := fun k ↦ s (i + k)
    have hshift_mono : Monotone shift := fun p q hpq ↦ hs_mono (Nat.add_le_add_left hpq i)
    have hshift_end : shift (j + 1 - i) = s (j + 1) := by
      dsimp [shift]
      congr 1
      omega
    calc
      eVariationOn γ' (Set.Icc u v)
        ≤ eVariationOn γ' (Set.Icc (s i) (s (j + 1))) := eVariationOn.mono γ' hsub_icc
      _ = ∑ k ∈ Finset.range (j + 1 - i), eVariationOn γ' (Set.Icc (shift k) (shift (k + 1))) := by
          rw [eVariationOn.sum' γ' hshift_mono, hshift_end]
          simp [shift]
      _ ≤ ∑ _k ∈ Finset.range (j + 1 - i), ENNReal.ofReal (Real.exp (L + C) - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : i + k < m := by
            have hk_lt := Finset.mem_range.1 hk
            have hj_lt := hidx_lt hv
            omega
          simpa [shift, Nat.add_assoc] using hγ'_sub_var hkm
      _ = ENNReal.ofReal (((j + 1 - i : ℕ) : ℝ) * (Real.exp (L + C) - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal
            (L * (Real.exp (L + C) - 1) * dist (γ' u) (γ' v) +
              (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ((j + 1 - i : ℕ) : ℝ) * (Real.exp (L + C) - 1) ≤
              (L * dist (γ' u) (γ' v) + (L * (3 * (L + C)) + 4)) * (Real.exp (L + C) - 1) :=
            mul_le_mul_of_nonneg_right hcount hE
          linarith
  have hγ'_hausdorff :
      Metric.hausdorffEDist (γ '' Set.Icc a b) (γ' '' Set.Icc a b) ≤ ENNReal.ofReal (L + C) := by
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨γ' (snap t), ⟨snap t, hsnap_mem ht, rfl⟩, ?_⟩
      rw [hγ'_snap ht, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := (hγ_dist t ht (snap t) (hsnap_mem ht)).2
      rw [abs_of_nonneg (hsnap_diff ht).1] at hd
      nlinarith [(hsnap_diff ht).2]
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨γ (snap t), ⟨snap t, hsnap_mem ht, rfl⟩, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hdist_snap ht)
  refine ⟨γ', hγ'_cont, hγ'_var_lt_top, hγ'_qg, ?_, ?_, hγ'_tame, hγ'_hausdorff⟩
  · rw [← hs_zero, hγ'_node (Nat.zero_le m)]
  · rw [← hs_m, hγ'_node le_rfl]

end Taming

private lemma real_le_of_le_mul_log_add {d k₁ k₂ : ℝ} (hd : 0 ≤ d) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (h : d ≤ k₁ * Real.log (1 + d) + k₂) :
    d ≤ (2 * k₁ + k₂ + 2) ^ 2 := by
  let s : ℝ := Real.sqrt (1 + d)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hs_pos : 0 < s := by linarith
  have hlog : Real.log (1 + d) ≤ 2 * s := by
    have hls : Real.log (1 + d) = 2 * Real.log s := by
      rw [Real.log_sqrt (by linarith)]
      ring
    have hlog1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hsq : s ^ 2 = 1 + d := Real.sq_sqrt (by linarith)
  have hquad : s ^ 2 ≤ (2 * k₁ + k₂ + 2) * s := by
    calc
      s ^ 2 = 1 + d := hsq
      _ ≤ 1 + (k₁ * Real.log (1 + d) + k₂) := by linarith
      _ ≤ 1 + (k₁ * (2 * s) + k₂) := by nlinarith
      _ ≤ (2 * k₁ + k₂ + 2) * s := by nlinarith
  have hs_le : s ≤ 2 * k₁ + k₂ + 2 := by
    nlinarith
  have hsq_le : s ^ 2 ≤ (2 * k₁ + k₂ + 2) ^ 2 := by
    nlinarith
  linarith

private lemma dist_le_of_quasiGeodesic_logMetric {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {L C T : ℝ} {γ : ℝ → LogMetric X}
    (hT : 0 ≤ T) (hγ : IsQuasiGeodesic L C γ 0 T) (x₀ y : X)
    (hγ0 : γ 0 = toLogMetric x₀) (hγT : γ T = toLogMetric y) :
    dist x₀ y ≤
      (2 * (L * (Real.exp (L + C) - 1)) +
        (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1) + 2) ^ 2 := by
  have hL : 1 ≤ L := hγ.2.1
  have hC : 0 ≤ C := hγ.2.2.1
  have hLC : 0 ≤ L + C := by linarith
  have hE : 0 ≤ Real.exp (L + C) - 1 := sub_nonneg.2 (Real.one_le_exp hLC)
  have hk₁ : 0 ≤ L * (Real.exp (L + C) - 1) := mul_nonneg (by linarith) hE
  have hk₂ : 0 ≤ (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1) :=
    mul_nonneg (by nlinarith) hE
  obtain ⟨γ', hγ'_cont, _, _, hγ'0, hγ'T, hγ'_tame, _⟩ := exists_tame_quasiGeodesic_logMetric hγ
  have hγ₀_cont : ContinuousOn (ofLogMetric ∘ γ') (Set.Icc 0 T) :=
    toLogMetricHomeomorph.symm.continuous.comp_continuousOn hγ'_cont
  have hvar_eq : eVariationOn γ' (Set.Icc 0 T) = eVariationOn (ofLogMetric ∘ γ') (Set.Icc 0 T) :=
    eVariationOn_toLogMetric_eq_of_continuousOn (X := X) hT hγ₀_cont
  have h0 : (ofLogMetric ∘ γ') 0 = x₀ := by
    change ofLogMetric (γ' 0) = x₀
    rw [hγ'0, hγ0, ofLogMetric_toLogMetric]
  have h1 : (ofLogMetric ∘ γ') T = y := by
    change ofLogMetric (γ' T) = y
    rw [hγ'T, hγT, ofLogMetric_toLogMetric]
  have hvar_ge : ENNReal.ofReal (dist x₀ y) ≤ eVariationOn γ' (Set.Icc 0 T) := by
    rw [hvar_eq, ← h0, ← h1, ← edist_dist]
    exact eVariationOn.edist_le (ofLogMetric ∘ γ') (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  have hvar_le := hγ'_tame 0 (left_mem_Icc.2 hT) T (right_mem_Icc.2 hT)
  have hd_end : dist (γ' 0) (γ' T) = Real.log (1 + dist x₀ y) := by
    rw [hγ'0, hγ0, hγ'T, hγT, dist_toLogMetric]
  rw [hd_end] at hvar_le
  have hbound_enn := hvar_ge.trans hvar_le
  have hrhs_nonneg : 0 ≤ L * (Real.exp (L + C) - 1) * Real.log (1 + dist x₀ y) +
      (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1) :=
    add_nonneg (mul_nonneg hk₁ (Real.log_nonneg (by linarith [dist_nonneg (x := x₀) (y := y)]))) hk₂
  have hbound := (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).1 hbound_enn
  exact real_le_of_le_mul_log_add dist_nonneg hk₁ hk₂ hbound

/-- If $X$ is an unbounded geodesic pseudometric space, then `Metric.LogMetric X` is not
$(L, C)$-quasi-geodesic for any $L, C \in \mathbb{R}$. -/
theorem not_isQuasiGeodesicWith_logMetric (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set X))
    (L C : ℝ) : ¬ IsQuasiGeodesicWith L C (LogMetric X) := by
  intro hqg
  obtain ⟨_, _, hjoin⟩ := hqg
  have hne : (Set.univ : Set X).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hunbdd (hemp ▸ Bornology.isBounded_empty)
  obtain ⟨x₀, -⟩ := hne
  apply hunbdd
  rw [Metric.isBounded_iff]
  refine ⟨2 * (2 * (L * (Real.exp (L + C) - 1)) +
      (L * (3 * (L + C)) + 4) * (Real.exp (L + C) - 1) + 2) ^ 2, fun y _ z _ ↦ ?_⟩
  obtain ⟨Ty, γy, hTy, hγy, hγy0, hγyT⟩ := hjoin (toLogMetric x₀) (toLogMetric y)
  obtain ⟨Tz, γz, hTz, hγz, hγz0, hγzT⟩ := hjoin (toLogMetric x₀) (toLogMetric z)
  have hdy := dist_le_of_quasiGeodesic_logMetric hTy hγy x₀ y hγy0 hγyT
  have hdz := dist_le_of_quasiGeodesic_logMetric hTz hγz x₀ z hγz0 hγzT
  have htri : dist y z ≤ dist x₀ y + dist x₀ z := by
    rw [dist_comm x₀ y]
    exact dist_triangle y x₀ z
  linarith

/-- If $X$ is an unbounded geodesic pseudometric space, then `Metric.LogMetric X` is not a
quasi-geodesic space. -/
theorem not_isQuasiGeodesicSpace_logMetric (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set X)) :
    ¬ IsQuasiGeodesicSpace (LogMetric X) := by
  rintro ⟨L, C, hLC⟩
  exact not_isQuasiGeodesicWith_logMetric X hunbdd L C hLC

end QuasiGeodesic

end Metric

end
