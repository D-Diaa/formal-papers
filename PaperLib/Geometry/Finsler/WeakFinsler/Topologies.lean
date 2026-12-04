module

public import PaperLib.Geometry.WeakFinsler.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Extended Weak-Metric Symmetrizations, Topologies, and Canonical Witnesses

This module completes the foundational theory of extended ($\mathbb{R}_{\ge 0}^\infty$-valued) weak
metrics (`Metric.IsWeakEMetric`) from `PaperLib.Geometry.WeakFinsler.Basic`:

1. **Extended symmetrizations**: the sum, arithmetic-average, and maximum symmetrizations
   `Metric.sumEDist`, `Metric.avgEDist`, and `Metric.maxEDist`, their extended weak-metric and
   symmetry properties, sharp pointwise comparison inequalities
   $\delta_{\mathrm{avg}} \le \delta_{\max} \le \delta_{\mathrm{sum}} = 2\,\delta_{\mathrm{avg}}$,
   and equivalences for finiteness and strong/weak separation (together with pullback stability of
   finiteness, symmetry, and separation).
2. **Forward and backward topologies**: the forward (right) and backward (left) open-ball
   topologies `Metric.forwardETopology` and `Metric.backwardETopology` on $X$, swap under
   `Metric.dualEDist`, compatibility with `Metric.weakMetricTopology` under `ENNReal.ofReal`,
   openness of extended open balls, topological bases of finite positive-radius balls, neighborhood
   characterizations, and filter convergence criteria $\delta(x, u_a) \to 0$ and
   $\delta(u_a, x) \to 0$.
3. **Geodesic reparametrization and duality**: equivalence of `Metric.IsWeakGeodesicOn` under
   monotone surjective reparametrizations and under time-reversal for `Metric.dualEDist`.
4. **Canonical witnesses**: characterization of `Metric.lawvereEDist` geodesics as monotone or
   antitone maps and topological bases $\{(-\infty, b)\}$ and $\{(a, \infty)\}$ for its forward and
   backward topologies; the polymorphic discrete $\top$-off-diagonal extended metric
   `Metric.discreteTopEDist` (inducing $\bot$, with fiberwise betweenness/convexity geodesics); and
   the polymorphic zero extended pseudometric `Metric.zeroEDist` (inducing $\top$, with all curves
   as geodesics).

## Main declarations

- `Metric.sumEDist`, `Metric.avgEDist`, `Metric.maxEDist`: sum, arithmetic-mean, and maximum
  symmetrizations of $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$, with extended weak-metric,
  symmetry, comparison, finiteness, and separation theorems.
- `Metric.forwardETopology`, `Metric.backwardETopology`, `Metric.forwardETopology_ofReal`,
  `Metric.isOpen_forwardOpenEBall_forwardETopology`, `Metric.isTopologicalBasis_forwardETopology`,
  `Metric.tendsto_nhds_forwardETopology_iff`: forward and backward topologies of an extended weak
  metric, bridge to `Metric.weakMetricTopology`, open-ball bases, and filter convergence.
- `Metric.isWeakGeodesicOn_comp_iff_of_surjOn`, `Metric.isWeakGeodesicOn_dualEDist_comp_neg_iff`:
  geodesic invariance equivalences under monotone surjective reparametrizations and time reversal.
- `Metric.isWeakGeodesicOn_lawvereEDist_iff`,
  `Metric.isTopologicalBasis_forwardETopology_lawvereEDist`,
  `Metric.isTopologicalBasis_backwardETopology_lawvereEDist`: complete geodesic and topological-base
  characterizations for `Metric.lawvereEDist`.
- `Metric.discreteTopEDist`, `Metric.zeroEDist`: polymorphic discrete $\infty$-metric and zero
  extended pseudometric, with full separation, finiteness, topology, and geodesic characterizations.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Metric

/-! ### 1. Extended Symmetrizations and Pullback Separation -/

section Symmetrizations

variable {X Y : Type*}

/-- Sum symmetrization $\delta_{\mathrm{sum}}(x, y) = \delta(x, y) + \delta(y, x)$ of an extended
binary function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$. -/
@[expose]
def sumEDist (δ : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  δ x y + δ y x

lemma sumEDist_def (δ : X → X → ℝ≥0∞) :
    sumEDist δ = fun x y ↦ δ x y + δ y x := rfl

@[simp, grind =]
lemma sumEDist_apply (δ : X → X → ℝ≥0∞) (x y : X) :
    sumEDist δ x y = δ x y + δ y x := rfl

/-- Arithmetic-average symmetrization
$\delta_{\mathrm{avg}}(x, y) = 2^{-1}(\delta(x, y) + \delta(y, x))$ of an extended binary function
$\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$. -/
@[expose]
noncomputable def avgEDist (δ : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * (δ x y + δ y x)

lemma avgEDist_def (δ : X → X → ℝ≥0∞) :
    avgEDist δ = fun x y ↦ (2 : ℝ≥0∞)⁻¹ * (δ x y + δ y x) := rfl

@[simp, grind =]
lemma avgEDist_apply (δ : X → X → ℝ≥0∞) (x y : X) :
    avgEDist δ x y = (2 : ℝ≥0∞)⁻¹ * (δ x y + δ y x) := rfl

/-- Maximum symmetrization $\delta_{\max}(x, y) = \max(\delta(x, y), \delta(y, x))$ of an extended
binary function $\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$. -/
@[expose]
def maxEDist (δ : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  max (δ x y) (δ y x)

lemma maxEDist_def (δ : X → X → ℝ≥0∞) :
    maxEDist δ = fun x y ↦ max (δ x y) (δ y x) := rfl

@[simp, grind =]
lemma maxEDist_apply (δ : X → X → ℝ≥0∞) (x y : X) :
    maxEDist δ x y = max (δ x y) (δ y x) := rfl

@[simp, grind =]
theorem sumEDist_dualEDist (δ : X → X → ℝ≥0∞) :
    sumEDist (dualEDist δ) = sumEDist δ := by
  ext x y; exact add_comm (δ y x) (δ x y)

@[simp, grind =]
theorem avgEDist_dualEDist (δ : X → X → ℝ≥0∞) :
    avgEDist (dualEDist δ) = avgEDist δ := by
  ext x y; simp only [avgEDist_apply, dualEDist_apply, add_comm]

@[simp, grind =]
theorem maxEDist_dualEDist (δ : X → X → ℝ≥0∞) :
    maxEDist (dualEDist δ) = maxEDist δ := by
  ext x y; exact max_comm (δ y x) (δ x y)

/-- The sum symmetrization `sumEDist δ` is symmetric for any $\delta$. -/
theorem isSymmetric_sumEDist (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsSymmetric (sumEDist δ) :=
  fun x y ↦ add_comm (δ x y) (δ y x)

/-- The average symmetrization `avgEDist δ` is symmetric for any $\delta$. -/
theorem isSymmetric_avgEDist (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsSymmetric (avgEDist δ) :=
  fun x y ↦ by simp only [avgEDist_apply, add_comm]

/-- The maximum symmetrization `maxEDist δ` is symmetric for any $\delta$. -/
theorem isSymmetric_maxEDist (δ : X → X → ℝ≥0∞) :
    IsWeakEMetric.IsSymmetric (maxEDist δ) :=
  fun x y ↦ max_comm (δ x y) (δ y x)

/-- If $\delta$ is an extended weak metric, then `sumEDist δ` is an extended weak metric. -/
theorem IsWeakEMetric.sumEDist {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) :
    IsWeakEMetric (Metric.sumEDist δ) := by
  rw [isWeakEMetric_iff]
  refine ⟨fun x ↦ by simp [hδ.self x], fun x y z ↦ ?_⟩
  simp only [sumEDist_apply]
  calc
    δ x z + δ z x ≤ (δ x y + δ y z) + (δ z y + δ y x) :=
      add_le_add (hδ.triangle x y z) (hδ.triangle z y x)
    _ = (δ x y + δ y x) + (δ y z + δ z y) := by ac_rfl

/-- If $\delta$ is an extended weak metric, then `avgEDist δ` is an extended weak metric. -/
theorem IsWeakEMetric.avgEDist {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) :
    IsWeakEMetric (Metric.avgEDist δ) := by
  rw [isWeakEMetric_iff]
  refine ⟨fun x ↦ by simp [hδ.self x], fun x y z ↦ ?_⟩
  simp only [avgEDist_apply, ← mul_add]
  exact mul_le_mul_right (hδ.sumEDist.triangle x y z) _

/-- If $\delta$ is an extended weak metric, then `maxEDist δ` is an extended weak metric. -/
theorem IsWeakEMetric.maxEDist {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) :
    IsWeakEMetric (Metric.maxEDist δ) := by
  rw [isWeakEMetric_iff]
  refine ⟨fun x ↦ by simp [hδ.self x], fun x y z ↦ ?_⟩
  simp only [maxEDist_apply]
  refine max_le
    ((hδ.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  rw [add_comm]
  exact (hδ.triangle z y x).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Doubling `avgEDist` recovers `sumEDist`: $2\,\delta_{\mathrm{avg}}(x, y) =
\delta_{\mathrm{sum}}(x, y)$. -/
theorem two_mul_avgEDist (δ : X → X → ℝ≥0∞) (x y : X) :
    2 * avgEDist δ x y = sumEDist δ x y := by
  rw [avgEDist_apply, sumEDist_apply, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The arithmetic-average symmetrization is bounded above by the maximum symmetrization:
$\delta_{\mathrm{avg}}(x, y) \le \delta_{\max}(x, y)$. -/
theorem avgEDist_le_maxEDist (δ : X → X → ℝ≥0∞) (x y : X) :
    avgEDist δ x y ≤ maxEDist δ x y := by
  rw [avgEDist_apply, maxEDist_apply]
  have hsum : δ x y + δ y x ≤ 2 * max (δ x y) (δ y x) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc
    (2 : ℝ≥0∞)⁻¹ * (δ x y + δ y x) ≤ (2 : ℝ≥0∞)⁻¹ * (2 * max (δ x y) (δ y x)) :=
      mul_le_mul_right hsum _
    _ = max (δ x y) (δ y x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The maximum symmetrization is bounded above by the sum symmetrization:
$\delta_{\max}(x, y) \le \delta_{\mathrm{sum}}(x, y)$. -/
theorem maxEDist_le_sumEDist (δ : X → X → ℝ≥0∞) (x y : X) :
    maxEDist δ x y ≤ sumEDist δ x y := by
  rw [maxEDist_apply, sumEDist_apply]
  exact max_le (self_le_add_right (δ x y) (δ y x)) (self_le_add_left (δ y x) (δ x y))

/-- The sum symmetrization `sumEDist δ` is everywhere finite if and only if $\delta$ is everywhere
finite. -/
@[grind =]
theorem isFinite_sumEDist_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsFinite (sumEDist δ) ↔ IsWeakEMetric.IsFinite δ := by
  simp only [IsWeakEMetric.isFinite_iff, sumEDist_apply, ENNReal.add_lt_top]
  exact ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, h y x⟩⟩

/-- The maximum symmetrization `maxEDist δ` is everywhere finite if and only if $\delta$ is
everywhere finite. -/
@[grind =]
theorem isFinite_maxEDist_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsFinite (maxEDist δ) ↔ IsWeakEMetric.IsFinite δ := by
  simp only [IsWeakEMetric.isFinite_iff, maxEDist_apply, max_lt_iff]
  exact ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, h y x⟩⟩

/-- The average symmetrization `avgEDist δ` is everywhere finite if and only if $\delta$ is
everywhere finite. -/
@[grind =]
theorem isFinite_avgEDist_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsFinite (avgEDist δ) ↔ IsWeakEMetric.IsFinite δ := by
  refine ⟨fun h ↦ isFinite_sumEDist_iff.mp fun x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← two_mul_avgEDist]
    exact ENNReal.mul_lt_top (by simp) (h x y)
  · exact (avgEDist_le_maxEDist δ x y).trans_lt (isFinite_maxEDist_iff.mpr h x y)

/-- The sum symmetrization `sumEDist δ` is strongly separating if and only if $\delta$ is weakly
separating. -/
@[grind =]
theorem isStronglySeparating_sumEDist_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsStronglySeparating (sumEDist δ) ↔ IsWeakEMetric.IsWeaklySeparating δ := by
  simp only [IsWeakEMetric.isStronglySeparating_iff, IsWeakEMetric.isWeaklySeparating_iff]
  refine forall₂_congr fun x y ↦ iff_congr ?_ Iff.rfl
  rw [isSymmetric_sumEDist δ y x, min_self, sumEDist_apply, add_eq_zero, max_eq_zero]

/-- The average symmetrization `avgEDist δ` is strongly separating if and only if $\delta$ is
weakly separating. -/
@[grind =]
theorem isStronglySeparating_avgEDist_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsStronglySeparating (avgEDist δ) ↔ IsWeakEMetric.IsWeaklySeparating δ := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  simp only [IsWeakEMetric.isStronglySeparating_iff, IsWeakEMetric.isWeaklySeparating_iff]
  refine forall₂_congr fun x y ↦ iff_congr ?_ Iff.rfl
  rw [isSymmetric_avgEDist δ y x, min_self, avgEDist_apply, mul_eq_zero, or_iff_right h2,
    add_eq_zero, max_eq_zero]

/-- The maximum symmetrization `maxEDist δ` is strongly separating if and only if $\delta$ is
weakly separating. -/
@[grind =]
theorem isStronglySeparating_maxEDist_iff {δ : X → X → ℝ≥0∞} :
    IsWeakEMetric.IsStronglySeparating (maxEDist δ) ↔ IsWeakEMetric.IsWeaklySeparating δ := by
  simp only [IsWeakEMetric.isStronglySeparating_iff, IsWeakEMetric.isWeaklySeparating_iff]
  refine forall₂_congr fun x y ↦ iff_congr ?_ Iff.rfl
  rw [isSymmetric_maxEDist δ y x, min_self, maxEDist_apply]

/-- Pulling back a finite extended function along any map $f : Y \to X$ preserves finiteness. -/
theorem IsWeakEMetric.IsFinite.pullback {δ : X → X → ℝ≥0∞} (hfin : IsWeakEMetric.IsFinite δ)
    (f : Y → X) : IsWeakEMetric.IsFinite (fun y₁ y₂ ↦ δ (f y₁) (f y₂)) :=
  fun y₁ y₂ ↦ hfin (f y₁) (f y₂)

/-- Pulling back a symmetric extended function along any map $f : Y \to X$ preserves symmetry. -/
theorem IsWeakEMetric.IsSymmetric.pullback {δ : X → X → ℝ≥0∞}
    (hsym : IsWeakEMetric.IsSymmetric δ) (f : Y → X) :
    IsWeakEMetric.IsSymmetric (fun y₁ y₂ ↦ δ (f y₁) (f y₂)) :=
  fun y₁ y₂ ↦ hsym (f y₁) (f y₂)

/-- Pulling back a strongly separating extended function along an injective map preserves strong
separation. For the converse injectivity implication on extended weak metrics, see
`Metric.IsWeakEMetric.injective_of_isWeaklySeparating_pullback`. -/
theorem IsWeakEMetric.IsStronglySeparating.pullback {δ : X → X → ℝ≥0∞}
    (hsep : IsWeakEMetric.IsStronglySeparating δ) {f : Y → X} (hf : Function.Injective f) :
    IsWeakEMetric.IsStronglySeparating (fun y₁ y₂ ↦ δ (f y₁) (f y₂)) := by
  rw [IsWeakEMetric.isStronglySeparating_iff]
  intro y₁ y₂
  rw [hsep, hf.eq_iff]

/-- Pulling back a weakly separating extended function along an injective map preserves weak
separation. For the converse injectivity implication on extended weak metrics, see
`Metric.IsWeakEMetric.injective_of_isWeaklySeparating_pullback`. -/
theorem IsWeakEMetric.IsWeaklySeparating.pullback {δ : X → X → ℝ≥0∞}
    (hsep : IsWeakEMetric.IsWeaklySeparating δ) {f : Y → X} (hf : Function.Injective f) :
    IsWeakEMetric.IsWeaklySeparating (fun y₁ y₂ ↦ δ (f y₁) (f y₂)) := by
  rw [IsWeakEMetric.isWeaklySeparating_iff]
  intro y₁ y₂
  rw [hsep, hf.eq_iff]

/-- If the pullback of an extended weak metric $\delta$ along $f : Y \to X$ is weakly separating,
then $f$ is injective. -/
theorem IsWeakEMetric.injective_of_isWeaklySeparating_pullback {δ : X → X → ℝ≥0∞}
    (hδ : IsWeakEMetric δ) {f : Y → X}
    (hsep : IsWeakEMetric.IsWeaklySeparating (fun y₁ y₂ ↦ δ (f y₁) (f y₂))) :
    Function.Injective f := by
  intro y₁ y₂ hfy
  exact hsep.eq_of_eq_zero_of_eq_zero (by simp [hfy, hδ.self]) (by simp [hfy, hδ.self])

end Symmetrizations

/-! ### 2. Extended Forward and Backward Topologies -/

section ExtendedTopologies

variable {X : Type*}

/-- Forward (right) topology $\tau^+_\delta$ on $X$ induced by
$\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$, in which $U \subseteq X$ is open if and only if
every $x \in U$ admits $r \in (0, \infty)$ with $B^+_\delta(x, r) \subseteq U$. -/
@[expose, instance_reducible]
def forwardETopology (δ : X → X → ℝ≥0∞) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ forwardOpenEBall δ x r ⊆ U
  isOpen_univ _ _ := ⟨1, zero_lt_one, ENNReal.one_lt_top, Set.subset_univ _⟩
  isOpen_inter U₁ U₂ h₁ h₂ x hx := by
    obtain ⟨r₁, hr₁0, hr₁t, hsub₁⟩ := h₁ x hx.1
    obtain ⟨r₂, hr₂0, hr₂t, hsub₂⟩ := h₂ x hx.2
    refine ⟨min r₁ r₂, lt_min hr₁0 hr₂0, (min_le_left r₁ r₂).trans_lt hr₁t,
      fun y hy ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
    · exact mem_forwardOpenEBall.mpr ((mem_forwardOpenEBall.mp hy).trans_le (min_le_left r₁ r₂))
    · exact mem_forwardOpenEBall.mpr ((mem_forwardOpenEBall.mp hy).trans_le (min_le_right r₁ r₂))
  isOpen_sUnion 𝒮 h𝒮 x hx := by
    obtain ⟨U, hU𝒮, hxU⟩ := hx
    obtain ⟨r, hr0, hrt, hsub⟩ := h𝒮 U hU𝒮 x hxU
    exact ⟨r, hr0, hrt, hsub.trans (Set.subset_sUnion_of_mem hU𝒮)⟩

/-- Backward (left) topology $\tau^-_\delta$ on $X$ induced by
$\delta : X \to X \to \mathbb{R}_{\ge 0}^\infty$, in which $U \subseteq X$ is open if and only if
every $x \in U$ admits $r \in (0, \infty)$ with $B^-_\delta(x, r) \subseteq U$. -/
@[expose, instance_reducible]
def backwardETopology (δ : X → X → ℝ≥0∞) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ backwardOpenEBall δ x r ⊆ U
  isOpen_univ _ _ := ⟨1, zero_lt_one, ENNReal.one_lt_top, Set.subset_univ _⟩
  isOpen_inter U₁ U₂ h₁ h₂ x hx := by
    obtain ⟨r₁, hr₁0, hr₁t, hsub₁⟩ := h₁ x hx.1
    obtain ⟨r₂, hr₂0, hr₂t, hsub₂⟩ := h₂ x hx.2
    refine ⟨min r₁ r₂, lt_min hr₁0 hr₂0, (min_le_left r₁ r₂).trans_lt hr₁t,
      fun y hy ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
    · exact mem_backwardOpenEBall.mpr ((mem_backwardOpenEBall.mp hy).trans_le (min_le_left r₁ r₂))
    · exact mem_backwardOpenEBall.mpr ((mem_backwardOpenEBall.mp hy).trans_le (min_le_right r₁ r₂))
  isOpen_sUnion 𝒮 h𝒮 x hx := by
    obtain ⟨U, hU𝒮, hxU⟩ := hx
    obtain ⟨r, hr0, hrt, hsub⟩ := h𝒮 U hU𝒮 x hxU
    exact ⟨r, hr0, hrt, hsub.trans (Set.subset_sUnion_of_mem hU𝒮)⟩

/-- Open-set characterization in `Metric.forwardETopology`. -/
theorem isOpen_forwardETopology_iff {δ : X → X → ℝ≥0∞} {U : Set X} :
    @IsOpen X (forwardETopology δ) U ↔
      ∀ x ∈ U, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ forwardOpenEBall δ x r ⊆ U := Iff.rfl

/-- Open-set characterization in `Metric.backwardETopology`. -/
theorem isOpen_backwardETopology_iff {δ : X → X → ℝ≥0∞} {U : Set X} :
    @IsOpen X (backwardETopology δ) U ↔
      ∀ x ∈ U, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ backwardOpenEBall δ x r ⊆ U := Iff.rfl

/-- The forward topology of the dual function $\delta^{\mathrm{op}}$ coincides with the backward
topology of $\delta$. -/
@[simp, grind =]
theorem forwardETopology_dualEDist (δ : X → X → ℝ≥0∞) :
    forwardETopology (dualEDist δ) = backwardETopology δ := by
  ext U
  simp only [isOpen_forwardETopology_iff, isOpen_backwardETopology_iff, forwardOpenEBall_dualEDist]

/-- The backward topology of the dual function $\delta^{\mathrm{op}}$ coincides with the forward
topology of $\delta$. -/
@[simp, grind =]
theorem backwardETopology_dualEDist (δ : X → X → ℝ≥0∞) :
    backwardETopology (dualEDist δ) = forwardETopology δ := by
  ext U
  simp only [isOpen_backwardETopology_iff, isOpen_forwardETopology_iff, backwardOpenEBall_dualEDist]

/-- For a symmetric extended function $\delta$, the forward and backward topologies coincide. -/
theorem IsWeakEMetric.IsSymmetric.forwardETopology_eq_backwardETopology {δ : X → X → ℝ≥0∞}
    (hsym : IsWeakEMetric.IsSymmetric δ) : forwardETopology δ = backwardETopology δ := by
  rw [← forwardETopology_dualEDist, IsWeakEMetric.isSymmetric_iff_dual_eq.mp hsym]

/-- Bridge to `Metric.weakMetricTopology`: for any nonnegative real function
$d : X \to X \to \mathbb{R}$, the forward extended topology of `ENNReal.ofReal ∘ d` coincides with
`Metric.weakMetricTopology d`. -/
theorem forwardETopology_ofReal {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    forwardETopology (fun x y ↦ ENNReal.ofReal (d x y)) = weakMetricTopology d := by
  ext U
  rw [isOpen_forwardETopology_iff, isOpen_weakMetricTopology_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨r, hr0, hrt, hsub⟩ ↦ ?_, fun ⟨r, hr, hsub⟩ ↦ ?_⟩
  · refine ⟨r.toReal, ENNReal.toReal_pos hr0.ne' hrt.ne, ?_⟩
    rw [← forwardOpenEBall_ofReal hd x r.toReal, ENNReal.ofReal_toReal hrt.ne]
    exact hsub
  · refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr, ENNReal.ofReal_lt_top, ?_⟩
    rw [forwardOpenEBall_ofReal hd x r]
    exact hsub

/-- Dual bridge to `Metric.weakMetricTopology`: for any nonnegative real function
$d : X \to X \to \mathbb{R}$, the backward extended topology of `ENNReal.ofReal ∘ d` coincides with
`Metric.weakMetricTopology (QuasiUniformity.dualPremetric d)`. -/
theorem backwardETopology_ofReal {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    backwardETopology (fun x y ↦ ENNReal.ofReal (d x y)) =
      weakMetricTopology (QuasiUniformity.dualPremetric d) := by
  rw [← forwardETopology_dualEDist, ← ofReal_dualPremetric_eq_dualEDist]
  exact forwardETopology_ofReal fun x y ↦ hd y x

/-- For an extended weak metric $\delta$, every forward open ball $B^+_\delta(x, r)$
($r \in \mathbb{R}_{\ge 0}^\infty$) is open in `forwardETopology δ`. -/
theorem isOpen_forwardOpenEBall_forwardETopology {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) (r : ℝ≥0∞) : @IsOpen X (forwardETopology δ) (forwardOpenEBall δ x r) := by
  rw [isOpen_forwardETopology_iff]
  intro y hy
  rw [mem_forwardOpenEBall] at hy
  rcases eq_or_lt_of_le (le_top : r ≤ ⊤) with rfl | hrt
  · refine ⟨1, zero_lt_one, ENNReal.one_lt_top, fun z hz ↦ ?_⟩
    rw [mem_forwardOpenEBall] at hz ⊢
    exact (hδ.triangle x y z).trans_lt (ENNReal.add_lt_top.mpr ⟨hy, hz.trans ENNReal.one_lt_top⟩)
  · refine ⟨r - δ x y, tsub_pos_iff_lt.mpr hy, tsub_le_self.trans_lt hrt, fun z hz ↦ ?_⟩
    rw [mem_forwardOpenEBall] at hz ⊢
    calc
      δ x z ≤ δ x y + δ y z := hδ.triangle x y z
      _ < δ x y + (r - δ x y) := ENNReal.add_lt_add_left (hy.trans hrt).ne hz
      _ = r := add_tsub_cancel_of_le hy.le

/-- For an extended weak metric $\delta$, every backward open ball $B^-_\delta(x, r)$
($r \in \mathbb{R}_{\ge 0}^\infty$) is open in `backwardETopology δ`. -/
theorem isOpen_backwardOpenEBall_backwardETopology {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    (x : X) (r : ℝ≥0∞) : @IsOpen X (backwardETopology δ) (backwardOpenEBall δ x r) := by
  rw [← forwardETopology_dualEDist, ← forwardOpenEBall_dualEDist]
  exact isOpen_forwardOpenEBall_forwardETopology hδ.dual x r

/-- For an extended weak metric $\delta$, the family of finite positive-radius forward open balls
$\{B^+_\delta(x, r) \mid x \in X,\, 0 < r < \top\}$ is a topological basis for
`forwardETopology δ`. -/
theorem isTopologicalBasis_forwardETopology {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) :
    @TopologicalSpace.IsTopologicalBasis X (forwardETopology δ)
      {B : Set X | ∃ (x : X) (r : ℝ≥0∞), 0 < r ∧ r < ⊤ ∧ B = forwardOpenEBall δ x r} := by
  refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds X (forwardETopology δ) _ ?_ ?_
  · rintro _ ⟨x, r, -, -, rfl⟩
    exact isOpen_forwardOpenEBall_forwardETopology hδ x r
  · intro x U hxU hU
    obtain ⟨r, hr0, hrt, hsub⟩ := isOpen_forwardETopology_iff.mp hU x hxU
    exact ⟨forwardOpenEBall δ x r, ⟨x, r, hr0, hrt, rfl⟩,
      hδ.self_mem_forwardOpenEBall x hr0, hsub⟩

/-- For an extended weak metric $\delta$, the family of finite positive-radius backward open balls
$\{B^-_\delta(x, r) \mid x \in X,\, 0 < r < \top\}$ is a topological basis for
`backwardETopology δ`. -/
theorem isTopologicalBasis_backwardETopology {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) :
    @TopologicalSpace.IsTopologicalBasis X (backwardETopology δ)
      {B : Set X | ∃ (x : X) (r : ℝ≥0∞), 0 < r ∧ r < ⊤ ∧ B = backwardOpenEBall δ x r} := by
  rw [← forwardETopology_dualEDist]
  simpa only [forwardOpenEBall_dualEDist] using isTopologicalBasis_forwardETopology hδ.dual

/-- Neighborhood characterization at $x$ in `forwardETopology δ` for an extended weak metric
$\delta$. -/
theorem mem_nhds_forwardETopology_iff {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) {x : X}
    {N : Set X} :
    N ∈ @nhds X (forwardETopology δ) x ↔
      ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ forwardOpenEBall δ x r ⊆ N := by
  rw [@_root_.mem_nhds_iff X (forwardETopology δ)]
  refine ⟨fun ⟨U, hUN, hU, hxU⟩ ↦ ?_, fun ⟨r, hr0, hrt, hsub⟩ ↦
    ⟨forwardOpenEBall δ x r, hsub, isOpen_forwardOpenEBall_forwardETopology hδ x r,
      hδ.self_mem_forwardOpenEBall x hr0⟩⟩
  obtain ⟨r, hr0, hrt, hsub⟩ := isOpen_forwardETopology_iff.mp hU x hxU
  exact ⟨r, hr0, hrt, hsub.trans hUN⟩

/-- Neighborhood characterization at $x$ in `backwardETopology δ` for an extended weak metric
$\delta$. -/
theorem mem_nhds_backwardETopology_iff {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ) {x : X}
    {N : Set X} :
    N ∈ @nhds X (backwardETopology δ) x ↔
      ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧ backwardOpenEBall δ x r ⊆ N := by
  rw [← forwardETopology_dualEDist]
  simpa only [forwardOpenEBall_dualEDist] using mem_nhds_forwardETopology_iff hδ.dual

/-- Filter convergence in `forwardETopology δ` for an extended weak metric $\delta$: a map
$u : \alpha \to X$ tends to $x$ along $l$ in `forwardETopology δ` if and only if
$\delta(x, u_a) \to 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_nhds_forwardETopology_iff {α : Type*} {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    {l : Filter α} {u : α → X} {x : X} :
    Filter.Tendsto u l (@nhds X (forwardETopology δ) x) ↔
      Filter.Tendsto (fun a ↦ δ x (u a)) l (𝓝 0) := by
  rw [ENNReal.nhds_zero_basis.tendsto_right_iff]
  constructor
  · intro hu r hr
    have hmem : forwardOpenEBall δ x (min r 1) ∈ @nhds X (forwardETopology δ) x :=
      (mem_nhds_forwardETopology_iff hδ).mpr
        ⟨min r 1, lt_min hr zero_lt_one, (min_le_right r 1).trans_lt ENNReal.one_lt_top,
          Set.Subset.rfl⟩
    exact (hu.eventually hmem).mono fun a ha ↦
      (mem_forwardOpenEBall.mp ha).trans_le (min_le_left r 1)
  · intro hu
    rw [Filter.tendsto_def]
    intro N hN
    obtain ⟨r, hr0, -, hsub⟩ := (mem_nhds_forwardETopology_iff hδ).mp hN
    exact (hu r hr0).mono fun a ha ↦ hsub ha

/-- Filter convergence in `backwardETopology δ` for an extended weak metric $\delta$: a map
$u : \alpha \to X$ tends to $x$ along $l$ in `backwardETopology δ` if and only if
$\delta(u_a, x) \to 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_nhds_backwardETopology_iff {α : Type*} {δ : X → X → ℝ≥0∞} (hδ : IsWeakEMetric δ)
    {l : Filter α} {u : α → X} {x : X} :
    Filter.Tendsto u l (@nhds X (backwardETopology δ) x) ↔
      Filter.Tendsto (fun a ↦ δ (u a) x) l (𝓝 0) := by
  rw [← forwardETopology_dualEDist]
  simpa only [dualEDist_apply] using tendsto_nhds_forwardETopology_iff hδ.dual

end ExtendedTopologies

/-! ### 3. Surjective Geodesic Reparametrization and Time-Reversal Equivalences -/

section GeodesicEquivalences

variable {X : Type*}

/-- Converse reparametrization invariance for weak geodesics: if $\varphi$ is monotone on $J$ and
maps $J$ surjectively onto $I$, and $\gamma \circ \varphi$ is a weak geodesic on $J$, then $\gamma$
is a weak geodesic on $I$. -/
theorem IsWeakGeodesicOn.of_comp_monotoneOn {δ : X → X → ℝ≥0∞} {I J : Set ℝ} {γ : ℝ → X}
    {φ : ℝ → ℝ} (hmono : MonotoneOn φ J) (hsurj : Set.SurjOn φ J I)
    (hγφ : IsWeakGeodesicOn δ J (γ ∘ φ)) : IsWeakGeodesicOn δ I γ := by
  rw [isWeakGeodesicOn_iff] at hγφ ⊢
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
  obtain ⟨s₁, hs₁, rfl⟩ := hsurj ht₁
  obtain ⟨s₂, hs₂, rfl⟩ := hsurj ht₂
  obtain ⟨s₃, hs₃, rfl⟩ := hsurj ht₃
  let s₂' : ℝ := if φ s₂ = φ s₃ then s₃ else s₂
  have hs₂'J : s₂' ∈ J := by dsimp [s₂']; split_ifs <;> assumption
  have hφ₂' : φ s₂' = φ s₂ := by dsimp [s₂']; split_ifs with h <;> [exact h.symm; rfl]
  have hs₂₃ : s₂' ≤ s₃ := by
    dsimp [s₂']
    split_ifs with h23
    · exact le_rfl
    · by_contra! hlt
      exact (lt_of_le_of_ne h₂₃ h23).not_ge (hmono hs₃ hs₂ hlt.le)
  let s₁' : ℝ := if φ s₁ = φ s₂' then s₂' else s₁
  have hs₁'J : s₁' ∈ J := by dsimp [s₁']; split_ifs <;> assumption
  have hφ₁' : φ s₁' = φ s₁ := by dsimp [s₁']; split_ifs with h <;> [exact h.symm; rfl]
  have hs₁₂ : s₁' ≤ s₂' := by
    dsimp [s₁']
    split_ifs with h12
    · exact le_rfl
    · by_contra! hlt
      have hle : φ s₁ ≤ φ s₂' := hφ₂' ▸ h₁₂
      exact (lt_of_le_of_ne hle h12).not_ge (hmono hs₂'J hs₁ hlt.le)
  simpa only [Function.comp_apply, hφ₁', hφ₂'] using hγφ hs₁'J hs₂'J hs₃ hs₁₂ hs₂₃

/-- Surjective monotone reparametrization equivalence for weak geodesics: when $\varphi$ maps $J$
into $I$, is monotone on $J$, and maps $J$ onto $I$, $\gamma \circ \varphi$ is a weak geodesic on
$J$ if and only if $\gamma$ is a weak geodesic on $I$. -/
theorem isWeakGeodesicOn_comp_iff_of_surjOn {δ : X → X → ℝ≥0∞} {I J : Set ℝ} {γ : ℝ → X}
    {φ : ℝ → ℝ} (hmaps : Set.MapsTo φ J I) (hmono : MonotoneOn φ J) (hsurj : Set.SurjOn φ J I) :
    IsWeakGeodesicOn δ J (γ ∘ φ) ↔ IsWeakGeodesicOn δ I γ :=
  ⟨IsWeakGeodesicOn.of_comp_monotoneOn hmono hsurj, fun hγ ↦ hγ.comp_monotoneOn hmaps hmono⟩

/-- Time-reversal equivalence for weak geodesics: $t \mapsto \gamma(-t)$ on $-I$ is a weak geodesic
for $\delta^{\mathrm{op}}$ if and only if $\gamma$ on $I$ is a weak geodesic for $\delta$. -/
theorem isWeakGeodesicOn_dualEDist_comp_neg_iff {δ : X → X → ℝ≥0∞} {I : Set ℝ} {γ : ℝ → X} :
    IsWeakGeodesicOn (dualEDist δ) ((fun t ↦ -t) ⁻¹' I) (fun t ↦ γ (-t)) ↔
      IsWeakGeodesicOn δ I γ := by
  refine ⟨fun h ↦ ?_, IsWeakGeodesicOn.dual_comp_neg⟩
  have h' := h.dual_comp_neg
  rw [dualEDist_dualEDist] at h'
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' ((fun t : ℝ ↦ -t) ⁻¹' I) = I := by ext t; simp
  have hfun : (fun t : ℝ ↦ γ (- -t)) = γ := by ext t; simp
  rwa [hpre, hfun] at h'

end GeodesicEquivalences

/-! ### 4. Complete Canonical Witnesses: Lawvere, Discrete $\top$, and Zero Metrics -/

section CanonicalWitnesses

/-! #### 4.1. Lawvere Extended Weak Metric on $\mathbb{R}$ -/

private lemma max_sub_add_max_sub_eq_iff {a b c : ℝ} :
    max (b - a) 0 + max (c - b) 0 = max (c - a) 0 ↔
      (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact Or.inl ⟨hab, hbc⟩
      · push Not at hbc
        have h1 : max (b - a) 0 = b - a := max_eq_left (sub_nonneg.mpr hab)
        have h2 : max (c - b) 0 = 0 := max_eq_right (sub_nonpos.mpr hbc.le)
        rw [h1, h2, add_zero] at h
        rcases le_total a c with hac | hca
        · rw [max_eq_left (sub_nonneg.mpr hac)] at h; linarith
        · rw [max_eq_right (sub_nonpos.mpr hca)] at h
          exact Or.inr ⟨hbc.le, by linarith⟩
    · push Not at hab
      by_cases hcb : c ≤ b
      · exact Or.inr ⟨hcb, hab.le⟩
      · push Not at hcb
        have h1 : max (b - a) 0 = 0 := max_eq_right (sub_nonpos.mpr hab.le)
        have h2 : max (c - b) 0 = c - b := max_eq_left (sub_nonneg.mpr hcb.le)
        rw [h1, h2, zero_add] at h
        rcases le_total a c with hac | hca
        · rw [max_eq_left (sub_nonneg.mpr hac)] at h; linarith
        · rw [max_eq_right (sub_nonpos.mpr hca)] at h; linarith
  · rintro (⟨hab, hbc⟩ | ⟨hcb, hba⟩)
    · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hbc),
        max_eq_left (sub_nonneg.mpr (hab.trans hbc))]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hba), max_eq_right (sub_nonpos.mpr hcb),
        max_eq_right (sub_nonpos.mpr (hcb.trans hba)), add_zero]

/-- Every antitone curve $\gamma : \mathbb{R} \to \mathbb{R}$ on $I \subseteq \mathbb{R}$ is a weak
geodesic for `lawvereEDist` on $I$. -/
theorem isWeakGeodesicOn_lawvereEDist_of_antitoneOn {I : Set ℝ} {γ : ℝ → ℝ}
    (hanti : AntitoneOn γ I) : IsWeakGeodesicOn lawvereEDist I γ := by
  rw [isWeakGeodesicOn_iff]
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
  have hγ₁₂ : γ t₂ ≤ γ t₁ := hanti ht₁ ht₂ h₁₂
  have hγ₂₃ : γ t₃ ≤ γ t₂ := hanti ht₂ ht₃ h₂₃
  rw [lawvereEDist_eq_zero_of_ge hγ₁₂, lawvereEDist_eq_zero_of_ge hγ₂₃,
    lawvereEDist_eq_zero_of_ge (hγ₂₃.trans hγ₁₂), add_zero]

/-- Complete geodesic characterization for `lawvereEDist`: a map $\gamma : \mathbb{R} \to
\mathbb{R}$ is a `lawvereEDist`-weak geodesic on $I \subseteq \mathbb{R}$ if and only if $\gamma$
is either monotone or antitone on $I$. -/
theorem isWeakGeodesicOn_lawvereEDist_iff {I : Set ℝ} {γ : ℝ → ℝ} :
    IsWeakGeodesicOn lawvereEDist I γ ↔ MonotoneOn γ I ∨ AntitoneOn γ I := by
  refine ⟨fun hγ ↦ ?_, fun h ↦ h.elim isWeakGeodesicOn_lawvereEDist_of_monotoneOn
    isWeakGeodesicOn_lawvereEDist_of_antitoneOn⟩
  have hbet : ∀ ⦃x y z : ℝ⦄, x ∈ I → y ∈ I → z ∈ I → x ≤ y → y ≤ z →
      (γ x ≤ γ y ∧ γ y ≤ γ z) ∨ (γ z ≤ γ y ∧ γ y ≤ γ x) := by
    have hlaw : lawvereEDist = fun u v ↦ ENNReal.ofReal (max (v - u) 0) := by
      ext u v; exact lawvereEDist_apply u v
    have hreal : IsWeakGeodesicOn (fun u v ↦ ENNReal.ofReal (max (v - u) 0)) I γ := hlaw ▸ hγ
    rw [isWeakGeodesicOn_ofReal_iff (fun _ _ ↦ le_max_right _ _)] at hreal
    intro x y z hx hy hz hxy hyz
    exact max_sub_add_max_sub_eq_iff.mp (hreal hx hy hz hxy hyz)
  by_cases hanti : AntitoneOn γ I
  · exact Or.inr hanti
  · refine Or.inl ?_
    obtain ⟨u, hu, v, hv, huv, hγuv⟩ : ∃ u ∈ I, ∃ v ∈ I, u ≤ v ∧ γ u < γ v := by
      simpa [AntitoneOn] using hanti
    have hL : ∀ ⦃x y z : ℝ⦄, x ∈ I → y ∈ I → z ∈ I → x ≤ y → y ≤ z → γ x < γ y → γ y ≤ γ z := by
      intro x y z hx hy hz hxy hyz hlt
      rcases hbet hx hy hz hxy hyz with ⟨_, hyz'⟩ | ⟨_, hyx⟩
      · exact hyz'
      · exact absurd hyx hlt.not_ge
    have hR : ∀ ⦃x y z : ℝ⦄, x ∈ I → y ∈ I → z ∈ I → x ≤ y → y ≤ z → γ y < γ z → γ x ≤ γ y := by
      intro x y z hx hy hz hxy hyz hlt
      rcases hbet hx hy hz hxy hyz with ⟨hxy', _⟩ | ⟨hzy, _⟩
      · exact hxy'
      · exact absurd hzy hlt.not_ge
    have hge_u : ∀ ⦃t : ℝ⦄, t ∈ I → u ≤ t → γ u ≤ γ t := by
      intro t ht hut
      rcases le_total t v with htv | hvt
      · rcases hbet hu ht hv hut htv with ⟨hut', _⟩ | ⟨hvt', htu⟩
        · exact hut'
        · exact absurd (hvt'.trans htu) hγuv.not_ge
      · exact hγuv.le.trans (hL hu hv ht huv hvt hγuv)
    have hle_u : ∀ ⦃t : ℝ⦄, t ∈ I → t ≤ u → γ t ≤ γ u :=
      fun _ ht htu ↦ hR ht hu hv htu huv hγuv
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    rcases le_total u t₁ with hut₁ | ht₁u
    · rcases eq_or_lt_of_le (hge_u ht₁ hut₁) with heq | hlt
      · exact heq ▸ hge_u ht₂ (hut₁.trans ht₁₂)
      · exact hL hu ht₁ ht₂ hut₁ ht₁₂ hlt
    · rcases le_total u t₂ with hut₂ | ht₂u
      · exact (hle_u ht₁ ht₁u).trans (hge_u ht₂ hut₂)
      · exact hR ht₁ ht₂ hv ht₁₂ (ht₂u.trans huv) ((hle_u ht₂ ht₂u).trans_lt hγuv)

/-- The open downward rays $\{(-\infty, b) \mid b \in \mathbb{R}\}$ form a topological basis for
the forward topology `forwardETopology lawvereEDist` on $\mathbb{R}$. -/
theorem isTopologicalBasis_forwardETopology_lawvereEDist :
    @TopologicalSpace.IsTopologicalBasis ℝ (forwardETopology lawvereEDist)
      {s : Set ℝ | ∃ b : ℝ, s = Set.Iio b} := by
  have hset : {s : Set ℝ | ∃ b : ℝ, s = Set.Iio b} =
      {B : Set ℝ |
        ∃ (x : ℝ) (r : ℝ≥0∞), 0 < r ∧ r < ⊤ ∧ B = forwardOpenEBall lawvereEDist x r} := by
    ext s
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b - 1, ENNReal.ofReal 1, ENNReal.ofReal_pos.mpr zero_lt_one, ENNReal.ofReal_lt_top,
        ?_⟩
      rw [forwardOpenEBall_lawvereEDist (b - 1) zero_lt_one, sub_add_cancel]
    · rintro ⟨x, r, hr0, hrt, rfl⟩
      refine ⟨x + r.toReal, ?_⟩
      rw [← forwardOpenEBall_lawvereEDist x (ENNReal.toReal_pos hr0.ne' hrt.ne),
        ENNReal.ofReal_toReal hrt.ne]
  rw [hset]
  exact isTopologicalBasis_forwardETopology isWeakEMetric_lawvereEDist

/-- The open upward rays $\{(a, \infty) \mid a \in \mathbb{R}\}$ form a topological basis for the
backward topology `backwardETopology lawvereEDist` on $\mathbb{R}$. -/
theorem isTopologicalBasis_backwardETopology_lawvereEDist :
    @TopologicalSpace.IsTopologicalBasis ℝ (backwardETopology lawvereEDist)
      {s : Set ℝ | ∃ a : ℝ, s = Set.Ioi a} := by
  have hset : {s : Set ℝ | ∃ a : ℝ, s = Set.Ioi a} =
      {B : Set ℝ |
        ∃ (x : ℝ) (r : ℝ≥0∞), 0 < r ∧ r < ⊤ ∧ B = backwardOpenEBall lawvereEDist x r} := by
    ext s
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a + 1, ENNReal.ofReal 1, ENNReal.ofReal_pos.mpr zero_lt_one, ENNReal.ofReal_lt_top,
        ?_⟩
      rw [backwardOpenEBall_lawvereEDist (a + 1) zero_lt_one, add_sub_cancel_right]
    · rintro ⟨x, r, hr0, hrt, rfl⟩
      refine ⟨x - r.toReal, ?_⟩
      rw [← backwardOpenEBall_lawvereEDist x (ENNReal.toReal_pos hr0.ne' hrt.ne),
        ENNReal.ofReal_toReal hrt.ne]
  rw [hset]
  exact isTopologicalBasis_backwardETopology isWeakEMetric_lawvereEDist

/-! #### 4.2. Polymorphic Discrete $\infty$-Metric -/

section DiscreteTop

variable {X : Type*}

/-- Polymorphic discrete $\infty$-metric on $X$, taking value $0$ on the diagonal and $\top$ off
the diagonal. -/
@[expose]
noncomputable def discreteTopEDist {X : Type*} (x y : X) : ℝ≥0∞ :=
  by classical exact if x = y then 0 else ⊤

lemma discreteTopEDist_def (x y : X) :
    discreteTopEDist x y = (by classical exact if x = y then 0 else ⊤) := rfl

@[simp, grind =]
theorem discreteTopEDist_apply [DecidableEq X] (x y : X) :
    discreteTopEDist x y = if x = y then 0 else ⊤ := by
  classical
  simp only [discreteTopEDist]
  split_ifs <;> rfl

@[simp, grind =]
theorem discreteTopEDist_self (x : X) : discreteTopEDist x x = 0 := by
  classical simp [discreteTopEDist]

theorem discreteTopEDist_of_eq {x y : X} (h : x = y) : discreteTopEDist x y = 0 := by
  subst h; exact discreteTopEDist_self x

@[simp, grind =]
theorem discreteTopEDist_of_ne {x y : X} (h : x ≠ y) : discreteTopEDist x y = ⊤ := by
  classical simp [discreteTopEDist, h]

@[simp, grind =]
theorem discreteTopEDist_eq_zero_iff {x y : X} : discreteTopEDist x y = 0 ↔ x = y := by
  classical simp [discreteTopEDist]

@[simp, grind =]
theorem discreteTopEDist_eq_top_iff {x y : X} : discreteTopEDist x y = ⊤ ↔ x ≠ y := by
  classical simp [discreteTopEDist]

/-- On any type $X$, `discreteTopEDist` is an extended weak metric. -/
theorem isWeakEMetric_discreteTopEDist : IsWeakEMetric (discreteTopEDist (X := X)) := by
  rw [isWeakEMetric_iff]
  refine ⟨discreteTopEDist_self, fun x y z ↦ ?_⟩
  classical
  by_cases hxz : x = z
  · simp [hxz]
  · by_cases hxy : x = y
    · subst hxy; simp [hxz]
    · simp [hxy]

/-- On any type $X$, `discreteTopEDist` is symmetric. -/
theorem isSymmetric_discreteTopEDist :
    IsWeakEMetric.IsSymmetric (discreteTopEDist (X := X)) := by
  intro x y
  classical
  simp [discreteTopEDist, eq_comm]

/-- On any type $X$, `discreteTopEDist` is strongly separating. -/
theorem isStronglySeparating_discreteTopEDist :
    IsWeakEMetric.IsStronglySeparating (discreteTopEDist (X := X)) := by
  rw [isWeakEMetric_discreteTopEDist.isStronglySeparating_iff_eq_of_eq_zero]
  intro x y hxy
  exact discreteTopEDist_eq_zero_iff.mp hxy

/-- `discreteTopEDist` on $X$ is everywhere finite if and only if $X$ is a subsingleton. -/
@[grind =]
theorem isFinite_discreteTopEDist_iff :
    IsWeakEMetric.IsFinite (discreteTopEDist (X := X)) ↔ Subsingleton X := by
  rw [IsWeakEMetric.isFinite_iff]
  refine ⟨fun hfin ↦ ⟨fun x y ↦ ?_⟩, fun hsub x y ↦ ?_⟩
  · by_contra hne
    exact (lt_irrefl ⊤) (discreteTopEDist_of_ne hne ▸ hfin x y)
  · rw [Subsingleton.elim x y, discreteTopEDist_self]
    exact ENNReal.zero_lt_top

/-- The forward topology of `discreteTopEDist` on $X$ is the discrete topology $\bot$. -/
@[simp, grind =]
theorem forwardETopology_discreteTopEDist :
    forwardETopology (discreteTopEDist (X := X)) = ⊥ := by
  refine eq_bot_of_singletons_open fun x ↦ isOpen_forwardETopology_iff.mpr fun y hy ↦ ?_
  rw [mem_singleton_iff] at hy
  subst hy
  refine ⟨1, zero_lt_one, ENNReal.one_lt_top, fun z hz ↦ ?_⟩
  rw [mem_forwardOpenEBall] at hz
  rw [mem_singleton_iff]
  by_contra hne
  exact not_top_lt (discreteTopEDist_of_ne (Ne.symm hne) ▸ hz)

/-- The backward topology of `discreteTopEDist` on $X$ is the discrete topology $\bot$. -/
@[simp, grind =]
theorem backwardETopology_discreteTopEDist :
    backwardETopology (discreteTopEDist (X := X)) = ⊥ := by
  rw [← isSymmetric_discreteTopEDist.forwardETopology_eq_backwardETopology,
    forwardETopology_discreteTopEDist]

/-- Geodesic characterization for `discreteTopEDist`: a map $\gamma : \mathbb{R} \to X$ is a
`discreteTopEDist`-weak geodesic on $I \subseteq \mathbb{R}$ if and only if every fiber of $\gamma$
is order-convex in $I$. -/
theorem isWeakGeodesicOn_discreteTopEDist_iff {I : Set ℝ} {γ : ℝ → X} :
    IsWeakGeodesicOn discreteTopEDist I γ ↔
      ∀ x : X, ∀ ⦃t₁ t₂ t₃ : ℝ⦄, t₁ ∈ I → t₂ ∈ I → t₃ ∈ I → t₁ ≤ t₂ → t₂ ≤ t₃ →
        γ t₁ = x → γ t₃ = x → γ t₂ = x := by
  rw [isWeakGeodesicOn_iff]
  constructor
  · intro hγ x t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃ h₁ h₃
    have heq := hγ ht₁ ht₂ ht₃ h₁₂ h₂₃
    rw [h₁, h₃, discreteTopEDist_self, add_eq_zero, discreteTopEDist_eq_zero_iff] at heq
    exact heq.1.symm
  · intro hfib t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃
    classical
    by_cases h13 : γ t₁ = γ t₃
    · have h2 : γ t₂ = γ t₁ := hfib (γ t₁) ht₁ ht₂ ht₃ h₁₂ h₂₃ rfl h13.symm
      simp [h2, ← h13]
    · rw [discreteTopEDist_of_ne h13, ENNReal.add_eq_top, discreteTopEDist_eq_top_iff,
        discreteTopEDist_eq_top_iff]
      by_cases h12 : γ t₁ = γ t₂
      · exact Or.inr (h12 ▸ h13)
      · exact Or.inl h12

/-- On a convex parameter domain $I \subseteq \mathbb{R}$, $\gamma : \mathbb{R} \to X$ is a
`discreteTopEDist`-weak geodesic on $I$ if and only if $I \cap \gamma^{-1}(\{x\})$ is convex for
every $x \in X$. -/
theorem isWeakGeodesicOn_discreteTopEDist_iff_convex {I : Set ℝ} (hI : Convex ℝ I) {γ : ℝ → X} :
    IsWeakGeodesicOn discreteTopEDist I γ ↔ ∀ x : X, Convex ℝ (I ∩ γ ⁻¹' {x}) := by
  rw [isWeakGeodesicOn_discreteTopEDist_iff]
  constructor
  · intro hfib x t₁ ht₁ t₃ ht₃ a b ha hb hab
    have hmem : a • t₁ + b • t₃ ∈ I := hI ht₁.1 ht₃.1 ha hb hab
    refine ⟨hmem, ?_⟩
    rcases le_total t₁ t₃ with h13 | h31
    · have hIcc : a • t₁ + b • t₃ ∈ Set.Icc t₁ t₃ :=
        (convex_Icc t₁ t₃) ⟨le_rfl, h13⟩ ⟨h13, le_rfl⟩ ha hb hab
      exact hfib x ht₁.1 hmem ht₃.1 hIcc.1 hIcc.2 ht₁.2 ht₃.2
    · have hIcc : b • t₃ + a • t₁ ∈ Set.Icc t₃ t₁ :=
        (convex_Icc t₃ t₁) ⟨le_rfl, h31⟩ ⟨h31, le_rfl⟩ hb ha (add_comm a b ▸ hab)
      rw [add_comm (b • t₃) (a • t₁)] at hIcc
      exact hfib x ht₃.1 hmem ht₁.1 hIcc.1 hIcc.2 ht₃.2 ht₁.2
  · intro hconv x t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃ h₁ h₃
    rcases eq_or_lt_of_le (h₁₂.trans h₂₃) with rfl | hlt
    · rw [le_antisymm h₂₃ h₁₂]; exact h₁
    · have hpos : 0 < t₃ - t₁ := sub_pos.mpr hlt
      let b : ℝ := (t₂ - t₁) / (t₃ - t₁)
      let a : ℝ := (t₃ - t₂) / (t₃ - t₁)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂₃) hpos.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h₁₂) hpos.le
      have hab : a + b = 1 := by
        dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
      have hcomb : a • t₁ + b • t₃ = t₂ := by
        change (t₃ - t₂) / (t₃ - t₁) * t₁ + (t₂ - t₁) / (t₃ - t₁) * t₃ = t₂
        field_simp [hpos.ne']
        ring
      have hmem := hconv x ⟨ht₁, h₁⟩ ⟨ht₃, h₃⟩ ha hb hab
      rw [hcomb] at hmem
      exact hmem.2

end DiscreteTop

/-! #### 4.3. Polymorphic Zero Extended Pseudometric -/

section ZeroMetric

variable {X : Type*}

/-- Polymorphic zero extended pseudometric $\delta_0(x, y) = 0$ on $X$. -/
@[expose]
def zeroEDist {X : Type*} : X → X → ℝ≥0∞ :=
  fun _ _ ↦ 0

lemma zeroEDist_def : zeroEDist (X := X) = fun _ _ ↦ 0 := rfl

@[simp, grind =]
lemma zeroEDist_apply (x y : X) : zeroEDist x y = 0 := rfl

/-- On any type $X$, `zeroEDist` is an extended weak metric. -/
theorem isWeakEMetric_zeroEDist : IsWeakEMetric (zeroEDist (X := X)) :=
  isWeakEMetric_iff.mpr ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- On any type $X$, `zeroEDist` is symmetric. -/
theorem isSymmetric_zeroEDist : IsWeakEMetric.IsSymmetric (zeroEDist (X := X)) :=
  fun _ _ ↦ rfl

/-- On any type $X$, `zeroEDist` is everywhere finite. -/
theorem isFinite_zeroEDist : IsWeakEMetric.IsFinite (zeroEDist (X := X)) :=
  fun _ _ ↦ ENNReal.zero_lt_top

/-- `zeroEDist` on $X$ is weakly separating if and only if $X$ is a subsingleton. -/
@[grind =]
theorem isWeaklySeparating_zeroEDist_iff :
    IsWeakEMetric.IsWeaklySeparating (zeroEDist (X := X)) ↔ Subsingleton X := by
  rw [IsWeakEMetric.isWeaklySeparating_iff]
  simp only [zeroEDist_apply, max_self, true_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ @h x y⟩, fun h x y ↦ Subsingleton.elim x y⟩

/-- `zeroEDist` on $X$ is strongly separating if and only if $X$ is a subsingleton. -/
@[grind =]
theorem isStronglySeparating_zeroEDist_iff :
    IsWeakEMetric.IsStronglySeparating (zeroEDist (X := X)) ↔ Subsingleton X := by
  rw [isSymmetric_zeroEDist.isStronglySeparating_iff_isWeaklySeparating,
    isWeaklySeparating_zeroEDist_iff]

/-- The forward topology of `zeroEDist` on $X$ is the indiscrete topology $\top$. -/
@[simp, grind =]
theorem forwardETopology_zeroEDist :
    forwardETopology (zeroEDist (X := X)) = ⊤ := by
  ext U
  rw [isOpen_forwardETopology_iff, TopologicalSpace.isOpen_top_iff]
  constructor
  · intro hU
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · obtain ⟨r, hr0, -, hsub⟩ := hU x hx
      refine Or.inr (Set.eq_univ_of_forall fun y ↦ hsub ?_)
      simpa only [mem_forwardOpenEBall, zeroEDist_apply] using hr0
  · rintro (rfl | rfl)
    · simp
    · intro _ _
      exact ⟨1, zero_lt_one, ENNReal.one_lt_top, Set.subset_univ _⟩

/-- The backward topology of `zeroEDist` on $X$ is the indiscrete topology $\top$. -/
@[simp, grind =]
theorem backwardETopology_zeroEDist :
    backwardETopology (zeroEDist (X := X)) = ⊤ := by
  rw [← isSymmetric_zeroEDist.forwardETopology_eq_backwardETopology, forwardETopology_zeroEDist]

/-- Every curve $\gamma : \mathbb{R} \to X$ is a weak geodesic for `zeroEDist` on any subset
$I \subseteq \mathbb{R}$. -/
theorem isWeakGeodesicOn_zeroEDist (I : Set ℝ) (γ : ℝ → X) :
    IsWeakGeodesicOn zeroEDist I γ := by
  rw [isWeakGeodesicOn_iff]
  intro _ _ _ _ _ _ _ _
  simp

end ZeroMetric

end CanonicalWitnesses

end Metric

end
