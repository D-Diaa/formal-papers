module

public import PaperLib.Geometry.Horofunction.Compactification
public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.MetricSpace.ThompsonCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.StrictConvexSpace

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Pointwise Metric Functionals, Hemi-Metric Horofunctions, Smooth Norms, and Thompson Boundaries

This module extends horofunction compactifications beyond proper metric spaces and symmetric
distances to:

1. **General asymmetric hemi-metrics** (`Metric.IsHemiMetric`): real-valued functions
   $d : X \to X \to \mathbb{R}$ satisfying $d(x, x) = 0$ and $d(x, z) \le d(x, y) + d(y, z)$
   without symmetry or nonnegativity, together with their horofunction map
   `Metric.hemiHorofunction`, Tychonoff compact closure `Metric.HemiHorofunctionClosure`, and
   $1$-Lipschitz-type bounds.
2. **Pointwise horofunctions on arbitrary pseudometric spaces** (`Metric.pointwiseHorofunctionMap`):
   relative compactness in `PointwiseContinuousMap X ℝ` without properness assumptions.
3. **Normed-space metric functionals**: convexity, strict-convexity directional alignment
   (`Metric.eq_smul_of_mem_hemiHorofunctionClosure_norm_of_strictConvexSpace`), and the $C^1$/$C^2$
   smooth-norm gradient limit formula (`Metric.tendsto_norm_sub_norm_of_contDiffAt`).
4. **Finite-dimensional Thompson cone horofunctions**: representation of finite-dimensional
   Thompson metric functionals and boundary horofunctions via `MeasureTheory.erealLog`
   (`Metric.exists_thompsonHorofunction_rep`, `Metric.exists_thompsonBoundaryHorofunction_rep`).

## Main declarations

- `Metric.IsHemiMetric`, `Metric.hemiHorofunction`, `Metric.HemiHorofunctionClosure`,
  `Metric.isCompact_hemiHorofunctionClosure`: hemi-metric horofunctions and Tychonoff compactness.
- `Metric.pointwiseHorofunctionMap`, `Metric.continuous_pointwiseHorofunctionMap`,
  `Metric.isCompact_closure_range_pointwiseHorofunctionMap`: pointwise horofunction compactness.
- `Metric.eq_smul_of_mem_hemiHorofunctionClosure_norm_of_strictConvexSpace`,
  `Metric.tendsto_norm_sub_norm_of_contDiffAt`,
  `Metric.exists_subseq_tendsto_norm_sub_norm_of_contDiffOn`: normed-space horofunction limits.
- `Metric.thompsonUpperDist`, `Metric.thompsonLowerDist`, `Metric.exists_thompsonHorofunction_rep`,
  `Metric.exists_thompsonBoundaryHorofunction_rep`: finite-dimensional Thompson metric functionals.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Metric

/-! ### 1. Hemi-Metrics and Pointwise Horofunction Compactness -/

section HemiMetric

variable {X : Type*}

/-- A binary function $d : X \to X \to \mathbb{R}$ is a *hemi-metric* if $d(x, x) = 0$ for all
$x \in X$ and the oriented triangle inequality $d(x, z) \le d(x, y) + d(y, z)$ holds for all
$x, y, z \in X$. Symmetry and nonnegativity are not assumed. -/
def IsHemiMetric (d : X → X → ℝ) : Prop :=
  (∀ x : X, d x x = 0) ∧ ∀ x y z : X, d x z ≤ d x y + d y z

/-- Definitional expansion of `Metric.IsHemiMetric`. -/
theorem isHemiMetric_def (d : X → X → ℝ) :
    IsHemiMetric d = ((∀ x : X, d x x = 0) ∧ ∀ x y z : X, d x z ≤ d x y + d y z) := rfl

@[simp, grind =]
theorem isHemiMetric_iff {d : X → X → ℝ} :
    IsHemiMetric d ↔ (∀ x : X, d x x = 0) ∧ ∀ x y z : X, d x z ≤ d x y + d y z := Iff.rfl

/-- Reflexivity $d(x, x) = 0$ for a hemi-metric $d$. -/
theorem IsHemiMetric.self {d : X → X → ℝ} (hd : IsHemiMetric d) (x : X) : d x x = 0 := hd.1 x

/-- Oriented triangle inequality $d(x, z) \le d(x, y) + d(y, z)$ for a hemi-metric $d$. -/
theorem IsHemiMetric.triangle {d : X → X → ℝ} (hd : IsHemiMetric d) (x y z : X) :
    d x z ≤ d x y + d y z := hd.2 x y z

/-- Antisymmetric lower bound $-d(x, y) \le d(y, x)$ for a hemi-metric $d$. -/
theorem IsHemiMetric.neg_le_symm {d : X → X → ℝ} (hd : IsHemiMetric d) (x y : X) :
    -d x y ≤ d y x := by
  have h := hd.triangle x y x
  rw [hd.self x] at h
  linarith

/-- Reversing arguments of a hemi-metric yields a hemi-metric. -/
theorem IsHemiMetric.dual {d : X → X → ℝ} (hd : IsHemiMetric d) :
    IsHemiMetric (fun x y ↦ d y x) :=
  ⟨hd.self, fun x y z ↦ (hd.triangle z y x).trans_eq (add_comm _ _)⟩

variable (X) in
/-- Every pseudometric space defines a hemi-metric via `dist`. -/
theorem isHemiMetric_dist [PseudoMetricSpace X] : IsHemiMetric (dist : X → X → ℝ) :=
  ⟨dist_self, dist_triangle⟩

/-- The *hemi-metric horofunction* anchored at $x_0 \in X$ associated with $y \in X$:
$h_y(x) = d(y, x) - d(y, x_0)$. -/
def hemiHorofunction (d : X → X → ℝ) (x₀ y : X) : X → ℝ :=
  fun x ↦ d y x - d y x₀

/-- Definitional expansion of `Metric.hemiHorofunction`. -/
theorem hemiHorofunction_def (d : X → X → ℝ) (x₀ y : X) :
    hemiHorofunction d x₀ y = fun x ↦ d y x - d y x₀ := rfl

@[simp, grind =]
theorem hemiHorofunction_apply (d : X → X → ℝ) (x₀ y x : X) :
    hemiHorofunction d x₀ y x = d y x - d y x₀ := rfl

theorem hemiHorofunction_apply_base (d : X → X → ℝ) (x₀ y : X) :
    hemiHorofunction d x₀ y x₀ = 0 := sub_self _

/-- Pointwise interval bound $h_y(x) \in [-d(x, x_0), d(x_0, x)]$ for a hemi-metric horofunction. -/
theorem hemiHorofunction_mem_Icc {d : X → X → ℝ} (hd : IsHemiMetric d) (x₀ y x : X) :
    hemiHorofunction d x₀ y x ∈ Set.Icc (-d x x₀) (d x₀ x) := by
  rw [Set.mem_Icc, hemiHorofunction_apply]
  constructor
  · have h := hd.triangle y x x₀; linarith
  · have h := hd.triangle y x₀ x; linarith

/-- Oriented $1$-Lipschitz bound $h_y(z) - h_y(x) \le d(x, z)$ for a hemi-metric horofunction. -/
theorem hemiHorofunction_sub_le {d : X → X → ℝ} (hd : IsHemiMetric d) (x₀ y x z : X) :
    hemiHorofunction d x₀ y z - hemiHorofunction d x₀ y x ≤ d x z := by
  simp only [hemiHorofunction_apply]
  have h := hd.triangle y x z
  linarith

/-- Closure of the image of $X$ under `hemiHorofunction d x₀` in the pointwise product topology
`X → ℝ`. -/
def HemiHorofunctionClosure (d : X → X → ℝ) (x₀ : X) : Set (X → ℝ) :=
  closure (Set.range (hemiHorofunction d x₀))

/-- Definitional expansion of `Metric.HemiHorofunctionClosure`. -/
theorem hemiHorofunctionClosure_def (d : X → X → ℝ) (x₀ : X) :
    HemiHorofunctionClosure d x₀ = closure (Set.range (hemiHorofunction d x₀)) := rfl

/-- Membership characterization for `Metric.HemiHorofunctionClosure`. -/
theorem mem_hemiHorofunctionClosure_iff {d : X → X → ℝ} (x₀ : X) (h : X → ℝ) :
    h ∈ HemiHorofunctionClosure d x₀ ↔ h ∈ closure (Set.range (hemiHorofunction d x₀)) := Iff.rfl

/-- Every point horofunction belongs to `Metric.HemiHorofunctionClosure`. -/
theorem hemiHorofunction_mem_closure (d : X → X → ℝ) (x₀ y : X) :
    hemiHorofunction d x₀ y ∈ HemiHorofunctionClosure d x₀ :=
  subset_closure ⟨y, rfl⟩

/-- Every element of `Metric.HemiHorofunctionClosure d x₀` vanishes at the basepoint `x₀`. -/
theorem HemiHorofunctionClosure.apply_base {d : X → X → ℝ} {x₀ : X} {h : X → ℝ}
    (hh : h ∈ HemiHorofunctionClosure d x₀) : h x₀ = 0 := by
  have hclosed : IsClosed {f : X → ℝ | f x₀ = 0} :=
    isClosed_eq (continuous_apply x₀) continuous_const
  exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨y, rfl⟩; exact sub_self _) hh

/-- Pointwise interval bound $h(x) \in [-d(x, x_0), d(x_0, x)]$ for any
$h \in \mathrm{HemiHorofunctionClosure}\,d\,x_0$. -/
theorem HemiHorofunctionClosure.mem_Icc {d : X → X → ℝ} (hd : IsHemiMetric d) {x₀ : X} {h : X → ℝ}
    (hh : h ∈ HemiHorofunctionClosure d x₀) (x : X) :
    h x ∈ Set.Icc (-d x x₀) (d x₀ x) := by
  have hclosed : IsClosed {f : X → ℝ | f x ∈ Set.Icc (-d x x₀) (d x₀ x)} :=
    isClosed_Icc.preimage (continuous_apply x)
  exact hclosed.closure_subset_iff.mpr
    (by rintro _ ⟨y, rfl⟩; exact hemiHorofunction_mem_Icc hd x₀ y x) hh

/-- Oriented $1$-Lipschitz bound $h(z) - h(x) \le d(x, z)$ for any
$h \in \mathrm{HemiHorofunctionClosure}\,d\,x_0$. -/
theorem HemiHorofunctionClosure.sub_le {d : X → X → ℝ} (hd : IsHemiMetric d) {x₀ : X} {h : X → ℝ}
    (hh : h ∈ HemiHorofunctionClosure d x₀) (x z : X) :
    h z - h x ≤ d x z := by
  have hclosed : IsClosed {f : X → ℝ | f z - f x ≤ d x z} :=
    isClosed_le ((continuous_apply z).sub (continuous_apply x)) continuous_const
  exact hclosed.closure_subset_iff.mpr
    (by rintro _ ⟨y, rfl⟩; exact hemiHorofunction_sub_le hd x₀ y x z) hh

/-- **Tychonoff compactness of hemi-metric horofunctions**: for any hemi-metric $d$ on $X$ and
basepoint $x_0 \in X$, `HemiHorofunctionClosure d x₀` is compact in the product topology `X → ℝ`. -/
theorem isCompact_hemiHorofunctionClosure {d : X → X → ℝ} (hd : IsHemiMetric d) (x₀ : X) :
    IsCompact (HemiHorofunctionClosure d x₀) := by
  let box : Set (X → ℝ) := Set.univ.pi fun x ↦ Set.Icc (-d x x₀) (d x₀ x)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : HemiHorofunctionClosure d x₀ ⊆ box := fun h hh x _ ↦
    HemiHorofunctionClosure.mem_Icc hd hh x
  exact hbox_compact.of_isClosed_subset isClosed_closure hsub

/-- Any pointwise limit of hemi-metric horofunctions lies in `Metric.HemiHorofunctionClosure`. -/
theorem HemiHorofunctionClosure.of_tendsto {d : X → X → ℝ} {x₀ : X} {y : ℕ → X} {h : X → ℝ}
    (htend : ∀ x : X, Tendsto (fun n ↦ hemiHorofunction d x₀ (y n) x) atTop (𝓝 (h x))) :
    h ∈ HemiHorofunctionClosure d x₀ :=
  mem_closure_of_tendsto (tendsto_pi_nhds.mpr htend) (Eventually.of_forall fun n ↦ ⟨y n, rfl⟩)

end HemiMetric

section PointwiseCompactification

variable {X : Type*} [PseudoMetricSpace X]

/-- The horofunction map into `PointwiseContinuousMap X ℝ`, sending $y \in X$ to
$x \mapsto d(x, y) - d(b, y)$ equipped with the topology of pointwise convergence. -/
def pointwiseHorofunctionMap (b y : X) : PointwiseContinuousMap X ℝ :=
  PointwiseContinuousMap.ofContinuousMap (horofunctionMap b y)

/-- Definitional expansion of `Metric.pointwiseHorofunctionMap`. -/
theorem pointwiseHorofunctionMap_def (b y : X) :
    pointwiseHorofunctionMap b y =
      PointwiseContinuousMap.ofContinuousMap (horofunctionMap b y) := rfl

@[simp, grind =]
theorem pointwiseHorofunctionMap_apply (b y x : X) :
    pointwiseHorofunctionMap b y x = dist x y - dist b y := rfl

/-- `pointwiseHorofunctionMap b : X → PointwiseContinuousMap X ℝ` is continuous on any
pseudometric space $X$. -/
@[continuity, fun_prop]
theorem continuous_pointwiseHorofunctionMap (b : X) :
    Continuous (pointwiseHorofunctionMap b) := by
  rw [PointwiseContinuousMap.continuous_iff_forall_eval]
  intro x
  have h1 : Continuous (fun y : X ↦ dist x y) := continuous_const.dist continuous_id'
  have h2 : Continuous (fun y : X ↦ dist b y) := continuous_const.dist continuous_id'
  exact h1.sub h2

/-- **Pointwise Tychonoff compactness without properness**: on any pseudometric space $X$, the
closure of `Set.range (pointwiseHorofunctionMap b)` is compact in `PointwiseContinuousMap X ℝ`. -/
theorem isCompact_closure_range_pointwiseHorofunctionMap (b : X) :
    IsCompact (closure (Set.range (pointwiseHorofunctionMap b))) := by
  let K : Set (X → ℝ) := closure (Set.range (fun y : X ↦ (pointwiseHorofunctionMap b y : X → ℝ)))
  have himg : IsCompact K := by
    have heq : (fun y : X ↦ (pointwiseHorofunctionMap b y : X → ℝ)) =
        hemiHorofunction (dist : X → X → ℝ) b := by
      ext y x; simp [dist_comm]
    dsimp only [K]
    rw [heq]
    exact isCompact_hemiHorofunctionClosure (isHemiMetric_dist X) b
  have hcont_lip : IsClosed {f : X → ℝ | ∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ dist x₁ x₂} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦
      isClosed_le (continuous_abs.comp ((continuous_apply x₁).sub (continuous_apply x₂)))
        continuous_const
  have himg_eq : (DFunLike.coe : PointwiseContinuousMap X ℝ → (X → ℝ)) ''
      closure (Set.range (pointwiseHorofunctionMap b)) = K := by
    refine le_antisymm ?_ ?_
    · refine (image_closure_subset_closure_image
        PointwiseContinuousMap.continuous_coeFn).trans_eq ?_
      congr 1; ext f; simp
    · intro f hf
      have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        have happly := hcont_lip.closure_subset_iff.mpr (by
          rintro _ ⟨y, rfl⟩ z₁ z₂
          simpa [Real.dist_eq] using abs_dist_sub_le z₁ z₂ y) hf x₁ x₂
        simpa [Real.dist_eq] using happly
      let g : PointwiseContinuousMap X ℝ :=
        PointwiseContinuousMap.ofContinuousMap ⟨f, hlip.continuous⟩
      refine ⟨g, ?_, rfl⟩
      rw [PointwiseContinuousMap.isInducing_coeFn.closure_eq_preimage_closure_image,
        ← Set.range_comp]
      exact hf
  exact PointwiseContinuousMap.isEmbedding_coeFn.isCompact_iff.mpr (himg_eq ▸ himg)

/-- Every sequence in a pseudometric space $X$ admits a cluster point in the pointwise horofunction
compactification `closure (Set.range (pointwiseHorofunctionMap b))`. -/
theorem exists_clusterPt_pointwiseHorofunctionMap (b : X) (y : ℕ → X) :
    ∃ h ∈ closure (Set.range (pointwiseHorofunctionMap b)),
      ClusterPt h (Filter.map (fun n ↦ pointwiseHorofunctionMap b (y n)) atTop) := by
  have hmem : ∀ᶠ n in atTop,
      pointwiseHorofunctionMap b (y n) ∈ closure (Set.range (pointwiseHorofunctionMap b)) :=
    Eventually.of_forall fun n ↦ subset_closure ⟨y n, rfl⟩
  exact (isCompact_closure_range_pointwiseHorofunctionMap b).exists_clusterPt
    (Filter.le_principal_iff.mpr hmem)

end PointwiseCompactification

/-! ### 2. Normed-Space Horofunctions: Strict Convexity and Smooth Norms -/

section NormedHorofunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every element of `HemiHorofunctionClosure (dist : E → E → ℝ) 0` is convex on `ℝ`. -/
theorem convexOn_of_mem_hemiHorofunctionClosure_norm {h : E → ℝ}
    (hh : h ∈ HemiHorofunctionClosure (dist : E → E → ℝ) 0) :
    ConvexOn ℝ Set.univ h := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hclosed : IsClosed {f : E → ℝ | f (a • x + b • y) ≤ a * f x + b * f y} :=
    isClosed_le (continuous_apply _)
      ((continuous_const.mul (continuous_apply x)).add (continuous_const.mul (continuous_apply y)))
  refine hclosed.closure_subset_iff.mpr (fun _ (hz : _ ∈ Set.range _) ↦ ?_) hh
  rcases hz with ⟨z, rfl⟩
  simp only [Set.mem_ofPred_eq, hemiHorofunction_apply, dist_eq_norm, sub_zero]
  have hcomb : z - (a • x + b • y) = a • (z - x) + b • (z - y) := by
    calc z - (a • x + b • y) = (a + b) • z - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (z - x) + b • (z - y) := by
        simp only [add_smul, smul_sub]; abel
  have hle : ‖z - (a • x + b • y)‖ ≤ a * ‖z - x‖ + b * ‖z - y‖ := by
    rw [hcomb]
    exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hlin : (a + b) * ‖z‖ = a * ‖z‖ + b * ‖z‖ := add_mul a b ‖z‖
  rw [hab, one_mul] at hlin
  rw [sub_le_iff_le_add]
  linarith

omit [NormedSpace ℝ E] in
/-- Every element of `HemiHorofunctionClosure (dist : E → E → ℝ) 0` is $1$-Lipschitz. -/
theorem lipschitzWith_one_of_mem_hemiHorofunctionClosure_norm {h : E → ℝ}
    (hh : h ∈ HemiHorofunctionClosure (dist : E → E → ℝ) 0) :
    LipschitzWith 1 h := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  constructor
  · have h1 := HemiHorofunctionClosure.sub_le (isHemiMetric_dist E) hh y x
    simpa only [dist_comm y x] using h1
  · exact HemiHorofunctionClosure.sub_le (isHemiMetric_dist E) hh x y

/-- **Strict-convexity directional alignment**: in a strictly convex normed space $E$, if
$h \in \mathrm{HemiHorofunctionClosure}(\mathrm{dist}, 0)$ satisfies $h(w) \le -1$ at a unit vector
$w$ ($\|w\| = 1$), then any vector $v \in E$ with $\|v\| \le \lambda$ and $h(v) \le -\lambda$ for
$\lambda > 0$ must equal $\lambda \cdot w$. -/
theorem eq_smul_of_mem_hemiHorofunctionClosure_norm_of_strictConvexSpace
    [StrictConvexSpace ℝ E] {h : E → ℝ}
    (hh : h ∈ HemiHorofunctionClosure (dist : E → E → ℝ) 0)
    {w : E} (hw_norm : ‖w‖ = 1) (hw_h : h w ≤ -1)
    {v : E} {r : ℝ} (hr : 0 < r) (hv_norm : ‖v‖ ≤ r) (hv_h : h v ≤ -r) :
    v = r • w := by
  have hconv := convexOn_of_mem_hemiHorofunctionClosure_norm hh
  have h0 : h 0 = 0 := HemiHorofunctionClosure.apply_base hh
  rcases le_total r 1 with hr1 | hr1
  · set wr : E := r • w
    have hwr_norm : ‖wr‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one]
    have hwr_h : h wr ≤ -r := by
      have hwr_eq : wr = r • w + (1 - r) • (0 : E) := by simp [wr]
      have hcv := hconv.2 (Set.mem_univ w) (Set.mem_univ (0 : E)) hr.le (sub_nonneg.mpr hr1)
        (add_sub_cancel r 1)
      simp only [smul_eq_mul] at hcv
      rw [← hwr_eq, h0, mul_zero, add_zero] at hcv
      exact hcv.trans (by nlinarith)
    by_contra hne
    have hlt : ‖(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • wr‖ < r :=
      norm_combo_lt_of_ne hv_norm hwr_norm hne (by positivity) (by positivity) (by norm_num)
    have hlower :
        -‖(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • wr‖ ≤ h ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • wr) := by
      have hm := HemiHorofunctionClosure.mem_Icc (isHemiMetric_dist E) hh
        ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • wr)
      simpa [dist_zero_right] using hm.1
    have hupper :
        h ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • wr) ≤ (1 / 2 : ℝ) * h v + (1 / 2 : ℝ) * h wr := by
      simpa [smul_eq_mul] using
        hconv.2 (Set.mem_univ v) (Set.mem_univ wr) (by positivity) (by positivity) (by norm_num)
    linarith
  · set u : E := r⁻¹ • v
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
      simpa using hv_norm
    have hu_h : h u ≤ -1 := by
      have hu_eq : u = r⁻¹ • v + (1 - r⁻¹) • (0 : E) := by simp [u]
      have hinv1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have hcv := hconv.2 (Set.mem_univ v) (Set.mem_univ (0 : E)) (inv_nonneg.mpr hr.le)
        (sub_nonneg.mpr hinv1) (add_sub_cancel r⁻¹ 1)
      simp only [smul_eq_mul] at hcv
      rw [← hu_eq, h0, mul_zero, add_zero] at hcv
      have hmul : r⁻¹ * h v ≤ r⁻¹ * (-r) :=
        mul_le_mul_of_nonneg_left hv_h (inv_nonneg.mpr hr.le)
      rw [mul_neg, inv_mul_cancel₀ hr.ne'] at hmul
      exact hcv.trans hmul
    have huw : u = w := by
      by_contra hne
      have hlt : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w‖ < 1 :=
        norm_combo_lt_of_ne hu_norm hw_norm.le hne (by positivity) (by positivity) (by norm_num)
      have hlower :
          -‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w‖ ≤ h ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) := by
        have hm := HemiHorofunctionClosure.mem_Icc (isHemiMetric_dist E) hh
          ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w)
        simpa [dist_zero_right] using hm.1
      have hupper :
          h ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) ≤ (1 / 2 : ℝ) * h u + (1 / 2 : ℝ) * h w := by
        simpa [smul_eq_mul] using
          hconv.2 (Set.mem_univ u) (Set.mem_univ w) (by positivity) (by positivity) (by norm_num)
      linarith
    calc v = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
      _ = r • w := by rw [huw]

/-- **Smooth norm horofunction limit**: if the norm `‖·‖ : E → ℝ` is $C^1$ (in particular $C^2$)
at a unit vector $w$ ($\|w\| = 1$), and $y_n \in E$ satisfies $\|y_n\| \to \infty$ with
$\|y_n\|^{-1} y_n \to w$, then for every $x \in E$,
$\lim_{n \to \infty} (\|y_n - x\| - \|y_n\|) = -\mathrm{fderiv}\,\mathbb{R}\,\|\cdot\|\,w\,x$. -/
theorem tendsto_norm_sub_norm_of_contDiffAt
    {w : E} (_hw_norm : ‖w‖ = 1)
    (hsmooth : ContDiffAt ℝ 1 (norm : E → ℝ) w)
    {y : ℕ → E} (hy_norm : Tendsto (fun n ↦ ‖y n‖) atTop atTop)
    (hy_dir : Tendsto (fun n ↦ ‖y n‖⁻¹ • y n) atTop (𝓝 w)) (x : E) :
    Tendsto (fun n ↦ ‖y n - x‖ - ‖y n‖) atTop (𝓝 (-fderiv ℝ (norm : E → ℝ) w x)) := by
  have hstrict : HasStrictFDerivAt (norm : E → ℝ) (fderiv ℝ (norm : E → ℝ) w) w :=
    hsmooth.hasStrictFDerivAt_fderiv one_ne_zero
  have ht_pos : ∀ᶠ n in atTop, 0 < ‖y n‖ := hy_norm.eventually (eventually_gt_atTop 0)
  have ht_inv : Tendsto (fun n ↦ ‖y n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hy_norm
  have h_a : Tendsto (fun n ↦ ‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x) atTop (𝓝 w) := by
    simpa using hy_dir.sub (ht_inv.smul_const x)
  have h_b : Tendsto (fun n ↦ ‖y n‖⁻¹ • y n) atTop (𝓝 w) := hy_dir
  have h_prod : Tendsto (fun n ↦ (‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x, ‖y n‖⁻¹ • y n))
      atTop (𝓝 ((w, w) : E × E)) := by
    rw [nhds_prod_eq]
    exact h_a.prodMk h_b
  have hlo := hstrict.isLittleO.comp_tendsto h_prod
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (‖x‖ + 1)
  have hδ : 0 < δ := by positivity
  have hbound : ∀ᶠ n in atTop,
      ‖‖‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x‖ - ‖‖y n‖⁻¹ • y n‖ -
        fderiv ℝ (norm : E → ℝ) w ((‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x) - ‖y n‖⁻¹ • y n)‖ ≤
      δ * ‖(‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x) - ‖y n‖⁻¹ • y n‖ :=
    hlo.bound hδ
  filter_upwards [ht_pos, hbound] with n hn hbn
  have hsub : (‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x) - ‖y n‖⁻¹ • y n = -‖y n‖⁻¹ • x := by
    rw [sub_sub_cancel_left, neg_smul]
  have hnorm_sub : ‖-‖y n‖⁻¹ • x‖ = ‖y n‖⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hn)]
  rw [hsub, hnorm_sub] at hbn
  have hnorm1 : ‖‖y n‖⁻¹ • y n - ‖y n‖⁻¹ • x‖ = ‖y n‖⁻¹ * ‖y n - x‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  have hnorm2 : ‖‖y n‖⁻¹ • y n‖ = ‖y n‖⁻¹ * ‖y n‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  have hmap : fderiv ℝ (norm : E → ℝ) w (-‖y n‖⁻¹ • x) =
      -‖y n‖⁻¹ * fderiv ℝ (norm : E → ℝ) w x := by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hnorm1, hnorm2, hmap, Real.norm_eq_abs] at hbn
  have hdiff : (‖y n - x‖ - ‖y n‖) - (-fderiv ℝ (norm : E → ℝ) w x) =
      ‖y n‖ * (‖y n‖⁻¹ * ‖y n - x‖ - ‖y n‖⁻¹ * ‖y n‖ -
        (-‖y n‖⁻¹ * fderiv ℝ (norm : E → ℝ) w x)) := by
    field_simp [hn.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hn]
  calc ‖y n‖ * |‖y n‖⁻¹ * ‖y n - x‖ - ‖y n‖⁻¹ * ‖y n‖ -
          (-‖y n‖⁻¹ * fderiv ℝ (norm : E → ℝ) w x)|
      ≤ ‖y n‖ * (δ * (‖y n‖⁻¹ * ‖x‖)) := mul_le_mul_of_nonneg_left hbn hn.le
    _ = δ * ‖x‖ := by field_simp [hn.ne']
    _ < ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

/-- **Sequential smooth-norm horofunction extraction** in finite-dimensional spaces: if `E` is
finite-dimensional and the norm is $C^1$ (in particular $C^2$) on `E \ {0}`, any sequence
`‖y n‖ → ∞` has a subsequence converging pointwise to `-fderiv ℝ (norm : E → ℝ) w` for some
unit vector `w` (`‖w‖ = 1`). -/
theorem exists_subseq_tendsto_norm_sub_norm_of_contDiffOn
    [FiniteDimensional ℝ E]
    (hsmooth : ContDiffOn ℝ 1 (norm : E → ℝ) {z : E | z ≠ 0})
    {y : ℕ → E} (hy_norm : Tendsto (fun n ↦ ‖y n‖) atTop atTop) :
    ∃ (w : E) (φ : ℕ → ℕ), ‖w‖ = 1 ∧ StrictMono φ ∧
      ∀ x : E, Tendsto (fun k ↦ ‖y (φ k) - x‖ - ‖y (φ k)‖) atTop
        (𝓝 (-fderiv ℝ (norm : E → ℝ) w x)) := by
  have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hmem : ∀ᶠ n in atTop, ‖y n‖⁻¹ • y n ∈ Metric.sphere (0 : E) 1 := by
    filter_upwards [hy_norm.eventually (eventually_gt_atTop 0)] with n hn
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmem
  obtain ⟨w, hw_mem, ψ, hψ_mono, hψ_lim⟩ :=
    hsphere.isSeqCompact (fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_mem
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
  have hcont : ContDiffAt ℝ 1 (norm : E → ℝ) w :=
    hsmooth.contDiffAt (isOpen_ne.mem_nhds hw_ne)
  refine ⟨w, fun k ↦ ψ k + N₀, hw_norm, hψ_mono.add_const N₀, fun x ↦ ?_⟩
  exact tendsto_norm_sub_norm_of_contDiffAt hw_norm hcont
    (hy_norm.comp (hψ_mono.add_const N₀).tendsto_atTop) hψ_lim x

end NormedHorofunction

/-! ### 3. Finite-Dimensional Thompson Cone Horofunctions -/

section ThompsonBoundary

/-- One-sided upper Thompson logarithmic ratio $d_1(x, y) = \log \sup_i (x_i / y_i)$ on
`Fin m → ℝ`. Guarded on `PosOrthant (Fin m)` for $m \ge 1$. -/
noncomputable def thompsonUpperDist {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  logSupRatio x y Set.univ

/-- One-sided lower Thompson logarithmic ratio $d_2(x, y) = \log \sup_i (y_i / x_i)$ on
`Fin m → ℝ`. Guarded on `PosOrthant (Fin m)` for $m \ge 1$. -/
noncomputable def thompsonLowerDist {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  logSupRatio y x Set.univ

/-- Definitional expansion of `Metric.thompsonUpperDist`. -/
theorem thompsonUpperDist_def {m : ℕ} (x y : Fin m → ℝ) :
    thompsonUpperDist x y = logSupRatio x y Set.univ := rfl

/-- Definitional expansion of `Metric.thompsonLowerDist`. -/
theorem thompsonLowerDist_def {m : ℕ} (x y : Fin m → ℝ) :
    thompsonLowerDist x y = logSupRatio y x Set.univ := rfl

/-- Symmetry decomposition $d_T(x, y) = \max(d_1(x, y), d_2(x, y))$ for the Thompson metric. -/
theorem thompsonDist_eq_max_thompsonUpperDist_thompsonLowerDist {m : ℕ} (x y : Fin m → ℝ) :
    thompsonDist x y = max (thompsonUpperDist x y) (thompsonLowerDist x y) := by
  rw [thompsonDist_def, symLogSupRatio_eq_max_logSupRatio, thompsonUpperDist_def,
    thompsonLowerDist_def]

/-- `Metric.thompsonUpperDist` defines a hemi-metric on `PosOrthant (Fin m)` for $m \ge 1$. -/
theorem isHemiMetric_thompsonUpperDist {m : ℕ} (hm : 0 < m) :
    IsHemiMetric (fun x y : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦
      thompsonUpperDist x.1 y.1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_⟩
  · have hratio : ratioSet x.1 x.1 Set.univ = {1} := by
      ext r; simp only [ratioSet_def, Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; exact div_self (x.2 i).ne'
      · rintro rfl; exact ⟨⟨0, hm⟩, div_self (x.2 _).ne'⟩
    change thompsonUpperDist x.1 x.1 = 0
    rw [thompsonUpperDist_def, logSupRatio_def, supRatio_def, hratio, csSup_singleton, Real.log_one]
  · refine logSupRatio_triangle Set.univ_nonempty
      (fun i _ ↦ x.2 i) (fun i _ ↦ y.2 i) (fun i _ ↦ z.2 i) ?_ ?_
    · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x.1 i / y.1 i), ?_⟩
      rintro r ⟨i, _, rfl⟩
      exact Finset.le_sup' (fun i ↦ x.1 i / y.1 i) (Finset.mem_univ i)
    · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y.1 i / z.1 i), ?_⟩
      rintro r ⟨i, _, rfl⟩
      exact Finset.le_sup' (fun i ↦ y.1 i / z.1 i) (Finset.mem_univ i)

/-- `Metric.thompsonLowerDist` defines a hemi-metric on `PosOrthant (Fin m)` for $m \ge 1$. -/
theorem isHemiMetric_thompsonLowerDist {m : ℕ} (hm : 0 < m) :
    IsHemiMetric (fun x y : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦
      thompsonLowerDist x.1 y.1) :=
  (isHemiMetric_thompsonUpperDist hm).dual

private lemma isOpen_preimage_const_add_erealLog_Ioi (c : ℝ) (a : EReal) :
    IsOpen ((fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Ioi a) := by
  induction a using EReal.rec with
  | bot =>
    have hset : (fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Ioi (⊥ : EReal) =
        Set.Ioi (0 : ℝ) := by
      ext t
      by_cases ht : t ≤ 0
      · simp [erealLog_of_nonpos ht, ht]
      · have ht_pos : 0 < t := lt_of_not_ge ht
        simp [erealLog_of_pos ht_pos, ← EReal.coe_add, ht_pos, EReal.bot_lt_coe]
    rw [hset]
    exact isOpen_Ioi
  | coe r =>
    have hset : (fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Ioi (r : EReal) =
        Set.Ioi (Real.exp (r - c)) := by
      ext t
      by_cases ht : t ≤ 0
      · have hnot : ¬ Real.exp (r - c) < t := not_lt_of_ge (ht.trans (Real.exp_pos _).le)
        simp [erealLog_of_nonpos ht, hnot]
      · have ht_pos : 0 < t := lt_of_not_ge ht
        simp only [Set.mem_preimage, Set.mem_Ioi, erealLog_of_pos ht_pos, ← EReal.coe_add,
          EReal.coe_lt_coe_iff]
        constructor
        · intro hlt
          have h1 : r - c < Real.log t := by linarith
          simpa [Real.exp_log ht_pos] using Real.exp_lt_exp.mpr h1
        · intro hlt
          have h1 : r - c < Real.log t := by
            simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (r - c)) hlt
          linarith
    rw [hset]
    exact isOpen_Ioi
  | top =>
    have hset : (fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by
      ext t
      simp
    rw [hset]
    exact isOpen_empty

private lemma isOpen_preimage_const_add_erealLog_Iio (c : ℝ) (a : EReal) :
    IsOpen ((fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Iio a) := by
  induction a using EReal.rec with
  | bot =>
    have hset : (fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Iio (⊥ : EReal) = ∅ := by
      ext t; simp
    rw [hset]
    exact isOpen_empty
  | coe r =>
    have hset : (fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Iio (r : EReal) =
        Set.Iio (Real.exp (r - c)) := by
      ext t
      by_cases ht : t ≤ 0
      · have hlt : t < Real.exp (r - c) := lt_of_le_of_lt ht (Real.exp_pos _)
        simp [erealLog_of_nonpos ht, hlt, EReal.bot_lt_coe]
      · have ht_pos : 0 < t := lt_of_not_ge ht
        simp only [Set.mem_preimage, Set.mem_Iio, erealLog_of_pos ht_pos, ← EReal.coe_add,
          EReal.coe_lt_coe_iff]
        constructor
        · intro hlt
          have h1 : Real.log t < r - c := by linarith
          simpa [Real.exp_log ht_pos] using Real.exp_lt_exp.mpr h1
        · intro hlt
          have h1 : Real.log t < r - c := by
            simpa [Real.log_exp] using Real.log_lt_log ht_pos hlt
          linarith
    rw [hset]
    exact isOpen_Iio
  | top =>
    have hset : (fun t : ℝ ↦ (c : EReal) + erealLog t) ⁻¹' Set.Iio (⊤ : EReal) = Set.univ := by
      ext t
      by_cases ht : t ≤ 0
      · simp [erealLog_of_nonpos ht]
      · have ht_pos : 0 < t := lt_of_not_ge ht
        simp [erealLog_of_pos ht_pos, ← EReal.coe_add, EReal.coe_lt_top]
    rw [hset]
    exact isOpen_univ

private lemma continuous_const_add_erealLog (c : ℝ) :
    Continuous (fun t : ℝ ↦ (c : EReal) + erealLog t) := by
  rw [OrderTopology.topology_eq_generate_intervals (α := EReal), continuous_generateFrom_iff]
  rintro s ⟨a, rfl | rfl⟩
  · exact isOpen_preimage_const_add_erealLog_Ioi c a
  · exact isOpen_preimage_const_add_erealLog_Iio c a

private lemma erealLog_sub_coe (t c : ℝ) :
    erealLog t - (c : EReal) = ((-c : ℝ) : EReal) + erealLog t := by
  by_cases ht : t ≤ 0
  · simp [erealLog_of_nonpos ht, sub_eq_add_neg]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    simp only [erealLog_of_pos ht_pos, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1; ring

private lemma thompsonUpperDist_eq_sup' {m : ℕ} (hm : 0 < m)
    {x y : Fin m → ℝ} (hx : x ∈ PosOrthant (Fin m)) (hy : y ∈ PosOrthant (Fin m)) :
    thompsonUpperDist x y =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ Real.log (x i / y i)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [thompsonUpperDist_def, logSupRatio_def, supRatio_def]
  set M := Finset.univ.sup' hne (fun i ↦ x i / y i)
  have hsSup : sSup (ratioSet x y Set.univ) = M := by
    refine le_antisymm (csSup_le (Set.univ_nonempty.image _) ?_) (Finset.sup'_le hne _ fun i _ ↦ ?_)
    · rintro _ ⟨i, _, rfl⟩; exact Finset.le_sup' (fun j ↦ x j / y j) (Finset.mem_univ i)
    · refine le_csSup ⟨M, ?_⟩ ⟨i, Set.mem_univ i, rfl⟩
      rintro _ ⟨j, _, rfl⟩
      exact Finset.le_sup' (fun k ↦ x k / y k) (Finset.mem_univ j)
  rw [hsSup]
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦
    Real.log_le_log (div_pos (hx i) (hy i))
      (Finset.le_sup' (fun j ↦ x j / y j) (Finset.mem_univ i)))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ x i / y i)
  change Real.log (Finset.univ.sup' hne fun i ↦ x i / y i) ≤ _
  rw [hi₀]
  exact Finset.le_sup' (fun i ↦ Real.log (x i / y i)) (Finset.mem_univ i₀)

private lemma continuous_finset_sup' {α ι β : Type*} [TopologicalSpace α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (f · a)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf i (Finset.mem_singleton_self i)
    · have hci : Continuous (f i) := hf i (Finset.mem_insert_self i t)
      have hct : Continuous (fun a ↦ t.sup' ht (f · a)) :=
        ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have heq : (fun a ↦ (insert i t).sup' hs (f · a)) =
          fun a ↦ max (f i a) (t.sup' ht (f · a)) := by
        ext a; exact Finset.sup'_insert ht (f · a)
      rw [heq]
      exact hci.max hct

private lemma thompson_hemiHorofunction_coe_eq {m : ℕ} (hm : 0 < m)
    (y x : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)}) :
    ((hemiHorofunction
      (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
      ⟨1, one_mem_posOrthant⟩ y x : ℝ) : EReal) =
      max
        (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦
          (Real.log (x.1 i) : EReal) +
            erealLog (Real.exp (-Real.log (y.1 i) - thompsonDist y.1 1))))
        (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦
          erealLog (Real.exp (Real.log (y.1 i) - thompsonDist y.1 1)) -
            (Real.log (x.1 i) : EReal))) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set D := thompsonDist y.1 1
  have hdyx : thompsonDist y.1 x.1 =
      max (thompsonUpperDist x.1 y.1) (thompsonUpperDist y.1 x.1) := by
    rw [thompsonDist_comm, thompsonDist_eq_max_thompsonUpperDist_thompsonLowerDist]
    rfl
  have hup1 : thompsonUpperDist x.1 y.1 =
      Finset.univ.sup' hne (fun i ↦ Real.log (x.1 i) - Real.log (y.1 i)) := by
    rw [thompsonUpperDist_eq_sup' hm x.2 y.2]
    refine Finset.sup'_congr hne rfl fun i _ ↦ Real.log_div (x.2 i).ne' (y.2 i).ne'
  have hup2 : thompsonUpperDist y.1 x.1 =
      Finset.univ.sup' hne (fun i ↦ Real.log (y.1 i) - Real.log (x.1 i)) := by
    rw [thompsonUpperDist_eq_sup' hm y.2 x.2]
    refine Finset.sup'_congr hne rfl fun i _ ↦ Real.log_div (y.2 i).ne' (x.2 i).ne'
  have hmax_sub : ∀ a b c : ℝ, max a b - c = max (a - c) (b - c) := fun a b c ↦ by
    rcases le_total a b with h | h <;> simp [h]
  have hsup_sub : ∀ (f : Fin m → ℝ) (c : ℝ),
      Finset.univ.sup' hne f - c = Finset.univ.sup' hne (fun i ↦ f i - c) := fun f c ↦ by
    refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦
      sub_le_sub_right (Finset.le_sup' f (Finset.mem_univ i)) c)
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [← sub_le_iff_le_add]
    exact Finset.le_sup' (fun j ↦ f j - c) (Finset.mem_univ i)
  have hcoe_sup : ∀ (f : Fin m → ℝ),
      ((Finset.univ.sup' hne f : ℝ) : EReal) = Finset.univ.sup' hne (fun i ↦ (f i : EReal)) := by
    intro f
    refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦
      EReal.coe_le_coe_iff.mpr (Finset.le_sup' f (Finset.mem_univ i)))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne f
    rw [hi₀]
    exact Finset.le_sup' (fun i ↦ (f i : EReal)) (Finset.mem_univ i₀)
  have hreal : hemiHorofunction
      (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
      ⟨1, one_mem_posOrthant⟩ y x =
      max
        (Finset.univ.sup' hne (fun i ↦ Real.log (x.1 i) + (-Real.log (y.1 i) - D)))
        (Finset.univ.sup' hne (fun i ↦ (Real.log (y.1 i) - D) - Real.log (x.1 i))) := by
    change thompsonDist y.1 x.1 - D = _
    rw [hdyx, hup1, hup2, hmax_sub, hsup_sub, hsup_sub]
    congr 1
    · refine Finset.sup'_congr hne rfl fun i _ ↦ by ring
    · refine Finset.sup'_congr hne rfl fun i _ ↦ by ring
  rw [hreal, EReal.coe_strictMono.monotone.map_max, hcoe_sup, hcoe_sup]
  congr 1
  · refine Finset.sup'_congr hne rfl fun i _ ↦ ?_
    simp [D, erealLog_of_pos (Real.exp_pos _), Real.log_exp]
  · refine Finset.sup'_congr hne rfl fun i _ ↦ ?_
    simp [D, erealLog_of_pos (Real.exp_pos _), Real.log_exp]

private lemma thompson_unit_coeffs_mem_and_sup {m : ℕ} (hm : 0 < m)
    (y : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)}) :
    (∀ i, Real.exp (-Real.log (y.1 i) - thompsonDist y.1 1) ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, Real.exp (Real.log (y.1 i) - thompsonDist y.1 1) ∈ Set.Icc (0 : ℝ) 1) ∧
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ max
      (Real.exp (-Real.log (y.1 i) - thompsonDist y.1 1))
      (Real.exp (Real.log (y.1 i) - thompsonDist y.1 1))) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set D := thompsonDist y.1 1
  have hD_sup : D = Finset.univ.sup' hne (fun i ↦ |Real.log (y.1 i)|) := by
    have h1 := thompsonDist_eq_sup'_abs_log y.2 one_mem_posOrthant
    refine h1.trans (Finset.sup'_congr hne rfl fun i _ ↦ by simp)
  have hlog_bound : ∀ i, |Real.log (y.1 i)| ≤ D := fun i ↦
    hD_sup ▸ Finset.le_sup' (fun j ↦ |Real.log (y.1 j)|) (Finset.mem_univ i)
  refine ⟨fun i ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (by linarith [neg_le_abs (Real.log (y.1 i)), hlog_bound i])⟩,
    fun i ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (by linarith [le_abs_self (Real.log (y.1 i)), hlog_bound i])⟩,
    le_antisymm (Finset.sup'_le hne _ fun i _ ↦ max_le
      (Real.exp_le_one_iff.mpr (by linarith [neg_le_abs (Real.log (y.1 i)), hlog_bound i]))
      (Real.exp_le_one_iff.mpr (by linarith [le_abs_self (Real.log (y.1 i)), hlog_bound i]))) ?_⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ |Real.log (y.1 i)|)
  have hD_eq : D = |Real.log (y.1 i₀)| := hD_sup.trans hi₀
  rcases abs_cases (Real.log (y.1 i₀)) with ⟨habs, _⟩ | ⟨habs, _⟩
  · have hv1 : Real.exp (Real.log (y.1 i₀) - D) = 1 := by simp [hD_eq, habs]
    exact le_trans (by simp [hv1]) (Finset.le_sup' (fun i ↦ max
      (Real.exp (-Real.log (y.1 i) - D)) (Real.exp (Real.log (y.1 i) - D))) (Finset.mem_univ i₀))
  · have hu1 : Real.exp (-Real.log (y.1 i₀) - D) = 1 := by simp [hD_eq, habs]
    exact le_trans (by simp [hu1]) (Finset.le_sup' (fun i ↦ max
      (Real.exp (-Real.log (y.1 i) - D)) (Real.exp (Real.log (y.1 i) - D))) (Finset.mem_univ i₀))

private noncomputable def thompsonHorofunctionRHS {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (p : (Fin m → ℝ) × (Fin m → ℝ)) : EReal :=
  max
    (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i ↦ (Real.log (x i) : EReal) + erealLog (p.1 i)))
    (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i ↦ erealLog (p.2 i) - (Real.log (x i) : EReal)))

private lemma continuous_thompsonHorofunctionRHS {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    Continuous (thompsonHorofunctionRHS hm x) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine Continuous.max ?_ ?_
  · exact continuous_finset_sup' Finset.univ hne _ fun i _ ↦
      (continuous_const_add_erealLog (Real.log (x i))).comp
        ((continuous_apply i).comp continuous_fst)
  · have hsub_sup_eq : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        Finset.univ.sup' hne (fun i ↦ erealLog (p.2 i) - (Real.log (x i) : EReal))) =
        fun p ↦ Finset.univ.sup' hne
          (fun i ↦ ((-Real.log (x i) : ℝ) : EReal) + erealLog (p.2 i)) := by
      ext p; simp only [erealLog_sub_coe]
    rw [hsub_sup_eq]
    exact continuous_finset_sup' Finset.univ hne _ fun i _ ↦
      (continuous_const_add_erealLog (-Real.log (x i))).comp
        ((continuous_apply i).comp continuous_snd)

/-- **Finite-dimensional Thompson horofunction representation**: for $m \ge 1$, every element $h$ in
the Thompson horofunction closure on `PosOrthant (Fin m)` anchored at $\mathbf{1}$ is represented
by vectors $u, v : \mathrm{Fin}\, m \to [0, 1]$ with $\max_i \max(u_i, v_i) = 1$ via
$h(x) = \max\bigl(\max_i (\log x_i + \log_{\mathrm{ext}} u_i),\;
\max_i (\log_{\mathrm{ext}} v_i - \log x_i)\bigr)$ in `EReal`. -/
theorem exists_thompsonHorofunction_rep {m : ℕ} (hm : 0 < m)
    {h : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} → ℝ}
    (hh : h ∈ HemiHorofunctionClosure
      (fun x y : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist x.1 y.1)
      ⟨1, one_mem_posOrthant⟩) :
    ∃ u v : Fin m → ℝ,
      (∀ i, u i ∈ Set.Icc 0 1) ∧
      (∀ i, v i ∈ Set.Icc 0 1) ∧
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ max (u i) (v i)) = 1) ∧
      ∀ x : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)},
        (h x : EReal) =
          max
            (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
              (fun i ↦ (Real.log (x.1 i) : EReal) + erealLog (u i)))
            (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
              (fun i ↦ erealLog (v i) - (Real.log (x.1 i) : EReal))) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let K : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ i, p.2 i ∈ Set.Icc 0 1) ∧
      Finset.univ.sup' hne (fun i ↦ max (p.1 i) (p.2 i)) = 1}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact ((Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hclosed : IsClosed {p : (Fin m → ℝ) × (Fin m → ℝ) |
        Finset.univ.sup' hne (fun i ↦ max (p.1 i) (p.2 i)) = 1} := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_finset_sup' Finset.univ hne _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).max ((continuous_apply i).comp continuous_snd)
    have hK_eq : K = ((Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)) ∩
        {p : (Fin m → ℝ) × (Fin m → ℝ) |
          Finset.univ.sup' hne (fun i ↦ max (p.1 i) (p.2 i)) = 1} := by
      ext p
      simp only [K, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_ofPred_eq, and_assoc]
    rw [hK_eq]
    exact hbox.inter_right hclosed
  let Φ : (Fin m → ℝ) × (Fin m → ℝ) →
      ({z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} → EReal) :=
    fun p x ↦ thompsonHorofunctionRHS hm x.1 p
  have hΦ_cont : Continuous Φ :=
    continuous_pi_iff.mpr fun x ↦ continuous_thompsonHorofunctionRHS hm x.1
  have himg_closed : IsClosed (Φ '' K) := (hK_compact.image hΦ_cont).isClosed
  let emb : ({z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} → ℝ) →
      ({z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} → EReal) :=
    fun f x ↦ (f x : EReal)
  have hemb_cont : Continuous emb :=
    continuous_pi_iff.mpr fun x ↦ continuous_coe_real_ereal.comp (continuous_apply x)
  have hpre_closed : IsClosed (emb ⁻¹' (Φ '' K)) := himg_closed.preimage hemb_cont
  have hgen : ∀ y : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)},
      hemiHorofunction
        (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
        ⟨1, one_mem_posOrthant⟩ y ∈ emb ⁻¹' (Φ '' K) := by
    intro y
    refine ⟨(fun i ↦ Real.exp (-Real.log (y.1 i) - thompsonDist y.1 1),
        fun i ↦ Real.exp (Real.log (y.1 i) - thompsonDist y.1 1)),
      thompson_unit_coeffs_mem_and_sup hm y, ?_⟩
    ext x
    exact (thompson_hemiHorofunction_coe_eq hm y x).symm
  obtain ⟨⟨u, v⟩, hpK, hp_eq⟩ :=
    hpre_closed.closure_subset_iff.mpr (by
      rintro _ (hy : _ ∈ Set.range _)
      rcases hy with ⟨y, rfl⟩
      exact hgen y) hh
  exact ⟨u, v, hpK.1, hpK.2.1, hpK.2.2, fun x ↦ (congrFun hp_eq x).symm⟩

private lemma tendsto_thompson_boundary_eval {m : ℕ} (hm : 0 < m)
    {y : ℕ → {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)}}
    {φ : ℕ → ℕ} {u v : Fin m → ℝ}
    (hφ_lim : Tendsto (fun k ↦
      ((fun i ↦ Real.exp (-Real.log ((y (φ k)).1 i) - thompsonDist (y (φ k)).1 1)),
       (fun i ↦ Real.exp (Real.log ((y (φ k)).1 i) - thompsonDist (y (φ k)).1 1))))
      atTop (𝓝 (u, v)))
    {hx_lim : ℝ} (x : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)})
    (hh_x : Tendsto (fun k ↦ hemiHorofunction
      (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
      ⟨1, one_mem_posOrthant⟩ (y (φ k)) x) atTop (𝓝 hx_lim)) :
    (hx_lim : EReal) = thompsonHorofunctionRHS hm x.1 (u, v) := by
  have hlim1 : Tendsto (fun k ↦ ((hemiHorofunction
      (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
      ⟨1, one_mem_posOrthant⟩ (y (φ k)) x : ℝ) : EReal)) atTop (𝓝 (hx_lim : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hh_x
  have hlim2 : Tendsto (fun k ↦ thompsonHorofunctionRHS hm x.1
      ((fun i ↦ Real.exp (-Real.log ((y (φ k)).1 i) - thompsonDist (y (φ k)).1 1)),
       (fun i ↦ Real.exp (Real.log ((y (φ k)).1 i) - thompsonDist (y (φ k)).1 1))))
      atTop (𝓝 (thompsonHorofunctionRHS hm x.1 (u, v))) :=
    (continuous_thompsonHorofunctionRHS hm x.1).continuousAt.tendsto.comp hφ_lim
  have hseq_eq : (fun k ↦ ((hemiHorofunction
      (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
      ⟨1, one_mem_posOrthant⟩ (y (φ k)) x : ℝ) : EReal)) =
      fun k ↦ thompsonHorofunctionRHS hm x.1
        ((fun i ↦ Real.exp (-Real.log ((y (φ k)).1 i) - thompsonDist (y (φ k)).1 1)),
         (fun i ↦ Real.exp (Real.log ((y (φ k)).1 i) - thompsonDist (y (φ k)).1 1))) := by
    ext k
    exact thompson_hemiHorofunction_coe_eq hm (y (φ k)) x
  rw [← hseq_eq] at hlim2
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Finite-dimensional Thompson horoboundary representation**: if
$y_n \in \mathrm{PosOrthant}(\mathrm{Fin}\,m)$ ($m \ge 1$) satisfies
$d_T(y_n, \mathbf{1}) \to \infty$ and $d_T(y_n, x) - d_T(y_n, \mathbf{1}) \to h(x)$ pointwise,
then the representing vectors $u, v : \mathrm{Fin}\,m \to [0, 1]$ additionally satisfy
$u_i v_i = 0$ for every $i$. -/
theorem exists_thompsonBoundaryHorofunction_rep {m : ℕ} (hm : 0 < m)
    {y : ℕ → {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)}}
    (hy_div : Tendsto (fun n ↦ thompsonDist (y n).1 1) atTop atTop)
    {h : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} → ℝ}
    (hh_lim : ∀ x : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)},
      Tendsto (fun n ↦ hemiHorofunction
        (fun a b : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)} ↦ thompsonDist a.1 b.1)
        ⟨1, one_mem_posOrthant⟩ (y n) x) atTop (𝓝 (h x))) :
    ∃ u v : Fin m → ℝ,
      (∀ i, u i ∈ Set.Icc 0 1) ∧
      (∀ i, v i ∈ Set.Icc 0 1) ∧
      (∀ i, u i * v i = 0) ∧
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ max (u i) (v i)) = 1) ∧
      ∀ x : {z : Fin m → ℝ // z ∈ PosOrthant (Fin m)},
        (h x : EReal) =
          max
            (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
              (fun i ↦ (Real.log (x.1 i) : EReal) + erealLog (u i)))
            (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
              (fun i ↦ erealLog (v i) - (Real.log (x.1 i) : EReal))) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let uSeq : ℕ → Fin m → ℝ :=
    fun n i ↦ Real.exp (-Real.log ((y n).1 i) - thompsonDist (y n).1 1)
  let vSeq : ℕ → Fin m → ℝ :=
    fun n i ↦ Real.exp (Real.log ((y n).1 i) - thompsonDist (y n).1 1)
  let B : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)
  have hB_compact : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem_B : ∀ n, (uSeq n, vSeq n) ∈ B := fun n ↦
    ⟨fun i _ ↦ (thompson_unit_coeffs_mem_and_sup hm (y n)).1 i,
     fun i _ ↦ (thompson_unit_coeffs_mem_and_sup hm (y n)).2.1 i⟩
  obtain ⟨⟨u, v⟩, huv_mem, φ, hφ_mono, hφ_lim⟩ := hB_compact.isSeqCompact hmem_B
  have hu_mem : ∀ i, u i ∈ Set.Icc 0 1 := fun i ↦ huv_mem.1 i (Set.mem_univ i)
  have hv_mem : ∀ i, v i ∈ Set.Icc 0 1 := fun i ↦ huv_mem.2 i (Set.mem_univ i)
  have hu_lim : ∀ i, Tendsto (fun k ↦ uSeq (φ k) i) atTop (𝓝 (u i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hφ_lim)
  have hv_lim : ∀ i, Tendsto (fun k ↦ vSeq (φ k) i) atTop (𝓝 (v i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hφ_lim)
  have huv_zero : ∀ i, u i * v i = 0 := by
    intro i
    have hprod_eq : (fun k ↦ uSeq (φ k) i * vSeq (φ k) i) =
        fun k ↦ Real.exp (-2 * thompsonDist (y (φ k)).1 1) := by
      ext k
      simp only [uSeq, vSeq, ← Real.exp_add]
      congr 1; ring
    have hprod_lim : Tendsto (fun k ↦ uSeq (φ k) i * vSeq (φ k) i) atTop (𝓝 0) := by
      rw [hprod_eq]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (by norm_num) (hy_div.comp hφ_mono.tendsto_atTop))
    exact tendsto_nhds_unique ((hu_lim i).mul (hv_lim i)) hprod_lim
  have hsup_eq : Finset.univ.sup' hne (fun i ↦ max (u i) (v i)) = 1 := by
    have hcont_sup : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        Finset.univ.sup' hne (fun i ↦ max (p.1 i) (p.2 i))) :=
      continuous_finset_sup' Finset.univ hne _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).max ((continuous_apply i).comp continuous_snd)
    have hlim_sup : Tendsto (fun k ↦ Finset.univ.sup' hne
        (fun i ↦ max (uSeq (φ k) i) (vSeq (φ k) i))) atTop
        (𝓝 (Finset.univ.sup' hne (fun i ↦ max (u i) (v i)))) :=
      hcont_sup.continuousAt.tendsto.comp hφ_lim
    have hseq1 : (fun k ↦ Finset.univ.sup' hne (fun i ↦ max (uSeq (φ k) i) (vSeq (φ k) i))) =
        fun _ ↦ (1 : ℝ) := by
      ext k; exact (thompson_unit_coeffs_mem_and_sup hm (y (φ k))).2.2
    rw [hseq1] at hlim_sup
    exact tendsto_nhds_unique hlim_sup tendsto_const_nhds
  exact ⟨u, v, hu_mem, hv_mem, huv_zero, hsup_eq, fun x ↦
    tendsto_thompson_boundary_eval hm hφ_lim x ((hh_lim x).comp hφ_mono.tendsto_atTop)⟩

end ThompsonBoundary

end Metric
