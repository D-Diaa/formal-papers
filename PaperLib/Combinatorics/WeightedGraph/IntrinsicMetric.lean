/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.HardyRellich
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Intrinsic Pseudometrics, Universal Bounds, and Pointwise Compactness on Weighted Graphs

This module develops the theory of intrinsic pseudometrics and intrinsic metrics on locally
summable weighted graphs $(X, b)$ equipped with a vertex measure $m : X \to \mathbb{R}$, following
Frank–Lenz–Wingert and Keller–Lenz–Wojciechowski:

1. **Bare-function graph pseudometrics and metrics** (`WeightedGraph.IsGraphPseudoMetric`,
   `WeightedGraph.IsGraphMetric`, `WeightedGraph.distOfFun`), closed under conic combinations,
   pointwise maxima, and pointwise limits, with bridges to `PseudoMetricSpace` and `MetricSpace`.
2. **Measure-normalized discrete gradients and intrinsic pseudometrics**
   (`WeightedGraph.intrinsicGradSq`, `WeightedGraph.intrinsicGradNorm`,
   `WeightedGraph.HasIntrinsicGradLe`, `WeightedGraph.IsIntrinsic`,
   `WeightedGraph.IsIntrinsicMetric`), with explicit summability guards, Minkowski subadditivity,
   $1$-Lipschitz contraction, and the discrete Rademacher property.
3. **Path pseudometrics, universal edge bounds, pointwise compactness, and degree-normalized
   metrics** (`WeightedGraph.pathPseudoMetric`, `WeightedGraph.universalEdgeBound`,
   `WeightedGraph.degNormWeight`, `WeightedGraph.isCompact_setOf_isIntrinsic`,
   `WeightedGraph.isIntrinsicMetric_pathPseudoMetric_degNormWeight`).

## Main declarations

- **Graph pseudometrics and metrics**: `WeightedGraph.IsGraphPseudoMetric`,
  `WeightedGraph.pseudoMetricSpaceOfIsGraphPseudoMetric`, `WeightedGraph.IsGraphMetric`,
  `WeightedGraph.metricSpaceOfIsGraphMetric`, `WeightedGraph.distOfFun`,
  `WeightedGraph.isGraphPseudoMetric_distOfFun`, `WeightedGraph.isGraphMetric_distOfFun_iff`.
- **Measure-normalized gradients and intrinsic pseudometrics**: `WeightedGraph.intrinsicGradSq`,
  `WeightedGraph.intrinsicGradNorm`, `WeightedGraph.HasIntrinsicGradLe`,
  `WeightedGraph.IsLocallyFiniteWeight.locallyFiniteSupportGraph`,
  `WeightedGraph.isLocallyFiniteWeight_iff_supportGraph_locallyFinite`,
  `WeightedGraph.intrinsicGradNorm_add_le`, `WeightedGraph.hasIntrinsicGradLe_comp_one_lipschitz`,
  `WeightedGraph.IsIntrinsic`, `WeightedGraph.IsIntrinsicMetric`,
  `WeightedGraph.isIntrinsic_iff_finset_sum_le`, `WeightedGraph.convex_setOf_isIntrinsic`,
  `WeightedGraph.isIntrinsic_of_tendsto`, `WeightedGraph.hasIntrinsicGradLe_of_lipschitz`,
  `WeightedGraph.hasIntrinsicGradLe_slice`, `WeightedGraph.isIntrinsic_distOfFun_iff`.
- **Path pseudometrics, universal bound, compactness, and degree-normalized metric**:
  `WeightedGraph.pathPseudoMetric`, `WeightedGraph.isGraphPseudoMetric_pathPseudoMetric`,
  `WeightedGraph.le_pathPseudoMetric_of_adj_le`, `WeightedGraph.isGraphMetric_pathPseudoMetric`,
  `WeightedGraph.discreteTopology_metricSpace_pathPseudoMetric`,
  `WeightedGraph.isIntrinsic_pathPseudoMetric`, `WeightedGraph.universalEdgeBound`,
  `WeightedGraph.le_universalEdgeBound_of_isIntrinsic`,
  `WeightedGraph.le_pathPseudoMetric_universalEdgeBound`,
  `WeightedGraph.isClosed_setOf_isIntrinsic`, `WeightedGraph.isCompact_setOf_isIntrinsic`,
  `WeightedGraph.isCompact_setOf_isIntrinsic_uncurried`, `WeightedGraph.degNormWeight`,
  `WeightedGraph.isIntrinsic_pathPseudoMetric_degNormWeight`,
  `WeightedGraph.isIntrinsicMetric_pathPseudoMetric_degNormWeight`.

## References

- R. L. Frank, D. Lenz, and D. Wingert, *Intrinsic metrics for non-local symmetric Dirichlet
  forms*, J. Funct. Anal. 266 (2014), 4765–4808.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
-/

@[expose] public section

namespace WeightedGraph

/-! ### Graph Pseudometrics and Metrics -/

section PseudoMetric

variable {X : Type*}

/-- A bare two-variable function $\sigma : X \to X \to \mathbb{R}$ is a graph pseudometric if it
vanishes on the diagonal, is nonnegative and symmetric, and satisfies the triangle inequality. -/
def IsGraphPseudoMetric (σ : X → X → ℝ) : Prop :=
  (∀ x, σ x x = 0) ∧ (∀ x y, 0 ≤ σ x y) ∧ (∀ x y, σ x y = σ y x) ∧
    ∀ x y z, σ x z ≤ σ x y + σ y z

lemma isGraphPseudoMetric_def (σ : X → X → ℝ) :
    IsGraphPseudoMetric σ =
      ((∀ x, σ x x = 0) ∧ (∀ x y, 0 ≤ σ x y) ∧ (∀ x y, σ x y = σ y x) ∧
        ∀ x y z, σ x z ≤ σ x y + σ y z) := rfl

@[simp, grind =]
lemma isGraphPseudoMetric_iff (σ : X → X → ℝ) :
    IsGraphPseudoMetric σ ↔
      (∀ x, σ x x = 0) ∧ (∀ x y, 0 ≤ σ x y) ∧ (∀ x y, σ x y = σ y x) ∧
        ∀ x y z, σ x z ≤ σ x y + σ y z := Iff.rfl

lemma IsGraphPseudoMetric.diag {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ) (x : X) :
    σ x x = 0 := hσ.1 x

lemma IsGraphPseudoMetric.nonneg {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ) (x y : X) :
    0 ≤ σ x y := hσ.2.1 x y

lemma IsGraphPseudoMetric.symm {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ) (x y : X) :
    σ x y = σ y x := hσ.2.2.1 x y

lemma IsGraphPseudoMetric.triangle {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ) (x y z : X) :
    σ x z ≤ σ x y + σ y z := hσ.2.2.2 x y z

/-- Reverse triangle inequality in the first argument of a graph pseudometric. -/
theorem IsGraphPseudoMetric.abs_sub_le_left {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ)
    (x y w : X) : |σ x w - σ y w| ≤ σ x y := by
  have h1 := hσ.triangle x y w
  have h2 := hσ.triangle y x w
  rw [hσ.symm y x] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Reverse triangle inequality in the second argument of a graph pseudometric. -/
theorem IsGraphPseudoMetric.abs_sub_le_right {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ)
    (w x y : X) : |σ w x - σ w y| ≤ σ x y := by
  rw [hσ.symm w x, hσ.symm w y]
  exact hσ.abs_sub_le_left x y w

/-- The identically zero function is a graph pseudometric. -/
theorem isGraphPseudoMetric_zero : IsGraphPseudoMetric (0 : X → X → ℝ) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Pointwise sum of two graph pseudometrics is a graph pseudometric. -/
theorem IsGraphPseudoMetric.add {ρ σ : X → X → ℝ}
    (hρ : IsGraphPseudoMetric ρ) (hσ : IsGraphPseudoMetric σ) :
    IsGraphPseudoMetric (ρ + σ) :=
  ⟨fun x ↦ by simp [hρ.diag x, hσ.diag x],
   fun x y ↦ add_nonneg (hρ.nonneg x y) (hσ.nonneg x y),
   fun x y ↦ by simp [hρ.symm x y, hσ.symm x y],
   fun x y z ↦ by
     simp only [Pi.add_apply]
     linarith [hρ.triangle x y z, hσ.triangle x y z]⟩

/-- Nonnegative scalar multiple of a graph pseudometric is a graph pseudometric. -/
theorem IsGraphPseudoMetric.smul {σ : X → X → ℝ} (hσ : IsGraphPseudoMetric σ)
    {c : ℝ} (hc : 0 ≤ c) : IsGraphPseudoMetric (c • σ) :=
  ⟨fun x ↦ by simp [hσ.diag x],
   fun x y ↦ mul_nonneg hc (hσ.nonneg x y),
   fun x y ↦ by simp [hσ.symm x y],
   fun x y z ↦ by
     simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
     exact mul_le_mul_of_nonneg_left (hσ.triangle x y z) hc⟩

/-- Convex combination $t \rho + (1 - t) \sigma$ ($0 \le t \le 1$) of two graph pseudometrics is a
graph pseudometric. -/
theorem IsGraphPseudoMetric.convex_comb {ρ σ : X → X → ℝ}
    (hρ : IsGraphPseudoMetric ρ) (hσ : IsGraphPseudoMetric σ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsGraphPseudoMetric (t • ρ + (1 - t) • σ) :=
  (hρ.smul ht0).add (hσ.smul (sub_nonneg.mpr ht1))

/-- Pointwise maximum of two graph pseudometrics is a graph pseudometric. -/
theorem IsGraphPseudoMetric.sup {ρ σ : X → X → ℝ}
    (hρ : IsGraphPseudoMetric ρ) (hσ : IsGraphPseudoMetric σ) :
    IsGraphPseudoMetric (fun x y ↦ max (ρ x y) (σ x y)) :=
  ⟨fun x ↦ by simp [hρ.diag x, hσ.diag x],
   fun x y ↦ le_max_of_le_left (hρ.nonneg x y),
   fun x y ↦ by dsimp only; rw [hρ.symm x y, hσ.symm x y],
   fun x y z ↦ max_le
     ((hρ.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
     ((hσ.triangle x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩

/-- A pointwise limit of graph pseudometrics along a nontrivial filter is a graph pseudometric. -/
theorem isGraphPseudoMetric_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {σseq : ι → X → X → ℝ} {σ : X → X → ℝ}
    (hseq : ∀ n, IsGraphPseudoMetric (σseq n))
    (htend : ∀ x y, Filter.Tendsto (fun n ↦ σseq n x y) l (nhds (σ x y))) :
    IsGraphPseudoMetric σ := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have h0 : Filter.Tendsto (fun n ↦ σseq n x x) l (nhds 0) := by
      simp [fun n ↦ (hseq n).diag x]
    exact tendsto_nhds_unique (htend x x) h0
  · exact ge_of_tendsto (htend x y) (Filter.Eventually.of_forall fun n ↦ (hseq n).nonneg x y)
  · have hsymm : Filter.Tendsto (fun n ↦ σseq n x y) l (nhds (σ y x)) := by
      simpa [fun n ↦ (hseq n).symm x y] using htend y x
    exact tendsto_nhds_unique (htend x y) hsymm
  · exact le_of_tendsto_of_tendsto (htend x z) ((htend x y).add (htend y z))
      (Filter.Eventually.of_forall fun n ↦ (hseq n).triangle x y z)

/-- The `PseudoMetricSpace` structure on $X$ induced by a graph pseudometric $\sigma$. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceOfIsGraphPseudoMetric {σ : X → X → ℝ}
    (hσ : IsGraphPseudoMetric σ) : PseudoMetricSpace X where
  dist := σ
  dist_self := hσ.diag
  dist_comm := hσ.symm
  dist_triangle := hσ.triangle

@[simp]
lemma pseudoMetricSpaceOfIsGraphPseudoMetric_dist_eq {σ : X → X → ℝ}
    (hσ : IsGraphPseudoMetric σ) (x y : X) :
    @dist X (pseudoMetricSpaceOfIsGraphPseudoMetric hσ).toDist x y = σ x y := rfl

/-- A function $\sigma : X \to X \to \mathbb{R}$ is a graph metric if it is a graph pseudometric
and separates distinct vertices ($\sigma(x, y) = 0 \implies x = y$). -/
def IsGraphMetric (σ : X → X → ℝ) : Prop :=
  IsGraphPseudoMetric σ ∧ ∀ x y, σ x y = 0 → x = y

lemma isGraphMetric_def (σ : X → X → ℝ) :
    IsGraphMetric σ = (IsGraphPseudoMetric σ ∧ ∀ x y, σ x y = 0 → x = y) := rfl

@[simp, grind =]
lemma isGraphMetric_iff (σ : X → X → ℝ) :
    IsGraphMetric σ ↔ IsGraphPseudoMetric σ ∧ ∀ x y, σ x y = 0 → x = y := Iff.rfl

lemma IsGraphMetric.toIsGraphPseudoMetric {σ : X → X → ℝ} (hσ : IsGraphMetric σ) :
    IsGraphPseudoMetric σ := hσ.1

lemma IsGraphMetric.eq_of_eq_zero {σ : X → X → ℝ} (hσ : IsGraphMetric σ) {x y : X}
    (h : σ x y = 0) : x = y := hσ.2 x y h

lemma IsGraphMetric.eq_zero_iff {σ : X → X → ℝ} (hσ : IsGraphMetric σ) (x y : X) :
    σ x y = 0 ↔ x = y :=
  ⟨hσ.eq_of_eq_zero, fun h ↦ h ▸ hσ.toIsGraphPseudoMetric.diag x⟩

lemma IsGraphMetric.pos_of_ne {σ : X → X → ℝ} (hσ : IsGraphMetric σ) {x y : X} (h : x ≠ y) :
    0 < σ x y :=
  lt_of_le_of_ne (hσ.toIsGraphPseudoMetric.nonneg x y)
    (fun h0 ↦ h (hσ.eq_of_eq_zero h0.symm))

/-- The `MetricSpace` structure on $X$ induced by a graph metric $\sigma$. -/
@[instance_reducible]
noncomputable def metricSpaceOfIsGraphMetric {σ : X → X → ℝ}
    (hσ : IsGraphMetric σ) : MetricSpace X where
  toPseudoMetricSpace := pseudoMetricSpaceOfIsGraphPseudoMetric hσ.toIsGraphPseudoMetric
  eq_of_dist_eq_zero := hσ.eq_of_eq_zero

@[simp]
lemma metricSpaceOfIsGraphMetric_dist_eq {σ : X → X → ℝ}
    (hσ : IsGraphMetric σ) (x y : X) :
    @dist X (metricSpaceOfIsGraphMetric hσ).toDist x y = σ x y := rfl

/-- The pseudometric $\sigma_f(x, y) = |f(x) - f(y)|$ induced by a real-valued function
$f : X \to \mathbb{R}$. -/
def distOfFun (f : X → ℝ) (x y : X) : ℝ := |f x - f y|

lemma distOfFun_def (f : X → ℝ) (x y : X) : distOfFun f x y = |f x - f y| := rfl

@[simp, grind =]
lemma distOfFun_apply (f : X → ℝ) (x y : X) : distOfFun f x y = |f x - f y| := rfl

/-- Every function $f : X \to \mathbb{R}$ induces a graph pseudometric `distOfFun f`. -/
theorem isGraphPseudoMetric_distOfFun (f : X → ℝ) : IsGraphPseudoMetric (distOfFun f) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ abs_nonneg _, fun _ _ ↦ abs_sub_comm _ _,
   fun x y z ↦ abs_sub_le (f x) (f y) (f z)⟩

/-- `distOfFun f` is a graph metric if and only if $f$ is injective. -/
theorem isGraphMetric_distOfFun_iff (f : X → ℝ) :
    IsGraphMetric (distOfFun f) ↔ Function.Injective f := by
  rw [isGraphMetric_iff]
  refine ⟨fun ⟨_, hinj⟩ x y hxy ↦ hinj x y (by simp [hxy]), fun hinj ↦
    ⟨isGraphPseudoMetric_distOfFun f, fun x y h0 ↦ hinj (sub_eq_zero.mp (abs_eq_zero.mp h0))⟩⟩

end PseudoMetric

/-! ### Measure-Normalized Gradient and Intrinsic Pseudometrics -/

section IntrinsicGradientAndMetric

variable {X : Type*}

private lemma sqrt_finset_sum_add_sq_le {ι : Type*} (s : Finset ι) (w a c : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i * (a i + c i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * c i ^ 2) := by
  let A : ℝ := ∑ i ∈ s, w i * a i ^ 2
  let C : ℝ := ∑ i ∈ s, w i * c i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs_sq : (∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * c i)) ^ 2 ≤ A * C := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (w i) * a i) (fun i ↦ Real.sqrt (w i) * c i)
    have h1 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = A :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have h2 : ∑ i ∈ s, (Real.sqrt (w i) * c i) ^ 2 = C :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [h1, h2] at h
  have hcs : ∑ i ∈ s, w i * (a i * c i) ≤ Real.sqrt A * Real.sqrt C := by
    have heq : ∑ i ∈ s, w i * (a i * c i) =
        ∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * c i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
        calc w i * (a i * c i) = (Real.sqrt (w i) * Real.sqrt (w i)) * (a i * c i) := by rw [hsq]
          _ = (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * c i) := by ring
    rw [heq, ← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs_sq)
  refine Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) |>.mpr ?_
  have hexp : ∑ i ∈ s, w i * (a i + c i) ^ 2 = A + 2 * (∑ i ∈ s, w i * (a i * c i)) + C := by
    calc ∑ i ∈ s, w i * (a i + c i) ^ 2
        = ∑ i ∈ s, (w i * a i ^ 2 + 2 * (w i * (a i * c i)) + w i * c i ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = A + 2 * (∑ i ∈ s, w i * (a i * c i)) + C := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]
  linarith

/-- Squared measure-normalized discrete gradient
$|\nabla_{b, m} f|^2(x) = \frac{1}{m(x)} \sum_{y \in X} b(x, y) (f(x) - f(y))^2$. -/
noncomputable def intrinsicGradSq (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (1 / m x) * ∑' y, b x y * (f x - f y) ^ 2

lemma intrinsicGradSq_def (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    intrinsicGradSq b m f x = (1 / m x) * ∑' y, b x y * (f x - f y) ^ 2 := rfl

/-- Measure-normalized discrete gradient norm
$|\nabla_{b, m} f|(x) = \sqrt{|\nabla_{b, m} f|^2(x)}$. -/
noncomputable def intrinsicGradNorm (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (intrinsicGradSq b m f x)

lemma intrinsicGradNorm_def (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    intrinsicGradNorm b m f x = Real.sqrt (intrinsicGradSq b m f x) := rfl

/-- Summability-guarded uniform bound $|\nabla_{b, m} f|(x) \le L$ for all $x \in X$. -/
def HasIntrinsicGradLe (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (L : ℝ) : Prop :=
  (∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2)) ∧ ∀ x, intrinsicGradNorm b m f x ≤ L

lemma hasIntrinsicGradLe_def (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (L : ℝ) :
    HasIntrinsicGradLe b m f L =
      ((∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2)) ∧
        ∀ x, intrinsicGradNorm b m f x ≤ L) := rfl

@[simp, grind =]
lemma hasIntrinsicGradLe_iff (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (L : ℝ) :
    HasIntrinsicGradLe b m f L ↔
      (∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2)) ∧
        ∀ x, intrinsicGradNorm b m f x ≤ L := Iff.rfl

lemma HasIntrinsicGradLe.summable {b : X → X → ℝ} {m : X → ℝ} {f : X → ℝ} {L : ℝ}
    (hf : HasIntrinsicGradLe b m f L) (x : X) :
    Summable (fun y ↦ b x y * (f x - f y) ^ 2) := hf.1 x

lemma HasIntrinsicGradLe.norm_le {b : X → X → ℝ} {m : X → ℝ} {f : X → ℝ} {L : ℝ}
    (hf : HasIntrinsicGradLe b m f L) (x : X) :
    intrinsicGradNorm b m f x ≤ L := hf.2 x

lemma HasIntrinsicGradLe.mono {b : X → X → ℝ} {m : X → ℝ} {f : X → ℝ} {L₁ L₂ : ℝ}
    (hf : HasIntrinsicGradLe b m f L₁) (hL : L₁ ≤ L₂) :
    HasIntrinsicGradLe b m f L₂ :=
  ⟨hf.summable, fun x ↦ (hf.norm_le x).trans hL⟩

lemma intrinsicGradSq_const (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (x : X) :
    intrinsicGradSq b m (fun _ ↦ c) x = 0 := by
  simp [intrinsicGradSq_def]

lemma intrinsicGradNorm_const (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (x : X) :
    intrinsicGradNorm b m (fun _ ↦ c) x = 0 := by
  simp [intrinsicGradNorm_def, intrinsicGradSq_const]

@[simp, grind =]
lemma intrinsicGradSq_zero (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    intrinsicGradSq b m 0 x = 0 :=
  intrinsicGradSq_const b m 0 x

@[simp, grind =]
lemma intrinsicGradNorm_zero (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    intrinsicGradNorm b m 0 x = 0 :=
  intrinsicGradNorm_const b m 0 x

lemma intrinsicGradSq_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (f : X → ℝ) {x : X} (hm : 0 ≤ m x) : 0 ≤ intrinsicGradSq b m f x :=
  mul_nonneg (one_div_nonneg.mpr hm)
    (tsum_nonneg fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))

lemma intrinsicGradNorm_nonneg (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    0 ≤ intrinsicGradNorm b m f x := Real.sqrt_nonneg _

/-- Local finiteness of a graph weight endows its combinatorial support graph with a
`SimpleGraph.LocallyFinite` instance. -/
@[instance_reducible]
noncomputable def IsLocallyFiniteWeight.locallyFiniteSupportGraph {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) :
    (supportGraph b hb).LocallyFinite := fun x ↦ by
  classical
  exact Fintype.ofFinset (hfin x).toFinset fun y ↦ by
    rw [(hfin x).mem_toFinset, SimpleGraph.mem_neighborSet, supportGraph_adj]
    exact ⟨fun hne ↦ lt_of_le_of_ne (hb.nonneg x y) hne.symm, ne_of_gt⟩

/-- A locally summable graph weight is locally finite if and only if its support graph is locally
finite. -/
theorem isLocallyFiniteWeight_iff_supportGraph_locallyFinite {b : X → X → ℝ}
    (hb : IsGraphWeight b) :
    IsLocallyFiniteWeight b ↔ Nonempty (supportGraph b hb).LocallyFinite := by
  refine ⟨fun hfin ↦ ⟨hfin.locallyFiniteSupportGraph hb⟩, fun ⟨hlf⟩ x ↦ ?_⟩
  let _ : (supportGraph b hb).LocallyFinite := hlf
  refine ((supportGraph b hb).neighborFinset x).finite_toSet.subset fun y hy ↦ ?_
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, supportGraph_adj]
  exact lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hy)

/-- Finite-sum formula for `intrinsicGradSq` on a locally finite graph weight. -/
theorem intrinsicGradSq_of_locallyFinite {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (m : X → ℝ) (f : X → ℝ) (x : X) :
    intrinsicGradSq b m f x =
      (1 / m x) * ∑ y ∈ (hfin x).toFinset, b x y * (f x - f y) ^ 2 := by
  rw [intrinsicGradSq_def, tsum_eq_sum]
  intro y hy
  have h0 : b x y = 0 := by
    by_contra hne
    exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [h0, zero_mul]

/-- Finite-sum formula for `intrinsicGradSq` over `(supportGraph b hb).neighborFinset x`. -/
theorem intrinsicGradSq_of_supportGraph_locallyFinite {b : X → X → ℝ} (hb : IsGraphWeight b)
    [(supportGraph b hb).LocallyFinite] (m : X → ℝ) (f : X → ℝ) (x : X) :
    intrinsicGradSq b m f x =
      (1 / m x) * ∑ y ∈ (supportGraph b hb).neighborFinset x, b x y * (f x - f y) ^ 2 := by
  rw [intrinsicGradSq_def, tsum_eq_sum]
  intro y hy
  have hle : b x y ≤ 0 := by
    by_contra! hpos
    exact hy (((supportGraph b hb).mem_neighborFinset x y).mpr hpos)
  rw [le_antisymm hle (hb.nonneg x y), zero_mul]

/-- Equivalence between `HasIntrinsicGradLe` and a uniform bound on `intrinsicGradSq` when
$L \ge 0$. -/
theorem hasIntrinsicGradLe_iff_sq_le {b : X → X → ℝ} {m : X → ℝ} (f : X → ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    HasIntrinsicGradLe b m f L ↔
      (∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2)) ∧
        ∀ x, intrinsicGradSq b m f x ≤ L ^ 2 := by
  simp only [hasIntrinsicGradLe_iff, intrinsicGradNorm_def, Real.sqrt_le_left hL]

/-- Equivalence between `HasIntrinsicGradLe` and the unnormalized series bound
$\sum_y b(x, y)(f(x) - f(y))^2 \le L^2 m(x)$ when $L \ge 0$ and $m > 0$. -/
theorem hasIntrinsicGradLe_iff_tsum_le {b : X → X → ℝ} {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (f : X → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    HasIntrinsicGradLe b m f L ↔
      (∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2)) ∧
        ∀ x, (∑' y, b x y * (f x - f y) ^ 2) ≤ L ^ 2 * m x := by
  rw [hasIntrinsicGradLe_iff_sq_le f hL]
  refine and_congr_right' (forall_congr' fun x ↦ ?_)
  rw [intrinsicGradSq_def, one_div_mul_eq_div, div_le_iff₀ (hm x)]

/-- On a locally finite graph weight, summability in `HasIntrinsicGradLe` holds automatically. -/
theorem hasIntrinsicGradLe_of_locallyFinite_iff {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (m : X → ℝ) (f : X → ℝ) (L : ℝ) :
    HasIntrinsicGradLe b m f L ↔ ∀ x, intrinsicGradNorm b m f x ≤ L := by
  have hsum : ∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2) := fun x ↦
    summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ by
      have h0 : b x y = 0 := by
        by_contra hne
        exact hy ((hfin x).mem_toFinset.mpr hne)
      rw [h0, zero_mul]
  simp [hasIntrinsicGradLe_iff, hsum]

/-- Every constant function satisfies `HasIntrinsicGradLe` for any nonnegative bound $L \ge 0$. -/
theorem hasIntrinsicGradLe_const (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    HasIntrinsicGradLe b m (fun _ ↦ c) L :=
  ⟨fun _ ↦ by simp, fun x ↦ by simp [intrinsicGradNorm_const, hL]⟩

/-- Positive homogeneity of `intrinsicGradNorm` under scalar multiplication. -/
@[simp]
theorem intrinsicGradNorm_smul (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    intrinsicGradNorm b m (c • f) x = |c| * intrinsicGradNorm b m f x := by
  have htsum : (∑' y, b x y * ((c • f) x - (c • f) y) ^ 2) =
      c ^ 2 * ∑' y, b x y * (f x - f y) ^ 2 := by
    rw [← tsum_mul_left]
    congr 1
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [intrinsicGradNorm_def, intrinsicGradNorm_def, intrinsicGradSq_def, intrinsicGradSq_def,
    htsum, show (1 / m x) * (c ^ 2 * ∑' y, b x y * (f x - f y) ^ 2) =
      c ^ 2 * ((1 / m x) * ∑' y, b x y * (f x - f y) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Scalar multiplication scales `HasIntrinsicGradLe` bounds by $|c|$. -/
theorem hasIntrinsicGradLe_smul {b : X → X → ℝ} {m : X → ℝ} (c : ℝ) {f : X → ℝ} {L : ℝ}
    (hf : HasIntrinsicGradLe b m f L) :
    HasIntrinsicGradLe b m (c • f) (|c| * L) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((hf.summable x).mul_left (c ^ 2)).congr fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [intrinsicGradNorm_smul]
    exact mul_le_mul_of_nonneg_left (hf.norm_le x) (abs_nonneg c)

private lemma summable_edge_add_sq {b : X → X → ℝ} (hb : IsGraphWeight b) {f g : X → ℝ} {x : X}
    (hf : Summable (fun y ↦ b x y * (f x - f y) ^ 2))
    (hg : Summable (fun y ↦ b x y * (g x - g y) ^ 2)) :
    Summable (fun y ↦ b x y * ((f + g) x - (f + g) y) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
    (fun y ↦ ?_) (((hf.mul_left 2).add (hg.mul_left 2)))
  have hsq : ((f + g) x - (f + g) y) ^ 2 ≤ 2 * (f x - f y) ^ 2 + 2 * (g x - g y) ^ 2 := by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((f x - f y) - (g x - g y))]
  calc b x y * ((f + g) x - (f + g) y) ^ 2
      ≤ b x y * (2 * (f x - f y) ^ 2 + 2 * (g x - g y) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (hb.nonneg x y)
    _ = 2 * (b x y * (f x - f y) ^ 2) + 2 * (b x y * (g x - g y) ^ 2) := by ring

/-- Minkowski subadditivity of `intrinsicGradNorm` at a vertex $x$ under summability of the two
edge-difference square series. -/
theorem intrinsicGradNorm_add_le {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    {f g : X → ℝ} {x : X}
    (hf : Summable (fun y ↦ b x y * (f x - f y) ^ 2))
    (hg : Summable (fun y ↦ b x y * (g x - g y) ^ 2)) :
    intrinsicGradNorm b m (f + g) x ≤
      intrinsicGradNorm b m f x + intrinsicGradNorm b m g x := by
  by_cases hm : 0 ≤ 1 / m x
  · have hfg := summable_edge_add_sq hb hf hg
    let Sf : ℝ := ∑' y, b x y * (f x - f y) ^ 2
    let Sg : ℝ := ∑' y, b x y * (g x - g y) ^ 2
    have htsum_le : (∑' y, b x y * ((f + g) x - (f + g) y) ^ 2) ≤
        (Real.sqrt Sf + Real.sqrt Sg) ^ 2 := by
      refine hfg.tsum_le_of_sum_le fun s ↦ ?_
      have hfin := sqrt_finset_sum_add_sq_le s (b x) (fun y ↦ f x - f y) (fun y ↦ g x - g y)
        (fun y _ ↦ hb.nonneg x y)
      have hsf : ∑ y ∈ s, b x y * (f x - f y) ^ 2 ≤ Sf :=
        hf.sum_le_tsum s fun y _ ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)
      have hsg : ∑ y ∈ s, b x y * (g x - g y) ^ 2 ≤ Sg :=
        hg.sum_le_tsum s fun y _ ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)
      have hsqrt_le : Real.sqrt (∑ y ∈ s, b x y * ((f + g) x - (f + g) y) ^ 2) ≤
          Real.sqrt Sf + Real.sqrt Sg := by
        have heq : (∑ y ∈ s, b x y * ((f + g) x - (f + g) y) ^ 2) =
            ∑ y ∈ s, b x y * ((f x - f y) + (g x - g y)) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ by simp only [Pi.add_apply]; ring
        rw [heq]
        exact hfin.trans (add_le_add (Real.sqrt_le_sqrt hsf) (Real.sqrt_le_sqrt hsg))
      exact (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsqrt_le
    have hmul := mul_le_mul_of_nonneg_left htsum_le hm
    have hrhs : Real.sqrt ((1 / m x) * (Real.sqrt Sf + Real.sqrt Sg) ^ 2) =
        intrinsicGradNorm b m f x + intrinsicGradNorm b m g x := by
      rw [Real.sqrt_mul hm, Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        mul_add, ← Real.sqrt_mul hm, ← Real.sqrt_mul hm]
      rfl
    rw [intrinsicGradNorm_def, intrinsicGradSq_def, ← hrhs]
    exact Real.sqrt_le_sqrt hmul
  · push Not at hm
    have hnonpos : intrinsicGradSq b m (f + g) x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hm.le
        (tsum_nonneg fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
    rw [intrinsicGradNorm_def, Real.sqrt_eq_zero_of_nonpos hnonpos]
    exact add_nonneg (intrinsicGradNorm_nonneg b m f x) (intrinsicGradNorm_nonneg b m g x)

/-- Finite-sum subadditivity of `intrinsicGradNorm` at a vertex $x$. -/
theorem intrinsicGradNorm_finset_sum_le {ι : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (m : X → ℝ) (s : Finset ι) (f : ι → X → ℝ) {x : X}
    (hf : ∀ i ∈ s, Summable (fun y ↦ b x y * (f i x - f i y) ^ 2)) :
    intrinsicGradNorm b m (∑ i ∈ s, f i) x ≤ ∑ i ∈ s, intrinsicGradNorm b m (f i) x := by
  classical
  have hboth : Summable (fun y ↦ b x y * ((∑ i ∈ s, f i) x - (∑ i ∈ s, f i) y) ^ 2) ∧
      intrinsicGradNorm b m (∑ i ∈ s, f i) x ≤ ∑ i ∈ s, intrinsicGradNorm b m (f i) x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      change intrinsicGradNorm b m (fun _ ↦ 0) x ≤ 0
      simp [intrinsicGradNorm_const]
    | insert a s ha ih =>
      obtain ⟨hsum_s, hle_s⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hfa := hf a (Finset.mem_insert_self a s)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨summable_edge_add_sq hb hfa hsum_s,
        (intrinsicGradNorm_add_le hb m hfa hsum_s).trans (add_le_add le_rfl hle_s)⟩
  exact hboth.2

/-- Subadditivity of `HasIntrinsicGradLe` under addition of functions. -/
theorem hasIntrinsicGradLe_add {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    {f g : X → ℝ} {L₁ L₂ : ℝ}
    (hf : HasIntrinsicGradLe b m f L₁) (hg : HasIntrinsicGradLe b m g L₂) :
    HasIntrinsicGradLe b m (f + g) (L₁ + L₂) :=
  ⟨fun x ↦ summable_edge_add_sq hb (hf.summable x) (hg.summable x),
   fun x ↦ (intrinsicGradNorm_add_le hb m (hf.summable x) (hg.summable x)).trans
     (add_le_add (hf.norm_le x) (hg.norm_le x))⟩

/-- Subadditivity of `HasIntrinsicGradLe` across finite sums. -/
theorem hasIntrinsicGradLe_finset_sum {ι : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (s : Finset ι) (f : ι → X → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, HasIntrinsicGradLe b m (f i) (L i)) :
    HasIntrinsicGradLe b m (∑ i ∈ s, f i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ by simp, fun x ↦ by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasIntrinsicGradLe_add hb (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Post-composing with a $1$-Lipschitz map $T : \mathbb{R} \to \mathbb{R}$ preserves
`HasIntrinsicGradLe`. -/
theorem hasIntrinsicGradLe_comp_one_lipschitz {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} {f : X → ℝ} {L : ℝ} (hf : HasIntrinsicGradLe b m f L)
    {T : ℝ → ℝ} (hT : ∀ s t, |T s - T t| ≤ |s - t|) :
    HasIntrinsicGradLe b m (T ∘ f) L := by
  have hterm : ∀ x y, b x y * (T (f x) - T (f y)) ^ 2 ≤ b x y * (f x - f y) ^ 2 := fun x y ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg x y)
    rw [← sq_abs (T (f x) - T (f y)), ← sq_abs (f x - f y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT (f x) (f y)) 2
  have hsum : ∀ x, Summable (fun y ↦ b x y * (T (f x) - T (f y)) ^ 2) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hterm x) (hf.summable x)
  refine ⟨hsum, fun x ↦ ?_⟩
  by_cases hm : 0 ≤ 1 / m x
  · refine (Real.sqrt_le_sqrt ?_).trans (hf.norm_le x)
    exact mul_le_mul_of_nonneg_left ((hsum x).tsum_le_tsum (hterm x) (hf.summable x)) hm
  · push Not at hm
    have hle0 : intrinsicGradSq b m (T ∘ f) x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hm.le
        (tsum_nonneg fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
    rw [intrinsicGradNorm_def, Real.sqrt_eq_zero_of_nonpos hle0]
    exact (intrinsicGradNorm_nonneg b m f x).trans (hf.norm_le x)

/-- A graph pseudometric $\sigma$ is intrinsic with respect to $(b, m)$ if
$\sum_{y \in X} b(x, y) \sigma(x, y)^2 < \infty$ and
$\frac{1}{m(x)} \sum_{y \in X} b(x, y) \sigma(x, y)^2 \le 1$ at every vertex $x \in X$. -/
def IsIntrinsic (b : X → X → ℝ) (m : X → ℝ) (σ : X → X → ℝ) : Prop :=
  IsGraphPseudoMetric σ ∧ (∀ x, Summable (fun y ↦ b x y * σ x y ^ 2)) ∧
    ∀ x, (1 / m x) * (∑' y, b x y * σ x y ^ 2) ≤ 1

lemma isIntrinsic_def (b : X → X → ℝ) (m : X → ℝ) (σ : X → X → ℝ) :
    IsIntrinsic b m σ =
      (IsGraphPseudoMetric σ ∧ (∀ x, Summable (fun y ↦ b x y * σ x y ^ 2)) ∧
        ∀ x, (1 / m x) * (∑' y, b x y * σ x y ^ 2) ≤ 1) := rfl

@[simp, grind =]
lemma isIntrinsic_iff (b : X → X → ℝ) (m : X → ℝ) (σ : X → X → ℝ) :
    IsIntrinsic b m σ ↔
      IsGraphPseudoMetric σ ∧ (∀ x, Summable (fun y ↦ b x y * σ x y ^ 2)) ∧
        ∀ x, (1 / m x) * (∑' y, b x y * σ x y ^ 2) ≤ 1 := Iff.rfl

lemma IsIntrinsic.toIsGraphPseudoMetric {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsic b m σ) : IsGraphPseudoMetric σ := hσ.1

lemma IsIntrinsic.summable {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsic b m σ) (x : X) : Summable (fun y ↦ b x y * σ x y ^ 2) := hσ.2.1 x

lemma IsIntrinsic.div_tsum_le {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsic b m σ) (x : X) :
    (1 / m x) * (∑' y, b x y * σ x y ^ 2) ≤ 1 := hσ.2.2 x

lemma IsIntrinsic.tsum_le {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsic b m σ) (hm : ∀ x, 0 < m x) (x : X) :
    (∑' y, b x y * σ x y ^ 2) ≤ m x := by
  have h := hσ.div_tsum_le x
  rwa [one_div_mul_eq_div, div_le_one (hm x)] at h

/-- A function $\sigma : X \to X \to \mathbb{R}$ is an intrinsic metric if it is an intrinsic
pseudometric that separates distinct vertices. -/
def IsIntrinsicMetric (b : X → X → ℝ) (m : X → ℝ) (σ : X → X → ℝ) : Prop :=
  IsIntrinsic b m σ ∧ ∀ x y, σ x y = 0 → x = y

lemma isIntrinsicMetric_def (b : X → X → ℝ) (m : X → ℝ) (σ : X → X → ℝ) :
    IsIntrinsicMetric b m σ = (IsIntrinsic b m σ ∧ ∀ x y, σ x y = 0 → x = y) := rfl

@[simp, grind =]
lemma isIntrinsicMetric_iff (b : X → X → ℝ) (m : X → ℝ) (σ : X → X → ℝ) :
    IsIntrinsicMetric b m σ ↔ IsIntrinsic b m σ ∧ ∀ x y, σ x y = 0 → x = y := Iff.rfl

lemma IsIntrinsicMetric.toIsIntrinsic {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsicMetric b m σ) : IsIntrinsic b m σ := hσ.1

lemma IsIntrinsicMetric.toIsGraphMetric {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsicMetric b m σ) : IsGraphMetric σ :=
  ⟨hσ.1.toIsGraphPseudoMetric, hσ.2⟩

lemma IsIntrinsicMetric.eq_of_eq_zero {b : X → X → ℝ} {m : X → ℝ} {σ : X → X → ℝ}
    (hσ : IsIntrinsicMetric b m σ) {x y : X} (h : σ x y = 0) : x = y := hσ.2 x y h

/-- Characterization of `IsIntrinsic` via finite-subset partial sums when $m > 0$. -/
theorem isIntrinsic_iff_finset_sum_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (σ : X → X → ℝ) :
    IsIntrinsic b m σ ↔
      IsGraphPseudoMetric σ ∧ ∀ x (s : Finset X), ∑ y ∈ s, b x y * σ x y ^ 2 ≤ m x := by
  refine ⟨fun hσ ↦ ⟨hσ.toIsGraphPseudoMetric, fun x s ↦ ?_⟩, fun ⟨hσ, hfin⟩ ↦ ⟨hσ, ?_, ?_⟩⟩
  · exact ((hσ.summable x).sum_le_tsum s fun y _ ↦
      mul_nonneg (hb.nonneg x y) (sq_nonneg _)).trans (hσ.tsum_le hm x)
  · exact fun x ↦ summable_of_sum_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)) (hfin x)
  · intro x
    have hsum : Summable (fun y ↦ b x y * σ x y ^ 2) :=
      summable_of_sum_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)) (hfin x)
    rw [one_div_mul_eq_div, div_le_one (hm x)]
    exact hsum.tsum_le_of_sum_le (hfin x)

/-- Comparison criterion for `IsIntrinsic`: any pseudometric bounded on positive-weight edges by a
weight $w$ satisfying the intrinsic bound is itself intrinsic. -/
theorem isIntrinsic_of_adj_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {σ w : X → X → ℝ}
    (hσ : IsGraphPseudoMetric σ) (hadj : ∀ x y, 0 < b x y → σ x y ≤ w x y)
    (hsum : ∀ x, Summable (fun y ↦ b x y * w x y ^ 2))
    (hle : ∀ x, (1 / m x) * (∑' y, b x y * w x y ^ 2) ≤ 1) :
    IsIntrinsic b m σ := by
  have hterm : ∀ x y, b x y * σ x y ^ 2 ≤ b x y * w x y ^ 2 := fun x y ↦ by
    rcases eq_or_lt_of_le (hb.nonneg x y) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hσ.nonneg x y) (hadj x y hpos) 2) hpos.le
  have hsum_σ : ∀ x, Summable (fun y ↦ b x y * σ x y ^ 2) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hterm x) (hsum x)
  refine ⟨hσ, hsum_σ, fun x ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left ((hsum_σ x).tsum_le_tsum (hterm x) (hsum x))
    (one_div_nonneg.mpr (hm x).le)).trans (hle x)

/-- The zero pseudometric is intrinsic for any $(b, m)$. -/
theorem isIntrinsic_zero (b : X → X → ℝ) (m : X → ℝ) : IsIntrinsic b m 0 :=
  ⟨isGraphPseudoMetric_zero, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The set of intrinsic pseudometrics on $(X, b, m)$ is convex. -/
theorem convex_setOf_isIntrinsic {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    Convex ℝ {σ : X → X → ℝ | IsIntrinsic b m σ} := by
  intro ρ hρ σ hσ a c ha hc hac
  rw [Set.mem_ofPred_eq, isIntrinsic_iff_finset_sum_le hb hm] at hρ hσ ⊢
  refine ⟨(hρ.1.smul ha).add (hσ.1.smul hc), fun x s ↦ ?_⟩
  have hterm : ∀ y ∈ s, b x y * ((a • ρ + c • σ) x y) ^ 2 ≤
      a * (b x y * ρ x y ^ 2) + c * (b x y * σ x y ^ 2) := fun y _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconv : (a * ρ x y + c * σ x y) ^ 2 ≤ a * ρ x y ^ 2 + c * σ x y ^ 2 := by
      have hdiff : 0 ≤ a * c * (ρ x y - σ x y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hc) (sq_nonneg _)
      nlinarith
    calc b x y * (a * ρ x y + c * σ x y) ^ 2
        ≤ b x y * (a * ρ x y ^ 2 + c * σ x y ^ 2) :=
          mul_le_mul_of_nonneg_left hconv (hb.nonneg x y)
      _ = a * (b x y * ρ x y ^ 2) + c * (b x y * σ x y ^ 2) := by ring
  calc ∑ y ∈ s, b x y * ((a • ρ + c • σ) x y) ^ 2
      ≤ ∑ y ∈ s, (a * (b x y * ρ x y ^ 2) + c * (b x y * σ x y ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = a * (∑ y ∈ s, b x y * ρ x y ^ 2) + c * (∑ y ∈ s, b x y * σ x y ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * m x + c * m x :=
        add_le_add (mul_le_mul_of_nonneg_left (hρ.2 x s) ha)
          (mul_le_mul_of_nonneg_left (hσ.2 x s) hc)
    _ = m x := by rw [← add_mul, hac, one_mul]

/-- A pointwise limit of intrinsic pseudometrics along a nontrivial filter is intrinsic. -/
theorem isIntrinsic_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {σseq : ι → X → X → ℝ} {σ : X → X → ℝ}
    (hseq : ∀ n, IsIntrinsic b m (σseq n))
    (htend : ∀ x y, Filter.Tendsto (fun n ↦ σseq n x y) l (nhds (σ x y))) :
    IsIntrinsic b m σ := by
  rw [isIntrinsic_iff_finset_sum_le hb hm]
  refine ⟨isGraphPseudoMetric_of_tendsto (fun n ↦ (hseq n).toIsGraphPseudoMetric) htend,
    fun x s ↦ ?_⟩
  have hlim : Filter.Tendsto (fun n ↦ ∑ y ∈ s, b x y * σseq n x y ^ 2) l
      (nhds (∑ y ∈ s, b x y * σ x y ^ 2)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((htend x a).pow 2).const_mul (b x a)).add ih
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    ((isIntrinsic_iff_finset_sum_le hb hm (σseq n)).mp (hseq n)).2 x s)

/-- **Discrete Rademacher Property**: if $\sigma$ is an intrinsic pseudometric and $f : X \to
\mathbb{R}$ is $L$-Lipschitz ($L \ge 0$) with respect to $\sigma$, then
$|\nabla_{b, m} f|(x) \le L$ for all $x \in X$. -/
theorem hasIntrinsicGradLe_of_lipschitz {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {σ : X → X → ℝ} (hσ : IsIntrinsic b m σ)
    {f : X → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * σ x y) :
    HasIntrinsicGradLe b m f L := by
  rw [hasIntrinsicGradLe_iff_tsum_le hm f hL]
  have hterm : ∀ x y, b x y * (f x - f y) ^ 2 ≤ L ^ 2 * (b x y * σ x y ^ 2) := fun x y ↦ by
    have hsq : (f x - f y) ^ 2 ≤ L ^ 2 * σ x y ^ 2 := by
      calc (f x - f y) ^ 2 = |f x - f y| ^ 2 := (sq_abs _).symm
        _ ≤ (L * σ x y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2
        _ = L ^ 2 * σ x y ^ 2 := mul_pow L (σ x y) 2
    calc b x y * (f x - f y) ^ 2 ≤ b x y * (L ^ 2 * σ x y ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hb.nonneg x y)
      _ = L ^ 2 * (b x y * σ x y ^ 2) := by ring
  have hsum : ∀ x, Summable (fun y ↦ b x y * (f x - f y) ^ 2) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hterm x) ((hσ.summable x).mul_left (L ^ 2))
  refine ⟨hsum, fun x ↦ ?_⟩
  calc (∑' y, b x y * (f x - f y) ^ 2)
      ≤ ∑' y, L ^ 2 * (b x y * σ x y ^ 2) :=
        (hsum x).tsum_le_tsum (hterm x) ((hσ.summable x).mul_left (L ^ 2))
    _ = L ^ 2 * ∑' y, b x y * σ x y ^ 2 := tsum_mul_left
    _ ≤ L ^ 2 * m x := mul_le_mul_of_nonneg_left (hσ.tsum_le hm x) (sq_nonneg L)

/-- Every distance slice $x \mapsto \sigma(z, x)$ of an intrinsic pseudometric satisfies
`HasIntrinsicGradLe b m (σ z) 1`. -/
theorem hasIntrinsicGradLe_slice {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {σ : X → X → ℝ} (hσ : IsIntrinsic b m σ) (z : X) :
    HasIntrinsicGradLe b m (σ z) 1 :=
  hasIntrinsicGradLe_of_lipschitz hb hm hσ zero_le_one fun x y ↦ by
    simpa using hσ.toIsGraphPseudoMetric.abs_sub_le_right z x y

/-- The function pseudometric `distOfFun f` is intrinsic if and only if
`HasIntrinsicGradLe b m f 1`. -/
@[grind =]
theorem isIntrinsic_distOfFun_iff (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) :
    IsIntrinsic b m (distOfFun f) ↔ HasIntrinsicGradLe b m f 1 := by
  rw [hasIntrinsicGradLe_iff_sq_le f zero_le_one, one_pow, isIntrinsic_iff]
  have hsq : ∀ x y, distOfFun f x y ^ 2 = (f x - f y) ^ 2 := fun x y ↦ sq_abs (f x - f y)
  simp only [hsq, isGraphPseudoMetric_distOfFun f, true_and, intrinsicGradSq_def]

end IntrinsicGradientAndMetric

/-! ### Path Pseudometrics, Universal Bound, Compactness, and Degree-Normalized Metric -/

section PathPseudoMetricAndCompactness

variable {X : Type*}

/-- Shortest-walk path pseudometric on `supportGraph b hb` induced by the symmetrized edge weight
$(u, v) \mapsto \min(w(u, v), w(v, u))$. -/
noncomputable def pathPseudoMetric (b : X → X → ℝ) (hb : IsGraphWeight b)
    (w : X → X → ℝ) (x y : X) : ℝ :=
  (supportGraph b hb).weightedDist (fun u v ↦ min (w u v) (w v u)) x y

lemma pathPseudoMetric_def (b : X → X → ℝ) (hb : IsGraphWeight b) (w : X → X → ℝ) (x y : X) :
    pathPseudoMetric b hb w x y =
      (supportGraph b hb).weightedDist (fun u v ↦ min (w u v) (w v u)) x y := rfl

/-- When $w$ is symmetric, `pathPseudoMetric` agrees with `weightedDist` for $w$ directly. -/
theorem pathPseudoMetric_eq_weightedDist_of_symm {b : X → X → ℝ} (hb : IsGraphWeight b)
    {w : X → X → ℝ} (hw : ∀ x y, w x y = w y x) (x y : X) :
    pathPseudoMetric b hb w x y = (supportGraph b hb).weightedDist w x y := by
  rw [pathPseudoMetric_def]
  have heq : (fun u v ↦ min (w u v) (w v u)) = w := by
    ext u v; rw [hw u v, min_self]
  rw [heq]

private lemma min_weight_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {w : X → X → ℝ}
    (hw : ∀ x y, 0 < b x y → 0 ≤ w x y) ⦃u v : X⦄ (h : (supportGraph b hb).Adj u v) :
    0 ≤ min (w u v) (w v u) := by
  rw [supportGraph_adj] at h
  have h' : 0 < b v u := hb.symm u v ▸ h
  exact le_min (hw u v h) (hw v u h')

/-- On a connected support graph with nonnegative edge weights, `pathPseudoMetric` is a graph
pseudometric. -/
theorem isGraphPseudoMetric_pathPseudoMetric {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {w : X → X → ℝ}
    (hw : ∀ x y, 0 < b x y → 0 ≤ w x y) :
    IsGraphPseudoMetric (pathPseudoMetric b hb w) :=
  ⟨fun x ↦ SimpleGraph.weightedDist_self (min_weight_nonneg hb hw) x,
   fun x y ↦ SimpleGraph.weightedDist_nonneg (min_weight_nonneg hb hw) x y,
   fun x y ↦ SimpleGraph.weightedDist_symm (fun u v ↦ min_comm (w u v) (w v u)) x y,
   fun x y z ↦ SimpleGraph.weightedDist_triangle hconn (min_weight_nonneg hb hw) x y z⟩

/-- Along an edge $b(x, y) > 0$, `pathPseudoMetric b hb w x y` is bounded by $w(x, y)$. -/
theorem pathPseudoMetric_adj_le {b : X → X → ℝ} (hb : IsGraphWeight b) {w : X → X → ℝ}
    (hw : ∀ x y, 0 < b x y → 0 ≤ w x y) {x y : X} (hadj : 0 < b x y) :
    pathPseudoMetric b hb w x y ≤ w x y :=
  (SimpleGraph.weightedDist_adj_le (min_weight_nonneg hb hw) hadj).trans (min_le_left _ _)

/-- **Maximality of `pathPseudoMetric`**: on a connected support graph, `pathPseudoMetric b hb w`
dominates every graph pseudometric $\sigma$ satisfying $\sigma(x, y) \le w(x, y)$ on edges. -/
theorem le_pathPseudoMetric_of_adj_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {w σ : X → X → ℝ}
    (hσ : IsGraphPseudoMetric σ) (hadj : ∀ x y, 0 < b x y → σ x y ≤ w x y) (x y : X) :
    σ x y ≤ pathPseudoMetric b hb w x y := by
  have hwalk : ∀ {u v : X} (p : (supportGraph b hb).Walk u v),
      σ u v ≤ p.weight (fun a c ↦ min (w a c) (w c a)) := by
    intro u v p
    induction p with
    | nil => simp [hσ.diag]
    | @cons a c z h q ih =>
      rw [SimpleGraph.Walk.weight_cons]
      rw [supportGraph_adj] at h
      have h' : 0 < b c a := hb.symm a c ▸ h
      have hedge : σ a c ≤ min (w a c) (w c a) :=
        le_min (hadj a c h) ((hσ.symm a c).trans_le (hadj c a h'))
      exact (hσ.triangle a c z).trans (add_le_add hedge ih)
  have hne : {r : ℝ | ∃ p : (supportGraph b hb).Walk x y,
      p.weight (fun a c ↦ min (w a c) (w c a)) = r}.Nonempty :=
    let ⟨p⟩ := hconn x y; ⟨_, p, rfl⟩
  exact le_csInf hne fun _ ⟨p, hp⟩ ↦ hp ▸ hwalk p

/-- On a connected locally finite weighted graph with strictly positive edge weights $w$,
`pathPseudoMetric` is a graph metric. -/
theorem isGraphMetric_pathPseudoMetric {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hlf : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {w : X → X → ℝ} (hw : ∀ x y, 0 < b x y → 0 < w x y) :
    IsGraphMetric (pathPseudoMetric b hb w) := by
  let _ : (supportGraph b hb).LocallyFinite := hlf.locallyFiniteSupportGraph hb
  have hw_pos : ∀ ⦃u v : X⦄, (supportGraph b hb).Adj u v → 0 < min (w u v) (w v u) := by
    intro u v h
    rw [supportGraph_adj] at h
    exact lt_min (hw u v h) (hw v u (hb.symm u v ▸ h))
  refine ⟨isGraphPseudoMetric_pathPseudoMetric hb hconn fun x y h ↦ (hw x y h).le,
    fun x y h0 ↦ (SimpleGraph.weightedDist_eq_zero_iff hconn hw_pos).mp h0⟩

/-- On a connected locally finite weighted graph with strictly positive edge weights, the metric
topology induced by `pathPseudoMetric` is discrete. -/
theorem discreteTopology_metricSpace_pathPseudoMetric {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hlf : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {w : X → X → ℝ} (hw : ∀ x y, 0 < b x y → 0 < w x y) :
    let _ : MetricSpace X :=
      metricSpaceOfIsGraphMetric (isGraphMetric_pathPseudoMetric hb hlf hconn hw)
    DiscreteTopology X := by
  let _ : (supportGraph b hb).LocallyFinite := hlf.locallyFiniteSupportGraph hb
  let _ : MetricSpace X :=
    metricSpaceOfIsGraphMetric (isGraphMetric_pathPseudoMetric hb hlf hconn hw)
  have hw_pos : (supportGraph b hb).IsPosEdgeWeight (fun u v ↦ min (w u v) (w v u)) :=
    ⟨fun u v h ↦ lt_min (hw u v h) (hw v u (hb.symm u v ▸ h)),
     fun u v ↦ min_comm (w u v) (w v u)⟩
  rw [discreteTopology_iff_isOpen_singleton]
  intro u
  have hopen_wm : IsOpen ({(supportGraph b hb).toWeightedMetric _ hconn hw_pos u} :
      Set ((supportGraph b hb).WeightedMetric _ hconn hw_pos)) := isOpen_discrete _
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_wm _ rfl
  have hball : Metric.ball u r = {u} := by
    ext v
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hvu ↦ hvu ▸ by simpa [dist_self] using hr_pos⟩
    have hmem : (supportGraph b hb).toWeightedMetric _ hconn hw_pos v ∈
        Metric.ball ((supportGraph b hb).toWeightedMetric _ hconn hw_pos u) r := by
      rw [Metric.mem_ball, SimpleGraph.dist_toWeightedMetric]
      exact hv
    exact congrArg SimpleGraph.WeightedMetric.val (Set.mem_singleton_iff.mp (hr_sub hmem))
  rw [← hball]
  exact Metric.isOpen_ball

/-- Sufficient condition for `pathPseudoMetric b hb w` to be intrinsic. -/
theorem isIntrinsic_pathPseudoMetric {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {w : X → X → ℝ} (hw0 : ∀ x y, 0 < b x y → 0 ≤ w x y)
    (hsum : ∀ x, Summable (fun y ↦ b x y * w x y ^ 2))
    (hle : ∀ x, (1 / m x) * (∑' y, b x y * w x y ^ 2) ≤ 1) :
    IsIntrinsic b m (pathPseudoMetric b hb w) :=
  isIntrinsic_of_adj_le hb hm (isGraphPseudoMetric_pathPseudoMetric hb hconn hw0)
    (fun _ _ ↦ pathPseudoMetric_adj_le hb hw0) hsum hle

/-- Universal edge bound $s_{b, m}(x, y) = \sqrt{m(y)} / \sqrt{b(x, y)}$ dominating every
intrinsic pseudometric on edges $b(x, y) > 0$. -/
noncomputable def universalEdgeBound (b : X → X → ℝ) (m : X → ℝ) (x y : X) : ℝ :=
  Real.sqrt (m y) / Real.sqrt (b x y)

lemma universalEdgeBound_def (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    universalEdgeBound b m x y = Real.sqrt (m y) / Real.sqrt (b x y) := rfl

@[simp, grind =]
lemma universalEdgeBound_apply (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    universalEdgeBound b m x y = Real.sqrt (m y) / Real.sqrt (b x y) := rfl

/-- Every intrinsic pseudometric satisfies $\sigma(x, y) \le \sqrt{m(y)} / \sqrt{b(x, y)}$ on
positive-weight edges $b(x, y) > 0$. -/
theorem le_universalEdgeBound_of_isIntrinsic {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {σ : X → X → ℝ} (hσ : IsIntrinsic b m σ)
    {x y : X} (hadj : 0 < b x y) :
    σ x y ≤ universalEdgeBound b m x y := by
  have hsingle : b y x * σ y x ^ 2 ≤ m y := by
    simpa using ((isIntrinsic_iff_finset_sum_le hb hm σ).mp hσ).2 y {x}
  rw [hb.symm y x, hσ.toIsGraphPseudoMetric.symm y x] at hsingle
  rw [universalEdgeBound_apply, le_div_iff₀ (Real.sqrt_pos.mpr hadj)]
  have hmul : Real.sqrt (b x y * σ x y ^ 2) ≤ Real.sqrt (m y) := Real.sqrt_le_sqrt hsingle
  rwa [Real.sqrt_mul hadj.le, Real.sqrt_sq (hσ.toIsGraphPseudoMetric.nonneg x y), mul_comm]
    at hmul

/-- On a connected support graph, `pathPseudoMetric b hb (universalEdgeBound b m)` uniformly bounds
every intrinsic pseudometric on $(X, b, m)$. -/
theorem le_pathPseudoMetric_universalEdgeBound {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {σ : X → X → ℝ} (hσ : IsIntrinsic b m σ) (x y : X) :
    σ x y ≤ pathPseudoMetric b hb (universalEdgeBound b m) x y :=
  le_pathPseudoMetric_of_adj_le hb hconn hσ.toIsGraphPseudoMetric
    (fun _ _ ↦ le_universalEdgeBound_of_isIntrinsic hb hm hσ) x y

/-- The set of intrinsic pseudometrics is closed in $X \to X \to \mathbb{R}$ equipped with the
topology of pointwise convergence. -/
theorem isClosed_setOf_isIntrinsic {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsClosed {σ : X → X → ℝ | IsIntrinsic b m σ} := by
  have evalCont : ∀ x y : X, Continuous (fun σ : X → X → ℝ ↦ σ x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply x)
  have heq_set : {σ : X → X → ℝ | IsIntrinsic b m σ} =
      (⋂ x, {σ | σ x x = 0}) ∩
      (⋂ (x) (y), {σ | 0 ≤ σ x y}) ∩
      (⋂ (x) (y), {σ | σ x y = σ y x}) ∩
      (⋂ (x) (y) (z), {σ | σ x z ≤ σ x y + σ y z}) ∩
      (⋂ (x) (s : Finset X), {σ | ∑ y ∈ s, b x y * σ x y ^ 2 ≤ m x}) := by
    ext σ
    simp only [Set.mem_ofPred_eq, isIntrinsic_iff_finset_sum_le hb hm, isGraphPseudoMetric_iff,
      Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [heq_set]
  have hsum_cont : ∀ (x : X) (s : Finset X),
      Continuous fun σ : X → X → ℝ ↦ ∑ y ∈ s, b x y * σ x y ^ 2 := fun x s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((evalCont x a).pow 2).const_mul (b x a)).add ih
  refine ((((isClosed_iInter fun x ↦ isClosed_eq (evalCont x x) continuous_const).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const (evalCont x y))).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (evalCont x y) (evalCont y x))).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
      isClosed_le (evalCont x z) ((evalCont x y).add (evalCont y z)))).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun s ↦
      isClosed_le (hsum_cont x s) continuous_const)

/-- **Pointwise Compactness of Intrinsic Pseudometrics**: on a connected weighted graph $(X, b)$
with positive measure $m$, `{σ : X → X → ℝ | IsIntrinsic b m σ}` is compact in the product
topology. -/
theorem isCompact_setOf_isIntrinsic {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsCompact {σ : X → X → ℝ | IsIntrinsic b m σ} := by
  let U : X → X → ℝ := pathPseudoMetric b hb (universalEdgeBound b m)
  let B : Set (X → X → ℝ) :=
    Set.pi Set.univ fun x ↦ Set.pi Set.univ fun y ↦ Set.Icc 0 (U x y)
  have hB : IsCompact B :=
    isCompact_univ_pi fun x ↦ isCompact_univ_pi fun y ↦ isCompact_Icc
  refine hB.of_isClosed_subset (isClosed_setOf_isIntrinsic hb hm) fun σ hσ x _ y _ ↦ ?_
  exact ⟨hσ.toIsGraphPseudoMetric.nonneg x y,
    le_pathPseudoMetric_universalEdgeBound hb hconn hm hσ x y⟩

/-- Uncurried form of pointwise compactness of intrinsic pseudometrics on $X \times X \to
\mathbb{R}$. -/
theorem isCompact_setOf_isIntrinsic_uncurried {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsCompact {f : X × X → ℝ | IsIntrinsic b m (Function.curry f)} := by
  have hcont : Continuous (Function.uncurry : (X → X → ℝ) → X × X → ℝ) :=
    continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  have himg : {f : X × X → ℝ | IsIntrinsic b m (Function.curry f)} =
      Function.uncurry '' {σ : X → X → ℝ | IsIntrinsic b m σ} := by
    ext f
    exact ⟨fun hf ↦ ⟨Function.curry f, hf, rfl⟩, fun ⟨σ, hσ, hfeq⟩ ↦ hfeq ▸ hσ⟩
  rw [himg]
  exact (isCompact_setOf_isIntrinsic hb hconn hm).image hcont

/-- Degree-normalized symmetric edge weight
$w_{\deg}(x, y) = \min(\sqrt{m(x)} / \sqrt{\deg_b(x)}, \sqrt{m(y)} / \sqrt{\deg_b(y)})$. -/
noncomputable def degNormWeight (b : X → X → ℝ) (m : X → ℝ) (x y : X) : ℝ :=
  min (Real.sqrt (m x) / Real.sqrt (weightedDegree b x))
    (Real.sqrt (m y) / Real.sqrt (weightedDegree b y))

lemma degNormWeight_def (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    degNormWeight b m x y =
      min (Real.sqrt (m x) / Real.sqrt (weightedDegree b x))
        (Real.sqrt (m y) / Real.sqrt (weightedDegree b y)) := rfl

@[simp, grind =]
lemma degNormWeight_apply (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    degNormWeight b m x y =
      min (Real.sqrt (m x) / Real.sqrt (weightedDegree b x))
        (Real.sqrt (m y) / Real.sqrt (weightedDegree b y)) := rfl

private lemma weightedDegree_pos_of_edge_pos {b : X → X → ℝ} (hb : IsGraphWeight b)
    {x y : X} (hpos : 0 < b x y) : 0 < weightedDegree b x := by
  rw [weightedDegree_def]
  exact lt_of_lt_of_le hpos ((hb.summable x).le_tsum y fun z _ ↦ hb.nonneg x z)

/-- On any connected weighted graph $(X, b)$ with positive measure $m$, the path pseudometric
induced by `degNormWeight b m` is intrinsic. -/
theorem isIntrinsic_pathPseudoMetric_degNormWeight {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsIntrinsic b m (pathPseudoMetric b hb (degNormWeight b m)) := by
  have hw0 : ∀ x y, 0 < b x y → 0 ≤ degNormWeight b m x y := fun x y _ ↦
    le_min (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hterm : ∀ x y, b x y * degNormWeight b m x y ^ 2 ≤
      b x y * (m x / weightedDegree b x) := fun x y ↦ by
    rcases eq_or_lt_of_le (hb.nonneg x y) with h0 | hpos
    · simp [← h0]
    · have hdeg : 0 < weightedDegree b x := weightedDegree_pos_of_edge_pos hb hpos
      have hle_min : degNormWeight b m x y ≤ Real.sqrt (m x) / Real.sqrt (weightedDegree b x) :=
        min_le_left _ _
      have hsq : degNormWeight b m x y ^ 2 ≤ m x / weightedDegree b x := by
        calc degNormWeight b m x y ^ 2
            ≤ (Real.sqrt (m x) / Real.sqrt (weightedDegree b x)) ^ 2 :=
              pow_le_pow_left₀ (hw0 x y hpos) hle_min 2
          _ = m x / weightedDegree b x := by
              rw [div_pow, Real.sq_sqrt (hm x).le, Real.sq_sqrt hdeg.le]
      exact mul_le_mul_of_nonneg_left hsq hpos.le
  have hsum : ∀ x, Summable (fun y ↦ b x y * degNormWeight b m x y ^ 2) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hterm x) ((hb.summable x).mul_right (m x / weightedDegree b x))
  refine isIntrinsic_pathPseudoMetric hb hconn hm hw0 hsum fun x ↦ ?_
  calc (1 / m x) * (∑' y, b x y * degNormWeight b m x y ^ 2)
      ≤ (1 / m x) * ∑' y, b x y * (m x / weightedDegree b x) :=
        mul_le_mul_of_nonneg_left ((hsum x).tsum_le_tsum (hterm x)
          ((hb.summable x).mul_right _)) (one_div_nonneg.mpr (hm x).le)
    _ = (1 / m x) * (weightedDegree b x * (m x / weightedDegree b x)) := by
        rw [tsum_mul_right, weightedDegree_def]
    _ ≤ 1 := by
        by_cases hdeg0 : weightedDegree b x = 0
        · simp [hdeg0]
        · have hne : m x ≠ 0 := (hm x).ne'
          field_simp [hdeg0, hne]
          exact le_rfl

/-- On a connected locally finite weighted graph $(X, b)$ with positive measure $m$, the path
pseudometric induced by `degNormWeight b m` is an intrinsic metric. -/
theorem isIntrinsicMetric_pathPseudoMetric_degNormWeight {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hlf : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) :
    IsIntrinsicMetric b m (pathPseudoMetric b hb (degNormWeight b m)) := by
  have hw_pos : ∀ x y, 0 < b x y → 0 < degNormWeight b m x y := fun x y hpos ↦ by
    have hx : 0 < weightedDegree b x := weightedDegree_pos_of_edge_pos hb hpos
    have hy : 0 < weightedDegree b y := weightedDegree_pos_of_edge_pos hb (hb.symm x y ▸ hpos)
    exact lt_min (div_pos (Real.sqrt_pos.mpr (hm x)) (Real.sqrt_pos.mpr hx))
      (div_pos (Real.sqrt_pos.mpr (hm y)) (Real.sqrt_pos.mpr hy))
  exact ⟨isIntrinsic_pathPseudoMetric_degNormWeight hb hconn hm,
    fun _ _ h ↦ (isGraphMetric_pathPseudoMetric hb hlf hconn hw_pos).eq_of_eq_zero h⟩

end PathPseudoMetricAndCompactness

end WeightedGraph
