/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Horofunction.PointwiseMetricFunctional
public import PaperLib.Topology.MetricSpace.WeakMetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Spaces of Bi-Lipschitz Metrics and Jacobian / Derivative Distortion

This module develops function-space and metric-space distortion geometry under standard Lean
axioms:

1. **Bi-Lipschitz equivalent metric spaces** (`PaperLib.Metric.BiLipschitzMetric`): the space of
   metrics on a metric space `(X, dist)` bi-Lipschitz equivalent to `dist`, endowed with the
   Thompson-type logarithmic supremum-ratio metric `PaperLib.Metric.biLipschitzMetricDist` and its
   asymmetric hemi-metric components `PaperLib.Metric.upperBiLipschitzRatio`.
2. **Isometric log-embedding and completeness** (`PaperLib.Metric.biLipschitzLogEmbed`,
   `PaperLib.Metric.busemannSupHemiDist`, `PaperLib.Metric.busemannInfHemiDist`): the isometric
   embedding $\mathcal{F}(d)(x, y) = \log d(x, y) - \log \mathrm{dist}(x, y)$ into bounded
   continuous functions on the off-diagonal complement `(Set.univ : Set X).offDiag`, completeness
   of `PaperLib.Metric.BiLipschitzMetric X`, and the pointwise horofunction evaluation lower bound.
3. **Pullback action of bi-Lipschitz self-maps** (`PaperLib.Metric.IsBiLipschitzSelfMap`,
   `PaperLib.Metric.pullbackBiLipschitzMetric`): non-expansiveness of $d \mapsto T^* d$ under
   injective bi-Lipschitz self-maps and exact isometry when $T$ is surjective.
4. **Projective log-ratio, derivative, and Jacobian distortion**
   (`PaperLib.Metric.hilbertLogDistortion`, `PaperLib.Metric.derivDistortion`,
   `PaperLib.Metric.jacobianDetWithin`, `PaperLib.Metric.jacobianDistortion`):
   $\sup_{x, y \in \Omega} \bigl|\log \frac{|J_f(x)|}{|J_g(x)|} \frac{|J_g(y)|}{|J_f(y)|}\bigr|$,
   non-expansiveness under precomposition by self-maps of $\Omega$, invariance under bijections,
   and nontrivial witnesses on $\mathbb{R}$ and Euclidean spaces.

## Main definitions

- `PaperLib.Metric.BiLipschitzMetric`, `PaperLib.Metric.baseMetric`,
  `PaperLib.Metric.upperBiLipschitzRatio`, `PaperLib.Metric.biLipschitzMetricDist`: space of
  bi-Lipschitz metrics with its hemi-metric and metric.
- `PaperLib.Metric.biLipschitzLogEmbed`, `PaperLib.Metric.busemannSupHemiDist`,
  `PaperLib.Metric.busemannInfHemiDist`: log-isometric embedding into `BoundedContinuousFunction`
  and Busemann pointwise supremum and dual supremum hemi-metrics.
- `PaperLib.Metric.IsBiLipschitzSelfMap`, `PaperLib.Metric.pullbackBiLipschitzMetric`: pullback of
  bi-Lipschitz metrics by bi-Lipschitz self-maps.
- `PaperLib.Metric.hilbertLogDistortion`, `PaperLib.Metric.derivDistortion`,
  `PaperLib.Metric.jacobianDetWithin`, `PaperLib.Metric.absJacobianDetWithin`,
  `PaperLib.Metric.jacobianDistortion`: projective log-ratio, derivative, and Jacobian distortion
  metrics.

## Main results

- `PaperLib.Metric.isHemiMetric_upperBiLipschitzRatio`,
  `PaperLib.Metric.instMetricSpaceBiLipschitzMetric`,
  `PaperLib.Metric.biLipschitzMetric_le_exp_dist_mul`: hemi-metric, metric space, and exponential
  comparison on `PaperLib.Metric.BiLipschitzMetric X`.
- `PaperLib.Metric.busemannSupHemiDist_biLipschitzLogEmbed`,
  `PaperLib.Metric.isometry_biLipschitzLogEmbed`,
  `PaperLib.Metric.instCompleteSpaceBiLipschitzMetric`,
  `PaperLib.Metric.exists_eval_lt_busemannInfHemiDist`: isometric log-embedding, completeness, and
  horofunction evaluation lower bound.
- `PaperLib.Metric.dist_pullback_le`, `PaperLib.Metric.dist_pullback_eq_of_surjective`: pullback
  non-expansiveness and isometry.
- `PaperLib.Metric.hilbertLogDistortion_comp_le`, `PaperLib.Metric.derivDistortion_comp_le`,
  `PaperLib.Metric.jacobianDetWithin_comp`, `PaperLib.Metric.jacobianDistortion_comp_le`,
  `PaperLib.Metric.jacobianDistortion_comp_eq_of_bijOn`,
  `PaperLib.Metric.jacobianDetWithin_eq_det_toMatrix`: projective, derivative, and Jacobian
  distortion bounds and invariances.

## References

- Michel Marie Deza and Elena Deza, *Encyclopedia of Distances*, Springer, 2014,
  `doi:10.1007/978-3-662-44342-2`.
- A. C. Thompson, *On certain contraction mappings in a partially ordered vector space*,
  Proc. Amer. Math. Soc. **14** (1963), 438–443, `doi:10.1090/s0002-9939-1963-0149237-7`.
-/

public section

open Filter Function Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PaperLib.Metric

open _root_.Metric (IsHemiMetric hemiHorofunction hemiHorofunction_apply ratioSet ratioSet_def
  mem_ratioSet ratioSet_nonempty supRatio supRatio_def supRatio_pos le_supRatio_of_mem supRatio_le
  logSupRatio logSupRatio_def logSupRatio_self logSupRatio_triangle symLogSupRatio
  symLogSupRatio_eq_max_logSupRatio symLogSupRatio_comm symLogSupRatio_triangle)

/-! ### 1. Space of Bi-Lipschitz Equivalent Metrics and Log-Isometric Embedding -/

section BiLipschitzMetricSpace

private lemma ne_of_mem_univ_offDiag {X : Type*} {p : X × X}
    (hp : p ∈ (Set.univ : Set X).offDiag) : p.1 ≠ p.2 :=
  (Set.mem_offDiag.mp hp).2.2

/-- A metric on a metric space `(X, dist)` that is bi-Lipschitz equivalent to `dist`. -/
structure BiLipschitzMetric (X : Type*) [MetricSpace X] where
  /-- Distance function underlying a bi-Lipschitz equivalent metric. -/
  toFun : X → X → ℝ
  /-- Nonnegativity of distance. -/
  nonneg' : ∀ x y : X, 0 ≤ toFun x y
  /-- Zero distance on the diagonal. -/
  self' : ∀ x : X, toFun x x = 0
  /-- Symmetry of distance. -/
  symm' : ∀ x y : X, toFun x y = toFun y x
  /-- Triangle inequality. -/
  triangle' : ∀ x y z : X, toFun x z ≤ toFun x y + toFun y z
  /-- Existence of a bi-Lipschitz equivalence constant relative to `dist`. -/
  exists_biLipschitz_const :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : X, C⁻¹ * dist x y ≤ toFun x y ∧ toFun x y ≤ C * dist x y

namespace BiLipschitzMetric

variable {X : Type*} [MetricSpace X]

instance instFunLike : FunLike (BiLipschitzMetric X) X (X → ℝ) where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by
    cases d₁; cases d₂; cases h; rfl

@[ext]
lemma ext {d₁ d₂ : BiLipschitzMetric X} (h : ∀ x y, d₁ x y = d₂ x y) : d₁ = d₂ :=
  DFunLike.coe_injective (by funext x y; exact h x y)

@[simp]
lemma apply_self (d : BiLipschitzMetric X) (x : X) : d x x = 0 := d.self' x

lemma apply_comm (d : BiLipschitzMetric X) (x y : X) : d x y = d y x := d.symm' x y

lemma nonneg (d : BiLipschitzMetric X) (x y : X) : 0 ≤ d x y := d.nonneg' x y

lemma triangle (d : BiLipschitzMetric X) (x y z : X) : d x z ≤ d x y + d y z :=
  d.triangle' x y z

lemma pos_of_ne (d : BiLipschitzMetric X) {x y : X} (hxy : x ≠ y) : 0 < d x y := by
  obtain ⟨C, hC, hbounds⟩ := d.exists_biLipschitz_const
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hC_pos) (dist_pos.mpr hxy)) (hbounds x y).1

lemma eq_zero_iff (d : BiLipschitzMetric X) {x y : X} : d x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ d.apply_self x⟩
  by_contra hne
  exact (d.pos_of_ne hne).ne' h

@[continuity, fun_prop]
lemma continuous (d : BiLipschitzMetric X) : Continuous (fun p : X × X ↦ d p.1 p.2) := by
  obtain ⟨C, hC, hbounds⟩ := d.exists_biLipschitz_const
  rw [_root_.Metric.continuous_iff]
  intro ⟨x₀, y₀⟩ ε hε
  refine ⟨ε / (2 * C), div_pos hε (by positivity), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxy
  have h1 : d x y ≤ d x₀ y₀ + d x x₀ + d y y₀ := by
    have t1 : d x y ≤ d x x₀ + d x₀ y := d.triangle x x₀ y
    have t2 : d x₀ y ≤ d x₀ y₀ + d y₀ y := d.triangle x₀ y₀ y
    rw [d.apply_comm y₀ y] at t2
    linarith
  have h2 : d x₀ y₀ ≤ d x y + d x x₀ + d y y₀ := by
    have t1 : d x₀ y₀ ≤ d x₀ x + d x y₀ := d.triangle x₀ x y₀
    rw [d.apply_comm x₀ x] at t1
    have t2 : d x y₀ ≤ d x y + d y y₀ := d.triangle x y y₀
    linarith
  have hx : d x x₀ < ε / 2 := by
    calc d x x₀ ≤ C * dist x x₀ := (hbounds x x₀).2
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hxy.1 (by positivity)
      _ = ε / 2 := by field_simp
  have hy : d y y₀ < ε / 2 := by
    calc d y y₀ ≤ C * dist y y₀ := (hbounds y y₀).2
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hxy.2 (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Equipping `X` with the `MetricSpace` structure determined by `d : BiLipschitzMetric X`. -/
@[expose, instance_reducible]
noncomputable def toMetricSpace (d : BiLipschitzMetric X) : MetricSpace X where
  dist := d
  dist_self := d.apply_self
  dist_comm := d.apply_comm
  dist_triangle := d.triangle
  eq_of_dist_eq_zero h := d.eq_zero_iff.mp h

end BiLipschitzMetric

variable {X : Type*} [MetricSpace X]

variable (X) in
/-- The canonical reference metric `dist` as an element of `PaperLib.Metric.BiLipschitzMetric X`. -/
@[expose]
def baseMetric : BiLipschitzMetric X where
  toFun x y := dist x y
  nonneg' _ _ := dist_nonneg
  self' := dist_self
  symm' := dist_comm
  triangle' := dist_triangle
  exists_biLipschitz_const := ⟨1, le_rfl, fun x y ↦ by simp⟩

@[simp]
lemma baseMetric_apply (x y : X) : baseMetric X x y = dist x y := rfl

instance instInhabitedBiLipschitzMetric : Inhabited (BiLipschitzMetric X) := ⟨baseMetric X⟩

/-- One-sided logarithmic supremum ratio $\log \sup_{x \neq y} (d_2(x, y) / d_1(x, y))$ on
`PaperLib.Metric.BiLipschitzMetric X`. -/
noncomputable def upperBiLipschitzRatio (d₁ d₂ : BiLipschitzMetric X) : ℝ :=
  logSupRatio (fun p : X × X ↦ d₂ p.1 p.2) (fun p : X × X ↦ d₁ p.1 p.2)
    (Set.univ : Set X).offDiag

/-- Definitional expansion of `PaperLib.Metric.upperBiLipschitzRatio`. -/
theorem upperBiLipschitzRatio_def (d₁ d₂ : BiLipschitzMetric X) :
    upperBiLipschitzRatio d₁ d₂ =
      logSupRatio (fun p : X × X ↦ d₂ p.1 p.2) (fun p : X × X ↦ d₁ p.1 p.2)
        (Set.univ : Set X).offDiag := by
  rw [upperBiLipschitzRatio]

/-- Symmetric Thompson-type bi-Lipschitz distance
$D(d_1, d_2) = \max\bigl(\log \sup_{x \neq y} \frac{d_2(x, y)}{d_1(x, y)},\;
\log \sup_{x \neq y} \frac{d_1(x, y)}{d_2(x, y)}\bigr)$. -/
noncomputable def biLipschitzMetricDist (d₁ d₂ : BiLipschitzMetric X) : ℝ :=
  symLogSupRatio (fun p : X × X ↦ d₂ p.1 p.2) (fun p : X × X ↦ d₁ p.1 p.2)
    (Set.univ : Set X).offDiag

/-- Definitional expansion of `PaperLib.Metric.biLipschitzMetricDist`. -/
theorem biLipschitzMetricDist_def (d₁ d₂ : BiLipschitzMetric X) :
    biLipschitzMetricDist d₁ d₂ =
      symLogSupRatio (fun p : X × X ↦ d₂ p.1 p.2) (fun p : X × X ↦ d₁ p.1 p.2)
        (Set.univ : Set X).offDiag := by
  rw [biLipschitzMetricDist]

lemma biLipschitzMetricDist_eq_max (d₁ d₂ : BiLipschitzMetric X) :
    biLipschitzMetricDist d₁ d₂ =
      max (upperBiLipschitzRatio d₁ d₂) (upperBiLipschitzRatio d₂ d₁) := by
  rw [biLipschitzMetricDist, symLogSupRatio_eq_max_logSupRatio, upperBiLipschitzRatio,
    upperBiLipschitzRatio]

private lemma bddAbove_ratioSet_biLipschitzMetric (d₁ d₂ : BiLipschitzMetric X) :
    BddAbove (ratioSet (fun p : X × X ↦ d₂ p.1 p.2)
      (fun p : X × X ↦ d₁ p.1 p.2) (Set.univ : Set X).offDiag) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := d₁.exists_biLipschitz_const
  obtain ⟨C₂, hC₂, hb₂⟩ := d₂.exists_biLipschitz_const
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂
  refine ⟨C₁ * C₂, fun _ ⟨⟨x, y⟩, hmem, hEq⟩ ↦ hEq ▸ ?_⟩
  have hxy : x ≠ y := ne_of_mem_univ_offDiag hmem
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hnum : d₂ x y ≤ C₂ * dist x y := (hb₂ x y).2
  have hden : C₁⁻¹ * dist x y ≤ d₁ x y := (hb₁ x y).1
  calc d₂ x y / d₁ x y
      ≤ (C₂ * dist x y) / (C₁⁻¹ * dist x y) :=
        div_le_div₀ (mul_nonneg hC₂_pos.le hd_pos.le) hnum
          (mul_pos (inv_pos.mpr hC₁_pos) hd_pos) hden
    _ = C₁ * C₂ := by field_simp

private lemma mem_univ_offDiag_of_ne {X : Type*} {x y : X} (hxy : x ≠ y) :
    (x, y) ∈ (Set.univ : Set X).offDiag :=
  Set.mem_offDiag.mpr ⟨Set.mem_univ x, Set.mem_univ y, hxy⟩

private lemma upperBiLipschitzRatio_eq_zero_of_subsingleton [Subsingleton X]
    (d₁ d₂ : BiLipschitzMetric X) : upperBiLipschitzRatio d₁ d₂ = 0 := by
  have hemp : (Set.univ : Set X).offDiag = ∅ := Set.offDiag_eq_empty.mpr Set.subsingleton_univ
  rw [upperBiLipschitzRatio, logSupRatio_def, supRatio_def, ratioSet_def, hemp, Set.image_empty,
    Real.sSup_empty, Real.log_zero]

@[simp]
lemma upperBiLipschitzRatio_self (d : BiLipschitzMetric X) :
    upperBiLipschitzRatio d d = 0 := by
  by_cases hnt : Nontrivial X
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact logSupRatio_self ⟨(x, y), mem_univ_offDiag_of_ne hxy⟩
      fun p hp ↦ (d.pos_of_ne (ne_of_mem_univ_offDiag hp)).ne'
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact upperBiLipschitzRatio_eq_zero_of_subsingleton d d

/-- Oriented triangle inequality for `PaperLib.Metric.upperBiLipschitzRatio`. -/
theorem upperBiLipschitzRatio_triangle (d₁ d₂ d₃ : BiLipschitzMetric X) :
    upperBiLipschitzRatio d₁ d₃ ≤
      upperBiLipschitzRatio d₁ d₂ + upperBiLipschitzRatio d₂ d₃ := by
  by_cases hnt : Nontrivial X
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    rw [upperBiLipschitzRatio, upperBiLipschitzRatio, upperBiLipschitzRatio]
    exact (logSupRatio_triangle ⟨(x, y), mem_univ_offDiag_of_ne hxy⟩
      (fun p hp ↦ d₃.pos_of_ne (ne_of_mem_univ_offDiag hp))
      (fun p hp ↦ d₂.pos_of_ne (ne_of_mem_univ_offDiag hp))
      (fun p hp ↦ d₁.pos_of_ne (ne_of_mem_univ_offDiag hp))
      (bddAbove_ratioSet_biLipschitzMetric d₂ d₃)
      (bddAbove_ratioSet_biLipschitzMetric d₁ d₂)).trans_eq (add_comm _ _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    simp [upperBiLipschitzRatio_eq_zero_of_subsingleton]

variable (X) in
/-- `PaperLib.Metric.upperBiLipschitzRatio` is an asymmetric hemi-metric on
`PaperLib.Metric.BiLipschitzMetric X`. -/
theorem isHemiMetric_upperBiLipschitzRatio :
    IsHemiMetric (upperBiLipschitzRatio : BiLipschitzMetric X → BiLipschitzMetric X → ℝ) :=
  ⟨upperBiLipschitzRatio_self, upperBiLipschitzRatio_triangle⟩

/-- Equality of bi-Lipschitz metrics from vanishing `PaperLib.Metric.biLipschitzMetricDist`. -/
theorem eq_of_biLipschitzMetricDist_eq_zero {d₁ d₂ : BiLipschitzMetric X}
    (h : biLipschitzMetricDist d₁ d₂ = 0) : d₁ = d₂ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmax : max (upperBiLipschitzRatio d₁ d₂) (upperBiLipschitzRatio d₂ d₁) = 0 :=
      (biLipschitzMetricDist_eq_max d₁ d₂).symm.trans h
    have h1 : upperBiLipschitzRatio d₁ d₂ ≤ 0 := hmax ▸ le_max_left _ _
    have h2 : upperBiLipschitzRatio d₂ d₁ ≤ 0 := hmax ▸ le_max_right _ _
    have hpos1 : 0 < d₁ x y := d₁.pos_of_ne hxy
    have hpos2 : 0 < d₂ x y := d₂.pos_of_ne hxy
    have hmem : (x, y) ∈ (Set.univ : Set X).offDiag := mem_univ_offDiag_of_ne hxy
    have hle1 : d₂ x y ≤ d₁ x y := by
      have hlog : Real.log (d₂ x y / d₁ x y) ≤ 0 :=
        (Real.log_le_log (div_pos hpos2 hpos1)
          (le_supRatio_of_mem (a := (x, y)) hmem
            (bddAbove_ratioSet_biLipschitzMetric d₁ d₂))).trans h1
      exact (div_le_one hpos1).mp ((Real.log_nonpos_iff (div_pos hpos2 hpos1).le).mp hlog)
    have hle2 : d₁ x y ≤ d₂ x y := by
      have hlog : Real.log (d₁ x y / d₂ x y) ≤ 0 :=
        (Real.log_le_log (div_pos hpos1 hpos2)
          (le_supRatio_of_mem (a := (x, y)) hmem
            (bddAbove_ratioSet_biLipschitzMetric d₂ d₁))).trans h2
      exact (div_le_one hpos2).mp ((Real.log_nonpos_iff (div_pos hpos1 hpos2).le).mp hlog)
    exact le_antisymm hle2 hle1

/-- The Thompson-type metric space structure on `PaperLib.Metric.BiLipschitzMetric X`. -/
noncomputable instance instMetricSpaceBiLipschitzMetric : MetricSpace (BiLipschitzMetric X) where
  dist := biLipschitzMetricDist
  dist_self d := by simp [biLipschitzMetricDist_eq_max]
  dist_comm d₁ d₂ := by
    rw [biLipschitzMetricDist, biLipschitzMetricDist]
    exact symLogSupRatio_comm _ _ _
  dist_triangle d₁ d₂ d₃ := by
    by_cases hnt : Nontrivial X
    · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      rw [biLipschitzMetricDist, biLipschitzMetricDist, biLipschitzMetricDist]
      exact (symLogSupRatio_triangle ⟨(x, y), mem_univ_offDiag_of_ne hxy⟩
        (fun p hp ↦ d₃.pos_of_ne (ne_of_mem_univ_offDiag hp))
        (fun p hp ↦ d₂.pos_of_ne (ne_of_mem_univ_offDiag hp))
        (fun p hp ↦ d₁.pos_of_ne (ne_of_mem_univ_offDiag hp))
        (bddAbove_ratioSet_biLipschitzMetric d₂ d₃) (bddAbove_ratioSet_biLipschitzMetric d₃ d₂)
        (bddAbove_ratioSet_biLipschitzMetric d₁ d₂)
        (bddAbove_ratioSet_biLipschitzMetric d₂ d₁)).trans_eq (add_comm _ _)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      simp [biLipschitzMetricDist_eq_max, upperBiLipschitzRatio_eq_zero_of_subsingleton]
  eq_of_dist_eq_zero := eq_of_biLipschitzMetricDist_eq_zero

@[simp]
lemma dist_biLipschitzMetric_eq (d₁ d₂ : BiLipschitzMetric X) :
    dist d₁ d₂ = biLipschitzMetricDist d₁ d₂ := rfl

/-- Two-sided exponential comparison $d_2(x, y) \le e^{D(d_1, d_2)} d_1(x, y)$ between any two
metrics in `PaperLib.Metric.BiLipschitzMetric X`. -/
theorem biLipschitzMetric_le_exp_dist_mul (d₁ d₂ : BiLipschitzMetric X) (x y : X) :
    d₂ x y ≤ Real.exp (dist d₁ d₂) * d₁ x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos1 : 0 < d₁ x y := d₁.pos_of_ne hxy
    have hpos2 : 0 < d₂ x y := d₂.pos_of_ne hxy
    have hlog : Real.log (d₂ x y / d₁ x y) ≤ dist d₁ d₂ := by
      have h1 : Real.log (d₂ x y / d₁ x y) ≤ upperBiLipschitzRatio d₁ d₂ :=
        Real.log_le_log (div_pos hpos2 hpos1)
          (le_supRatio_of_mem (mem_univ_offDiag_of_ne hxy)
            (bddAbove_ratioSet_biLipschitzMetric d₁ d₂))
      exact h1.trans ((le_max_left _ _).trans_eq (biLipschitzMetricDist_eq_max d₁ d₂).symm)
    have hdiv : d₂ x y / d₁ x y ≤ Real.exp (dist d₁ d₂) :=
      (Real.log_le_iff_le_exp (div_pos hpos2 hpos1)).mp hlog
    exact (div_le_iff₀ hpos1).mp hdiv

/-- Pointwise supremum hemi-metric $p(g - f) = \sup_{z \in \alpha} (g(z) - f(z))$ on bounded
continuous functions $\alpha \to_b \mathbb{R}$. -/
noncomputable def busemannSupHemiDist {α : Type*} [TopologicalSpace α] (f g : α →ᵇ ℝ) : ℝ :=
  sSup (Set.range fun z ↦ g z - f z)

/-- Dual pointwise supremum hemi-metric $p(f - g) = \sup_{z \in \alpha} (f(z) - g(z))$ on bounded
continuous functions $\alpha \to_b \mathbb{R}$. -/
noncomputable def busemannInfHemiDist {α : Type*} [TopologicalSpace α] (f g : α →ᵇ ℝ) : ℝ :=
  sSup (Set.range fun z ↦ f z - g z)

lemma busemannSupHemiDist_def {α : Type*} [TopologicalSpace α] (f g : α →ᵇ ℝ) :
    busemannSupHemiDist f g = sSup (Set.range fun z ↦ g z - f z) := by
  rw [busemannSupHemiDist]

@[simp]
lemma busemannInfHemiDist_eq_sup {α : Type*} [TopologicalSpace α] (f g : α →ᵇ ℝ) :
    busemannInfHemiDist f g = busemannSupHemiDist g f := by
  rw [busemannInfHemiDist, busemannSupHemiDist]

@[simp]
lemma busemannSupHemiDist_self {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) :
    busemannSupHemiDist f f = 0 := by
  by_cases hne : Nonempty α
  · simp [busemannSupHemiDist]
  · rw [not_nonempty_iff] at hne
    rw [busemannSupHemiDist_def, Set.range_eq_empty_iff.mpr hne, Real.sSup_empty]

lemma busemannInfHemiDist_self {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) :
    busemannInfHemiDist f f = 0 := by
  simp

private lemma bddAbove_range_sub_bcf {α : Type*} [TopologicalSpace α] (f g : α →ᵇ ℝ) :
    BddAbove (Set.range fun z ↦ g z - f z) :=
  ⟨‖g‖ + ‖f‖, by rintro _ ⟨z, rfl⟩; linarith [g.apply_le_norm z, f.neg_norm_le_apply z]⟩

/-- `PaperLib.Metric.busemannSupHemiDist` is a hemi-metric on `α →ᵇ ℝ`. -/
theorem isHemiMetric_busemannSupHemiDist (α : Type*) [TopologicalSpace α] :
    IsHemiMetric (busemannSupHemiDist : (α →ᵇ ℝ) → (α →ᵇ ℝ) → ℝ) := by
  refine ⟨busemannSupHemiDist_self, fun f g h ↦ ?_⟩
  by_cases hne : Nonempty α
  · rw [busemannSupHemiDist_def, busemannSupHemiDist_def, busemannSupHemiDist_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    have h1 : g z - f z ≤ sSup (Set.range fun z ↦ g z - f z) :=
      le_csSup (bddAbove_range_sub_bcf f g) ⟨z, rfl⟩
    have h2 : h z - g z ≤ sSup (Set.range fun z ↦ h z - g z) :=
      le_csSup (bddAbove_range_sub_bcf g h) ⟨z, rfl⟩
    linarith
  · rw [not_nonempty_iff] at hne
    rw [busemannSupHemiDist_def, busemannSupHemiDist_def, busemannSupHemiDist_def,
      Set.range_eq_empty_iff.mpr hne, Set.range_eq_empty_iff.mpr hne,
      Set.range_eq_empty_iff.mpr hne, Real.sSup_empty, add_zero]

/-- `PaperLib.Metric.busemannInfHemiDist` is a hemi-metric on `α →ᵇ ℝ`. -/
theorem isHemiMetric_busemannInfHemiDist (α : Type*) [TopologicalSpace α] :
    IsHemiMetric (busemannInfHemiDist : (α →ᵇ ℝ) → (α →ᵇ ℝ) → ℝ) := by
  refine ⟨busemannInfHemiDist_self, fun f g h ↦ ?_⟩
  rw [busemannInfHemiDist_eq_sup, busemannInfHemiDist_eq_sup, busemannInfHemiDist_eq_sup,
    add_comm]
  exact (isHemiMetric_busemannSupHemiDist α).triangle h g f

/-- On any topological space `α`, the supremum norm distance on `α →ᵇ ℝ` decomposes as
$\mathrm{dist}(f, g) = \max\bigl(\sup_z (g(z) - f(z)),\; \sup_z (f(z) - g(z))\bigr)$. -/
theorem dist_eq_max_busemannSupHemiDist {α : Type*} [TopologicalSpace α]
    (f g : α →ᵇ ℝ) :
    dist f g = max (busemannSupHemiDist f g) (busemannSupHemiDist g f) := by
  by_cases hne : Nonempty α
  · have hmax_nonneg : 0 ≤ max (busemannSupHemiDist f g) (busemannSupHemiDist g f) := by
      obtain ⟨z0⟩ := hne
      have h1 : g z0 - f z0 ≤ busemannSupHemiDist f g :=
        le_csSup (bddAbove_range_sub_bcf f g) ⟨z0, rfl⟩
      have h2 : f z0 - g z0 ≤ busemannSupHemiDist g f :=
        le_csSup (bddAbove_range_sub_bcf g f) ⟨z0, rfl⟩
      linarith [le_max_left (busemannSupHemiDist f g) (busemannSupHemiDist g f),
        le_max_right (busemannSupHemiDist f g) (busemannSupHemiDist g f)]
    apply le_antisymm
    · rw [BoundedContinuousFunction.dist_le hmax_nonneg]
      intro z
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor
      · exact (le_csSup (bddAbove_range_sub_bcf g f) ⟨z, rfl⟩).trans (le_max_right _ _)
      · exact (le_csSup (bddAbove_range_sub_bcf f g) ⟨z, rfl⟩).trans (le_max_left _ _)
    · refine max_le ?_ ?_
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        exact (le_abs_self _).trans ((abs_sub_comm (g z) (f z)).trans_le
          ((Real.dist_eq (f z) (g z)).symm.trans_le
            (BoundedContinuousFunction.dist_coe_le_dist z)))
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        exact (le_abs_self _).trans
          ((Real.dist_eq (f z) (g z)).symm.trans_le
            (BoundedContinuousFunction.dist_coe_le_dist z))
  · rw [not_nonempty_iff] at hne
    have hfg : f = g := by ext z; exact (hne.false z).elim
    subst hfg
    simp

/-- Pointwise horofunction evaluation lower bound for `PaperLib.Metric.busemannInfHemiDist`: for
every $f \in (\alpha \to_b \mathbb{R})$ and $\delta > 0$ (with $\alpha$ nonempty), there exists a
single point $z \in \alpha$ such that $-g(z) - \delta < h_f(g)$ simultaneously for all
$g \in (\alpha \to_b \mathbb{R})$, where $h_f(g) = p(f - g) - p(f)$. -/
theorem exists_eval_lt_busemannInfHemiDist {α : Type*} [TopologicalSpace α] [Nonempty α]
    (f : α →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : α, ∀ g : α →ᵇ ℝ, -(g z) - δ < hemiHorofunction busemannInfHemiDist 0 f g := by
  have hlt : busemannInfHemiDist f 0 - δ < sSup (Set.range fun z ↦ f z - (0 : α →ᵇ ℝ) z) := by
    rw [busemannInfHemiDist_eq_sup, busemannSupHemiDist_def]; linarith
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero] at hz
  refine ⟨z, fun g ↦ ?_⟩
  rw [hemiHorofunction_apply]
  have hfg : f z - g z ≤ busemannInfHemiDist f g := by
    rw [busemannInfHemiDist_eq_sup, busemannSupHemiDist_def]
    exact le_csSup (bddAbove_range_sub_bcf g f) ⟨z, rfl⟩
  linarith

/-- The logarithmic embedding $\mathcal{F}(d)(x, y) = \log d(x, y) - \log \mathrm{dist}(x, y)$
from `PaperLib.Metric.BiLipschitzMetric X` into bounded continuous functions on
`(Set.univ : Set X).offDiag`. -/
noncomputable def biLipschitzLogEmbed (d : BiLipschitzMetric X) :
    (Set.univ : Set X).offDiag →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : (Set.univ : Set X).offDiag ↦ Real.log (d p.1.1 p.1.2) - Real.log (dist p.1.1 p.1.2))
    (by
      have hc1 : Continuous (fun p : (Set.univ : Set X).offDiag ↦ d p.1.1 p.1.2) :=
        d.continuous.comp continuous_subtype_val
      have hc2 : Continuous (fun p : (Set.univ : Set X).offDiag ↦ dist p.1.1 p.1.2) :=
        continuous_dist.comp continuous_subtype_val
      exact Continuous.sub
        (continuous_iff_continuousAt.mpr fun p : (Set.univ : Set X).offDiag ↦
          (Real.continuousAt_log (d.pos_of_ne (ne_of_mem_univ_offDiag p.2)).ne').comp
            (f := fun q : (Set.univ : Set X).offDiag ↦ d q.1.1 q.1.2) hc1.continuousAt)
        (continuous_iff_continuousAt.mpr fun p : (Set.univ : Set X).offDiag ↦
          (Real.continuousAt_log (dist_pos.mpr (ne_of_mem_univ_offDiag p.2)).ne').comp
            (f := fun q : (Set.univ : Set X).offDiag ↦ dist q.1.1 q.1.2) hc2.continuousAt))
    (Real.log d.exists_biLipschitz_const.choose)
    (fun p ↦ by
      set C := d.exists_biLipschitz_const.choose
      have hC : 1 ≤ C := d.exists_biLipschitz_const.choose_spec.1
      have hb := d.exists_biLipschitz_const.choose_spec.2 p.1.1 p.1.2
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
      have hne : p.1.1 ≠ p.1.2 := ne_of_mem_univ_offDiag p.2
      have hd0 : 0 < dist p.1.1 p.1.2 := dist_pos.mpr hne
      have hd : 0 < d p.1.1 p.1.2 := d.pos_of_ne hne
      rw [Real.norm_eq_abs, ← Real.log_div hd.ne' hd0.ne', abs_le]
      constructor
      · rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hC_pos) ((le_div_iff₀ hd0).mpr hb.1)
      · exact Real.log_le_log (div_pos hd hd0) ((div_le_iff₀ hd0).mpr hb.2))

@[simp]
lemma biLipschitzLogEmbed_apply (d : BiLipschitzMetric X) (p : (Set.univ : Set X).offDiag) :
    biLipschitzLogEmbed d p = Real.log (d p.1.1 p.1.2) - Real.log (dist p.1.1 p.1.2) := by
  rw [biLipschitzLogEmbed]; rfl

@[simp]
lemma biLipschitzLogEmbed_baseMetric :
    biLipschitzLogEmbed (baseMetric X) = 0 := by
  ext p; simp

/-- `PaperLib.Metric.biLipschitzLogEmbed` preserves the one-sided logarithmic supremum ratio
$\log \sup_{x \neq y} (d_2(x, y) / d_1(x, y))$. -/
theorem busemannSupHemiDist_biLipschitzLogEmbed (d₁ d₂ : BiLipschitzMetric X) :
    busemannSupHemiDist (biLipschitzLogEmbed d₁) (biLipschitzLogEmbed d₂) =
      upperBiLipschitzRatio d₁ d₂ := by
  by_cases hnt : Nontrivial X
  · obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    have hmem₀ : (x₀, y₀) ∈ (Set.univ : Set X).offDiag := mem_univ_offDiag_of_ne hxy₀
    have hne : Nonempty (Set.univ : Set X).offDiag := ⟨⟨(x₀, y₀), hmem₀⟩⟩
    have hbdd := bddAbove_ratioSet_biLipschitzMetric d₁ d₂
    have hpos : 0 < supRatio (fun p : X × X ↦ d₂ p.1 p.2)
        (fun p : X × X ↦ d₁ p.1 p.2) (Set.univ : Set X).offDiag :=
      supRatio_pos ⟨(x₀, y₀), hmem₀⟩
        (fun p hp ↦ d₂.pos_of_ne (ne_of_mem_univ_offDiag hp))
        (fun p hp ↦ d₁.pos_of_ne (ne_of_mem_univ_offDiag hp)) hbdd
    refine le_antisymm ?_ ?_
    · rw [busemannSupHemiDist_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨⟨x, y⟩, hmem⟩, rfl⟩
      have hxy : x ≠ y := ne_of_mem_univ_offDiag hmem
      have h1 : 0 < d₁ x y := d₁.pos_of_ne hxy
      have h2 : 0 < d₂ x y := d₂.pos_of_ne hxy
      have hsub : biLipschitzLogEmbed d₂ ⟨(x, y), hmem⟩ - biLipschitzLogEmbed d₁ ⟨(x, y), hmem⟩ =
          Real.log (d₂ x y / d₁ x y) := by
        simp only [biLipschitzLogEmbed_apply]
        rw [Real.log_div h2.ne' h1.ne']
        ring
      change biLipschitzLogEmbed d₂ ⟨(x, y), hmem⟩ - biLipschitzLogEmbed d₁ ⟨(x, y), hmem⟩ ≤
        upperBiLipschitzRatio d₁ d₂
      rw [hsub]
      exact Real.log_le_log (div_pos h2 h1) (le_supRatio_of_mem hmem hbdd)
    · rw [upperBiLipschitzRatio, logSupRatio_def, Real.log_le_iff_le_exp hpos]
      refine supRatio_le ⟨(x₀, y₀), hmem₀⟩ fun ⟨x, y⟩ hmem ↦ ?_
      have hxy : x ≠ y := ne_of_mem_univ_offDiag hmem
      have h1 : 0 < d₁ x y := d₁.pos_of_ne hxy
      have h2 : 0 < d₂ x y := d₂.pos_of_ne hxy
      rw [← Real.log_le_iff_le_exp (div_pos h2 h1)]
      have hsub : Real.log (d₂ x y / d₁ x y) =
          biLipschitzLogEmbed d₂ ⟨(x, y), hmem⟩ - biLipschitzLogEmbed d₁ ⟨(x, y), hmem⟩ := by
        simp only [biLipschitzLogEmbed_apply]
        rw [Real.log_div h2.ne' h1.ne']
        ring
      rw [hsub]
      exact le_csSup (bddAbove_range_sub_bcf (biLipschitzLogEmbed d₁) (biLipschitzLogEmbed d₂))
        ⟨⟨(x, y), hmem⟩, rfl⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hemp : IsEmpty (Set.univ : Set X).offDiag :=
      ⟨fun ⟨⟨x, y⟩, hmem⟩ ↦ ne_of_mem_univ_offDiag hmem (Subsingleton.elim x y)⟩
    have h1 : busemannSupHemiDist (biLipschitzLogEmbed d₁) (biLipschitzLogEmbed d₂) = 0 := by
      rw [busemannSupHemiDist_def, Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
    exact h1.trans (upperBiLipschitzRatio_eq_zero_of_subsingleton d₁ d₂).symm

/-- `PaperLib.Metric.biLipschitzLogEmbed` is an isometric embedding from
`PaperLib.Metric.BiLipschitzMetric X` into the Banach space `(Set.univ : Set X).offDiag →ᵇ ℝ`. -/
theorem isometry_biLipschitzLogEmbed :
    Isometry (biLipschitzLogEmbed : BiLipschitzMetric X → ((Set.univ : Set X).offDiag →ᵇ ℝ)) := by
  rw [isometry_iff_dist_eq]
  intro d₁ d₂
  rw [dist_biLipschitzMetric_eq, biLipschitzMetricDist_eq_max,
    dist_eq_max_busemannSupHemiDist, busemannSupHemiDist_biLipschitzLogEmbed,
    busemannSupHemiDist_biLipschitzLogEmbed]

/-- `PaperLib.Metric.BiLipschitzMetric X` is a complete metric space for every metric space `X`. -/
noncomputable instance instCompleteSpaceBiLipschitzMetric :
    CompleteSpace (BiLipschitzMetric X) := by
  classical
  refine _root_.Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hnt : Nontrivial X
  · obtain ⟨f, hf⟩ := CompleteSpace.complete (hu.map isometry_biLipschitzLogEmbed.uniformContinuous)
    let C : ℝ := Real.exp ‖f‖
    have hC : 1 ≤ C := Real.one_le_exp (norm_nonneg f)
    have hlimit_pt : ∀ p : (Set.univ : Set X).offDiag,
        Tendsto (fun n ↦ u n p.1.1 p.1.2) atTop
          (𝓝 (Real.exp (f p) * dist p.1.1 p.1.2)) := by
      intro p
      have heval : Tendsto (fun n ↦ biLipschitzLogEmbed (u n) p) atTop (𝓝 (f p)) :=
        (BoundedContinuousFunction.lipschitz_eval_const p).continuous.continuousAt.tendsto.comp hf
      have hexp : Tendsto (fun n ↦ Real.exp (biLipschitzLogEmbed (u n) p) * dist p.1.1 p.1.2)
          atTop (𝓝 (Real.exp (f p) * dist p.1.1 p.1.2)) :=
        (Real.continuous_exp.continuousAt.tendsto.comp heval).mul_const (dist p.1.1 p.1.2)
      refine hexp.congr fun n ↦ ?_
      have hne : p.1.1 ≠ p.1.2 := ne_of_mem_univ_offDiag p.2
      have hu_pos : 0 < u n p.1.1 p.1.2 := (u n).pos_of_ne hne
      have hd_pos : 0 < dist p.1.1 p.1.2 := dist_pos.mpr hne
      simp only [biLipschitzLogEmbed_apply]
      rw [Real.exp_sub, Real.exp_log hu_pos, Real.exp_log hd_pos, div_mul_cancel₀ _ hd_pos.ne']
    let dLimFun : X → X → ℝ := fun x y ↦
      if h : x = y then 0 else Real.exp (f ⟨(x, y), mem_univ_offDiag_of_ne h⟩) * dist x y
    have hdLim_tend : ∀ x y : X, Tendsto (fun n ↦ u n x y) atTop (𝓝 (dLimFun x y)) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp [dLimFun]
      · simp only [dLimFun]
        rw [dite_eq_right (fun h ↦ False.elim (hxy h))]
        exact hlimit_pt ⟨(x, y), mem_univ_offDiag_of_ne hxy⟩
    let dLim : BiLipschitzMetric X :=
      { toFun := dLimFun
        nonneg' := fun x y ↦ by
          by_cases hxy : x = y
          · simp [dLimFun, hxy]
          · simp only [dLimFun]
            rw [dite_eq_right (fun h ↦ False.elim (hxy h))]
            exact mul_nonneg (Real.exp_pos _).le dist_nonneg
        self' := fun x ↦ by simp [dLimFun]
        symm' := fun x y ↦ tendsto_nhds_unique (hdLim_tend x y)
          ((hdLim_tend y x).congr fun n ↦ (u n).apply_comm y x)
        triangle' := fun x y z ↦ le_of_tendsto_of_tendsto' (hdLim_tend x z)
          ((hdLim_tend x y).add (hdLim_tend y z)) fun n ↦ (u n).triangle x y z
        exists_biLipschitz_const := ⟨C, hC, fun x y ↦ by
          by_cases hxy : x = y
          · subst hxy; simp [dLimFun]
          · simp only [dLimFun]
            rw [dite_eq_right (fun h ↦ False.elim (hxy h))]
            have hd_nonneg : (0 : ℝ) ≤ dist x y := dist_nonneg
            constructor
            · refine mul_le_mul_of_nonneg_right ?_ hd_nonneg
              rw [show C⁻¹ = Real.exp (-‖f‖) from (Real.exp_neg ‖f‖).symm]
              exact Real.exp_le_exp.mpr (f.neg_norm_le_apply ⟨(x, y), mem_univ_offDiag_of_ne hxy⟩)
            · exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (f.apply_le_norm ⟨(x, y), mem_univ_offDiag_of_ne hxy⟩))
                hd_nonneg⟩ }
    have h_embed : biLipschitzLogEmbed dLim = f := by
      ext ⟨⟨x, y⟩, hmem⟩
      have hne' : x ≠ y := ne_of_mem_univ_offDiag hmem
      have hd_pos : 0 < dist x y := dist_pos.mpr hne'
      change Real.log (dLimFun x y) - Real.log (dist x y) = f ⟨(x, y), hmem⟩
      simp only [dLimFun]
      rw [dite_eq_right (fun h ↦ False.elim (hne' h)), Real.log_mul (Real.exp_pos _).ne' hd_pos.ne',
        Real.log_exp]
      ring
    refine ⟨dLim, ?_⟩
    rw [isometry_biLipschitzLogEmbed.tendsto_nhds_iff, h_embed]
    exact hf
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨baseMetric X, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have hzero : ∀ n, dist (u n) (baseMetric X) = 0 := fun n ↦ by
      have heq : u n = baseMetric X := BiLipschitzMetric.ext fun x y ↦ by
        simp [Subsingleton.elim x y]
      rw [heq, dist_self]
    simp [hzero]

end BiLipschitzMetricSpace

/-! ### 2. Pullback Action of Bi-Lipschitz Self-Maps -/

section PullbackAction

variable {X : Type*} [MetricSpace X]

/-- A self-map $T : X \to X$ is bi-Lipschitz onto its image if there exists $K \ge 1$ such that
$K^{-1}\,\mathrm{dist}(x, y) \le \mathrm{dist}(Tx, Ty) \le K\,\mathrm{dist}(x, y)$ for all
$x, y \in X$. Surjectivity onto $X$ is not required. -/
@[expose]
def IsBiLipschitzSelfMap (T : X → X) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : X, K⁻¹ * dist x y ≤ dist (T x) (T y) ∧ dist (T x) (T y) ≤ K * dist x y

lemma isBiLipschitzSelfMap_iff {T : X → X} :
    IsBiLipschitzSelfMap T ↔
      ∃ K : ℝ, 1 ≤ K ∧
        ∀ x y : X, K⁻¹ * dist x y ≤ dist (T x) (T y) ∧ dist (T x) (T y) ≤ K * dist x y := Iff.rfl

lemma isBiLipschitzSelfMap_id : IsBiLipschitzSelfMap (id : X → X) :=
  ⟨1, le_rfl, fun x y ↦ by simp⟩

lemma IsBiLipschitzSelfMap.injective {T : X → X} (hT : IsBiLipschitzSelfMap T) :
    Function.Injective T := by
  obtain ⟨K, hK, hb⟩ := hT
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  intro x y hxy
  by_contra hne
  have hpos : 0 < dist (T x) (T y) :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hK_pos) (dist_pos.mpr hne)) (hb x y).1
  rw [hxy, dist_self] at hpos
  exact lt_irrefl 0 hpos

lemma IsBiLipschitzSelfMap.uniformContinuous {T : X → X} (hT : IsBiLipschitzSelfMap T) :
    UniformContinuous T := by
  obtain ⟨K, hK, hb⟩ := hT
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  exact (LipschitzWith.of_dist_le_mul (K := ⟨K, hK_pos.le⟩) fun x y ↦ (hb x y).2).uniformContinuous

@[continuity, fun_prop]
lemma IsBiLipschitzSelfMap.continuous {T : X → X} (hT : IsBiLipschitzSelfMap T) :
    Continuous T :=
  hT.uniformContinuous.continuous

lemma IsBiLipschitzSelfMap.comp {T₁ T₂ : X → X}
    (h₁ : IsBiLipschitzSelfMap T₁) (h₂ : IsBiLipschitzSelfMap T₂) :
    IsBiLipschitzSelfMap (T₁ ∘ T₂) := by
  obtain ⟨K₁, hK₁, hb₁⟩ := h₁
  obtain ⟨K₂, hK₂, hb₂⟩ := h₂
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le hK₁ hK₂, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc (K₁ * K₂)⁻¹ * dist x y
        = K₁⁻¹ * (K₂⁻¹ * dist x y) := by rw [mul_inv, mul_assoc]
      _ ≤ K₁⁻¹ * dist (T₂ x) (T₂ y) :=
        mul_le_mul_of_nonneg_left (hb₂ x y).1 (inv_nonneg.mpr hK₁_pos.le)
      _ ≤ dist (T₁ (T₂ x)) (T₁ (T₂ y)) := (hb₁ (T₂ x) (T₂ y)).1
  · calc dist (T₁ (T₂ x)) (T₁ (T₂ y))
        ≤ K₁ * dist (T₂ x) (T₂ y) := (hb₁ (T₂ x) (T₂ y)).2
      _ ≤ K₁ * (K₂ * dist x y) := mul_le_mul_of_nonneg_left (hb₂ x y).2 hK₁_pos.le
      _ = (K₁ * K₂) * dist x y := by rw [mul_assoc]

/-- The pullback metric $(T^* d)(x, y) = d(Tx, Ty)$ induced by a bi-Lipschitz self-map
$T : X \to X$ on `PaperLib.Metric.BiLipschitzMetric X`. -/
@[expose]
def pullbackBiLipschitzMetric {T : X → X} (hT : IsBiLipschitzSelfMap T)
    (d : BiLipschitzMetric X) : BiLipschitzMetric X where
  toFun x y := d (T x) (T y)
  nonneg' x y := d.nonneg (T x) (T y)
  self' x := d.apply_self (T x)
  symm' x y := d.apply_comm (T x) (T y)
  triangle' x y z := d.triangle (T x) (T y) (T z)
  exists_biLipschitz_const := by
    obtain ⟨C, hC, hbd⟩ := d.exists_biLipschitz_const
    obtain ⟨K, hK, hbT⟩ := hT
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    refine ⟨C * K, one_le_mul_of_one_le_of_one_le hC hK, fun x y ↦ ⟨?_, ?_⟩⟩
    · calc (C * K)⁻¹ * dist x y
          = C⁻¹ * (K⁻¹ * dist x y) := by rw [mul_inv, mul_assoc]
        _ ≤ C⁻¹ * dist (T x) (T y) :=
          mul_le_mul_of_nonneg_left (hbT x y).1 (inv_nonneg.mpr hC_pos.le)
        _ ≤ d (T x) (T y) := (hbd (T x) (T y)).1
    · calc d (T x) (T y)
          ≤ C * dist (T x) (T y) := (hbd (T x) (T y)).2
        _ ≤ C * (K * dist x y) := mul_le_mul_of_nonneg_left (hbT x y).2 hC_pos.le
        _ = (C * K) * dist x y := by rw [mul_assoc]

@[simp]
lemma pullbackBiLipschitzMetric_apply {T : X → X} (hT : IsBiLipschitzSelfMap T)
    (d : BiLipschitzMetric X) (x y : X) :
    pullbackBiLipschitzMetric hT d x y = d (T x) (T y) := rfl

@[simp]
lemma pullbackBiLipschitzMetric_id (d : BiLipschitzMetric X) :
    pullbackBiLipschitzMetric (isBiLipschitzSelfMap_id (X := X)) d = d := by
  ext x y; rfl

lemma pullbackBiLipschitzMetric_comp {T₁ T₂ : X → X}
    (h₁ : IsBiLipschitzSelfMap T₁) (h₂ : IsBiLipschitzSelfMap T₂) (d : BiLipschitzMetric X) :
    pullbackBiLipschitzMetric (h₁.comp h₂) d =
      pullbackBiLipschitzMetric h₂ (pullbackBiLipschitzMetric h₁ d) := by
  ext x y; rfl

omit [MetricSpace X] in
private lemma image_pair_offDiag_subset {T : X → X} (hInj : Function.Injective T) :
    (fun p : X × X ↦ (T p.1, T p.2)) '' (Set.univ : Set X).offDiag ⊆
      (Set.univ : Set X).offDiag := by
  rintro _ ⟨⟨x, y⟩, hmem, rfl⟩
  exact mem_univ_offDiag_of_ne fun hEq ↦ ne_of_mem_univ_offDiag hmem (hInj hEq)

omit [MetricSpace X] in
private lemma image_pair_offDiag_eq_of_surjective {T : X → X} (hInj : Function.Injective T)
    (hSurj : Function.Surjective T) :
    (fun p : X × X ↦ (T p.1, T p.2)) '' (Set.univ : Set X).offDiag =
      (Set.univ : Set X).offDiag := by
  refine subset_antisymm (image_pair_offDiag_subset hInj) ?_
  rintro ⟨u, v⟩ huv
  obtain ⟨x, rfl⟩ := hSurj u
  obtain ⟨y, rfl⟩ := hSurj v
  exact ⟨(x, y), mem_univ_offDiag_of_ne fun hxy ↦
    ne_of_mem_univ_offDiag huv (congrArg T hxy), rfl⟩

/-- Pullback by any bi-Lipschitz self-map $T : X \to X$ is non-expansive for
`PaperLib.Metric.upperBiLipschitzRatio`. -/
theorem upperBiLipschitzRatio_pullback_le {T : X → X} (hT : IsBiLipschitzSelfMap T)
    (d₁ d₂ : BiLipschitzMetric X) :
    upperBiLipschitzRatio (pullbackBiLipschitzMetric hT d₁) (pullbackBiLipschitzMetric hT d₂) ≤
      upperBiLipschitzRatio d₁ d₂ := by
  by_cases hnt : Nontrivial X
  · obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    have hmem₀ : (x₀, y₀) ∈ (Set.univ : Set X).offDiag := mem_univ_offDiag_of_ne hxy₀
    have hbdd := bddAbove_ratioSet_biLipschitzMetric d₁ d₂
    have hpos : 0 < supRatio (fun p : X × X ↦ d₂ (T p.1) (T p.2))
        (fun p : X × X ↦ d₁ (T p.1) (T p.2)) (Set.univ : Set X).offDiag :=
      supRatio_pos ⟨(x₀, y₀), hmem₀⟩
        (fun p hp ↦ (pullbackBiLipschitzMetric hT d₂).pos_of_ne (ne_of_mem_univ_offDiag hp))
        (fun p hp ↦ (pullbackBiLipschitzMetric hT d₁).pos_of_ne (ne_of_mem_univ_offDiag hp))
        (bddAbove_ratioSet_biLipschitzMetric
          (pullbackBiLipschitzMetric hT d₁) (pullbackBiLipschitzMetric hT d₂))
    refine Real.log_le_log hpos (supRatio_le ⟨(x₀, y₀), hmem₀⟩ fun ⟨x, y⟩ hmem ↦ ?_)
    have hmem' : (T x, T y) ∈ (Set.univ : Set X).offDiag :=
      image_pair_offDiag_subset hT.injective ⟨(x, y), hmem, rfl⟩
    exact le_supRatio_of_mem hmem' hbdd
  · rw [not_nontrivial_iff_subsingleton] at hnt
    simp [upperBiLipschitzRatio_eq_zero_of_subsingleton]

/-- Pullback by any bi-Lipschitz self-map $T : X \to X$ is non-expansive for
`PaperLib.Metric.biLipschitzMetricDist` (`dist`). -/
theorem dist_pullback_le {T : X → X} (hT : IsBiLipschitzSelfMap T)
    (d₁ d₂ : BiLipschitzMetric X) :
    dist (pullbackBiLipschitzMetric hT d₁) (pullbackBiLipschitzMetric hT d₂) ≤ dist d₁ d₂ := by
  rw [dist_biLipschitzMetric_eq, biLipschitzMetricDist_eq_max,
    dist_biLipschitzMetric_eq, biLipschitzMetricDist_eq_max]
  exact max_le
    (le_max_of_le_left (upperBiLipschitzRatio_pullback_le hT d₁ d₂))
    (le_max_of_le_right (upperBiLipschitzRatio_pullback_le hT d₂ d₁))

/-- When $T : X \to X$ is additionally surjective, pullback preserves
`PaperLib.Metric.upperBiLipschitzRatio` with equality. -/
theorem upperBiLipschitzRatio_pullback_eq_of_surjective {T : X → X} (hT : IsBiLipschitzSelfMap T)
    (hSurj : Function.Surjective T) (d₁ d₂ : BiLipschitzMetric X) :
    upperBiLipschitzRatio (pullbackBiLipschitzMetric hT d₁) (pullbackBiLipschitzMetric hT d₂) =
      upperBiLipschitzRatio d₁ d₂ := by
  refine le_antisymm (upperBiLipschitzRatio_pullback_le hT d₁ d₂) ?_
  by_cases hnt : Nontrivial X
  · obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    have hmem₀ : (x₀, y₀) ∈ (Set.univ : Set X).offDiag := mem_univ_offDiag_of_ne hxy₀
    have hbdd_pb := bddAbove_ratioSet_biLipschitzMetric
      (pullbackBiLipschitzMetric hT d₁) (pullbackBiLipschitzMetric hT d₂)
    have hpos : 0 < supRatio (fun p : X × X ↦ d₂ p.1 p.2)
        (fun p : X × X ↦ d₁ p.1 p.2) (Set.univ : Set X).offDiag :=
      supRatio_pos ⟨(x₀, y₀), hmem₀⟩
        (fun p hp ↦ d₂.pos_of_ne (ne_of_mem_univ_offDiag hp))
        (fun p hp ↦ d₁.pos_of_ne (ne_of_mem_univ_offDiag hp))
        (bddAbove_ratioSet_biLipschitzMetric d₁ d₂)
    refine Real.log_le_log hpos (supRatio_le ⟨(x₀, y₀), hmem₀⟩ fun ⟨u, v⟩ huv ↦ ?_)
    have hmem : (u, v) ∈ (fun p : X × X ↦ (T p.1, T p.2)) '' (Set.univ : Set X).offDiag :=
      (image_pair_offDiag_eq_of_surjective hT.injective hSurj).symm ▸ huv
    obtain ⟨⟨x, y⟩, hxy, hEq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact le_supRatio_of_mem hxy hbdd_pb
  · rw [not_nontrivial_iff_subsingleton] at hnt
    simp [upperBiLipschitzRatio_eq_zero_of_subsingleton]

/-- When $T : X \to X$ is additionally surjective, pullback is an isometry on
`PaperLib.Metric.BiLipschitzMetric X`. -/
theorem dist_pullback_eq_of_surjective {T : X → X} (hT : IsBiLipschitzSelfMap T)
    (hSurj : Function.Surjective T) (d₁ d₂ : BiLipschitzMetric X) :
    dist (pullbackBiLipschitzMetric hT d₁) (pullbackBiLipschitzMetric hT d₂) = dist d₁ d₂ := by
  rw [dist_biLipschitzMetric_eq, biLipschitzMetricDist_eq_max,
    dist_biLipschitzMetric_eq, biLipschitzMetricDist_eq_max,
    upperBiLipschitzRatio_pullback_eq_of_surjective hT hSurj d₁ d₂,
    upperBiLipschitzRatio_pullback_eq_of_surjective hT hSurj d₂ d₁]

end PullbackAction

/-! ### 3. Projective Log-Ratio, Derivative, and Jacobian Distortion -/

section JacobianDistortion

/-- Projective (Hilbert-type) logarithmic ratio distortion
$D_{\mathrm{Hilb}}(f, g; s) = \log \sup_{x \in s} \frac{f(x)}{g(x)} +
\log \sup_{y \in s} \frac{g(y)}{f(y)}$. -/
noncomputable def hilbertLogDistortion {ι : Type*} (f g : ι → ℝ) (s : Set ι) : ℝ :=
  logSupRatio f g s + logSupRatio g f s

lemma hilbertLogDistortion_def {ι : Type*} (f g : ι → ℝ) (s : Set ι) :
    hilbertLogDistortion f g s = logSupRatio f g s + logSupRatio g f s := by
  rw [hilbertLogDistortion]

@[simp]
lemma hilbertLogDistortion_self {ι : Type*} (f : ι → ℝ) (s : Set ι)
    (hs : s.Nonempty) (hf : ∀ x ∈ s, f x ≠ 0) :
    hilbertLogDistortion f f s = 0 := by
  rw [hilbertLogDistortion_def, logSupRatio_self hs hf, add_zero]

lemma hilbertLogDistortion_comm {ι : Type*} (f g : ι → ℝ) (s : Set ι) :
    hilbertLogDistortion f g s = hilbertLogDistortion g f s := by
  rw [hilbertLogDistortion_def, hilbertLogDistortion_def, add_comm]

/-- Nonnegativity of `PaperLib.Metric.hilbertLogDistortion` for positive functions with bounded
ratio sets on a nonempty set `s`. -/
theorem hilbertLogDistortion_nonneg {ι : Type*} {f g : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ x ∈ s, 0 < f x) (hg : ∀ x ∈ s, 0 < g x)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g f s)) :
    0 ≤ hilbertLogDistortion f g s := by
  obtain ⟨x, hx⟩ := hs
  have h1 := Real.log_le_log (div_pos (hf x hx) (hg x hx)) (le_supRatio_of_mem hx hbdd₁)
  have h2 := Real.log_le_log (div_pos (hg x hx) (hf x hx)) (le_supRatio_of_mem hx hbdd₂)
  have h2' : -Real.log (f x / g x) ≤ Real.log (supRatio g f s) := by
    rw [← Real.log_inv, inv_div]
    exact h2
  rw [hilbertLogDistortion_def, logSupRatio_def, logSupRatio_def]
  linarith

/-- Triangle inequality for `PaperLib.Metric.hilbertLogDistortion`. -/
theorem hilbertLogDistortion_triangle {ι : Type*} {f g h : ι → ℝ} {s : Set ι} (hs : s.Nonempty)
    (hf : ∀ x ∈ s, 0 < f x) (hg : ∀ x ∈ s, 0 < g x) (hh : ∀ x ∈ s, 0 < h x)
    (hbdd₁₂ : BddAbove (ratioSet f g s)) (hbdd₂₁ : BddAbove (ratioSet g f s))
    (hbdd₂₃ : BddAbove (ratioSet g h s)) (hbdd₃₂ : BddAbove (ratioSet h g s)) :
    hilbertLogDistortion f h s ≤ hilbertLogDistortion f g s + hilbertLogDistortion g h s := by
  have t1 := logSupRatio_triangle hs hf hg hh hbdd₁₂ hbdd₂₃
  have t2 := logSupRatio_triangle hs hh hg hf hbdd₃₂ hbdd₂₁
  rw [hilbertLogDistortion_def, hilbertLogDistortion_def, hilbertLogDistortion_def]
  linarith

/-- Rescaling numerator and denominator by a positive function $w > 0$ on $s$ leaves
`PaperLib.Metric.hilbertLogDistortion` invariant. -/
theorem hilbertLogDistortion_mul_pos_eq {ι : Type*} {f g w : ι → ℝ} {s : Set ι}
    (hw : ∀ x ∈ s, 0 < w x) :
    hilbertLogDistortion (fun x ↦ f x * w x) (fun x ↦ g x * w x) s =
      hilbertLogDistortion f g s := by
  have hratio : ∀ u v : ι → ℝ,
      ratioSet (fun x ↦ u x * w x) (fun x ↦ v x * w x) s = ratioSet u v s := by
    intro u v
    ext r
    simp only [mem_ratioSet]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    rw [mul_div_mul_right _ _ (hw x hx).ne']
  rw [hilbertLogDistortion_def, hilbertLogDistortion_def, logSupRatio_def, logSupRatio_def,
    logSupRatio_def, logSupRatio_def, supRatio_def, supRatio_def, supRatio_def, supRatio_def,
    hratio f g, hratio g f]

/-- Precomposition by a map $h$ sending $t$ into $s$ is non-expansive for
`PaperLib.Metric.hilbertLogDistortion`. -/
theorem hilbertLogDistortion_comp_le {ι κ : Type*} {f g : ι → ℝ} {h : κ → ι}
    {s : Set ι} {t : Set κ} (ht : t.Nonempty) (hmaps : MapsTo h t s)
    (hf : ∀ x ∈ s, 0 < f x) (hg : ∀ x ∈ s, 0 < g x)
    (hbdd₁ : BddAbove (ratioSet f g s)) (hbdd₂ : BddAbove (ratioSet g f s)) :
    hilbertLogDistortion (f ∘ h) (g ∘ h) t ≤ hilbertLogDistortion f g s := by
  have hsub : ∀ u v : ι → ℝ, ratioSet (u ∘ h) (v ∘ h) t ⊆ ratioSet u v s := by
    intro u v r ⟨y, hy, hEq⟩
    exact ⟨h y, hmaps hy, hEq⟩
  have hbdd₁_t : BddAbove (ratioSet (f ∘ h) (g ∘ h) t) := hbdd₁.mono (hsub f g)
  have hbdd₂_t : BddAbove (ratioSet (g ∘ h) (f ∘ h) t) := hbdd₂.mono (hsub g f)
  have hpos₁ : 0 < supRatio (f ∘ h) (g ∘ h) t :=
    supRatio_pos ht (fun y hy ↦ hf (h y) (hmaps hy)) (fun y hy ↦ hg (h y) (hmaps hy)) hbdd₁_t
  have hpos₂ : 0 < supRatio (g ∘ h) (f ∘ h) t :=
    supRatio_pos ht (fun y hy ↦ hg (h y) (hmaps hy)) (fun y hy ↦ hf (h y) (hmaps hy)) hbdd₂_t
  have h1 : logSupRatio (f ∘ h) (g ∘ h) t ≤ logSupRatio f g s :=
    Real.log_le_log hpos₁ (csSup_le_csSup hbdd₁ (ratioSet_nonempty ht) (hsub f g))
  have h2 : logSupRatio (g ∘ h) (f ∘ h) t ≤ logSupRatio g f s :=
    Real.log_le_log hpos₂ (csSup_le_csSup hbdd₂ (ratioSet_nonempty ht) (hsub g f))
  rw [hilbertLogDistortion_def, hilbertLogDistortion_def]
  exact add_le_add h1 h2

/-- Precomposition by a bijection $h$ from $t$ onto $s$ preserves
`PaperLib.Metric.hilbertLogDistortion`. -/
theorem hilbertLogDistortion_comp_eq_of_bijOn {ι κ : Type*} {f g : ι → ℝ} {h : κ → ι}
    {s : Set ι} {t : Set κ} (hbij : Set.BijOn h t s) :
    hilbertLogDistortion (f ∘ h) (g ∘ h) t = hilbertLogDistortion f g s := by
  have hratio : ∀ u v : ι → ℝ, ratioSet (u ∘ h) (v ∘ h) t = ratioSet u v s := by
    intro u v
    ext r
    simp only [mem_ratioSet]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h y, hbij.mapsTo hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hbij.surjOn hx
      exact ⟨y, hy, rfl⟩
  rw [hilbertLogDistortion_def, hilbertLogDistortion_def, logSupRatio_def, logSupRatio_def,
    logSupRatio_def, logSupRatio_def, supRatio_def, supRatio_def, supRatio_def, supRatio_def,
    hratio f g, hratio g f]

/-- Congruence of `PaperLib.Metric.hilbertLogDistortion` under pointwise agreement on `s`. -/
theorem hilbertLogDistortion_congr {ι : Type*} {f₁ f₂ g₁ g₂ : ι → ℝ} {s : Set ι}
    (hf : ∀ x ∈ s, f₁ x = f₂ x) (hg : ∀ x ∈ s, g₁ x = g₂ x) :
    hilbertLogDistortion f₁ g₁ s = hilbertLogDistortion f₂ g₂ s := by
  have hratio : ∀ u₁ u₂ v₁ v₂ : ι → ℝ,
      (∀ x ∈ s, u₁ x = u₂ x) → (∀ x ∈ s, v₁ x = v₂ x) →
      ratioSet u₁ v₁ s = ratioSet u₂ v₂ s := by
    intro u₁ u₂ v₁ v₂ hu hv
    ext r
    simp only [mem_ratioSet]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    rw [hu x hx, hv x hx]
  rw [hilbertLogDistortion_def, hilbertLogDistortion_def, logSupRatio_def, logSupRatio_def,
    logSupRatio_def, logSupRatio_def, supRatio_def, supRatio_def, supRatio_def, supRatio_def,
    hratio f₁ f₂ g₁ g₂ hf hg, hratio g₁ g₂ f₁ f₂ hg hf]

private lemma hilbertLogDistortion_comp_eq_of_mul {ι : Type*} {F G F' G' w : ι → ℝ}
    {h : ι → ι} {s : Set ι}
    (hF : ∀ x ∈ s, F' x = F (h x) * w x)
    (hG : ∀ x ∈ s, G' x = G (h x) * w x)
    (hw : ∀ x ∈ s, 0 < w x) :
    hilbertLogDistortion F' G' s = hilbertLogDistortion (F ∘ h) (G ∘ h) s := by
  rw [hilbertLogDistortion_congr hF hG]
  exact hilbertLogDistortion_mul_pos_eq (f := fun x ↦ F (h x)) (g := fun x ↦ G (h x)) hw

/-- One-dimensional derivative distortion metric on a subset $s \subseteq \mathbb{R}$,
$d_{\mathrm{deriv}}(f, g; s) = \log \sup_{x \in s} \frac{|f'(x)|}{|g'(x)|} +
\log \sup_{y \in s} \frac{|g'(y)|}{|f'(y)|}$. -/
noncomputable def derivDistortion (f g : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  hilbertLogDistortion (fun x ↦ |derivWithin f s x|) (fun x ↦ |derivWithin g s x|) s

/-- Definitional expansion of `PaperLib.Metric.derivDistortion`. -/
theorem derivDistortion_def (f g : ℝ → ℝ) (s : Set ℝ) :
    derivDistortion f g s =
      hilbertLogDistortion (fun x ↦ |derivWithin f s x|) (fun x ↦ |derivWithin g s x|) s := by
  rw [derivDistortion]

/-- Precomposition by a smooth self-map $h : \mathbb{R} \to \mathbb{R}$ mapping $s$ into $s$ is
non-expansive for `PaperLib.Metric.derivDistortion`. -/
theorem derivDistortion_comp_le {f g h : ℝ → ℝ} {s : Set ℝ} (hs : s.Nonempty)
    (hmaps : MapsTo h s s)
    (hh_diff : DifferentiableOn ℝ h s)
    (hf_diff : DifferentiableOn ℝ f s)
    (hg_diff : DifferentiableOn ℝ g s)
    (hh_ne : ∀ x ∈ s, derivWithin h s x ≠ 0)
    (hf_ne : ∀ x ∈ s, derivWithin f s x ≠ 0)
    (hg_ne : ∀ x ∈ s, derivWithin g s x ≠ 0)
    (hbdd₁ : BddAbove (ratioSet (fun x ↦ |derivWithin f s x|)
      (fun x ↦ |derivWithin g s x|) s))
    (hbdd₂ : BddAbove (ratioSet (fun x ↦ |derivWithin g s x|)
      (fun x ↦ |derivWithin f s x|) s)) :
    derivDistortion (f ∘ h) (g ∘ h) s ≤ derivDistortion f g s := by
  rw [derivDistortion, hilbertLogDistortion_comp_eq_of_mul
    (F := fun x ↦ |derivWithin f s x|) (G := fun x ↦ |derivWithin g s x|)
    (w := fun x ↦ |derivWithin h s x|) (h := h)
    (fun x hx ↦ by
      rw [derivWithin_comp x (hf_diff (h x) (hmaps hx)) (hh_diff x hx) hmaps, abs_mul])
    (fun x hx ↦ by
      rw [derivWithin_comp x (hg_diff (h x) (hmaps hx)) (hh_diff x hx) hmaps, abs_mul])
    (fun x hx ↦ abs_pos.mpr (hh_ne x hx))]
  exact hilbertLogDistortion_comp_le hs hmaps
    (fun x hx ↦ abs_pos.mpr (hf_ne x hx)) (fun x hx ↦ abs_pos.mpr (hg_ne x hx)) hbdd₁ hbdd₂

/-- Precomposition by a bijective smooth map $h$ on $s$ preserves
`PaperLib.Metric.derivDistortion`. -/
theorem derivDistortion_comp_eq_of_bijOn {f g h : ℝ → ℝ} {s : Set ℝ}
    (hbij : Set.BijOn h s s)
    (hh_diff : DifferentiableOn ℝ h s)
    (hf_diff : DifferentiableOn ℝ f s)
    (hg_diff : DifferentiableOn ℝ g s)
    (hh_ne : ∀ x ∈ s, derivWithin h s x ≠ 0) :
    derivDistortion (f ∘ h) (g ∘ h) s = derivDistortion f g s := by
  rw [derivDistortion, hilbertLogDistortion_comp_eq_of_mul
    (F := fun x ↦ |derivWithin f s x|) (G := fun x ↦ |derivWithin g s x|)
    (w := fun x ↦ |derivWithin h s x|) (h := h)
    (fun x hx ↦ by
      rw [derivWithin_comp x (hf_diff (h x) (hbij.mapsTo hx)) (hh_diff x hx) hbij.mapsTo, abs_mul])
    (fun x hx ↦ by
      rw [derivWithin_comp x (hg_diff (h x) (hbij.mapsTo hx)) (hh_diff x hx) hbij.mapsTo, abs_mul])
    (fun x hx ↦ abs_pos.mpr (hh_ne x hx))]
  exact hilbertLogDistortion_comp_eq_of_bijOn hbij

/-- Jacobian determinant $\det(Df|_\Omega(x))$ of a self-map $f : E \to E$ on a real normed
space $E$. -/
noncomputable def jacobianDetWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) (x : E) : ℝ :=
  ContinuousLinearMap.det (fderivWithin ℝ f Ω x)

/-- Definitional expansion of `PaperLib.Metric.jacobianDetWithin`. -/
theorem jacobianDetWithin_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) (x : E) :
    jacobianDetWithin f Ω x = ContinuousLinearMap.det (fderivWithin ℝ f Ω x) := by
  rw [jacobianDetWithin]

/-- Absolute Jacobian determinant $|\det(Df|_\Omega(x))|$. -/
noncomputable def absJacobianDetWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) (x : E) : ℝ :=
  |jacobianDetWithin f Ω x|

/-- Definitional expansion of `PaperLib.Metric.absJacobianDetWithin`. -/
theorem absJacobianDetWithin_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) (x : E) :
    absJacobianDetWithin f Ω x = |jacobianDetWithin f Ω x| := by
  rw [absJacobianDetWithin]

/-- Jacobian determinant distortion metric on a subset $\Omega \subseteq E$:
$D(f, g) = \log \sup_{x \in \Omega} \frac{|J_f(x)|}{|J_g(x)|} +
\log \sup_{y \in \Omega} \frac{|J_g(y)|}{|J_f(y)|}$. -/
noncomputable def jacobianDistortion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (Ω : Set E) : ℝ :=
  hilbertLogDistortion (absJacobianDetWithin f Ω) (absJacobianDetWithin g Ω) Ω

/-- Definitional expansion of `PaperLib.Metric.jacobianDistortion`. -/
theorem jacobianDistortion_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) (Ω : Set E) :
    jacobianDistortion f g Ω =
      hilbertLogDistortion (absJacobianDetWithin f Ω) (absJacobianDetWithin g Ω) Ω := by
  rw [jacobianDistortion]

/-- Chain rule for `PaperLib.Metric.jacobianDetWithin` under composition of differentiable
maps. -/
theorem jacobianDetWithin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : E → E} {Ω : Set E} {x : E}
    (hf : DifferentiableWithinAt ℝ f Ω (h x)) (hh : DifferentiableWithinAt ℝ h Ω x)
    (hmaps : MapsTo h Ω Ω) (hux : UniqueDiffWithinAt ℝ Ω x) :
    jacobianDetWithin (f ∘ h) Ω x = jacobianDetWithin f Ω (h x) * jacobianDetWithin h Ω x := by
  simp only [jacobianDetWithin, ContinuousLinearMap.det]
  rw [fderivWithin_comp x hf hh hmaps hux]
  change LinearMap.det (((fderivWithin ℝ f Ω (h x)).toLinearMap).comp
    ((fderivWithin ℝ h Ω x).toLinearMap)) = _
  rw [LinearMap.det_comp]

/-- Precomposition by a smooth self-map $h : E \to E$ mapping $\Omega$ into $\Omega$ is
non-expansive for `PaperLib.Metric.jacobianDistortion`. -/
theorem jacobianDistortion_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → E} {Ω : Set E} (hΩ : Ω.Nonempty)
    (hudiff : UniqueDiffOn ℝ Ω) (hmaps : MapsTo h Ω Ω)
    (hh_diff : DifferentiableOn ℝ h Ω)
    (hf_diff : DifferentiableOn ℝ f Ω)
    (hg_diff : DifferentiableOn ℝ g Ω)
    (hh_ne : ∀ x ∈ Ω, jacobianDetWithin h Ω x ≠ 0)
    (hf_ne : ∀ x ∈ Ω, jacobianDetWithin f Ω x ≠ 0)
    (hg_ne : ∀ x ∈ Ω, jacobianDetWithin g Ω x ≠ 0)
    (hbdd₁ : BddAbove (ratioSet (absJacobianDetWithin f Ω) (absJacobianDetWithin g Ω) Ω))
    (hbdd₂ : BddAbove (ratioSet (absJacobianDetWithin g Ω) (absJacobianDetWithin f Ω) Ω)) :
    jacobianDistortion (f ∘ h) (g ∘ h) Ω ≤ jacobianDistortion f g Ω := by
  rw [jacobianDistortion, hilbertLogDistortion_comp_eq_of_mul
    (F := absJacobianDetWithin f Ω) (G := absJacobianDetWithin g Ω)
    (w := absJacobianDetWithin h Ω) (h := h)
    (fun x hx ↦ by
      simp only [absJacobianDetWithin]
      rw [jacobianDetWithin_comp (hf_diff (h x) (hmaps hx)) (hh_diff x hx) hmaps (hudiff x hx),
        abs_mul])
    (fun x hx ↦ by
      simp only [absJacobianDetWithin]
      rw [jacobianDetWithin_comp (hg_diff (h x) (hmaps hx)) (hh_diff x hx) hmaps (hudiff x hx),
        abs_mul])
    (fun x hx ↦ abs_pos.mpr (hh_ne x hx))]
  exact hilbertLogDistortion_comp_le hΩ hmaps
    (fun x hx ↦ abs_pos.mpr (hf_ne x hx)) (fun x hx ↦ abs_pos.mpr (hg_ne x hx)) hbdd₁ hbdd₂

/-- Precomposition by a bijection $h$ of $\Omega$ onto $\Omega$ preserves
`PaperLib.Metric.jacobianDistortion`. -/
theorem jacobianDistortion_comp_eq_of_bijOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → E} {Ω : Set E}
    (hudiff : UniqueDiffOn ℝ Ω) (hbij : Set.BijOn h Ω Ω)
    (hh_diff : DifferentiableOn ℝ h Ω)
    (hf_diff : DifferentiableOn ℝ f Ω)
    (hg_diff : DifferentiableOn ℝ g Ω)
    (hh_ne : ∀ x ∈ Ω, jacobianDetWithin h Ω x ≠ 0) :
    jacobianDistortion (f ∘ h) (g ∘ h) Ω = jacobianDistortion f g Ω := by
  rw [jacobianDistortion, hilbertLogDistortion_comp_eq_of_mul
    (F := absJacobianDetWithin f Ω) (G := absJacobianDetWithin g Ω)
    (w := absJacobianDetWithin h Ω) (h := h)
    (fun x hx ↦ by
      simp only [absJacobianDetWithin]
      rw [jacobianDetWithin_comp (hf_diff (h x) (hbij.mapsTo hx)) (hh_diff x hx) hbij.mapsTo
        (hudiff x hx), abs_mul])
    (fun x hx ↦ by
      simp only [absJacobianDetWithin]
      rw [jacobianDetWithin_comp (hg_diff (h x) (hbij.mapsTo hx)) (hh_diff x hx) hbij.mapsTo
        (hudiff x hx), abs_mul])
    (fun x hx ↦ abs_pos.mpr (hh_ne x hx))]
  exact hilbertLogDistortion_comp_eq_of_bijOn hbij

/-- In coordinate `PiLp` space `PiLp p (fun _ : Fin N ↦ ℝ)` (including Euclidean space `p = 2`),
`PaperLib.Metric.jacobianDetWithin` equals the determinant of the Jacobian matrix
`LinearMap.toMatrix (PiLp.basisFun p ℝ (Fin N)) (PiLp.basisFun p ℝ (Fin N))`. -/
theorem jacobianDetWithin_eq_det_toMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : PiLp p (fun _ : Fin N ↦ ℝ) → PiLp p (fun _ : Fin N ↦ ℝ))
    (Ω : Set (PiLp p (fun _ : Fin N ↦ ℝ))) (x : PiLp p (fun _ : Fin N ↦ ℝ)) :
    jacobianDetWithin f Ω x =
      Matrix.det (LinearMap.toMatrix (PiLp.basisFun p ℝ (Fin N)) (PiLp.basisFun p ℝ (Fin N))
        ((fderivWithin ℝ f Ω x).toLinearMap)) := by
  rw [jacobianDetWithin, ContinuousLinearMap.det, LinearMap.det_toMatrix]

end JacobianDistortion

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

private noncomputable def halfUnitMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩

private theorem isBiLipschitzSelfMap_halfUnitMap : IsBiLipschitzSelfMap halfUnitMap := by
  refine ⟨2, by norm_num, fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, Real.dist_eq, halfUnitMap]
  have habs : |(x.1 / 2) - (y.1 / 2)| = (2 : ℝ)⁻¹ * |x.1 - y.1| := by
    rw [← sub_div, abs_div, show |(2 : ℝ)| = 2 by norm_num, div_eq_inv_mul]
  rw [habs]
  exact ⟨le_rfl, by nlinarith [abs_nonneg (x.1 - y.1)]⟩

private theorem pullbackBiLipschitzMetric_strict_contraction_witness :
    ∃ (d₁ d₂ : BiLipschitzMetric (Set.Icc (0 : ℝ) 1)),
      dist (pullbackBiLipschitzMetric isBiLipschitzSelfMap_halfUnitMap d₁)
        (pullbackBiLipschitzMetric isBiLipschitzSelfMap_halfUnitMap d₂) < dist d₁ d₂ := by
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t else 2 * t - 1 / 2
  have hφ_mono : Monotone φ := by
    intro s t hst
    dsimp only [φ]
    split_ifs <;> linarith
  have hφ_diff_upper : ∀ {s t : ℝ}, s ≤ t → φ t - φ s ≤ 2 * (t - s) := by
    intro s t hst
    dsimp only [φ]
    split_ifs <;> linarith
  have hφ_diff_lower : ∀ {s t : ℝ}, s ≤ t → t - s ≤ φ t - φ s := by
    intro s t hst
    dsimp only [φ]
    split_ifs <;> linarith
  have hφ_lip_upper : ∀ s t : ℝ, |φ s - φ t| ≤ 2 * |s - t| := by
    intro s t
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm s t, abs_sub_comm (φ s) (φ t),
        abs_of_nonneg (sub_nonneg.mpr (hφ_mono hst)), abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hφ_diff_upper hst
    · rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono hts)), abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hφ_diff_upper hts
  have hφ_lip_lower : ∀ s t : ℝ, (2 : ℝ)⁻¹ * |s - t| ≤ |φ s - φ t| := by
    intro s t
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm s t, abs_sub_comm (φ s) (φ t),
        abs_of_nonneg (sub_nonneg.mpr (hφ_mono hst)), abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith [hφ_diff_lower hst, sub_nonneg.mpr hst]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono hts)), abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith [hφ_diff_lower hts, sub_nonneg.mpr hts]
  let d₁ : BiLipschitzMetric (Set.Icc (0 : ℝ) 1) := baseMetric (Set.Icc (0 : ℝ) 1)
  let d₂ : BiLipschitzMetric (Set.Icc (0 : ℝ) 1) :=
    { toFun := fun x y ↦ |φ x.1 - φ y.1|
      nonneg' := fun _ _ ↦ abs_nonneg _
      self' := fun x ↦ by simp
      symm' := fun x y ↦ abs_sub_comm _ _
      triangle' := fun x y z ↦ abs_sub_le _ _ _
      exists_biLipschitz_const := ⟨2, by norm_num, fun x y ↦ by
        simp only [Subtype.dist_eq, Real.dist_eq]
        exact ⟨hφ_lip_lower x.1 y.1, hφ_lip_upper x.1 y.1⟩⟩ }
  refine ⟨d₁, d₂, ?_⟩
  have hpb_eq : pullbackBiLipschitzMetric isBiLipschitzSelfMap_halfUnitMap d₂ =
      pullbackBiLipschitzMetric isBiLipschitzSelfMap_halfUnitMap d₁ := by
    ext x y
    have hx : x.1 / 2 ≤ 1 / 2 := by linarith [x.2.2]
    have hy : y.1 / 2 ≤ 1 / 2 := by linarith [y.2.2]
    simp only [pullbackBiLipschitzMetric_apply]
    change |φ (x.1 / 2) - φ (y.1 / 2)| = |(x.1 / 2) - (y.1 / 2)|
    dsimp only [φ]
    simp only [hx, hy, ↓reduceIte]
  rw [hpb_eq, dist_self]
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hne : p0 ≠ p1 := by intro h; have := congrArg Subtype.val h; norm_num [p0, p1] at this
  have hratio_gt : (1 : ℝ) < d₂ p0 p1 / d₁ p0 p1 := by
    have hd1_val : d₁ p0 p1 = 1 / 2 := by
      simp only [d₁, baseMetric_apply, Subtype.dist_eq, Real.dist_eq, p0, p1]
      norm_num
    have hd2_val : d₂ p0 p1 = 1 := by
      change |φ (1 / 2 : ℝ) - φ (1 : ℝ)| = 1
      norm_num [φ]
    rw [hd1_val, hd2_val]
    norm_num
  have hlog_pos : 0 < Real.log (d₂ p0 p1 / d₁ p0 p1) := Real.log_pos hratio_gt
  have hle_dist : Real.log (d₂ p0 p1 / d₁ p0 p1) ≤ dist d₁ d₂ := by
    have h1 := Real.log_le_log (div_pos (d₂.pos_of_ne hne) (d₁.pos_of_ne hne))
      (le_supRatio_of_mem (a := (p0, p1)) (mem_univ_offDiag_of_ne hne)
        (bddAbove_ratioSet_biLipschitzMetric d₁ d₂))
    exact h1.trans ((le_max_left _ _).trans_eq (biLipschitzMetricDist_eq_max d₁ d₂).symm)
  exact lt_of_lt_of_le hlog_pos hle_dist

end Witnesses

end PaperLib.Metric
