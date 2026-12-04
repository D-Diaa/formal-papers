/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.WeightedAnisotropicProduct.Dilation
public import PaperLib.Analysis.InnerProductSpace.WeightedAnisotropicProduct.Metric
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import PaperLib.Analysis.Holder.Equiv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Directional Slice versus Joint Anisotropic Hölder Spaces and Canonical Specializations

This module characterizes Hölder continuity and extended Hölder seminorms on the weighted
anisotropic $\ell^p$ product `PaperLib.Metric.WeightedAnisotropicProd` in terms of
coordinate-slice regularity, establishes exact anisotropic dilation scaling on products of real
seminormed spaces, proves partial directional constancy along superlinear coordinate fibers
($\alpha_{i_0} \beta > 1$) alongside a bounded jointly $2$-Hölder nonconstancy example on
$\mathbb{R}^2$, and constructs canonical isometric bridges to standard isotropic `PiLp` products,
parabolic space-time `TauCeti.ParabolicSpaceTime` (together with its induced linear isometric
equivalence of bounded Hölder spaces `TauCeti.HolderSpace`), and `Dynamics.WeightedSkewProd`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Metric.coordSlice`: coordinate-replacement slice $\iota_{x, i}(u)$ on a dependent
  product without requiring a `[DecidableEq ι]` binder.
* `PaperLib.Metric.sliceEHolderNorm`: uniform $i$-th directional $\gamma$-Hölder seminorm
  $[f]_{i, \gamma} \in [0, \infty]$.
* `PaperLib.Metric.anisotropicEHolderNorm`: joint $\beta$-Hölder seminorm on
  `PaperLib.Metric.WeightedAnisotropicProd p w α X`.
* `PaperLib.Metric.anisotropicCuspWitness`: bounded planar cusp map
  $f(x_0, x_1) = \min(1, |x_1|^{2/3})$ exhibiting partial directional constancy and joint
  $2$-Hölder regularity at $\alpha = (1, 1/3)$.
* `PaperLib.Metric.WeightedAnisotropicProd.isometryEquivPiLp`,
  `PaperLib.Metric.WeightedAnisotropicProd.parabolicExp`,
  `PaperLib.Metric.WeightedAnisotropicProd.isometryEquivParabolicSpaceTime`,
  `PaperLib.Metric.WeightedAnisotropicProd.holderSpaceParabolicLIE`,
  `PaperLib.Metric.WeightedAnisotropicProd.isometryEquivWeightedSkewProd`:
  canonical isometric specializations to `PiLp`, `TauCeti.ParabolicSpaceTime`, parabolic bounded
  Hölder Banach spaces, and `Dynamics.WeightedSkewProd`.

## Main results

* `PaperLib.Metric.weightedAnisotropicDist_coordSlice`,
  `PaperLib.Metric.mul_sliceEHolderNorm_le_eHolderNorm`,
  `PaperLib.Metric.eHolderNorm_weightedAnisotropicProd_le_sum`,
  `PaperLib.Metric.memHolder_weightedAnisotropicProd_iff`:
  exact coordinate-slice distance, sharp two-sided Hölder seminorm comparison, and equivalence
  between joint $\beta$-Hölder regularity and finiteness of all directional
  $(\alpha_i \beta)$-Hölder slice seminorms (with `NNReal`-parameterized companions).
* `PaperLib.Metric.weightedAnisotropicDist_eq_weightedAnisotropicGauge_sub`,
  `PaperLib.Metric.weightedAnisotropicDist_anisotropicDilate`,
  `PaperLib.Metric.eHolderNorm_comp_anisotropicDilate`,
  `PaperLib.Metric.anisotropicEHolderNorm_comp_anisotropicDilate`:
  bridge to `PaperLib.NormedSpace.weightedAnisotropicGauge` and exact dilation scaling of
  distances and joint Hölder seminorms at $a_i = \alpha_i^{-1}$.
* `PaperLib.Metric.eq_of_holderWith_gt_one`,
  `PaperLib.Metric.coordSlice_eq_of_memHolder_of_one_lt`,
  `PaperLib.Metric.coordSlice_eq_of_anisotropicEHolderNorm_lt_top`,
  `PaperLib.Metric.holderWith_anisotropicCuspWitness`,
  `PaperLib.Metric.exists_ne_anisotropicCuspWitness`:
  partial directional constancy along coordinate fibers with $\alpha_{i_0} \beta > 1$ and
  nonconstancy separation at $\beta = 2$.

## References

* H. Triebel, *Theory of Function Spaces*, Springer Basel, 1983,
  doi:10.1007/978-3-0346-0416-1, ISBN 978-3-0346-0415-4.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*,
  American Mathematical Society, 1996, doi:10.1090/gsm/012, ISBN 978-0-8218-0569-5.
* A. Cianchi, *A fully anisotropic Sobolev inequality*, Pacific J. Math. 196(2) (2000), 283–294,
  doi:10.2140/pjm.2000.196.283.
* W. Farkas, J. Johnsen, and W. Sickel, *Traces of anisotropic Besov-Lizorkin-Triebel spaces---a
  complete treatment of the borderline cases*, Math. Bohem. 125(1) (2000), 1–37,
  doi:10.21136/mb.2000.126262.
* M. Bownik, *Atomic and molecular decompositions of anisotropic Besov spaces*, Math. Z. 250(3)
  (2005), 539–571, doi:10.1007/s00209-005-0765-1.
* M. Bownik and K.-P. Ho, *Atomic and molecular decompositions of anisotropic Triebel-Lizorkin
  spaces*, Trans. Amer. Math. Soc. 358(4) (2005), 1469–1510,
  doi:10.1090/s0002-9947-05-03660-3.
* M. Meyries and R. Schnaubelt, *Interpolation, embeddings and traces of anisotropic fractional
  Sobolev spaces with temporal weights*, J. Funct. Anal. 262(3) (2012), 1200–1229,
  doi:10.1016/j.jfa.2011.11.001.

## Tags

anisotropic product, Hölder space, directional slice, dilation scaling, parabolic space-time,
weighted skew product
-/

public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open scoped PaperLib.Metric.WeightedAnisotropicProd

namespace PaperLib.Metric

/-! ### 1. Coordinate Slices and Directional Seminorms -/

section CoordSlice

/-- Coordinate-replacement slice $\iota_{x, i}(u) \in \prod_{j \in \iota} X_j$, obtained by
replacing the $i$-th coordinate of $x$ with $u$ and leaving all coordinates $j \neq i$ unchanged,
defined without requiring a `[DecidableEq ι]` binder in downstream signatures. -/
noncomputable def coordSlice {ι : Type*} {X : ι → Type*} (x : ∀ j, X j) (i : ι) (u : X i) :
    ∀ j, X j := by
  classical exact Function.update x i u

/-- Agreement of `PaperLib.Metric.coordSlice` with `Function.update` whenever `[DecidableEq ι]` is
available. -/
theorem coordSlice_def {ι : Type*} [DecidableEq ι] {X : ι → Type*} (x : ∀ j, X j) (i : ι)
    (u : X i) : coordSlice x i u = Function.update x i u := by
  ext j; by_cases h : j = i
  · subst h; dsimp [coordSlice]; simp
  · dsimp [coordSlice]; simp [h]

/-- Evaluating `coordSlice x i u` at the updated coordinate `i` returns `u`. -/
@[simp, grind =]
theorem coordSlice_same {ι : Type*} {X : ι → Type*} (x : ∀ j, X j) (i : ι) (u : X i) :
    coordSlice x i u i = u := by
  classical simp [coordSlice_def]

/-- Evaluating `coordSlice x i u` at a coordinate `j ≠ i` leaves `x j` unchanged. -/
theorem coordSlice_of_ne {ι : Type*} {X : ι → Type*} (x : ∀ j, X j) {i j : ι} (u : X i)
    (h : j ≠ i) : coordSlice x i u j = x j := by
  classical rw [coordSlice_def, Function.update_of_ne h]

/-- Replacing the `i`-th coordinate of `x` by `x i` leaves `x` unchanged. -/
@[simp] theorem coordSlice_eq_self {ι : Type*} {X : ι → Type*} (x : ∀ j, X j) (i : ι) :
    coordSlice x i (x i) = x := by
  classical simp [coordSlice_def]

/-- Two successive coordinate replacements at the same index `i` keep the last value. -/
@[simp] theorem coordSlice_coordSlice_same {ι : Type*} {X : ι → Type*} (x : ∀ j, X j) (i : ι)
    (u v : X i) : coordSlice (coordSlice x i u) i v = coordSlice x i v := by
  classical simp [coordSlice_def]

/-- Coordinate replacements at distinct indices commute. -/
theorem coordSlice_comm {ι : Type*} {X : ι → Type*} (x : ∀ j, X j) {i j : ι} (hij : i ≠ j)
    (u : X i) (v : X j) :
    coordSlice (coordSlice x i u) j v = coordSlice (coordSlice x j v) i u := by
  classical simp [coordSlice_def, Function.update_comm hij]

end CoordSlice

section SliceHolderSeminorm

/-- The uniform $i$-th directional $\gamma$-Hölder seminorm
$[f]_{i, \gamma} = \sup_{x \in \prod_j X_j} [f \circ \iota_{x, i}]_\gamma \in [0, \infty]$
of a map $f : (\forall j, X_j) \to Y$. -/
noncomputable def sliceEHolderNorm {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] (i : ι) (γ : ℝ≥0)
    (f : (∀ j, X j) → Y) : ℝ≥0∞ :=
  ⨆ x : ∀ j, X j, eHolderNorm γ (fun u : X i ↦ f (coordSlice x i u))

/-- Explicit unfolding formula for `PaperLib.Metric.sliceEHolderNorm`. -/
theorem sliceEHolderNorm_def {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] (i : ι) (γ : ℝ≥0)
    (f : (∀ j, X j) → Y) :
    sliceEHolderNorm i γ f =
      ⨆ x : ∀ j, X j, eHolderNorm γ (fun u : X i ↦ f (coordSlice x i u)) := by rfl

/-- Each fiber $\gamma$-Hölder seminorm $[f \circ \iota_{x, i}]_\gamma$ is bounded above by
`sliceEHolderNorm i γ f`. -/
theorem eHolderNorm_coordSlice_le_sliceEHolderNorm {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] (i : ι) (γ : ℝ≥0)
    (f : (∀ j, X j) → Y) (x : ∀ j, X j) :
    eHolderNorm γ (fun u : X i ↦ f (coordSlice x i u)) ≤ sliceEHolderNorm i γ f :=
  le_iSup (fun x' : ∀ j, X j ↦ eHolderNorm γ (fun u : X i ↦ f (coordSlice x' i u))) x

/-- `sliceEHolderNorm i γ f ≤ C` holds if and only if every coordinate fiber has $\gamma$-Hölder
seminorm at most $C$. -/
theorem sliceEHolderNorm_le_iff {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] {i : ι} {γ : ℝ≥0}
    {f : (∀ j, X j) → Y} {C : ℝ≥0∞} :
    sliceEHolderNorm i γ f ≤ C ↔
      ∀ x : ∀ j, X j, eHolderNorm γ (fun u : X i ↦ f (coordSlice x i u)) ≤ C := iSup_le_iff

/-- Every constant map has vanishing directional $\gamma$-Hölder seminorm. -/
@[simp] theorem sliceEHolderNorm_const {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] (i : ι) (γ : ℝ≥0) (c : Y) :
    sliceEHolderNorm i γ (Function.const (∀ j, X j) c) = 0 :=
  nonpos_iff_eq_zero.1 (sliceEHolderNorm_le_iff.2 fun _ ↦ (eHolderNorm_const (X i) γ c).le)

/-- The zero map has vanishing directional $\gamma$-Hölder seminorm. -/
@[simp] theorem sliceEHolderNorm_zero {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] [Zero Y] (i : ι) (γ : ℝ≥0) :
    sliceEHolderNorm i γ (0 : (∀ j, X j) → Y) = 0 := sliceEHolderNorm_const i γ 0

/-- Difference-quotient characterization of `sliceEHolderNorm` on metric factor spaces. -/
theorem sliceEHolderNorm_eq_iSup_dist {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [PseudoMetricSpace Y] (i : ι) (γ : ℝ≥0) (f : (∀ j, X j) → Y) :
    sliceEHolderNorm i γ f =
      ⨆ (x : ∀ j, X j) (u : X i) (v : X i), iSup (ι := u ≠ v) fun _ ↦
        ENNReal.ofReal (dist (f (coordSlice x i u)) (f (coordSlice x i v)) / dist u v ^ (γ : ℝ)) :=
  iSup_congr fun _ ↦ eHolderNorm_eq_iSup_dist

private lemma edist_le_eHolderNorm_mul_of_pos {X Y : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {γ : ℝ≥0} {g : X → Y} {u v : X} (huv : 0 < dist u v) :
    edist (g u) (g v) ≤ eHolderNorm γ g * edist u v ^ (γ : ℝ) := by
  have hed_pos : 0 < edist u v := by rwa [edist_dist, ENNReal.ofReal_pos]
  have hrpow_pos : edist u v ^ (γ : ℝ) ≠ 0 := (ENNReal.rpow_pos hed_pos (edist_ne_top u v)).ne'
  have hrpow_top : edist u v ^ (γ : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg γ.coe_nonneg (edist_ne_top u v)
  rw [← ENNReal.div_le_iff hrpow_pos hrpow_top]
  exact le_iInf₂ fun K hK ↦ (ENNReal.div_le_iff hrpow_pos hrpow_top).2 (hK u v)

private lemma holderWith_of_eHolderNorm_le_coe {X Y : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace Y] {C γ : ℝ≥0} {g : X → Y} (h : eHolderNorm γ g ≤ C) :
    HolderWith C γ g := by
  intro u v
  rcases eq_or_lt_of_le (dist_nonneg (x := u) (y := v)) with hd0 | hd_pos
  · have hed0 : edist u v = 0 := by rw [edist_dist, ← hd0, ENNReal.ofReal_zero]
    rcases eq_or_ne γ 0 with rfl | hγ0
    · simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
      exact (le_iInf₂ fun K hK ↦ by simpa using hK u v).trans h
    · have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ0)
      obtain ⟨K, hK⟩ := eHolderNorm_lt_top.1 (lt_of_le_of_lt h ENNReal.coe_lt_top)
      have h0 : edist (g u) (g v) = 0 := nonpos_iff_eq_zero.1
        ((hK u v).trans_eq (by rw [hed0, ENNReal.zero_rpow_of_pos hγ_pos, mul_zero]))
      simp [h0]
  · exact (edist_le_eHolderNorm_mul_of_pos hd_pos).trans (by gcongr)

/-- On pseudometric factor spaces, a finite bound `sliceEHolderNorm i γ f ≤ C` implies uniform
`HolderWith C γ` regularity along every $i$-th coordinate slice. -/
theorem holderWith_coordSlice_of_sliceEHolderNorm_le {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoMetricSpace (X i)] [PseudoEMetricSpace Y] {i : ι} {C γ : ℝ≥0}
    {f : (∀ j, X j) → Y} (h : sliceEHolderNorm i γ f ≤ C) (x : ∀ j, X j) :
    HolderWith C γ (fun u : X i ↦ f (coordSlice x i u)) :=
  holderWith_of_eHolderNorm_le_coe ((eHolderNorm_coordSlice_le_sliceEHolderNorm i γ f x).trans h)

/-- Pointwise extended-distance bound along a coordinate slice at positive factor distance
(`0 < dist u v`). -/
theorem edist_coordSlice_le_sliceEHolderNorm_mul_of_pos {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoMetricSpace (X i)] [PseudoEMetricSpace Y] (i : ι) (γ : ℝ≥0)
    (f : (∀ j, X j) → Y) (x : ∀ j, X j) {u v : X i} (huv : 0 < dist u v) :
    edist (f (coordSlice x i u)) (f (coordSlice x i v)) ≤
      sliceEHolderNorm i γ f * edist u v ^ (γ : ℝ) :=
  (edist_le_eHolderNorm_mul_of_pos (g := fun w : X i ↦ f (coordSlice x i w)) huv).trans
    (by gcongr; exact eHolderNorm_coordSlice_le_sliceEHolderNorm i γ f x)

end SliceHolderSeminorm

/-! ### 2. Slice-versus-Joint Hölder Equivalence -/

section JointHolderEquivalence

/-- Exact coordinate-slice distance formula on `coordSlice`: for $1 \le p \le \infty$, $w_i \ge 0$,
and $\alpha_j > 0$, replacing the $i$-th coordinate by $u$ and $v$ yields distance
$w_i \, d(u, v)^{\alpha_i}$. -/
theorem weightedAnisotropicDist_coordSlice {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {p : ℝ≥0∞} (hp : 1 ≤ p) {w α : ι → ℝ} {i : ι}
    (hwi : 0 ≤ w i) (hα : ∀ j, 0 < α j) (x : ∀ j, X j) (u v : X i) :
    weightedAnisotropicDist p w α (coordSlice x i u) (coordSlice x i v) =
      w i * dist u v ^ α i := by
  classical
  rw [coordSlice_def, coordSlice_def]
  exact weightedAnisotropicDist_update hp hwi hα x u v

/-- Joint $\beta$-Hölder seminorm $[f]_{\beta; p, w, \alpha} \in [0, \infty]$ of a map
$f : (\forall j, X_j) \to Y$ with respect to `WeightedAnisotropicProd p w α X`. -/
noncomputable def anisotropicEHolderNorm {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y] (p : ℝ≥0∞) (w α : ι → ℝ)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    (β : ℝ≥0) (f : (∀ j, X j) → Y) : ℝ≥0∞ :=
  eHolderNorm β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd)

/-- Explicit unfolding formula for `PaperLib.Metric.anisotropicEHolderNorm`. -/
theorem anisotropicEHolderNorm_def {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y] (p : ℝ≥0∞) (w α : ι → ℝ)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    (β : ℝ≥0) (f : (∀ j, X j) → Y) :
    anisotropicEHolderNorm p w α β f =
      eHolderNorm β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd) := by rfl

section MetricRegime

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
  [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
  {p : ℝ≥0∞} {w α : ι → ℝ}
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

/-- Every constant map has vanishing joint anisotropic $\beta$-Hölder seminorm. -/
@[simp] theorem anisotropicEHolderNorm_const (β : ℝ≥0) (c : Y) :
    anisotropicEHolderNorm p w α β (Function.const (∀ j, X j) c) = 0 :=
  eHolderNorm_const _ β c

/-- The zero map has vanishing joint anisotropic $\beta$-Hölder seminorm. -/
@[simp] theorem anisotropicEHolderNorm_zero [Zero Y] (β : ℝ≥0) :
    anisotropicEHolderNorm p w α β (0 : (∀ j, X j) → Y) = 0 :=
  anisotropicEHolderNorm_const β 0

/-- If $f$ is jointly $(K, \beta)$-Hölder on `WeightedAnisotropicProd p w α X`, then every $i$-th
coordinate slice is $(K \, w_i^\beta, \alpha_i \beta)$-Hölder. -/
theorem holderWith_coordSlice {K β : ℝ≥0} {f : (∀ j, X j) → Y}
    (hf : HolderWith K β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd))
    (i : ι) (x : ∀ j, X j) :
    HolderWith (K * (w i).toNNReal ^ (β : ℝ)) ((α i).toNNReal * β)
      (fun u : X i ↦ f (coordSlice x i u)) := by
  have hw : ∀ j, 0 < w j := Fact.out
  have hα : ∀ j, 0 < α j := Fact.out
  have hw_pos : 0 < w i := hw i
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun u _ v _ ↦ ?_
  have hd := hf.dist_le (.ofProd (coordSlice x i u)) (.ofProd (coordSlice x i v))
  rw [WeightedAnisotropicProd.dist_ofProd,
    weightedAnisotropicDist_coordSlice Fact.out hw_pos.le hα,
    Real.mul_rpow hw_pos.le (Real.rpow_nonneg dist_nonneg _),
    ← Real.rpow_mul dist_nonneg] at hd
  refine hd.trans_eq ?_
  push_cast
  rw [Real.coe_toNNReal _ hw_pos.le, Real.coe_toNNReal _ (hα i).le, mul_assoc]

/-- Alias for `PaperLib.Metric.holderWith_coordSlice`. -/
theorem HolderWith.coordSlice {K β : ℝ≥0} {f : (∀ j, X j) → Y}
    (hf : HolderWith K β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd))
    (i : ι) (x : ∀ j, X j) :
    HolderWith (K * (w i).toNNReal ^ (β : ℝ)) ((α i).toNNReal * β)
      (fun u : X i ↦ f (PaperLib.Metric.coordSlice x i u)) :=
  holderWith_coordSlice hf i x

/-- Lower seminorm comparison: for every $i \in \iota$,
$w_i^{-\beta} \, [f]_{i, \alpha_i \beta} \le [f]_{\beta; p, w, \alpha}$. -/
theorem mul_sliceEHolderNorm_le_eHolderNorm {β : ℝ≥0} (f : (∀ j, X j) → Y) (i : ι) :
    ENNReal.ofReal (w i ^ (-(β : ℝ))) * sliceEHolderNorm i ((α i).toNNReal * β) f ≤
      eHolderNorm β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd) := by
  have hw_pos : 0 < w i := (Fact.out : ∀ j, 0 < w j) i
  refine le_iInf₂ fun K hK ↦ ?_
  have hsup : sliceEHolderNorm i ((α i).toNNReal * β) f ≤
      (K * (w i).toNNReal ^ (β : ℝ) : ℝ≥0) :=
    iSup_le fun x ↦ (holderWith_coordSlice hK i x).eHolderNorm_le
  calc ENNReal.ofReal (w i ^ (-(β : ℝ))) * sliceEHolderNorm i ((α i).toNNReal * β) f
      ≤ ENNReal.ofReal (w i ^ (-(β : ℝ))) * (K * (w i).toNNReal ^ (β : ℝ) : ℝ≥0) := by gcongr
    _ = K := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw_pos.le _)]
        push_cast
        rw [Real.coe_toNNReal _ hw_pos.le, ← mul_assoc, mul_comm (w i ^ (-(β : ℝ))),
          mul_assoc, ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero, mul_one,
          ENNReal.ofReal_coe_nnreal]

/-- `anisotropicEHolderNorm` form of the lower seminorm comparison: for every $i \in \iota$,
$w_i^{-\beta} \, [f]_{i, \alpha_i \beta} \le [f]_{\beta; p, w, \alpha}$. -/
theorem mul_sliceEHolderNorm_le_anisotropicEHolderNorm {β : ℝ≥0} (f : (∀ j, X j) → Y) (i : ι) :
    ENNReal.ofReal (w i ^ (-(β : ℝ))) * sliceEHolderNorm i ((α i).toNNReal * β) f ≤
      anisotropicEHolderNorm p w α β f := by
  rw [anisotropicEHolderNorm_def]
  exact mul_sliceEHolderNorm_le_eHolderNorm f i

/-- If every $i$-th coordinate slice is uniformly $(K_i, \alpha_i \beta)$-Hölder, then $f$ is
jointly $\beta$-Hölder on `WeightedAnisotropicProd p w α X` with constant
$\sum_{i \in \iota} w_i^{-\beta} K_i$. -/
theorem holderWith_weightedAnisotropicProd_of_forall_slice {β : ℝ≥0} {K : ι → ℝ≥0}
    {f : (∀ j, X j) → Y}
    (hslice : ∀ (i : ι) (z : ∀ j, X j),
      HolderWith (K i) ((α i).toNNReal * β) (fun u : X i ↦ f (coordSlice z i u))) :
    HolderWith (∑ i, (w i)⁻¹.toNNReal ^ (β : ℝ) * K i) β
      (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd) := by
  classical
  have hw : ∀ j, 0 < w j := Fact.out
  have hα : ∀ j, 0 < α j := Fact.out
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  -- Step 1: telescope along coordinate replacements from `x` to `y`.
  let zFor : Finset ι → ∀ j, X j := fun S j ↦ if j ∈ S then y.toProd j else x.toProd j
  have htel : ∀ S : Finset ι, dist (f x.toProd) (f (zFor S)) ≤
      ∑ i ∈ S, (K i : ℝ) * dist (x.toProd i) (y.toProd i) ^ (α i * (β : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hz0 : zFor ∅ = x.toProd := by ext j; simp [zFor]
      simp [hz0]
    | @insert i₀ S' hi₀ ih =>
      have hz_prev : coordSlice (zFor S') i₀ (x.toProd i₀) = zFor S' := by
        ext j; rcases eq_or_ne j i₀ with rfl | hj
        · simp [zFor, hi₀]
        · rw [coordSlice_of_ne _ _ hj]
      have hz_next : coordSlice (zFor S') i₀ (y.toProd i₀) = zFor (insert i₀ S') := by
        ext j; rcases eq_or_ne j i₀ with rfl | hj
        · simp [zFor]
        · rw [coordSlice_of_ne _ _ hj]; simp [zFor, hj]
      have hstep := (hslice i₀ (zFor S')).dist_le (x.toProd i₀) (y.toProd i₀)
      rw [hz_prev, hz_next, NNReal.coe_mul, Real.coe_toNNReal _ (hα i₀).le] at hstep
      calc dist (f x.toProd) (f (zFor (insert i₀ S')))
          ≤ dist (f x.toProd) (f (zFor S')) +
              dist (f (zFor S')) (f (zFor (insert i₀ S'))) := dist_triangle _ _ _
        _ ≤ (∑ i ∈ S', (K i : ℝ) * dist (x.toProd i) (y.toProd i) ^ (α i * (β : ℝ))) +
              (K i₀ : ℝ) * dist (x.toProd i₀) (y.toProd i₀) ^ (α i₀ * (β : ℝ)) :=
            add_le_add ih hstep
        _ = ∑ i ∈ insert i₀ S',
              (K i : ℝ) * dist (x.toProd i) (y.toProd i) ^ (α i * (β : ℝ)) := by
            rw [Finset.sum_insert hi₀, add_comm]
  -- Step 2: dominate each coordinate distance power by the joint anisotropic distance.
  have huniv : zFor Finset.univ = y.toProd := by ext j; simp [zFor]
  have hfull := htel Finset.univ
  rw [huniv] at hfull
  refine hfull.trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw_pos : 0 < w i := hw i
  have hcoord : dist (x.toProd i) (y.toProd i) ^ α i ≤ (w i)⁻¹ * dist x y := by
    rw [WeightedAnisotropicProd.dist_eq]
    have hm := mul_rpow_dist_le_weightedAnisotropicDist (p := p) Fact.out
      (fun j ↦ (hw j).le) α x.toProd y.toProd i
    calc dist (x.toProd i) (y.toProd i) ^ α i
        = (w i)⁻¹ * (w i * dist (x.toProd i) (y.toProd i) ^ α i) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul]
      _ ≤ (w i)⁻¹ * weightedAnisotropicDist p w α x.toProd y.toProd :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hw_pos.le)
  have hrpow : dist (x.toProd i) (y.toProd i) ^ (α i * (β : ℝ)) ≤
      (w i)⁻¹ ^ (β : ℝ) * dist x y ^ (β : ℝ) := by
    rw [Real.rpow_mul dist_nonneg, ← Real.mul_rpow (inv_nonneg.2 hw_pos.le) dist_nonneg]
    exact Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hcoord β.coe_nonneg
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hw_pos.le)]
  calc (K i : ℝ) * dist (x.toProd i) (y.toProd i) ^ (α i * (β : ℝ))
      ≤ (K i : ℝ) * ((w i)⁻¹ ^ (β : ℝ) * dist x y ^ (β : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (K i).coe_nonneg
    _ = (w i)⁻¹ ^ (β : ℝ) * (K i : ℝ) * dist x y ^ (β : ℝ) := by ring

/-- Upper seminorm comparison:
$[f]_{\beta; p, w, \alpha} \le \sum_{i \in \iota} w_i^{-\beta} \, [f]_{i, \alpha_i \beta}$. -/
theorem eHolderNorm_weightedAnisotropicProd_le_sum {β : ℝ≥0} (f : (∀ j, X j) → Y) :
    eHolderNorm β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd) ≤
      ∑ i, ENNReal.ofReal (w i ^ (-(β : ℝ))) * sliceEHolderNorm i ((α i).toNNReal * β) f := by
  have hw : ∀ j, 0 < w j := Fact.out
  by_cases hall : ∀ i, sliceEHolderNorm i ((α i).toNNReal * β) f < ∞
  · let K : ι → ℝ≥0 := fun i ↦ (sliceEHolderNorm i ((α i).toNNReal * β) f).toNNReal
    have hK_coe : ∀ i, (K i : ℝ≥0∞) = sliceEHolderNorm i ((α i).toNNReal * β) f :=
      fun i ↦ ENNReal.coe_toNNReal (hall i).ne
    have hslice : ∀ (i : ι) (z : ∀ j, X j),
        HolderWith (K i) ((α i).toNNReal * β) (fun u : X i ↦ f (coordSlice z i u)) :=
      fun i z ↦ holderWith_coordSlice_of_sliceEHolderNorm_le (hK_coe i).symm.le z
    refine (holderWith_weightedAnisotropicProd_of_forall_slice hslice).eHolderNorm_le.trans_eq ?_
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_pos : 0 < w i := hw i
    rw [hK_coe i]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hw_pos.le), Real.inv_rpow hw_pos.le,
      Real.rpow_neg hw_pos.le]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have htop : sliceEHolderNorm i₀ ((α i₀).toNNReal * β) f = ∞ := top_le_iff.1 hi₀
    have hpos : ENNReal.ofReal (w i₀ ^ (-(β : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hw i₀) _)).ne'
    have hle_sum :
        ENNReal.ofReal (w i₀ ^ (-(β : ℝ))) * sliceEHolderNorm i₀ ((α i₀).toNNReal * β) f ≤
          ∑ i, ENNReal.ofReal (w i ^ (-(β : ℝ))) * sliceEHolderNorm i ((α i).toNNReal * β) f :=
      Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (w i ^ (-(β : ℝ))) *
        sliceEHolderNorm i ((α i).toNNReal * β) f) (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
    rw [htop, ENNReal.mul_top hpos] at hle_sum
    exact le_top.trans hle_sum

/-- `anisotropicEHolderNorm` form of the upper seminorm comparison:
$[f]_{\beta; p, w, \alpha} \le \sum_{i \in \iota} w_i^{-\beta} \, [f]_{i, \alpha_i \beta}$. -/
theorem anisotropicEHolderNorm_le_sum {β : ℝ≥0} (f : (∀ j, X j) → Y) :
    anisotropicEHolderNorm p w α β f ≤
      ∑ i, ENNReal.ofReal (w i ^ (-(β : ℝ))) * sliceEHolderNorm i ((α i).toNNReal * β) f := by
  rw [anisotropicEHolderNorm_def]
  exact eHolderNorm_weightedAnisotropicProd_le_sum f

/-- Slice-versus-joint Hölder equivalence: $f$ is jointly $\beta$-Hölder on
`WeightedAnisotropicProd p w α X` if and only if every directional
$(\alpha_i \beta)$-Hölder slice seminorm $[f]_{i, \alpha_i \beta}$ is finite. -/
theorem memHolder_weightedAnisotropicProd_iff {β : ℝ≥0} {f : (∀ j, X j) → Y} :
    MemHolder β (fun z : WeightedAnisotropicProd p w α X ↦ f z.toProd) ↔
      ∀ i, sliceEHolderNorm i ((α i).toNNReal * β) f < ∞ := by
  have hw : ∀ j, 0 < w j := Fact.out
  rw [← eHolderNorm_lt_top]
  constructor
  · intro h i
    have hle := mul_sliceEHolderNorm_le_eHolderNorm (p := p) (w := w) (α := α) (β := β) f i
    have hpos : ENNReal.ofReal (w i ^ (-(β : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hw i) _)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpos] at hle
    exact (lt_of_le_of_lt hle h).false
  · intro hall
    refine lt_of_le_of_lt (eHolderNorm_weightedAnisotropicProd_le_sum f) ?_
    exact ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hall i)

/-- `anisotropicEHolderNorm` form of the slice-versus-joint Hölder equivalence:
`anisotropicEHolderNorm p w α β f < ∞` holds if and only if every directional
$(\alpha_i \beta)$-Hölder slice seminorm is finite. -/
theorem anisotropicEHolderNorm_lt_top_iff {β : ℝ≥0} {f : (∀ j, X j) → Y} :
    anisotropicEHolderNorm p w α β f < ∞ ↔
      ∀ i, sliceEHolderNorm i ((α i).toNNReal * β) f < ∞ := by
  rw [anisotropicEHolderNorm_def, eHolderNorm_lt_top]
  exact memHolder_weightedAnisotropicProd_iff

end MetricRegime

section NNRealExponents

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
  [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
  {p : ℝ≥0∞} {w : ι → ℝ≥0} {α : ι → ℝ≥0}
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < (w i : ℝ))] [Fact (∀ i, 0 < (α i : ℝ))]
  [Fact (∀ i, (α i : ℝ) ≤ 1)]

/-- `NNReal`-parameterized lower seminorm comparison without `Real.toNNReal` coercions:
$(w_i^{-\beta}) \, [f]_{i, \alpha_i \beta} \le [f]_{\beta; p, w, \alpha}$. -/
theorem mul_sliceEHolderNorm_nnreal_le_eHolderNorm {β : ℝ≥0} (f : (∀ j, X j) → Y) (i : ι) :
    ((w i ^ (-(β : ℝ)) : ℝ≥0) : ℝ≥0∞) * sliceEHolderNorm i (α i * β) f ≤
      eHolderNorm β
        (fun z : WeightedAnisotropicProd p (fun j ↦ (w j : ℝ)) (fun j ↦ (α j : ℝ)) X ↦
          f z.toProd) := by
  have h := mul_sliceEHolderNorm_le_eHolderNorm
    (p := p) (w := fun j ↦ (w j : ℝ)) (α := fun j ↦ (α j : ℝ)) (β := β) f i
  rwa [Real.toNNReal_coe, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal] at h

/-- `NNReal`-parameterized upper seminorm comparison without `Real.toNNReal` coercions:
$[f]_{\beta; p, w, \alpha} \le \sum_{i \in \iota} w_i^{-\beta} \, [f]_{i, \alpha_i \beta}$. -/
theorem eHolderNorm_weightedAnisotropicProd_nnreal_le_sum {β : ℝ≥0} (f : (∀ j, X j) → Y) :
    eHolderNorm β
        (fun z : WeightedAnisotropicProd p (fun j ↦ (w j : ℝ)) (fun j ↦ (α j : ℝ)) X ↦
          f z.toProd) ≤
      ∑ i, ((w i ^ (-(β : ℝ)) : ℝ≥0) : ℝ≥0∞) * sliceEHolderNorm i (α i * β) f := by
  refine (eHolderNorm_weightedAnisotropicProd_le_sum
    (p := p) (w := fun j ↦ (w j : ℝ)) (α := fun j ↦ (α j : ℝ)) (β := β) f).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.toNNReal_coe, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]

/-- `NNReal`-parameterized slice-versus-joint Hölder equivalence:
`MemHolder β` on `WeightedAnisotropicProd` holds iff `sliceEHolderNorm i (α i * β) f < ∞` for all
`i`. -/
theorem memHolder_weightedAnisotropicProd_nnreal_iff {β : ℝ≥0} {f : (∀ j, X j) → Y} :
    MemHolder β
        (fun z : WeightedAnisotropicProd p (fun j ↦ (w j : ℝ)) (fun j ↦ (α j : ℝ)) X ↦
          f z.toProd) ↔
      ∀ i, sliceEHolderNorm i (α i * β) f < ∞ := by
  simpa [Real.toNNReal_coe] using
    memHolder_weightedAnisotropicProd_iff
      (p := p) (w := fun j ↦ (w j : ℝ)) (α := fun j ↦ (α j : ℝ)) (β := β) (f := f)

end NNRealExponents

end JointHolderEquivalence

/-! ### 3. Anisotropic Dilation Scaling -/

/-- Translation-invariant bridge between `PaperLib.Metric.weightedAnisotropicDist` and
`PaperLib.NormedSpace.weightedAnisotropicGauge` on products of seminormed additive groups:
$d_{p, w, \alpha}(x, y) = N_{p, w, \alpha^{-1}}(x - y)$. -/
theorem weightedAnisotropicDist_eq_weightedAnisotropicGauge_sub
    {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (p : ℝ≥0∞) (w α : ι → ℝ) (x y : ∀ i, E i) :
    weightedAnisotropicDist p w α x y =
      PaperLib.NormedSpace.weightedAnisotropicGauge p w (fun i ↦ (α i)⁻¹) (x - y) := by
  rw [weightedAnisotropicDist_def, PaperLib.NormedSpace.weightedAnisotropicGauge_def]
  congr 2; ext i; rw [dist_eq_norm, Pi.sub_apply, inv_inv]

section DilationScaling

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Exact degree-$1$ scaling of `weightedAnisotropicDist` under the inverse-exponent dilation
$\delta_t^{\alpha^{-1}}$ for $p \neq 0$, $\alpha_i > 0$, and $t \ge 0$. -/
theorem weightedAnisotropicDist_anisotropicDilate
    {p : ℝ≥0∞} (hp : p ≠ 0) (w : ι → ℝ) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 ≤ t) (x y : ∀ i, E i) :
    weightedAnisotropicDist p w α
        (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t x)
        (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t y) =
      t * weightedAnisotropicDist p w α x y := by
  have ha : ∀ i, 0 < (α i)⁻¹ := fun i ↦ inv_pos.2 (hα i)
  rw [weightedAnisotropicDist_eq_weightedAnisotropicGauge_sub,
    weightedAnisotropicDist_eq_weightedAnisotropicGauge_sub p w α x y,
    ← PaperLib.NormedSpace.anisotropicDilate_sub,
    PaperLib.NormedSpace.weightedAnisotropicGauge_anisotropicDilate hp w ha ht]

/-- Exact dilation scaling of the joint $\beta$-Hölder seminorm under $\delta_t^{\alpha^{-1}}$
for $t > 0$:
$[f \circ \delta_t^{\alpha^{-1}}]_{\beta; p, w, \alpha} = t^\beta \, [f]_{\beta; p, w, \alpha}$. -/
theorem eHolderNorm_comp_anisotropicDilate {Y : Type*} [PseudoMetricSpace Y]
    {p : ℝ≥0∞} {w α : ι → ℝ}
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    {β : ℝ≥0} {t : ℝ} (ht : 0 < t) (f : (∀ i, E i) → Y) :
    eHolderNorm β
        (fun z : WeightedAnisotropicProd p w α E ↦
          f (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t z.toProd)) =
      ENNReal.ofReal (t ^ (β : ℝ)) *
        eHolderNorm β (fun z : WeightedAnisotropicProd p w α E ↦ f z.toProd) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hα : ∀ i, 0 < α i := Fact.out
  -- Step 1: establish the upper scaling inequality for an arbitrary positive scale `s > 0`.
  have hscale : ∀ {s : ℝ}, 0 < s → ∀ (g : (∀ i, E i) → Y),
      eHolderNorm β
        (fun z : WeightedAnisotropicProd p w α E ↦
          g (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) s z.toProd)) ≤
      ENNReal.ofReal (s ^ (β : ℝ)) *
        eHolderNorm β (fun z : WeightedAnisotropicProd p w α E ↦ g z.toProd) := by
    intro s hs g
    have hs_pos : ENNReal.ofReal (s ^ (β : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs _)).ne'
    rw [← ENNReal.div_le_iff' hs_pos ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun K hK ↦ ?_
    rw [ENNReal.div_le_iff' hs_pos ENNReal.ofReal_ne_top]
    have hKs : HolderWith (s.toNNReal ^ (β : ℝ) * K) β
        (fun z : WeightedAnisotropicProd p w α E ↦
          g (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) s z.toProd)) := by
      rw [← holderOnWith_univ]
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      have hd := hK.dist_le
        (.ofProd (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) s x.toProd))
        (.ofProd (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) s y.toProd))
      rw [WeightedAnisotropicProd.dist_ofProd,
        weightedAnisotropicDist_anisotropicDilate hp0 w hα hs.le,
        ← WeightedAnisotropicProd.dist_eq, Real.mul_rpow hs.le dist_nonneg] at hd
      refine hd.trans_eq ?_
      push_cast; rw [Real.coe_toNNReal _ hs.le]; ring
    refine hKs.eHolderNorm_le.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    push_cast; rw [Real.coe_toNNReal _ hs.le]
  -- Step 2: apply the upper bound at `t⁻¹` to deduce the reverse inequality.
  refine le_antisymm (hscale ht f) ?_
  have hinv := hscale (inv_pos.2 ht)
    (fun x ↦ f (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t x))
  have hcomp :
      (fun z : WeightedAnisotropicProd p w α E ↦
        f (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t
          (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t⁻¹ z.toProd))) =
      fun z : WeightedAnisotropicProd p w α E ↦ f z.toProd := by
    ext z; rw [PaperLib.NormedSpace.anisotropicDilate_inv_cancel _ ht]
  rw [hcomp] at hinv
  calc ENNReal.ofReal (t ^ (β : ℝ)) *
        eHolderNorm β (fun z : WeightedAnisotropicProd p w α E ↦ f z.toProd)
      ≤ ENNReal.ofReal (t ^ (β : ℝ)) * (ENNReal.ofReal (t⁻¹ ^ (β : ℝ)) *
          eHolderNorm β
            (fun z : WeightedAnisotropicProd p w α E ↦
              f (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t z.toProd))) := by
        gcongr
    _ = eHolderNorm β
          (fun z : WeightedAnisotropicProd p w α E ↦
            f (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t z.toProd)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
          ← Real.mul_rpow ht.le (inv_nonneg.2 ht.le), mul_inv_cancel₀ ht.ne',
          Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- `anisotropicEHolderNorm` form of exact dilation scaling under $\delta_t^{\alpha^{-1}}$
($t > 0$). -/
theorem anisotropicEHolderNorm_comp_anisotropicDilate {Y : Type*} [PseudoMetricSpace Y]
    {p : ℝ≥0∞} {w α : ι → ℝ}
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    {β : ℝ≥0} {t : ℝ} (ht : 0 < t) (f : (∀ i, E i) → Y) :
    anisotropicEHolderNorm p w α β
        (fun x ↦ f (PaperLib.NormedSpace.anisotropicDilate (fun i ↦ (α i)⁻¹) t x)) =
      ENNReal.ofReal (t ^ (β : ℝ)) * anisotropicEHolderNorm p w α β f :=
  eHolderNorm_comp_anisotropicDilate ht f

end DilationScaling

/-! ### 4. Partial Constancy vs Nonconstancy -/

section PartialConstancy

/-- Any $\gamma$-Hölder map with $\gamma > 1$ from a real seminormed space into a metric space is
globally constant. -/
theorem eq_of_holderWith_gt_one {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {K γ : ℝ≥0} (hγ : 1 < γ) {g : E → Y} (hg : HolderWith K γ g) (u v : E) :
    g u = g v := by
  have hγ_real : (1 : ℝ) < γ := by exact_mod_cast hγ
  have hsub_pos : 0 < (γ : ℝ) - 1 := sub_pos.2 hγ_real
  -- Step 1: bound `dist (g u) (g v)` by subdividing the affine segment into `n` equal steps.
  have hbound : ∀ n : ℕ, 1 ≤ n →
      dist (g u) (g v) ≤ (K : ℝ) * ‖v - u‖ ^ (γ : ℝ) * (n : ℝ) ^ (-((γ : ℝ) - 1)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    let pt : ℕ → E := fun k ↦ u + ((k : ℝ) / (n : ℝ)) • (v - u)
    have hpt0 : pt 0 = u := by simp [pt]
    have hptn : pt n = v := by simp [pt, div_self hn_pos.ne']
    have htel : ∀ k : ℕ, dist (g (pt 0)) (g (pt k)) ≤
        (k : ℝ) * ((K : ℝ) * (‖v - u‖ / (n : ℝ)) ^ (γ : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep_norm : dist (pt k) (pt (k + 1)) = ‖v - u‖ / (n : ℝ) := by
          rw [dist_eq_norm]
          have hsub : pt k - pt (k + 1) = (-(1 / (n : ℝ))) • (v - u) := by
            simp only [pt, Nat.cast_add, Nat.cast_one]
            rw [add_sub_add_left_eq_sub, ← sub_smul]
            congr 1; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.2 hn_pos),
            one_div_mul_eq_div]
        have hstep : dist (g (pt k)) (g (pt (k + 1))) ≤
            (K : ℝ) * (‖v - u‖ / (n : ℝ)) ^ (γ : ℝ) := by
          simpa [hstep_norm] using hg.dist_le (pt k) (pt (k + 1))
        calc dist (g (pt 0)) (g (pt (k + 1)))
            ≤ dist (g (pt 0)) (g (pt k)) + dist (g (pt k)) (g (pt (k + 1))) := dist_triangle _ _ _
          _ ≤ (k : ℝ) * ((K : ℝ) * (‖v - u‖ / (n : ℝ)) ^ (γ : ℝ)) +
              (K : ℝ) * (‖v - u‖ / (n : ℝ)) ^ (γ : ℝ) := add_le_add ih hstep
          _ = ((k + 1 : ℕ) : ℝ) * ((K : ℝ) * (‖v - u‖ / (n : ℝ)) ^ (γ : ℝ)) := by push_cast; ring
    have hn_tel := htel n
    rw [hpt0, hptn] at hn_tel
    refine hn_tel.trans_eq ?_
    rw [Real.div_rpow (norm_nonneg _) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    calc (n : ℝ) * ((K : ℝ) * (‖v - u‖ ^ (γ : ℝ) * (n : ℝ) ^ (-(γ : ℝ))))
        = (K : ℝ) * ‖v - u‖ ^ (γ : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(γ : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (K : ℝ) * ‖v - u‖ ^ (γ : ℝ) * (n : ℝ) ^ (-((γ : ℝ) - 1)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  -- Step 2: pass to the limit `n → ∞` using `γ - 1 > 0`.
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun x : ℝ ↦ x ^ (-((γ : ℝ) - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hsub_pos
  have htend : Tendsto
      (fun n : ℕ ↦ (K : ℝ) * ‖v - u‖ ^ (γ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((γ : ℝ) - 1)))
      atTop (𝓝 0) := by
    simpa using (h2.comp h1).const_mul ((K : ℝ) * ‖v - u‖ ^ (γ : ℝ))
  have hd_le : dist (g u) (g v) ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun n ↦ hbound (n + 1) (Nat.succ_pos n))
  exact dist_eq_zero.1 (le_antisymm hd_le dist_nonneg)

/-- **Partial directional constancy**: if $f$ is jointly $\beta$-Hölder on
`WeightedAnisotropicProd p w α E` over real seminormed spaces $(E_i)_{i \in \iota}$ into a metric
space $Y$, and $i_0 \in \iota$ satisfies $\alpha_{i_0} \beta > 1$, then $f$ is constant along every
$i_0$-th coordinate fiber. -/
theorem coordSlice_eq_of_memHolder_of_one_lt {ι : Type*} [Fintype ι] {E : ι → Type*} {Y : Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [MetricSpace Y]
    {p : ℝ≥0∞} {w α : ι → ℝ}
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    {β : ℝ≥0} {f : (∀ j, E j) → Y}
    (hf : MemHolder β (fun z : WeightedAnisotropicProd p w α E ↦ f z.toProd))
    {i₀ : ι} (hi₀ : 1 < α i₀ * (β : ℝ)) (x : ∀ j, E j) (u v : E i₀) :
    f (coordSlice x i₀ u) = f (coordSlice x i₀ v) := by
  have hα₀ : 0 ≤ α i₀ := ((Fact.out : ∀ j, 0 < α j) i₀).le
  obtain ⟨K, hK⟩ := hf
  have hγ : 1 < (α i₀).toNNReal * β := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hα₀]
    exact hi₀
  exact eq_of_holderWith_gt_one hγ (HolderWith.coordSlice hK i₀ x) u v

/-- Seminorm form of partial directional constancy: if `anisotropicEHolderNorm p w α β f < ∞` and
`1 < α i₀ * β`, then `f (coordSlice x i₀ u) = f (coordSlice x i₀ v)`. -/
theorem coordSlice_eq_of_anisotropicEHolderNorm_lt_top {ι : Type*} [Fintype ι]
    {E : ι → Type*} {Y : Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [MetricSpace Y]
    {p : ℝ≥0∞} {w α : ι → ℝ}
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]
    {β : ℝ≥0} {f : (∀ j, E j) → Y}
    (hf : anisotropicEHolderNorm p w α β f < ∞)
    {i₀ : ι} (hi₀ : 1 < α i₀ * (β : ℝ)) (x : ∀ j, E j) (u v : E i₀) :
    f (coordSlice x i₀ u) = f (coordSlice x i₀ v) :=
  coordSlice_eq_of_memHolder_of_one_lt (eHolderNorm_lt_top.1 hf) hi₀ x u v

/-! #### Anisotropic Nonconstancy Example at $\beta = 2$ -/

/-- Bounded planar cusp map $f(x_0, x_1) = \min(1, |x_1|^{2/3})$ on $\mathbb{R}^2$, showing
that a jointly $2$-Hölder map on $(\mathbb{R} \times \mathbb{R})_{1, (1, 1), (1, 1/3)}$ is
constant along $x_0$ ($\alpha_0 \beta = 2 > 1$) while remaining nonconstant along $x_1$
($\alpha_1 \beta = 2/3 \le 1$). -/
noncomputable def anisotropicCuspWitness (x : Fin 2 → ℝ) : ℝ := min 1 (|x 1| ^ (2 / 3 : ℝ))

/-- Evaluation formula for `PaperLib.Metric.anisotropicCuspWitness`. -/
@[grind =] theorem anisotropicCuspWitness_apply (x : Fin 2 → ℝ) :
    anisotropicCuspWitness x = min 1 (|x 1| ^ (2 / 3 : ℝ)) := by rfl

namespace WeightedAnisotropicProd

/-- Positivity fact `∀ i, 0 < (![1, 1 / 3] : Fin 2 → ℝ) i` for the `(1, 1/3)` anisotropy tuple. -/
scoped instance instFactPosOneOneThirdFin2 :
    Fact (∀ i : Fin 2, 0 < (![1, 1 / 3] : Fin 2 → ℝ) i) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num⟩

/-- Concavity-regime fact `∀ i, (![1, 1 / 3] : Fin 2 → ℝ) i ≤ 1` for the `(1, 1/3)` tuple. -/
scoped instance instFactLeOneOneThirdFin2 :
    Fact (∀ i : Fin 2, (![1, 1 / 3] : Fin 2 → ℝ) i ≤ 1) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num⟩

end WeightedAnisotropicProd

open scoped WeightedAnisotropicProd

/-- `anisotropicCuspWitness` is jointly $2$-Hölder with constant $1$ on
`WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 3] (fun _ ↦ ℝ)`. -/
theorem holderWith_anisotropicCuspWitness :
    HolderWith 1 2
      (fun z : WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 3] (fun _ ↦ ℝ) ↦
        anisotropicCuspWitness z.toProd) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have h23_le : (2 / 3 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hcusp : HolderWith 1 (2 / 3 : ℝ≥0) (fun t : ℝ ↦ ‖t‖ ^ ((2 / 3 : ℝ≥0) : ℝ)) :=
    TauCeti.holderWith_norm_rpow h23_le
  have hd_cusp := hcusp.dist_le (x.toProd 1) (y.toProd 1)
  have hpow_cast : ((2 / 3 : ℝ≥0) : ℝ) = (2 / 3 : ℝ) := by push_cast; norm_num
  rw [hpow_cast, NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hd_cusp
  have hmin_lip : dist (anisotropicCuspWitness x.toProd) (anisotropicCuspWitness y.toProd) ≤
      dist (|x.toProd 1| ^ (2 / 3 : ℝ)) (|y.toProd 1| ^ (2 / 3 : ℝ)) := by
    have hlip : LipschitzWith 1 (fun t : ℝ ↦ min (1 : ℝ) t) := by
      simpa using (LipschitzWith.const' (K := 1) (1 : ℝ)).min LipschitzWith.id
    simpa [anisotropicCuspWitness_apply] using
      hlip.dist_le_mul (|x.toProd 1| ^ (2 / 3 : ℝ)) (|y.toProd 1| ^ (2 / 3 : ℝ))
  have hd_prod : dist x y =
      dist (x.toProd 0) (y.toProd 0) + dist (x.toProd 1) (y.toProd 1) ^ (1 / 3 : ℝ) := by
    rw [WeightedAnisotropicProd.dist_eq,
      weightedAnisotropicDist_one (fun i ↦ by fin_cases i <;> norm_num), Fin.sum_univ_two]
    simp [Real.rpow_one]
  have hsq : dist (x.toProd 1) (y.toProd 1) ^ (2 / 3 : ℝ) =
      (dist (x.toProd 1) (y.toProd 1) ^ (1 / 3 : ℝ)) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul dist_nonneg]; norm_num
  calc dist (anisotropicCuspWitness x.toProd) (anisotropicCuspWitness y.toProd)
      ≤ dist (x.toProd 1) (y.toProd 1) ^ (2 / 3 : ℝ) := hmin_lip.trans hd_cusp
    _ = (dist (x.toProd 1) (y.toProd 1) ^ (1 / 3 : ℝ)) ^ (2 : ℝ) := hsq
    _ ≤ (dist x y) ^ (2 : ℝ) := by
        refine Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) ?_ (by norm_num)
        rw [hd_prod]; exact le_add_of_nonneg_left dist_nonneg
    _ = (1 : ℝ≥0) * dist x y ^ ((2 : ℝ≥0) : ℝ) := by norm_num

/-- `anisotropicCuspWitness` belongs to `MemHolder 2` on
`WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 3] (fun _ ↦ ℝ)`. -/
theorem memHolder_anisotropicCuspWitness :
    MemHolder 2
      (fun z : WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 3] (fun _ ↦ ℝ) ↦
        anisotropicCuspWitness z.toProd) :=
  holderWith_anisotropicCuspWitness.memHolder

/-- `anisotropicCuspWitness` is independent of the first coordinate `0`. -/
theorem anisotropicCuspWitness_coordSlice_zero (x : Fin 2 → ℝ) (u v : ℝ) :
    anisotropicCuspWitness (coordSlice x 0 u) = anisotropicCuspWitness (coordSlice x 0 v) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp [anisotropicCuspWitness_apply, coordSlice_of_ne _ _ hne]

/-- `anisotropicCuspWitness` takes values in `[0, 1]`. -/
theorem anisotropicCuspWitness_mem_Icc (x : Fin 2 → ℝ) :
    anisotropicCuspWitness x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _), min_le_left _ _⟩

/-- At `(0, 0)`, `anisotropicCuspWitness` evaluates to `0`. -/
theorem anisotropicCuspWitness_zero_zero : anisotropicCuspWitness ![0, 0] = 0 := by
  rw [anisotropicCuspWitness_apply]; norm_num

/-- At `(0, 1)`, `anisotropicCuspWitness` evaluates to `1`. -/
theorem anisotropicCuspWitness_zero_one : anisotropicCuspWitness ![0, 1] = 1 := by
  rw [anisotropicCuspWitness_apply]; norm_num

/-- Nonconstancy separation: on the nontrivial space
`WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 3] (fun _ ↦ ℝ)`, there exists a bounded
map that is jointly $2$-Hölder with constant $1$, independent of coordinate `0`, and strictly
nonconstant. -/
theorem exists_ne_anisotropicCuspWitness :
    ∃ z₁ z₂ : WeightedAnisotropicProd 1 ![1, 1] ![1, 1 / 3] (fun _ ↦ ℝ),
      anisotropicCuspWitness z₁.toProd ≠ anisotropicCuspWitness z₂.toProd :=
  ⟨.ofProd ![0, 0], .ofProd ![0, 1], by
    rw [WeightedAnisotropicProd.toProd_ofProd, WeightedAnisotropicProd.toProd_ofProd,
      anisotropicCuspWitness_zero_zero, anisotropicCuspWitness_zero_one]
    exact zero_ne_one⟩

end PartialConstancy

/-! ### 5. Canonical Isometric Specializations -/

namespace WeightedAnisotropicProd

/-- Positivity fact `∀ _ : ι, 0 < (1 : ℝ)` for unit weights and unit exponents. -/
scoped instance instFactConstOnePos {ι : Type*} :
    Fact (∀ i : ι, (0 : ℝ) < (fun _ ↦ 1 : ι → ℝ) i) :=
  ⟨fun _ ↦ one_pos⟩

/-- Upper-bound fact `∀ _ : ι, (1 : ℝ) ≤ 1` for unit anisotropy exponents. -/
scoped instance instFactConstOneLeOne {ι : Type*} :
    Fact (∀ i : ι, (fun _ ↦ 1 : ι → ℝ) i ≤ 1) :=
  ⟨fun _ ↦ le_rfl⟩

section IsotropicPiLp

/-- **Isotropic $\ell^p$ specialization**: for $w = \mathbf{1}$, $\alpha = \mathbf{1}$, and
$1 \le p \le \infty$, `PaperLib.Metric.WeightedAnisotropicProd p 1 1 X` is canonically isometric to
`PiLp p X`. -/
noncomputable def isometryEquivPiLp {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PaperLib.Metric.WeightedAnisotropicProd p (fun _ ↦ 1) (fun _ ↦ 1) X ≃ᵢ PiLp p X where
  toFun z := WithLp.toLp p z.toProd
  invFun z := .ofProd (WithLp.ofLp z)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    rw [edist_dist, edist_dist]; congr 1
    rw [PaperLib.Metric.WeightedAnisotropicProd.dist_eq, weightedAnisotropicDist_def]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [PiLp.dist_eq_iSup, PiLp.norm_eq_ciSup]
      exact iSup_congr fun i ↦ by
        simp [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [PiLp.dist_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]

/-- Unfolding formula for `isometryEquivPiLp` via `WithLp.toLp`. -/
theorem isometryEquivPiLp_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : PaperLib.Metric.WeightedAnisotropicProd p (fun _ ↦ 1) (fun _ ↦ 1) X) :
    isometryEquivPiLp p z = WithLp.toLp p z.toProd := by rfl

/-- Forward coordinate evaluation of `isometryEquivPiLp p`. -/
@[simp, grind =] theorem isometryEquivPiLp_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : PaperLib.Metric.WeightedAnisotropicProd p (fun _ ↦ 1) (fun _ ↦ 1) X) (i : ι) :
    isometryEquivPiLp p z i = z.toProd i := by rfl

/-- Inverse evaluation of `isometryEquivPiLp p` wraps `WithLp.ofLp z` via `ofProd`. -/
@[simp, grind =] theorem isometryEquivPiLp_symm_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : PiLp p X) :
    (isometryEquivPiLp p).symm z = .ofProd (WithLp.ofLp z) := by rfl

end IsotropicPiLp

section TwoFactorBridges

universe u

/-- Dependent `PseudoMetricSpace` instance on a two-factor `Bool.rec X Y` family. -/
scoped instance instPseudoMetricSpaceBoolRec (X Y : Type u)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ∀ b : Bool, PseudoMetricSpace (Bool.rec X Y b)
  | false => ‹PseudoMetricSpace X›
  | true => ‹PseudoMetricSpace Y›

/-- Dependent `MetricSpace` instance on a two-factor `Bool.rec X Y` family whose underlying
`PseudoMetricSpace` projection is definitionally `instPseudoMetricSpaceBoolRec`. -/
scoped instance instMetricSpaceBoolRec (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    ∀ b : Bool, MetricSpace (Bool.rec X Y b) := fun b ↦
  let _ : PseudoMetricSpace (Bool.rec X Y b) := instPseudoMetricSpaceBoolRec X Y b
  have _ : T0Space (Bool.rec X Y b) := by cases b <;> dsimp <;> infer_instance
  MetricSpace.ofT0PseudoMetricSpace (Bool.rec X Y b)

/-- Parabolic anisotropy exponent tuple on `Bool`: spatial exponent `1` at `false` and temporal
exponent `1 / 2` at `true`. -/
noncomputable def parabolicExp : Bool → ℝ := Bool.rec 1 (1 / 2)

/-- Explicit unfolding formula for `PaperLib.Metric.WeightedAnisotropicProd.parabolicExp`. -/
theorem parabolicExp_def : parabolicExp = Bool.rec 1 (1 / 2) := by rfl

/-- The spatial exponent `parabolicExp false` equals `1`. -/
@[simp] theorem parabolicExp_false : parabolicExp false = 1 := by rfl

/-- The temporal exponent `parabolicExp true` equals `1 / 2`. -/
@[simp] theorem parabolicExp_true : parabolicExp true = 1 / 2 := by rfl

/-- Positivity fact `∀ b, 0 < parabolicExp b`. -/
scoped instance instFactPosParabolicExp : Fact (∀ b : Bool, 0 < parabolicExp b) :=
  ⟨fun b ↦ by cases b <;> norm_num [parabolicExp]⟩

/-- Concavity-regime fact `∀ b, parabolicExp b ≤ 1`. -/
scoped instance instFactLeOneParabolicExp : Fact (∀ b : Bool, parabolicExp b ≤ 1) :=
  ⟨fun b ↦ by cases b <;> norm_num [parabolicExp]⟩

/-- **Parabolic space-time isometric specialization**: for any pseudometric space `E`, the
two-factor weighted anisotropic product with $p = 1$, $w = (1, 1)$, and $\alpha = (1, 1/2)$ is
isometric to `TauCeti.ParabolicSpaceTime E`. -/
noncomputable def isometryEquivParabolicSpaceTime (E : Type u) [PseudoMetricSpace E] :
    PaperLib.Metric.WeightedAnisotropicProd 1 (fun _ ↦ 1) parabolicExp
        (Bool.rec E (ULift.{u} ℝ)) ≃ᵢ
      TauCeti.ParabolicSpaceTime E where
  toFun z := TauCeti.ParabolicSpaceTime.ofCoords (z.toProd false) (z.toProd true).down
  invFun q := .ofProd (Bool.rec q.space (ULift.up q.time))
  left_inv z := by ext b; cases b <;> simp
  right_inv q := by simp
  isometry_toFun x y := by
    rw [edist_dist, edist_dist]; congr 1
    rw [TauCeti.ParabolicSpaceTime.dist_ofCoords, PaperLib.Metric.WeightedAnisotropicProd.dist_eq,
      weightedAnisotropicDist_one (fun _ ↦ zero_le_one)]
    simp only [Fintype.sum_bool, parabolicExp_false, parabolicExp_true, one_mul, Real.rpow_one,
      Real.sqrt_eq_rpow, Real.dist_eq, ULift.dist_eq]
    ring

/-- Forward evaluation of `isometryEquivParabolicSpaceTime E`. -/
@[simp, grind =] theorem isometryEquivParabolicSpaceTime_apply (E : Type u) [PseudoMetricSpace E]
    (z : PaperLib.Metric.WeightedAnisotropicProd 1 (fun _ ↦ 1) parabolicExp
      (Bool.rec E (ULift.{u} ℝ))) :
    isometryEquivParabolicSpaceTime E z =
      TauCeti.ParabolicSpaceTime.ofCoords (z.toProd false) (z.toProd true).down := by rfl

/-- Inverse evaluation of `isometryEquivParabolicSpaceTime E`. -/
@[simp, grind =]
theorem isometryEquivParabolicSpaceTime_symm_apply (E : Type u) [PseudoMetricSpace E]
    (q : TauCeti.ParabolicSpaceTime E) :
    (isometryEquivParabolicSpaceTime E).symm q =
      .ofProd (Bool.rec q.space (ULift.up q.time)) := by rfl

/-- **Parabolic bounded Hölder Banach space equivalence**: precomposition along
`isometryEquivParabolicSpaceTime E` induces a linear isometric equivalence between
`TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime E) F` and the corresponding bounded
$\beta$-Hölder space on `PaperLib.Metric.WeightedAnisotropicProd`. -/
noncomputable def holderSpaceParabolicLIE (β : ℝ≥0) (E : Type u) [MetricSpace E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime E) F ≃ₗᵢ[ℝ]
      TauCeti.HolderSpace β
        (PaperLib.Metric.WeightedAnisotropicProd 1 (fun _ ↦ 1) parabolicExp
          (Bool.rec E (ULift.{u} ℝ))) F :=
  TauCeti.HolderSpace.compIsometryLIE (α := β) (Y := F) (isometryEquivParabolicSpaceTime E)

/-- Explicit unfolding formula for `holderSpaceParabolicLIE` via `compLipschitzL`. -/
theorem holderSpaceParabolicLIE_def (β : ℝ≥0) (E : Type u) [MetricSpace E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime E) F) :
    holderSpaceParabolicLIE β E F f =
      TauCeti.HolderSpace.compLipschitzL
        (isometryEquivParabolicSpaceTime E : _ → _)
        (isometryEquivParabolicSpaceTime E).isometry.lipschitzWith f :=
  TauCeti.HolderSpace.compIsometryLIE_def (isometryEquivParabolicSpaceTime E) f

/-- Pointwise evaluation of `holderSpaceParabolicLIE β E F f`. -/
@[simp, grind =] theorem holderSpaceParabolicLIE_apply (β : ℝ≥0) (E : Type u) [MetricSpace E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime E) F)
    (z : PaperLib.Metric.WeightedAnisotropicProd 1 (fun _ ↦ 1) parabolicExp
      (Bool.rec E (ULift.{u} ℝ))) :
    holderSpaceParabolicLIE β E F f z = f (isometryEquivParabolicSpaceTime E z) :=
  TauCeti.HolderSpace.compIsometryLIE_apply (isometryEquivParabolicSpaceTime E) f z

/-- Pointwise evaluation of `(holderSpaceParabolicLIE β E F).symm f`. -/
@[simp, grind =] theorem holderSpaceParabolicLIE_symm_apply (β : ℝ≥0) (E : Type u) [MetricSpace E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : TauCeti.HolderSpace β
      (PaperLib.Metric.WeightedAnisotropicProd 1 (fun _ ↦ 1) parabolicExp
        (Bool.rec E (ULift.{u} ℝ))) F)
    (q : TauCeti.ParabolicSpaceTime E) :
    (holderSpaceParabolicLIE β E F).symm f q = f ((isometryEquivParabolicSpaceTime E).symm q) :=
  TauCeti.HolderSpace.compIsometryLIE_symm_apply (isometryEquivParabolicSpaceTime E) f q

/-- Positivity fact `∀ b, 0 < (Bool.rec 1 θ) b` when `0 < θ`. -/
scoped instance instFactBoolRecOnePos {θ : ℝ} [Fact (0 < θ)] :
    Fact (∀ b : Bool, 0 < (Bool.rec 1 θ : Bool → ℝ) b) :=
  ⟨Bool.rec one_pos Fact.out⟩

/-- **Weighted skew-product isometric specialization**: for metric spaces `X` and `Y` and weight
`θ > 0`, the two-factor weighted anisotropic product with $p = 1$, $w = (1, \theta)$, and
$\alpha = (1, 1)$ is isometric to `Dynamics.WeightedSkewProd X Y θ`. -/
noncomputable def isometryEquivWeightedSkewProd (X Y : Type u) [MetricSpace X] [MetricSpace Y]
    (θ : ℝ) [Fact (0 < θ)] :
    PaperLib.Metric.WeightedAnisotropicProd 1 (Bool.rec 1 θ) (fun _ ↦ 1) (Bool.rec X Y) ≃ᵢ
      Dynamics.WeightedSkewProd X Y θ where
  toFun z := Dynamics.WeightedSkewProd.ofProd (z.toProd false, z.toProd true)
  invFun u := .ofProd (Bool.rec u.toProd.1 u.toProd.2)
  left_inv z := by ext b; cases b <;> rfl
  right_inv u := by ext <;> rfl
  isometry_toFun x y := by
    rw [edist_dist, edist_dist]; congr 1
    rw [Dynamics.WeightedSkewProd.dist_ofProd, Dynamics.weightedSkewDist_apply,
      PaperLib.Metric.WeightedAnisotropicProd.dist_eq,
      weightedAnisotropicDist_one
        (Bool.rec zero_le_one (Fact.out : 0 < θ).le)]
    simp only [Fintype.sum_bool, one_mul, Real.rpow_one]
    ring

/-- Forward evaluation of `isometryEquivWeightedSkewProd X Y θ`. -/
@[simp, grind =]
theorem isometryEquivWeightedSkewProd_apply (X Y : Type u) [MetricSpace X] [MetricSpace Y]
    (θ : ℝ) [Fact (0 < θ)]
    (z : PaperLib.Metric.WeightedAnisotropicProd 1 (Bool.rec 1 θ) (fun _ ↦ 1) (Bool.rec X Y)) :
    isometryEquivWeightedSkewProd X Y θ z =
      Dynamics.WeightedSkewProd.ofProd (z.toProd false, z.toProd true) := by rfl

/-- Inverse evaluation of `isometryEquivWeightedSkewProd X Y θ`. -/
@[simp, grind =]
theorem isometryEquivWeightedSkewProd_symm_apply (X Y : Type u) [MetricSpace X] [MetricSpace Y]
    (θ : ℝ) [Fact (0 < θ)] (u : Dynamics.WeightedSkewProd X Y θ) :
    (isometryEquivWeightedSkewProd X Y θ).symm u =
      .ofProd (Bool.rec u.toProd.1 u.toProd.2) := by rfl

end TwoFactorBridges

end WeightedAnisotropicProd

end PaperLib.Metric

end
