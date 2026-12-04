module

public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.L2
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphon Summary Functionals, Kernel Clipping, and Linear Synthesis Geometry

This module develops three reusable components on top of `TauCeti.DenseGraphLimits.Graphon` and
`TauCeti.DenseGraphLimits.SymmKernel` over an arbitrary probability space `(Ω, μ)`:

1. **Symmetric-kernel clipping to `[0, 1]`** (`SymmKernel.clipToGraphon`): pointwise clamping
   `x, y ↦ max 0 (min 1 (K x y))` projects any bounded symmetric kernel onto a genuine graphon,
   acts as the identity on graphons, and is pointwise and `L²`-nonexpansive toward every graphon.
2. **Summary functionals on graphons** (`Graphon.edgeDensity`, `Graphon.triangleDensity`,
   `Graphon.wedgeDensity`, `Graphon.clusteringCoeff`): canonical definitions for edge density
   `t(K₂, W)`, triangle density `t(K₃, W)`, two-star (wedge) density `∫ W.degree(x)² dμ(x)`, and
   global clustering coefficient `t(K₃, W) / s(W)` (totalized to `0` when `s(W) ≤ 0`), together
   with `[0, 1]` bounds, constant-graphon evaluations, and the structural bound
   `W.triangleDensity ≤ W.wedgeDensity`.
3. **Finite-agent linear synthesis and `L²` Gram geometry** (`DenseGraphLimits.featureKernel`,
   `DenseGraphLimits.linearSynthesis`, `DenseGraphLimits.gramMatrix`,
   `DenseGraphLimits.crossMoment`, `DenseGraphLimits.l2Risk`):
   augmented feature families `(1, w₀, …, w_{J-1})`, linear kernel syntheses
   `∑ i, β i • Φ i`, symmetric positive-semidefinite Gram matrices, cross-moment vectors, and the
   exact quadratic expansion of the squared `L²` synthesis risk.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.clipToGraphon`,
  `TauCeti.DenseGraphLimits.SymmKernel.clipToGraphon_toSymmKernel`,
  `TauCeti.DenseGraphLimits.SymmKernel.abs_clipToGraphon_sub_le`,
  `TauCeti.DenseGraphLimits.SymmKernel.l2sq_clipToGraphon_sub_le`: pointwise `[0, 1]` clipping of
  symmetric kernels and its pointwise and `L²` contraction bounds.
- `TauCeti.DenseGraphLimits.Graphon.edgeDensity`,
  `TauCeti.DenseGraphLimits.Graphon.triangleDensity`,
  `TauCeti.DenseGraphLimits.Graphon.wedgeDensity`,
  `TauCeti.DenseGraphLimits.Graphon.triangleDensity_le_wedgeDensity`,
  `TauCeti.DenseGraphLimits.Graphon.clusteringCoeff`: summary functionals and elementary bounds.
- `DenseGraphLimits.featureKernel`,
  `DenseGraphLimits.linearSynthesis`,
  `DenseGraphLimits.gramMatrix`,
  `DenseGraphLimits.gramMatrix_posSemidef`,
  `DenseGraphLimits.crossMoment`,
  `DenseGraphLimits.l2Risk`,
  `DenseGraphLimits.l2Risk_eq_quadratic`: finite-agent linear synthesis and quadratic `L²` risk
  geometry.
- `TauCeti.DenseGraphLimits.Graphon.const_half_unitInterval_functionals`: non-degenerate concrete
  witness on the Lebesgue unit interval `(I, volume)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators unitInterval

namespace TauCeti.DenseGraphLimits.SymmKernel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pointwise `[0, 1]` clamping of a bounded symmetric kernel to a graphon. -/
def clipToGraphon (K : SymmKernel Ω μ) : Graphon Ω μ where
  toFun x y := max 0 (min 1 (K x y))
  symm' x y := by rw [K.symm]
  meas' := measurable_const.max (measurable_const.min K.measurable)
  bdd' := ⟨1, fun x y ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)⟩
  mem01' x y := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Unfolding identity for `SymmKernel.clipToGraphon`. -/
theorem clipToGraphon_def (K : SymmKernel Ω μ) :
    ⇑K.clipToGraphon = fun x y ↦ max 0 (min 1 (K x y)) := by
  rfl

/-- Pointwise evaluation of `SymmKernel.clipToGraphon`. -/
@[simp, grind =]
theorem clipToGraphon_apply (K : SymmKernel Ω μ) (x y : Ω) :
    K.clipToGraphon x y = max 0 (min 1 (K x y)) := by
  rfl

/-- Clipping the underlying symmetric kernel of a graphon returns the graphon unchanged. -/
@[simp]
theorem clipToGraphon_toSymmKernel (W : Graphon Ω μ) :
    W.toSymmKernel.clipToGraphon = W := by
  ext x y
  rw [clipToGraphon_apply, Graphon.coe_toSymmKernel, min_eq_right (W.le_one x y),
    max_eq_right (W.nonneg x y)]

/-- Pointwise clipping to `[0, 1]` is 1-Lipschitz toward any graphon value in `[0, 1]`. -/
theorem abs_clipToGraphon_sub_le (K : SymmKernel Ω μ) (W : Graphon Ω μ) (x y : Ω) :
    |K.clipToGraphon x y - W x y| ≤ |K x y - W x y| := by
  rw [clipToGraphon_apply]
  have h0 : 0 ≤ W x y := W.nonneg x y
  have h1 : W x y ≤ 1 := W.le_one x y
  by_cases hle : K x y ≤ 0
  · have hc : max 0 (min 1 (K x y)) = 0 := max_eq_left (le_trans (min_le_right _ _) hle)
    rw [hc, zero_sub, abs_neg, abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    linarith
  · push Not at hle
    by_cases hge : 1 ≤ K x y
    · have hc : max 0 (min 1 (K x y)) = 1 := by
        rw [min_eq_left hge, max_eq_right zero_le_one]
      rw [hc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hge
      have hc : max 0 (min 1 (K x y)) = K x y := by
        rw [min_eq_right hge.le, max_eq_right hle.le]
      rw [hc]

/-- Clipping a symmetric kernel to `[0, 1]` does not increase its squared `L²` distance to any
graphon. -/
theorem l2sq_clipToGraphon_sub_le (K : SymmKernel Ω μ) (W : Graphon Ω μ) :
    l2sq μ (K.clipToGraphon.toSymmKernel - W.toSymmKernel) ≤ l2sq μ (K - W.toSymmKernel) := by
  rw [l2sq_def, l2sq_def]
  refine MeasureTheory.integral_mono
    (SymmKernel.integrable_sq μ (K.clipToGraphon.toSymmKernel - W.toSymmKernel))
    (SymmKernel.integrable_sq μ (K - W.toSymmKernel)) fun p ↦ ?_
  change (K.clipToGraphon p.1 p.2 - W p.1 p.2) ^ 2 ≤ (K p.1 p.2 - W p.1 p.2) ^ 2
  exact sq_le_sq.mpr (abs_clipToGraphon_sub_le K W p.1 p.2)

end TauCeti.DenseGraphLimits.SymmKernel

namespace TauCeti.DenseGraphLimits.Graphon

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Summary functionals -/

/-- The edge density `t(K₂, W)` of a graphon `W`. -/
def edgeDensity (W : Graphon Ω μ) : ℝ :=
  homDensity (⊤ : SimpleGraph (Fin 2)) W

/-- Unfolding identity for `Graphon.edgeDensity`. -/
theorem edgeDensity_def (W : Graphon Ω μ) :
    W.edgeDensity = homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rfl

/-- Integral formula for the edge density over the product measure `μ ⊗ μ`. -/
theorem edgeDensity_eq_integral (W : Graphon Ω μ) :
    W.edgeDensity = ∫ p : Ω × Ω, W p.1 p.2 ∂(μ.prod μ) := by
  rw [edgeDensity_def]
  exact homDensity_top_fin_two W

/-- The edge density equals the mean degree of `W`. -/
theorem edgeDensity_eq_integral_degree (W : Graphon Ω μ) :
    W.edgeDensity = ∫ x, W.degree x ∂μ := by
  rw [edgeDensity_def]
  exact W.integral_degree.symm

/-- The edge density of a graphon is nonnegative. -/
theorem edgeDensity_nonneg (W : Graphon Ω μ) : 0 ≤ W.edgeDensity := by
  rw [edgeDensity_def]
  exact homDensity_nonneg (⊤ : SimpleGraph (Fin 2)) W

/-- The edge density of a graphon is at most `1`. -/
theorem edgeDensity_le_one (W : Graphon Ω μ) : W.edgeDensity ≤ 1 := by
  rw [edgeDensity_def]
  exact homDensity_le_one (⊤ : SimpleGraph (Fin 2)) W

/-- The edge density of a constant graphon `p` is `p`. -/
@[simp]
theorem edgeDensity_const (p : I) :
    (Graphon.const μ p).edgeDensity = (p : ℝ) := by
  rw [edgeDensity_eq_integral_degree]
  simp [Graphon.degree_const]

/-- The triangle density `t(K₃, W)` of a graphon `W`. -/
def triangleDensity (W : Graphon Ω μ) : ℝ :=
  homDensity (⊤ : SimpleGraph (Fin 3)) W

/-- Unfolding identity for `Graphon.triangleDensity`. -/
theorem triangleDensity_def (W : Graphon Ω μ) :
    W.triangleDensity = homDensity (⊤ : SimpleGraph (Fin 3)) W := by
  rfl

/-- Triple-integral formula for the triangle density over `μ ⊗ (μ ⊗ μ)`. -/
theorem triangleDensity_eq_integral (W : Graphon Ω μ) :
    W.triangleDensity =
      ∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2 ∂(μ.prod (μ.prod μ)) := by
  rw [triangleDensity_def]
  exact homDensity_top_fin_three W

/-- The triangle density of a graphon is nonnegative. -/
theorem triangleDensity_nonneg (W : Graphon Ω μ) : 0 ≤ W.triangleDensity := by
  rw [triangleDensity_def]
  exact homDensity_nonneg (⊤ : SimpleGraph (Fin 3)) W

/-- The triangle density of a graphon is at most `1`. -/
theorem triangleDensity_le_one (W : Graphon Ω μ) : W.triangleDensity ≤ 1 := by
  rw [triangleDensity_def]
  exact homDensity_le_one (⊤ : SimpleGraph (Fin 3)) W

/-- The triangle density of a constant graphon `p` is `p ^ 3`. -/
@[simp]
theorem triangleDensity_const (p : I) :
    (Graphon.const μ p).triangleDensity = (p : ℝ) ^ 3 := by
  rw [triangleDensity_def, homDensity_const]
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hcard]

/-- The wedge (two-star) density `∫ W.degree(x)² dμ(x)` of a graphon `W`. -/
def wedgeDensity (W : Graphon Ω μ) : ℝ :=
  ∫ x, W.degree x ^ 2 ∂μ

/-- Unfolding identity for `Graphon.wedgeDensity`. -/
theorem wedgeDensity_def (W : Graphon Ω μ) :
    W.wedgeDensity = ∫ x, W.degree x ^ 2 ∂μ := by
  rfl

/-- The wedge density coincides with the two-star homomorphism density `t(K_{1,2}, W)`. -/
theorem wedgeDensity_eq_homDensity_starGraph_two (W : Graphon Ω μ) :
    W.wedgeDensity = homDensity (SimpleGraph.starGraph (0 : Fin 3)) W := by
  rw [wedgeDensity_def]
  exact (homDensity_starGraph_two W).symm

/-- The wedge density of a graphon is nonnegative. -/
theorem wedgeDensity_nonneg (W : Graphon Ω μ) : 0 ≤ W.wedgeDensity := by
  rw [wedgeDensity_def]
  exact MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (W.degree x)

/-- The wedge density of a graphon is at most `1`. -/
theorem wedgeDensity_le_one (W : Graphon Ω μ) : W.wedgeDensity ≤ 1 := by
  rw [wedgeDensity_eq_homDensity_starGraph_two]
  exact homDensity_le_one (SimpleGraph.starGraph (0 : Fin 3)) W

/-- The wedge density of a constant graphon `p` is `p ^ 2`. -/
@[simp]
theorem wedgeDensity_const (p : I) :
    (Graphon.const μ p).wedgeDensity = (p : ℝ) ^ 2 := by
  rw [wedgeDensity_def]
  simp [Graphon.degree_const]

private theorem integrable_wedge_integrand (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 * W p.1 p.2.2) (μ.prod (μ.prod μ)) := by
  have hm1 : Measurable fun p : Ω × Ω × Ω ↦ W p.1 p.2.1 :=
    W.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm2 : Measurable fun p : Ω × Ω × Ω ↦ W p.1 p.2.2 :=
    W.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W.nonneg _ _) (W.nonneg _ _))]
  calc
    W p.1 p.2.1 * W p.1 p.2.2 ≤ 1 * 1 :=
      mul_le_mul (W.le_one _ _) (W.le_one _ _) (W.nonneg _ _) zero_le_one
    _ = 1 := one_mul 1

private theorem integrable_wedge_slice (W : Graphon Ω μ) (x : Ω) :
    Integrable (fun q : Ω × Ω ↦ W x q.1 * W x q.2) (μ.prod μ) := by
  have hm1 : Measurable fun q : Ω × Ω ↦ W x q.1 :=
    W.measurable.comp (measurable_const.prodMk measurable_fst)
  have hm2 : Measurable fun q : Ω × Ω ↦ W x q.2 :=
    W.measurable.comp (measurable_const.prodMk measurable_snd)
  refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W.nonneg _ _) (W.nonneg _ _))]
  calc
    W x q.1 * W x q.2 ≤ 1 * 1 :=
      mul_le_mul (W.le_one _ _) (W.le_one _ _) (W.nonneg _ _) zero_le_one
    _ = 1 := one_mul 1

/-- The triangle density never exceeds the wedge density: `t(K₃, W) ≤ s(W)`. -/
theorem triangleDensity_le_wedgeDensity (W : Graphon Ω μ) :
    W.triangleDensity ≤ W.wedgeDensity := by
  rw [triangleDensity_eq_integral, wedgeDensity_def]
  have hmono :
      ∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2 ∂(μ.prod (μ.prod μ)) ≤
      ∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 ∂(μ.prod (μ.prod μ)) := by
    refine MeasureTheory.integral_mono (integrable_triangle_integrand W)
      (integrable_wedge_integrand W) fun p ↦ ?_
    have hnn : 0 ≤ W p.1 p.2.1 * W p.1 p.2.2 := mul_nonneg (W.nonneg _ _) (W.nonneg _ _)
    calc
      W p.1 p.2.1 * W p.1 p.2.2 * W p.2.1 p.2.2
          ≤ W p.1 p.2.1 * W p.1 p.2.2 * 1 := mul_le_mul_of_nonneg_left (W.le_one _ _) hnn
      _ = W p.1 p.2.1 * W p.1 p.2.2 := mul_one _
  have hwedge :
      ∫ p : Ω × Ω × Ω, W p.1 p.2.1 * W p.1 p.2.2 ∂(μ.prod (μ.prod μ)) =
      ∫ x, W.degree x ^ 2 ∂μ := by
    rw [MeasureTheory.integral_prod _ (integrable_wedge_integrand W)]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_prod _ (integrable_wedge_slice W x)]
    simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
      ← Graphon.degree_def, sq]
  exact hwedge ▸ hmono

/-- The global clustering coefficient `t(K₃, W) / s(W)` of a graphon `W`, set to `0` when the
wedge density is nonpositive. -/
def clusteringCoeff (W : Graphon Ω μ) : ℝ :=
  if 0 < W.wedgeDensity then W.triangleDensity / W.wedgeDensity else 0

/-- Unfolding identity for `Graphon.clusteringCoeff`. -/
theorem clusteringCoeff_def (W : Graphon Ω μ) :
    W.clusteringCoeff =
      if 0 < W.wedgeDensity then W.triangleDensity / W.wedgeDensity else 0 := by
  rfl

/-- Evaluation of `Graphon.clusteringCoeff` when the wedge density is strictly positive. -/
theorem clusteringCoeff_of_pos {W : Graphon Ω μ} (h : 0 < W.wedgeDensity) :
    W.clusteringCoeff = W.triangleDensity / W.wedgeDensity := by
  rw [clusteringCoeff_def]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Evaluation of `Graphon.clusteringCoeff` when the wedge density is nonpositive. -/
theorem clusteringCoeff_of_nonpos {W : Graphon Ω μ} (h : W.wedgeDensity ≤ 0) :
    W.clusteringCoeff = 0 := by
  rw [clusteringCoeff_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)

/-- The global clustering coefficient of a graphon is nonnegative. -/
theorem clusteringCoeff_nonneg (W : Graphon Ω μ) : 0 ≤ W.clusteringCoeff := by
  rw [clusteringCoeff_def]
  split_ifs with h
  · exact div_nonneg (triangleDensity_nonneg W) h.le
  · exact le_rfl

/-- The global clustering coefficient of a graphon is at most `1`. -/
theorem clusteringCoeff_le_one (W : Graphon Ω μ) : W.clusteringCoeff ≤ 1 := by
  rw [clusteringCoeff_def]
  split_ifs with h
  · exact (div_le_one h).mpr (triangleDensity_le_wedgeDensity W)
  · exact zero_le_one

/-- For a strictly positive constant graphon `p`, the global clustering coefficient equals `p`. -/
theorem clusteringCoeff_const {p : I} (hp : 0 < (p : ℝ)) :
    (Graphon.const μ p).clusteringCoeff = (p : ℝ) := by
  have hw : 0 < (Graphon.const μ p).wedgeDensity := by
    rw [wedgeDensity_const]
    exact pow_pos hp 2
  rw [clusteringCoeff_of_pos hw, triangleDensity_const, wedgeDensity_const]
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  field_simp [hp0]

/-! ### Concrete non-degenerate witness on the unit interval -/

/-- On the Lebesgue unit interval `(I, volume)`, the constant graphon `1 / 2` has edge density
`1 / 2`, wedge density `1 / 4`, triangle density `1 / 8`, and clustering coefficient `1 / 2`. -/
theorem const_half_unitInterval_functionals :
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).edgeDensity = 1 / 2 ∧
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).wedgeDensity = 1 / 4 ∧
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).triangleDensity =
      1 / 8 ∧
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).clusteringCoeff =
      1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edgeDensity_const]
  · rw [wedgeDensity_const]
    norm_num
  · rw [triangleDensity_const]
    norm_num
  · rw [clusteringCoeff_const (by norm_num : (0 : ℝ) < 1 / 2)]

end TauCeti.DenseGraphLimits.Graphon

/-! ### Finite-agent linear synthesis, Gram matrix, and `L²` risk geometry -/

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The augmented family of `J + 1` symmetric feature kernels `(1, w₀, …, w_{J-1})` associated to
a finite family of graphons `w : Fin J → Graphon Ω μ`. -/
def featureKernel {J : ℕ} (w : Fin J → Graphon Ω μ) : Fin (J + 1) → SymmKernel Ω μ :=
  Fin.cons (Graphon.const μ 1).toSymmKernel (fun j ↦ (w j).toSymmKernel)

/-- Unfolding identity for `DenseGraphLimits.featureKernel`. -/
theorem featureKernel_def {J : ℕ} (w : Fin J → Graphon Ω μ) :
    featureKernel w = Fin.cons (Graphon.const μ 1).toSymmKernel (fun j ↦ (w j).toSymmKernel) := by
  rfl

/-- The zeroth feature kernel is the constant-one symmetric kernel. -/
@[simp, grind =]
theorem featureKernel_zero {J : ℕ} (w : Fin J → Graphon Ω μ) :
    featureKernel w 0 = (Graphon.const μ 1).toSymmKernel := by
  rfl

/-- The `j.succ`-th feature kernel is the underlying symmetric kernel of `w j`. -/
@[simp, grind =]
theorem featureKernel_succ {J : ℕ} (w : Fin J → Graphon Ω μ) (j : Fin J) :
    featureKernel w j.succ = (w j).toSymmKernel := by
  rfl

/-- The affine linear synthesis `β₀ · 1 + ∑ j, β_{j+1} · w j` of a finite graphon family as a
symmetric kernel. -/
def linearSynthesis {J : ℕ} (w : Fin J → Graphon Ω μ) (β : Fin (J + 1) → ℝ) :
    SymmKernel Ω μ :=
  ∑ i : Fin (J + 1), β i • featureKernel w i

/-- Unfolding identity for `DenseGraphLimits.linearSynthesis`. -/
theorem linearSynthesis_def {J : ℕ} (w : Fin J → Graphon Ω μ) (β : Fin (J + 1) → ℝ) :
    linearSynthesis w β = ∑ i : Fin (J + 1), β i • featureKernel w i := by
  rfl

omit [IsProbabilityMeasure μ] in
private theorem sum_symmKernel_apply {ι : Type*} (s : Finset ι) (f : ι → SymmKernel Ω μ)
    (x y : Ω) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, SymmKernel.coe_zero]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SymmKernel.coe_add]
    exact congrArg (f a x y + ·) ih

/-- Pointwise evaluation of `DenseGraphLimits.linearSynthesis`. -/
@[simp, grind =]
theorem linearSynthesis_apply {J : ℕ} (w : Fin J → Graphon Ω μ) (β : Fin (J + 1) → ℝ)
    (x y : Ω) :
    linearSynthesis w β x y = β 0 + ∑ j : Fin J, β j.succ * w j x y := by
  rw [linearSynthesis_def, sum_symmKernel_apply, Fin.sum_univ_succ]
  simp [SymmKernel.coe_smul, Graphon.coe_toSymmKernel, Graphon.const_apply]

/-- Linear synthesis with zero coefficients vanishes identically. -/
@[simp]
theorem linearSynthesis_zero {J : ℕ} (w : Fin J → Graphon Ω μ) :
    linearSynthesis w 0 = 0 := by
  rw [linearSynthesis_def]
  simp

/-- Linear synthesis is additive in the coefficient vector. -/
theorem linearSynthesis_add {J : ℕ} (w : Fin J → Graphon Ω μ) (β γ : Fin (J + 1) → ℝ) :
    linearSynthesis w (β + γ) = linearSynthesis w β + linearSynthesis w γ := by
  rw [linearSynthesis_def, linearSynthesis_def, linearSynthesis_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, add_smul]

/-- Linear synthesis is homogeneous in the coefficient vector. -/
theorem linearSynthesis_smul {J : ℕ} (w : Fin J → Graphon Ω μ) (c : ℝ)
    (β : Fin (J + 1) → ℝ) :
    linearSynthesis w (c • β) = c • linearSynthesis w β := by
  rw [linearSynthesis_def, linearSynthesis_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem l2inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → SymmKernel Ω μ)
    (L : SymmKernel Ω μ) :
    l2inner μ (∑ i ∈ s, f i) L = ∑ i ∈ s, l2inner μ (f i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2inner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, l2inner_add_left, ih]

private theorem l2inner_sum_right {ι : Type*} (s : Finset ι) (K : SymmKernel Ω μ)
    (f : ι → SymmKernel Ω μ) :
    l2inner μ K (∑ i ∈ s, f i) = ∑ i ∈ s, l2inner μ K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2inner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, l2inner_add_right, ih]

/-- The `(J + 1) × (J + 1)` real Gram matrix of the augmented feature kernels `(1, w₀, …, w_{J-1})`
under the `L²(μ ⊗ μ)` inner product. -/
def gramMatrix {J : ℕ} (w : Fin J → Graphon Ω μ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun i j ↦ l2inner μ (featureKernel w i) (featureKernel w j)

/-- Unfolding identity for `DenseGraphLimits.gramMatrix`. -/
theorem gramMatrix_def {J : ℕ} (w : Fin J → Graphon Ω μ) :
    gramMatrix w = Matrix.of fun i j ↦ l2inner μ (featureKernel w i) (featureKernel w j) := by
  rfl

/-- Entrywise evaluation of `DenseGraphLimits.gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {J : ℕ} (w : Fin J → Graphon Ω μ) (i j : Fin (J + 1)) :
    gramMatrix w i j = l2inner μ (featureKernel w i) (featureKernel w j) := by
  rfl

/-- The feature Gram matrix is symmetric (Hermitian over `ℝ`). -/
theorem gramMatrix_isHermitian {J : ℕ} (w : Fin J → Graphon Ω μ) :
    (gramMatrix w).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply, gramMatrix_apply, l2inner_comm]

/-- The quadratic form of `DenseGraphLimits.gramMatrix` equals the squared `L²` seminorm of the
linear synthesis. -/
theorem dotProduct_mulVec_gramMatrix {J : ℕ} (w : Fin J → Graphon Ω μ)
    (β : Fin (J + 1) → ℝ) :
    dotProduct β ((gramMatrix w).mulVec β) = l2sq μ (linearSynthesis w β) := by
  rw [l2sq_eq_l2inner_self, linearSynthesis_def, l2inner_sum_left]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2inner_smul_left, l2inner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [l2inner_smul_right]
  ring

/-- The feature Gram matrix is positive semidefinite. -/
theorem gramMatrix_posSemidef {J : ℕ} (w : Fin J → Graphon Ω μ) :
    (gramMatrix w).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨gramMatrix_isHermitian w, fun β ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_gramMatrix]
  exact l2sq_nonneg μ (linearSynthesis w β)

/-- The cross-moment vector between a target graphon `wStar` and the augmented feature kernels
`(1, w₀, …, w_{J-1})`. -/
def crossMoment {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ) :
    Fin (J + 1) → ℝ :=
  fun i ↦ l2inner μ wStar.toSymmKernel (featureKernel w i)

/-- Unfolding identity for `DenseGraphLimits.crossMoment`. -/
theorem crossMoment_def {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ) :
    crossMoment wStar w = fun i ↦ l2inner μ wStar.toSymmKernel (featureKernel w i) := by
  rfl

/-- Coordinatewise evaluation of `DenseGraphLimits.crossMoment`. -/
@[simp, grind =]
theorem crossMoment_apply {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ)
    (i : Fin (J + 1)) :
    crossMoment wStar w i = l2inner μ wStar.toSymmKernel (featureKernel w i) := by
  rfl

/-- The inner product of a coefficient vector with `DenseGraphLimits.crossMoment` equals the `L²`
pairing between the target graphon and the linear synthesis. -/
theorem dotProduct_crossMoment {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ)
    (β : Fin (J + 1) → ℝ) :
    dotProduct β (crossMoment wStar w) =
      l2inner μ wStar.toSymmKernel (linearSynthesis w β) := by
  rw [linearSynthesis_def, l2inner_sum_right]
  simp only [dotProduct, crossMoment_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2inner_smul_right]

/-- The squared `L²(μ ⊗ μ)` approximation risk between a target graphon `wStar` and the linear
synthesis `linearSynthesis w β`. -/
def l2Risk {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ)
    (β : Fin (J + 1) → ℝ) : ℝ :=
  l2sq μ (wStar.toSymmKernel - linearSynthesis w β)

/-- Unfolding identity for `DenseGraphLimits.l2Risk`. -/
theorem l2Risk_def {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ)
    (β : Fin (J + 1) → ℝ) :
    l2Risk wStar w β = l2sq μ (wStar.toSymmKernel - linearSynthesis w β) := by
  rfl

/-- The squared `L²` synthesis risk is nonnegative. -/
theorem l2Risk_nonneg {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ)
    (β : Fin (J + 1) → ℝ) :
    0 ≤ l2Risk wStar w β :=
  l2sq_nonneg μ _

/-- Exact quadratic expansion of the squared `L²` synthesis risk in terms of the Gram matrix and
cross-moment vector. -/
theorem l2Risk_eq_quadratic {J : ℕ} (wStar : Graphon Ω μ) (w : Fin J → Graphon Ω μ)
    (β : Fin (J + 1) → ℝ) :
    l2Risk wStar w β =
      l2sq μ wStar.toSymmKernel - 2 * dotProduct β (crossMoment wStar w) +
        dotProduct β ((gramMatrix w).mulVec β) := by
  rw [l2Risk_def, l2sq_sub, dotProduct_crossMoment, dotProduct_mulVec_gramMatrix]

end DenseGraphLimits
