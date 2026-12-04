/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pseudo-Isometric Embeddings, Pseudo-Isometries, and the Pseudo-Isometric Preorder

Pseudo-isometries, introduced by Mostow (*Strong Rigidity of Locally Symmetric Spaces*, 1973, §9)
and developed by Thurston (*Three-Dimensional Geometry and Topology*, vol. 1, 1997, §5.9), lie
strictly between bi-Lipschitz maps and quasi-isometries. A $(K, C)$-pseudo-isometric embedding
$f : X \to Y$ between pseudometric spaces combines a coarse lower distance bound
$K^{-1}\,\mathrm{dist}(x_0, x_1) - C \le \mathrm{dist}(f(x_0), f(x_1))$ with a pure multiplicative
$K$-Lipschitz upper bound $\mathrm{dist}(f(x_0), f(x_1)) \le K\,\mathrm{dist}(x_0, x_1)$ carrying
zero additive error.

Because the upper bound has no additive slack, every pseudo-isometric embedding is Lipschitz,
uniformly continuous, and continuous, whereas coarse quasi-inverses of a $(K, C)$-pseudo-isometry
need not be continuous or Lipschitz. Consequently, `PaperLib.Metric.IsPseudoIsometricTo` is a
reflexive and transitive preorder on pseudometric spaces that is strictly asymmetric: $\mathbb{Z}$
is pseudo-isometric to $\mathbb{R}$, whereas connectedness of $\mathbb{R}$ and uniform separation
of $\mathbb{Z}$ obstruct any pseudo-isometric embedding $\mathbb{R} \to \mathbb{Z}$. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Metric.IsPseudoIsometricEmbedding`: predicate asserting $1 \le K$, $0 \le C$, and
  $K^{-1}\,\mathrm{dist}(x_0, x_1) - C \le \mathrm{dist}(f(x_0), f(x_1)) \le
  K\,\mathrm{dist}(x_0, x_1)$ for all $x_0, x_1 \in X$.
* `PaperLib.Metric.IsPseudoIsometry`: $(K, C)$-pseudo-isometric embedding whose range is
  $C$-quasi-dense in $Y$ (`∀ y : Y, ∃ x : X, dist (f x) y ≤ C`).
* `PaperLib.Metric.IsPseudoIsometricTo`: directed preorder relation asserting the existence of a
  $(K, C)$-pseudo-isometry $f : X \to Y$.
* `PaperLib.Metric.unitIntervalCollapse`: piecewise linear map $\mathbb{R} \to \mathbb{R}$
  collapsing $[0, 1]$ to $0$.

## Main results

* `PaperLib.Metric.IsPseudoIsometricEmbedding.lipschitzWith`,
  `PaperLib.Metric.IsPseudoIsometricEmbedding.uniformContinuous`,
  `PaperLib.Metric.IsPseudoIsometricEmbedding.continuous`,
  `PaperLib.Metric.IsPseudoIsometricEmbedding.isQuasiIsometricEmbedding`,
  `PaperLib.Metric.IsPseudoIsometry.isQuasiIsometry`,
  `PaperLib.Metric.IsPseudoIsometry.isCover_range`,
  `PaperLib.Metric.isPseudoIsometricEmbedding_iff_lipschitzWith`: regularity, quasi-isometry,
  cover, and Lipschitz characterizations.
* `PaperLib.BiLipschitzWith.isPseudoIsometricEmbedding`,
  `PaperLib.Isometry.isPseudoIsometricEmbedding`,
  `PaperLib.Isometry.isPseudoIsometry_of_surjective`, `PaperLib.IsometryEquiv.isPseudoIsometry`,
  `PaperLib.IsometryEquiv.isPseudoIsometricTo`,
  `PaperLib.Metric.isPseudoIsometricEmbedding_zero_iff_biLipschitzWith`: bridges with bi-Lipschitz
  maps and isometries.
* `PaperLib.Metric.IsPseudoIsometricEmbedding.mono`, `PaperLib.Metric.IsPseudoIsometry.mono`,
  `PaperLib.Metric.IsPseudoIsometricEmbedding.id`, `PaperLib.Metric.IsPseudoIsometry.id`,
  `PaperLib.Metric.IsPseudoIsometricEmbedding.comp`, `PaperLib.Metric.IsPseudoIsometry.comp`,
  `PaperLib.Metric.IsPseudoIsometricTo.refl`, `PaperLib.Metric.IsPseudoIsometricTo.trans`:
  monotonicity, subspace restriction, image corestriction, composition calculus, and preorder
  structure.
* `PaperLib.Metric.IsPseudoIsometricEmbedding.boundedSpace`,
  `PaperLib.Metric.IsPseudoIsometry.boundedSpace_iff`,
  `PaperLib.Metric.IsPseudoIsometricTo.boundedSpace_iff`,
  `PaperLib.Metric.IsPseudoIsometricEmbedding.isGromovHyperbolic_of_isGeodesicSpace`,
  `PaperLib.Metric.IsPseudoIsometry.isGromovHyperbolic_iff_of_isGeodesicSpace`,
  `PaperLib.Metric.IsPseudoIsometricTo.isGromovHyperbolic_iff_of_isGeodesicSpace`: boundedness
  and Gromov hyperbolicity invariance.
* `PaperLib.Metric.IsQuasiIsometricEmbedding.isPseudoIsometricEmbedding_of_forall_ne_dist_ge`,
  `PaperLib.Metric.IsQuasiIsometry.isPseudoIsometry_of_forall_ne_dist_ge`,
  `PaperLib.Metric.isPseudoIsometry_intCast_real`, `PaperLib.Metric.isPseudoIsometricTo_int_real`,
  `PaperLib.Metric.not_isPseudoIsometricTo_real_int`: separated-domain upgrade,
  connected-to-separated obstruction, and strict asymmetry between $\mathbb{Z}$ and $\mathbb{R}$.
* `PaperLib.Metric.isPseudoIsometry_unitIntervalCollapse`,
  `PaperLib.Metric.not_biLipschitzWith_unitIntervalCollapse`,
  `PaperLib.Metric.isQuasiIsometry_intFloor_real`,
  `PaperLib.Metric.not_isPseudoIsometricEmbedding_intFloor_real`,
  `PaperLib.Metric.continuous_add_sin_sq_real`, `PaperLib.Metric.isQuasiIsometry_add_sin_sq_real`,
  `PaperLib.Metric.not_isPseudoIsometricEmbedding_add_sin_sq_real`: concrete witnesses separating
  bi-Lipschitz maps, pseudo-isometries, continuous rough isometries, and discontinuous
  quasi-isometries on $\mathbb{R}$.

## References

* G. D. Mostow, *Strong Rigidity of Locally Symmetric Spaces*, Annals of Mathematics Studies
  **78**, Princeton University Press, 1973, §9.
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton Mathematical Series
  **35**, Princeton University Press, 1997, §5.9.

## Tags

metric space, pseudo-isometry, pseudo-isometric embedding, quasi-isometry, bi-Lipschitz,
Gromov hyperbolic
-/

public section

open Function Set
open scoped NNReal Real Topology

namespace PaperLib

namespace Metric

open _root_.Metric

/-! ### Definitions and Basic Projection API -/

section Definitions

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map $f : X \to Y$ between pseudometric spaces is a $(K, C)$-pseudo-isometric embedding
($K, C \in \mathbb{R}$) if $1 \le K$, $0 \le C$, and
$K^{-1}\,\mathrm{dist}(x_0, x_1) - C \le \mathrm{dist}(f(x_0), f(x_1)) \le
K\,\mathrm{dist}(x_0, x_1)$ for all $x_0, x_1 \in X$. -/
@[expose]
def IsPseudoIsometricEmbedding (K C : ℝ) (f : X → Y) : Prop :=
  1 ≤ K ∧ 0 ≤ C ∧
    ∀ x₀ x₁ : X, K⁻¹ * dist x₀ x₁ - C ≤ dist (f x₀) (f x₁) ∧
      dist (f x₀) (f x₁) ≤ K * dist x₀ x₁

/-- A map $f : X \to Y$ between pseudometric spaces is a $(K, C)$-pseudo-isometry
($K, C \in \mathbb{R}$) if it is a $(K, C)$-pseudo-isometric embedding whose image is
$C$-coarsely surjective (`∀ y : Y, ∃ x : X, dist (f x) y ≤ C`). -/
@[expose]
def IsPseudoIsometry (K C : ℝ) (f : X → Y) : Prop :=
  IsPseudoIsometricEmbedding K C f ∧ ∀ y : Y, ∃ x : X, dist (f x) y ≤ C

variable (X Y) in
/-- A pseudometric space $X$ is pseudo-isometric to a pseudometric space $Y$ if there exist
$K, C \in \mathbb{R}$ and a $(K, C)$-pseudo-isometry $f : X \to Y$. This relation is a directed
preorder rather than a symmetric equivalence relation. -/
@[expose]
def IsPseudoIsometricTo : Prop :=
  ∃ (K C : ℝ) (f : X → Y), IsPseudoIsometry K C f

section BasicAPI

variable {K C : ℝ} {f : X → Y}

/-- Definitional unfolding of `PaperLib.Metric.IsPseudoIsometricEmbedding`. -/
theorem isPseudoIsometricEmbedding_def :
    IsPseudoIsometricEmbedding K C f =
      (1 ≤ K ∧ 0 ≤ C ∧
        ∀ x₀ x₁ : X, K⁻¹ * dist x₀ x₁ - C ≤ dist (f x₀) (f x₁) ∧
          dist (f x₀) (f x₁) ≤ K * dist x₀ x₁) := rfl

/-- Logical characterization of `PaperLib.Metric.IsPseudoIsometricEmbedding`. -/
theorem isPseudoIsometricEmbedding_iff :
    IsPseudoIsometricEmbedding K C f ↔
      1 ≤ K ∧ 0 ≤ C ∧
        ∀ x₀ x₁ : X, K⁻¹ * dist x₀ x₁ - C ≤ dist (f x₀) (f x₁) ∧
          dist (f x₀) (f x₁) ≤ K * dist x₀ x₁ := Iff.rfl

/-- Definitional unfolding of `PaperLib.Metric.IsPseudoIsometry`. -/
theorem isPseudoIsometry_def :
    IsPseudoIsometry K C f =
      (IsPseudoIsometricEmbedding K C f ∧ ∀ y : Y, ∃ x : X, dist (f x) y ≤ C) := rfl

/-- Logical characterization of `PaperLib.Metric.IsPseudoIsometry`. -/
theorem isPseudoIsometry_iff :
    IsPseudoIsometry K C f ↔
      IsPseudoIsometricEmbedding K C f ∧ ∀ y : Y, ∃ x : X, dist (f x) y ≤ C := Iff.rfl

variable (X Y) in
/-- Definitional unfolding of `PaperLib.Metric.IsPseudoIsometricTo`. -/
theorem isPseudoIsometricTo_def :
    IsPseudoIsometricTo X Y = ∃ (K C : ℝ) (f : X → Y), IsPseudoIsometry K C f := rfl

/-- Logical characterization of `PaperLib.Metric.IsPseudoIsometricTo`. -/
theorem isPseudoIsometricTo_iff :
    IsPseudoIsometricTo X Y ↔ ∃ (K C : ℝ) (f : X → Y), IsPseudoIsometry K C f := Iff.rfl

/-- Multiplicative constant lower bound $1 \le K$ of a $(K, C)$-pseudo-isometric embedding. -/
theorem IsPseudoIsometricEmbedding.one_le (hf : IsPseudoIsometricEmbedding K C f) : 1 ≤ K := hf.1

/-- Strict positivity $0 < K$ of the multiplicative constant of a $(K, C)$-pseudo-isometric
embedding. -/
theorem IsPseudoIsometricEmbedding.pos (hf : IsPseudoIsometricEmbedding K C f) : 0 < K :=
  zero_lt_one.trans_le hf.1

/-- Nonnegativity $0 \le C$ of the additive constant of a $(K, C)$-pseudo-isometric embedding. -/
theorem IsPseudoIsometricEmbedding.nonneg (hf : IsPseudoIsometricEmbedding K C f) : 0 ≤ C := hf.2.1

/-- Pointwise lower distance bound of a $(K, C)$-pseudo-isometric embedding. -/
theorem IsPseudoIsometricEmbedding.le_dist (hf : IsPseudoIsometricEmbedding K C f) (x₀ x₁ : X) :
    K⁻¹ * dist x₀ x₁ - C ≤ dist (f x₀) (f x₁) := (hf.2.2 x₀ x₁).1

/-- Pointwise pure-multiplicative upper distance bound of a $(K, C)$-pseudo-isometric embedding. -/
theorem IsPseudoIsometricEmbedding.dist_le (hf : IsPseudoIsometricEmbedding K C f) (x₀ x₁ : X) :
    dist (f x₀) (f x₁) ≤ K * dist x₀ x₁ := (hf.2.2 x₀ x₁).2

/-- Rearranged lower bound $\mathrm{dist}(x_0, x_1) \le K\,\mathrm{dist}(f(x_0), f(x_1)) + K C$ for
a $(K, C)$-pseudo-isometric embedding. -/
theorem IsPseudoIsometricEmbedding.dist_le_mul_add (hf : IsPseudoIsometricEmbedding K C f)
    (x₀ x₁ : X) : dist x₀ x₁ ≤ K * dist (f x₀) (f x₁) + K * C := by
  have hKpos : 0 < K := hf.pos
  have hmul : K * (K⁻¹ * dist x₀ x₁) ≤ K * (dist (f x₀) (f x₁) + C) :=
    mul_le_mul_of_nonneg_left (by linarith [hf.le_dist x₀ x₁]) hKpos.le
  rw [mul_inv_cancel_left₀ hKpos.ne'] at hmul; linarith

/-- Bounded fiber diameter of a $(K, C)$-pseudo-isometric embedding: if $f(x_0) = f(x_1)$, then
$\mathrm{dist}(x_0, x_1) \le K C$. -/
theorem IsPseudoIsometricEmbedding.dist_le_of_apply_eq (hf : IsPseudoIsometricEmbedding K C f)
    {x₀ x₁ : X} (heq : f x₀ = f x₁) : dist x₀ x₁ ≤ K * C := by
  simpa only [heq, dist_self, mul_zero, zero_add] using hf.dist_le_mul_add x₀ x₁

/-- Extracts the underlying $(K, C)$-pseudo-isometric embedding from a $(K, C)$-pseudo-isometry. -/
theorem IsPseudoIsometry.isPseudoIsometricEmbedding (hf : IsPseudoIsometry K C f) :
    IsPseudoIsometricEmbedding K C f := hf.1

/-- Pointwise $C$-coarse surjectivity witness for a $(K, C)$-pseudo-isometry. -/
theorem IsPseudoIsometry.exists_dist_le (hf : IsPseudoIsometry K C f) (y : Y) :
    ∃ x : X, dist (f x) y ≤ C := hf.2 y

/-- Every $(K, C)$-pseudo-isometry $f : X \to Y$ witnesses
`PaperLib.Metric.IsPseudoIsometricTo X Y`. -/
theorem IsPseudoIsometry.isPseudoIsometricTo (hf : IsPseudoIsometry K C f) :
    IsPseudoIsometricTo X Y := ⟨K, C, f, hf⟩

end BasicAPI

end Definitions

/-! ### Regularity, Lipschitz Characterization, and Bridges to Bi-Lipschitz and Quasi-Isometries -/

section Bridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {K C : ℝ} {f : X → Y}

/-- Every $(K, C)$-pseudo-isometric embedding is $K$-Lipschitz (`LipschitzWith K.toNNReal f`). -/
theorem IsPseudoIsometricEmbedding.lipschitzWith (hf : IsPseudoIsometricEmbedding K C f) :
    LipschitzWith K.toNNReal f :=
  lipschitzWith_iff_dist_le_mul.mpr fun x₀ x₁ ↦ by
    rw [Real.coe_toNNReal K hf.pos.le]; exact hf.dist_le x₀ x₁

/-- Every $(K, C)$-pseudo-isometric embedding between pseudometric spaces is uniformly
continuous. -/
theorem IsPseudoIsometricEmbedding.uniformContinuous (hf : IsPseudoIsometricEmbedding K C f) :
    UniformContinuous f := hf.lipschitzWith.uniformContinuous

/-- Every $(K, C)$-pseudo-isometric embedding between pseudometric spaces is continuous. -/
theorem IsPseudoIsometricEmbedding.continuous (hf : IsPseudoIsometricEmbedding K C f) :
    Continuous f := hf.lipschitzWith.continuous

/-- Every $(K, C)$-pseudo-isometric embedding is a $(K, C)$-quasi-isometric embedding. -/
theorem IsPseudoIsometricEmbedding.isQuasiIsometricEmbedding
    (hf : IsPseudoIsometricEmbedding K C f) : IsQuasiIsometricEmbedding K C f :=
  ⟨hf.one_le, hf.nonneg, fun x₀ x₁ ↦ ⟨hf.le_dist x₀ x₁, by linarith [hf.dist_le x₀ x₁, hf.nonneg]⟩⟩

/-- Every $(1, C)$-pseudo-isometric embedding is a $C$-rough isometric embedding. -/
theorem IsPseudoIsometricEmbedding.isRoughIsometricEmbedding
    (hf : IsPseudoIsometricEmbedding 1 C f) : IsRoughIsometricEmbedding C f :=
  hf.isQuasiIsometricEmbedding

/-- Every $(K, C)$-pseudo-isometry is $K$-Lipschitz. -/
theorem IsPseudoIsometry.lipschitzWith (hf : IsPseudoIsometry K C f) :
    LipschitzWith K.toNNReal f := hf.isPseudoIsometricEmbedding.lipschitzWith

/-- Every $(K, C)$-pseudo-isometry between pseudometric spaces is uniformly continuous. -/
theorem IsPseudoIsometry.uniformContinuous (hf : IsPseudoIsometry K C f) : UniformContinuous f :=
  hf.isPseudoIsometricEmbedding.uniformContinuous

/-- Every $(K, C)$-pseudo-isometry between pseudometric spaces is continuous. -/
theorem IsPseudoIsometry.continuous (hf : IsPseudoIsometry K C f) : Continuous f :=
  hf.isPseudoIsometricEmbedding.continuous

/-- Every $(K, C)$-pseudo-isometry is a $(K, C)$-quasi-isometry. -/
theorem IsPseudoIsometry.isQuasiIsometry (hf : IsPseudoIsometry K C f) : IsQuasiIsometry K C f :=
  ⟨hf.isPseudoIsometricEmbedding.isQuasiIsometricEmbedding, hf.exists_dist_le⟩

/-- Every $(K, C)$-pseudo-isometry $f : X \to Y$ witnesses `Metric.IsQuasiIsometric X Y`. -/
theorem IsPseudoIsometry.isQuasiIsometric (hf : IsPseudoIsometry K C f) : IsQuasiIsometric X Y :=
  hf.isQuasiIsometry.isQuasiIsometric

/-- Bridge to `Metric.IsCover`: the range of a $(K, C)$-pseudo-isometry $f : X \to Y$ is a closed
$C$-ball cover of `Set.univ`. -/
theorem IsPseudoIsometry.isCover_range (hf : IsPseudoIsometry K C f) :
    IsCover ⟨C, hf.isPseudoIsometricEmbedding.nonneg⟩ univ (range f) :=
  hf.isQuasiIsometry.isCover_range

/-- If $X$ is pseudo-isometric to $Y$, then $X$ and $Y$ are quasi-isometric. -/
theorem IsPseudoIsometricTo.isQuasiIsometric : IsPseudoIsometricTo X Y → IsQuasiIsometric X Y :=
  fun ⟨_, _, _, hf⟩ ↦ hf.isQuasiIsometric

/-- Equivalence characterizing `PaperLib.Metric.IsPseudoIsometricEmbedding` via $1 \le K$,
$0 \le C$, `LipschitzWith K.toNNReal f`, and the multiplicative-plus-additive lower estimate
$\mathrm{dist}(x_0, x_1) \le K\,\mathrm{dist}(f(x_0), f(x_1)) + K C$. -/
theorem isPseudoIsometricEmbedding_iff_lipschitzWith :
    IsPseudoIsometricEmbedding K C f ↔
      1 ≤ K ∧ 0 ≤ C ∧ LipschitzWith K.toNNReal f ∧
        ∀ x₀ x₁ : X, dist x₀ x₁ ≤ K * dist (f x₀) (f x₁) + K * C := by
  refine ⟨fun hf ↦ ⟨hf.one_le, hf.nonneg, hf.lipschitzWith, hf.dist_le_mul_add⟩, ?_⟩
  rintro ⟨hK, hC, hlip, hlo⟩
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨hK, hC, fun x₀ x₁ ↦ ⟨?_, ?_⟩⟩
  · have hmul : K⁻¹ * dist x₀ x₁ ≤ K⁻¹ * (K * dist (f x₀) (f x₁) + K * C) :=
      mul_le_mul_of_nonneg_left (hlo x₀ x₁) (inv_nonneg.mpr hKpos.le)
    rw [mul_add, inv_mul_cancel_left₀ hKpos.ne', inv_mul_cancel_left₀ hKpos.ne'] at hmul
    linarith
  · simpa only [Real.coe_toNNReal K hKpos.le] using lipschitzWith_iff_dist_le_mul.mp hlip x₀ x₁

end Bridges

end Metric

section BiLipschitzBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- Every $(K_1, K_2)$-bi-Lipschitz map between pseudometric spaces is unconditionally a
$(\max(1, \max(K_1, K_2)), 0)$-pseudo-isometric embedding (including when $K_1 = 0$ or $K_2 = 0$).
-/
theorem BiLipschitzWith.isPseudoIsometricEmbedding {K₁ K₂ : ℝ≥0}
    (hf : _root_.BiLipschitzWith K₁ K₂ f) :
    Metric.IsPseudoIsometricEmbedding (max 1 (max (K₁ : ℝ) (K₂ : ℝ))) 0 f := by
  have hdist := _root_.biLipschitzWith_iff_dist.mp hf
  let M : ℝ := max 1 (max (K₁ : ℝ) (K₂ : ℝ))
  have hM1 : 1 ≤ M := le_max_left _ _; have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hK₁M : (K₁ : ℝ) ≤ M := (le_max_left (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right _ _)
  have hK₂M : (K₂ : ℝ) ≤ M := (le_max_right (K₁ : ℝ) (K₂ : ℝ)).trans (le_max_right _ _)
  refine Metric.isPseudoIsometricEmbedding_iff_lipschitzWith.mpr ⟨hM1, le_rfl,
    lipschitzWith_iff_dist_le_mul.mpr fun x₀ x₁ ↦ ?_, fun x₀ x₁ ↦ ?_⟩
  · rw [Real.coe_toNNReal M hMpos.le]
    exact (hdist x₀ x₁).2.trans (mul_le_mul_of_nonneg_right hK₂M dist_nonneg)
  · rw [mul_zero, add_zero]
    exact (hdist x₀ x₁).1.trans (mul_le_mul_of_nonneg_right hK₁M dist_nonneg)

/-- Every isometry between pseudometric spaces is a $(1, 0)$-pseudo-isometric embedding. -/
theorem Isometry.isPseudoIsometricEmbedding (hf : _root_.Isometry f) :
    Metric.IsPseudoIsometricEmbedding 1 0 f := by
  simpa only [NNReal.coe_one, max_self] using
    BiLipschitzWith.isPseudoIsometricEmbedding (_root_.Isometry.biLipschitzWith hf)

/-- Every surjective isometry between pseudometric spaces is a $(1, 0)$-pseudo-isometry. -/
theorem Isometry.isPseudoIsometry_of_surjective (hf : _root_.Isometry f) (hsurj : Surjective f) :
    Metric.IsPseudoIsometry 1 0 f :=
  ⟨Isometry.isPseudoIsometricEmbedding hf, fun y ↦
    let ⟨x, hx⟩ := hsurj y
    ⟨x, by rw [hx, dist_self]⟩⟩

/-- Every isometric equivalence between pseudometric spaces is a $(1, 0)$-pseudo-isometry. -/
theorem IsometryEquiv.isPseudoIsometry (e : X ≃ᵢ Y) : Metric.IsPseudoIsometry 1 0 e :=
  ⟨Isometry.isPseudoIsometricEmbedding e.isometry, fun y ↦
    ⟨e.symm y, by rw [e.apply_symm_apply, dist_self]⟩⟩

/-- Every isometric equivalence between pseudometric spaces witnesses
`PaperLib.Metric.IsPseudoIsometricTo`. -/
theorem IsometryEquiv.isPseudoIsometricTo (e : X ≃ᵢ Y) : Metric.IsPseudoIsometricTo X Y :=
  (IsometryEquiv.isPseudoIsometry e).isPseudoIsometricTo

end BiLipschitzBridges

namespace Metric

open _root_.Metric

section ZeroAdditiveBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {K : ℝ} {f : X → Y}

/-- For $1 \le K$, a map $f : X \to Y$ is a $(K, 0)$-pseudo-isometric embedding if and only if it
is $(K, K)$-bi-Lipschitz (`BiLipschitzWith K.toNNReal K.toNNReal f`). -/
theorem isPseudoIsometricEmbedding_zero_iff_biLipschitzWith (hK : 1 ≤ K) :
    IsPseudoIsometricEmbedding K 0 f ↔ BiLipschitzWith K.toNNReal K.toNNReal f := by
  rw [isPseudoIsometricEmbedding_iff_lipschitzWith, biLipschitzWith_iff,
    antilipschitzWith_iff_le_mul_dist, Real.coe_toNNReal K (zero_lt_one.trans_le hK).le]
  exact ⟨fun ⟨_, _, hlip, hlo⟩ ↦ ⟨fun x₀ x₁ ↦ by simpa only [mul_zero, add_zero] using hlo x₀ x₁,
      hlip⟩,
    fun ⟨hanti, hlip⟩ ↦ ⟨hK, le_rfl, hlip,
      fun x₀ x₁ ↦ by simpa only [mul_zero, add_zero] using hanti x₀ x₁⟩⟩

/-- Every $(K, 0)$-pseudo-isometric embedding is $(K, K)$-bi-Lipschitz. -/
theorem IsPseudoIsometricEmbedding.biLipschitzWith_of_zero (hf : IsPseudoIsometricEmbedding K 0 f) :
    BiLipschitzWith K.toNNReal K.toNNReal f :=
  (isPseudoIsometricEmbedding_zero_iff_biLipschitzWith hf.one_le).mp hf

end ZeroAdditiveBridges

section MetricSpaceBridges

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] {K : ℝ} {f : X → Y}

/-- On a separated metric space, every $(K, 0)$-pseudo-isometric embedding is injective. -/
theorem IsPseudoIsometricEmbedding.injective_of_zero (hf : IsPseudoIsometricEmbedding K 0 f) :
    Injective f := hf.biLipschitzWith_of_zero.injective

/-- On a separated metric space, every $(K, 0)$-pseudo-isometric embedding is a uniform embedding.
-/
theorem IsPseudoIsometricEmbedding.isUniformEmbedding_of_zero
    (hf : IsPseudoIsometricEmbedding K 0 f) : IsUniformEmbedding f :=
  hf.biLipschitzWith_of_zero.isUniformEmbedding

/-- On a separated metric space, every $(K, 0)$-pseudo-isometric embedding is a topological
embedding. -/
theorem IsPseudoIsometricEmbedding.isEmbedding_of_zero (hf : IsPseudoIsometricEmbedding K 0 f) :
    Topology.IsEmbedding f := hf.biLipschitzWith_of_zero.isEmbedding

end MetricSpaceBridges

/-! ### Monotonicity, Subspace Restriction, Composition Calculus, and Coarse Invariants -/

section Calculus

private lemma isRoughlyGeodesic_of_isGeodesicSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] : IsRoughlyGeodesic X := by
  refine IsRoughlyGeodesicWith.isRoughlyGeodesic (c := 1) ⟨zero_le_one, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  let d : ℝ := dist x y; let N : ℕ := max 1 ⌈d⌉₊
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈d⌉₊)
  have hd_le_N : d ≤ N := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
  have hN_le : (N : ℝ) ≤ d + 1 := by
    by_cases h : ⌈d⌉₊ = 0
    · have hN1 : N = 1 := by simp [N, h]
      rw [hN1]; push_cast; linarith [dist_nonneg (x := x) (y := y)]
    · rw [show N = ⌈d⌉₊ from max_eq_right (Nat.pos_of_ne_zero h)]
      exact (Nat.ceil_lt_add_one dist_nonneg).le
  refine ⟨N, fun i ↦ γ ((i : ℝ) / N), ?_, ?_, fun i j hij hjN ↦ ?_⟩
  · simpa only [Nat.cast_zero, zero_div] using hγ.source
  · dsimp only; rw [div_self hN_pos.ne', hγ.target]
  · have hi : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hij.trans hjN)⟩
    have hj : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
    have hij_nn : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
    have hij_le : (j : ℝ) - i ≤ N := by
      linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hdist : dist (γ ((i : ℝ) / N)) (γ ((j : ℝ) / N)) = ((j : ℝ) - i) / N * d := by
      rw [hγ.dist_eq _ hi _ hj, ← sub_div, abs_div, abs_sub_comm, abs_of_nonneg hij_nn,
        abs_of_pos hN_pos]
    have hdiff : (j : ℝ) - i - ((j : ℝ) - i) / N * d = (((j : ℝ) - i) / N) * (N - d) := by
      field_simp [hN_pos.ne']
    rw [hdist, hdiff,
      abs_of_nonneg (mul_nonneg (div_nonneg hij_nn hN_pos.le) (sub_nonneg.mpr hd_le_N))]
    nlinarith [(div_le_one hN_pos).mpr hij_le, div_nonneg hij_nn hN_pos.le]

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Parameter monotonicity of `PaperLib.Metric.IsPseudoIsometricEmbedding` in both $K$ and $C$. -/
theorem IsPseudoIsometricEmbedding.mono {K K' C C' : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding K C f) (hK : K ≤ K') (hC : C ≤ C') :
    IsPseudoIsometricEmbedding K' C' f := by
  refine ⟨hf.one_le.trans hK, hf.nonneg.trans hC, fun x₀ x₁ ↦ ?_⟩
  have hlo : K'⁻¹ * dist x₀ x₁ ≤ K⁻¹ * dist x₀ x₁ :=
    mul_le_mul_of_nonneg_right (inv_anti₀ hf.pos hK) dist_nonneg
  exact ⟨by linarith [hf.le_dist x₀ x₁],
    (hf.dist_le x₀ x₁).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩

/-- Parameter monotonicity of `PaperLib.Metric.IsPseudoIsometry` in both $K$ and $C$. -/
theorem IsPseudoIsometry.mono {K K' C C' : ℝ} {f : X → Y}
    (hf : IsPseudoIsometry K C f) (hK : K ≤ K') (hC : C ≤ C') :
    IsPseudoIsometry K' C' f :=
  ⟨hf.1.mono hK hC, fun y ↦ let ⟨x, hx⟩ := hf.2 y; ⟨x, hx.trans hC⟩⟩

/-- The identity map on a pseudometric space is a $(1, 0)$-pseudo-isometric embedding. -/
protected theorem IsPseudoIsometricEmbedding.id : IsPseudoIsometricEmbedding 1 0 (id : X → X) :=
  PaperLib.Isometry.isPseudoIsometricEmbedding isometry_id

/-- The identity map on a pseudometric space is a $(1, 0)$-pseudo-isometry. -/
protected theorem IsPseudoIsometry.id : IsPseudoIsometry 1 0 (id : X → X) :=
  PaperLib.IsometryEquiv.isPseudoIsometry (IsometryEquiv.refl X)

/-- Subspace inclusion `(↑) : s → X` is a $(1, 0)$-pseudo-isometric embedding for every subset
`s : Set X`. -/
theorem isPseudoIsometricEmbedding_subtypeVal (s : Set X) :
    IsPseudoIsometricEmbedding 1 0 ((↑) : s → X) :=
  PaperLib.Isometry.isPseudoIsometricEmbedding isometry_subtype_coe

/-- If a subset `s : Set X` is $C$-coarsely dense in $X$ with $0 \le C$, then `(↑) : s → X` is a
$(1, C)$-pseudo-isometry. -/
theorem isPseudoIsometry_subtypeVal_of_forall_exists_dist_le {s : Set X} {C : ℝ} (hC : 0 ≤ C)
    (hdense : ∀ x : X, ∃ y ∈ s, dist y x ≤ C) : IsPseudoIsometry 1 C ((↑) : s → X) :=
  ⟨(isPseudoIsometricEmbedding_subtypeVal s).mono le_rfl hC,
    fun x ↦ let ⟨y, hy, hdist⟩ := hdense x; ⟨⟨y, hy⟩, hdist⟩⟩

/-- Restricting a $(K, C)$-pseudo-isometric embedding $f : X \to Y$ to any subset `s : Set X` yields
a $(K, C)$-pseudo-isometric embedding `s.domRestrict f : s → Y`. -/
theorem IsPseudoIsometricEmbedding.domRestrict {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding K C f) (s : Set X) :
    IsPseudoIsometricEmbedding K C (s.domRestrict f) :=
  ⟨hf.one_le, hf.nonneg, fun x₀ x₁ ↦ hf.2.2 x₀.1 x₁.1⟩

/-- Corestricting a $(K, C)$-pseudo-isometric embedding $f : X \to Y$ onto its range `Set.range f`
yields a surjective $(K, C)$-pseudo-isometry. -/
theorem IsPseudoIsometricEmbedding.rangeFactorization {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding K C f) : IsPseudoIsometry K C (Set.rangeFactorization f) :=
  ⟨⟨hf.one_le, hf.nonneg, fun x₀ x₁ ↦ hf.2.2 x₀ x₁⟩,
    fun ⟨_, x, hx⟩ ↦ ⟨x, by
      simp only [Set.rangeFactorization_coe, Subtype.dist_eq, hx, dist_self, hf.nonneg]⟩⟩

/-- Every $(K, C)$-pseudo-isometric embedding $f : X \to Y$ exhibits $X$ as pseudo-isometric to
`Set.range f`. -/
theorem IsPseudoIsometricEmbedding.isPseudoIsometricTo_range {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding K C f) : IsPseudoIsometricTo X (range f) :=
  hf.rangeFactorization.isPseudoIsometricTo

/-- Composition of pseudo-isometric embeddings: if $f : X \to Y$ is a
$(K_1, C_1)$-pseudo-isometric embedding and $g : Y \to Z$ is a $(K_2, C_2)$-pseudo-isometric
embedding, then $g \circ f : X \to Z$ is a $(K_1 K_2, K_2 C_1 + C_2)$-pseudo-isometric embedding
with pure multiplicative upper bound $K_1 K_2$. -/
protected theorem IsPseudoIsometricEmbedding.comp {K₁ C₁ K₂ C₂ : ℝ} {g : Y → Z} {f : X → Y}
    (hg : IsPseudoIsometricEmbedding K₂ C₂ g) (hf : IsPseudoIsometricEmbedding K₁ C₁ f) :
    IsPseudoIsometricEmbedding (K₁ * K₂) (K₂ * C₁ + C₂) (g ∘ f) := by
  have hK₂ : 1 ≤ K₂ := hg.one_le
  have hC₁ : 0 ≤ C₁ := hf.nonneg; have hC₂ : 0 ≤ C₂ := hg.nonneg; have hK₂pos : 0 < K₂ := hg.pos
  have hK₂_inv_le : K₂⁻¹ ≤ K₂ := (inv_le_one_of_one_le₀ hK₂).trans hK₂
  refine ⟨one_le_mul_of_one_le_of_one_le hf.one_le hK₂, by positivity, fun x₀ x₁ ↦ ?_⟩
  simp only [Function.comp_apply]
  refine ⟨?_, ?_⟩
  · have hmul : K₂⁻¹ * (K₁⁻¹ * dist x₀ x₁ - C₁) ≤ K₂⁻¹ * dist (f x₀) (f x₁) :=
      mul_le_mul_of_nonneg_left (hf.le_dist x₀ x₁) (inv_nonneg.mpr hK₂pos.le)
    have hC_step : K₂⁻¹ * C₁ ≤ K₂ * C₁ := mul_le_mul_of_nonneg_right hK₂_inv_le hC₁
    have hinv_mul : (K₁ * K₂)⁻¹ * dist x₀ x₁ = K₂⁻¹ * (K₁⁻¹ * dist x₀ x₁) := by
      rw [mul_inv_rev, mul_assoc]
    linarith [hg.le_dist (f x₀) (f x₁)]
  · calc
      dist (g (f x₀)) (g (f x₁)) ≤ K₂ * dist (f x₀) (f x₁) := hg.dist_le (f x₀) (f x₁)
      _ ≤ K₂ * (K₁ * dist x₀ x₁) := mul_le_mul_of_nonneg_left (hf.dist_le x₀ x₁) hK₂pos.le
      _ = (K₁ * K₂) * dist x₀ x₁ := by ring

/-- Sharp-constant composition of pseudo-isometries: because $g$ is $K_2$-Lipschitz without additive
error, $g \circ f$ is already a $(K_1 K_2, K_2 C_1 + C_2)$-pseudo-isometry. -/
theorem IsPseudoIsometry.comp_tight {K₁ C₁ K₂ C₂ : ℝ} {g : Y → Z} {f : X → Y}
    (hg : IsPseudoIsometry K₂ C₂ g) (hf : IsPseudoIsometry K₁ C₁ f) :
    IsPseudoIsometry (K₁ * K₂) (K₂ * C₁ + C₂) (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := hg.exists_dist_le z
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  refine ⟨x, ?_⟩
  simp only [Function.comp_apply]
  have hmul : K₂ * dist (f x) y ≤ K₂ * C₁ := mul_le_mul_of_nonneg_left hx hg.1.pos.le
  linarith [dist_triangle (g (f x)) (g y) z, hg.1.dist_le (f x) y]

/-- Composition of pseudo-isometries with standard coarse constant $(K_1 K_2, K_2 C_1 + 2 C_2)$. -/
protected theorem IsPseudoIsometry.comp {K₁ C₁ K₂ C₂ : ℝ} {g : Y → Z} {f : X → Y}
    (hg : IsPseudoIsometry K₂ C₂ g) (hf : IsPseudoIsometry K₁ C₁ f) :
    IsPseudoIsometry (K₁ * K₂) (K₂ * C₁ + 2 * C₂) (g ∘ f) :=
  (hg.comp_tight hf).mono le_rfl (by linarith [hg.1.nonneg])

variable (X) in
/-- Reflexivity of `PaperLib.Metric.IsPseudoIsometricTo` on all pseudometric spaces. -/
theorem IsPseudoIsometricTo.refl : IsPseudoIsometricTo X X :=
  IsPseudoIsometry.id.isPseudoIsometricTo

/-- Transitivity of `PaperLib.Metric.IsPseudoIsometricTo` on all pseudometric spaces. -/
theorem IsPseudoIsometricTo.trans (hXY : IsPseudoIsometricTo X Y) (hYZ : IsPseudoIsometricTo Y Z) :
    IsPseudoIsometricTo X Z := by
  obtain ⟨K₁, C₁, f, hf⟩ := hXY; obtain ⟨K₂, C₂, g, hg⟩ := hYZ
  exact (hg.comp hf).isPseudoIsometricTo

/-- A $(K, C)$-pseudo-isometric embedding into a bounded pseudometric space forces the domain to be
bounded. -/
theorem IsPseudoIsometricEmbedding.boundedSpace {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding K C f) [BoundedSpace Y] : BoundedSpace X :=
  hf.isQuasiIsometricEmbedding.boundedSpace

/-- A $(K, C)$-pseudo-isometry preserves `BoundedSpace` in both directions. -/
theorem IsPseudoIsometry.boundedSpace_iff {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometry K C f) : BoundedSpace X ↔ BoundedSpace Y :=
  hf.isQuasiIsometry.boundedSpace_iff

/-- If $X$ is pseudo-isometric to $Y$, then $X$ is bounded if and only if $Y$ is bounded. -/
theorem IsPseudoIsometricTo.boundedSpace_iff (h : IsPseudoIsometricTo X Y) :
    BoundedSpace X ↔ BoundedSpace Y :=
  h.isQuasiIsometric.boundedSpace_iff

/-- Quantitative pullback of Gromov $\delta$-hyperbolicity along a $(1, C)$-pseudo-isometric
embedding into a $(\delta + 2C)$-hyperbolic domain. -/
theorem IsPseudoIsometricEmbedding.isGromovHyperbolicWith {C δ : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding 1 C f) (hY : IsGromovHyperbolicWith δ Y) :
    IsGromovHyperbolicWith (δ + 2 * C) X :=
  hf.isRoughIsometricEmbedding.isGromovHyperbolicWith hY

/-- Pullback of Gromov hyperbolicity along a pseudo-isometric embedding between roughly geodesic
pseudometric spaces. -/
theorem IsPseudoIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic
    [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y] [IsGromovHyperbolic Y] {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometricEmbedding K C f) : IsGromovHyperbolic X :=
  hf.isQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic

/-- Equivalence of Gromov hyperbolicity across a $(K, C)$-pseudo-isometry between roughly geodesic
pseudometric spaces. -/
theorem IsPseudoIsometry.isGromovHyperbolic_iff_of_isRoughlyGeodesic
    [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y] {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometry K C f) : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  hf.isQuasiIsometry.isGromovHyperbolic_iff

/-- Equivalence of Gromov hyperbolicity under `PaperLib.Metric.IsPseudoIsometricTo` on roughly
geodesic pseudometric spaces. -/
theorem IsPseudoIsometricTo.isGromovHyperbolic_iff_of_isRoughlyGeodesic
    [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y] (h : IsPseudoIsometricTo X Y) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  h.isQuasiIsometric.isGromovHyperbolic_iff

/-- Pullback of Gromov hyperbolicity along a $(K, C)$-pseudo-isometric embedding between geodesic
pseudometric spaces. -/
theorem IsPseudoIsometricEmbedding.isGromovHyperbolic_of_isGeodesicSpace
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y] [IsGromovHyperbolic Y]
    {K C : ℝ} {f : X → Y} (hf : IsPseudoIsometricEmbedding K C f) : IsGromovHyperbolic X := by
  have hrgX : IsRoughlyGeodesic X := isRoughlyGeodesic_of_isGeodesicSpace
  have hrgY : IsRoughlyGeodesic Y := isRoughlyGeodesic_of_isGeodesicSpace
  exact hf.isGromovHyperbolic_of_isRoughlyGeodesic

/-- Equivalence of Gromov hyperbolicity across a $(K, C)$-pseudo-isometry between geodesic
pseudometric spaces. -/
theorem IsPseudoIsometry.isGromovHyperbolic_iff_of_isGeodesicSpace
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y] {K C : ℝ} {f : X → Y}
    (hf : IsPseudoIsometry K C f) : IsGromovHyperbolic X ↔ IsGromovHyperbolic Y := by
  have hrgX : IsRoughlyGeodesic X := isRoughlyGeodesic_of_isGeodesicSpace
  have hrgY : IsRoughlyGeodesic Y := isRoughlyGeodesic_of_isGeodesicSpace
  exact hf.isGromovHyperbolic_iff_of_isRoughlyGeodesic

/-- Equivalence of Gromov hyperbolicity under `PaperLib.Metric.IsPseudoIsometricTo` on geodesic
pseudometric spaces. -/
theorem IsPseudoIsometricTo.isGromovHyperbolic_iff_of_isGeodesicSpace
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y] (h : IsPseudoIsometricTo X Y) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y := by
  have hrgX : IsRoughlyGeodesic X := isRoughlyGeodesic_of_isGeodesicSpace
  have hrgY : IsRoughlyGeodesic Y := isRoughlyGeodesic_of_isGeodesicSpace
  exact h.isGromovHyperbolic_iff_of_isRoughlyGeodesic

end Calculus

/-! ### Separated-Domain Upgrade, Connected-to-Separated Obstruction, and Asymmetry -/

section SeparationAndAsymmetry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Separated-domain upgrade: if $X$ is $\delta$-separated ($\delta > 0$, i.e. distinct points in
$X$ have distance at least $\delta$), then every $(K, C)$-quasi-isometric embedding $f : X \to Y$
is a $(K + C / \delta, C)$-pseudo-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.isPseudoIsometricEmbedding_of_forall_ne_dist_ge
    {K C δ : ℝ} {f : X → Y} (hf : IsQuasiIsometricEmbedding K C f) (hδ : 0 < δ)
    (hsep : ∀ x₀ x₁ : X, x₀ ≠ x₁ → δ ≤ dist x₀ x₁) :
    IsPseudoIsometricEmbedding (K + C / δ) C f := by
  have hC : 0 ≤ C := hf.nonneg
  have hK' : K ≤ K + C / δ := le_add_of_nonneg_right (div_nonneg hC hδ.le)
  refine ⟨hf.one_le.trans hK', hC, fun x₀ x₁ ↦ ⟨?_, ?_⟩⟩
  · have hlo : (K + C / δ)⁻¹ * dist x₀ x₁ ≤ K⁻¹ * dist x₀ x₁ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hf.pos hK') dist_nonneg
    linarith [hf.le_dist x₀ x₁]
  · by_cases hne : x₀ = x₁
    · subst hne; simp only [dist_self, mul_zero, le_refl]
    · have hdiv_ge_one : 1 ≤ dist x₀ x₁ / δ := (one_le_div hδ).mpr (hsep x₀ x₁ hne)
      have hC_le : C ≤ C / δ * dist x₀ x₁ := by
        calc
          C = C * 1 := (mul_one C).symm
          _ ≤ C * (dist x₀ x₁ / δ) := mul_le_mul_of_nonneg_left hdiv_ge_one hC
          _ = C / δ * dist x₀ x₁ := by ring
      linarith [hf.dist_le x₀ x₁]

/-- `Metric.IsSeparatedBy` form of the separated-domain upgrade from quasi-isometric embeddings to
pseudo-isometric embeddings. -/
theorem IsQuasiIsometricEmbedding.isPseudoIsometricEmbedding_of_isSeparatedBy_univ
    {K C δ : ℝ} {f : X → Y} (hf : IsQuasiIsometricEmbedding K C f) (hδ : 0 < δ)
    (hsep : IsSeparatedBy δ (univ : Set X)) :
    IsPseudoIsometricEmbedding (K + C / δ) C f :=
  IsQuasiIsometricEmbedding.isPseudoIsometricEmbedding_of_forall_ne_dist_ge hf hδ fun x₀ x₁ hne ↦
    isSeparatedBy_iff.mp hsep x₀ (mem_univ x₀) x₁ (mem_univ x₁) hne

/-- Separated-domain upgrade for quasi-isometries: if $X$ is $\delta$-separated ($\delta > 0$),
every $(K, C)$-quasi-isometry $f : X \to Y$ is a $(K + C / \delta, C)$-pseudo-isometry. -/
theorem IsQuasiIsometry.isPseudoIsometry_of_forall_ne_dist_ge
    {K C δ : ℝ} {f : X → Y} (hf : IsQuasiIsometry K C f) (hδ : 0 < δ)
    (hsep : ∀ x₀ x₁ : X, x₀ ≠ x₁ → δ ≤ dist x₀ x₁) :
    IsPseudoIsometry (K + C / δ) C f :=
  ⟨IsQuasiIsometricEmbedding.isPseudoIsometricEmbedding_of_forall_ne_dist_ge hf.1 hδ hsep, hf.2⟩

/-- `Metric.IsSeparatedBy` form of the separated-domain upgrade for quasi-isometries. -/
theorem IsQuasiIsometry.isPseudoIsometry_of_isSeparatedBy_univ
    {K C δ : ℝ} {f : X → Y} (hf : IsQuasiIsometry K C f) (hδ : 0 < δ)
    (hsep : IsSeparatedBy δ (univ : Set X)) :
    IsPseudoIsometry (K + C / δ) C f :=
  ⟨IsQuasiIsometricEmbedding.isPseudoIsometricEmbedding_of_isSeparatedBy_univ hf.1 hδ hsep, hf.2⟩

/-- Distinct integers in $\mathbb{Z}$ have metric distance at least $1$. -/
theorem one_le_dist_int_of_ne {m n : ℤ} (hmn : m ≠ n) : (1 : ℝ) ≤ dist m n := by
  have hcast : (1 : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  simpa only [Int.dist_eq, Int.cast_abs, Int.cast_sub] using hcast

private lemma isometry_intCast_real : Isometry ((↑) : ℤ → ℝ) :=
  Isometry.of_dist_eq fun _ _ ↦ by simp only [Int.dist_eq, Real.dist_eq]

/-- The canonical inclusion $\mathbb{Z} \hookrightarrow \mathbb{R}$ is a $(2, 1)$-pseudo-isometry
via the $1$-separated domain upgrade applied to `Metric.isQuasiIsometry_intCast_real`. -/
theorem isPseudoIsometry_intCast_real : IsPseudoIsometry 2 1 ((↑) : ℤ → ℝ) := by
  have h : IsPseudoIsometry (1 + 1 / 1) 1 ((↑) : ℤ → ℝ) :=
    IsQuasiIsometry.isPseudoIsometry_of_forall_ne_dist_ge isQuasiIsometry_intCast_real zero_lt_one
      fun _ _ hmn ↦ one_le_dist_int_of_ne hmn
  have h2 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
  rwa [h2] at h

/-- Direct sharp bound: because $\mathbb{Z} \hookrightarrow \mathbb{R}$ is an isometry, it is
already a $(1, 1)$-pseudo-isometry. -/
theorem isPseudoIsometry_one_one_intCast_real : IsPseudoIsometry 1 1 ((↑) : ℤ → ℝ) :=
  ⟨(PaperLib.Isometry.isPseudoIsometricEmbedding isometry_intCast_real).mono le_rfl zero_le_one,
    isQuasiIsometry_intCast_real.exists_dist_le⟩

/-- Positive preorder witness: $\mathbb{Z}$ is pseudo-isometric to $\mathbb{R}$. -/
theorem isPseudoIsometricTo_int_real : IsPseudoIsometricTo ℤ ℝ :=
  isPseudoIsometry_intCast_real.isPseudoIsometricTo

/-- In a $\delta$-separated pseudometric space ($\delta > 0$), every open ball of radius $\delta$
is a singleton. -/
theorem ball_eq_singleton_of_forall_ne_dist_ge {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y₀ y₁ : Y, y₀ ≠ y₁ → δ ≤ dist y₀ y₁) (y : Y) : ball y δ = {y} := by
  ext y'; simp only [mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ by_contra fun hne ↦ not_le_of_gt hlt (hsep y' y hne), fun heq ↦ ?_⟩
  rw [heq, dist_self]; exact hδ

/-- Any $\delta$-separated pseudometric space ($\delta > 0$) carries the discrete topology. -/
theorem discreteTopology_of_forall_ne_dist_ge {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y₀ y₁ : Y, y₀ ≠ y₁ → δ ≤ dist y₀ y₁) : DiscreteTopology Y :=
  discreteTopology_iff_isOpen_singleton.mpr fun y ↦ by
    rw [← ball_eq_singleton_of_forall_ne_dist_ge hδ hsep y]; exact isOpen_ball

/-- Every continuous map from a preconnected space into a $\delta$-separated pseudometric space
($\delta > 0$) is constant. -/
theorem apply_eq_of_preconnectedSpace_of_forall_ne_dist_ge [PreconnectedSpace X] {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ y₀ y₁ : Y, y₀ ≠ y₁ → δ ≤ dist y₀ y₁) {f : X → Y}
    (hf : Continuous f) (x₀ x₁ : X) : f x₀ = f x₁ := by
  have hdisc : DiscreteTopology Y := discreteTopology_of_forall_ne_dist_ge hδ hsep
  exact hf.isConst_of_preconnectedSpace x₀ x₁

/-- Connected-to-separated obstruction for embeddings: if $X$ is preconnected and unbounded and $Y$
is $\delta$-separated ($\delta > 0$), then there is no $(K, C)$-pseudo-isometric embedding
$f : X \to Y$. -/
theorem not_isPseudoIsometricEmbedding_of_preconnectedSpace_of_not_boundedSpace
    [PreconnectedSpace X] (hX : ¬ BoundedSpace X) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y₀ y₁ : Y, y₀ ≠ y₁ → δ ≤ dist y₀ y₁) (K C : ℝ) (f : X → Y) :
    ¬ IsPseudoIsometricEmbedding K C f := fun hf ↦
  hX <| boundedSpace_iff.mpr ⟨K * C, fun x₀ x₁ ↦ hf.dist_le_of_apply_eq <|
    apply_eq_of_preconnectedSpace_of_forall_ne_dist_ge hδ hsep hf.continuous x₀ x₁⟩

/-- Connected-to-separated obstruction (unbounded domain): if $X$ is preconnected and unbounded and
$Y$ is $\delta$-separated ($\delta > 0$), then $X$ is not pseudo-isometric to $Y$. -/
theorem not_isPseudoIsometricTo_of_preconnectedSpace_of_not_boundedSpace_left
    [PreconnectedSpace X] (hX : ¬ BoundedSpace X) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y₀ y₁ : Y, y₀ ≠ y₁ → δ ≤ dist y₀ y₁) : ¬ IsPseudoIsometricTo X Y :=
  fun ⟨K, C, f, hf⟩ ↦
    not_isPseudoIsometricEmbedding_of_preconnectedSpace_of_not_boundedSpace hX hδ hsep K C f hf.1

/-- Connected-to-separated obstruction (unbounded target): if $X$ is preconnected and $Y$ is
unbounded and $\delta$-separated ($\delta > 0$), then $X$ is not pseudo-isometric to $Y$. -/
theorem not_isPseudoIsometricTo_of_preconnectedSpace_of_not_boundedSpace_right
    [PreconnectedSpace X] (hY : ¬ BoundedSpace Y) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y₀ y₁ : Y, y₀ ≠ y₁ → δ ≤ dist y₀ y₁) : ¬ IsPseudoIsometricTo X Y := fun hXY ↦
  not_isPseudoIsometricTo_of_preconnectedSpace_of_not_boundedSpace_left
    (fun hXb ↦ hY (hXY.boundedSpace_iff.mp hXb)) hδ hsep hXY

private lemma not_boundedSpace_real : ¬ BoundedSpace ℝ := by
  intro hR; obtain ⟨D, hD⟩ := boundedSpace_iff.mp hR
  have hpos : 0 < |D| + 1 := by positivity
  have hdist : dist (|D| + 1 : ℝ) 0 ≤ D := hD (|D| + 1) 0
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
  linarith [le_abs_self D]

/-- No map $f : \mathbb{R} \to \mathbb{Z}$ is a $(K, C)$-pseudo-isometric embedding for any
$K, C \in \mathbb{R}$. -/
theorem not_isPseudoIsometricEmbedding_real_int (K C : ℝ) (f : ℝ → ℤ) :
    ¬ IsPseudoIsometricEmbedding K C f :=
  not_isPseudoIsometricEmbedding_of_preconnectedSpace_of_not_boundedSpace not_boundedSpace_real
    zero_lt_one (fun _ _ hmn ↦ one_le_dist_int_of_ne hmn) K C f

/-- Asymmetry obstruction: $\mathbb{R}$ is not pseudo-isometric to $\mathbb{Z}$. -/
theorem not_isPseudoIsometricTo_real_int : ¬ IsPseudoIsometricTo ℝ ℤ :=
  not_isPseudoIsometricTo_of_preconnectedSpace_of_not_boundedSpace_left not_boundedSpace_real
    zero_lt_one fun _ _ hmn ↦ one_le_dist_int_of_ne hmn

/-- Explicit witness that `PaperLib.Metric.IsPseudoIsometricTo` is not symmetric: $\mathbb{Z}$ is
pseudo-isometric to $\mathbb{R}$, whereas $\mathbb{R}$ is not pseudo-isometric to $\mathbb{Z}$. -/
theorem isPseudoIsometricTo_int_real_and_not_symm :
    IsPseudoIsometricTo ℤ ℝ ∧ ¬ IsPseudoIsometricTo ℝ ℤ :=
  ⟨isPseudoIsometricTo_int_real, not_isPseudoIsometricTo_real_int⟩

end SeparationAndAsymmetry

/-! ### Concrete Witnesses on $\mathbb{R}$ Separating the Coarse-to-Lipschitz Hierarchy -/

section ConcreteWitnesses

/-- The unit-interval collapse map $c : \mathbb{R} \to \mathbb{R}$ collapsing $[0, 1]$ to $0$:
$c(x) = x$ for $x \le 0$, $c(x) = 0$ for $0 \le x \le 1$, and $c(x) = x - 1$ for $1 \le x$. -/
@[expose]
noncomputable def unitIntervalCollapse (x : ℝ) : ℝ :=
  if x ≤ 0 then x else if x ≤ 1 then 0 else x - 1

/-- Definitional unfolding of `PaperLib.Metric.unitIntervalCollapse`. -/
theorem unitIntervalCollapse_def :
    unitIntervalCollapse = fun x : ℝ ↦ if x ≤ 0 then x else if x ≤ 1 then 0 else x - 1 := rfl

/-- Pointwise evaluation formula for `PaperLib.Metric.unitIntervalCollapse`. -/
@[grind =] theorem unitIntervalCollapse_apply (x : ℝ) :
    unitIntervalCollapse x = if x ≤ 0 then x else if x ≤ 1 then 0 else x - 1 := rfl

/-- Evaluation of `PaperLib.Metric.unitIntervalCollapse` on $(-\infty, 0]$. -/
theorem unitIntervalCollapse_of_le_zero {x : ℝ} (hx : x ≤ 0) : unitIntervalCollapse x = x := by
  simp only [unitIntervalCollapse_apply, hx, ↓reduceIte]

/-- Evaluation of `PaperLib.Metric.unitIntervalCollapse` on $[0, 1]$. -/
theorem unitIntervalCollapse_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitIntervalCollapse x = 0 := by
  rw [unitIntervalCollapse_apply]
  split_ifs with h₀ h₁
  · exact le_antisymm h₀ hx.1
  · rfl
  · exact False.elim (h₁ hx.2)

/-- Evaluation of `PaperLib.Metric.unitIntervalCollapse` on $[1, \infty)$. -/
theorem unitIntervalCollapse_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    unitIntervalCollapse x = x - 1 := by
  rw [unitIntervalCollapse_apply]; split_ifs with h₀ h₁ <;> linarith

/-- `PaperLib.Metric.unitIntervalCollapse` maps $0$ to $0$. -/
@[simp, grind =] theorem unitIntervalCollapse_zero : unitIntervalCollapse 0 = 0 :=
  unitIntervalCollapse_of_le_zero le_rfl

/-- `PaperLib.Metric.unitIntervalCollapse` maps $1$ to $0$. -/
@[simp, grind =] theorem unitIntervalCollapse_one : unitIntervalCollapse 1 = 0 :=
  unitIntervalCollapse_of_mem_Icc ⟨zero_le_one, le_rfl⟩

/-- `PaperLib.Metric.unitIntervalCollapse` is surjective onto $\mathbb{R}$. -/
theorem surjective_unitIntervalCollapse : Surjective unitIntervalCollapse := fun y ↦ by
  rcases le_or_gt y 0 with hy | hy
  · exact ⟨y, unitIntervalCollapse_of_le_zero hy⟩
  · exact ⟨y + 1, by rw [unitIntervalCollapse_of_one_le (by linarith)]; ring⟩

/-- `PaperLib.Metric.unitIntervalCollapse` is not injective because $c(0) = 0 = c(1)$. -/
theorem not_injective_unitIntervalCollapse : ¬ Injective unitIntervalCollapse := fun hinj ↦ by
  have h01 : (0 : ℝ) = 1 :=
    hinj (by simp only [unitIntervalCollapse_zero, unitIntervalCollapse_one])
  norm_num at h01

private lemma unitIntervalCollapse_ordered_bounds {x₀ x₁ : ℝ} (hle : x₀ ≤ x₁) :
    0 ≤ unitIntervalCollapse x₁ - unitIntervalCollapse x₀ ∧
      (x₁ - x₀) - 1 ≤ unitIntervalCollapse x₁ - unitIntervalCollapse x₀ ∧
      unitIntervalCollapse x₁ - unitIntervalCollapse x₀ ≤ x₁ - x₀ := by
  simp only [unitIntervalCollapse_apply]
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- `PaperLib.Metric.unitIntervalCollapse` is a $(1, 1)$-pseudo-isometric embedding on
$\mathbb{R}$. -/
theorem isPseudoIsometricEmbedding_unitIntervalCollapse :
    IsPseudoIsometricEmbedding 1 1 unitIntervalCollapse := by
  refine ⟨le_rfl, zero_le_one, fun x₀ x₁ ↦ ?_⟩
  rw [inv_one, one_mul]
  rcases le_total x₀ x₁ with hle | hle
  · obtain ⟨hnn, hlo, hhi⟩ := unitIntervalCollapse_ordered_bounds hle
    rw [dist_comm x₀ x₁, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle),
      dist_comm (unitIntervalCollapse x₀), Real.dist_eq, abs_of_nonneg hnn]
    exact ⟨hlo, hhi⟩
  · obtain ⟨hnn, hlo, hhi⟩ := unitIntervalCollapse_ordered_bounds hle
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle), Real.dist_eq, abs_of_nonneg hnn]
    exact ⟨hlo, hhi⟩

/-- `PaperLib.Metric.unitIntervalCollapse` is a surjective $(1, 1)$-pseudo-isometry on
$\mathbb{R}$. -/
theorem isPseudoIsometry_unitIntervalCollapse : IsPseudoIsometry 1 1 unitIntervalCollapse :=
  ⟨isPseudoIsometricEmbedding_unitIntervalCollapse, fun y ↦
    let ⟨x, hx⟩ := surjective_unitIntervalCollapse y
    ⟨x, by rw [hx, dist_self]; exact zero_le_one⟩⟩

/-- Separating pseudo-isometries from bi-Lipschitz maps: `PaperLib.Metric.unitIntervalCollapse` is
not $(K_1, K_2)$-bi-Lipschitz for any $K_1, K_2 \in \mathbb{R}_{\ge 0}$. -/
theorem not_biLipschitzWith_unitIntervalCollapse (K₁ K₂ : ℝ≥0) :
    ¬ BiLipschitzWith K₁ K₂ unitIntervalCollapse :=
  fun h ↦ not_injective_unitIntervalCollapse h.injective

/-- The integer floor map $x \mapsto \lfloor x \rfloor$ on $\mathbb{R}$ is a $1$-rough isometric
embedding. -/
theorem isRoughIsometricEmbedding_intFloor_real :
    IsRoughIsometricEmbedding 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  refine isRoughIsometricEmbedding_iff_abs.mpr ⟨zero_le_one, fun x₀ x₁ ↦ ?_⟩
  have h₀ : x₀ ≤ (⌊x₀⌋ : ℝ) + 1 := (Int.lt_floor_add_one x₀).le
  have h₁ : x₁ ≤ (⌊x₁⌋ : ℝ) + 1 := (Int.lt_floor_add_one x₁).le
  have htri := abs_abs_sub_abs_le_abs_sub ((⌊x₀⌋ : ℝ) - (⌊x₁⌋ : ℝ)) (x₀ - x₁)
  have hdiff : |((⌊x₀⌋ : ℝ) - (⌊x₁⌋ : ℝ)) - (x₀ - x₁)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.floor_le x₁], by linarith [Int.floor_le x₀]⟩
  simpa only [Real.dist_eq] using htri.trans hdiff

/-- The integer floor map $x \mapsto \lfloor x \rfloor$ on $\mathbb{R}$ is a
$(1, 1)$-quasi-isometry. -/
theorem isQuasiIsometry_intFloor_real : IsQuasiIsometry 1 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  refine ⟨isRoughIsometricEmbedding_intFloor_real, fun y ↦ ⟨y, ?_⟩⟩
  have hy : y ≤ (⌊y⌋ : ℝ) + 1 := (Int.lt_floor_add_one y).le
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]; linarith

/-- Separating quasi-isometries from pseudo-isometric embeddings: the integer floor map
$x \mapsto \lfloor x \rfloor$ on $\mathbb{R}$ is not a $(K, C)$-pseudo-isometric embedding for any
$K, C \in \mathbb{R}$. -/
theorem not_isPseudoIsometricEmbedding_intFloor_real (K C : ℝ) :
    ¬ IsPseudoIsometricEmbedding K C (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  intro hf
  have hK : 1 ≤ K := hf.one_le; have h2K_pos : 0 < 2 * K := by linarith
  let x₁ : ℝ := -(2 * K)⁻¹
  have hx₁_neg : x₁ < 0 := neg_neg_of_pos (inv_pos.mpr h2K_pos)
  have hx₁_gt : (-1 : ℝ) < x₁ := by
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < 2 * K)]
  have hfl₁ : ⌊x₁⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact hx₁_neg⟩
  have hhi := hf.dist_le 0 x₁
  have hdf : dist ((⌊(0 : ℝ)⌋ : ℝ)) ((⌊x₁⌋ : ℝ)) = 1 := by
    rw [Int.floor_zero, hfl₁]; norm_num [Real.dist_eq]
  have hdx : K * dist (0 : ℝ) x₁ = 2⁻¹ := by
    dsimp [x₁]; rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos (inv_pos.mpr h2K_pos)]
    field_simp [hf.pos.ne']
  rw [hdf, hdx] at hhi; norm_num at hhi

/-- The integer floor map $x \mapsto \lfloor x \rfloor$ on $\mathbb{R}$ is not continuous. -/
theorem not_continuous_intFloor_real : ¬ Continuous (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  intro hcont
  have hconst : (⌊(0 : ℝ)⌋ : ℤ) = ⌊(1 : ℝ)⌋ := by
    exact apply_eq_of_preconnectedSpace_of_forall_ne_dist_ge zero_lt_one
      (fun _ _ hmn ↦ one_le_dist_int_of_ne hmn)
      (isometry_intCast_real.isEmbedding.isInducing.continuous_iff.mpr hcont) 0 1
  norm_num at hconst

/-- The oscillatory map $g(x) = x + \sin(x^2)$ on $\mathbb{R}$ is continuous. -/
theorem continuous_add_sin_sq_real : Continuous (fun x : ℝ ↦ x + Real.sin (x ^ 2)) := by fun_prop

/-- The oscillatory map $g(x) = x + \sin(x^2)$ on $\mathbb{R}$ is surjective. -/
theorem surjective_add_sin_sq_real : Surjective (fun x : ℝ ↦ x + Real.sin (x ^ 2)) := fun y ↦ by
  have hmem : y ∈ Icc ((y - 1) + Real.sin ((y - 1) ^ 2)) ((y + 1) + Real.sin ((y + 1) ^ 2)) :=
    ⟨by linarith [Real.sin_le_one ((y - 1) ^ 2)],
      by linarith [Real.neg_one_le_sin ((y + 1) ^ 2)]⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1)
    continuous_add_sin_sq_real.continuousOn hmem
  exact ⟨x, hx⟩

/-- The oscillatory map $g(x) = x + \sin(x^2)$ on $\mathbb{R}$ is a $2$-rough isometric embedding.
-/
theorem isRoughIsometricEmbedding_add_sin_sq_real :
    IsRoughIsometricEmbedding 2 (fun x : ℝ ↦ x + Real.sin (x ^ 2)) := by
  refine isRoughIsometricEmbedding_iff_abs.mpr ⟨by norm_num, fun x₀ x₁ ↦ ?_⟩
  have htri := abs_abs_sub_abs_le_abs_sub
    ((x₀ + Real.sin (x₀ ^ 2)) - (x₁ + Real.sin (x₁ ^ 2))) (x₀ - x₁)
  have hring : ((x₀ + Real.sin (x₀ ^ 2)) - (x₁ + Real.sin (x₁ ^ 2))) - (x₀ - x₁) =
      Real.sin (x₀ ^ 2) - Real.sin (x₁ ^ 2) := by ring
  have hsin : |Real.sin (x₀ ^ 2) - Real.sin (x₁ ^ 2)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (x₀ ^ 2), Real.abs_sin_le_one (x₁ ^ 2)])
  rw [hring] at htri
  simpa only [Real.dist_eq] using htri.trans hsin

/-- The oscillatory map $g(x) = x + \sin(x^2)$ on $\mathbb{R}$ is a continuous
$(1, 2)$-quasi-isometry. -/
theorem isQuasiIsometry_add_sin_sq_real :
    IsQuasiIsometry 1 2 (fun x : ℝ ↦ x + Real.sin (x ^ 2)) :=
  ⟨isRoughIsometricEmbedding_add_sin_sq_real, fun y ↦ ⟨y, by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact (Real.abs_sin_le_one (y ^ 2)).trans (by norm_num)⟩⟩

/-- The oscillatory map $g(x) = x + \sin(x^2)$ on $\mathbb{R}$ is not $K$-Lipschitz for any
$K \in \mathbb{R}_{\ge 0}$. -/
theorem not_lipschitzWith_add_sin_sq_real (K : ℝ≥0) :
    ¬ LipschitzWith K (fun x : ℝ ↦ x + Real.sin (x ^ 2)) := by
  intro hlip
  let M : ℝ := max ((K : ℝ) * π + 1) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_gt_Kpi : (K : ℝ) * π < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (M ^ 2)
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt_M2 : M ^ 2 < (n : ℝ) := hm.trans_le (by exact_mod_cast Nat.le_succ m)
  let a : ℝ := (n : ℝ) * (2 * π); let b : ℝ := π / 2 + (n : ℝ) * (2 * π)
  have ha_pos : 0 < a := mul_pos hn_pos Real.two_pi_pos
  have hab : a < b := by dsimp [a, b]; linarith [Real.pi_div_two_pos]
  let x₀ : ℝ := √a; let x₁ : ℝ := √b
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr ha_pos
  have hx₀_lt_x₁ : x₀ < x₁ := Real.sqrt_lt_sqrt ha_pos.le hab
  have hx₀_sq : x₀ ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hx₁_sq : x₁ ^ 2 = b := Real.sq_sqrt (ha_pos.trans hab).le
  have hsin₀ : Real.sin (x₀ ^ 2) = 0 := by
    rw [hx₀_sq]; simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 n
  have hsin₁ : Real.sin (x₁ ^ 2) = 1 := by
    rw [hx₁_sq, Real.sin_add_nat_mul_two_pi (π / 2) n, Real.sin_pi_div_two]
  have hdist_g : dist (x₀ + Real.sin (x₀ ^ 2)) (x₁ + Real.sin (x₁ ^ 2)) = (x₁ - x₀) + 1 := by
    rw [hsin₀, hsin₁, dist_comm, Real.dist_eq,
      show (x₁ + 1) - (x₀ + 0) = (x₁ - x₀) + 1 by ring, abs_of_pos (by linarith)]
  have hdist_x : dist x₀ x₁ = x₁ - x₀ := by
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀_lt_x₁)]
  have hbound := lipschitzWith_iff_dist_le_mul.mp hlip x₀ x₁
  rw [hdist_g, hdist_x] at hbound
  have hprod : (x₁ + x₀) * (x₁ - x₀) = π / 2 := by
    calc (x₁ + x₀) * (x₁ - x₀) = x₁ ^ 2 - x₀ ^ 2 := by ring
      _ = b - a := by rw [hx₁_sq, hx₀_sq]
      _ = π / 2 := by dsimp [a, b]; ring
  have hmul : (x₁ + x₀) * 1 ≤ (x₁ + x₀) * ((K : ℝ) * (x₁ - x₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsum_le : x₁ + x₀ ≤ (K : ℝ) * (π / 2) := by
    calc x₁ + x₀ = (x₁ + x₀) * 1 := (mul_one _).symm
      _ ≤ (K : ℝ) * ((x₁ + x₀) * (x₁ - x₀)) := by linarith
      _ = (K : ℝ) * (π / 2) := by rw [hprod]
  have ha_gt_M2 : M ^ 2 < a := by nlinarith [Real.two_le_pi]
  have hM_lt_x₀ : M < x₀ := by
    rw [← Real.sqrt_sq (zero_le_one.trans hM_ge_one)]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) ha_gt_M2
  linarith [mul_nonneg K.coe_nonneg Real.pi_pos.le]

/-- Separating continuous rough isometries from pseudo-isometric embeddings: the smooth rough
isometry $g(x) = x + \sin(x^2)$ on $\mathbb{R}$ is not a $(K, C)$-pseudo-isometric embedding for
any $K, C \in \mathbb{R}$. -/
theorem not_isPseudoIsometricEmbedding_add_sin_sq_real (K C : ℝ) :
    ¬ IsPseudoIsometricEmbedding K C (fun x : ℝ ↦ x + Real.sin (x ^ 2)) :=
  fun hf ↦ not_lipschitzWith_add_sin_sq_real K.toNNReal hf.lipschitzWith

end ConcreteWitnesses

end Metric

end PaperLib

end
