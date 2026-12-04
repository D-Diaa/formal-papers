module

public import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
public import PaperLib.Geometry.Metric.TreeMetric.Buneman
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.GromovProduct
import Mathlib.Analysis.Subadditive

/-!
# Strong Hyperbolicity, Metric Cross-Ratios, and Stable Translation Length

This module develops the foundational metric geometry of strongly hyperbolic spaces (in the sense
of Nica and Špakula), coarsely strongly hyperbolic spaces (in the sense of Miao and Schroeder),
metric cross-ratios, and stable translation length of isometries on arbitrary pseudometric spaces.

For a pseudometric space $X$ and a parameter $\varepsilon > 0$, the visual metametric based at
$o \in X$ is $\rho_o(x, y) = \exp(-(x \mid y)_o)$, where $(x \mid y)_o$ is the Gromov product.
The space $X$ is strongly $\varepsilon$-hyperbolic if $\rho_o^{\varepsilon}$ satisfies the
triangle inequality for every basepoint $o \in X$. We prove that this condition is equivalent to
the visual Ptolemy inequality, to the exponential four-point inequality, and to the metric
cross-ratio inequality, that it implies Gromov $(\log 2 / \varepsilon)$-hyperbolicity, that it is
antitone in $\varepsilon$, and that every $0$-hyperbolic (four-point) space is strongly
$\varepsilon$-hyperbolic for all $\varepsilon > 0$. We also develop the stable translation length
of a surjective self-isometry $g : X \simeq_i X$ via Fekete's subadditive limit theorem, prove
basepoint independence, conjugacy invariance, homogeneity under integer powers, and comparison
with the infimal translation length, and record concrete witnesses showing that $\mathbb{R}$ is
strongly $\varepsilon$-hyperbolic for every $\varepsilon > 0$ while the Euclidean plane
$\mathbb{R}^2$ is not strongly hyperbolic.

All results are proved under standard Lean axioms.

## Main declarations

- `Metric.visualMetametric`: visual metametric $\rho_o(x, y) = \exp(-(x \mid y)_o)$ on a
  pseudometric space.
- `Metric.metricCrossRatio`: metric cross-ratio
  $[x, x'; y, y'] = \exp((d(x, x') + d(y, y') - d(x, y') - d(y, x')) / 2)$, its basepoint-free
  visual-metametric formula, symmetries, and cocycle identity.
- `Metric.IsStronglyHyperbolicWith`, `Metric.IsStronglyHyperbolic`: strong
  $\varepsilon$-hyperbolicity and qualitative strong hyperbolicity, together with equivalences to
  the visual Ptolemy inequality (`Metric.isStronglyHyperbolicWith_iff_ptolemy_visual`),
  exponential four-point inequality (`Metric.isStronglyHyperbolicWith_iff_ptolemy_exp`), and
  cross-ratio inequality (`Metric.isStronglyHyperbolicWith_iff_metricCrossRatio`).
- `Metric.IsStronglyHyperbolicWith.isGromovHyperbolicWith`,
  `Metric.IsStronglyHyperbolicWith.anti`, `Metric.FourPointCondition.isStronglyHyperbolicWith`:
  implication to Gromov $(\log 2 / \varepsilon)$-hyperbolicity, antitonicity in $\varepsilon$,
  and strong hyperbolicity of $0$-hyperbolic spaces.
- `Metric.IsCoarselyStronglyHyperbolicWith`: coarse strong $(\varepsilon, C)$-hyperbolicity and
  the embedding of strongly $\varepsilon$-hyperbolic spaces at $C = 0$.
- `Metric.stableTranslationLengthAt`, `Metric.stableTranslationLength`: stable translation length
  of a self-isometry $g : X \simeq_i X$, Fekete convergence
  (`Metric.tendsto_dist_pow_div_stableTranslationLengthAt`), basepoint independence, power
  homogeneity, and the bound `Metric.stableTranslationLength_le_translationLength`.
- `Metric.isStronglyHyperbolicWith_real`,
  `Metric.not_isStronglyHyperbolic_euclideanSpace_fin_two`: concrete witnesses on $\mathbb{R}$ and
  $\mathbb{R}^2$.

## Source correspondence

- `\label{sh-sec:visual-cross-ratio}`:
  `Metric.visualMetametric`, `Metric.metricCrossRatio`,
  `Metric.metricCrossRatio_eq_visualMetametric_div`, `Metric.metricCrossRatio_cocycle`
- `\label{sh-sec:strong-hyperbolicity}`:
  `Metric.IsStronglyHyperbolicWith`, `Metric.IsStronglyHyperbolic`,
  `Metric.isStronglyHyperbolicWith_iff_ptolemy_visual`,
  `Metric.isStronglyHyperbolicWith_iff_ptolemy_exp`,
  `Metric.isStronglyHyperbolicWith_iff_metricCrossRatio`,
  `Metric.IsStronglyHyperbolicWith.isGromovHyperbolicWith`,
  `Metric.IsStronglyHyperbolicWith.anti`,
  `Metric.FourPointCondition.isStronglyHyperbolicWith`
- `\label{sh-sec:coarse-strong-hyperbolicity}`:
  `Metric.IsCoarselyStronglyHyperbolicWith`,
  `Metric.IsStronglyHyperbolicWith.isCoarselyStronglyHyperbolicWith_zero`
- `\label{sh-sec:stable-translation-length}`:
  `Metric.stableTranslationLengthAt`, `Metric.stableTranslationLength`,
  `Metric.tendsto_dist_pow_div_stableTranslationLengthAt`,
  `Metric.stableTranslationLengthAt_eq`, `Metric.stableTranslationLength_zpow`,
  `Metric.stableTranslationLength_le_translationLength`
- `\label{sh-sec:examples}`:
  `Metric.isStronglyHyperbolicWith_real`,
  `Metric.not_isStronglyHyperbolic_euclideanSpace_fin_two`
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### 1. Visual Metametric -/

section VisualMetametric

variable {X : Type*} [PseudoMetricSpace X]

/-- The visual metametric $\rho_o(x, y) = \exp(-(x \mid y)_o)$ based at $o \in X$. -/
noncomputable def visualMetametric (o x y : X) : ℝ :=
  Real.exp (-gromovProduct o x y)

/-- Equational unfolding of `Metric.visualMetametric`. -/
theorem visualMetametric_def (o x y : X) :
    visualMetametric o x y = Real.exp (-gromovProduct o x y) := by
  rfl

/-- The visual metametric is strictly positive everywhere. -/
theorem visualMetametric_pos (o x y : X) : 0 < visualMetametric o x y :=
  Real.exp_pos _

/-- The visual metametric is nonnegative everywhere. -/
theorem visualMetametric_nonneg (o x y : X) : 0 ≤ visualMetametric o x y :=
  (visualMetametric_pos o x y).le

/-- Symmetry of the visual metametric in its two arguments. -/
theorem visualMetametric_comm (o x y : X) :
    visualMetametric o x y = visualMetametric o y x := by
  rw [visualMetametric_def, visualMetametric_def, gromovProduct_comm]

/-- The visual metametric is bounded above by $1$. -/
theorem visualMetametric_le_one (o x y : X) : visualMetametric o x y ≤ 1 := by
  rw [visualMetametric_def, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (gromovProduct_nonneg o x y))

/-- The visual metametric on the diagonal equals $\exp(-d(o, x))$. -/
@[simp]
theorem visualMetametric_self (o x : X) :
    visualMetametric o x x = Real.exp (-dist o x) := by
  rw [visualMetametric_def, gromovProduct_self]

/-- The visual metametric equals $1$ when the first argument is the basepoint. -/
@[simp]
theorem visualMetametric_self_left (o x : X) : visualMetametric o o x = 1 := by
  rw [visualMetametric_def, gromovProduct_self_left, neg_zero, Real.exp_zero]

/-- The visual metametric equals $1$ when the second argument is the basepoint. -/
@[simp]
theorem visualMetametric_self_right (o x : X) : visualMetametric o x o = 1 := by
  rw [visualMetametric_def, gromovProduct_self_right, neg_zero, Real.exp_zero]

/-- Real powers of the visual metametric satisfy
$\rho_o(x, y)^{\varepsilon} = \exp(-\varepsilon (x \mid y)_o)$. -/
theorem visualMetametric_rpow (o x y : X) (ε : ℝ) :
    visualMetametric o x y ^ ε = Real.exp (-ε * gromovProduct o x y) := by
  rw [visualMetametric_def, ← Real.exp_mul]
  congr 1
  ring

end VisualMetametric

end Metric

namespace Isometry

/-- Every isometry preserves the visual metametric. -/
theorem visualMetametric_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (o x y : X) :
    Metric.visualMetametric (f o) (f x) (f y) = Metric.visualMetametric o x y := by
  rw [Metric.visualMetametric_def, Metric.visualMetametric_def, hf.gromovProduct_eq]

end Isometry

namespace IsometryEquiv

/-- Every isometric equivalence preserves the visual metametric. -/
@[simp]
theorem visualMetametric_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (o x y : X) :
    Metric.visualMetametric (e o) (e x) (e y) = Metric.visualMetametric o x y :=
  e.isometry.visualMetametric_eq o x y

end IsometryEquiv

namespace Metric

/-! ### 2. Metric Cross-Ratio -/

section MetricCrossRatio

variable {X : Type*} [PseudoMetricSpace X]

/-- The metric cross-ratio of four points $x, x', y, y' \in X$, defined by
$[x, x'; y, y'] = \exp((d(x, x') + d(y, y') - d(x, y') - d(y, x')) / 2)$. -/
noncomputable def metricCrossRatio (x x' y y' : X) : ℝ :=
  Real.exp ((dist x x' + dist y y' - dist x y' - dist y x') / 2)

/-- Equational unfolding of `Metric.metricCrossRatio`. -/
theorem metricCrossRatio_def (x x' y y' : X) :
    metricCrossRatio x x' y y' =
      Real.exp ((dist x x' + dist y y' - dist x y' - dist y x') / 2) := by
  rfl

/-- The metric cross-ratio is strictly positive. -/
theorem metricCrossRatio_pos (x x' y y' : X) : 0 < metricCrossRatio x x' y y' :=
  Real.exp_pos _

/-- The metric cross-ratio is nonnegative. -/
theorem metricCrossRatio_nonneg (x x' y y' : X) : 0 ≤ metricCrossRatio x x' y y' :=
  (metricCrossRatio_pos x x' y y').le

/-- The metric cross-ratio equals the cross-ratio of visual metametrics with respect to any
basepoint $o \in X$. -/
theorem metricCrossRatio_eq_visualMetametric_div (o x x' y y' : X) :
    metricCrossRatio x x' y y' =
      (visualMetametric o x x' * visualMetametric o y y') /
        (visualMetametric o x y' * visualMetametric o y x') := by
  rw [metricCrossRatio_def, visualMetametric_def, visualMetametric_def, visualMetametric_def,
    visualMetametric_def, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  simp only [gromovProduct_eq]
  ring

/-- Swapping the two pairs leaves the metric cross-ratio unchanged:
$[x, x'; y, y'] = [y, y'; x, x']$. -/
theorem metricCrossRatio_swap_pairs (x x' y y' : X) :
    metricCrossRatio x x' y y' = metricCrossRatio y y' x x' := by
  rw [metricCrossRatio_def, metricCrossRatio_def]
  congr 1
  ring

/-- Reversing both pairs leaves the metric cross-ratio unchanged:
$[x, x'; y, y'] = [x', x; y', y]$. -/
theorem metricCrossRatio_reverse_both (x x' y y' : X) :
    metricCrossRatio x x' y y' = metricCrossRatio x' x y' y := by
  rw [metricCrossRatio_def, metricCrossRatio_def, dist_comm x' x, dist_comm y' y,
    dist_comm x' y, dist_comm y' x]
  congr 1
  ring

/-- Swapping the first entries of the two pairs inverts the metric cross-ratio:
$[x, x'; y, y'] = [y, x'; x, y']^{-1}$. -/
theorem metricCrossRatio_invert_left (x x' y y' : X) :
    metricCrossRatio x x' y y' = (metricCrossRatio y x' x y')⁻¹ := by
  rw [metricCrossRatio_def, metricCrossRatio_def, ← Real.exp_neg]
  congr 1
  ring

/-- Swapping the middle entries inverts the metric cross-ratio:
$[x, x'; y, y'] = [x, y'; y, x']^{-1}$. -/
theorem metricCrossRatio_invert_right (x x' y y' : X) :
    metricCrossRatio x x' y y' = (metricCrossRatio x y' y x')⁻¹ := by
  rw [metricCrossRatio_def, metricCrossRatio_def, ← Real.exp_neg]
  congr 1
  ring

/-- Multiplicative cocycle identity for the metric cross-ratio:
$[x, y; x', y'] = [x, y; x'', y'] \cdot [x'', y; x', y']$. -/
theorem metricCrossRatio_cocycle (x y x' x'' y' : X) :
    metricCrossRatio x y x' y' =
      metricCrossRatio x y x'' y' * metricCrossRatio x'' y x' y' := by
  rw [metricCrossRatio_def, metricCrossRatio_def, metricCrossRatio_def, ← Real.exp_add]
  congr 1
  ring

end MetricCrossRatio

end Metric

namespace Isometry

/-- Every isometry preserves the metric cross-ratio. -/
theorem metricCrossRatio_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (x x' y y' : X) :
    Metric.metricCrossRatio (f x) (f x') (f y) (f y') = Metric.metricCrossRatio x x' y y' := by
  simp only [Metric.metricCrossRatio_def, hf.dist_eq]

end Isometry

namespace IsometryEquiv

/-- Every isometric equivalence preserves the metric cross-ratio. -/
@[simp]
theorem metricCrossRatio_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (x x' y y' : X) :
    Metric.metricCrossRatio (e x) (e x') (e y) (e y') = Metric.metricCrossRatio x x' y y' :=
  e.isometry.metricCrossRatio_eq x x' y y'

end IsometryEquiv

namespace Metric

/-! ### 3. Strongly $\varepsilon$-Hyperbolic Spaces -/

section StronglyHyperbolic

/-- A pseudometric space $X$ is strongly $\varepsilon$-hyperbolic (in the sense of Nica and
Špakula) if $\varepsilon > 0$ and the $\varepsilon$-th power of the visual metametric satisfies the
triangle inequality at every basepoint $o \in X$. -/
def IsStronglyHyperbolicWith (ε : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 < ε ∧ ∀ o x y z : X,
    visualMetametric o x z ^ ε ≤ visualMetametric o x y ^ ε + visualMetametric o y z ^ ε

/-- Equational unfolding of `Metric.IsStronglyHyperbolicWith`. -/
theorem isStronglyHyperbolicWith_def (ε : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsStronglyHyperbolicWith ε X =
      (0 < ε ∧ ∀ o x y z : X,
        visualMetametric o x z ^ ε ≤ visualMetametric o x y ^ ε + visualMetametric o y z ^ ε) := by
  rfl

/-- A pseudometric space $X$ is strongly hyperbolic if it is strongly $\varepsilon$-hyperbolic for
some $\varepsilon > 0$. -/
class IsStronglyHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a strong hyperbolicity parameter $\varepsilon > 0$. -/
  exists_isStronglyHyperbolicWith : ∃ ε : ℝ, IsStronglyHyperbolicWith ε X

variable {ε : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- Logical characterization of `Metric.IsStronglyHyperbolicWith`. -/
@[simp, grind =]
theorem isStronglyHyperbolicWith_iff :
    IsStronglyHyperbolicWith ε X ↔
      0 < ε ∧ ∀ o x y z : X,
        visualMetametric o x z ^ ε ≤ visualMetametric o x y ^ ε + visualMetametric o y z ^ ε :=
  Iff.rfl

variable (X) in
/-- A pseudometric space $X$ is strongly hyperbolic if and only if it is strongly
$\varepsilon$-hyperbolic for some $\varepsilon \in \mathbb{R}$. -/
theorem isStronglyHyperbolic_iff :
    IsStronglyHyperbolic X ↔ ∃ ε : ℝ, IsStronglyHyperbolicWith ε X :=
  ⟨fun h ↦ h.exists_isStronglyHyperbolicWith, fun h ↦ ⟨h⟩⟩

/-- The parameter $\varepsilon$ of a strongly $\varepsilon$-hyperbolic space is strictly
positive. -/
theorem IsStronglyHyperbolicWith.pos (h : IsStronglyHyperbolicWith ε X) : 0 < ε :=
  h.1

/-- The triangle inequality for $\rho_o^{\varepsilon}$ in a strongly $\varepsilon$-hyperbolic
space. -/
theorem IsStronglyHyperbolicWith.triangle (h : IsStronglyHyperbolicWith ε X) (o x y z : X) :
    visualMetametric o x z ^ ε ≤ visualMetametric o x y ^ ε + visualMetametric o y z ^ ε :=
  h.2 o x y z

private lemma rpow_add_le_add_rpow_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    by_cases hp : p = 0
    · subst hp; norm_num
    · simp [Real.zero_rpow hp]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hpow_pos : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hab_pos p
    have ha_le : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hb_le : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have ha_pow : a / (a + b) ≤ (a / (a + b)) ^ p :=
      (Real.rpow_one (a / (a + b))).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hab_pos.le) ha_le hp0 hp1)
    have hb_pow : b / (a + b) ≤ (b / (a + b)) ^ p :=
      (Real.rpow_one (b / (a + b))).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hab_pos.le) hb_le hp0 hp1)
    have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab]
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
      one_le_div hpow_pos] at hsum
    exact hsum

/-- Strong $\varepsilon$-hyperbolicity is equivalent to the exponential four-point Ptolemy
inequality
$\exp(\frac{\varepsilon}{2}(d(x, x') + d(y, y'))) \le
 \exp(\frac{\varepsilon}{2}(d(x, y') + d(y, x'))) +
 \exp(\frac{\varepsilon}{2}(d(x, y) + d(x', y')))$. -/
theorem isStronglyHyperbolicWith_iff_ptolemy_exp :
    IsStronglyHyperbolicWith ε X ↔
      0 < ε ∧ ∀ x x' y y' : X,
        Real.exp (ε / 2 * (dist x x' + dist y y')) ≤
          Real.exp (ε / 2 * (dist x y' + dist y x')) +
          Real.exp (ε / 2 * (dist x y + dist x' y')) := by
  constructor
  · rintro ⟨hε, htri⟩
    refine ⟨hε, fun x x' y y' ↦ ?_⟩
    have h := htri y x y' x'
    simp only [visualMetametric_rpow, gromovProduct_eq] at h
    have hpos : 0 < Real.exp (ε / 2 * (dist y x + dist y x' + dist y y')) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_add (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hmul
    have hL : Real.exp (ε / 2 * (dist y x + dist y x' + dist y y') +
        -ε * ((dist y x + dist y x' - dist x x') / 2)) =
        Real.exp (ε / 2 * (dist x x' + dist y y')) := by congr 1; ring
    have hR1 : Real.exp (ε / 2 * (dist y x + dist y x' + dist y y') +
        -ε * ((dist y x + dist y y' - dist x y') / 2)) =
        Real.exp (ε / 2 * (dist x y' + dist y x')) := by congr 1; ring
    have hR2 : Real.exp (ε / 2 * (dist y x + dist y x' + dist y y') +
        -ε * ((dist y y' + dist y x' - dist y' x') / 2)) =
        Real.exp (ε / 2 * (dist x y + dist x' y')) := by
      congr 1; rw [dist_comm y x, dist_comm y' x']; ring
    rwa [hL, hR1, hR2] at hmul
  · rintro ⟨hε, hpt⟩
    refine ⟨hε, fun o x y z ↦ ?_⟩
    have h := hpt x z o y
    have hpos : 0 < Real.exp (-(ε / 2 * (dist o x + dist o y + dist o z))) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_add (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hmul
    simp only [visualMetametric_rpow, gromovProduct_eq]
    have hL : Real.exp (-(ε / 2 * (dist o x + dist o y + dist o z)) +
        ε / 2 * (dist x z + dist o y)) =
        Real.exp (-ε * ((dist o x + dist o z - dist x z) / 2)) := by congr 1; ring
    have hR1 : Real.exp (-(ε / 2 * (dist o x + dist o y + dist o z)) +
        ε / 2 * (dist x y + dist o z)) =
        Real.exp (-ε * ((dist o x + dist o y - dist x y) / 2)) := by congr 1; ring
    have hR2 : Real.exp (-(ε / 2 * (dist o x + dist o y + dist o z)) +
        ε / 2 * (dist x o + dist z y)) =
        Real.exp (-ε * ((dist o y + dist o z - dist y z) / 2)) := by
      congr 1; rw [dist_comm x o, dist_comm z y]; ring
    rwa [hL, hR1, hR2] at hmul

/-- Strong $\varepsilon$-hyperbolicity is equivalent to the visual Ptolemy inequality for
$\rho_o^{\varepsilon}$ at every basepoint $o \in X$. -/
theorem isStronglyHyperbolicWith_iff_ptolemy_visual :
    IsStronglyHyperbolicWith ε X ↔
      0 < ε ∧ ∀ o x x' y y' : X,
        visualMetametric o x x' ^ ε * visualMetametric o y y' ^ ε ≤
          visualMetametric o x y' ^ ε * visualMetametric o y x' ^ ε +
          visualMetametric o x y ^ ε * visualMetametric o x' y' ^ ε := by
  rw [isStronglyHyperbolicWith_iff_ptolemy_exp]
  constructor
  · rintro ⟨hε, hpt⟩
    refine ⟨hε, fun o x x' y y' ↦ ?_⟩
    have h := hpt x x' y y'
    have hpos : 0 < Real.exp (-(ε / 2 * (dist o x + dist o x' + dist o y + dist o y'))) :=
      Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_add (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hmul
    simp only [visualMetametric_rpow, ← Real.exp_add, gromovProduct_eq]
    have hL : Real.exp (-(ε / 2 * (dist o x + dist o x' + dist o y + dist o y')) +
        ε / 2 * (dist x x' + dist y y')) =
        Real.exp (-ε * ((dist o x + dist o x' - dist x x') / 2) +
          -ε * ((dist o y + dist o y' - dist y y') / 2)) := by congr 1; ring
    have hR1 : Real.exp (-(ε / 2 * (dist o x + dist o x' + dist o y + dist o y')) +
        ε / 2 * (dist x y' + dist y x')) =
        Real.exp (-ε * ((dist o x + dist o y' - dist x y') / 2) +
          -ε * ((dist o y + dist o x' - dist y x') / 2)) := by congr 1; ring
    have hR2 : Real.exp (-(ε / 2 * (dist o x + dist o x' + dist o y + dist o y')) +
        ε / 2 * (dist x y + dist x' y')) =
        Real.exp (-ε * ((dist o x + dist o y - dist x y) / 2) +
          -ε * ((dist o x' + dist o y' - dist x' y') / 2)) := by congr 1; ring
    rwa [hL, hR1, hR2] at hmul
  · rintro ⟨hε, hvis⟩
    refine ⟨hε, fun x x' y y' ↦ ?_⟩
    have h := hvis x x x' y y'
    simp only [visualMetametric_rpow, ← Real.exp_add, gromovProduct_eq] at h
    have hpos : 0 < Real.exp (ε / 2 * (dist x x + dist x x' + dist x y + dist x y')) :=
      Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_add (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hmul
    have hL : Real.exp (ε / 2 * (dist x x + dist x x' + dist x y + dist x y') +
        (-ε * ((dist x x + dist x x' - dist x x') / 2) +
          -ε * ((dist x y + dist x y' - dist y y') / 2))) =
        Real.exp (ε / 2 * (dist x x' + dist y y')) := by congr 1; ring
    have hR1 : Real.exp (ε / 2 * (dist x x + dist x x' + dist x y + dist x y') +
        (-ε * ((dist x x + dist x y' - dist x y') / 2) +
          -ε * ((dist x y + dist x x' - dist y x') / 2))) =
        Real.exp (ε / 2 * (dist x y' + dist y x')) := by congr 1; ring
    have hR2 : Real.exp (ε / 2 * (dist x x + dist x x' + dist x y + dist x y') +
        (-ε * ((dist x x + dist x y - dist x y) / 2) +
          -ε * ((dist x x' + dist x y' - dist x' y') / 2))) =
        Real.exp (ε / 2 * (dist x y + dist x' y')) := by congr 1; ring
    rwa [hL, hR1, hR2] at hmul

/-- Strong $\varepsilon$-hyperbolicity is equivalent to the metric cross-ratio inequality
$1 \le [x, x'; y, y']^{-\varepsilon} + [x, x'; y', y]^{-\varepsilon}$ for all
$x, x', y, y' \in X$. -/
theorem isStronglyHyperbolicWith_iff_metricCrossRatio :
    IsStronglyHyperbolicWith ε X ↔
      0 < ε ∧ ∀ x x' y y' : X,
        1 ≤ metricCrossRatio x x' y y' ^ (-ε) + metricCrossRatio x x' y' y ^ (-ε) := by
  rw [isStronglyHyperbolicWith_iff_ptolemy_exp]
  refine and_congr_right fun _ ↦ forall₄_congr fun x x' y y' ↦ ?_
  have hpos : 0 < Real.exp (ε / 2 * (dist x x' + dist y y')) := Real.exp_pos _
  have h1 : Real.exp (ε / 2 * (dist x x' + dist y y')) * metricCrossRatio x x' y y' ^ (-ε) =
      Real.exp (ε / 2 * (dist x y' + dist y x')) := by
    rw [metricCrossRatio_def, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (ε / 2 * (dist x x' + dist y y')) * metricCrossRatio x x' y' y ^ (-ε) =
      Real.exp (ε / 2 * (dist x y + dist x' y')) := by
    rw [metricCrossRatio_def, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    rw [dist_comm y' y, dist_comm y' x']
    ring
  constructor
  · intro h
    have hmul : Real.exp (ε / 2 * (dist x x' + dist y y')) * 1 ≤
        Real.exp (ε / 2 * (dist x x' + dist y y')) *
          (metricCrossRatio x x' y y' ^ (-ε) + metricCrossRatio x x' y' y ^ (-ε)) := by
      rw [mul_one, mul_add (Real.exp _), h1, h2]
      exact h
    exact le_of_mul_le_mul_left hmul hpos
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_one, mul_add (Real.exp _), h1, h2] at hmul
    exact hmul

/-- Every strongly $\varepsilon$-hyperbolic space is Gromov $(\log 2 / \varepsilon)$-hyperbolic. -/
theorem IsStronglyHyperbolicWith.isGromovHyperbolicWith (h : IsStronglyHyperbolicWith ε X) :
    IsGromovHyperbolicWith (Real.log 2 / ε) X := by
  have hε : 0 < ε := h.pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨div_nonneg hlog hε.le, fun w x y z ↦ ?_⟩
  have htri := h.triangle w x y z
  simp only [visualMetametric_rpow] at htri
  set m := min (gromovProduct w x y) (gromovProduct w y z)
  have hm₁ : -ε * gromovProduct w x y ≤ -ε * m := by
    have := min_le_left (gromovProduct w x y) (gromovProduct w y z)
    nlinarith
  have hm₂ : -ε * gromovProduct w y z ≤ -ε * m := by
    have := min_le_right (gromovProduct w x y) (gromovProduct w y z)
    nlinarith
  have hexp : Real.exp (-ε * gromovProduct w x z) ≤ Real.exp (Real.log 2 - ε * m) := by
    calc Real.exp (-ε * gromovProduct w x z)
        ≤ Real.exp (-ε * gromovProduct w x y) + Real.exp (-ε * gromovProduct w y z) := htri
      _ ≤ Real.exp (-ε * m) + Real.exp (-ε * m) :=
          add_le_add (Real.exp_le_exp.mpr hm₁) (Real.exp_le_exp.mpr hm₂)
      _ = 2 * Real.exp (-ε * m) := by ring
      _ = Real.exp (Real.log 2) * Real.exp (-ε * m) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (Real.log 2 - ε * m) := by rw [← Real.exp_add]; congr 1; ring
  have hlin : -ε * gromovProduct w x z ≤ Real.log 2 - ε * m := Real.exp_le_exp.mp hexp
  have hdiv : ε * (m - Real.log 2 / ε) ≤ ε * gromovProduct w x z := by
    have : ε * (m - Real.log 2 / ε) = ε * m - Real.log 2 := by
      rw [mul_sub, mul_div_cancel₀ _ hε.ne']
    linarith
  exact le_of_mul_le_mul_left hdiv hε

/-- Every strongly $\varepsilon$-hyperbolic space is strongly hyperbolic. -/
theorem IsStronglyHyperbolicWith.isStronglyHyperbolic (h : IsStronglyHyperbolicWith ε X) :
    IsStronglyHyperbolic X :=
  ⟨⟨ε, h⟩⟩

/-- Every strongly $\varepsilon$-hyperbolic space is Gromov hyperbolic. -/
theorem IsStronglyHyperbolicWith.isGromovHyperbolic (h : IsStronglyHyperbolicWith ε X) :
    IsGromovHyperbolic X :=
  h.isGromovHyperbolicWith.isGromovHyperbolic

/-- Every strongly hyperbolic space is Gromov hyperbolic. -/
theorem IsStronglyHyperbolic.isGromovHyperbolic [h : IsStronglyHyperbolic X] :
    IsGromovHyperbolic X := by
  rcases h.exists_isStronglyHyperbolicWith with ⟨ε, hε⟩
  exact hε.isGromovHyperbolic

/-- Antitonicity in the parameter: if $X$ is strongly $\varepsilon$-hyperbolic and
$0 < \varepsilon' \le \varepsilon$, then $X$ is strongly $\varepsilon'$-hyperbolic. -/
theorem IsStronglyHyperbolicWith.anti {ε' : ℝ} (h : IsStronglyHyperbolicWith ε X)
    (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsStronglyHyperbolicWith ε' X := by
  refine ⟨hε', fun o x y z ↦ ?_⟩
  have hε : 0 < ε := h.pos
  have hp0 : 0 ≤ ε' / ε := div_nonneg hε'.le hε.le
  have hp1 : ε' / ε ≤ 1 := (div_le_one hε).mpr hle
  have hpow (a b : X) : (visualMetametric o a b ^ ε) ^ (ε' / ε) = visualMetametric o a b ^ ε' := by
    rw [← Real.rpow_mul (visualMetametric_nonneg o a b), mul_div_cancel₀ _ hε.ne']
  calc visualMetametric o x z ^ ε'
      = (visualMetametric o x z ^ ε) ^ (ε' / ε) := (hpow x z).symm
    _ ≤ (visualMetametric o x y ^ ε + visualMetametric o y z ^ ε) ^ (ε' / ε) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (visualMetametric_nonneg o x z) ε)
          (h.triangle o x y z) hp0
    _ ≤ (visualMetametric o x y ^ ε) ^ (ε' / ε) + (visualMetametric o y z ^ ε) ^ (ε' / ε) :=
        rpow_add_le_add_rpow_of_le_one
          (Real.rpow_nonneg (visualMetametric_nonneg o x y) ε)
          (Real.rpow_nonneg (visualMetametric_nonneg o y z) ε) hp0 hp1
    _ = visualMetametric o x y ^ ε' + visualMetametric o y z ^ ε' := by
        rw [hpow x y, hpow y z]

/-- Every $0$-hyperbolic space (satisfying the four-point condition) is strongly
$\varepsilon$-hyperbolic for every $\varepsilon > 0$. -/
theorem FourPointCondition.isStronglyHyperbolicWith (hX : FourPointCondition X) (hε : 0 < ε) :
    IsStronglyHyperbolicWith ε X := by
  have h0 : IsGromovHyperbolicWith 0 X :=
    (fourPointCondition_iff_isGromovHyperbolicWith_zero X).mp hX
  refine ⟨hε, fun o x y z ↦ ?_⟩
  have hgp : min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x z := by
    simpa only [sub_zero] using h0.le_gromovProduct o x y z
  simp only [visualMetametric_rpow]
  rcases le_total (gromovProduct o x y) (gromovProduct o y z) with hle | hle
  · rw [min_eq_left hle] at hgp
    have h1 : Real.exp (-ε * gromovProduct o x z) ≤ Real.exp (-ε * gromovProduct o x y) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-ε * gromovProduct o y z)]
  · rw [min_eq_right hle] at hgp
    have h2 : Real.exp (-ε * gromovProduct o x z) ≤ Real.exp (-ε * gromovProduct o y z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-ε * gromovProduct o x y)]

/-- Every $0$-hyperbolic space (satisfying the four-point condition) is strongly hyperbolic. -/
theorem FourPointCondition.isStronglyHyperbolic (hX : FourPointCondition X) :
    IsStronglyHyperbolic X :=
  (hX.isStronglyHyperbolicWith one_pos).isStronglyHyperbolic

end StronglyHyperbolic

end Metric

namespace Isometry

/-- An isometry pulls strong $\varepsilon$-hyperbolicity back from the codomain to the domain. -/
theorem isStronglyHyperbolicWith {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {f : X → Y} (hf : Isometry f) (hY : Metric.IsStronglyHyperbolicWith ε Y) :
    Metric.IsStronglyHyperbolicWith ε X :=
  ⟨hY.pos, fun o x y z ↦ by
    simpa only [hf.visualMetametric_eq] using hY.triangle (f o) (f x) (f y) (f z)⟩

/-- An isometry into a strongly hyperbolic space makes the domain strongly hyperbolic. -/
theorem isStronglyHyperbolic {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [hY : Metric.IsStronglyHyperbolic Y] {f : X → Y} (hf : Isometry f) :
    Metric.IsStronglyHyperbolic X := by
  rcases hY.exists_isStronglyHyperbolicWith with ⟨ε, hε⟩
  exact ⟨⟨ε, hf.isStronglyHyperbolicWith hε⟩⟩

end Isometry

namespace IsometryEquiv

/-- Isometric equivalences preserve strong $\varepsilon$-hyperbolicity with the same parameter. -/
theorem isStronglyHyperbolicWith_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} (e : X ≃ᵢ Y) :
    Metric.IsStronglyHyperbolicWith ε X ↔ Metric.IsStronglyHyperbolicWith ε Y :=
  ⟨e.symm.isometry.isStronglyHyperbolicWith, e.isometry.isStronglyHyperbolicWith⟩

/-- Isometric equivalences preserve qualitative strong hyperbolicity. -/
theorem isStronglyHyperbolic_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) :
    Metric.IsStronglyHyperbolic X ↔ Metric.IsStronglyHyperbolic Y :=
  ⟨fun hX ↦ @Isometry.isStronglyHyperbolic Y X _ _ hX _ e.symm.isometry,
    fun hY ↦ @Isometry.isStronglyHyperbolic X Y _ _ hY _ e.isometry⟩

end IsometryEquiv

namespace Metric

/-- Every subspace of a strongly $\varepsilon$-hyperbolic space is strongly
$\varepsilon$-hyperbolic. -/
theorem IsStronglyHyperbolicWith.subtype {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    (h : IsStronglyHyperbolicWith ε X) (p : X → Prop) :
    IsStronglyHyperbolicWith ε (Subtype p) :=
  isometry_subtype_coe.isStronglyHyperbolicWith h

end Metric

namespace Subtype

/-- Every subspace of a strongly hyperbolic pseudometric space is strongly hyperbolic. -/
instance instIsStronglyHyperbolic {X : Type*} [PseudoMetricSpace X]
    [Metric.IsStronglyHyperbolic X] (p : X → Prop) :
    Metric.IsStronglyHyperbolic (Subtype p) :=
  isometry_subtype_coe.isStronglyHyperbolic

end Subtype

namespace ULift

/-- Lifting a strongly hyperbolic pseudometric space to a higher universe preserves strong
hyperbolicity. -/
instance instIsStronglyHyperbolic {X : Type*} [PseudoMetricSpace X]
    [Metric.IsStronglyHyperbolic X] :
    Metric.IsStronglyHyperbolic (ULift X) :=
  (Isometry.of_dist_eq (f := ULift.down) fun _ _ ↦ rfl).isStronglyHyperbolic

end ULift

namespace Metric

/-! ### 4. Coarsely Strongly Hyperbolic Spaces -/

section CoarselyStronglyHyperbolic

/-- A pseudometric space $X$ is coarsely strongly $(\varepsilon, C)$-hyperbolic (in the sense of
Miao and Schroeder) if $\varepsilon > 0$ and every four-tuple satisfies the exponential Ptolemy
inequality up to an error term $C \exp(\frac{\varepsilon}{2} M)$, where $M$ is the diameter of
the four-point subset. -/
def IsCoarselyStronglyHyperbolicWith (ε C : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 < ε ∧ ∀ x₁ x₂ x₃ x₄ : X,
    let M := max (max (dist x₁ x₂) (dist x₁ x₃))
      (max (max (dist x₁ x₄) (dist x₂ x₃)) (max (dist x₂ x₄) (dist x₃ x₄)))
    Real.exp (ε / 2 * (dist x₁ x₃ + dist x₂ x₄)) ≤
      Real.exp (ε / 2 * (dist x₁ x₂ + dist x₃ x₄)) +
      Real.exp (ε / 2 * (dist x₁ x₄ + dist x₂ x₃)) +
      C * Real.exp (ε / 2 * M)

/-- Equational unfolding of `Metric.IsCoarselyStronglyHyperbolicWith`. -/
theorem isCoarselyStronglyHyperbolicWith_def (ε C : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsCoarselyStronglyHyperbolicWith ε C X =
      (0 < ε ∧ ∀ x₁ x₂ x₃ x₄ : X,
        let M := max (max (dist x₁ x₂) (dist x₁ x₃))
          (max (max (dist x₁ x₄) (dist x₂ x₃)) (max (dist x₂ x₄) (dist x₃ x₄)))
        Real.exp (ε / 2 * (dist x₁ x₃ + dist x₂ x₄)) ≤
          Real.exp (ε / 2 * (dist x₁ x₂ + dist x₃ x₄)) +
          Real.exp (ε / 2 * (dist x₁ x₄ + dist x₂ x₃)) +
          C * Real.exp (ε / 2 * M)) := by
  rfl

variable {ε C C' : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- Logical characterization of `Metric.IsCoarselyStronglyHyperbolicWith`. -/
@[simp, grind =]
theorem isCoarselyStronglyHyperbolicWith_iff :
    IsCoarselyStronglyHyperbolicWith ε C X ↔
      0 < ε ∧ ∀ x₁ x₂ x₃ x₄ : X,
        let M := max (max (dist x₁ x₂) (dist x₁ x₃))
          (max (max (dist x₁ x₄) (dist x₂ x₃)) (max (dist x₂ x₄) (dist x₃ x₄)))
        Real.exp (ε / 2 * (dist x₁ x₃ + dist x₂ x₄)) ≤
          Real.exp (ε / 2 * (dist x₁ x₂ + dist x₃ x₄)) +
          Real.exp (ε / 2 * (dist x₁ x₄ + dist x₂ x₃)) +
          C * Real.exp (ε / 2 * M) :=
  Iff.rfl

/-- Every strongly $\varepsilon$-hyperbolic space is coarsely strongly
$(\varepsilon, 0)$-hyperbolic. -/
theorem IsStronglyHyperbolicWith.isCoarselyStronglyHyperbolicWith_zero
    (h : IsStronglyHyperbolicWith ε X) :
    IsCoarselyStronglyHyperbolicWith ε 0 X := by
  rcases isStronglyHyperbolicWith_iff_ptolemy_exp.mp h with ⟨hε, hpt⟩
  refine ⟨hε, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
  dsimp only
  rw [zero_mul, add_zero, add_comm (Real.exp (ε / 2 * (dist x₁ x₂ + dist x₃ x₄)))]
  exact hpt x₁ x₃ x₂ x₄

/-- Coarse strong hyperbolicity is monotone in the additive error constant $C$. -/
theorem IsCoarselyStronglyHyperbolicWith.mono_const (h : IsCoarselyStronglyHyperbolicWith ε C X)
    (hC : C ≤ C') :
    IsCoarselyStronglyHyperbolicWith ε C' X := by
  refine ⟨h.1, fun x₁ x₂ x₃ x₄ ↦ (h.2 x₁ x₂ x₃ x₄).trans ?_⟩
  gcongr

end CoarselyStronglyHyperbolic

/-! ### 5. Stable Translation Length -/

section StableTranslationLength

variable {X : Type*} [PseudoMetricSpace X]

private lemma subadditive_dist_pow (o : X) (g : X ≃ᵢ X) :
    Subadditive (fun n : ℕ ↦ dist o ((g ^ n) o)) := by
  intro m n
  calc dist o ((g ^ (m + n)) o)
      = dist o ((g ^ m) ((g ^ n) o)) := by rw [pow_add]; rfl
    _ ≤ dist o ((g ^ m) o) + dist ((g ^ m) o) ((g ^ m) ((g ^ n) o)) := dist_triangle _ _ _
    _ = dist o ((g ^ m) o) + dist o ((g ^ n) o) := by rw [(g ^ m).dist_eq]

private lemma bddBelow_range_dist_pow_div_pnat (o : X) (g : X ≃ᵢ X) :
    BddBelow (range fun n : ℕ+ ↦ dist o ((g ^ (n : ℕ)) o) / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

private lemma bddBelow_range_dist_pow_div_nat (o : X) (g : X ≃ᵢ X) :
    BddBelow (range fun n : ℕ ↦ dist o ((g ^ n) o) / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

/-- The stable translation length of a self-isometry $g : X \simeq_i X$ computed at basepoint
$o \in X$, defined by $\inf_{n \in \mathbb{N}_+} d(o, g^n o) / n$. -/
noncomputable def stableTranslationLengthAt (o : X) (g : X ≃ᵢ X) : ℝ :=
  sInf (range fun n : ℕ+ ↦ dist o ((g ^ (n : ℕ)) o) / (n : ℝ))

/-- Equational unfolding of `Metric.stableTranslationLengthAt`. -/
theorem stableTranslationLengthAt_def (o : X) (g : X ≃ᵢ X) :
    stableTranslationLengthAt o g =
      sInf (range fun n : ℕ+ ↦ dist o ((g ^ (n : ℕ)) o) / (n : ℝ)) := by
  rfl

/-- The basepoint stable translation length is nonnegative. -/
theorem stableTranslationLengthAt_nonneg (o : X) (g : X ≃ᵢ X) :
    0 ≤ stableTranslationLengthAt o g :=
  Real.sInf_nonneg <| by rintro _ ⟨n, rfl⟩; positivity

/-- For every positive integer $n$, the stable translation length at $o$ is at most
$d(o, g^n o) / n$. -/
theorem stableTranslationLengthAt_le_div (o : X) (g : X ≃ᵢ X) {n : ℕ} (hn : 0 < n) :
    stableTranslationLengthAt o g ≤ dist o ((g ^ n) o) / (n : ℝ) :=
  csInf_le (bddBelow_range_dist_pow_div_pnat o g) ⟨⟨n, hn⟩, rfl⟩

/-- Fekete's convergence theorem for the stable translation length:
$d(o, g^n o) / n \to \ell(o, g)$ as $n \to \infty$. -/
theorem tendsto_dist_pow_div_stableTranslationLengthAt (o : X) (g : X ≃ᵢ X) :
    Tendsto (fun n : ℕ ↦ dist o ((g ^ n) o) / (n : ℝ)) atTop
      (𝓝 (stableTranslationLengthAt o g)) := by
  have hsub := subadditive_dist_pow o g
  have hbdd := bddBelow_range_dist_pow_div_nat o g
  have htend := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = stableTranslationLengthAt o g := by
    apply le_antisymm
    · refine le_csInf ⟨dist o ((g ^ (1 : ℕ)) o) / ((1 : ℕ+) : ℝ), 1, rfl⟩ ?_
      rintro _ ⟨n, rfl⟩
      exact hsub.lim_le_div hbdd n.ne_zero
    · refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact stableTranslationLengthAt_le_div o g hn
  rwa [hlim_eq] at htend

/-- The stable translation length at a basepoint is independent of the choice of basepoint. -/
theorem stableTranslationLengthAt_eq (o o' : X) (g : X ≃ᵢ X) :
    stableTranslationLengthAt o g = stableTranslationLengthAt o' g := by
  have hle (a b : X) : stableTranslationLengthAt a g ≤ stableTranslationLengthAt b g := by
    have h1 := tendsto_dist_pow_div_stableTranslationLengthAt a g
    have h2 : Tendsto (fun n : ℕ ↦ dist b ((g ^ n) b) / (n : ℝ) + 2 * dist a b / (n : ℝ))
        atTop (𝓝 (stableTranslationLengthAt b g + 0)) :=
      (tendsto_dist_pow_div_stableTranslationLengthAt b g).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htri : dist a ((g ^ n) a) ≤ dist b ((g ^ n) b) + 2 * dist a b := by
      have hA := dist_triangle a b ((g ^ n) a)
      have hB := dist_triangle b ((g ^ n) b) ((g ^ n) a)
      have hC : dist ((g ^ n) b) ((g ^ n) a) = dist a b := by
        rw [(g ^ n).dist_eq, dist_comm]
      linarith
    rw [← add_div]
    exact div_le_div_of_nonneg_right htri hnpos.le
  exact le_antisymm (hle o o') (hle o' o)

/-- The basepoint-free stable translation length of a self-isometry $g : X \simeq_i X$, defined as
$\lim_{n \to \infty} d(o, g^n o) / n$ for any $o \in X$, and $0$ if $X$ is empty. -/
noncomputable def stableTranslationLength (g : X ≃ᵢ X) : ℝ :=
  @dite ℝ (Nonempty X) (Classical.propDecidable _)
    (fun h ↦ stableTranslationLengthAt (Classical.choice h) g) (fun _ ↦ 0)

/-- Equational unfolding of `Metric.stableTranslationLength`. -/
theorem stableTranslationLength_def (g : X ≃ᵢ X) :
    stableTranslationLength g =
      @dite ℝ (Nonempty X) (Classical.propDecidable _)
        (fun h ↦ stableTranslationLengthAt (Classical.choice h) g) (fun _ ↦ 0) := by
  rfl

private lemma stableTranslationLength_of_not_nonempty (h : ¬ Nonempty X) (g : X ≃ᵢ X) :
    stableTranslationLength g = 0 := by
  rw [stableTranslationLength_def]
  split_ifs
  rfl

/-- On an empty pseudometric space, every self-isometry has stable translation length $0$. -/
@[simp, grind =]
theorem stableTranslationLength_of_isEmpty [IsEmpty X] (g : X ≃ᵢ X) :
    stableTranslationLength g = 0 :=
  stableTranslationLength_of_not_nonempty (not_nonempty_iff.mpr inferInstance) g

/-- For any basepoint $o \in X$, the stable translation length agrees with
`Metric.stableTranslationLengthAt o g`. -/
theorem stableTranslationLength_eq_at (o : X) (g : X ≃ᵢ X) :
    stableTranslationLength g = stableTranslationLengthAt o g := by
  rw [stableTranslationLength_def]
  split_ifs with h
  · exact stableTranslationLengthAt_eq (Classical.choice h) o g
  · exact absurd ⟨o⟩ h

/-- The stable translation length is nonnegative. -/
theorem stableTranslationLength_nonneg (g : X ≃ᵢ X) : 0 ≤ stableTranslationLength g := by
  by_cases h : Nonempty X
  · obtain ⟨o⟩ := h
    rw [stableTranslationLength_eq_at o g]
    exact stableTranslationLengthAt_nonneg o g
  · rw [stableTranslationLength_of_not_nonempty h]

/-- The identity isometry has stable translation length $0$. -/
@[simp, grind =]
theorem stableTranslationLength_one : stableTranslationLength (1 : X ≃ᵢ X) = 0 := by
  by_cases h : Nonempty X
  · obtain ⟨o⟩ := h
    rw [stableTranslationLength_eq_at o 1]
    refine le_antisymm ?_ (stableTranslationLengthAt_nonneg o 1)
    have h1 := stableTranslationLengthAt_le_div o (1 : X ≃ᵢ X) one_pos
    simpa using h1
  · exact stableTranslationLength_of_not_nonempty h 1

/-- Taking the inverse preserves stable translation length: $\ell(g^{-1}) = \ell(g)$. -/
@[simp, grind =]
theorem stableTranslationLength_inv (g : X ≃ᵢ X) :
    stableTranslationLength g⁻¹ = stableTranslationLength g := by
  by_cases h : Nonempty X
  · obtain ⟨o⟩ := h
    rw [stableTranslationLength_eq_at o g⁻¹, stableTranslationLength_eq_at o g,
      stableTranslationLengthAt_def, stableTranslationLengthAt_def]
    congr 1
    ext r
    simp only [mem_range]
    have hdist (n : ℕ+) :
        dist o ((g⁻¹ ^ (n : ℕ)) o) = dist o ((g ^ (n : ℕ)) o) := by
      have h1 := (g ^ (n : ℕ)).dist_eq o ((g ^ (n : ℕ))⁻¹ o)
      rw [inv_pow]
      change dist ((g ^ (n : ℕ)) o) ((g ^ (n : ℕ)) ((g ^ (n : ℕ)).symm o)) =
        dist o ((g ^ (n : ℕ))⁻¹ o) at h1
      rw [(g ^ (n : ℕ)).apply_symm_apply, dist_comm] at h1
      exact h1.symm
    simp only [hdist]
  · rw [stableTranslationLength_of_not_nonempty h, stableTranslationLength_of_not_nonempty h]

/-- Conjugacy invariance of stable translation length: $\ell(h g h^{-1}) = \ell(g)$. -/
@[simp, grind =]
theorem stableTranslationLength_conj (h g : X ≃ᵢ X) :
    stableTranslationLength (h * g * h⁻¹) = stableTranslationLength g := by
  by_cases hX : Nonempty X
  · obtain ⟨o⟩ := hX
    rw [stableTranslationLength_eq_at (h o) (h * g * h⁻¹), stableTranslationLength_eq_at o g,
      stableTranslationLengthAt_def, stableTranslationLengthAt_def]
    congr 1
    ext r
    simp only [mem_range]
    have hdist (n : ℕ+) :
        dist (h o) (((h * g * h⁻¹) ^ (n : ℕ)) (h o)) = dist o ((g ^ (n : ℕ)) o) := by
      have hpow : (h * g * h⁻¹) ^ (n : ℕ) = h * g ^ (n : ℕ) * h⁻¹ := conj_pow
      rw [hpow]
      change dist (h o) (h ((g ^ (n : ℕ)) (h.symm (h o)))) = dist o ((g ^ (n : ℕ)) o)
      rw [h.symm_apply_apply, h.dist_eq]
    simp only [hdist]
  · rw [stableTranslationLength_of_not_nonempty hX, stableTranslationLength_of_not_nonempty hX]

/-- Homogeneity of stable translation length under natural powers:
$\ell(g^n) = n \cdot \ell(g)$. -/
theorem stableTranslationLength_pow (g : X ≃ᵢ X) (n : ℕ) :
    stableTranslationLength (g ^ n) = (n : ℝ) * stableTranslationLength g := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hX : Nonempty X
    · obtain ⟨o⟩ := hX
      rw [stableTranslationLength_eq_at o (g ^ n), stableTranslationLength_eq_at o g]
      have h1 := tendsto_dist_pow_div_stableTranslationLengthAt o (g ^ n)
      have hmul_top : Tendsto (fun k : ℕ ↦ n * k) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦
          le_trans hk (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn))⟩
      have h2 := ((tendsto_dist_pow_div_stableTranslationLengthAt o g).comp hmul_top).const_mul
        (n : ℝ)
      have heq : (fun k : ℕ ↦ dist o (((g ^ n) ^ k) o) / (k : ℝ)) =ᶠ[atTop]
          (fun k : ℕ ↦ (n : ℝ) * (dist o ((g ^ (n * k)) o) / ((n * k : ℕ) : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
        rw [← pow_mul, Nat.cast_mul]
        field_simp [hn', hk']
      exact tendsto_nhds_unique h1 (h2.congr' heq.symm)
    · rw [stableTranslationLength_of_not_nonempty hX, stableTranslationLength_of_not_nonempty hX,
        mul_zero]

/-- Homogeneity of stable translation length under integer powers:
$\ell(g^k) = |k| \cdot \ell(g)$. -/
theorem stableTranslationLength_zpow (g : X ≃ᵢ X) (k : ℤ) :
    stableTranslationLength (g ^ k) = |(k : ℝ)| * stableTranslationLength g := by
  cases k with
  | ofNat n =>
    simp [stableTranslationLength_pow]
  | negSucc n =>
    rw [zpow_negSucc, stableTranslationLength_inv, stableTranslationLength_pow]
    have hcast : |((Int.negSucc n : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
    rw [hcast]

/-- The stable translation length is bounded above by the infimal translation length:
$\ell(g) \le \tau(g)$. -/
theorem stableTranslationLength_le_translationLength (g : X ≃ᵢ X) :
    stableTranslationLength g ≤ translationLength g := by
  by_cases hX : Nonempty X
  · refine le_translationLength fun x ↦ ?_
    rw [stableTranslationLength_eq_at x g]
    have h1 := stableTranslationLengthAt_le_div x g one_pos
    simpa using h1
  · rw [stableTranslationLength_of_not_nonempty hX]
    exact translationLength_nonneg g

end StableTranslationLength

/-! ### 6. Concrete Witnesses -/

section Examples

/-- The real line $\mathbb{R}$ is strongly $\varepsilon$-hyperbolic for every $\varepsilon > 0$. -/
theorem isStronglyHyperbolicWith_real {ε : ℝ} (hε : 0 < ε) :
    IsStronglyHyperbolicWith ε ℝ :=
  ((fourPointCondition_iff_isGromovHyperbolicWith_zero ℝ).mpr
    isGromovHyperbolicWith_zero_real).isStronglyHyperbolicWith hε

/-- The Euclidean plane $\mathbb{R}^2$ is not strongly hyperbolic. -/
theorem not_isStronglyHyperbolic_euclideanSpace_fin_two :
    ¬ IsStronglyHyperbolic (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ not_isGromovHyperbolic_euclideanSpace_fin_two h.isGromovHyperbolic

end Examples

end Metric

namespace Real

/-- The real line $\mathbb{R}$ is strongly hyperbolic. -/
instance instIsStronglyHyperbolic : Metric.IsStronglyHyperbolic ℝ :=
  (Metric.isStronglyHyperbolicWith_real one_pos).isStronglyHyperbolic

end Real
