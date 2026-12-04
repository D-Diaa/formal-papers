/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Toroidal Variable Lebesgue Spaces, Weights, and Sharp Maximal Operators: Definitions and Algebra

Core geometric, measure-theoretic, and functional-analytic carriers on the $n$-dimensional unit
torus `UnitAddTorus (Fin n)` ($\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$) equipped with normalized
Haar probability measure `MeasureTheory.volume` and sup-norm metric, together with exponent
calculus, log-Hölder regularity, Luxemburg homogeneity, exact Haar ball volumes, and global
$2^n$-doubling, proved under standard Lean axioms:

- Coordinate and sup-norm diameter bounds (`norm_unitAddCircle_le_half`, `norm_le_half`,
  `dist_le_half`), logarithmic distance positivity (`log_two_le_neg_log_dist`,
  `neg_log_dist_pos`), exact Haar ball volumes (`volume_closedBall`, `volume_ball`), and global
  $2^n$-doubling (`isDoublingMeasureWith_volume`, `instIsDoublingMeasureVolume`).
- Global exponent extrema (`torusExpInf`, `torusExpSup`), pointwise Hölder conjugate exponents
  (`torusConjExponent`), variable exponent classes $\mathcal{P}_0(\mathbb{T}^n)$,
  $\mathcal{P}_1(\mathbb{T}^n)$, and $\mathcal{P}(\mathbb{T}^n)$ (`MemTorusP0`, `MemTorusP1`,
  `MemTorusP`), local log-Hölder continuity $C^{\log}_{\mathrm{loc}}(\mathbb{T}^n)$
  (`IsLogHolderOnTorus`), conjugation involution and extremum formulas, scalar rescaling, uniform
  continuity of log-Hölder exponents, Lipschitz-to-log-Hölder inclusion, and conjugation stability.
- Extended nonnegative and complex-valued variable exponent modulars and Luxemburg (quasi-)norms
  (`torusVarModularENNReal`, `torusVarLpNormENNReal`, `torusVarModular`, `torusVarLpNorm`,
  `MemTorusVarLp`), monotonicity, congruence, positive scalar and power homogeneity, and
  constant-exponent evaluation.
- Constant-exponent and variable-exponent weighted functionals and spaces
  (`torusWeightedLpModular`, `torusWeightedLpNorm`, `torusWeightedVarLpNorm`,
  `MemTorusWeightedVarLp`), weighted power scaling, toroidal power weights (`torusPowerWeight`), and
  the maximal-boundedness exponent class $\mathcal{B}(\mathbb{T}^n)$ (`MemTorusClassB`).
- Ball averages and Fefferman–Stein sharp and $s$-sharp maximal operators on $\mathbb{T}^n$
  (`torusBallAvg`, `torusBallAvgReal`, `torusSharpMaximal`, `torusSharpMaximalReal`,
  `torusSSharpMaximal`).

## Main declarations

- `PaperLib.UnitAddTorus.dist_le_half`, `PaperLib.UnitAddTorus.neg_log_dist_pos`,
  `PaperLib.UnitAddTorus.volume_closedBall`, `PaperLib.UnitAddTorus.volume_ball`,
  `PaperLib.UnitAddTorus.volume_singleton_eq_zero`,
  `PaperLib.UnitAddTorus.isDoublingMeasureWith_volume`,
  `PaperLib.UnitAddTorus.instIsDoublingMeasureVolume`.
- `PaperLib.UnitAddTorus.torusExpInf`, `PaperLib.UnitAddTorus.torusExpSup`,
  `PaperLib.UnitAddTorus.torusConjExponent`, `PaperLib.UnitAddTorus.MemTorusP0`,
  `PaperLib.UnitAddTorus.MemTorusP1`, `PaperLib.UnitAddTorus.MemTorusP`,
  `PaperLib.UnitAddTorus.IsLogHolderOnTorus`,
  `PaperLib.UnitAddTorus.MemTorusP.torusConjExponent`,
  `PaperLib.UnitAddTorus.IsLogHolderOnTorus.uniformContinuous`,
  `PaperLib.UnitAddTorus.LipschitzWith.isLogHolderOnTorus`,
  `PaperLib.UnitAddTorus.IsLogHolderOnTorus.torusConjExponent`.
- `PaperLib.UnitAddTorus.torusVarModularENNReal`, `PaperLib.UnitAddTorus.torusVarLpNormENNReal`,
  `PaperLib.UnitAddTorus.torusVarModular`, `PaperLib.UnitAddTorus.torusVarLpNorm`,
  `PaperLib.UnitAddTorus.MemTorusVarLp`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_const_mul`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_rpow`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_const`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_le_one_iff`,
  `PaperLib.UnitAddTorus.torusVarModularENNReal_div_norm_eq_one`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_add_le`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_add_le_rpow_two_mul`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_iSup_eq`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_tsum_le`.
- `PaperLib.UnitAddTorus.torusWeightedLpModular`, `PaperLib.UnitAddTorus.torusWeightedLpNorm`,
  `PaperLib.UnitAddTorus.torusWeightedVarLpNorm`, `PaperLib.UnitAddTorus.MemTorusWeightedVarLp`,
  `PaperLib.UnitAddTorus.torusWeightedVarLpNorm_eq_weighted_rpow`,
  `PaperLib.UnitAddTorus.torusPowerWeight`, `PaperLib.UnitAddTorus.MemTorusClassB`.
- `PaperLib.UnitAddTorus.torusBallAvg`, `PaperLib.UnitAddTorus.torusBallAvgReal`,
  `PaperLib.UnitAddTorus.torusSharpMaximal`, `PaperLib.UnitAddTorus.torusSharpMaximalReal`,
  `PaperLib.UnitAddTorus.torusSSharpMaximal`.

## References

- D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of
  Rubio de Francia*, Springer Basel, 2011, DOI `10.1007/978-3-0348-0072-3`.
- D. Cruz-Uribe, L. Diening, and P. Hästö, *The maximal operator on weighted variable Lebesgue
  spaces*, Fract. Calc. Appl. Anal. **14** (2011), no. 3, 361–374,
  DOI `10.2478/s13540-011-0023-7`.
- X. Fan, J. Shen, and D. Zhao, *Sobolev embedding theorems for spaces $W^{k,p(x)}(\Omega)$*,
  J. Math. Anal. Appl. **262** (2001), no. 2, 749–760, DOI `10.1006/jmaa.2001.7618`.
- F.-Y. Maeda, Y. Mizuta, and T. Ohno, *Approximate identities and Young type inequalities in
  variable Lebesgue-Orlicz spaces $L^{p(\cdot)}(\log L)^{q(\cdot)}$*, Ann. Acad. Sci. Fenn.
  Math. **35** (2010), 405–420, DOI `10.5186/aasfm.2010.3526`.
-/

public section

open UnitAddTorus

namespace PaperLib.UnitAddTorus

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Metric Diameter Bounds, Ball Volumes, and $2^n$-Doubling on $\mathbb{T}^n$ -/

/-- Unconditional nonemptiness of `UnitAddTorus (Fin n)` for every `n : ℕ`. -/
lemma nonempty_fin (n : ℕ) : Nonempty (UnitAddTorus (Fin n)) := ⟨0⟩

/-- Every element of `UnitAddCircle = AddCircle (1 : ℝ)` has quotient norm at most `1 / 2`. -/
theorem norm_unitAddCircle_le_half (z : UnitAddCircle) : ‖z‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := z)

/-- Every point of `UnitAddTorus (Fin n)` has sup norm at most `1 / 2`. -/
theorem norm_le_half {n : ℕ} (x : UnitAddTorus (Fin n)) : ‖x‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ norm_unitAddCircle_le_half (x i)

/-- Every pair of points on `UnitAddTorus (Fin n)` has sup-norm distance at most `1 / 2`. -/
theorem dist_le_half {n : ℕ} (x y : UnitAddTorus (Fin n)) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]; exact norm_le_half (x - y)

/-- For distinct points `x ≠ y` on `UnitAddTorus (Fin n)`, `-Real.log (dist x y) ≥ Real.log 2`. -/
theorem log_two_le_neg_log_dist {n : ℕ} {x y : UnitAddTorus (Fin n)} (hxy : x ≠ y) :
    Real.log 2 ≤ -Real.log (dist x y) := by
  have hlog := Real.log_le_log (dist_pos.mpr hxy) (dist_le_half x y)
  rw [one_div, Real.log_inv] at hlog; linarith

/-- Strict positivity `0 < -Real.log (dist x y)` for `x ≠ y` on `UnitAddTorus (Fin n)`. -/
theorem neg_log_dist_pos {n : ℕ} {x y : UnitAddTorus (Fin n)} (hxy : x ≠ y) :
    0 < -Real.log (dist x y) := (Real.log_pos one_lt_two).trans_le (log_two_le_neg_log_dist hxy)

/-- Closed metric balls on `UnitAddTorus (Fin n)` have Haar measure $(\min(1, 2r))^n$ ($r \ge 0$).
-/
theorem volume_closedBall {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (min 1 (2 * r)) ^ n := by
  rw [closedBall_pi _ hr, MeasureTheory.volume_pi_pi]; simp [AddCircle.volume_closedBall]

/-- Open metric balls on `UnitAddTorus (Fin n)` have Haar measure $(\min(1, 2r))^n$ ($r > 0$). -/
theorem volume_ball {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (min 1 (2 * r)) ^ n := by
  have h1 : ∀ i : Fin n, volume (Metric.ball (x i) r) = ENNReal.ofReal (min 1 (2 * r)) := fun i ↦
    (measure_congr (@AddCircle.closedBall_ae_eq_ball 1 _ (x i) r).symm).trans
      (AddCircle.volume_closedBall 1 r)
  rw [ball_pi _ hr, MeasureTheory.volume_pi_pi]; simp [h1]

/-- Open metric balls of positive radius on `UnitAddTorus (Fin n)` have positive finite measure. -/
theorem volume_ball_pos_and_lt_top {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball x r) ∧ volume (Metric.ball x r) < ⊤ := by
  rw [volume_ball x hr]
  exact ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (by linarith))) n,
    ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩

/-- Every ball of radius $r > 1 / 2$ on `UnitAddTorus (Fin n)` equals `Set.univ`. -/
theorem ball_eq_univ_of_half_lt {n : ℕ} (x : UnitAddTorus (Fin n)) {r : ℝ} (hr : 1 / 2 < r) :
    Metric.ball x r = Set.univ :=
  eq_univ_iff_forall.mpr fun y ↦ mem_ball.mpr ((dist_le_half y x).trans_lt hr)

/-- Singletons on `UnitAddTorus (Fin n)` have Haar measure zero whenever $n \ge 1$. -/
theorem volume_singleton_eq_zero {n : ℕ} (hn : 0 < n) (x : UnitAddTorus (Fin n)) :
    volume ({x} : Set (UnitAddTorus (Fin n))) = 0 := by
  rw [← Metric.closedBall_zero, volume_closedBall x le_rfl]; simp [zero_pow hn.ne']

/-- Global closed-ball doubling of Haar measure on `UnitAddTorus (Fin n)` with constant $2^n$. -/
theorem isDoublingMeasureWith_volume (n : ℕ) :
    IsDoublingMeasureWith (2 ^ n) (volume : Measure (UnitAddTorus (Fin n))) := fun x r hr ↦ by
  rw [volume_closedBall x (by positivity), volume_closedBall x hr.le]
  push_cast; rw [← mul_pow]; refine pow_le_pow_left' ?_ n
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal
    (mul_min_of_nonneg 1 (2 * r) zero_le_two ▸ min_le_min (by norm_num) (by linarith))

/-- `MeasureTheory.volume` on `UnitAddTorus (Fin n)` is globally doubling (`IsDoublingMeasure`). -/
instance instIsDoublingMeasureVolume (n : ℕ) :
    IsDoublingMeasure (volume : Measure (UnitAddTorus (Fin n))) :=
  ⟨2 ^ n, isDoublingMeasureWith_volume n⟩

/-! ### 2. Variable Exponents, Standard Classes, and Log-Hölder Regularity -/

/-- Global infimum $p_- = \inf_{x \in \mathbb{T}^n} p(x)$ of a variable exponent on
`UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusExpInf {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : ℝ :=
  sInf (Set.range p)

/-- Definitional unfolding of `torusExpInf`. -/
lemma torusExpInf_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    torusExpInf p = sInf (Set.range p) := rfl

/-- Global supremum $p_+ = \sup_{x \in \mathbb{T}^n} p(x)$ of a variable exponent on
`UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusExpSup {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : ℝ :=
  sSup (Set.range p)

/-- Definitional unfolding of `torusExpSup`. -/
lemma torusExpSup_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    torusExpSup p = sSup (Set.range p) := rfl

@[simp] lemma torusExpInf_const {n : ℕ} (c : ℝ) :
    torusExpInf (fun _ : UnitAddTorus (Fin n) ↦ c) = c := by
  rw [torusExpInf_def, Set.range_const, csInf_singleton]

@[simp] lemma torusExpSup_const {n : ℕ} (c : ℝ) :
    torusExpSup (fun _ : UnitAddTorus (Fin n) ↦ c) = c := by
  rw [torusExpSup_def, Set.range_const, csSup_singleton]

/-- Pointwise Hölder conjugate exponent $p'(x) = \frac{p(x)}{p(x) - 1}$ on
`UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusConjExponent {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) : ℝ := p x / (p x - 1)

/-- Definitional unfolding of `torusConjExponent`. -/
lemma torusConjExponent_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    torusConjExponent p = fun x ↦ p x / (p x - 1) := rfl

@[grind =] lemma torusConjExponent_apply {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) : torusConjExponent p x = p x / (p x - 1) := rfl

/-- Variable exponent class $\mathcal{P}_0(\mathbb{T}^n)$: Borel measurable exponents $p$ with
bounded range and $0 < p_-$. -/
@[expose] def MemTorusP0 {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : Prop :=
  Measurable p ∧ BddBelow (Set.range p) ∧ 0 < torusExpInf p ∧ BddAbove (Set.range p)

/-- Definitional unfolding of `MemTorusP0`. -/
lemma memTorusP0_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    MemTorusP0 p =
      (Measurable p ∧ BddBelow (Set.range p) ∧ 0 < torusExpInf p ∧ BddAbove (Set.range p)) := rfl

@[grind =] lemma memTorusP0_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    MemTorusP0 p ↔
      Measurable p ∧ BddBelow (Set.range p) ∧ 0 < torusExpInf p ∧ BddAbove (Set.range p) := Iff.rfl

/-- Variable exponent class $\mathcal{P}_1(\mathbb{T}^n)$: Borel measurable exponents $p$ with
bounded range and $1 \le p_-$. -/
@[expose] def MemTorusP1 {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : Prop :=
  Measurable p ∧ BddBelow (Set.range p) ∧ 1 ≤ torusExpInf p ∧ BddAbove (Set.range p)

/-- Definitional unfolding of `MemTorusP1`. -/
lemma memTorusP1_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    MemTorusP1 p =
      (Measurable p ∧ BddBelow (Set.range p) ∧ 1 ≤ torusExpInf p ∧ BddAbove (Set.range p)) := rfl

@[grind =] lemma memTorusP1_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    MemTorusP1 p ↔
      Measurable p ∧ BddBelow (Set.range p) ∧ 1 ≤ torusExpInf p ∧ BddAbove (Set.range p) := Iff.rfl

/-- Variable exponent class $\mathcal{P}(\mathbb{T}^n)$: Borel measurable exponents $p$ with
bounded range and $1 < p_-$. -/
@[expose] def MemTorusP {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : Prop :=
  Measurable p ∧ BddBelow (Set.range p) ∧ 1 < torusExpInf p ∧ BddAbove (Set.range p)

/-- Definitional unfolding of `MemTorusP`. -/
lemma memTorusP_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    MemTorusP p =
      (Measurable p ∧ BddBelow (Set.range p) ∧ 1 < torusExpInf p ∧ BddAbove (Set.range p)) := rfl

@[grind =] lemma memTorusP_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    MemTorusP p ↔
      Measurable p ∧ BddBelow (Set.range p) ∧ 1 < torusExpInf p ∧ BddAbove (Set.range p) := Iff.rfl

/-- Local log-Hölder continuity $C^{\log}_{\mathrm{loc}}(\mathbb{T}^n)$: existence of $c > 0$ such
that $|p(x) - p(y)| \le c / (-\log d(x, y))$ whenever $x \ne y$ and $d(x, y) \le 1 / 2$. -/
@[expose] def IsLogHolderOnTorus {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : Prop :=
  ∃ c > 0, ∀ x y : UnitAddTorus (Fin n), x ≠ y → dist x y ≤ 1 / 2 →
    |p x - p y| ≤ c / (-Real.log (dist x y))

/-- Definitional unfolding of `IsLogHolderOnTorus`. -/
lemma isLogHolderOnTorus_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    IsLogHolderOnTorus p = (∃ c > 0, ∀ x y : UnitAddTorus (Fin n), x ≠ y → dist x y ≤ 1 / 2 →
      |p x - p y| ≤ c / (-Real.log (dist x y))) := rfl

@[grind =] lemma isLogHolderOnTorus_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    IsLogHolderOnTorus p ↔ ∃ c > 0, ∀ x y : UnitAddTorus (Fin n), x ≠ y → dist x y ≤ 1 / 2 →
      |p x - p y| ≤ c / (-Real.log (dist x y)) := Iff.rfl

/-- Since `dist x y ≤ 1 / 2` holds identically on `UnitAddTorus (Fin n)`, `IsLogHolderOnTorus` is
equivalent to the unguarded `x ≠ y` bound. -/
lemma isLogHolderOnTorus_iff_forall_ne {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    IsLogHolderOnTorus p ↔
      ∃ c > 0, ∀ x y : UnitAddTorus (Fin n), x ≠ y →
        |p x - p y| ≤ c / (-Real.log (dist x y)) :=
  ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun x y hxy ↦ h x y hxy (dist_le_half x y)⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun x y hxy _ ↦ h x y hxy⟩⟩

/-- Every constant function on `UnitAddTorus (Fin n)` is log-Hölder continuous. -/
lemma isLogHolderOnTorus_const {n : ℕ} (c₀ : ℝ) :
    IsLogHolderOnTorus (fun _ : UnitAddTorus (Fin n) ↦ c₀) :=
  ⟨1, zero_lt_one, fun _ _ hxy _ ↦ by
    simpa using (div_pos zero_lt_one (neg_log_dist_pos hxy)).le⟩

section ExponentCalculus

variable {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} {x : UnitAddTorus (Fin n)}

/-- Inclusion $\mathcal{P}(\mathbb{T}^n) \subseteq \mathcal{P}_1(\mathbb{T}^n)$. -/
lemma MemTorusP.memTorusP1 (hp : MemTorusP p) : MemTorusP1 p :=
  ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩

/-- Inclusion $\mathcal{P}_1(\mathbb{T}^n) \subseteq \mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP1.memTorusP0 (hp : MemTorusP1 p) : MemTorusP0 p :=
  ⟨hp.1, hp.2.1, zero_lt_one.trans_le hp.2.2.1, hp.2.2.2⟩

/-- Pointwise lower bound $p_- \le p(x)$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.torusExpInf_le (hp : MemTorusP0 p) (x : UnitAddTorus (Fin n)) :
    torusExpInf p ≤ p x := csInf_le hp.2.1 ⟨x, rfl⟩

/-- Pointwise upper bound $p(x) \le p_+$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.le_torusExpSup (hp : MemTorusP0 p) (x : UnitAddTorus (Fin n)) :
    p x ≤ torusExpSup p := le_csSup hp.2.2.2 ⟨x, rfl⟩

/-- Pointwise strict positivity $0 < p(x)$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.pos (hp : MemTorusP0 p) (x : UnitAddTorus (Fin n)) : 0 < p x :=
  hp.2.2.1.trans_le (hp.torusExpInf_le x)

/-- Inequality $p_- \le p_+$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.torusExpInf_le_torusExpSup (hp : MemTorusP0 p) :
    torusExpInf p ≤ torusExpSup p := (hp.torusExpInf_le 0).trans (hp.le_torusExpSup 0)

/-- Strict positivity $0 < p_+$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.torusExpSup_pos (hp : MemTorusP0 p) : 0 < torusExpSup p :=
  (hp.pos 0).trans_le (hp.le_torusExpSup 0)

/-- Pointwise bound $1 \le p(x)$ for $p \in \mathcal{P}_1(\mathbb{T}^n)$. -/
lemma MemTorusP1.one_le (hp : MemTorusP1 p) (x : UnitAddTorus (Fin n)) : 1 ≤ p x :=
  hp.2.2.1.trans (hp.memTorusP0.torusExpInf_le x)

/-- Pointwise strict bound $1 < p(x)$ for $p \in \mathcal{P}(\mathbb{T}^n)$. -/
lemma MemTorusP.one_lt (hp : MemTorusP p) (x : UnitAddTorus (Fin n)) : 1 < p x :=
  hp.2.2.1.trans_le (hp.memTorusP1.memTorusP0.torusExpInf_le x)

/-- Explicit uniform-bounds characterization of `MemTorusP0`. -/
lemma memTorusP0_iff_exists_bounds :
    MemTorusP0 p ↔ Measurable p ∧ (∃ m > 0, ∀ y, m ≤ p y) ∧ (∃ M, ∀ y, p y ≤ M) :=
  ⟨fun hp ↦ ⟨hp.1, ⟨torusExpInf p, hp.2.2.1, hp.torusExpInf_le⟩,
    ⟨torusExpSup p, hp.le_torusExpSup⟩⟩,
   fun ⟨hm, ⟨m, hm0, hlo⟩, ⟨M, hhi⟩⟩ ↦ ⟨hm, ⟨m, by rintro _ ⟨y, rfl⟩; exact hlo y⟩,
     hm0.trans_le (le_csInf (Set.range_nonempty p) (by rintro _ ⟨y, rfl⟩; exact hlo y)),
     ⟨M, by rintro _ ⟨y, rfl⟩; exact hhi y⟩⟩⟩

/-- Explicit uniform-bounds characterization of `MemTorusP1`. -/
lemma memTorusP1_iff_exists_bounds :
    MemTorusP1 p ↔ Measurable p ∧ (∀ y, 1 ≤ p y) ∧ (∃ M, ∀ y, p y ≤ M) :=
  ⟨fun hp ↦ ⟨hp.1, hp.one_le, ⟨torusExpSup p, hp.memTorusP0.le_torusExpSup⟩⟩,
   fun ⟨hm, hlo, ⟨M, hhi⟩⟩ ↦ ⟨hm, ⟨1, by rintro _ ⟨y, rfl⟩; exact hlo y⟩,
     le_csInf (Set.range_nonempty p) (by rintro _ ⟨y, rfl⟩; exact hlo y),
     ⟨M, by rintro _ ⟨y, rfl⟩; exact hhi y⟩⟩⟩

/-- Explicit uniform-bounds characterization of `MemTorusP`. -/
lemma memTorusP_iff_exists_bounds :
    MemTorusP p ↔ Measurable p ∧ (∃ m > 1, ∀ y, m ≤ p y) ∧ (∃ M, ∀ y, p y ≤ M) :=
  ⟨fun hp ↦ ⟨hp.1, ⟨torusExpInf p, hp.2.2.1, hp.memTorusP1.memTorusP0.torusExpInf_le⟩,
    ⟨torusExpSup p, hp.memTorusP1.memTorusP0.le_torusExpSup⟩⟩,
   fun ⟨hm, ⟨m, hm1, hlo⟩, ⟨M, hhi⟩⟩ ↦ ⟨hm, ⟨m, by rintro _ ⟨y, rfl⟩; exact hlo y⟩,
     hm1.trans_le (le_csInf (Set.range_nonempty p) (by rintro _ ⟨y, rfl⟩; exact hlo y)),
     ⟨M, by rintro _ ⟨y, rfl⟩; exact hhi y⟩⟩⟩

/-- Constant exponents $c > 0$ belong to $\mathcal{P}_0(\mathbb{T}^n)$. -/
lemma memTorusP0_const {c : ℝ} (hc : 0 < c) : MemTorusP0 (fun _ : UnitAddTorus (Fin n) ↦ c) :=
  memTorusP0_iff_exists_bounds.mpr ⟨measurable_const, ⟨c, hc, fun _ ↦ le_rfl⟩, ⟨c, fun _ ↦ le_rfl⟩⟩

/-- Constant exponents $c \ge 1$ belong to $\mathcal{P}_1(\mathbb{T}^n)$. -/
lemma memTorusP1_const {c : ℝ} (hc : 1 ≤ c) : MemTorusP1 (fun _ : UnitAddTorus (Fin n) ↦ c) :=
  memTorusP1_iff_exists_bounds.mpr ⟨measurable_const, fun _ ↦ hc, ⟨c, fun _ ↦ le_rfl⟩⟩

/-- Constant exponents $c > 1$ belong to $\mathcal{P}(\mathbb{T}^n)$. -/
lemma memTorusP_const {c : ℝ} (hc : 1 < c) : MemTorusP (fun _ : UnitAddTorus (Fin n) ↦ c) :=
  memTorusP_iff_exists_bounds.mpr ⟨measurable_const, ⟨c, hc, fun _ ↦ le_rfl⟩, ⟨c, fun _ ↦ le_rfl⟩⟩

/-- Pointwise `Real.HolderConjugate` relation for $p(x) > 1$. -/
lemma holderConjugate_torusConjExponent (hp : 1 < p x) :
    (p x).HolderConjugate (torusConjExponent p x) :=
  (Real.holderConjugate_iff_eq_conjExponent hp).mpr (by simp [torusConjExponent_apply])

/-- Pointwise involution $(p')'(x) = p(x)$ whenever $p(x) \ne 1$. -/
theorem torusConjExponent_torusConjExponent_apply (hp1 : p x ≠ 1) :
    torusConjExponent (torusConjExponent p) x = p x := by
  have hsub : p x - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h' : torusConjExponent p x - 1 = 1 / (p x - 1) := by
    rw [torusConjExponent_apply]; field_simp; ring
  rw [torusConjExponent_apply, h', torusConjExponent_apply]; field_simp

/-- Global involution $(p')' = p$ whenever $p(x) \ne 1$ everywhere. -/
theorem torusConjExponent_torusConjExponent (hp1 : ∀ y, p y ≠ 1) :
    torusConjExponent (torusConjExponent p) = p :=
  funext fun y ↦ torusConjExponent_torusConjExponent_apply (hp1 y)

/-- Global involution $(p')' = p$ for $p \in \mathcal{P}(\mathbb{T}^n)$. -/
theorem MemTorusP.torusConjExponent_torusConjExponent (hp : MemTorusP p) :
    torusConjExponent (torusConjExponent p) = p :=
  PaperLib.UnitAddTorus.torusConjExponent_torusConjExponent fun y ↦ (hp.one_lt y).ne'

private lemma div_sub_one_antitoneOn : AntitoneOn (fun t : ℝ ↦ t / (t - 1)) (Set.Ioi 1) :=
  fun _ ha _ hb hab ↦ (div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)).mpr (by linarith)

private lemma le_div_sub_one_comm {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    a ≤ b / (b - 1) ↔ b ≤ a / (a - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr hb), le_div_iff₀ (sub_pos.mpr ha)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma div_sub_one_le_comm {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    b / (b - 1) ≤ a ↔ a / (a - 1) ≤ b := by
  rw [div_le_iff₀ (sub_pos.mpr hb), div_le_iff₀ (sub_pos.mpr ha)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Closure of $\mathcal{P}(\mathbb{T}^n)$ under pointwise Hölder conjugation. -/
theorem MemTorusP.torusConjExponent (hp : MemTorusP p) :
    MemTorusP (torusConjExponent p) := by
  have hsup : 1 < torusExpSup p :=
    (hp.one_lt 0).trans_le (hp.memTorusP1.memTorusP0.le_torusExpSup 0)
  exact memTorusP_iff_exists_bounds.mpr ⟨hp.1.div (hp.1.sub measurable_const),
    ⟨torusExpSup p / (torusExpSup p - 1), (one_lt_div (sub_pos.mpr hsup)).mpr (by linarith),
      fun y ↦ div_sub_one_antitoneOn (hp.one_lt y) hsup
        (hp.memTorusP1.memTorusP0.le_torusExpSup y)⟩,
    ⟨torusExpInf p / (torusExpInf p - 1),
      fun y ↦ div_sub_one_antitoneOn hp.2.2.1 (hp.one_lt y)
        (hp.memTorusP1.memTorusP0.torusExpInf_le y)⟩⟩

/-- Global infimum of the conjugate exponent: $p'_- = p_+ / (p_+ - 1)$ for
$p \in \mathcal{P}(\mathbb{T}^n)$. -/
theorem torusExpInf_torusConjExponent (hp : MemTorusP p) :
    torusExpInf (torusConjExponent p) = torusExpSup p / (torusExpSup p - 1) := by
  have hsup : 1 < torusExpSup p :=
    (hp.one_lt 0).trans_le (hp.memTorusP1.memTorusP0.le_torusExpSup 0)
  have hp' := hp.torusConjExponent
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩
    exact div_sub_one_antitoneOn (hp.one_lt y) hsup (hp.memTorusP1.memTorusP0.le_torusExpSup y)))
  rw [le_div_sub_one_comm hp'.2.2.1 hsup, torusExpSup_def]
  refine csSup_le (Set.range_nonempty p) fun _ ⟨y, hy⟩ ↦ ?_
  rw [← hy, ← le_div_sub_one_comm hp'.2.2.1 (hp.one_lt y), ← torusConjExponent_apply]
  exact hp'.memTorusP1.memTorusP0.torusExpInf_le y

/-- Global supremum of the conjugate exponent: $p'_+ = p_- / (p_- - 1)$ for
$p \in \mathcal{P}(\mathbb{T}^n)$. -/
theorem torusExpSup_torusConjExponent (hp : MemTorusP p) :
    torusExpSup (torusConjExponent p) = torusExpInf p / (torusExpInf p - 1) := by
  have hp' := hp.torusConjExponent
  have hgt1 : 1 < torusExpSup (torusConjExponent p) :=
    (hp'.one_lt 0).trans_le (hp'.memTorusP1.memTorusP0.le_torusExpSup 0)
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩
    exact div_sub_one_antitoneOn hp.2.2.1 (hp.one_lt y)
      (hp.memTorusP1.memTorusP0.torusExpInf_le y))) ?_
  rw [div_sub_one_le_comm hgt1 hp.2.2.1, torusExpInf_def]
  refine le_csInf (Set.range_nonempty p) fun _ ⟨y, hy⟩ ↦ ?_
  rw [← hy, ← div_sub_one_le_comm hgt1 (hp.one_lt y), ← torusConjExponent_apply]
  exact hp'.memTorusP1.memTorusP0.le_torusExpSup y

/-- Positive scalar multiplication preserves $\mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.const_mul (hp : MemTorusP0 p) {s : ℝ} (hs : 0 < s) :
    MemTorusP0 (fun y ↦ s * p y) :=
  memTorusP0_iff_exists_bounds.mpr ⟨hp.1.const_mul s, ⟨s * torusExpInf p, mul_pos hs hp.2.2.1,
    fun y ↦ mul_le_mul_of_nonneg_left (hp.torusExpInf_le y) hs.le⟩,
    ⟨s * torusExpSup p, fun y ↦ mul_le_mul_of_nonneg_left (hp.le_torusExpSup y) hs.le⟩⟩

/-- Positive scalar division preserves $\mathcal{P}_0(\mathbb{T}^n)$. -/
lemma MemTorusP0.div_const (hp : MemTorusP0 p) {s : ℝ} (hs : 0 < s) :
    MemTorusP0 (fun y ↦ p y / s) := by
  simpa [div_eq_inv_mul] using hp.const_mul (inv_pos.mpr hs)

/-- Scaling identity $(p / s)_- = p_- / s$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$ and $s > 0$. -/
theorem torusExpInf_div_const (hp : MemTorusP0 p) {s : ℝ} (hs : 0 < s) :
    torusExpInf (fun y ↦ p y / s) = torusExpInf p / s := by
  have hps := hp.div_const hs
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hs, torusExpInf_def]
    refine le_csInf (Set.range_nonempty p) fun _ ⟨y, hy⟩ ↦ ?_
    rw [← hy]; exact (le_div_iff₀ hs).mp (hps.torusExpInf_le y)
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ ?_
    rw [← hy]; exact div_le_div_of_nonneg_right (hp.torusExpInf_le y) hs.le

/-- Scaling identity $(p / s)_+ = p_+ / s$ for $p \in \mathcal{P}_0(\mathbb{T}^n)$ and $s > 0$. -/
theorem torusExpSup_div_const (hp : MemTorusP0 p) {s : ℝ} (hs : 0 < s) :
    torusExpSup (fun y ↦ p y / s) = torusExpSup p / s := by
  have hps := hp.div_const hs
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ ?_
    rw [← hy]; exact div_le_div_of_nonneg_right (hp.le_torusExpSup y) hs.le
  · rw [div_le_iff₀ hs, torusExpSup_def]
    refine csSup_le (Set.range_nonempty p) fun _ ⟨y, hy⟩ ↦ ?_
    rw [← hy]; exact (div_le_iff₀ hs).mp (hps.le_torusExpSup y)

/-- Rescaling closure: if $p \in \mathcal{P}(\mathbb{T}^n)$ and $0 < p_0 < p_-$, then
$p / p_0 \in \mathcal{P}(\mathbb{T}^n)$. -/
theorem MemTorusP.div_const (hp : MemTorusP p) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp₀_lt : p₀ < torusExpInf p) : MemTorusP (fun y ↦ p y / p₀) :=
  memTorusP_iff_exists_bounds.mpr ⟨hp.1.div_const p₀,
    ⟨torusExpInf p / p₀, (one_lt_div hp₀).mpr hp₀_lt,
      fun y ↦ div_le_div_of_nonneg_right (hp.memTorusP1.memTorusP0.torusExpInf_le y) hp₀.le⟩,
    ⟨torusExpSup p / p₀,
      fun y ↦ div_le_div_of_nonneg_right (hp.memTorusP1.memTorusP0.le_torusExpSup y) hp₀.le⟩⟩

/-- Upward rescaling closure: if $p_0 \ge 1$ and $p / p_0 \in \mathcal{P}(\mathbb{T}^n)$, then
$p \in \mathcal{P}(\mathbb{T}^n)$. -/
theorem MemTorusP.of_div_const {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (h : MemTorusP (fun y ↦ p y / p₀)) :
    MemTorusP p := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  obtain ⟨hm, ⟨m, hm1, hlo⟩, ⟨M, hhi⟩⟩ := memTorusP_iff_exists_bounds.mp h
  refine memTorusP_iff_exists_bounds.mpr
    ⟨?_, ⟨p₀ * m, by nlinarith, fun y ↦ ?_⟩, ⟨p₀ * M, fun y ↦ ?_⟩⟩
  · have heq : p = fun y ↦ p₀ * (p y / p₀) :=
      funext fun y ↦ (mul_div_cancel₀ (p y) hp₀0.ne').symm
    rw [heq]; exact hm.const_mul p₀
  · linarith [(le_div_iff₀ hp₀0).mp (hlo y)]
  · linarith [(div_le_iff₀ hp₀0).mp (hhi y)]

/-- Every log-Hölder continuous function on `UnitAddTorus (Fin n)` is uniformly continuous. -/
theorem IsLogHolderOnTorus.uniformContinuous (hp : IsLogHolderOnTorus p) :
    UniformContinuous p := by
  obtain ⟨c, hc, hbound⟩ := isLogHolderOnTorus_iff_forall_ne.mp hp
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨min (1 / 2) (Real.exp (-(2 * c / ε))), lt_min (by positivity) (Real.exp_pos _), ?_⟩
  intro x y hdist
  rcases eq_or_ne x y with rfl | hxy
  · simpa using hε
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    have hd_lt : dist x y < Real.exp (-(2 * c / ε)) := hdist.trans_le (min_le_right _ _)
    have hlog : Real.log (dist x y) < -(2 * c / ε) :=
      (Real.log_lt_log hd_pos hd_lt).trans_eq (Real.log_exp _)
    have hneg_log : 2 * c / ε < -Real.log (dist x y) := by linarith
    rw [Real.dist_eq]
    calc |p x - p y|
      _ ≤ c / (-Real.log (dist x y)) := hbound x y hxy
      _ < c / (2 * c / ε) :=
        div_lt_div_of_pos_left hc (div_pos (mul_pos zero_lt_two hc) hε) hneg_log
      _ = ε / 2 := by field_simp [hc.ne', hε.ne']
      _ < ε := half_lt_self hε

/-- Every log-Hölder continuous function on `UnitAddTorus (Fin n)` is continuous. -/
theorem IsLogHolderOnTorus.continuous (hp : IsLogHolderOnTorus p) : Continuous p :=
  hp.uniformContinuous.continuous

/-- Every log-Hölder continuous function on `UnitAddTorus (Fin n)` is Borel measurable. -/
theorem IsLogHolderOnTorus.measurable (hp : IsLogHolderOnTorus p) : Measurable p :=
  hp.continuous.measurable

/-- Every log-Hölder continuous function on compact `UnitAddTorus (Fin n)` has bounded range. -/
theorem IsLogHolderOnTorus.bddBelow_range (hp : IsLogHolderOnTorus p) :
    BddBelow (Set.range p) := (isCompact_range hp.continuous).bddBelow

/-- Every log-Hölder continuous function on compact `UnitAddTorus (Fin n)` has bounded-above
range. -/
theorem IsLogHolderOnTorus.bddAbove_range (hp : IsLogHolderOnTorus p) :
    BddAbove (Set.range p) := (isCompact_range hp.continuous).bddAbove

/-- Every Lipschitz function on `UnitAddTorus (Fin n)` is log-Hölder continuous. -/
theorem LipschitzWith.isLogHolderOnTorus {K : ℝ≥0} (hK : LipschitzWith K p) :
    IsLogHolderOnTorus p := by
  refine isLogHolderOnTorus_iff_forall_ne.mpr ⟨2 * (K : ℝ) + 1, by positivity, fun x y hxy ↦ ?_⟩
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hd_half : dist x y ≤ 1 / 2 := dist_le_half x y
  have hsqrt : -Real.log (dist x y) ≤ 2 * dist x y ^ (-(1 / 2 : ℝ)) := by
    have h1 : Real.log (dist x y ^ (-(1 / 2 : ℝ))) ≤ dist x y ^ (-(1 / 2 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos _)
    rw [Real.log_rpow hd_pos] at h1; linarith
  have hprod : dist x y * (-Real.log (dist x y)) ≤ 2 := by
    calc dist x y * (-Real.log (dist x y))
      _ ≤ dist x y * (2 * dist x y ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt hd_pos.le
      _ = 2 * (dist x y ^ (1 : ℝ) * dist x y ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2 * dist x y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hd_pos]; ring_nf
      _ ≤ 2 * (1 : ℝ) ^ (1 / 2 : ℝ) := by gcongr; linarith
      _ = 2 := by simp
  have hd_le_log : dist x y ≤ 2 / (-Real.log (dist x y)) :=
    (le_div_iff₀ (neg_log_dist_pos hxy)).mpr hprod
  have hlip := hK.dist_le_mul x y
  rw [Real.dist_eq] at hlip
  calc |p x - p y|
    _ ≤ (K : ℝ) * dist x y := hlip
    _ ≤ (K : ℝ) * (2 / (-Real.log (dist x y))) :=
      mul_le_mul_of_nonneg_left hd_le_log K.coe_nonneg
    _ = (2 * (K : ℝ)) / (-Real.log (dist x y)) := by ring
    _ ≤ (2 * (K : ℝ) + 1) / (-Real.log (dist x y)) :=
      div_le_div_of_nonneg_right (by linarith) (neg_log_dist_pos hxy).le

/-- Positive scalar division preserves `IsLogHolderOnTorus`. -/
theorem IsLogHolderOnTorus.div_const (hp : IsLogHolderOnTorus p) {s : ℝ} (hs : 0 < s) :
    IsLogHolderOnTorus (fun x ↦ p x / s) := by
  obtain ⟨c, hc, hbound⟩ := isLogHolderOnTorus_iff_forall_ne.mp hp
  refine isLogHolderOnTorus_iff_forall_ne.mpr ⟨c / s, div_pos hc hs, fun x y hxy ↦ ?_⟩
  rw [← sub_div, abs_div, abs_of_pos hs, div_div]
  exact (div_le_div_iff_of_pos_right hs).mpr (hbound x y hxy)
    |>.trans_eq (by rw [div_div, mul_comm])

/-- Pointwise Hölder conjugation preserves `IsLogHolderOnTorus` within $\mathcal{P}(\mathbb{T}^n)$.
-/
theorem IsLogHolderOnTorus.torusConjExponent (hp_log : IsLogHolderOnTorus p) (hp : MemTorusP p) :
    IsLogHolderOnTorus (PaperLib.UnitAddTorus.torusConjExponent p) := by
  obtain ⟨c, hc, hbound⟩ := isLogHolderOnTorus_iff_forall_ne.mp hp_log
  have hsub : 0 < torusExpInf p - 1 := sub_pos.mpr hp.2.2.1
  refine isLogHolderOnTorus_iff_forall_ne.mpr
    ⟨c / (torusExpInf p - 1) ^ 2, div_pos hc (sq_pos_of_pos hsub), fun x y hxy ↦ ?_⟩
  have hx1 : 0 < p x - 1 := sub_pos.mpr (hp.one_lt x)
  have hy1 : 0 < p y - 1 := sub_pos.mpr (hp.one_lt y)
  have hdiff : PaperLib.UnitAddTorus.torusConjExponent p x -
      PaperLib.UnitAddTorus.torusConjExponent p y =
      (p y - p x) / ((p x - 1) * (p y - 1)) := by
    rw [torusConjExponent_apply, torusConjExponent_apply]; field_simp [hx1.ne', hy1.ne']; ring
  have hden : (torusExpInf p - 1) ^ 2 ≤ (p x - 1) * (p y - 1) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_right (hp.memTorusP1.memTorusP0.torusExpInf_le x) 1)
      (sub_le_sub_right (hp.memTorusP1.memTorusP0.torusExpInf_le y) 1) hsub.le hx1.le
  rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hx1 hy1)]
  calc |p x - p y| / ((p x - 1) * (p y - 1))
    _ ≤ |p x - p y| / (torusExpInf p - 1) ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hsub) hden
    _ ≤ (c / (-Real.log (dist x y))) / (torusExpInf p - 1) ^ 2 :=
      div_le_div_of_nonneg_right (hbound x y hxy) (sq_nonneg _)
    _ = (c / (torusExpInf p - 1) ^ 2) / (-Real.log (dist x y)) := by rw [div_right_comm]

end ExponentCalculus

/-! ### 3. Variable Modulars, Luxemburg Norms, Homogeneity, and Complex Spaces -/

/-- Extended nonnegative variable exponent modular
$\varrho_{p(\cdot)}(g) = \int_{\mathbb{T}^n} g(x)^{p(x)}\,dx$ on `UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusVarModularENNReal {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (g : UnitAddTorus (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, g x ^ p x

/-- Definitional unfolding of `torusVarModularENNReal`. -/
lemma torusVarModularENNReal_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    torusVarModularENNReal p g = ∫⁻ x, g x ^ p x := rfl

@[simp]
lemma torusVarModularENNReal_zero {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : ∀ x, 0 < p x) :
    torusVarModularENNReal p (fun _ ↦ 0) = 0 := by
  simp [torusVarModularENNReal, ENNReal.zero_rpow_of_pos (hp _)]

@[simp]
lemma torusVarModularENNReal_one {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    torusVarModularENNReal p (fun _ ↦ 1) = 1 := by
  simp [torusVarModularENNReal]

/-- Extended nonnegative Luxemburg (quasi-)norm
$\|g\|_{L^{p(\cdot)}(\mathbb{T}^n)} = \inf\{\eta \in (0, \infty) :
  \varrho_{p(\cdot)}(g / \eta) \le 1\}$. -/
@[expose] noncomputable def torusVarLpNormENNReal {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (g : UnitAddTorus (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ torusVarModularENNReal p (fun x ↦ g x / η) ≤ 1}

/-- Definitional unfolding of `torusVarLpNormENNReal`. -/
lemma torusVarLpNormENNReal_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    torusVarLpNormENNReal p g =
      sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ torusVarModularENNReal p (fun x ↦ g x / η) ≤ 1} := rfl

/-- Upper bound for `torusVarLpNormENNReal` from an admissible parameter $\eta \in (0, \infty)$. -/
lemma torusVarLpNormENNReal_le_of_modular_le_one {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    {g : UnitAddTorus (Fin n) → ℝ≥0∞} {η : ℝ≥0∞} (hη0 : 0 < η) (hηtop : η < ⊤)
    (hmod : torusVarModularENNReal p (fun x ↦ g x / η) ≤ 1) :
    torusVarLpNormENNReal p g ≤ η := by
  rw [torusVarLpNormENNReal_def]; exact sInf_le ⟨hη0, hηtop, hmod⟩

@[simp]
lemma torusVarLpNormENNReal_zero {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : ∀ x, 0 < p x) :
    torusVarLpNormENNReal p (fun _ ↦ 0) = 0 := by
  refine le_antisymm (le_of_forall_gt fun a ha ↦ ?_) zero_le
  obtain ⟨r, _, hr0, hra⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  refine (torusVarLpNormENNReal_le_of_modular_le_one hr0 ENNReal.ofReal_lt_top ?_).trans_lt hra
  simp [torusVarModularENNReal_zero hp]

section LuxemburgHomogeneity

variable {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
  {g g₁ g₂ : UnitAddTorus (Fin n) → ℝ≥0∞}

/-- Helper: $a \le b$ in `ℝ≥0∞` from $a \le b + \varepsilon$ for all $\varepsilon > 0$. -/
lemma ennreal_le_of_forall_pos_le_add {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b := by
  have htop : ∀ ε : ℝ, b + ENNReal.ofReal ε ≠ ⊤ := fun _ ↦
    ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (htop 1) (h 1 one_pos)),
    ← ENNReal.ofReal_toReal hb]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hmono := ENNReal.toReal_mono (htop ε) (h ε hε)
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hmono

/-- Pointwise monotonicity of `torusVarModularENNReal` when $p \ge 0$. -/
lemma torusVarModularENNReal_mono (hp : ∀ x, 0 ≤ p x) (hfg : ∀ x, g₁ x ≤ g₂ x) :
    torusVarModularENNReal p g₁ ≤ torusVarModularENNReal p g₂ := by
  rw [torusVarModularENNReal_def, torusVarModularENNReal_def]
  exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hfg x) (hp x)

/-- Almost-everywhere congruence of `torusVarModularENNReal`. -/
lemma torusVarModularENNReal_congr_ae (hfg : g₁ =ᵐ[volume] g₂) :
    torusVarModularENNReal p g₁ = torusVarModularENNReal p g₂ := by
  rw [torusVarModularENNReal_def, torusVarModularENNReal_def]
  exact lintegral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Pointwise monotonicity of `torusVarLpNormENNReal` when $p \ge 0$. -/
theorem torusVarLpNormENNReal_mono (hp : ∀ x, 0 ≤ p x) (hfg : ∀ x, g₁ x ≤ g₂ x) :
    torusVarLpNormENNReal p g₁ ≤ torusVarLpNormENNReal p g₂ := by
  rw [torusVarLpNormENNReal_def, torusVarLpNormENNReal_def]
  exact sInf_le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ ⟨hη0, hηtop,
    (torusVarModularENNReal_mono hp fun x ↦ ENNReal.div_le_div_right (hfg x) η).trans hmod⟩

/-- Almost-everywhere monotonicity of `torusVarLpNormENNReal` when $p \ge 0$. -/
theorem torusVarLpNormENNReal_mono_ae (hp : ∀ x, 0 ≤ p x) (hfg : ∀ᵐ x ∂volume, g₁ x ≤ g₂ x) :
    torusVarLpNormENNReal p g₁ ≤ torusVarLpNormENNReal p g₂ := by
  rw [torusVarLpNormENNReal_def, torusVarLpNormENNReal_def]
  refine sInf_le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ ⟨hη0, hηtop, ?_⟩
  rw [torusVarModularENNReal_def] at hmod ⊢
  exact (lintegral_mono_ae (hfg.mono fun x hx ↦
    ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hx η) (hp x))).trans hmod

/-- Almost-everywhere congruence of `torusVarLpNormENNReal`. -/
theorem torusVarLpNormENNReal_congr_ae (hfg : g₁ =ᵐ[volume] g₂) :
    torusVarLpNormENNReal p g₁ = torusVarLpNormENNReal p g₂ := by
  rw [torusVarLpNormENNReal_def, torusVarLpNormENNReal_def]; congr 1; ext η
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [torusVarModularENNReal_congr_ae (g₂ := fun x ↦ g₂ x / η) (hfg.mono fun x hx ↦ by simp [hx])]

private lemma le_sInf_mul {S : Set ℝ≥0∞} {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (h : ∀ ξ ∈ S, a ≤ ξ * b) : a ≤ sInf S * b :=
  (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mp <|
    le_sInf fun ξ hξ ↦ (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mpr (h ξ hξ)

private lemma torusVarLpNormENNReal_const_mul_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    torusVarLpNormENNReal p (fun x ↦ c * g x) ≤ c * torusVarLpNormENNReal p g := by
  rw [torusVarLpNormENNReal_def (g := g), mul_comm]
  refine le_sInf_mul hc0 hc fun ξ ⟨hξ0, hξtop, hmod⟩ ↦ mul_comm c ξ ▸
    torusVarLpNormENNReal_le_of_modular_le_one (ENNReal.mul_pos hc0 hξ0.ne')
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hξtop) (by
        rw [torusVarModularENNReal_def] at hmod ⊢
        refine hmod.trans_eq' (lintegral_congr fun x ↦ ?_)
        congr 1
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_comm c⁻¹ ξ⁻¹, mul_assoc,
          ← mul_assoc c⁻¹ c, ENNReal.inv_mul_cancel hc0 hc, one_mul])

/-- Positive homogeneity of `torusVarLpNormENNReal` for finite scalars $c \in [0, \infty)$. -/
theorem torusVarLpNormENNReal_const_mul (hp : ∀ x, 0 < p x) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    torusVarLpNormENNReal p (fun x ↦ c * g x) = c * torusVarLpNormENNReal p g := by
  by_cases hc0 : c = 0
  · subst hc0; simp [torusVarLpNormENNReal_zero hp]
  · refine le_antisymm (torusVarLpNormENNReal_const_mul_le hc0 hc) ?_
    have hinv := torusVarLpNormENNReal_const_mul_le (p := p) (g := fun x ↦ c * g x)
      (ENNReal.inv_ne_zero.mpr hc) (ENNReal.inv_ne_top.mpr hc0)
    rw [show (fun x ↦ c⁻¹ * (c * g x)) = g from funext fun x ↦ by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]] at hinv
    exact (mul_le_mul_right hinv c).trans_eq
      (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul])

private lemma rpow_torusVarLpNormENNReal_le {s : ℝ} (hs : 0 < s)
    (p : UnitAddTorus (Fin n) → ℝ) (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    torusVarLpNormENNReal (fun x ↦ s * p x) g ^ s ≤
      torusVarLpNormENNReal p (fun x ↦ g x ^ s) := by
  rw [torusVarLpNormENNReal_def (p := p)]
  exact le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ (ENNReal.rpow_le_rpow
    (torusVarLpNormENNReal_le_of_modular_le_one (ENNReal.rpow_pos (p := 1 / s) hη0 hηtop.ne)
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hηtop.ne))
      (by
        rw [torusVarModularENNReal_def] at hmod ⊢
        exact hmod.trans_eq' <| lintegral_congr fun x ↦ by
          rw [ENNReal.rpow_mul, ENNReal.div_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs.ne', ENNReal.rpow_one])) hs.le).trans_eq
    (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one])

/-- Exponent power homogeneity:
$\|g^s\|_{L^{p(\cdot)}(\mathbb{T}^n)} = \|g\|_{L^{s p(\cdot)}(\mathbb{T}^n)}^s$ for $s > 0$. -/
theorem torusVarLpNormENNReal_rpow {s : ℝ} (hs : 0 < s) :
    torusVarLpNormENNReal p (fun x ↦ g x ^ s) =
      torusVarLpNormENNReal (fun x ↦ s * p x) g ^ s := by
  refine le_antisymm ?_ (rpow_torusVarLpNormENNReal_le hs p g)
  have h := rpow_torusVarLpNormENNReal_le (inv_pos.mpr hs) (fun x ↦ s * p x) (fun x ↦ g x ^ s)
  rw [show (fun x ↦ s⁻¹ * (s * p x)) = p from funext fun x ↦ inv_mul_cancel_left₀ hs.ne' (p x),
    show (fun x ↦ (g x ^ s) ^ s⁻¹) = g from funext fun x ↦ by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]] at h
  exact (ENNReal.rpow_le_rpow h hs.le).trans_eq'
    (by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one])

/-- Explicit constant-exponent evaluation: for $c > 0$,
$\|g\|_{L^c(\mathbb{T}^n)} = (\int_{\mathbb{T}^n} g(x)^c\,dx)^{1/c}$. -/
theorem torusVarLpNormENNReal_const {c : ℝ} (hc : 0 < c)
    (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    torusVarLpNormENNReal (fun _ ↦ c) g = (∫⁻ x, g x ^ c) ^ (1 / c) := by
  set I : ℝ≥0∞ := ∫⁻ x, g x ^ c
  have hset : {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧
      torusVarModularENNReal (fun _ ↦ c) (fun x ↦ g x / η) ≤ 1} =
      {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ I ^ (1 / c) ≤ η} := by
    ext η; refine and_congr_right fun hη0 ↦ and_congr_right fun hηtop ↦ ?_
    have hmod_eq : torusVarModularENNReal (fun _ ↦ c) (fun x ↦ g x / η) = I * (η ^ c)⁻¹ := by
      rw [torusVarModularENNReal_def]
      simp_rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hc.le, ENNReal.inv_rpow]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hη0 hηtop.ne).ne'),
        mul_comm]
    rw [hmod_eq, ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.rpow_pos hη0 hηtop.ne).ne'
      (ENNReal.rpow_ne_top_of_nonneg hc.le hηtop.ne), one_mul]
    exact ⟨fun hle ↦ (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hc.le)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hc.ne', ENNReal.rpow_one]),
      fun hle ↦ (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hc.ne', ENNReal.rpow_one] :
        I = (I ^ (1 / c)) ^ c).trans_le (ENNReal.rpow_le_rpow hle hc.le)⟩
  rw [torusVarLpNormENNReal_def, hset]; set a := I ^ (1 / c)
  refine le_antisymm ?_ (le_sInf fun _ hη ↦ hη.2.2)
  by_cases ha : a = ⊤
  · rw [ha]; exact le_top
  · exact ennreal_le_of_forall_pos_le_add ha fun ε hε ↦ sInf_le
      ⟨(ENNReal.ofReal_pos.mpr hε).trans_le le_add_self,
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ha, ENNReal.ofReal_lt_top⟩, le_self_add⟩

end LuxemburgHomogeneity

/-- Variable exponent modular $\varrho_{p(\cdot)}(f) = \int_{\mathbb{T}^n} \|f(x)\|^{p(x)}\,dx$. -/
@[expose] noncomputable def torusVarModular {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) : ℝ≥0∞ := torusVarModularENNReal p (fun x ↦ ‖f x‖ₑ)

/-- Definitional unfolding of `torusVarModular`. -/
lemma torusVarModular_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    torusVarModular p f = torusVarModularENNReal p (fun x ↦ ‖f x‖ₑ) := rfl

@[simp] lemma torusVarModular_zero {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : ∀ x, 0 < p x) :
    torusVarModular p 0 = 0 := by simp [torusVarModular, torusVarModularENNReal_zero hp]

@[simp] lemma torusVarModular_neg {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) : torusVarModular p (-f) = torusVarModular p f := by
  simp [torusVarModular]

/-- Variable exponent Luxemburg (quasi-)norm $\|f\|_{L^{p(\cdot)}(\mathbb{T}^n)}$. -/
@[expose] noncomputable def torusVarLpNorm {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) : ℝ≥0∞ := torusVarLpNormENNReal p (fun x ↦ ‖f x‖ₑ)

/-- Definitional unfolding of `torusVarLpNorm`. -/
lemma torusVarLpNorm_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    torusVarLpNorm p f = torusVarLpNormENNReal p (fun x ↦ ‖f x‖ₑ) := rfl

@[simp] lemma torusVarLpNorm_zero {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : ∀ x, 0 < p x) :
    torusVarLpNorm p 0 = 0 := by simp [torusVarLpNorm, torusVarLpNormENNReal_zero hp]

@[simp] lemma torusVarLpNorm_neg {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) : torusVarLpNorm p (-f) = torusVarLpNorm p f := by
  simp [torusVarLpNorm]

/-- Membership predicate for $L^{p(\cdot)}(\mathbb{T}^n; \mathbb{C})$. -/
@[expose] def MemTorusVarLp {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧ ∃ η : ℝ, 0 < η ∧ torusVarModular p (fun x ↦ (η : ℂ)⁻¹ • f x) < ⊤

/-- Definitional unfolding of `MemTorusVarLp`. -/
lemma memTorusVarLp_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    MemTorusVarLp p f = (AEStronglyMeasurable f volume ∧
      ∃ η : ℝ, 0 < η ∧ torusVarModular p (fun x ↦ (η : ℂ)⁻¹ • f x) < ⊤) := rfl

@[grind =] lemma memTorusVarLp_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    {f : UnitAddTorus (Fin n) → ℂ} : MemTorusVarLp p f ↔ AEStronglyMeasurable f volume ∧
      ∃ η : ℝ, 0 < η ∧ torusVarModular p (fun x ↦ (η : ℂ)⁻¹ • f x) < ⊤ := Iff.rfl

/-- The zero function belongs to $L^{p(\cdot)}(\mathbb{T}^n; \mathbb{C})$ whenever $p > 0$. -/
lemma memTorusVarLp_zero {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : ∀ x, 0 < p x) :
    MemTorusVarLp p 0 :=
  ⟨aestronglyMeasurable_zero, 1, zero_lt_one, by
    rw [show (fun x : UnitAddTorus (Fin n) ↦
      (((1 : ℝ) : ℂ)⁻¹ • (0 : UnitAddTorus (Fin n) → ℂ) x)) = 0 by ext; simp,
      torusVarModular_zero hp]; exact ENNReal.zero_lt_top⟩

section LuxemburgNormCalculus

variable {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
  {g g₁ g₂ : UnitAddTorus (Fin n) → ℝ≥0∞} {f₁ f₂ : UnitAddTorus (Fin n) → ℂ}

private lemma modular_le_rpow_mul_div (hp : MemTorusP0 p) {r : ℝ} (hr1 : 1 ≤ r) :
    torusVarModularENNReal p g ≤
      ENNReal.ofReal (r ^ torusExpSup p) *
        torusVarModularENNReal p (fun x ↦ g x / ENNReal.ofReal r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let a : ℝ≥0∞ := ENNReal.ofReal r
  have ha0 : 0 < a := ENNReal.ofReal_pos.mpr hr0
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin : (a⁻¹) ^ torusExpSup p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.torusExpSup_pos.le (ENNReal.inv_ne_top.mpr ha0.ne')
  have hstep : (a⁻¹) ^ torusExpSup p * torusVarModularENNReal p g ≤
      torusVarModularENNReal p (fun x ↦ g x / a) := by
    rw [torusVarModularENNReal_def, torusVarModularENNReal_def, ← lintegral_const_mul' _ _ hfin]
    exact lintegral_mono fun x ↦ (mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hr1)) (hp.le_torusExpSup x)) _).trans_eq
      (by rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (hp.pos x).le])
  have hmul := mul_le_mul_right hstep (a ^ torusExpSup p)
  rwa [ENNReal.inv_rpow, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.rpow_pos ha0 hat).ne'
    (ENNReal.rpow_ne_top_of_nonneg hp.torusExpSup_pos.le hat), one_mul,
    ENNReal.ofReal_rpow_of_pos hr0] at hmul

/-- Unit-ball modular equivalence: for $p \in \mathcal{P}_0(\mathbb{T}^n)$,
$\|g\|_{L^{p(\cdot)}(\mathbb{T}^n)} \le 1 \iff \varrho_{p(\cdot)}(g) \le 1$. -/
theorem torusVarLpNormENNReal_le_one_iff (hp : MemTorusP0 p) :
    torusVarLpNormENNReal p g ≤ 1 ↔ torusVarModularENNReal p g ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hmod ↦ torusVarLpNormENNReal_le_of_modular_le_one zero_lt_one
    ENNReal.one_lt_top (by simpa using hmod)⟩
  have hseq : ∀ k : ℕ, torusVarModularENNReal p g ≤
      ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 1)) ^ torusExpSup p) := fun k ↦ by
    let r : ℝ := 1 + 1 / ((k : ℝ) + 1)
    have hr1 : 1 < r := lt_add_of_pos_right 1 (by positivity)
    obtain ⟨η, ⟨_, _, hmod⟩, hηlt⟩ := sInf_lt_iff.mp (hle.trans_lt (ENNReal.one_lt_ofReal.mpr hr1))
    have hdiv := (torusVarModularENNReal_mono (fun x ↦ (hp.pos x).le) fun x ↦
      ENNReal.div_le_div_left hηlt.le _).trans hmod
    exact (modular_le_rpow_mul_div hp hr1.le).trans ((mul_le_mul_right hdiv _).trans_eq (mul_one _))
  have ht1 : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  rw [add_zero] at ht1
  have ht2 := ht1.rpow_const (p := torusExpSup p) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at ht2
  exact ge_of_tendsto (by simpa using ENNReal.tendsto_ofReal ht2) (Eventually.of_forall hseq)

/-- Exact modular attainment: if $p \in \mathcal{P}_0(\mathbb{T}^n)$ and
$0 < \lambda = \|g\|_{L^{p(\cdot)}(\mathbb{T}^n)} < \infty$, then
$\varrho_{p(\cdot)}(g / \lambda) = 1$. -/
theorem torusVarModularENNReal_div_norm_eq_one (hp : MemTorusP0 p)
    (hpos : 0 < torusVarLpNormENNReal p g) (htop : torusVarLpNormENNReal p g < ⊤) :
    torusVarModularENNReal p (fun x ↦ g x / torusVarLpNormENNReal p g) = 1 := by
  set lam := torusVarLpNormENNReal p g
  have hle : torusVarModularENNReal p (fun x ↦ g x / lam) ≤ 1 :=
    (torusVarLpNormENNReal_le_one_iff hp).mp <| by
      simp_rw [ENNReal.div_eq_inv_mul]
      rw [torusVarLpNormENNReal_const_mul hp.pos (ENNReal.inv_ne_top.mpr hpos.ne'),
        ENNReal.inv_mul_cancel hpos.ne' htop.ne]
  refine le_antisymm hle ?_
  have hseq : ∀ k : ℕ, ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ torusExpSup p) ≤
      torusVarModularENNReal p (fun x ↦ g x / lam) := fun k ↦ by
    let r : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have hr0 : 0 < r := by
      have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith [(div_lt_one (by positivity : 0 < (k : ℝ) + 2)).mpr hk2]
    have hr1 : r < 1 := sub_lt_self 1 (by positivity)
    let η : ℝ≥0∞ := ENNReal.ofReal r * lam
    have hη_lt : η < lam := by
      dsimp [η]; rw [mul_comm]; conv_rhs => rw [← mul_one lam]
      exact ENNReal.mul_lt_mul_right hpos.ne' htop.ne (ENNReal.ofReal_lt_one.mpr hr1)
    have hgt1 : 1 ≤ torusVarModularENNReal p (fun x ↦ g x / η) := (not_le.mp fun hm ↦
      hη_lt.not_ge (torusVarLpNormENNReal_le_of_modular_le_one
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr0).ne' hpos.ne')
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop) hm)).le
    have hdom := modular_le_rpow_mul_div (g := fun x ↦ g x / η) hp (one_le_inv₀ hr0 |>.mpr hr1.le)
    have hcongr : (fun x ↦ (g x / η) / ENNReal.ofReal r⁻¹) = fun x ↦ g x / lam := funext fun x ↦ by
      dsimp [η]; rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.ofReal_inv_of_pos hr0, inv_inv,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hr0).ne') (Or.inl ENNReal.ofReal_ne_top),
        mul_assoc (ENNReal.ofReal r)⁻¹, ← mul_assoc (ENNReal.ofReal r),
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [hcongr] at hdom
    have hmul := mul_le_mul_right (hgt1.trans hdom) (ENNReal.ofReal (r ^ torusExpSup p))
    rwa [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
      ← Real.mul_rpow hr0.le (inv_nonneg.mpr hr0.le), mul_inv_cancel₀ hr0.ne',
      Real.one_rpow, ENNReal.ofReal_one, one_mul] at hmul
  have ht1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  rw [sub_zero] at ht1
  have ht2 := ht1.rpow_const (p := torusExpSup p) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at ht2
  exact le_of_tendsto (by simpa using ENNReal.tendsto_ofReal ht2) (Eventually.of_forall hseq)

theorem torusVarLpNormENNReal_one (hp : MemTorusP0 p) :
    torusVarLpNormENNReal p (fun _ ↦ 1) = 1 := by
  refine le_antisymm ((torusVarLpNormENNReal_le_one_iff hp).mpr (by simp))
    (le_of_not_gt fun hlt ↦ ?_)
  by_cases h0 : torusVarLpNormENNReal p (fun _ ↦ 1) = 0
  · have hm : torusVarModularENNReal p (fun _ ↦ 2) ≤ 1 := (torusVarLpNormENNReal_le_one_iff hp).mp
      (by rw [show (fun _ : UnitAddTorus (Fin n) ↦ (2 : ℝ≥0∞)) = fun _ ↦ 2 * 1 by ext; simp,
        torusVarLpNormENNReal_const_mul hp.pos (by norm_num), h0, mul_zero]; exact zero_le_one)
    have hge : (2 : ℝ≥0∞) ^ torusExpInf p ≤ torusVarModularENNReal p (fun _ ↦ 2) := by
      rw [torusVarModularENNReal_def]
      exact (by simp : (2 : ℝ≥0∞) ^ torusExpInf p = ∫⁻ _ : UnitAddTorus (Fin n),
        (2 : ℝ≥0∞) ^ torusExpInf p).trans_le (lintegral_mono fun x ↦
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (hp.torusExpInf_le x))
    exact (ENNReal.one_lt_rpow (by norm_num) hp.2.2.1).not_ge (hge.trans hm)
  · have hpos : 0 < torusVarLpNormENNReal p (fun _ ↦ 1) := pos_iff_ne_zero.mpr h0
    have heq := torusVarModularENNReal_div_norm_eq_one hp hpos (hlt.trans_le le_top)
    set lam := torusVarLpNormENNReal p (fun _ ↦ 1)
    have hgt1 : 1 < lam⁻¹ := by rw [← inv_one]; exact ENNReal.inv_lt_inv.mpr hlt
    have hge : (lam⁻¹) ^ torusExpInf p ≤ torusVarModularENNReal p (fun _ ↦ 1 / lam) := by
      rw [torusVarModularENNReal_def]
      exact (by simp : (lam⁻¹) ^ torusExpInf p = ∫⁻ _ : UnitAddTorus (Fin n),
        (lam⁻¹) ^ torusExpInf p).trans_le (lintegral_mono fun x ↦ by
          rw [one_div]; exact ENNReal.rpow_le_rpow_of_exponent_le hgt1.le (hp.torusExpInf_le x))
    exact (ENNReal.one_lt_rpow hgt1 hp.2.2.1).not_ge (hge.trans_eq heq)

/-- Borel measurability of $x \mapsto u(x)^{p(x)}$ when $u$ and $p > 0$ are Borel measurable. -/
lemma measurable_ennreal_rpow_of_pos {u : UnitAddTorus (Fin n) → ℝ≥0∞}
    (hu : Measurable u) (hp_m : Measurable p) (hp_pos : ∀ x, 0 < p x) :
    Measurable fun x ↦ u x ^ p x := by
  have heq : (fun x ↦ u x ^ p x) =
      fun x ↦ if u x = ⊤ then ⊤ else ENNReal.ofReal ((u x).toReal ^ p x) := funext fun x ↦ by
    by_cases htop : u x = ⊤
    · simp [htop, ENNReal.top_rpow_of_pos (hp_pos x)]
    · simp only [htop, ↓reduceIte]
      by_cases h0 : u x = 0
      · simp [h0, ENNReal.zero_rpow_of_pos (hp_pos x), Real.zero_rpow (hp_pos x).ne']
      · rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const
    (ENNReal.measurable_ofReal.comp (hu.ennreal_toReal.pow hp_m))

/-- Almost-everywhere measurability of $x \mapsto u(x)^{p(x)}$ when $u$ is a.e. measurable and
$p > 0$ is Borel measurable. -/
lemma aemeasurable_ennreal_rpow_of_pos {u : UnitAddTorus (Fin n) → ℝ≥0∞}
    (hu : AEMeasurable u volume) (hp_m : Measurable p) (hp_pos : ∀ x, 0 < p x) :
    AEMeasurable (fun x ↦ u x ^ p x) volume :=
  (measurable_ennreal_rpow_of_pos hu.measurable_mk hp_m hp_pos).aemeasurable.congr
    (hu.ae_eq_mk.symm.mono fun x hx ↦ by dsimp; rw [hx])

private lemma ennreal_rpow_convex_comb {a b : ℝ≥0∞} {θ₁ θ₂ r : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsum : θ₁ + θ₂ = 1) (hr : 1 ≤ r) :
    (ENNReal.ofReal θ₁ * a + ENNReal.ofReal θ₂ * b) ^ r ≤
      ENNReal.ofReal θ₁ * a ^ r + ENNReal.ofReal θ₂ * b ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  by_cases ha : a = ⊤
  · subst ha; rw [ENNReal.top_rpow_of_pos hr0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ₁).ne',
      top_add (a := ENNReal.ofReal θ₂ * b ^ r)]; exact le_top
  · by_cases hb : b = ⊤
    · subst hb; rw [ENNReal.top_rpow_of_pos hr0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ₂).ne',
        add_top (a := ENNReal.ofReal θ₁ * a ^ r)]; exact le_top
    · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        ← ENNReal.ofReal_mul hθ₁.le, ← ENNReal.ofReal_mul hθ₂.le,
        ← ENNReal.ofReal_add (mul_nonneg hθ₁.le ENNReal.toReal_nonneg)
          (mul_nonneg hθ₂.le ENNReal.toReal_nonneg),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
        ← ENNReal.ofReal_mul hθ₁.le, ← ENNReal.ofReal_mul hθ₂.le,
        ← ENNReal.ofReal_add (mul_nonneg hθ₁.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (mul_nonneg hθ₂.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
      exact ENNReal.ofReal_le_ofReal <| (convexOn_rpow hr).2
        (Set.mem_Ici.mpr ENNReal.toReal_nonneg) (Set.mem_Ici.mpr ENNReal.toReal_nonneg)
        hθ₁.le hθ₂.le hsum

/-- Sharp Banach triangle inequality for $p \in \mathcal{P}_1(\mathbb{T}^n)$:
$\|g_1 + g_2\|_{L^{p(\cdot)}(\mathbb{T}^n)} \le
\|g_1\|_{L^{p(\cdot)}(\mathbb{T}^n)} + \|g_2\|_{L^{p(\cdot)}(\mathbb{T}^n)}$. -/
theorem torusVarLpNormENNReal_add_le (hp : MemTorusP1 p) (hg₁ : AEMeasurable g₁ volume) :
    torusVarLpNormENNReal p (fun x ↦ g₁ x + g₂ x) ≤
      torusVarLpNormENNReal p g₁ + torusVarLpNormENNReal p g₂ := by
  by_cases htop : torusVarLpNormENNReal p g₁ + torusVarLpNormENNReal p g₂ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨h₁t, h₂t⟩ := ENNReal.add_ne_top.mp htop
    refine ennreal_le_of_forall_pos_le_add htop fun ε hε ↦ ?_
    let r₁ : ℝ := (torusVarLpNormENNReal p g₁).toReal + ε / 2
    let r₂ : ℝ := (torusVarLpNormENNReal p g₂).toReal + ε / 2
    have hr₁ : 0 < r₁ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (half_pos hε)
    have hr₂ : 0 < r₂ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (half_pos hε)
    have hle₁ : torusVarLpNormENNReal p g₁ ≤ ENNReal.ofReal r₁ :=
      ENNReal.ofReal_toReal h₁t ▸ ENNReal.ofReal_le_ofReal (by dsimp [r₁]; linarith)
    have hle₂ : torusVarLpNormENNReal p g₂ ≤ ENNReal.ofReal r₂ :=
      ENNReal.ofReal_toReal h₂t ▸ ENNReal.ofReal_le_ofReal (by dsimp [r₂]; linarith)
    have hm₁ : torusVarModularENNReal p (fun x ↦ g₁ x / ENNReal.ofReal r₁) ≤ 1 :=
      (torusVarLpNormENNReal_le_one_iff hp.memTorusP0).mp <| by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [torusVarLpNormENNReal_const_mul hp.memTorusP0.pos
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr₁).ne')]
        exact (mul_le_mul_right hle₁ _).trans_eq
          (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr₁).ne' ENNReal.ofReal_ne_top)
    have hm₂ : torusVarModularENNReal p (fun x ↦ g₂ x / ENNReal.ofReal r₂) ≤ 1 :=
      (torusVarLpNormENNReal_le_one_iff hp.memTorusP0).mp <| by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [torusVarLpNormENNReal_const_mul hp.memTorusP0.pos
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr₂).ne')]
        exact (mul_le_mul_right hle₂ _).trans_eq
          (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr₂).ne' ENNReal.ofReal_ne_top)
    let r : ℝ := r₁ + r₂
    have hr : 0 < r := add_pos hr₁ hr₂
    let θ₁ : ℝ := r₁ / r
    let θ₂ : ℝ := r₂ / r
    have hθ₁ : 0 < θ₁ := div_pos hr₁ hr
    have hθ₂ : 0 < θ₂ := div_pos hr₂ hr
    have hθ_sum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂, r]; field_simp [hr.ne']
    have hmod : torusVarModularENNReal p (fun x ↦ (g₁ x + g₂ x) / ENNReal.ofReal r) ≤ 1 := by
      rw [torusVarModularENNReal_def]
      have hpt : ∀ x, ((g₁ x + g₂ x) / ENNReal.ofReal r) ^ p x ≤
          ENNReal.ofReal θ₁ * (g₁ x / ENNReal.ofReal r₁) ^ p x +
            ENNReal.ofReal θ₂ * (g₂ x / ENNReal.ofReal r₂) ^ p x := fun x ↦ by
        have hc₁ : ENNReal.ofReal θ₁ * (ENNReal.ofReal r₁)⁻¹ = (ENNReal.ofReal r)⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hr₁, ← ENNReal.ofReal_inv_of_pos hr,
            ← ENNReal.ofReal_mul hθ₁.le]; congr 1; dsimp [θ₁]; field_simp [hr₁.ne', hr.ne']
        have hc₂ : ENNReal.ofReal θ₂ * (ENNReal.ofReal r₂)⁻¹ = (ENNReal.ofReal r)⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hr₂, ← ENNReal.ofReal_inv_of_pos hr,
            ← ENNReal.ofReal_mul hθ₂.le]; congr 1; dsimp [θ₂]; field_simp [hr₂.ne', hr.ne']
        have hsplit : (g₁ x + g₂ x) / ENNReal.ofReal r =
            ENNReal.ofReal θ₁ * (g₁ x / ENNReal.ofReal r₁) +
              ENNReal.ofReal θ₂ * (g₂ x / ENNReal.ofReal r₂) := by
          simp_rw [ENNReal.div_eq_inv_mul, ← mul_assoc, hc₁, hc₂, mul_add]
        rw [hsplit]; exact ennreal_rpow_convex_comb hθ₁ hθ₂ hθ_sum (hp.one_le x)
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left' ((aemeasurable_ennreal_rpow_of_pos (hg₁.div_const _) hp.1
        hp.memTorusP0.pos).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← torusVarModularENNReal_def,
        ← torusVarModularENNReal_def]
      exact (add_le_add (mul_le_mul_right hm₁ _) (mul_le_mul_right hm₂ _)).trans_eq
        (by rw [mul_one, mul_one, ← ENNReal.ofReal_add hθ₁.le hθ₂.le, hθ_sum, ENNReal.ofReal_one])
    exact (torusVarLpNormENNReal_le_of_modular_le_one (ENNReal.ofReal_pos.mpr hr)
      ENNReal.ofReal_lt_top hmod).trans_eq (by
        dsimp [r, r₁, r₂]
        rw [show (torusVarLpNormENNReal p g₁).toReal + ε / 2 +
          ((torusVarLpNormENNReal p g₂).toReal + ε / 2) =
          (torusVarLpNormENNReal p g₁).toReal + (torusVarLpNormENNReal p g₂).toReal + ε by ring,
          ENNReal.ofReal_add (by positivity) hε.le,
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal h₁t, ENNReal.ofReal_toReal h₂t])

/-- Complex-valued triangle inequality for $p \in \mathcal{P}_1(\mathbb{T}^n)$. -/
theorem torusVarLpNorm_add_le (hp : MemTorusP1 p) (hf₁ : AEStronglyMeasurable f₁ volume) :
    torusVarLpNorm p (f₁ + f₂) ≤ torusVarLpNorm p f₁ + torusVarLpNorm p f₂ := by
  rw [torusVarLpNorm_def, torusVarLpNorm_def, torusVarLpNorm_def]
  exact (torusVarLpNormENNReal_mono (fun x ↦ (hp.memTorusP0.pos x).le) fun x ↦ eNorm_add_le _ _
    ).trans (torusVarLpNormENNReal_add_le hp hf₁.eNorm)

/-- $s$-norm subadditivity for $p \in \mathcal{P}_0(\mathbb{T}^n)$ with $s = \min(1, p_-)$. -/
theorem rpow_torusVarLpNormENNReal_add_le (hp : MemTorusP0 p) (hg₁ : AEMeasurable g₁ volume) :
    torusVarLpNormENNReal p (fun x ↦ g₁ x + g₂ x) ^ min 1 (torusExpInf p) ≤
      torusVarLpNormENNReal p g₁ ^ min 1 (torusExpInf p) +
        torusVarLpNormENNReal p g₂ ^ min 1 (torusExpInf p) := by
  let s : ℝ := min 1 (torusExpInf p)
  have hs0 : 0 < s := lt_min zero_lt_one hp.2.2.1
  let ps : UnitAddTorus (Fin n) → ℝ := fun x ↦ p x / s
  have hps : MemTorusP1 ps := memTorusP1_iff_exists_bounds.mpr ⟨hp.1.div_const s,
    fun x ↦ (one_le_div hs0).mpr ((min_le_right 1 (torusExpInf p)).trans (hp.torusExpInf_le x)),
    ⟨torusExpSup p / s, fun x ↦ div_le_div_of_nonneg_right (hp.le_torusExpSup x) hs0.le⟩⟩
  have hpow : ∀ h : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal p h ^ s = torusVarLpNormENNReal ps (fun x ↦ h x ^ s) := fun h ↦ by
    rw [torusVarLpNormENNReal_rpow hs0,
      show (fun x ↦ s * ps x) = p from funext fun x ↦ mul_div_cancel₀ (p x) hs0.ne']
  rw [hpow, hpow, hpow]
  refine (torusVarLpNormENNReal_mono (fun x ↦ (hps.memTorusP0.pos x).le) fun x ↦
    ENNReal.rpow_add_le_add_rpow (g₁ x) (g₂ x) hs0.le (min_le_left _ _)).trans ?_
  exact torusVarLpNormENNReal_add_le hps
    (aemeasurable_ennreal_rpow_of_pos hg₁ measurable_const fun _ ↦ hs0)

/-- Quasi-triangle inequality for $p \in \mathcal{P}_0(\mathbb{T}^n)$ with constant
$2^{1/\min(1, p_-)}$. -/
theorem torusVarLpNormENNReal_add_le_rpow_two_mul (hp : MemTorusP0 p)
    (hg₁ : AEMeasurable g₁ volume) :
    torusVarLpNormENNReal p (fun x ↦ g₁ x + g₂ x) ≤
      (2 : ℝ≥0∞) ^ (1 / min 1 (torusExpInf p)) *
        (torusVarLpNormENNReal p g₁ + torusVarLpNormENNReal p g₂) := by
  let s : ℝ := min 1 (torusExpInf p)
  have hs0 : 0 < s := lt_min zero_lt_one hp.2.2.1
  have hrhs : torusVarLpNormENNReal p g₁ ^ s + torusVarLpNormENNReal p g₂ ^ s ≤
      2 * (torusVarLpNormENNReal p g₁ + torusVarLpNormENNReal p g₂) ^ s := by
    rw [two_mul]
    exact add_le_add (ENNReal.rpow_le_rpow le_self_add hs0.le)
      (ENNReal.rpow_le_rpow le_add_self hs0.le)
  have hpow := ENNReal.rpow_le_rpow ((rpow_torusVarLpNormENNReal_add_le hp hg₁).trans hrhs)
    (one_div_nonneg.mpr hs0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hs0.ne', ENNReal.rpow_one] at hpow

/-- Complex-valued quasi-triangle inequality for $p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
theorem torusVarLpNorm_add_le_rpow_two_mul (hp : MemTorusP0 p)
    (hf₁ : AEStronglyMeasurable f₁ volume) :
    torusVarLpNorm p (f₁ + f₂) ≤
      (2 : ℝ≥0∞) ^ (1 / min 1 (torusExpInf p)) *
        (torusVarLpNorm p f₁ + torusVarLpNorm p f₂) := by
  rw [torusVarLpNorm_def, torusVarLpNorm_def, torusVarLpNorm_def]
  exact (torusVarLpNormENNReal_mono (fun x ↦ (hp.pos x).le) fun x ↦ eNorm_add_le _ _).trans
    (torusVarLpNormENNReal_add_le_rpow_two_mul hp hf₁.eNorm)

/-- Monotone convergence for `torusVarLpNormENNReal` ($p \in \mathcal{P}_0(\mathbb{T}^n)$). -/
theorem torusVarLpNormENNReal_iSup_eq (hp : MemTorusP0 p)
    {u : ℕ → UnitAddTorus (Fin n) → ℝ≥0∞}
    (hmono : Monotone u) (hu : ∀ N, AEMeasurable (u N) volume) :
    torusVarLpNormENNReal p (fun x ↦ ⨆ N, u N x) = ⨆ N, torusVarLpNormENNReal p (u N) := by
  refine le_antisymm ?_ (iSup_le fun N ↦
    torusVarLpNormENNReal_mono (fun x ↦ (hp.pos x).le) fun x ↦ le_iSup (fun M ↦ u M x) N)
  set L : ℝ≥0∞ := ⨆ N, torusVarLpNormENNReal p (u N)
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  · refine ennreal_le_of_forall_pos_le_add hL fun ε hε ↦ ?_
    let η : ℝ≥0∞ := L + ENNReal.ofReal ε
    have hη0 : 0 < η := (ENNReal.ofReal_pos.mpr hε).trans_le le_add_self
    have hηt : η < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hL, ENNReal.ofReal_lt_top⟩
    have hmN : ∀ N, torusVarModularENNReal p (fun x ↦ u N x / η) ≤ 1 := fun N ↦
      (torusVarLpNormENNReal_le_one_iff hp).mp <| by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [torusVarLpNormENNReal_const_mul hp.pos (ENNReal.inv_ne_top.mpr hη0.ne')]
        exact (mul_le_mul_right ((le_iSup _ N).trans le_self_add) _).trans_eq
          (ENNReal.inv_mul_cancel hη0.ne' hηt.ne)
    refine torusVarLpNormENNReal_le_of_modular_le_one hη0 hηt ?_
    rw [torusVarModularENNReal_def]
    have hsup_eq : (fun x ↦ ((⨆ N, u N x) / η) ^ p x) = fun x ↦ ⨆ N, (u N x / η) ^ p x := by
      ext x; rw [ENNReal.div_eq_inv_mul, ENNReal.mul_iSup]
      simp_rw [← ENNReal.div_eq_inv_mul]
      exact tendsto_nhds_unique ((ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_ciSup
        (fun a b hab ↦ ENNReal.div_le_div_right (hmono hab x) η) (OrderTop.bddAbove _)))
        (tendsto_atTop_ciSup (fun a b hab ↦ ENNReal.rpow_le_rpow
          (ENNReal.div_le_div_right (hmono hab x) η) (hp.pos x).le) (OrderTop.bddAbove _))
    rw [hsup_eq, lintegral_iSup'
      (fun N ↦ aemeasurable_ennreal_rpow_of_pos ((hu N).div_const η) hp.1 hp.pos)
      (ae_of_all _ fun x a b hab ↦ ENNReal.rpow_le_rpow
        (ENNReal.div_le_div_right (hmono hab x) η) (hp.pos x).le)]
    exact iSup_le hmN

/-- Countable subadditivity of `torusVarLpNormENNReal` for $p \in \mathcal{P}_1(\mathbb{T}^n)$. -/
theorem torusVarLpNormENNReal_tsum_le (hp : MemTorusP1 p)
    {h : ℕ → UnitAddTorus (Fin n) → ℝ≥0∞} (hh : ∀ k, AEMeasurable (h k) volume) :
    torusVarLpNormENNReal p (fun x ↦ ∑' k, h k x) ≤ ∑' k, torusVarLpNormENNReal p (h k) := by
  have hfin : ∀ N : ℕ, torusVarLpNormENNReal p (fun x ↦ ∑ k ∈ Finset.range N, h k x) ≤
      ∑ k ∈ Finset.range N, torusVarLpNormENNReal p (h k) := fun N ↦ by
    induction N with
    | zero => simp [torusVarLpNormENNReal_zero hp.memTorusP0.pos]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact (torusVarLpNormENNReal_add_le hp
        (Finset.aemeasurable_fun_sum _ fun k _ ↦ hh k)).trans (add_le_add_left ih _)
  rw [show (fun x ↦ ∑' k, h k x) = fun x ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, h k x from
    funext fun _ ↦ ENNReal.tsum_eq_iSup_nat, torusVarLpNormENNReal_iSup_eq hp.memTorusP0
      (fun a b hab _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab))
      (fun N ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hh k)]
  exact iSup_le fun N ↦ (hfin N).trans (ENNReal.tsum_eq_iSup_nat ▸ le_iSup
    (fun M : ℕ ↦ ∑ k ∈ Finset.range M, torusVarLpNormENNReal p (h k)) N)

/-- Almost-everywhere finiteness from finite Luxemburg norm ($p \in \mathcal{P}_0(\mathbb{T}^n)$).
-/
theorem ae_lt_top_of_torusVarLpNormENNReal_lt_top (hp : MemTorusP0 p)
    (hg : AEMeasurable g volume) (htop : torusVarLpNormENNReal p g < ⊤) :
    ∀ᵐ x ∂volume, g x < ⊤ := by
  obtain ⟨η, ⟨_, hηt, hmod⟩, _⟩ := sInf_lt_iff.mp htop
  rw [torusVarModularENNReal_def] at hmod
  filter_upwards [ae_lt_top' (aemeasurable_ennreal_rpow_of_pos (hg.div_const η) hp.1 hp.pos)
    (hmod.trans_lt ENNReal.one_lt_top).ne] with x hx
  by_contra hgx; rw [not_lt, top_le_iff] at hgx
  rw [hgx, ENNReal.top_div_of_lt_top hηt, ENNReal.top_rpow_of_pos (hp.pos x)] at hx
  exact lt_irrefl ⊤ hx

end LuxemburgNormCalculus

/-! ### 4. Weighted Spaces, Power Scaling, Toroidal Power Weights, and Class $\mathcal{B}$ -/

/-- Constant-exponent weighted modular
$\varrho_{p_0, w}(f) = \int_{\mathbb{T}^n} \|f(x)\|^{p_0} w(x)\,dx$. -/
@[expose] noncomputable def torusWeightedLpModular {n : ℕ} (p₀ : ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ p₀ * w x

/-- Definitional unfolding of `torusWeightedLpModular`. -/
lemma torusWeightedLpModular_def {n : ℕ} (p₀ : ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedLpModular p₀ w f = ∫⁻ x, ‖f x‖ₑ ^ p₀ * w x := rfl

@[simp] lemma torusWeightedLpModular_zero {n : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) : torusWeightedLpModular p₀ w 0 = 0 := by
  simp [torusWeightedLpModular, ENNReal.zero_rpow_of_pos hp₀]

@[simp] lemma torusWeightedLpModular_neg {n : ℕ} (p₀ : ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedLpModular p₀ w (-f) = torusWeightedLpModular p₀ w f := by
  simp [torusWeightedLpModular]

/-- Constant-exponent weighted $L^{p_0}(w\,dx)$ norm
$\|f\|_{L^{p_0}(w\,dx)} = \bigl(\int_{\mathbb{T}^n} \|f(x)\|^{p_0} w(x)\,dx\bigr)^{1/p_0}$. -/
@[expose] noncomputable def torusWeightedLpNorm {n : ℕ} (p₀ : ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) : ℝ≥0∞ :=
  torusWeightedLpModular p₀ w f ^ (1 / p₀)

/-- Definitional unfolding of `torusWeightedLpNorm`. -/
lemma torusWeightedLpNorm_def {n : ℕ} (p₀ : ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedLpNorm p₀ w f = torusWeightedLpModular p₀ w f ^ (1 / p₀) := rfl

@[simp] lemma torusWeightedLpNorm_zero {n : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) : torusWeightedLpNorm p₀ w 0 = 0 := by
  rw [torusWeightedLpNorm_def, torusWeightedLpModular_zero hp₀,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀)]

@[simp] lemma torusWeightedLpNorm_neg {n : ℕ} (p₀ : ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedLpNorm p₀ w (-f) = torusWeightedLpNorm p₀ w f := by simp [torusWeightedLpNorm]

/-- Weighted variable exponent Luxemburg norm
$\|f\|_{L^{p(\cdot)}_w(\mathbb{T}^n)} = \|w\,|f|\|_{L^{p(\cdot)}(\mathbb{T}^n)}$. -/
@[expose] noncomputable def torusWeightedVarLpNorm {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) : ℝ≥0∞ :=
  torusVarLpNormENNReal p (fun x ↦ w x * ‖f x‖ₑ)

/-- Definitional unfolding of `torusWeightedVarLpNorm`. -/
lemma torusWeightedVarLpNorm_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedVarLpNorm p w f = torusVarLpNormENNReal p (fun x ↦ w x * ‖f x‖ₑ) := rfl

@[simp] lemma torusWeightedVarLpNorm_zero {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : ∀ x, 0 < p x)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) : torusWeightedVarLpNorm p w 0 = 0 := by
  simp [torusWeightedVarLpNorm, torusVarLpNormENNReal_zero hp]

@[simp] lemma torusWeightedVarLpNorm_neg {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedVarLpNorm p w (-f) = torusWeightedVarLpNorm p w f := by
  simp [torusWeightedVarLpNorm]

@[simp] lemma torusWeightedVarLpNorm_one {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedVarLpNorm p (fun _ ↦ 1) f = torusVarLpNorm p f := by
  simp [torusWeightedVarLpNorm, torusVarLpNorm]

/-- Weighted variable Lebesgue power scaling: for $s > 0$,
$\|f\|_{L^{p(\cdot)}_w(\mathbb{T}^n)} =
\|w^s |f|^s\|_{L^{p(\cdot)/s}(\mathbb{T}^n)}^{1/s}$. -/
theorem torusWeightedVarLpNorm_eq_rpow_div {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    {s : ℝ} (hs : 0 < s) (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedVarLpNorm p w f =
      torusVarLpNormENNReal (fun x ↦ p x / s) (fun x ↦ w x ^ s * ‖f x‖ₑ ^ s) ^ (1 / s) := by
  have hmul : (fun x ↦ w x ^ s * ‖f x‖ₑ ^ s) = fun x ↦ (w x * ‖f x‖ₑ) ^ s :=
    funext fun x ↦ (ENNReal.mul_rpow_of_nonneg (w x) ‖f x‖ₑ hs.le).symm
  rw [hmul, torusVarLpNormENNReal_rpow hs, ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne',
    ENNReal.rpow_one, torusWeightedVarLpNorm_def]
  congr 1; ext x; exact (mul_div_cancel₀ (p x) hs.ne').symm

/-- Weighted variable Lebesgue power scaling in `torusWeightedVarLpNorm` form: for $s > 0$,
$\|f\|_{L^{p(\cdot)}_w(\mathbb{T}^n)} =
\||f|^s\|_{L^{p(\cdot)/s}_{w^s}(\mathbb{T}^n)}^{1/s}$. -/
theorem torusWeightedVarLpNorm_eq_weighted_rpow {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    {s : ℝ} (hs : 0 < s) (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    torusWeightedVarLpNorm p w f =
      torusWeightedVarLpNorm (fun x ↦ p x / s) (fun x ↦ w x ^ s)
        (fun x ↦ ((‖f x‖ ^ s : ℝ) : ℂ)) ^ (1 / s) := by
  rw [torusWeightedVarLpNorm_eq_rpow_div hs, torusWeightedVarLpNorm_def]
  congr 2; ext x; congr 1
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]

/-- Membership predicate for the weighted variable Lebesgue space
$L^{p(\cdot)}_w(\mathbb{T}^n; \mathbb{C})$. -/
@[expose] def MemTorusWeightedVarLp {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧ torusWeightedVarLpNorm p w f < ⊤

/-- Definitional unfolding of `MemTorusWeightedVarLp`. -/
lemma memTorusWeightedVarLp_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ)
    (w : UnitAddTorus (Fin n) → ℝ≥0∞) (f : UnitAddTorus (Fin n) → ℂ) :
    MemTorusWeightedVarLp p w f =
      (AEStronglyMeasurable f volume ∧ torusWeightedVarLpNorm p w f < ⊤) := rfl

@[grind =] lemma memTorusWeightedVarLp_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    {w : UnitAddTorus (Fin n) → ℝ≥0∞} {f : UnitAddTorus (Fin n) → ℂ} :
    MemTorusWeightedVarLp p w f ↔
      AEStronglyMeasurable f volume ∧ torusWeightedVarLpNorm p w f < ⊤ := Iff.rfl

/-- Toroidal power weight $w_{x_0, \alpha}(x) = d(x, x_0)^\alpha$ on `UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusPowerWeight {n : ℕ} (x₀ : UnitAddTorus (Fin n)) (α : ℝ)
    (x : UnitAddTorus (Fin n)) : ℝ≥0∞ := ENNReal.ofReal (dist x x₀ ^ α)

/-- Definitional unfolding of `torusPowerWeight`. -/
lemma torusPowerWeight_def {n : ℕ} (x₀ : UnitAddTorus (Fin n)) (α : ℝ) :
    torusPowerWeight x₀ α = fun x ↦ ENNReal.ofReal (dist x x₀ ^ α) := rfl

@[grind =] lemma torusPowerWeight_apply {n : ℕ} (x₀ : UnitAddTorus (Fin n)) (α : ℝ)
    (x : UnitAddTorus (Fin n)) : torusPowerWeight x₀ α x = ENNReal.ofReal (dist x x₀ ^ α) := rfl

lemma torusPowerWeight_zero_exp {n : ℕ} (x₀ x : UnitAddTorus (Fin n)) :
    torusPowerWeight x₀ 0 x = 1 := by simp [torusPowerWeight]

/-- Maximal-boundedness class $\mathcal{B}(\mathbb{T}^n)$: exponents
$p \in \mathcal{P}(\mathbb{T}^n)$ for which the uncentered Hardy–Littlewood maximal operator is
bounded on $L^{p(\cdot)}(\mathbb{T}^n)$. -/
@[expose] def MemTorusClassB {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) : Prop :=
  MemTorusP p ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddTorus (Fin n) → ℝ≥0∞,
    torusVarLpNormENNReal p g < ⊤ →
      torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g) ≤
        ENNReal.ofReal C * torusVarLpNormENNReal p g

/-- Definitional unfolding of `MemTorusClassB`. -/
lemma memTorusClassB_def {n : ℕ} (p : UnitAddTorus (Fin n) → ℝ) :
    MemTorusClassB p = (MemTorusP p ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal p g < ⊤ →
        torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g) ≤
          ENNReal.ofReal C * torusVarLpNormENNReal p g) := rfl

@[grind =] lemma memTorusClassB_iff {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    MemTorusClassB p ↔ MemTorusP p ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal p g < ⊤ →
        torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g) ≤
          ENNReal.ofReal C * torusVarLpNormENNReal p g := Iff.rfl

/-- Every exponent in $\mathcal{B}(\mathbb{T}^n)$ belongs to $\mathcal{P}(\mathbb{T}^n)$. -/
lemma MemTorusClassB.memTorusP {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} (hp : MemTorusClassB p) :
    MemTorusP p := hp.1

/-! ### 5. Fefferman–Stein Sharp and $s$-Sharp Maximal Operators on $\mathbb{T}^n$ -/

/-- Integral mean $g_{B(x, r)}$ of a complex-valued function over `Metric.ball x r`. -/
@[expose] noncomputable def torusBallAvg {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) (r : ℝ) : ℂ := ⨍ z in Metric.ball x r, g z

/-- Definitional unfolding of `torusBallAvg`. -/
lemma torusBallAvg_def {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) (r : ℝ) : torusBallAvg g x r = ⨍ z in Metric.ball x r, g z := rfl

@[simp] lemma torusBallAvg_zero {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    torusBallAvg 0 x r = 0 := by simp [torusBallAvg]

/-- Integral mean $u_{B(x, r)}$ of a real-valued function over `Metric.ball x r`. -/
@[expose] noncomputable def torusBallAvgReal {n : ℕ} (u : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) (r : ℝ) : ℝ := ⨍ z in Metric.ball x r, u z

/-- Definitional unfolding of `torusBallAvgReal`. -/
lemma torusBallAvgReal_def {n : ℕ} (u : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) (r : ℝ) : torusBallAvgReal u x r = ⨍ z in Metric.ball x r, u z := rfl

@[simp] lemma torusBallAvgReal_zero {n : ℕ} (x : UnitAddTorus (Fin n)) (r : ℝ) :
    torusBallAvgReal 0 x r = 0 := by simp [torusBallAvgReal]

/-- Fefferman–Stein sharp maximal operator $M^\#(g)(x)$ for complex-valued functions on
`UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusSharpMaximal {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in Metric.ball x r, ‖g y - ⨍ z in Metric.ball x r, g z‖ₑ

/-- Definitional unfolding of `torusSharpMaximal`. -/
lemma torusSharpMaximal_def {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    torusSharpMaximal g x =
      ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in Metric.ball x r, ‖g y - ⨍ z in Metric.ball x r, g z‖ₑ := rfl

@[simp] lemma torusSharpMaximal_zero {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusSharpMaximal 0 x = 0 := by simp [torusSharpMaximal]

@[simp] lemma torusSharpMaximal_neg {n : ℕ} (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : torusSharpMaximal (-g) x = torusSharpMaximal g x := by
  rw [torusSharpMaximal_def, torusSharpMaximal_def]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ laverage_congr (.of_forall fun y ↦ ?_)
  dsimp
  have havg : (⨍ z in Metric.ball x r, -g z) = -⨍ z in Metric.ball x r, g z := by
    rw [setAverage_eq, integral_neg, smul_neg, ← setAverage_eq]
  rw [havg, ← neg_sub', eNorm_neg]

/-- Fefferman–Stein sharp maximal operator for real-valued functions on `UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusSharpMaximalReal {n : ℕ} (u : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in Metric.ball x r,
    ENNReal.ofReal |u y - ⨍ z in Metric.ball x r, u z|

/-- Definitional unfolding of `torusSharpMaximalReal`. -/
lemma torusSharpMaximalReal_def {n : ℕ} (u : UnitAddTorus (Fin n) → ℝ) (x : UnitAddTorus (Fin n)) :
    torusSharpMaximalReal u x = ⨆ (r : ℝ) (_ : 0 < r),
      ⨍⁻ y in Metric.ball x r, ENNReal.ofReal |u y - ⨍ z in Metric.ball x r, u z| := rfl

@[simp] lemma torusSharpMaximalReal_zero {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusSharpMaximalReal 0 x = 0 := by simp [torusSharpMaximalReal]

@[simp] lemma torusSharpMaximalReal_neg {n : ℕ} (u : UnitAddTorus (Fin n) → ℝ)
    (x : UnitAddTorus (Fin n)) : torusSharpMaximalReal (-u) x = torusSharpMaximalReal u x := by
  rw [torusSharpMaximalReal_def, torusSharpMaximalReal_def]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ laverage_congr (.of_forall fun y ↦ ?_)
  dsimp
  have havg : (⨍ z in Metric.ball x r, -u z) = -⨍ z in Metric.ball x r, u z := by
    rw [setAverage_eq, integral_neg, smul_neg, ← setAverage_eq]
  rw [havg, ← neg_sub', abs_neg]

/-- $s$-sharp maximal operator $M^\#_s(g)(x) = (M^\#_{\mathbb{R}}(\|g\|^s)(x))^{1/s}$ on
`UnitAddTorus (Fin n)`. -/
@[expose] noncomputable def torusSSharpMaximal {n : ℕ} (s : ℝ) (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℝ≥0∞ := torusSharpMaximalReal (fun y ↦ ‖g y‖ ^ s) x ^ (1 / s)

/-- Definitional unfolding of `torusSSharpMaximal`. -/
lemma torusSSharpMaximal_def {n : ℕ} (s : ℝ) (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) :
    torusSSharpMaximal s g x = torusSharpMaximalReal (fun y ↦ ‖g y‖ ^ s) x ^ (1 / s) := rfl

@[simp] lemma torusSSharpMaximal_zero {n : ℕ} {s : ℝ} (hs : 0 < s) (x : UnitAddTorus (Fin n)) :
    torusSSharpMaximal s 0 x = 0 := by
  rw [torusSSharpMaximal_def, show (fun y : UnitAddTorus (Fin n) ↦
    ‖(0 : UnitAddTorus (Fin n) → ℂ) y‖ ^ s) = 0 by ext; simp [Real.zero_rpow hs.ne'],
    torusSharpMaximalReal_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs)]

@[simp] lemma torusSSharpMaximal_neg {n : ℕ} (s : ℝ) (g : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : torusSSharpMaximal s (-g) x = torusSSharpMaximal s g x := by
  simp [torusSSharpMaximal]

end PaperLib.UnitAddTorus
