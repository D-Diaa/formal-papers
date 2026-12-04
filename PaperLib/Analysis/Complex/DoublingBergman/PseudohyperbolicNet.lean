/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Poincare.Ball

/-!
# Pseudohyperbolic Discs and Separated Covering Nets

Develops the pseudohyperbolic disc geometry, Euclidean comparability and boundary-distance
inequalities, and separated covering nets with uniform finite overlap on the open unit disc
`Metric.ball (0 : ℂ) 1` endowed with the normalized area probability measure
`Complex.diskAreaMeasure`.

## Main declarations

* `Complex.pseudoHyperbolicDisk`, `Complex.mem_pseudoHyperbolicDisk_iff`,
  `Complex.isOpen_pseudoHyperbolicDisk`, `Complex.measurableSet_pseudoHyperbolicDisk`,
  `Complex.pseudoHyperbolicDisk_mono`:
  pseudohyperbolic discs $\Delta(a, r) = \{z \in \mathbb{D} : \varrho(a, z) < r\}$ and their basic
  set-theoretic and topological properties.
* `Complex.pseudoHyperbolicDisk_eq_ball`, `Complex.euclideanBall_pseudoHyperbolicDisk_subset_ball`,
  `Complex.diskAreaMeasure_pseudoHyperbolicDisk`, `Complex.le_diskAreaMeasure_pseudoHyperbolicDisk`,
  `Complex.diskAreaMeasure_pseudoHyperbolicDisk_le`, `Complex.ball_subset_pseudoHyperbolicDisk`,
  `Complex.le_one_sub_norm_of_mem_pseudoHyperbolicDisk`,
  `Complex.one_sub_norm_le_of_mem_pseudoHyperbolicDisk`,
  `Complex.le_norm_one_sub_conj_mul_of_mem_pseudoHyperbolicDisk`,
  `Complex.norm_one_sub_conj_mul_le_of_mem_pseudoHyperbolicDisk`,
  `Complex.mul_norm_one_sub_conj_mul_le_of_mem_pseudoHyperbolicDisk`,
  `Complex.norm_one_sub_conj_mul_le_mul_of_mem_pseudoHyperbolicDisk`,
  `Complex.sub_div_one_sub_mul_lt_norm_of_mem_pseudoHyperbolicDisk`:
  Euclidean disc representation, normalized area bounds, boundary-distance and Bergman-kernel
  denominator comparability, and the annular shell shift inequality.
* `Complex.IsPseudoHyperbolicSeparated`,
  `Complex.IsPseudoHyperbolicSeparated.pairwise_disjoint_pseudoHyperbolicDisk`,
  `Complex.exists_nat_card_mem_pseudoHyperbolicDisk_le`,
  `Complex.exists_pseudoHyperbolicSeparated_cover`:
  pseudohyperbolic $\delta$-separated sequences, uniform finite overlap of enlarged discs, and
  maximal separated covering nets with $|a_k| \to 1$.
* `Complex.pseudoHyperbolicDisk_zero`, `Complex.iUnion_finset_pseudoHyperbolicDisk_ne_ball`,
  `Complex.not_isPseudoHyperbolicSeparated_const`:
  origin specialization, finite non-covering, and non-separation of constant sequences.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

/-! ### 1. Pseudohyperbolic Discs and Basic Set-Theoretic API -/

section PseudoHyperbolicDisk

/-- The open pseudohyperbolic disc $\Delta(a, r) = \{z \in \mathbb{D} : \varrho(a, z) < r\}$
centered at $a \in \mathbb{C}$ of radius $r \in \mathbb{R}$ inside the open unit disc. -/
@[expose] public def pseudoHyperbolicDisk (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr a z < r}

/-- Definitional expansion of `Complex.pseudoHyperbolicDisk`. -/
public theorem pseudoHyperbolicDisk_def (a : ℂ) (r : ℝ) :
    pseudoHyperbolicDisk a r = {z ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr a z < r} :=
  rfl

@[simp, grind =]
public theorem mem_pseudoHyperbolicDisk_iff {a : ℂ} {r : ℝ} {z : ℂ} :
    z ∈ pseudoHyperbolicDisk a r ↔ z ∈ ball (0 : ℂ) 1 ∧ TauCeti.pseudoHyperbolicExpr a z < r :=
  Iff.rfl

/-- Every pseudohyperbolic disc is contained in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
public theorem pseudoHyperbolicDisk_subset_ball (a : ℂ) (r : ℝ) :
    pseudoHyperbolicDisk a r ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- A point `a` in the open unit disc belongs to `pseudoHyperbolicDisk a r` for every `0 < r`. -/
public theorem self_mem_pseudoHyperbolicDisk {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : 0 < r) :
    a ∈ pseudoHyperbolicDisk a r :=
  ⟨ha, by simpa only [TauCeti.pseudoHyperbolicExpr_self] using hr⟩

/-- Symmetry of membership in `pseudoHyperbolicDisk` for points of the open unit disc. -/
public theorem mem_pseudoHyperbolicDisk_comm {a z : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ pseudoHyperbolicDisk a r ↔ a ∈ pseudoHyperbolicDisk z r := by
  simp only [mem_pseudoHyperbolicDisk_iff, ha, hz, true_and,
    TauCeti.pseudoHyperbolicExpr_comm a z]

/-- For `r ≤ 0`, `pseudoHyperbolicDisk a r` is empty. -/
public theorem pseudoHyperbolicDisk_eq_empty_of_nonpos (a : ℂ) {r : ℝ} (hr : r ≤ 0) :
    pseudoHyperbolicDisk a r = ∅ := by
  ext z
  simp only [mem_pseudoHyperbolicDisk_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  exact hr.trans (TauCeti.pseudoHyperbolicExpr_nonneg a z)

/-- For any center `a` in the open unit disc and any `r : ℝ`, `pseudoHyperbolicDisk a r` is open. -/
public theorem isOpen_pseudoHyperbolicDisk {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (r : ℝ) :
    IsOpen (pseudoHyperbolicDisk a r) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ TauCeti.pseudoHyperbolicExpr a z) (ball (0 : ℂ) 1) :=
    TauCeti.continuousOn_pseudoHyperbolicExpr.comp (Continuous.prodMk_right a).continuousOn
      fun z hz ↦ ⟨ha, hz⟩
  exact hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio

/-- For any center `a` in the open unit disc and any `r : ℝ`, `pseudoHyperbolicDisk a r` is
Borel measurable. -/
public theorem measurableSet_pseudoHyperbolicDisk {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (r : ℝ) :
    MeasurableSet (pseudoHyperbolicDisk a r) :=
  (isOpen_pseudoHyperbolicDisk ha r).measurableSet

/-- Monotonicity of `pseudoHyperbolicDisk a r` in the radius `r`. -/
public theorem pseudoHyperbolicDisk_mono {a : ℂ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    pseudoHyperbolicDisk a r₁ ⊆ pseudoHyperbolicDisk a r₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans_le hr⟩

end PseudoHyperbolicDisk

/-! ### 2. Euclidean Representation, Area Bounds, and Boundary Comparability -/

section EuclideanAndBoundaryComparability

/-- For `a ∈ Metric.ball (0 : ℂ) 1` and `r ∈ Set.Ioo 0 1`, the pseudohyperbolic disc
`pseudoHyperbolicDisk a r` coincides with the Euclidean disc of center
`((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) • a` and radius
`(1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2)`. -/
public theorem pseudoHyperbolicDisk_eq_ball {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    pseudoHyperbolicDisk a r =
      ball (((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) • a)
        ((1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2)) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hD : 0 < 1 - r ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith [hr.1]) hr.2.le
  have htau := TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball ha1 hD hr.2.le
  rw [TauCeti.pseudoHyperbolicCenter_def, TauCeti.pseudoHyperbolicRadius_def,
    mul_comm r (1 - ‖a‖ ^ 2)] at htau
  rw [← htau, pseudoHyperbolicDisk_def]
  ext z
  simp only [mem_sep_iff, TauCeti.pseudoHyperbolicExpr_comm a z]

/-- The Euclidean disc representing `pseudoHyperbolicDisk a r` for `a ∈ Metric.ball (0 : ℂ) 1` and
`r ∈ Set.Ioo 0 1` is contained in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
public theorem euclideanBall_pseudoHyperbolicDisk_subset_ball {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ball (((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) • a)
        ((1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2)) ⊆
      ball (0 : ℂ) 1 := by
  rw [← pseudoHyperbolicDisk_eq_ball ha hr]
  exact pseudoHyperbolicDisk_subset_ball a r

private lemma diskAreaMeasure_ball_of_subset {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hsub : ball c R ⊆ ball (0 : ℂ) 1) :
    diskAreaMeasure (ball c R) = ENNReal.ofReal (R ^ 2) := by
  rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_self_of_subset_left hsub,
    Complex.volume_ball]
  rw [← ENNReal.ofReal_pow hR, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg R),
    ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le]
  congr 1
  field_simp [Real.pi_pos.ne']

/-- Exact normalized area formula for `pseudoHyperbolicDisk a r`:
`diskAreaMeasure (pseudoHyperbolicDisk a r) = R_euc ^ 2` for `a ∈ Metric.ball (0 : ℂ) 1` and
`r ∈ Set.Ioo 0 1`. -/
public theorem diskAreaMeasure_pseudoHyperbolicDisk {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    diskAreaMeasure (pseudoHyperbolicDisk a r) =
      ENNReal.ofReal (((1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2)) ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hD : 0 < 1 - r ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith [hr.1]) hr.2.le
  have hR_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2) :=
    div_nonneg (mul_nonneg (by nlinarith [norm_nonneg a]) hr.1.le) hD.le
  rw [pseudoHyperbolicDisk_eq_ball ha hr]
  exact diskAreaMeasure_ball_of_subset hR_nonneg
    (euclideanBall_pseudoHyperbolicDisk_subset_ball ha hr)

/-- Lower normalized area bound $r^2 (1 - |a|)^2 \le A(\Delta(a, r))$ for
`a ∈ Metric.ball (0 : ℂ) 1` and `r ∈ Set.Ioo 0 1`. -/
public theorem le_diskAreaMeasure_pseudoHyperbolicDisk {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (r ^ 2 * (1 - ‖a‖) ^ 2) ≤ diskAreaMeasure (pseudoHyperbolicDisk a r) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hD : 0 < 1 - r ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith [hr.1]) hr.2.le
  rw [diskAreaMeasure_pseudoHyperbolicDisk ha hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1ma : 0 ≤ 1 - ‖a‖ := by linarith
  have hle : r * (1 - ‖a‖) ≤ (1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2) := by
    rw [le_div_iff₀ hD]
    have hnonneg : 0 ≤ r * (1 - ‖a‖) * (‖a‖ + r ^ 2 * ‖a‖ ^ 2) := by
      positivity [hr.1, h1ma]
    linarith
  have hsq := pow_le_pow_left₀ (by positivity [hr.1, h1ma]) hle 2
  simpa only [mul_pow] using hsq

/-- Upper normalized area bound $A(\Delta(a, r)) \le \frac{4 r^2}{(1 - r^2)^2} (1 - |a|)^2$ for
`a ∈ Metric.ball (0 : ℂ) 1` and `r ∈ Set.Ioo 0 1`. -/
public theorem diskAreaMeasure_pseudoHyperbolicDisk_le {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    diskAreaMeasure (pseudoHyperbolicDisk a r) ≤
      ENNReal.ofReal (4 * r ^ 2 / (1 - r ^ 2) ^ 2 * (1 - ‖a‖) ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hD : 0 < 1 - r ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith [hr.1]) hr.2.le
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [diskAreaMeasure_pseudoHyperbolicDisk ha hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have hR_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2) :=
    div_nonneg (mul_nonneg (by nlinarith) hr.1.le) hD.le
  have hle : (1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2) ≤
      2 * r / (1 - r ^ 2) * (1 - ‖a‖) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hD h1mr2]
    have h1 : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith
    have ha_sq_le : ‖a‖ ^ 2 ≤ 1 := by nlinarith
    have h2 : 1 - r ^ 2 ≤ 1 - r ^ 2 * ‖a‖ ^ 2 := by nlinarith [sq_nonneg r]
    have hprod : (1 - ‖a‖ ^ 2) * (1 - r ^ 2) ≤ 2 * (1 - ‖a‖) * (1 - r ^ 2 * ‖a‖ ^ 2) :=
      mul_le_mul h1 h2 h1mr2.le (by linarith)
    nlinarith [hr.1]
  calc ((1 - ‖a‖ ^ 2) * r / (1 - r ^ 2 * ‖a‖ ^ 2)) ^ 2
      ≤ (2 * r / (1 - r ^ 2) * (1 - ‖a‖)) ^ 2 := pow_le_pow_left₀ hR_nonneg hle 2
    _ = (2 * r) ^ 2 / (1 - r ^ 2) ^ 2 * (1 - ‖a‖) ^ 2 := by rw [mul_pow, div_pow]
    _ = 4 * r ^ 2 / (1 - r ^ 2) ^ 2 * (1 - ‖a‖) ^ 2 := by
        have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        rw [h4]

/-- The Euclidean disc `Metric.ball a (r / 2 * (1 - ‖a‖))` is contained in
`pseudoHyperbolicDisk a r` for `a ∈ Metric.ball (0 : ℂ) 1` and `r ∈ Set.Ioo 0 1`. -/
public theorem ball_subset_pseudoHyperbolicDisk {a : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ball a (r / 2 * (1 - ‖a‖)) ⊆ pseudoHyperbolicDisk a r := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hz1 : ‖z‖ < 1 := by
    have htri : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := norm_le_insert' z a
    nlinarith [hr.1, hr.2]
  refine ⟨mem_ball_zero_iff.mpr hz1, ?_⟩
  have hden_pos : 0 < ‖(1 : ℂ) - conj a * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz1.le ha1
  have hden_ge : 1 - ‖a‖ ≤ ‖(1 : ℂ) - conj a * z‖ := by
    have h1 : 1 - ‖conj a * z‖ ≤ ‖(1 : ℂ) - conj a * z‖ := by
      simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (conj a * z)
    rw [norm_mul, norm_conj] at h1
    nlinarith
  rw [TauCeti.pseudoHyperbolicExpr_comm a z, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    div_lt_iff₀ hden_pos]
  nlinarith [hr.1]

/-- Lower boundary-distance comparability on a pseudohyperbolic disc: for `z ∈ Δ(a, r)`,
`(1 - r) / (1 + r) * (1 - ‖a‖) ≤ 1 - ‖z‖`. -/
public theorem le_one_sub_norm_of_mem_pseudoHyperbolicDisk {a z : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hz : z ∈ pseudoHyperbolicDisk a r) :
    (1 - r) / (1 + r) * (1 - ‖a‖) ≤ 1 - ‖z‖ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hrev :=
    (TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one ha1 hz1).trans_lt hz.2
  have hden : 0 < 1 - ‖a‖ * ‖z‖ := by nlinarith [norm_nonneg a, norm_nonneg z]
  rw [div_lt_iff₀ hden] at hrev
  have hdiff : ‖z‖ - ‖a‖ ≤ r * (1 - ‖a‖ * ‖z‖) :=
    (le_abs_self _).trans (by linarith [abs_sub_comm ‖a‖ ‖z‖])
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hr.1] : 0 < 1 + r)]
  nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hz1), hr.1]

/-- Upper boundary-distance comparability on a pseudohyperbolic disc: for `z ∈ Δ(a, r)`,
`1 - ‖z‖ ≤ (1 + r) / (1 - r) * (1 - ‖a‖)`. -/
public theorem one_sub_norm_le_of_mem_pseudoHyperbolicDisk {a z : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hz : z ∈ pseudoHyperbolicDisk a r) :
    1 - ‖z‖ ≤ (1 + r) / (1 - r) * (1 - ‖a‖) := by
  have ha' : a ∈ pseudoHyperbolicDisk z r := (mem_pseudoHyperbolicDisk_comm ha hz.1).mp hz
  have h := le_one_sub_norm_of_mem_pseudoHyperbolicDisk hz.1 hr ha'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hr.1] : 0 < 1 + r)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [hr.2] : 0 < 1 - r)]
  linarith

private lemma kernel_denom_identity {a z w : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    let u : ℂ := (z - a) / (1 - conj a * z)
    (1 - conj z * w) * (1 + a * conj u) = (1 - conj a * w) - conj u * (w - a) := by
  intro u
  have hden_az : 1 - conj a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha
  have hu_lt : ‖u‖ < 1 := by
    dsimp [u]
    rw [← TauCeti.pseudoHyperbolicExpr_def]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz ha
  have hden_au : 1 + conj a * u ≠ 0 := by
    have hnorm : ‖-(conj a * u)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg u]
    simpa only [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hnorm).ne_zero
  have hz_eq : z * (1 + conj a * u) = u + a := by
    dsimp [u]
    have hden_za : 1 - z * conj a ≠ 0 := by rwa [mul_comm]
    field_simp [hden_az, hden_za]
    ring
  have hconj_z : conj z * (1 + a * conj u) = conj u + conj a := by
    have hc := congrArg (starRingEnd ℂ) hz_eq
    simpa only [map_mul, map_add, map_one, conj_conj] using hc
  calc (1 - conj z * w) * (1 + a * conj u)
      = (1 + a * conj u) - (conj z * (1 + a * conj u)) * w := by ring
    _ = (1 + a * conj u) - (conj u + conj a) * w := by rw [hconj_z]
    _ = (1 - conj a * w) - conj u * (w - a) := by ring

/-- Upper Bergman-kernel denominator comparability across `w ∈ Metric.closedBall (0 : ℂ) 1` for
`z ∈ pseudoHyperbolicDisk a r`:
`‖1 - conj z * w‖ ≤ (1 + r) / (1 - r) * ‖1 - conj a * w‖`. -/
public theorem norm_one_sub_conj_mul_le_mul_of_mem_pseudoHyperbolicDisk {a z w : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hz : z ∈ pseudoHyperbolicDisk a r)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖1 - conj z * w‖ ≤ (1 + r) / (1 - r) * ‖1 - conj a * w‖ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  let u : ℂ := (z - a) / (1 - conj a * z)
  have hu_lt : ‖u‖ < r := by
    change ‖(z - a) / (1 - conj a * z)‖ < r
    rw [← TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_comm]
    exact hz.2
  have hid := kernel_denom_identity (w := w) ha1 hz1
  have hnorm_eq :
      ‖(1 - conj z * w) * (1 + a * conj u)‖ = ‖(1 - conj a * w) - conj u * (w - a)‖ :=
    congrArg norm hid
  rw [norm_mul] at hnorm_eq
  have hwa_le : ‖w - a‖ ≤ ‖1 - conj a * w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w a
    have hprod : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖a‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg a])
    linarith
  have h_lhs : 1 - r ≤ ‖(1 : ℂ) + a * conj u‖ := by
    have h1 : 1 - ‖a * conj u‖ ≤ ‖(1 : ℂ) - -(a * conj u)‖ := by
      simpa only [norm_one, norm_neg] using norm_sub_norm_le (1 : ℂ) (-(a * conj u))
    rw [sub_neg_eq_add, norm_mul, norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg u]
  have h_rhs : ‖(1 - conj a * w) - conj u * (w - a)‖ ≤ (1 + r) * ‖1 - conj a * w‖ := by
    calc ‖(1 - conj a * w) - conj u * (w - a)‖
        ≤ ‖1 - conj a * w‖ + ‖conj u * (w - a)‖ := norm_sub_le _ _
      _ = ‖1 - conj a * w‖ + ‖u‖ * ‖w - a‖ := by rw [norm_mul, norm_conj]
      _ ≤ ‖1 - conj a * w‖ + r * ‖1 - conj a * w‖ := by
          nlinarith [norm_nonneg u, norm_nonneg (w - a)]
      _ = (1 + r) * ‖1 - conj a * w‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [hr.2] : 0 < 1 - r)]
  nlinarith [norm_nonneg (1 - conj z * w)]

/-- Lower Bergman-kernel denominator comparability across `w ∈ Metric.closedBall (0 : ℂ) 1` for
`z ∈ pseudoHyperbolicDisk a r`:
`(1 - r) / (1 + r) * ‖1 - conj a * w‖ ≤ ‖1 - conj z * w‖`. -/
public theorem mul_norm_one_sub_conj_mul_le_of_mem_pseudoHyperbolicDisk {a z w : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hz : z ∈ pseudoHyperbolicDisk a r)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    (1 - r) / (1 + r) * ‖1 - conj a * w‖ ≤ ‖1 - conj z * w‖ := by
  have ha' : a ∈ pseudoHyperbolicDisk z r := (mem_pseudoHyperbolicDisk_comm ha hz.1).mp hz
  have h := norm_one_sub_conj_mul_le_mul_of_mem_pseudoHyperbolicDisk hz.1 hr ha' hw
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [hr.2] : 0 < 1 - r)] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hr.1] : 0 < 1 + r)]
  linarith

/-- Lower bound on `‖1 - conj a * z‖` for `z ∈ pseudoHyperbolicDisk a r`:
`(1 - r) / (1 + r) * (1 - ‖a‖) ≤ ‖1 - conj a * z‖`. -/
public theorem le_norm_one_sub_conj_mul_of_mem_pseudoHyperbolicDisk {a z : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hz : z ∈ pseudoHyperbolicDisk a r) :
    (1 - r) / (1 + r) * (1 - ‖a‖) ≤ ‖1 - conj a * z‖ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h := mul_norm_one_sub_conj_mul_le_of_mem_pseudoHyperbolicDisk ha hr hz
    (ball_subset_closedBall ha)
  rw [TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha1.le, norm_one_sub_conj_mul_comm] at h
  have h1 : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity [hr.1, hr.2])).trans h

/-- Upper bound on `‖1 - conj a * z‖` for `z ∈ pseudoHyperbolicDisk a r`:
`‖1 - conj a * z‖ ≤ 2 * (1 + r) / (1 - r) * (1 - ‖a‖)`. -/
public theorem norm_one_sub_conj_mul_le_of_mem_pseudoHyperbolicDisk {a z : ℂ} {r : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hz : z ∈ pseudoHyperbolicDisk a r) :
    ‖1 - conj a * z‖ ≤ 2 * (1 + r) / (1 - r) * (1 - ‖a‖) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h := norm_one_sub_conj_mul_le_mul_of_mem_pseudoHyperbolicDisk ha hr hz
    (ball_subset_closedBall ha)
  rw [TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha1.le, norm_one_sub_conj_mul_comm] at h
  have h1 : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith [norm_nonneg a]
  have hpos : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by linarith [hr.1]) (by linarith [hr.2])
  calc ‖1 - conj a * z‖
      ≤ (1 + r) / (1 - r) * (1 - ‖a‖ ^ 2) := h
    _ ≤ (1 + r) / (1 - r) * (2 * (1 - ‖a‖)) := mul_le_mul_of_nonneg_left h1 hpos
    _ = 2 * (1 + r) / (1 - r) * (1 - ‖a‖) := by ring

/-- Annular shell shift inequality: if `0 < r < R < 1`, `z ∈ Metric.ball 0 1 \ Metric.ball 0 R`,
and `ζ ∈ pseudoHyperbolicDisk z r`, then `(R - r) / (1 - R * r) < ‖ζ‖`. -/
public theorem sub_div_one_sub_mul_lt_norm_of_mem_pseudoHyperbolicDisk {z ζ : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hz : z ∈ ball (0 : ℂ) 1 \ ball (0 : ℂ) R) (hζ : ζ ∈ pseudoHyperbolicDisk z r) :
    (R - r) / (1 - R * r) < ‖ζ‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hzR : R ≤ ‖z‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hz.2)
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ.1
  have hrev :=
    (TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one hz1 hζ1).trans_lt
      hζ.2
  have hden : 0 < 1 - ‖z‖ * ‖ζ‖ := by nlinarith [norm_nonneg z, norm_nonneg ζ]
  rw [div_lt_iff₀ hden] at hrev
  have hsub : ‖z‖ - ‖ζ‖ < r * (1 - ‖z‖ * ‖ζ‖) := (le_abs_self _).trans_lt hrev
  rw [div_lt_iff₀ (by nlinarith : 0 < 1 - R * r)]
  have hmono : 0 ≤ (‖z‖ - R) * (1 + r * ‖ζ‖) :=
    mul_nonneg (by linarith) (by positivity [norm_nonneg ζ])
  nlinarith

end EuclideanAndBoundaryComparability

/-! ### 3. Origin Specialization and Non-Covering by Finitely Many Discs -/

section DiskSanityAndSharpness

/-- At the origin `0 : ℂ`, the pseudohyperbolic disc of radius `r ∈ Set.Ioo 0 1` coincides with the
Euclidean open disc `Metric.ball (0 : ℂ) r`. -/
public theorem pseudoHyperbolicDisk_zero {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    pseudoHyperbolicDisk 0 r = ball (0 : ℂ) r := by
  rw [pseudoHyperbolicDisk_eq_ball (mem_ball_self zero_lt_one) hr]
  simp

/-- No finite union of pseudohyperbolic discs `pseudoHyperbolicDisk (a k) r` with centers
`a k ∈ Metric.ball (0 : ℂ) 1` and radius `r < 1` can cover the entire open unit disc. -/
public theorem iUnion_finset_pseudoHyperbolicDisk_ne_ball {ι : Type*} (F : Finset ι)
    (a : ι → ℂ) {r : ℝ} (ha : ∀ k ∈ F, a k ∈ ball (0 : ℂ) 1) (hr : r < 1) :
    (⋃ k ∈ F, pseudoHyperbolicDisk (a k) r) ≠ ball (0 : ℂ) 1 := by
  rcases le_or_gt r 0 with hr0 | hr0
  · intro heq
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rw [← heq, mem_iUnion₂] at h0
    rcases h0 with ⟨k, _, hk⟩
    rw [pseudoHyperbolicDisk_eq_empty_of_nonpos (a k) hr0] at hk
    exact hk
  · rcases F.eq_empty_or_nonempty with rfl | hF
    · intro heq
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      rw [← heq] at h0
      simp at h0
    · let ρ : ι → ℝ := fun k ↦
        ‖TauCeti.pseudoHyperbolicCenter (a k) r‖ + TauCeti.pseudoHyperbolicRadius (a k) r
      have hρ_lt : ∀ k ∈ F, ρ k < 1 := fun k hk ↦
        TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one
          (mem_ball_zero_iff.mp (ha k hk)) hr0.le hr
      let M : ℝ := F.sup' hF ρ
      have hM_lt : M < 1 := (Finset.sup'_lt_iff hF).mpr hρ_lt
      have hM_nonneg : 0 ≤ M := by
        obtain ⟨k₀, hk₀⟩ := hF
        have hk₀_1 : ‖a k₀‖ < 1 := mem_ball_zero_iff.mp (ha k₀ hk₀)
        have hD : 0 < 1 - r ^ 2 * ‖a k₀‖ ^ 2 :=
          TauCeti.one_sub_sq_mul_sq_norm_pos hk₀_1 (by linarith) hr.le
        have hrad : 0 ≤ TauCeti.pseudoHyperbolicRadius (a k₀) r :=
          TauCeti.pseudoHyperbolicRadius_nonneg hk₀_1 hD hr0.le
        have hρ0 : 0 ≤ ρ k₀ := add_nonneg (norm_nonneg _) hrad
        exact hρ0.trans (Finset.le_sup' ρ hk₀)
      let w : ℂ := (((M + 1) / 2 : ℝ) : ℂ)
      have hw_norm : ‖w‖ = (M + 1) / 2 := by
        dsimp [w]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hw_ball : w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hw_norm]
        linarith
      intro heq
      rw [← heq, mem_iUnion₂] at hw_ball
      rcases hw_ball with ⟨k, hkF, hwk⟩
      rw [pseudoHyperbolicDisk_eq_ball (ha k hkF) ⟨hr0, hr⟩, mem_ball, dist_eq_norm] at hwk
      have htri : ‖w‖ ≤ ‖TauCeti.pseudoHyperbolicCenter (a k) r‖ +
          ‖w - TauCeti.pseudoHyperbolicCenter (a k) r‖ :=
        norm_le_insert' w _
      rw [TauCeti.pseudoHyperbolicCenter_def] at htri
      have hwk' : ‖w‖ < ρ k := by
        dsimp [ρ]
        rw [TauCeti.pseudoHyperbolicCenter_def, TauCeti.pseudoHyperbolicRadius_def,
          mul_comm r (1 - ‖a k‖ ^ 2)]
        linarith
      have hle_M : ρ k ≤ M := Finset.le_sup' ρ hkF
      linarith [hw_norm]

end DiskSanityAndSharpness

/-! ### 4. Separated Sequences, Uniform Finite Overlap, and Covering Nets -/

section SeparatedNet

/-- A family `z : ι → ℂ` is pseudohyperbolically `δ`-separated in the open unit disc if every `z k`
lies in `Metric.ball (0 : ℂ) 1` and `δ ≤ pseudoHyperbolicExpr (z j) (z k)` whenever `j ≠ k`. -/
@[expose] public def IsPseudoHyperbolicSeparated {ι : Type*} (δ : ℝ) (z : ι → ℂ) : Prop :=
  (∀ k, z k ∈ ball (0 : ℂ) 1) ∧
    Pairwise (fun j k ↦ δ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k))

/-- Definitional expansion of `Complex.IsPseudoHyperbolicSeparated`. -/
public theorem isPseudoHyperbolicSeparated_def {ι : Type*} (δ : ℝ) (z : ι → ℂ) :
    IsPseudoHyperbolicSeparated δ z =
      ((∀ k, z k ∈ ball (0 : ℂ) 1) ∧
        Pairwise (fun j k ↦ δ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k))) :=
  rfl

/-- Characterization of `Complex.IsPseudoHyperbolicSeparated`. -/
public theorem isPseudoHyperbolicSeparated_iff {ι : Type*} {δ : ℝ} {z : ι → ℂ} :
    IsPseudoHyperbolicSeparated δ z ↔
      (∀ k, z k ∈ ball (0 : ℂ) 1) ∧
        Pairwise (fun j k ↦ δ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :=
  Iff.rfl

/-- A constant sequence is never `δ`-separated for `0 < δ`. -/
public theorem not_isPseudoHyperbolicSeparated_const {δ : ℝ} (hδ : 0 < δ) (a : ℂ) :
    ¬ IsPseudoHyperbolicSeparated δ (fun _ : ℕ ↦ a) := by
  intro h
  have h01 := h.2 (by decide : (0 : ℕ) ≠ 1)
  simp only [TauCeti.pseudoHyperbolicExpr_self] at h01
  linarith

/-- If `z` is `δ`-separated in the open unit disc with `δ ∈ Set.Ioo 0 1`, then the shrunk
pseudohyperbolic discs `pseudoHyperbolicDisk (z k) (δ / 3)` are pairwise disjoint. -/
public theorem IsPseudoHyperbolicSeparated.pairwise_disjoint_pseudoHyperbolicDisk
    {ι : Type*} {δ : ℝ} {z : ι → ℂ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hz : IsPseudoHyperbolicSeparated δ z) :
    Pairwise (fun j k ↦ Disjoint (pseudoHyperbolicDisk (z j) (δ / 3))
      (pseudoHyperbolicDisk (z k) (δ / 3))) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro w hwj hwk
  have hsep : δ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) := hz.2 hjk
  have htri : TauCeti.pseudoHyperbolicExpr (z j) (z k) ≤
      TauCeti.pseudoHyperbolicExpr (z j) w + TauCeti.pseudoHyperbolicExpr w (z k) :=
    TauCeti.pseudoHyperbolicExpr_triangle
      (mem_ball_zero_iff.mp (hz.1 j)) (mem_ball_zero_iff.mp (hz.1 k)) (mem_ball_zero_iff.mp hwj.1)
  rw [TauCeti.pseudoHyperbolicExpr_comm w (z k)] at htri
  linarith [hwj.2, hwk.2, hδ.1]

private lemma moebius_add_lt_moebius_add {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x₁) (hx : x₁ < x₂) (hx2 : x₂ < 1)
    (hy0 : 0 ≤ y₁) (hy : y₁ < y₂) (hy2 : y₂ < 1) :
    (x₁ + y₁) / (1 + x₁ * y₁) < (x₂ + y₂) / (1 + x₂ * y₂) := by
  have hden2 : 0 < 1 + x₂ * y₂ := by
    linarith [mul_nonneg (hx0.trans hx.le) (hy0.trans hy.le)]
  rw [div_lt_div_iff₀ (by positivity) hden2]
  have h1 : 0 < (x₂ - x₁) * (1 - y₁ * y₂) := mul_pos (by linarith) (by nlinarith)
  have h2 : 0 < (y₂ - y₁) * (1 - x₁ * x₂) := mul_pos (by linarith) (by nlinarith)
  nlinarith

private noncomputable def overlapBoundConst (δ R : ℝ) : ℕ :=
  let ε : ℝ := δ / 3
  let R₁ : ℝ := (R + ε) / (1 + R * ε)
  ⌊(4 * R₁ ^ 2 / (1 - R₁ ^ 2) ^ 2) / (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2)⌋₊ + 1

private lemma finset_card_le_overlapBoundConst {ι : Type*} {δ R : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hR : R ∈ Ioo (0 : ℝ) 1)
    {z : ι → ℂ} (hz : IsPseudoHyperbolicSeparated δ z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (G : Finset ι) (hG : ∀ k ∈ G, w ∈ pseudoHyperbolicDisk (z k) R) :
    G.card ≤ overlapBoundConst δ R := by
  let ε : ℝ := δ / 3
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ε]; linarith [hδ.1], by dsimp [ε]; linarith [hδ.2]⟩
  let R₁ : ℝ := (R + ε) / (1 + R * ε)
  have hR₁ : R₁ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [R₁]; positivity [hR.1, hε.1], ?_⟩
    dsimp [R₁]
    rw [div_lt_one (by positivity [hR.1, hε.1])]
    nlinarith [mul_pos (sub_pos.mpr hR.2) (sub_pos.mpr hε.2)]
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hsub : ∀ k ∈ G, pseudoHyperbolicDisk (z k) ε ⊆ pseudoHyperbolicDisk w R₁ := by
    intro k hk ζ hζ
    have hwk : w ∈ pseudoHyperbolicDisk (z k) R := hG k hk
    have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul
      hw1 (mem_ball_zero_iff.mp hζ.1) (mem_ball_zero_iff.mp (hz.1 k))
    rw [TauCeti.pseudoHyperbolicExpr_comm w (z k)] at htri
    have hlt := moebius_add_lt_moebius_add
      (TauCeti.pseudoHyperbolicExpr_nonneg (z k) w) hwk.2 hR.2
      (TauCeti.pseudoHyperbolicExpr_nonneg (z k) ζ) hζ.2 hε.2
    exact ⟨hζ.1, htri.trans_lt hlt⟩
  have harea_lo : ∀ k ∈ G,
      ENNReal.ofReal (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 * (1 - ‖w‖) ^ 2) ≤
        diskAreaMeasure (pseudoHyperbolicDisk (z k) ε) := by
    intro k hk
    have hzk_mem : z k ∈ pseudoHyperbolicDisk w R :=
      (mem_pseudoHyperbolicDisk_comm (hz.1 k) hw).mp (hG k hk)
    have hbnd := le_one_sub_norm_of_mem_pseudoHyperbolicDisk hw hR hzk_mem
    have hpos : 0 ≤ (1 - R) / (1 + R) * (1 - ‖w‖) :=
      mul_nonneg (div_nonneg (by linarith [hR.2]) (by linarith [hR.1])) (by linarith)
    have hsq : ((1 - R) / (1 + R) * (1 - ‖w‖)) ^ 2 ≤ (1 - ‖z k‖) ^ 2 :=
      pow_le_pow_left₀ hpos hbnd 2
    have hmul :
        ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 * (1 - ‖w‖) ^ 2 ≤ ε ^ 2 * (1 - ‖z k‖) ^ 2 := by
      nlinarith [sq_nonneg ε]
    exact (ENNReal.ofReal_le_ofReal hmul).trans
      (le_diskAreaMeasure_pseudoHyperbolicDisk (hz.1 k) hε)
  have hdisj : Set.PairwiseDisjoint (↑G : Set ι) (fun k ↦ pseudoHyperbolicDisk (z k) ε) :=
    fun j _ k _ hjk ↦ (hz.pairwise_disjoint_pseudoHyperbolicDisk hδ) hjk
  have hsum_le :
      ∑ k ∈ G, diskAreaMeasure (pseudoHyperbolicDisk (z k) ε) ≤
        diskAreaMeasure (pseudoHyperbolicDisk w R₁) := by
    rw [← measure_biUnion_finset hdisj (fun k _ ↦ measurableSet_pseudoHyperbolicDisk (hz.1 k) ε)]
    exact measure_mono (iUnion₂_subset hsub)
  have hconst_nn : 0 ≤ ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 * (1 - ‖w‖) ^ 2 := by positivity
  have hcard_enn :
      ENNReal.ofReal ((G.card : ℝ) * (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 * (1 - ‖w‖) ^ 2)) ≤
        ENNReal.ofReal (4 * R₁ ^ 2 / (1 - R₁ ^ 2) ^ 2 * (1 - ‖w‖) ^ 2) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    calc G.card • ENNReal.ofReal (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 * (1 - ‖w‖) ^ 2)
        = ∑ _k ∈ G, ENNReal.ofReal (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 * (1 - ‖w‖) ^ 2) := by
            rw [Finset.sum_const]
      _ ≤ ∑ k ∈ G, diskAreaMeasure (pseudoHyperbolicDisk (z k) ε) := Finset.sum_le_sum harea_lo
      _ ≤ diskAreaMeasure (pseudoHyperbolicDisk w R₁) := hsum_le
      _ ≤ ENNReal.ofReal (4 * R₁ ^ 2 / (1 - R₁ ^ 2) ^ 2 * (1 - ‖w‖) ^ 2) :=
            diskAreaMeasure_pseudoHyperbolicDisk_le hw hR₁
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity [hR₁.1, hR₁.2])).mp hcard_enn
  have hw_sq_pos : 0 < (1 - ‖w‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hw1)
  have hc0_pos : 0 < ε ^ 2 * ((1 - R) / (1 + R)) ^ 2 :=
    mul_pos (sq_pos_of_pos hε.1) (sq_pos_of_pos (div_pos (by linarith [hR.2]) (by linarith [hR.1])))
  have hcard_le : (G.card : ℝ) * (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2) ≤
      4 * R₁ ^ 2 / (1 - R₁ ^ 2) ^ 2 := by
    nlinarith
  rw [← le_div_iff₀ hc0_pos] at hcard_le
  have hfloor : G.card ≤ ⌊(4 * R₁ ^ 2 / (1 - R₁ ^ 2) ^ 2) /
      (ε ^ 2 * ((1 - R) / (1 + R)) ^ 2)⌋₊ :=
    Nat.le_floor hcard_le
  exact hfloor.trans (Nat.le_succ _)

/-- Uniform finite overlap of pseudohyperbolic discs centered along any `δ`-separated family:
for `δ, R ∈ Set.Ioo 0 1`, there exists `N > 0` depending only on `δ` and `R` such that for every
`δ`-separated family `z : ι → ℂ` and every `w ∈ Metric.ball (0 : ℂ) 1`, the index set
`{k : ι | w ∈ pseudoHyperbolicDisk (z k) R}` is finite of `Set.ncard` at most `N`. -/
public theorem exists_nat_card_mem_pseudoHyperbolicDisk_le.{u} {δ R : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∃ N : ℕ, 0 < N ∧
      ∀ {ι : Type u} (z : ι → ℂ), IsPseudoHyperbolicSeparated δ z →
        ∀ w ∈ ball (0 : ℂ) 1,
          {k : ι | w ∈ pseudoHyperbolicDisk (z k) R}.Finite ∧
          Set.ncard {k : ι | w ∈ pseudoHyperbolicDisk (z k) R} ≤ N ∧
          ∀ (F : Finset ι) [DecidablePred (fun k ↦ w ∈ pseudoHyperbolicDisk (z k) R)],
            (F.filter (fun k ↦ w ∈ pseudoHyperbolicDisk (z k) R)).card ≤ N := by
  refine ⟨overlapBoundConst δ R, Nat.succ_pos _, fun {ι} z hz w hw ↦ ?_⟩
  let S : Set ι := {k : ι | w ∈ pseudoHyperbolicDisk (z k) R}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨G, hGS, hGcard⟩ := Set.Infinite.exists_subset_card_eq hinf (overlapBoundConst δ R + 1)
    have hle := finset_card_le_overlapBoundConst hδ hR hz hw G fun k hk ↦ hGS hk
    omega
  refine ⟨hfin, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card S hfin]
    exact finset_card_le_overlapBoundConst hδ hR hz hw hfin.toFinset
      fun k hk ↦ (hfin.mem_toFinset.mp hk)
  · intro F _
    exact finset_card_le_overlapBoundConst hδ hR hz hw
      (F.filter (fun k ↦ w ∈ pseudoHyperbolicDisk (z k) R))
      fun k hk ↦ (Finset.mem_filter.mp hk).2

/-- Existence of a pseudohyperbolic covering net with separation `δ = (1 - r) / 2`, enlarged
nesting radius `R = (1 + r) / 2`, and norms tending to `1`. -/
public theorem exists_pseudoHyperbolicSeparated_cover {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ a : ℕ → ℂ,
      IsPseudoHyperbolicSeparated ((1 - r) / 2) a ∧
      ball (0 : ℂ) 1 = ⋃ k : ℕ, pseudoHyperbolicDisk (a k) ((1 - r) / 2) ∧
      (∀ k : ℕ, ∀ z ∈ pseudoHyperbolicDisk (a k) ((1 - r) / 2),
        pseudoHyperbolicDisk z r ⊆ pseudoHyperbolicDisk (a k) ((1 + r) / 2)) ∧
      Tendsto (fun k ↦ ‖a k‖) atTop (nhds 1) := by
  let δ : ℝ := (1 - r) / 2
  let R : ℝ := (1 + r) / 2
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; linarith [hr.2], by dsimp [δ]; linarith [hr.1]⟩
  let 𝒞 : Set (Set ℂ) :=
    {S : Set ℂ |
      S ⊆ ball (0 : ℂ) 1 ∧ S.Pairwise (fun u v ↦ δ ≤ TauCeti.pseudoHyperbolicExpr u v)}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs ↦ (hc hs).1
    · intro u hu v hv huv
      rcases mem_sUnion.mp hu with ⟨s₁, hs₁, hus₁⟩
      rcases mem_sUnion.mp hv with ⟨s₂, hs₂, hvs₂⟩
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 (h12 hus₁) hvs₂ huv
      · exact (hc hs₁).2 hus₁ (h21 hvs₂) huv
  obtain ⟨Z, hZ𝒞, hZmax⟩ := zorn_subset 𝒞 hchain
  have hZ_sub : Z ⊆ ball (0 : ℂ) 1 := hZ𝒞.1
  have hZ_pair : Z.Pairwise (fun u v ↦ δ ≤ TauCeti.pseudoHyperbolicExpr u v) := hZ𝒞.2
  have hZ_cover : ∀ w ∈ ball (0 : ℂ) 1, ∃ u ∈ Z, w ∈ pseudoHyperbolicDisk u δ := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hw_sep : ∀ u ∈ Z, δ ≤ TauCeti.pseudoHyperbolicExpr u w := fun u hu ↦
      not_lt.mp fun hlt ↦ hnot u hu ⟨hw, hlt⟩
    have hw_not_mem : w ∉ Z := fun hwZ ↦ by
      have hself := hw_sep w hwZ
      rw [TauCeti.pseudoHyperbolicExpr_self] at hself
      linarith [hδ.1]
    have hins : insert w Z ∈ 𝒞 := by
      refine ⟨insert_subset hw hZ_sub, ?_⟩
      rw [Set.pairwise_insert]
      exact ⟨hZ_pair, fun u hu _ ↦
        ⟨by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hw_sep u hu, hw_sep u hu⟩⟩
    have hsub_ins : insert w Z ⊆ Z := hZmax hins (subset_insert w Z)
    exact hw_not_mem (hsub_ins (mem_insert w Z))
  have hZ_sep_val : IsPseudoHyperbolicSeparated δ (Subtype.val : Z → ℂ) :=
    ⟨fun u ↦ hZ_sub u.2, fun u v huv ↦ hZ_pair u.2 v.2 (Subtype.coe_ne_coe.mpr huv)⟩
  have hZ_rad_fin : ∀ ρ ∈ Ioo (0 : ℝ) 1, {u : Z | ‖(u : ℂ)‖ < ρ}.Finite := by
    intro ρ hρ
    obtain ⟨_, _, hfin_spec⟩ := exists_nat_card_mem_pseudoHyperbolicDisk_le hδ hρ
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hf := (hfin_spec (Subtype.val : Z → ℂ) hZ_sep_val 0 h0).1
    refine hf.subset fun u hu ↦ ?_
    simp only [mem_ofPred_eq, mem_pseudoHyperbolicDisk_iff, h0, true_and,
      TauCeti.pseudoHyperbolicExpr_zero_right]
    exact hu
  have hZ_countable : Countable Z := by
    have hunion : (univ : Set Z) = ⋃ n : ℕ, {u : Z | ‖(u : ℂ)‖ < 1 - 1 / ((n : ℝ) + 2)} := by
      ext u
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      have hu1 : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hZ_sub u.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖(u : ℂ)‖))
      refine ⟨n, ?_⟩
      have hpos : 0 < 1 - ‖(u : ℂ)‖ := sub_pos.mpr hu1
      have hn' : 1 / (1 - ‖(u : ℂ)‖) < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hpos] at hn'
      have hinv : 1 / ((n : ℝ) + 2) < 1 - ‖(u : ℂ)‖ := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hcnt : (univ : Set Z).Countable := by
      rw [hunion]
      refine countable_iUnion fun n ↦ (hZ_rad_fin _ ⟨?_, ?_⟩).countable
      · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      · have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
        linarith
    exact countable_univ_iff.mp hcnt
  have hZ_inf : Infinite Z := by
    rw [← infinite_univ_iff]
    intro hfin
    have hcov_eq :
        (⋃ u ∈ hfin.toFinset, pseudoHyperbolicDisk (u : ℂ) δ) = ball (0 : ℂ) 1 := by
      refine Subset.antisymm (iUnion₂_subset fun u _ ↦ pseudoHyperbolicDisk_subset_ball _ _) ?_
      intro w hw
      obtain ⟨u, huZ, hwu⟩ := hZ_cover w hw
      exact mem_iUnion₂.mpr ⟨⟨u, huZ⟩, hfin.mem_toFinset.mpr (mem_univ _), hwu⟩
    exact iUnion_finset_pseudoHyperbolicDisk_ne_ball hfin.toFinset
      (fun u : Z ↦ (u : ℂ)) (fun u _ ↦ hZ_sub u.2) hδ.2 hcov_eq
  let e : ℕ ≃ Z := (Classical.choice (nonempty_equiv_of_countable (α := Z) (β := ℕ))).symm
  let a : ℕ → ℂ := fun k ↦ (e k : ℂ)
  have ha_sep : IsPseudoHyperbolicSeparated δ a := by
    refine ⟨fun k ↦ hZ_sub (e k).2, fun j k hjk ↦ ?_⟩
    exact hZ_pair (e j).2 (e k).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hjk))
  refine ⟨a, ha_sep, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (iUnion_subset fun k ↦ pseudoHyperbolicDisk_subset_ball _ _)
    intro w hw
    obtain ⟨u, huZ, hwu⟩ := hZ_cover w hw
    exact mem_iUnion.mpr ⟨e.symm ⟨u, huZ⟩, by
      dsimp [a]
      rw [e.apply_symm_apply]
      exact hwu⟩
  · intro k z hz ζ hζ
    have hak1 : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha_sep.1 k)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ.1
    have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul hak1 hζ1 hz1
    have hlt := moebius_add_lt_moebius_add
      (TauCeti.pseudoHyperbolicExpr_nonneg (a k) z) hz.2 hδ.2
      (TauCeti.pseudoHyperbolicExpr_nonneg z ζ) hζ.2 hr.2
    have hle_R : (δ + r) / (1 + δ * r) ≤ R := by
      dsimp [δ, R]
      rw [div_le_div_iff₀ (by nlinarith [hr.1, hr.2]) (by norm_num)]
      nlinarith [sq_nonneg r, hr.1, hr.2]
    exact ⟨hζ.1, (htri.trans_lt hlt).trans_le hle_R⟩
  · rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦
      Eventually.of_forall fun k ↦ (mem_ball_zero_iff.mp (ha_sep.1 k)).trans hb⟩
    let ρ : ℝ := (max b 0 + 1) / 2
    have hρ : ρ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp [ρ]; positivity [le_max_right b 0], ?_⟩
      dsimp [ρ]
      have hmax : max b 0 < 1 := max_lt hb zero_lt_one
      linarith
    have hb_lt_ρ : b < ρ := by
      dsimp [ρ]
      have h1 : b ≤ max b 0 := le_max_left b 0
      have h2 : max b 0 < 1 := max_lt hb zero_lt_one
      linarith
    obtain ⟨_, _, hfin_spec⟩ := exists_nat_card_mem_pseudoHyperbolicDisk_le hδ hρ
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hfin_k : {k : ℕ | 0 ∈ pseudoHyperbolicDisk (a k) ρ}.Finite :=
      (hfin_spec a ha_sep 0 h0).1
    have hcompl : {k : ℕ | 0 ∈ pseudoHyperbolicDisk (a k) ρ}ᶜ ∈ atTop := by
      rw [← Nat.cofinite_eq_atTop, Filter.mem_cofinite, compl_compl]
      exact hfin_k
    filter_upwards [hcompl] with k hk
    simp only [mem_compl_iff, mem_ofPred_eq, mem_pseudoHyperbolicDisk_iff, h0, true_and,
      TauCeti.pseudoHyperbolicExpr_zero_right, not_lt] at hk
    exact hb_lt_ρ.trans_le hk

end SeparatedNet

end Complex
