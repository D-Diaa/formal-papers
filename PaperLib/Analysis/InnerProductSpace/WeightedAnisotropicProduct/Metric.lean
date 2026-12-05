module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted Anisotropic $\ell^p$ Product Metrics and Topological Permanence

This module develops weighted anisotropic $\ell^p$ product distances, sharp power and product
quasi-metric constants, coordinate-slice and aggregation-exponent bounds, closed- and open-ball
Cartesian box sandwiches, and the canonical product space carrier
`PaperLib.Metric.WeightedAnisotropicProd` carrying the weighted anisotropic $\ell^p$ metric
alongside definitionally induced product topological, uniform, bornological, and measurable
structures.

## Main definitions

* `PaperLib.Metric.weightedAnisotropicDist`, `PaperLib.Metric.anisotropicQuasiConst`,
  `PaperLib.Metric.WeightedAnisotropicProd`, `PaperLib.Metric.WeightedAnisotropicProd.equivPi`,
  `PaperLib.Metric.WeightedAnisotropicProd.homeomorphPi`,
  `PaperLib.Metric.WeightedAnisotropicProd.uniformEquivPi`,
  `PaperLib.Metric.WeightedAnisotropicProd.measurableEquivPi`: product distance, sharp
  quasi-metric constant, product carrier, and canonical equivalences.

## Main results

* `PaperLib.Real.rpow_add_le_two_rpow_mul_add_rpow`,
  `PaperLib.Real.two_rpow_max_zero_sub_one_eq_one`,
  `PaperLib.Real.one_add_one_rpow_eq_two_rpow_max_mul`: sharp power quasi-subadditivity and
  attainment.
* `PaperLib.Metric.weightedAnisotropicDist_def`, `PaperLib.Metric.weightedAnisotropicDist_update`:
  weighted anisotropic $\ell^p$ product distance and coordinate/exponent evaluations.
* `PaperLib.Metric.weightedAnisotropicDist_quasi_triangle`,
  `PaperLib.Metric.weightedAnisotropicDist_triangle`: sharp product quasi-metric constant and
  triangle laws.
* `PaperLib.Metric.weightedAnisotropicDist_anti`,
  `PaperLib.Metric.weightedAnisotropicDist_ofReal_le_max_card_rpow_mul`: antitonicity and H\"older
  bounds.
* `PaperLib.Metric.weightedAnisotropicDist_superlinear_strict_triangle_failure`,
  `PaperLib.Metric.weightedAnisotropicDist_superlinear_quasi_attained`: superlinear sharpness
  witness.

## References

* A.-P. Calder\'on and A. Torchinsky, *Parabolic maximal functions associated with a distribution*,
  Adv. Math. 16(1) (1975), 1–64, doi:10.1016/0001-8708(75)90099-7.
* M. Bownik, *Anisotropic Hardy spaces and wavelets*, Mem. Amer. Math. Soc. 164(781) (2003),
  doi:10.1090/memo/0781.
* M. Ruzhansky and D. Suragan, *Hardy Inequalities on Homogeneous Groups*, Springer, 2019,
  doi:10.1007/978-3-030-02895-4.
* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer, 1993,
  doi:10.1007/978-1-4612-0895-2.
* I. Chlebicka, P. Gwiazda, A. \'Swierczewska-Gwiazda, and A. Wr\'oblewska-Kami\'nska, *Partial
  Differential Equations in Anisotropic Musielak-Orlicz Spaces*, Springer, 2021,
  doi:10.1007/978-3-030-88856-5.
-/

public section

open Bornology Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

/-! ### 1. Power Subadditivity and Quasi-Subadditivity (`\label{lem:wap-rpow-subadd}`) -/

namespace PaperLib.Real

open _root_.Real

/-- For $\alpha \le 1$, the quasi-subadditivity factor $2^{\max(0, \alpha - 1)}$ equals $1$. -/
theorem two_rpow_max_zero_sub_one_eq_one {α : ℝ} (hα : α ≤ 1) :
    (2 : ℝ) ^ max 0 (α - 1) = 1 := by
  rw [max_eq_left (sub_nonpos.2 hα), rpow_zero]

/-- Sharp quasi-subadditivity of nonnegative real powers: for $u, v \ge 0$ and $\alpha > 0$,
$(u + v)^\alpha \le 2^{\max(0, \alpha - 1)} (u^\alpha + v^\alpha)$. -/
theorem rpow_add_le_two_rpow_mul_add_rpow {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hα : 0 < α) :
    (u + v) ^ α ≤ (2 : ℝ) ^ max 0 (α - 1) * (u ^ α + v ^ α) := by
  rcases le_or_gt α 1 with hα1 | hα1
  · rw [two_rpow_max_zero_sub_one_eq_one hα1, one_mul]
    exact rpow_add_le_add_rpow hu hv hα.le hα1
  · rw [max_eq_right (sub_nonneg.2 hα1.le)]
    lift u to ℝ≥0 using hu; lift v to ℝ≥0 using hv
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow u v hα1.le

/-- Midpoint attainment of the quasi-subadditivity factor at $u = v = 1$ for $\alpha \ge 1$. -/
theorem one_add_one_rpow_eq_two_rpow_max_mul {α : ℝ} (hα : 1 ≤ α) :
    (1 + 1 : ℝ) ^ α = (2 : ℝ) ^ max 0 (α - 1) * ((1 : ℝ) ^ α + (1 : ℝ) ^ α) := by
  rw [max_eq_right (sub_nonneg.2 hα), one_rpow, one_add_one_eq_two, ← rpow_add_one two_pos.ne',
    sub_add_cancel]

end PaperLib.Real

/-! ### 2. Weighted Anisotropic $\ell^p$ Product Distance (`\label{def:wap-product-dist}`) -/

namespace PaperLib.Metric

open _root_.Metric

section DistDef
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Dist (X i)]

/-- The weighted anisotropic $\ell^p$ product distance on $\prod_{i \in \iota} X_i$, defined as the
finite $\ell^p$ norm of the coordinate vector $i \mapsto w_i \, d(x_i, y_i)^{\alpha_i}$. -/
@[expose] noncomputable def weightedAnisotropicDist (p : ℝ≥0∞) (w α : ι → ℝ) (x y : ∀ i, X i) : ℝ :=
  ‖WithLp.toLp p (fun i ↦ w i * dist (x i) (y i) ^ α i)‖

/-- Explicit unfolding formula for `PaperLib.Metric.weightedAnisotropicDist`. -/
@[grind =]
theorem weightedAnisotropicDist_def (p : ℝ≥0∞) (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist p w α x y =
      ‖WithLp.toLp p (fun i ↦ w i * dist (x i) (y i) ^ α i)‖ := rfl

/-- `weightedAnisotropicDist` is nonnegative for all $p \in [0, \infty]$ and all parameters. -/
theorem weightedAnisotropicDist_nonneg (p : ℝ≥0∞) (w α : ι → ℝ) (x y : ∀ i, X i) :
    0 ≤ weightedAnisotropicDist p w α x y := PiLp.norm_nonneg' _

/-- At $p = 0$, `weightedAnisotropicDist` counts the nonzero weighted coordinate terms. -/
theorem weightedAnisotropicDist_zero (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist 0 w α x y =
      ({i : ι | w i * dist (x i) (y i) ^ α i ≠ 0}.toFinite.toFinset.card : ℝ) := by
  rw [weightedAnisotropicDist_def, PiLp.norm_eq_card]; simp only [ne_eq, norm_eq_zero]

/-- On an empty index type, `weightedAnisotropicDist` vanishes for every $p \in [0, \infty]$. -/
@[simp]
theorem weightedAnisotropicDist_isEmpty [IsEmpty ι] (p : ℝ≥0∞) (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist p w α x y = 0 := by
  rw [weightedAnisotropicDist_def,
    Subsingleton.elim (WithLp.toLp p (fun i ↦ w i * dist (x i) (y i) ^ α i)) 0]
  exact (equiv_lpPiLp_norm (0 : lp (fun _ : ι ↦ ℝ) p)).trans lp.norm_zero

end DistDef

private lemma abs_coord_eq {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    {w α : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : ∀ i, X i) (i : ι) :
    |w i * dist (x i) (y i) ^ α i| = w i * dist (x i) (y i) ^ α i :=
  abs_of_nonneg (mul_nonneg (hw i) (_root_.Real.rpow_nonneg dist_nonneg _))

/-! ### 3. Evaluation Formulas, Axioms, and Bounds (`\label{thm:wap-metric-quasimetric}`) -/

section QuasiConst

/-- The sharp product quasi-metric constant
$K(\alpha) = \max\bigl(1, \sup_{i \in \iota} 2^{\max(0, \alpha_i - 1)}\bigr)$. -/
@[expose] noncomputable def anisotropicQuasiConst {ι : Type*} (α : ι → ℝ) : ℝ :=
  max 1 (⨆ i, (2 : ℝ) ^ max 0 (α i - 1))

/-- Explicit unfolding formula for `PaperLib.Metric.anisotropicQuasiConst`. -/
theorem anisotropicQuasiConst_def {ι : Type*} (α : ι → ℝ) :
    anisotropicQuasiConst α = max 1 (⨆ i, (2 : ℝ) ^ max 0 (α i - 1)) := rfl

/-- `anisotropicQuasiConst α` is always at least $1$. -/
theorem one_le_anisotropicQuasiConst {ι : Type*} (α : ι → ℝ) : 1 ≤ anisotropicQuasiConst α :=
  le_max_left _ _

/-- Each coordinate factor $2^{\max(0, \alpha_i - 1)}$ is at most `anisotropicQuasiConst α`. -/
theorem two_rpow_le_anisotropicQuasiConst {ι : Type*} [Finite ι] (α : ι → ℝ) (i : ι) :
    (2 : ℝ) ^ max 0 (α i - 1) ≤ anisotropicQuasiConst α :=
  (le_ciSup (f := fun j ↦ (2 : ℝ) ^ max 0 (α j - 1)) (Set.finite_range _).bddAbove i).trans
    (le_max_right _ _)

/-- Whenever $\alpha_i \le 1$ for all $i \in \iota$, the quasi-metric constant equals $1$. -/
theorem anisotropicQuasiConst_eq_one_of_le_one {ι : Type*} {α : ι → ℝ} (hα : ∀ i, α i ≤ 1) :
    anisotropicQuasiConst α = 1 := by
  rw [anisotropicQuasiConst_def, max_eq_left_iff]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp
  · exact ciSup_le fun i ↦ (PaperLib.Real.two_rpow_max_zero_sub_one_eq_one (hα i)).le

end QuasiConst
section PseudoMetricEval
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Evaluation of `weightedAnisotropicDist` at `ENNReal.ofReal p` ($p > 0$) for $w \ge 0$. -/
theorem weightedAnisotropicDist_ofReal {p : ℝ} (hp : 0 < p) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist (ENNReal.ofReal p) w α x y =
      (∑ i, (w i * dist (x i) (y i) ^ α i) ^ p) ^ p⁻¹ := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [weightedAnisotropicDist_def, PiLp.norm_eq_sum (by rw [hp_toReal]; exact hp), hp_toReal,
    one_div]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_coord_eq hw x y i]

/-- Evaluation of `weightedAnisotropicDist` at $(p : \mathbb{R}_{\ge 0})$ ($p > 0$, $w \ge 0$). -/
theorem weightedAnisotropicDist_coe_nnreal {p : ℝ≥0} (hp : 0 < p) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist (p : ℝ≥0∞) w α x y =
      (∑ i, (w i * dist (x i) (y i) ^ α i) ^ (p : ℝ)) ^ (p : ℝ)⁻¹ := by
  simpa [ENNReal.ofReal_coe_nnreal] using weightedAnisotropicDist_ofReal (p := (p : ℝ)) hp hw α x y

/-- Evaluation of `weightedAnisotropicDist` at $p = 1$ for nonnegative weights. -/
theorem weightedAnisotropicDist_one {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α : ι → ℝ)
    (x y : ∀ i, X i) :
    weightedAnisotropicDist 1 w α x y = ∑ i, w i * dist (x i) (y i) ^ α i := by
  simpa using weightedAnisotropicDist_ofReal one_pos hw α x y

/-- Evaluation of `weightedAnisotropicDist` at $p = 2$ for nonnegative weights. -/
theorem weightedAnisotropicDist_two {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α : ι → ℝ)
    (x y : ∀ i, X i) :
    weightedAnisotropicDist 2 w α x y = √(∑ i, (w i * dist (x i) (y i) ^ α i) ^ 2) := by
  rw [weightedAnisotropicDist_def, PiLp.norm_eq_of_L2]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_coord_eq hw x y i]

/-- Evaluation of `weightedAnisotropicDist` at $p = \infty$ for nonnegative weights. -/
theorem weightedAnisotropicDist_top {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (α : ι → ℝ)
    (x y : ∀ i, X i) :
    weightedAnisotropicDist ∞ w α x y = ⨆ i, w i * dist (x i) (y i) ^ α i := by
  rw [weightedAnisotropicDist_def, PiLp.norm_eq_ciSup]
  exact iSup_congr fun i ↦ by rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_coord_eq hw x y i]

/-- Exact coordinate-slice distance formula under `Function.update` for $1 \le p \le \infty$. -/
theorem weightedAnisotropicDist_update [DecidableEq ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {w α : ι → ℝ} {i : ι} (hwi : 0 ≤ w i) (hα : ∀ j, 0 < α j)
    (x : ∀ j, X j) (u v : X i) :
    weightedAnisotropicDist p w α (Function.update x i u) (Function.update x i v) =
      w i * dist u v ^ α i := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hsingle : WithLp.toLp p
      (fun j ↦ w j * dist (Function.update x i u j) (Function.update x i v j) ^ α j) =
      PiLp.single p i (w i * dist u v ^ α i) := by
    ext j; rcases eq_or_ne j i with rfl | hji <;>
      simp [*, dist_self, Real.zero_rpow (hα j).ne']
  rw [weightedAnisotropicDist_def, hsingle, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hwi (Real.rpow_nonneg dist_nonneg _))]

/-- Symmetry of `weightedAnisotropicDist` on products of pseudometric spaces. -/
theorem weightedAnisotropicDist_comm (p : ℝ≥0∞) (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist p w α x y = weightedAnisotropicDist p w α y x := by
  simp only [weightedAnisotropicDist_def, dist_comm]

/-- Self-distance vanishes whenever every anisotropy exponent is strictly positive. -/
@[simp]
theorem weightedAnisotropicDist_self (p : ℝ≥0∞) (w : ι → ℝ) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (x : ∀ i, X i) :
    weightedAnisotropicDist p w α x x = 0 := by
  have hzero : WithLp.toLp p (fun i ↦ w i * dist (x i) (x i) ^ α i) = 0 := by
    ext i; simp [Real.zero_rpow (hα i).ne']
  rw [weightedAnisotropicDist_def, hzero]
  exact (equiv_lpPiLp_norm (0 : lp (fun _ : ι ↦ ℝ) p)).trans lp.norm_zero

/-- Sharp product quasi-metric triangle inequality for $1 \le p \le \infty$, $w_i \ge 0$, and
$\alpha_i > 0$. -/
theorem weightedAnisotropicDist_quasi_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) {w α : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i, 0 < α i) (x y z : ∀ i, X i) :
    weightedAnisotropicDist p w α x z ≤
      anisotropicQuasiConst α *
        (weightedAnisotropicDist p w α x y + weightedAnisotropicDist p w α y z) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hK0 : 0 ≤ anisotropicQuasiConst α := zero_le_one.trans (one_le_anisotropicQuasiConst α)
  let vx : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (fun i ↦ w i * dist (x i) (y i) ^ α i)
  let vy : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (fun i ↦ w i * dist (y i) (z i) ^ α i)
  let vz : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (fun i ↦ w i * dist (x i) (z i) ^ α i)
  change ‖vz‖ ≤ anisotropicQuasiConst α * (‖vx‖ + ‖vy‖)
  have hcoord : ∀ i, ‖vz i‖ ≤ ‖(anisotropicQuasiConst α • (vx + vy)) i‖ := fun i ↦ by
    have htri := Real.rpow_le_rpow dist_nonneg (dist_triangle (x i) (y i) (z i)) (hα i).le
    have hsub := PaperLib.Real.rpow_add_le_two_rpow_mul_add_rpow
      (dist_nonneg (x := x i) (y := y i)) (dist_nonneg (x := y i) (y := z i)) (hα i)
    have hsum0 : 0 ≤ w i * dist (x i) (y i) ^ α i + w i * dist (y i) (z i) ^ α i :=
      add_nonneg (mul_nonneg (hw i) (Real.rpow_nonneg dist_nonneg _))
        (mul_nonneg (hw i) (Real.rpow_nonneg dist_nonneg _))
    have h1 : w i * dist (x i) (z i) ^ α i ≤
        anisotropicQuasiConst α *
          (w i * dist (x i) (y i) ^ α i + w i * dist (y i) (z i) ^ α i) :=
      calc w i * dist (x i) (z i) ^ α i
          ≤ w i * ((2 : ℝ) ^ max 0 (α i - 1) *
              (dist (x i) (y i) ^ α i + dist (y i) (z i) ^ α i)) :=
            mul_le_mul_of_nonneg_left (htri.trans hsub) (hw i)
        _ = (2 : ℝ) ^ max 0 (α i - 1) *
              (w i * dist (x i) (y i) ^ α i + w i * dist (y i) (z i) ^ α i) := by ring
        _ ≤ anisotropicQuasiConst α *
              (w i * dist (x i) (y i) ^ α i + w i * dist (y i) (z i) ^ α i) :=
            mul_le_mul_of_nonneg_right (two_rpow_le_anisotropicQuasiConst α i) hsum0
    have hlhs : ‖vz i‖ = w i * dist (x i) (z i) ^ α i := by
      simp only [vz, Real.norm_eq_abs, abs_coord_eq hw x z i]
    have hrhs : ‖(anisotropicQuasiConst α • (vx + vy)) i‖ =
        anisotropicQuasiConst α *
          (w i * dist (x i) (y i) ^ α i + w i * dist (y i) (z i) ^ α i) := by
      simp only [PiLp.smul_apply, PiLp.add_apply, vx, vy, smul_eq_mul, Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg hK0 hsum0)
    rwa [hlhs, hrhs]
  calc ‖vz‖ ≤ ‖anisotropicQuasiConst α • (vx + vy)‖ := PiLp.norm_mono hcoord
    _ = anisotropicQuasiConst α * ‖vx + vy‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK0]
    _ ≤ anisotropicQuasiConst α * (‖vx‖ + ‖vy‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le vx vy) hK0

/-- Exact metric triangle inequality in the concave regime $0 < \alpha_i \le 1$ and $1 \le p$. -/
theorem weightedAnisotropicDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) {w α : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hα₀ : ∀ i, 0 < α i) (hα₁ : ∀ i, α i ≤ 1) (x y z : ∀ i, X i) :
    weightedAnisotropicDist p w α x z ≤
      weightedAnisotropicDist p w α x y + weightedAnisotropicDist p w α y z := by
  simpa [anisotropicQuasiConst_eq_one_of_le_one hα₁] using
    weightedAnisotropicDist_quasi_triangle hp hw hα₀ x y z

/-- Antitonicity of `weightedAnisotropicDist` in $1 \le p \le q \le \infty$. -/
theorem weightedAnisotropicDist_anti {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist q w α x y ≤ weightedAnisotropicDist p w α x y := by
  let v : ι → ℝ := fun i ↦ w i * dist (x i) (y i) ^ α i
  let f : lp (fun _ : ι ↦ ℝ) p := Equiv.lpPiLp.symm (WithLp.toLp p v)
  let g : lp (fun _ : ι ↦ ℝ) q := Equiv.lpPiLp.symm (WithLp.toLp q v)
  calc weightedAnisotropicDist q w α x y
      = ‖g‖ := equiv_lpPiLp_norm g
    _ ≤ ‖f‖ := lp.norm_le_norm_of_exponent_le (zero_lt_one.trans_le hp).ne' hpq fun _ ↦ rfl
    _ = weightedAnisotropicDist p w α x y := (equiv_lpPiLp_norm f).symm

/-- The $\ell^\infty$ anisotropic distance is at most the $\ell^p$ distance for $1 \le p$. -/
theorem weightedAnisotropicDist_top_le {p : ℝ≥0∞} (hp : 1 ≤ p) (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist ∞ w α x y ≤ weightedAnisotropicDist p w α x y :=
  weightedAnisotropicDist_anti hp le_top w α x y

/-- Every weighted coordinate term is bounded above by `weightedAnisotropicDist p w α x y` for
$1 \le p \le \infty$ and $w \ge 0$. -/
theorem mul_rpow_dist_le_weightedAnisotropicDist {p : ℝ≥0∞} (hp : 1 ≤ p) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (α : ι → ℝ) (x y : ∀ i, X i) (i : ι) :
    w i * dist (x i) (y i) ^ α i ≤ weightedAnisotropicDist p w α x y := by
  refine le_trans ?_ (weightedAnisotropicDist_top_le hp w α x y)
  rw [weightedAnisotropicDist_top hw]
  exact le_ciSup (f := fun j ↦ w j * dist (x j) (y j) ^ α j) (Set.finite_range _).bddAbove i

/-- For $1 \le p \le \infty$, the $\ell^p$ anisotropic distance is at most the $\ell^1$ distance. -/
theorem weightedAnisotropicDist_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist p w α x y ≤ weightedAnisotropicDist 1 w α x y :=
  weightedAnisotropicDist_anti le_rfl hp w α x y

/-- The $\ell^1$ anisotropic distance is at most $|\iota|$ times the $\ell^\infty$ distance for
$w \ge 0$. -/
theorem weightedAnisotropicDist_one_le_card_mul_top {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist 1 w α x y ≤
      (Fintype.card ι : ℝ) * weightedAnisotropicDist ∞ w α x y := by
  rw [weightedAnisotropicDist_one hw]
  exact (Finset.sum_le_sum fun i _ ↦
    mul_rpow_dist_le_weightedAnisotropicDist le_top hw α x y i).trans_eq (by simp)

/-- Reverse H\"older comparison between finite aggregation exponents $1 \le p \le q$. -/
theorem weightedAnisotropicDist_ofReal_le_max_card_rpow_mul {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (w α : ι → ℝ) (x y : ∀ i, X i) :
    weightedAnisotropicDist (ENNReal.ofReal p) w α x y ≤
      (max 1 (Fintype.card ι : ℝ)) ^ (p⁻¹ - q⁻¹) *
        weightedAnisotropicDist (ENNReal.ofReal q) w α x y := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp
  · rw [weightedAnisotropicDist_def, weightedAnisotropicDist_def]
    set v : ι → ℝ := fun i ↦ w i * dist (x i) (y i) ^ α i
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hq0 : 0 < q := hp0.trans_le hpq
    have hm : max 1 (Fintype.card ι : ℝ) = Fintype.card ι :=
      max_eq_right (Nat.one_le_cast.2 Fintype.card_pos)
    have hpow : (∑ i, ‖v i‖ ^ p) ^ (q / p) ≤
        (Fintype.card ι : ℝ) ^ (q / p - 1) * ∑ i, ‖v i‖ ^ q := by
      simpa only [Finset.card_univ, ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ _ hp0.ne'] using
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
          (f := fun i ↦ ‖v i‖ ^ p) ((one_le_div hp0).2 hpq) fun i _ ↦ by positivity
    have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
    rw [PiLp.norm_eq_sum (by rw [hp_toReal]; exact hp0),
      PiLp.norm_eq_sum (by rw [hq_toReal]; exact hq0), hp_toReal, hq_toReal, hm]
    have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hsump0 : 0 ≤ ∑ i, ‖v i‖ ^ p := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (∑ i, ‖v i‖ ^ p) ^ (1 / p)
        = ((∑ i, ‖v i‖ ^ p) ^ (q / p)) ^ (1 / q) := by
            rw [← Real.rpow_mul hsump0]; congr 1; field_simp
      _ ≤ ((Fintype.card ι : ℝ) ^ (q / p - 1) * ∑ i, ‖v i‖ ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = (Fintype.card ι : ℝ) ^ (p⁻¹ - q⁻¹) * (∑ i, ‖v i‖ ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
              ← Real.rpow_mul hcard0]
            congr 2; field_simp

end PseudoMetricEval
section MetricSeparation
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

/-- Separation characterization on metric factors for all $p \in [0, \infty]$, $w_i > 0$, and
$\alpha_i > 0$. -/
theorem weightedAnisotropicDist_eq_zero_iff (p : ℝ≥0∞) {w α : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hα : ∀ i, 0 < α i) {x y : ∀ i, X i} :
    weightedAnisotropicDist p w α x y = 0 ↔ x = y := by
  let f : lp (fun _ : ι ↦ ℝ) p :=
    Equiv.lpPiLp.symm (WithLp.toLp p (fun i ↦ w i * dist (x i) (y i) ^ α i))
  have hnorm : weightedAnisotropicDist p w α x y = ‖f‖ := equiv_lpPiLp_norm f
  rw [hnorm, lp.norm_eq_zero_iff, lp.ext_iff, funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  change w i * dist (x i) (y i) ^ α i = 0 ↔ x i = y i
  rw [mul_eq_zero, or_iff_right (hw i).ne', Real.rpow_eq_zero dist_nonneg (hα i).ne', dist_eq_zero]

/-- Strict positivity characterization of `weightedAnisotropicDist` on metric factor spaces
for all $p \in [0, \infty]$. -/
theorem weightedAnisotropicDist_pos_iff (p : ℝ≥0∞) {w α : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hα : ∀ i, 0 < α i) {x y : ∀ i, X i} :
    0 < weightedAnisotropicDist p w α x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (weightedAnisotropicDist_nonneg p w α x y), ne_comm,
    Ne, weightedAnisotropicDist_eq_zero_iff p hw hα]

end MetricSeparation

/-! ### 4. `WeightedAnisotropicProd` and Topology (`\label{thm:wap-topology-complete-proper}`) -/

/-- The Cartesian product $\prod_{i \in \iota} X_i$ equipped with the weighted anisotropic $\ell^p$
product distance $d_{p, w, \alpha}$ and the induced product topology, uniformity, bornology, and
measurable space. -/
@[ext]
structure WeightedAnisotropicProd {ι : Type*} (p : ℝ≥0∞) (w α : ι → ℝ) (X : ι → Type*) where
  /-- Wraps a coordinate tuple in `WeightedAnisotropicProd p w α X`. -/
  ofProd ::
  /-- Extracts the underlying coordinate tuple in `∀ i, X i`. -/
  toProd : ∀ i, X i

namespace WeightedAnisotropicProd

section Basic
variable {ι : Type*} {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}

/-- Extracting the underlying tuple from `ofProd x` returns `x`. -/
@[simp] theorem toProd_ofProd (x : ∀ i, X i) :
    (ofProd x : WeightedAnisotropicProd p w α X).toProd = x := rfl

/-- Wrapping `x.toProd` with `ofProd` recovers `x`. -/
@[simp, grind =] theorem ofProd_toProd (x : WeightedAnisotropicProd p w α X) :
    ofProd x.toProd = x := rfl

/-- The coordinate projection `toProd` is injective. -/
theorem toProd_injective :
    Function.Injective (toProd : WeightedAnisotropicProd p w α X → ∀ i, X i) :=
  fun _ _ h ↦ WeightedAnisotropicProd.ext h

/-- The tuple constructor `ofProd` is injective. -/
theorem ofProd_injective :
    Function.Injective (ofProd : (∀ i, X i) → WeightedAnisotropicProd p w α X) :=
  fun _ _ h ↦ congrArg toProd h

/-- Two elements of `WeightedAnisotropicProd` are equal iff their underlying tuples coincide. -/
@[simp] theorem toProd_inj {x y : WeightedAnisotropicProd p w α X} :
    x.toProd = y.toProd ↔ x = y := toProd_injective.eq_iff

/-- Two wrapped tuples `ofProd x` and `ofProd y` are equal iff `x = y`. -/
@[grind =] theorem ofProd_inj {x y : ∀ i, X i} :
    (ofProd x : WeightedAnisotropicProd p w α X) = ofProd y ↔ x = y := ofProd_injective.eq_iff

/-- Canonical equivalence between `WeightedAnisotropicProd p w α X` and `∀ i, X i`. -/
@[expose] def equivPi : WeightedAnisotropicProd p w α X ≃ ∀ i, X i :=
  ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit unfolding formula for `WeightedAnisotropicProd.equivPi`. -/
theorem equivPi_def :
    (equivPi : WeightedAnisotropicProd p w α X ≃ ∀ i, X i) =
      ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward evaluation of `equivPi` returns `x.toProd`. -/
@[simp] theorem equivPi_apply (x : WeightedAnisotropicProd p w α X) : equivPi x = x.toProd := rfl

/-- Inverse evaluation of `equivPi` returns `ofProd x`. -/
@[simp] theorem equivPi_symm_apply (x : ∀ i, X i) :
    (equivPi.symm x : WeightedAnisotropicProd p w α X) = ofProd x := rfl

/-- The image of a subset `s` under `ofProd` equals its preimage under `toProd`. -/
theorem image_ofProd_eq_preimage (s : Set (∀ i, X i)) :
    (ofProd '' s : Set (WeightedAnisotropicProd p w α X)) = toProd ⁻¹' s :=
  equivPi.symm.image_eq_preimage_symm s

/-- The image of a subset `s` under `toProd` equals its preimage under `ofProd`. -/
theorem image_toProd_eq_preimage (s : Set (WeightedAnisotropicProd p w α X)) :
    toProd '' s = ofProd ⁻¹' s := equivPi.image_eq_preimage_symm s

/-- `WeightedAnisotropicProd` inherits `Nonempty` from its factor family. -/
instance instNonempty [∀ i, Nonempty (X i)] : Nonempty (WeightedAnisotropicProd p w α X) :=
  equivPi.nonempty_congr.2 inferInstance

/-- `WeightedAnisotropicProd` inherits `Inhabited` from its factor family. -/
instance instInhabited [∀ i, Inhabited (X i)] :
    Inhabited (WeightedAnisotropicProd p w α X) :=
  ⟨ofProd default⟩

/-- The underlying tuple of `default` on `WeightedAnisotropicProd` is `default`. -/
@[simp] theorem toProd_default [∀ i, Inhabited (X i)] :
    (default : WeightedAnisotropicProd p w α X).toProd = default := rfl

/-- `WeightedAnisotropicProd` inherits `Subsingleton` from its factor family. -/
instance instSubsingleton [∀ i, Subsingleton (X i)] :
    Subsingleton (WeightedAnisotropicProd p w α X) := equivPi.subsingleton

/-- `WeightedAnisotropicProd` inherits `Unique` from its factor family. -/
instance instUnique [∀ i, Unique (X i)] : Unique (WeightedAnisotropicProd p w α X) :=
  equivPi.unique

/-- `WeightedAnisotropicProd` is nontrivial whenever `∀ i, X i` is nontrivial. -/
instance instNontrivial [Nontrivial (∀ i, X i)] :
    Nontrivial (WeightedAnisotropicProd p w α X) := ofProd_injective.nontrivial

end Basic
section TopologyUniformityMeasurable
variable {ι : Type*} {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}

/-- The product topology on `WeightedAnisotropicProd p w α X`, induced from `∀ i, X i`. -/
instance instTopologicalSpace [∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (WeightedAnisotropicProd p w α X) :=
  TopologicalSpace.induced toProd inferInstance

/-- The coordinate tuple extraction `toProd` is continuous. -/
@[fun_prop] theorem continuous_toProd [∀ i, TopologicalSpace (X i)] :
    Continuous (toProd : WeightedAnisotropicProd p w α X → ∀ i, X i) := continuous_induced_dom

/-- Each coordinate projection `x ↦ x.toProd i` is continuous. -/
@[fun_prop] theorem continuous_apply [∀ i, TopologicalSpace (X i)] (i : ι) :
    Continuous (fun x : WeightedAnisotropicProd p w α X ↦ x.toProd i) :=
  (_root_.continuous_apply i).comp continuous_toProd

/-- The tuple wrapper `ofProd` is continuous. -/
@[fun_prop] theorem continuous_ofProd [∀ i, TopologicalSpace (X i)] :
    Continuous (ofProd : (∀ i, X i) → WeightedAnisotropicProd p w α X) :=
  continuous_induced_rng.2 continuous_id

/-- Canonical homeomorphism between `WeightedAnisotropicProd p w α X` and `∀ i, X i`. -/
@[expose] def homeomorphPi [∀ i, TopologicalSpace (X i)] :
    WeightedAnisotropicProd p w α X ≃ₜ ∀ i, X i :=
  ⟨equivPi, continuous_toProd, continuous_ofProd⟩

/-- The underlying equivalence of `homeomorphPi` is `equivPi`. -/
@[simp] theorem homeomorphPi_toEquiv [∀ i, TopologicalSpace (X i)] :
    (homeomorphPi : WeightedAnisotropicProd p w α X ≃ₜ ∀ i, X i).toEquiv = equivPi := rfl

/-- Forward evaluation of `homeomorphPi` returns `x.toProd`. -/
@[simp] theorem homeomorphPi_apply [∀ i, TopologicalSpace (X i)]
    (x : WeightedAnisotropicProd p w α X) : homeomorphPi x = x.toProd := rfl

/-- Inverse evaluation of `homeomorphPi` returns `ofProd x`. -/
@[simp] theorem homeomorphPi_symm_apply [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) :
    (homeomorphPi.symm x : WeightedAnisotropicProd p w α X) = ofProd x := rfl

/-- `WeightedAnisotropicProd` inherits `T0Space` from its factors. -/
instance instT0Space [∀ i, TopologicalSpace (X i)] [∀ i, T0Space (X i)] :
    T0Space (WeightedAnisotropicProd p w α X) := homeomorphPi.symm.t0Space

/-- `WeightedAnisotropicProd` inherits `T2Space` from its factors. -/
instance instT2Space [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] :
    T2Space (WeightedAnisotropicProd p w α X) := homeomorphPi.symm.t2Space

/-- `WeightedAnisotropicProd` inherits `SecondCountableTopology` over countable index sets. -/
instance instSecondCountableTopology [Countable ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] :
    SecondCountableTopology (WeightedAnisotropicProd p w α X) :=
  homeomorphPi.secondCountableTopology

/-- `WeightedAnisotropicProd` inherits `SeparableSpace` over countable index sets. -/
instance instSeparableSpace [Countable ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, SeparableSpace (X i)] :
    SeparableSpace (WeightedAnisotropicProd p w α X) :=
  homeomorphPi.symm.surjective.denseRange.separableSpace homeomorphPi.symm.continuous

/-- `WeightedAnisotropicProd` inherits `CompactSpace` from compact factor spaces. -/
instance instCompactSpace [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] :
    CompactSpace (WeightedAnisotropicProd p w α X) := homeomorphPi.symm.compactSpace

/-- The product uniformity on `WeightedAnisotropicProd p w α X`, induced from `∀ i, X i`. -/
instance instUniformSpace [∀ i, UniformSpace (X i)] :
    UniformSpace (WeightedAnisotropicProd p w α X) := UniformSpace.comap toProd inferInstance

/-- The coordinate tuple extraction `toProd` is uniformly continuous. -/
@[fun_prop] theorem uniformContinuous_toProd [∀ i, UniformSpace (X i)] :
    UniformContinuous (toProd : WeightedAnisotropicProd p w α X → ∀ i, X i) :=
  uniformContinuous_comap

/-- The tuple wrapper `ofProd` is uniformly continuous. -/
@[fun_prop] theorem uniformContinuous_ofProd [∀ i, UniformSpace (X i)] :
    UniformContinuous (ofProd : (∀ i, X i) → WeightedAnisotropicProd p w α X) :=
  uniformContinuous_comap' uniformContinuous_id

/-- Canonical uniform equivalence between `WeightedAnisotropicProd p w α X` and `∀ i, X i`. -/
@[expose] def uniformEquivPi [∀ i, UniformSpace (X i)] :
    WeightedAnisotropicProd p w α X ≃ᵤ ∀ i, X i :=
  ⟨equivPi, uniformContinuous_toProd, uniformContinuous_ofProd⟩

/-- The underlying equivalence of `uniformEquivPi` is `equivPi`. -/
@[simp] theorem uniformEquivPi_toEquiv [∀ i, UniformSpace (X i)] :
    (uniformEquivPi : WeightedAnisotropicProd p w α X ≃ᵤ ∀ i, X i).toEquiv = equivPi := rfl

/-- The underlying homeomorphism of `uniformEquivPi` is `homeomorphPi`. -/
@[simp] theorem uniformEquivPi_toHomeomorph [∀ i, UniformSpace (X i)] :
    (uniformEquivPi : WeightedAnisotropicProd p w α X ≃ᵤ ∀ i, X i).toHomeomorph = homeomorphPi :=
  rfl

/-- Forward evaluation of `uniformEquivPi` returns `x.toProd`. -/
@[simp] theorem uniformEquivPi_apply [∀ i, UniformSpace (X i)]
    (x : WeightedAnisotropicProd p w α X) : uniformEquivPi x = x.toProd := rfl

/-- Inverse evaluation of `uniformEquivPi` returns `ofProd x`. -/
@[simp] theorem uniformEquivPi_symm_apply [∀ i, UniformSpace (X i)] (x : ∀ i, X i) :
    (uniformEquivPi.symm x : WeightedAnisotropicProd p w α X) = ofProd x := rfl

/-- Completeness transfers from complete uniform factor spaces via `uniformEquivPi`. -/
instance instCompleteSpace [∀ i, UniformSpace (X i)] [∀ i, CompleteSpace (X i)] :
    CompleteSpace (WeightedAnisotropicProd p w α X) :=
  uniformEquivPi.completeSpace_iff.2 inferInstance

/-- The product bornology on `WeightedAnisotropicProd p w α X`, induced from `∀ i, X i`. -/
instance instBornology [∀ i, Bornology (X i)] :
    Bornology (WeightedAnisotropicProd p w α X) := Bornology.induced toProd

/-- A subset of `WeightedAnisotropicProd` is bounded iff its image under `toProd` is bounded. -/
@[simp] theorem isBounded_image_toProd_iff [∀ i, Bornology (X i)]
    {s : Set (WeightedAnisotropicProd p w α X)} :
    IsBounded (toProd '' s) ↔ IsBounded s := isBounded_induced.symm

/-- The preimage of a subset under `toProd` is bounded iff the subset is bounded in `∀ i, X i`. -/
@[simp] theorem isBounded_preimage_toProd_iff [∀ i, Bornology (X i)] {s : Set (∀ i, X i)} :
    IsBounded (toProd ⁻¹' s : Set (WeightedAnisotropicProd p w α X)) ↔ IsBounded s := by
  have himg : toProd '' (ofProd '' s : Set (WeightedAnisotropicProd p w α X)) = s := by ext; simp
  rw [← image_ofProd_eq_preimage, ← isBounded_image_toProd_iff, himg]

/-- The product measurable space on `WeightedAnisotropicProd`, pulled back along `toProd`. -/
instance instMeasurableSpace [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace (WeightedAnisotropicProd p w α X) := MeasurableSpace.comap toProd inferInstance

/-- The coordinate tuple extraction `toProd` is measurable. -/
@[fun_prop] theorem measurable_toProd [∀ i, MeasurableSpace (X i)] :
    Measurable (toProd : WeightedAnisotropicProd p w α X → ∀ i, X i) := comap_measurable toProd

/-- The tuple wrapper `ofProd` is measurable. -/
@[fun_prop] theorem measurable_ofProd [∀ i, MeasurableSpace (X i)] :
    Measurable (ofProd : (∀ i, X i) → WeightedAnisotropicProd p w α X) := by
  rintro _ ⟨t, ht, rfl⟩; exact ht

/-- Canonical measurable equivalence between `WeightedAnisotropicProd p w α X` and `∀ i, X i`. -/
@[expose] def measurableEquivPi [∀ i, MeasurableSpace (X i)] :
    WeightedAnisotropicProd p w α X ≃ᵐ ∀ i, X i :=
  ⟨equivPi, measurable_toProd, measurable_ofProd⟩

/-- The underlying equivalence of `measurableEquivPi` is `equivPi`. -/
@[simp] theorem measurableEquivPi_toEquiv [∀ i, MeasurableSpace (X i)] :
    (measurableEquivPi : WeightedAnisotropicProd p w α X ≃ᵐ ∀ i, X i).toEquiv = equivPi := rfl

/-- Forward evaluation of `measurableEquivPi` returns `x.toProd`. -/
@[simp] theorem measurableEquivPi_apply [∀ i, MeasurableSpace (X i)]
    (x : WeightedAnisotropicProd p w α X) : measurableEquivPi x = x.toProd := rfl

/-- Inverse evaluation of `measurableEquivPi` returns `ofProd x`. -/
@[simp] theorem measurableEquivPi_symm_apply [∀ i, MeasurableSpace (X i)] (x : ∀ i, X i) :
    (measurableEquivPi.symm x : WeightedAnisotropicProd p w α X) = ofProd x := rfl

/-- `WeightedAnisotropicProd` inherits `OpensMeasurableSpace` over countable second-countable
factors. -/
instance instOpensMeasurableSpace [Countable ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)] :
    OpensMeasurableSpace (WeightedAnisotropicProd p w α X) :=
  ⟨by
    change borel (WeightedAnisotropicProd p w α X) ≤ MeasurableSpace.comap toProd MeasurableSpace.pi
    rw [borel_comap]; exact MeasurableSpace.comap_mono OpensMeasurableSpace.borel_le⟩

/-- `WeightedAnisotropicProd` inherits `BorelSpace` on countable second-countable Borel factors. -/
instance instBorelSpace [Countable ι] [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] :
    BorelSpace (WeightedAnisotropicProd p w α X) :=
  ⟨by
    change MeasurableSpace.comap toProd MeasurableSpace.pi = borel (WeightedAnisotropicProd p w α X)
    rw [borel_comap, ← @BorelSpace.measurable_eq (∀ i, X i) _ _ inferInstance]⟩

end TopologyUniformityMeasurable
section Dist
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*} [∀ i, Dist (X i)]

/-- `Dist` instance on `WeightedAnisotropicProd` given by
`PaperLib.Metric.weightedAnisotropicDist`. -/
noncomputable instance instDist : Dist (WeightedAnisotropicProd p w α X) where
  dist x y := weightedAnisotropicDist p w α x.toProd y.toProd

/-- Unfolding formula for `dist` on `WeightedAnisotropicProd` via `weightedAnisotropicDist`. -/
theorem dist_eq (x y : WeightedAnisotropicProd p w α X) :
    dist x y = weightedAnisotropicDist p w α x.toProd y.toProd := rfl

/-- Distance between wrapped tuples `ofProd x` and `ofProd y` equals `weightedAnisotropicDist`. -/
@[simp, grind =] theorem dist_ofProd (x y : ∀ i, X i) :
    dist (ofProd x : WeightedAnisotropicProd p w α X) (ofProd y) =
      weightedAnisotropicDist p w α x y := rfl

end Dist
section MetricRegime
variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {w α : ι → ℝ} {X : ι → Type*}

private lemma coord_le_dist [∀ i, PseudoMetricSpace (X i)] [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)]
    (x y : WeightedAnisotropicProd p w α X) (i : ι) :
    w i * dist (x.toProd i) (y.toProd i) ^ α i ≤ dist x y :=
  mul_rpow_dist_le_weightedAnisotropicDist Fact.out
    (fun j ↦ ((Fact.out : ∀ k, 0 < w k) j).le) α x.toProd y.toProd i

private lemma dist_le_sum_coord [∀ i, PseudoMetricSpace (X i)] [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)]
    (x y : WeightedAnisotropicProd p w α X) :
    dist x y ≤ ∑ i, w i * dist (x.toProd i) (y.toProd i) ^ α i := by
  rw [dist_eq, ← weightedAnisotropicDist_one (fun j ↦ ((Fact.out : ∀ k, 0 < w k) j).le)]
  exact weightedAnisotropicDist_le_one Fact.out w α x.toProd y.toProd

private lemma dist_lt_of_coord_lt [∀ i, PseudoMetricSpace (X i)] [Fact (1 ≤ p)]
    [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] {x y : WeightedAnisotropicProd p w α X} {r : ℝ}
    (hr : 0 < r)
    (h : ∀ i, dist (x.toProd i) (y.toProd i) <
      (r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹) : dist x y < r := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rwa [dist_eq, weightedAnisotropicDist_isEmpty]
  · let m : ℝ := max 1 (Fintype.card ι : ℝ)
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hterm : ∀ i, w i * dist (x.toProd i) (y.toProd i) ^ α i < r / m := fun i ↦ by
      have hrpow := (Real.rpow_lt_rpow dist_nonneg (h i) (hα i)).trans_eq
        (Real.rpow_inv_rpow (div_nonneg hr.le (mul_nonneg hm_pos.le (hw i).le)) (hα i).ne')
      exact (mul_lt_mul_of_pos_left hrpow (hw i)).trans_eq
        (by dsimp [m]; have := (hw i).ne'; field_simp)
    refine (dist_le_sum_coord x y).trans_lt
      ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i).trans_le ?_)
    simpa using (mul_le_mul_of_nonneg_right (le_max_right 1 (Fintype.card ι : ℝ))
      (div_nonneg hr.le hm_pos.le)).trans_eq (mul_div_cancel₀ r hm_pos.ne')

private lemma uniformity_dist_eq_prod [∀ i, PseudoMetricSpace (X i)]
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] :
    𝓤 (WeightedAnisotropicProd p w α X) =
      ⨅ ε > 0, 𝓟 { q : WeightedAnisotropicProd p w α X × WeightedAnisotropicProd p w α X |
        dist q.1 q.2 < ε } := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  have hbasis_lhs : (𝓤 (WeightedAnisotropicProd p w α X)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ { q | ∀ i, dist (q.1.toProd i) (q.2.toProd i) < ε }) := by
    rw [uniformity_comap]
    refine (_root_.Metric.uniformity_basis_dist.comap
      (Prod.map (toProd : WeightedAnisotropicProd p w α X → ∀ i, X i) toProd)).congr
      (fun _ ↦ Iff.rfl) fun ε hε ↦ Set.ext fun _ ↦ dist_pi_lt_iff hε
  have hbasis_rhs : (⨅ ε > 0, 𝓟 { q : WeightedAnisotropicProd p w α X ×
      WeightedAnisotropicProd p w α X | dist q.1 q.2 < ε }).HasBasis
      (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ { q | dist q.1 q.2 < ε }) :=
    Filter.hasBasis_biInf_principal'
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.1 h) (min_le_left _ _),
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.1 h) (min_le_right _ _)⟩)
      ⟨1, zero_lt_one⟩
  ext s; rw [hbasis_lhs.mem_iff, hbasis_rhs.mem_iff]
  constructor
  · rintro ⟨δ, hδ, hs⟩
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · exact ⟨1, zero_lt_one, fun _ _ ↦ hs fun i ↦ (IsEmpty.false i).elim⟩
    · have hpos : ∀ i, 0 < w i * δ ^ α i := fun i ↦ mul_pos (hw i) (Real.rpow_pos_of_pos hδ _)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ w i * δ ^ α i)
        Finset.univ_nonempty
      refine ⟨w i₀ * δ ^ α i₀, hpos i₀, fun q hq ↦ hs fun i ↦ ?_⟩
      have h1 : w i * dist (q.1.toProd i) (q.2.toProd i) ^ α i < w i * δ ^ α i :=
        (coord_le_dist q.1 q.2 i).trans_lt
          (lt_of_lt_of_le (mem_ofPred.1 hq) (hi₀ i (Finset.mem_univ i)))
      exact (Real.rpow_lt_rpow_iff dist_nonneg hδ.le (hα i)).1 (lt_of_mul_lt_mul_left h1 (hw i).le)
  · rintro ⟨ε, hε, hs⟩
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · refine ⟨1, zero_lt_one, fun q _ ↦ hs ?_⟩
      change dist q.1 q.2 < ε; rwa [dist_eq, weightedAnisotropicDist_isEmpty]
    · let m : ℝ := max 1 (Fintype.card ι : ℝ)
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hδi : ∀ i, 0 < (ε / (m * w i)) ^ (α i)⁻¹ := fun i ↦
        Real.rpow_pos_of_pos (div_pos hε (mul_pos hm_pos (hw i))) _
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
        (fun i ↦ (ε / (m * w i)) ^ (α i)⁻¹) Finset.univ_nonempty
      refine ⟨(ε / (m * w i₀)) ^ (α i₀)⁻¹, hδi i₀, fun q hq ↦ hs ?_⟩
      exact dist_lt_of_coord_lt hε fun i ↦ lt_of_lt_of_le (hq i) (hi₀ i (Finset.mem_univ i))

private lemma cobounded_sets_eq_prod [∀ i, PseudoMetricSpace (X i)]
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] :
    (Bornology.cobounded (WeightedAnisotropicProd p w α X)).sets =
      { s | ∃ C : ℝ, ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, dist x y ≤ C } := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  ext s
  change s ∈ Bornology.cobounded (WeightedAnisotropicProd p w α X) ↔
    ∃ C : ℝ, ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, dist x y ≤ C
  rw [← isCobounded_def, ← isBounded_compl_iff, ← isBounded_image_toProd_iff,
    _root_.Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    let R : ℝ := max 0 C
    refine ⟨∑ i, w i * R ^ α i, fun x hx y hy ↦
      (dist_le_sum_coord x y).trans (Finset.sum_le_sum fun i _ ↦ ?_)⟩
    have hxy : dist (x.toProd i) (y.toProd i) ≤ R :=
      (dist_pi_le_iff (le_max_left 0 C)).1
        ((hC (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans (le_max_right 0 C)) i
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy (hα i).le) (hw i).le
  · rintro ⟨C, hC⟩
    let R : ℝ := max 0 C
    refine ⟨∑ i, (R / w i) ^ (α i)⁻¹, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ by have := hw i; positivity)).2 fun i ↦ ?_
    have h1 : w i * dist (x.toProd i) (y.toProd i) ^ α i ≤ R :=
      (coord_le_dist x y i).trans ((hC x hx y hy).trans (le_max_right 0 C))
    have hdi : dist (x.toProd i) (y.toProd i) ≤ (R / w i) ^ (α i)⁻¹ := by
      rw [← Real.rpow_rpow_inv dist_nonneg (hα i).ne']
      exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀' (hw i)).2 h1) (inv_nonneg.2 (hα i).le)
    exact hdi.trans (Finset.single_le_sum (f := fun j ↦ (R / w j) ^ (α j)⁻¹)
      (fun j _ ↦ by have := hw j; positivity) (Finset.mem_univ i))

section PseudoMetric
variable [∀ i, PseudoMetricSpace (X i)]
  [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

/-- `PseudoMetricSpace` structure on `WeightedAnisotropicProd p w α X` in the metric regime
$1 \le p \le \infty$, $w_i > 0$, and $0 < \alpha_i \le 1$, whose induced uniformity, topology, and
bornology are definitionally equal to the product structures. -/
noncomputable instance instPseudoMetricSpace :
    PseudoMetricSpace (WeightedAnisotropicProd p w α X) where
  dist_self x := by exact weightedAnisotropicDist_self p w Fact.out x.toProd
  dist_comm x y := by exact weightedAnisotropicDist_comm p w α x.toProd y.toProd
  dist_triangle x y z := by
    exact weightedAnisotropicDist_triangle Fact.out
      (fun i ↦ (Fact.out : ∀ j, 0 < w j) i |>.le) Fact.out Fact.out x.toProd y.toProd z.toProd
  toUniformSpace := inferInstance
  uniformity_dist := by exact uniformity_dist_eq_prod
  toBornology := inferInstance
  cobounded_sets := by exact cobounded_sets_eq_prod

/-- Outer Cartesian closed-ball inclusion (preimage form). -/
theorem closedBall_subset_pi_closedBall (x : WeightedAnisotropicProd p w α X) (r : ℝ) :
    _root_.Metric.closedBall x r ⊆
      toProd ⁻¹' Set.univ.pi
        (fun i ↦ _root_.Metric.closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  intro y hy; simp only [mem_preimage, mem_univ_pi, _root_.Metric.mem_closedBall] at hy ⊢; intro i
  rw [← Real.rpow_rpow_inv dist_nonneg (hα i).ne']
  exact Real.rpow_le_rpow (by positivity)
    ((le_div_iff₀' (hw i)).2 ((coord_le_dist y x i).trans hy)) (inv_nonneg.2 (hα i).le)

/-- Outer Cartesian closed-ball inclusion (`ofProd` image form). -/
theorem closedBall_subset_image_pi_closedBall (x : WeightedAnisotropicProd p w α X) (r : ℝ) :
    _root_.Metric.closedBall x r ⊆
      ofProd '' Set.univ.pi
        (fun i ↦ _root_.Metric.closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  rw [image_ofProd_eq_preimage]; exact closedBall_subset_pi_closedBall x r

/-- Inner Cartesian closed-ball inclusion (preimage form) for $r \ge 0$. -/
theorem pi_closedBall_subset_closedBall (x : WeightedAnisotropicProd p w α X) {r : ℝ} (hr : 0 ≤ r) :
    toProd ⁻¹' Set.univ.pi (fun i ↦ _root_.Metric.closedBall (x.toProd i)
      ((r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹)) ⊆ _root_.Metric.closedBall x r := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  let m : ℝ := max 1 (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  intro y hy; simp only [mem_preimage, mem_univ_pi, _root_.Metric.mem_closedBall] at hy ⊢
  refine (dist_le_sum_coord y x).trans ((Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ ↦ r / m) fun i _ ↦ ?_).trans ?_)
  · have hrpow := (Real.rpow_le_rpow dist_nonneg (hy i) (hα i).le).trans_eq
      (Real.rpow_inv_rpow (div_nonneg hr (mul_nonneg hm_pos.le (hw i).le)) (hα i).ne')
    exact (mul_le_mul_of_nonneg_left hrpow (hw i).le).trans_eq
      (by dsimp [m]; have := (hw i).ne'; field_simp)
  · simpa using (mul_le_mul_of_nonneg_right (le_max_right 1 (Fintype.card ι : ℝ))
      (div_nonneg hr hm_pos.le)).trans_eq (mul_div_cancel₀ r hm_pos.ne')

/-- Inner Cartesian closed-ball inclusion (`ofProd` image form) for $r \ge 0$. -/
theorem image_pi_closedBall_subset_closedBall (x : WeightedAnisotropicProd p w α X) {r : ℝ}
    (hr : 0 ≤ r) :
    ofProd '' Set.univ.pi (fun i ↦ _root_.Metric.closedBall (x.toProd i)
      ((r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹)) ⊆ _root_.Metric.closedBall x r := by
  rw [image_ofProd_eq_preimage]; exact pi_closedBall_subset_closedBall x hr

/-- Outer Cartesian open-ball inclusion (preimage form). -/
theorem ball_subset_pi_ball (x : WeightedAnisotropicProd p w α X) (r : ℝ) :
    _root_.Metric.ball x r ⊆
      toProd ⁻¹' Set.univ.pi (fun i ↦ _root_.Metric.ball (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  intro y hy; simp only [mem_preimage, mem_univ_pi, _root_.Metric.mem_ball] at hy ⊢; intro i
  rw [← Real.rpow_rpow_inv dist_nonneg (hα i).ne']
  exact Real.rpow_lt_rpow (by positivity)
    ((lt_div_iff₀' (hw i)).2 ((coord_le_dist y x i).trans_lt hy)) (inv_pos.2 (hα i))

/-- Outer Cartesian open-ball inclusion (`ofProd` image form). -/
theorem ball_subset_image_pi_ball (x : WeightedAnisotropicProd p w α X) (r : ℝ) :
    _root_.Metric.ball x r ⊆
      ofProd '' Set.univ.pi (fun i ↦ _root_.Metric.ball (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  rw [image_ofProd_eq_preimage]; exact ball_subset_pi_ball x r

/-- Inner Cartesian open-ball inclusion (preimage form) for $r > 0$. -/
theorem pi_ball_subset_ball (x : WeightedAnisotropicProd p w α X) {r : ℝ} (hr : 0 < r) :
    toProd ⁻¹' Set.univ.pi (fun i ↦ _root_.Metric.ball (x.toProd i)
      ((r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹)) ⊆ _root_.Metric.ball x r :=
  fun _ hy ↦ dist_lt_of_coord_lt hr fun i ↦ hy i trivial

/-- Inner Cartesian open-ball inclusion (`ofProd` image form) for $r > 0$. -/
theorem image_pi_ball_subset_ball (x : WeightedAnisotropicProd p w α X) {r : ℝ} (hr : 0 < r) :
    ofProd '' Set.univ.pi (fun i ↦ _root_.Metric.ball (x.toProd i)
      ((r / (max 1 (Fintype.card ι : ℝ) * w i)) ^ (α i)⁻¹)) ⊆ _root_.Metric.ball x r := by
  rw [image_ofProd_eq_preimage]; exact pi_ball_subset_ball x hr

/-- `ProperSpace` permanence: if every factor $(X_i, d_i)$ is proper, then
`WeightedAnisotropicProd p w α X` is proper. -/
instance instProperSpace [∀ i, ProperSpace (X i)] :
    ProperSpace (WeightedAnisotropicProd p w α X) where
  isCompact_closedBall x r :=
    ((isCompact_univ_pi fun i ↦ isCompact_closedBall (x.toProd i) _).image
      continuous_ofProd).of_isClosed_subset _root_.Metric.isClosed_closedBall
      (closedBall_subset_image_pi_closedBall x r)

end PseudoMetric
section TopBallEq
variable [∀ i, PseudoMetricSpace (X i)]
  [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)]

/-- At $p = \infty$ and $r \ge 0$, the anisotropic closed ball equals the exact Cartesian product
of factor closed balls (preimage form). -/
theorem closedBall_top_eq_pi_closedBall (x : WeightedAnisotropicProd ∞ w α X) {r : ℝ}
    (hr : 0 ≤ r) :
    _root_.Metric.closedBall x r =
      toProd ⁻¹' Set.univ.pi
        (fun i ↦ _root_.Metric.closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  have : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have hw : ∀ i, 0 < w i := Fact.out
  have hα : ∀ i, 0 < α i := Fact.out
  refine Subset.antisymm (closedBall_subset_pi_closedBall x r) fun y hy ↦ ?_
  simp only [mem_preimage, mem_univ_pi, _root_.Metric.mem_closedBall] at hy ⊢
  rw [dist_eq, weightedAnisotropicDist_top (fun j ↦ (hw j).le)]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simpa using hr
  · refine ciSup_le fun i ↦ ?_
    have hrpow : dist (y.toProd i) (x.toProd i) ^ α i ≤ r / w i :=
      (Real.rpow_le_rpow dist_nonneg (hy i) (hα i).le).trans_eq
        (Real.rpow_inv_rpow (div_nonneg hr (hw i).le) (hα i).ne')
    exact (mul_le_mul_of_nonneg_left hrpow (hw i).le).trans_eq (mul_div_cancel₀ r (hw i).ne')

/-- At $p = \infty$ and $r \ge 0$, the anisotropic closed ball equals the exact Cartesian product
of factor closed balls (`ofProd` image form). -/
theorem closedBall_top_eq_image_pi_closedBall (x : WeightedAnisotropicProd ∞ w α X) {r : ℝ}
    (hr : 0 ≤ r) :
    _root_.Metric.closedBall x r =
      ofProd '' Set.univ.pi
        (fun i ↦ _root_.Metric.closedBall (x.toProd i) ((r / w i) ^ (α i)⁻¹)) := by
  rw [image_ofProd_eq_preimage]; exact closedBall_top_eq_pi_closedBall x hr

end TopBallEq

/-- `MetricSpace` structure on `WeightedAnisotropicProd p w α X` when every factor is a metric
space and $1 \le p \le \infty$, $w_i > 0$, $0 < \alpha_i \le 1$. -/
noncomputable instance instMetricSpace [∀ i, MetricSpace (X i)]
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < α i)] [Fact (∀ i, α i ≤ 1)] :
    MetricSpace (WeightedAnisotropicProd p w α X) :=
  MetricSpace.ofT0PseudoMetricSpace _

end MetricRegime

/-- Positivity fact `∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i` for two-factor unit weights. -/
scoped instance instFactPosOneOneFin2 : Fact (∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num⟩

end WeightedAnisotropicProd

/-! ### 5. Superlinear Sharpness Witness (`\label{ex:wap-superlinear-witness}`) -/

section SuperlinearWitness

private lemma hα_one_two : ∀ j : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) j := by
  intro j; fin_cases j <;> norm_num

private lemma superlinear_step_dist {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : ℝ) :
    weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, a] : Fin 2 → ℝ) ![0, b] =
      dist a b ^ (2 : ℝ) := by
  have hupd_a : Function.update (![0, 0] : Fin 2 → ℝ) 1 a = ![0, a] := by ext j; fin_cases j <;> rfl
  have hupd_b : Function.update (![0, 0] : Fin 2 → ℝ) 1 b = ![0, b] := by ext j; fin_cases j <;> rfl
  have h := weightedAnisotropicDist_update hp (w := ![1, 1]) (α := ![1, 2]) (i := (1 : Fin 2))
    (by norm_num) hα_one_two (![0, 0] : Fin 2 → ℝ) a b
  rw [hupd_a, hupd_b] at h; simpa using h

/-- On $\mathrm{Fin}\,2 \to \mathbb{R}$ with $w = (1, 1)$ and $\alpha = (1, 2)$, the distance from
$(0, 0)$ to $(0, 1)$ equals $1$ for every $1 \le p \le \infty$. -/
theorem weightedAnisotropicDist_superlinear_xy {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 0] : Fin 2 → ℝ) ![0, 1] = 1 := by
  rw [superlinear_step_dist hp]; norm_num [_root_.Real.dist_eq]

/-- On $\mathrm{Fin}\,2 \to \mathbb{R}$ with $w = (1, 1)$ and $\alpha = (1, 2)$, the distance from
$(0, 1)$ to $(0, 2)$ equals $1$ for every $1 \le p \le \infty$. -/
theorem weightedAnisotropicDist_superlinear_yz {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 1] : Fin 2 → ℝ) ![0, 2] = 1 := by
  rw [superlinear_step_dist hp]; norm_num [_root_.Real.dist_eq]

/-- On $\mathrm{Fin}\,2 \to \mathbb{R}$ with $w = (1, 1)$ and $\alpha = (1, 2)$, the distance from
$(0, 0)$ to $(0, 2)$ equals $4$ for every $1 \le p \le \infty$. -/
theorem weightedAnisotropicDist_superlinear_xz {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 0] : Fin 2 → ℝ) ![0, 2] = 4 := by
  rw [superlinear_step_dist hp]; norm_num [_root_.Real.dist_eq]

/-- The product quasi-metric constant of $\alpha = (1, 2)$ on $\mathrm{Fin}\,2$ equals $2$. -/
theorem anisotropicQuasiConst_one_two :
    anisotropicQuasiConst (![1, 2] : Fin 2 → ℝ) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [anisotropicQuasiConst_def, max_le_iff]
    refine ⟨by norm_num, ciSup_le fun i ↦ ?_⟩; fin_cases i <;> norm_num
  · have h := two_rpow_le_anisotropicQuasiConst (![1, 2] : Fin 2 → ℝ) 1
    norm_num at h; exact h

/-- Strict failure of the ordinary ($K = 1$) triangle inequality at $\alpha = (1, 2)$ for every
$1 \le p \le \infty$. -/
theorem weightedAnisotropicDist_superlinear_strict_triangle_failure {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 0] : Fin 2 → ℝ) ![0, 1] +
      weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 1] : Fin 2 → ℝ) ![0, 2] <
      weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 0] : Fin 2 → ℝ) ![0, 2] := by
  rw [weightedAnisotropicDist_superlinear_xy hp, weightedAnisotropicDist_superlinear_yz hp,
    weightedAnisotropicDist_superlinear_xz hp]
  norm_num

/-- Exact attainment of the quasi-metric triangle inequality with constant
`anisotropicQuasiConst ![1, 2] = 2` on $(0, 0), (0, 1), (0, 2)$ for every $1 \le p \le \infty$. -/
theorem weightedAnisotropicDist_superlinear_quasi_attained {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 0] : Fin 2 → ℝ) ![0, 2] =
      anisotropicQuasiConst (![1, 2] : Fin 2 → ℝ) *
        (weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 0] : Fin 2 → ℝ) ![0, 1] +
          weightedAnisotropicDist p ![1, 1] ![1, 2] (![0, 1] : Fin 2 → ℝ) ![0, 2]) := by
  rw [weightedAnisotropicDist_superlinear_xy hp, weightedAnisotropicDist_superlinear_yz hp,
    weightedAnisotropicDist_superlinear_xz hp, anisotropicQuasiConst_one_two]
  norm_num

end SuperlinearWitness

end PaperLib.Metric
