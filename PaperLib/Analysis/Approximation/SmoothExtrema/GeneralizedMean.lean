module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized-Mean Smooth Extrema

This module develops regularized weighted geometric and power means on the nonnegative orthant of
$\mathbb{R}^{\iota}$ and the resulting $\mathcal{C}^1$-smooth approximations to the coordinatewise
minimum and maximum, denoted ${}^{\wedge} h_{p, w}^{\varepsilon}$
(`PaperLib.SmoothExtrema.smoothMin`) and ${}^{\vee} h_{p, w}^{\varepsilon}$
(`PaperLib.SmoothExtrema.smoothMax`).

For a finite nonempty index type $\iota$, regularization parameter $\varepsilon > 0$, exponent
$p \in \mathbb{N}$ with $p > 0$, and positive integer weights $w : \iota \to \mathbb{N}$, the
regularized geometric mean and regularized power mean are
$$M_{0, w}^{\varepsilon}(z)
  = \Bigl(\varepsilon^{\sum_i w_i} + \prod_i z_i^{w_i}\Bigr)^{1 / \sum_i w_i}, \qquad
M_{p, w}^{\varepsilon}(z)
  = \Bigl(\varepsilon^p + \frac{1}{\sum_i w_i} \sum_i w_i z_i^p\Bigr)^{1 / p},$$
and the smooth extrema are defined via the positive and negative parts
$|t|_+ = \max(t, 0)$ and $|t|_- = \min(t, 0)$ by
$${}^{\wedge} h_{p, w}^{\varepsilon}(y)
  = \sqrt{M_{0, w}^{\varepsilon}(|y|_+^2)} - \sqrt{M_{p, w}^{\varepsilon}(|y|_-^2)}, \qquad
{}^{\vee} h_{p, w}^{\varepsilon}(y) = -{}^{\wedge} h_{p, w}^{\varepsilon}(-y).$$

## Main definitions

* `PaperLib.SmoothExtrema.posPart`, `PaperLib.SmoothExtrema.negPart`: positive and signed negative
  parts of a real number.
* `PaperLib.SmoothExtrema.weightSum`, `PaperLib.SmoothExtrema.regGeomMean`,
  `PaperLib.SmoothExtrema.regPowerMean`, `PaperLib.SmoothExtrema.smoothMin`,
  `PaperLib.SmoothExtrema.smoothMax`: regularized weighted generalized means and smooth extrema.

## Main results

* `PaperLib.SmoothExtrema.hasDerivAt_posPart_sq`, `PaperLib.SmoothExtrema.hasDerivAt_negPart_sq`,
  `PaperLib.SmoothExtrema.contDiff_posPart_sq`, `PaperLib.SmoothExtrema.contDiff_negPart_sq`:
  $\mathcal{C}^1$ regularity of squared signed parts.
* `PaperLib.SmoothExtrema.contDiff_smoothMin`, `PaperLib.SmoothExtrema.contDiff_smoothMax`,
  `PaperLib.SmoothExtrema.not_differentiableAt_smoothMin_zero_fin2`: global $\mathcal{C}^1$
  smoothness for $\varepsilon > 0$ and failure of differentiability at $\varepsilon = 0$.
* `PaperLib.SmoothExtrema.smoothMin_lt_zero_iff`, `PaperLib.SmoothExtrema.smoothMin_pos_iff`,
  `PaperLib.SmoothExtrema.smoothMin_eq_zero_iff`, `PaperLib.SmoothExtrema.smoothMin_nonneg_iff`,
  and the dual equivalences for `PaperLib.SmoothExtrema.smoothMax`: exact sign preservation
  relative to coordinatewise minimum and maximum.
* `PaperLib.SmoothExtrema.tendsto_regPowerMean_atTop`,
  `PaperLib.SmoothExtrema.tendsto_smoothMin_atTop_general`,
  `PaperLib.SmoothExtrema.tendsto_smoothMin_atTop`,
  `PaperLib.SmoothExtrema.tendsto_smoothMax_atTop`: asymptotic limits as $p \to \infty$.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Springer Netherlands, 2003,
  DOI: `10.1007/978-94-017-0399-4`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: `10.1017/cbo9780511804441`.
* Yu. Nesterov, *Smooth minimization of non-smooth functions*, Mathematical Programming 103 (2004),
  no. 1, 127–152, DOI: `10.1007/s10107-004-0552-5`.
-/

public section

namespace PaperLib.SmoothExtrema

open Filter Topology

/-! ### Positive and negative parts and their squares -/

/-- The positive part $\max(t, 0)$ of a real number $t$. -/
def posPart (t : ℝ) : ℝ := max t 0

/-- The signed negative part $\min(t, 0)$ of a real number $t$. -/
def negPart (t : ℝ) : ℝ := min t 0

lemma posPart_def (t : ℝ) : posPart t = max t 0 := by rfl

lemma negPart_def (t : ℝ) : negPart t = min t 0 := by rfl

@[simp]
lemma posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_right t 0

@[simp]
lemma negPart_nonpos (t : ℝ) : negPart t ≤ 0 := min_le_right t 0

@[simp]
lemma posPart_neg (t : ℝ) : posPart (-t) = -negPart t := by
  rw [posPart_def, negPart_def, min_def, max_def]
  split_ifs <;> linarith

@[simp]
lemma negPart_neg (t : ℝ) : negPart (-t) = -posPart t := by
  rw [negPart_def, posPart_def, min_def, max_def]
  split_ifs <;> linarith

/-- The square of `posPart t` is nonnegative. -/
lemma posPart_sq_nonneg (t : ℝ) : 0 ≤ (posPart t) ^ 2 := sq_nonneg _

@[simp]
lemma negPart_sq_nonneg (t : ℝ) : 0 ≤ (negPart t) ^ 2 := sq_nonneg _

@[simp]
lemma posPart_eq_self {t : ℝ} (ht : 0 ≤ t) : posPart t = t := max_eq_left ht

@[simp]
lemma posPart_eq_zero {t : ℝ} (ht : t ≤ 0) : posPart t = 0 := max_eq_right ht

@[simp]
lemma negPart_eq_self {t : ℝ} (ht : t ≤ 0) : negPart t = t := min_eq_left ht

@[simp]
lemma negPart_eq_zero {t : ℝ} (ht : 0 ≤ t) : negPart t = 0 := min_eq_right ht

/-- Squaring `posPart (-t)` yields `(negPart t) ^ 2`. -/
lemma posPart_neg_sq (t : ℝ) : (posPart (-t)) ^ 2 = (negPart t) ^ 2 := by
  rw [posPart_neg, neg_sq]

/-- Squaring `negPart (-t)` yields `(posPart t) ^ 2`. -/
lemma negPart_neg_sq (t : ℝ) : (negPart (-t)) ^ 2 = (posPart t) ^ 2 := by
  rw [negPart_neg, neg_sq]

/-- The squared positive part $s \mapsto (\max(s, 0))^2$ is everywhere differentiable with
derivative $2 \max(t, 0)$. -/
theorem hasDerivAt_posPart_sq (t : ℝ) :
    HasDerivAt (fun s ↦ (posPart s) ^ 2) (2 * posPart t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_eq : (fun s ↦ (posPart s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [posPart_eq_zero hs.le, zero_pow two_ne_zero]
    rw [posPart_eq_zero ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_eq
  · rw [posPart_eq_zero le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun s : ℝ ↦ |s|) (fun s ↦ ?_) ?_
    · rw [zero_add, posPart_eq_zero le_rfl, zero_pow two_ne_zero, sub_zero, smul_eq_mul,
        norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hs : s ≤ 0
      · rw [posPart_eq_zero hs, zero_pow two_ne_zero, abs_zero, mul_zero]
        exact abs_nonneg s
      · push Not at hs
        rw [posPart_eq_self hs.le, abs_of_pos (sq_pos_of_pos hs), abs_of_pos hs, sq]
        field_simp
        exact le_rfl
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have h_eq : (fun s ↦ (posPart s) ^ 2) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [posPart_eq_self hs.le]
    rw [posPart_eq_self ht.le]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hsq.congr_of_eventuallyEq h_eq

/-- The squared signed negative part $s \mapsto (\min(s, 0))^2$ is everywhere differentiable with
derivative $2 \min(t, 0)$. -/
theorem hasDerivAt_negPart_sq (t : ℝ) :
    HasDerivAt (fun s ↦ (negPart s) ^ 2) (2 * negPart t) t := by
  have hcomp : HasDerivAt (fun s ↦ (posPart (-s)) ^ 2) ((2 * posPart (-t)) * (-1)) t :=
    (hasDerivAt_posPart_sq (-t)).comp t (hasDerivAt_id t).neg
  have hfun : (fun s ↦ (posPart (-s)) ^ 2) = fun s ↦ (negPart s) ^ 2 :=
    funext posPart_neg_sq
  rw [hfun, posPart_neg] at hcomp
  convert hcomp using 1
  ring

/-- The squared positive part $s \mapsto (\max(s, 0))^2$ is continuously differentiable
($\mathcal{C}^1$). -/
theorem contDiff_posPart_sq : ContDiff ℝ 1 (fun s ↦ (posPart s) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPart_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s ↦ (posPart s) ^ 2) = fun t ↦ 2 * posPart t :=
    funext fun t ↦ (hasDerivAt_posPart_sq t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_id.max continuous_const)

/-- The squared signed negative part $s \mapsto (\min(s, 0))^2$ is continuously differentiable
($\mathcal{C}^1$). -/
theorem contDiff_negPart_sq : ContDiff ℝ 1 (fun s ↦ (negPart s) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_negPart_sq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s ↦ (negPart s) ^ 2) = fun t ↦ 2 * negPart t :=
    funext fun t ↦ (hasDerivAt_negPart_sq t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_id.min continuous_const)

/-! ### Regularized generalized means and smooth extrema -/

section Means

variable {ι : Type*} [Fintype ι]

/-- The real sum $\sum_{i \in \iota} w_i$ of a weight vector $w : \iota \to \mathbb{N}$. -/
def weightSum (w : ι → ℕ) : ℝ := ∑ i : ι, (w i : ℝ)

lemma weightSum_def (w : ι → ℕ) : weightSum w = ∑ i : ι, (w i : ℝ) := by rfl

lemma weightSum_eq_natCast (w : ι → ℕ) : weightSum w = ((∑ i : ι, w i : ℕ) : ℝ) := by
  rw [weightSum_def, Nat.cast_sum]

lemma sum_weights_pos [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    0 < ∑ i : ι, w i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Finset.sum_pos (fun i _ ↦ hw i) ⟨i₀, Finset.mem_univ i₀⟩

/-- Positivity of `weightSum` for strictly positive integer weights on a nonempty finite index
type. -/
lemma weightSum_pos [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) : 0 < weightSum w := by
  rw [weightSum_eq_natCast]
  exact Nat.cast_pos.mpr (sum_weights_pos hw)

/-- The $\varepsilon$-regularized weighted geometric mean
$M_{0, w}^{\varepsilon}(z) = (\varepsilon^{\sum_i w_i} + \prod_i z_i^{w_i})^{1 / \sum_i w_i}$. -/
noncomputable def regGeomMean (ε : ℝ) (w : ι → ℕ) (z : ι → ℝ) : ℝ :=
  (ε ^ (∑ i : ι, w i) + ∏ i : ι, (z i) ^ (w i)) ^ ((weightSum w)⁻¹)

lemma regGeomMean_def (ε : ℝ) (w : ι → ℕ) (z : ι → ℝ) :
    regGeomMean ε w z =
      (ε ^ (∑ i : ι, w i) + ∏ i : ι, (z i) ^ (w i)) ^ ((weightSum w)⁻¹) := by rfl

/-- The $\varepsilon$-regularized weighted $p$-power mean
$M_{p, w}^{\varepsilon}(z) = (\varepsilon^p + (\sum_i w_i)^{-1} \sum_i w_i z_i^p)^{1 / p}$. -/
noncomputable def regPowerMean (ε : ℝ) (p : ℕ) (w : ι → ℕ) (z : ι → ℝ) : ℝ :=
  (ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p) ^ ((p : ℝ)⁻¹)

lemma regPowerMean_def (ε : ℝ) (p : ℕ) (w : ι → ℕ) (z : ι → ℝ) :
    regPowerMean ε p w z =
      (ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p) ^ ((p : ℝ)⁻¹) := by rfl

/-- The generalized-mean $\mathcal{C}^1$-smooth minimum approximation
${}^{\wedge} h_{p, w}^{\varepsilon}(y)
  = \sqrt{M_{0, w}^{\varepsilon}(|y|_+^2)} - \sqrt{M_{p, w}^{\varepsilon}(|y|_-^2)}$. -/
noncomputable def smoothMin (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) : ℝ :=
  Real.sqrt (regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2)) -
    Real.sqrt (regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2))

lemma smoothMin_def (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) :
    smoothMin ε p w y =
      Real.sqrt (regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2)) -
        Real.sqrt (regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2)) := by rfl

/-- The generalized-mean $\mathcal{C}^1$-smooth maximum approximation
${}^{\vee} h_{p, w}^{\varepsilon}(y) = -{}^{\wedge} h_{p, w}^{\varepsilon}(-y)$. -/
noncomputable def smoothMax (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) : ℝ :=
  -smoothMin ε p w (-y)

lemma smoothMax_eq_neg_smoothMin_neg (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) :
    smoothMax ε p w y = -smoothMin ε p w (-y) := by rfl

/-- Real-power expression for `smoothMin`. -/
lemma smoothMin_eq_rpow (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) :
    smoothMin ε p w y =
      (regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2)) ^ ((2 : ℝ)⁻¹) -
        (regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2)) ^ ((2 : ℝ)⁻¹) := by
  rw [smoothMin_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, one_div]

/-- Direct difference-of-square-roots representation of `smoothMax`. -/
lemma smoothMax_eq_sub (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) :
    smoothMax ε p w y =
      Real.sqrt (regPowerMean ε p w (fun i ↦ (posPart (y i)) ^ 2)) -
        Real.sqrt (regGeomMean ε w (fun i ↦ (negPart (y i)) ^ 2)) := by
  rw [smoothMax_eq_neg_smoothMin_neg, smoothMin_def]
  have h1 : (fun i ↦ (posPart ((-y) i)) ^ 2) = fun i ↦ (negPart (y i)) ^ 2 :=
    funext fun i ↦ posPart_neg_sq (y i)
  have h2 : (fun i ↦ (negPart ((-y) i)) ^ 2) = fun i ↦ (posPart (y i)) ^ 2 :=
    funext fun i ↦ negPart_neg_sq (y i)
  rw [h1, h2, neg_sub]

/-! ### Unregularized specializations, lower bounds, and smooth regularity -/

/-- At $\varepsilon = 0$, `regGeomMean` reduces to the weighted geometric mean. -/
lemma regGeomMean_zero [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) (z : ι → ℝ) :
    regGeomMean 0 w z = (∏ i : ι, (z i) ^ (w i)) ^ ((weightSum w)⁻¹) := by
  rw [regGeomMean_def, zero_pow (sum_weights_pos hw).ne', zero_add]

/-- At $\varepsilon = 0$, `regPowerMean` reduces to the weighted $p$-power mean. -/
lemma regPowerMean_zero {p : ℕ} (hp : 0 < p) (w : ι → ℕ) (z : ι → ℝ) :
    regPowerMean 0 p w z = ((weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p) ^ ((p : ℝ)⁻¹) := by
  rw [regPowerMean_def, zero_pow hp.ne', zero_add]

/-- At $\varepsilon = 0$ and $p = 1$, `regPowerMean` is the weighted arithmetic mean. -/
lemma regPowerMean_zero_one (w : ι → ℕ) (z : ι → ℝ) :
    regPowerMean 0 1 w z = (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * z i := by
  rw [regPowerMean_zero Nat.one_pos]
  simp

private lemma pow_rpow_inv_self {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    (a ^ n) ^ ((n : ℝ)⁻¹) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    Real.rpow_one]

/-- On the nonnegative orthant, `regGeomMean` is bounded below by $\varepsilon$. -/
theorem le_regGeomMean [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    ε ≤ regGeomMean ε w z := by
  have hW : 0 < ∑ i : ι, w i := sum_weights_pos hw
  have hprod : 0 ≤ ∏ i : ι, (z i) ^ (w i) :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz i) _
  have hle : ε ^ (∑ i : ι, w i) ≤ ε ^ (∑ i : ι, w i) + ∏ i : ι, (z i) ^ (w i) :=
    le_add_of_nonneg_right hprod
  calc
    ε = (ε ^ (∑ i : ι, w i)) ^ (((∑ i : ι, w i : ℕ) : ℝ)⁻¹) :=
      (pow_rpow_inv_self hε hW).symm
    _ ≤ (ε ^ (∑ i : ι, w i) + ∏ i : ι, (z i) ^ (w i)) ^ (((∑ i : ι, w i : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hε _) hle (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = regGeomMean ε w z := by rw [regGeomMean_def, weightSum_eq_natCast]

/-- Strict positivity of `regGeomMean` on the nonnegative orthant when $\varepsilon > 0$. -/
lemma regGeomMean_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    0 < regGeomMean ε w z :=
  hε.trans_le (le_regGeomMean hε.le hw hz)

/-- On the nonnegative orthant, `regPowerMean` is bounded below by $\varepsilon$. -/
theorem le_regPowerMean {ε : ℝ} (hε : 0 ≤ ε) {p : ℕ} (hp : 0 < p) (w : ι → ℕ)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    ε ≤ regPowerMean ε p w z := by
  have hW : 0 ≤ weightSum w := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (w i)
  have hsum : 0 ≤ (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p :=
    mul_nonneg (inv_nonneg.mpr hW)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hz i) _))
  have hle : ε ^ p ≤ ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p :=
    le_add_of_nonneg_right hsum
  calc
    ε = (ε ^ p) ^ ((p : ℝ)⁻¹) := (pow_rpow_inv_self hε hp).symm
    _ ≤ (ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hε _) hle (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = regPowerMean ε p w z := rfl

/-- Strict positivity of `regPowerMean` on the nonnegative orthant when $\varepsilon > 0$. -/
lemma regPowerMean_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p) (w : ι → ℕ)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    0 < regPowerMean ε p w z :=
  hε.trans_le (le_regPowerMean hε.le hp w hz)

/-- If some coordinate of $z$ vanishes, then `regGeomMean ε w z = ε`. -/
lemma regGeomMean_eq_of_exists_zero [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {z : ι → ℝ} (hz : ∃ i, z i = 0) :
    regGeomMean ε w z = ε := by
  obtain ⟨i₀, hi₀⟩ := hz
  have hprod : ∏ i : ι, (z i) ^ (w i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, zero_pow (hw i₀).ne'])
  rw [regGeomMean_def, hprod, add_zero, weightSum_eq_natCast]
  exact pow_rpow_inv_self hε (sum_weights_pos hw)

/-- If every coordinate of $z$ vanishes, then `regPowerMean ε p w z = ε`. -/
lemma regPowerMean_eq_of_eq_zero {ε : ℝ} (hε : 0 ≤ ε) {p : ℕ} (hp : 0 < p) (w : ι → ℕ)
    {z : ι → ℝ} (hz : ∀ i, z i = 0) :
    regPowerMean ε p w z = ε := by
  have hsum : ∑ i : ι, (w i : ℝ) * (z i) ^ p = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hz i, zero_pow hp.ne', mul_zero]
  rw [regPowerMean_def, hsum, mul_zero, add_zero]
  exact pow_rpow_inv_self hε hp

/-- At every point of the nonnegative orthant, `regGeomMean ε w` is $\mathcal{C}^\infty$. -/
theorem contDiffAt_regGeomMean {ε : ℝ} (hε : 0 < ε) (w : ι → ℕ)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regGeomMean ε w) z := by
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → ℝ ↦ ∏ i : ι, (x i) ^ (w i)) := by
    have hfun : (fun x : ι → ℝ ↦ ∏ i : ι, (x i) ^ (w i)) =
        ∏ i ∈ Finset.univ, fun x : ι → ℝ ↦ (x i) ^ (w i) := by
      funext x
      simp [Finset.prod_apply]
    rw [hfun]
    refine Finset.prod_induction (fun i (x : ι → ℝ) ↦ (x i) ^ (w i))
      (fun f : (ι → ℝ) → ℝ ↦ ContDiff ℝ (⊤ : ℕ∞) f)
      (fun _ _ hf hg ↦ hf.mul hg) contDiff_const fun i _ ↦ ?_
    exact (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).pow (w i)
  have hinner :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → ℝ ↦ ε ^ (∑ i : ι, w i) + ∏ i : ι, (x i) ^ (w i)) :=
    contDiff_const.add hprod
  have hpos : 0 < ε ^ (∑ i : ι, w i) + ∏ i : ι, (z i) ^ (w i) :=
    add_pos_of_pos_of_nonneg (pow_pos hε _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hz i) _)
  exact (hinner.contDiffAt).rpow_const_of_ne hpos.ne'

/-- On the nonnegative orthant, `regGeomMean ε w` is $\mathcal{C}^\infty$. -/
theorem contDiffOn_regGeomMean {ε : ℝ} (hε : 0 < ε) (w : ι → ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (regGeomMean ε w) {z | ∀ i, 0 ≤ z i} :=
  fun _ hz ↦ (contDiffAt_regGeomMean hε w hz).contDiffWithinAt

/-- At every point of the nonnegative orthant, `regPowerMean ε p w` is $\mathcal{C}^\infty$. -/
theorem contDiffAt_regPowerMean {ε : ℝ} (hε : 0 < ε) {p : ℕ} (w : ι → ℕ)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regPowerMean ε p w) z := by
  have hinner :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x : ι → ℝ ↦ ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (x i) ^ p) :=
    contDiff_const.add <| contDiff_const.mul <| ContDiff.sum fun i _ ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).pow p)
  have hW : 0 ≤ weightSum w := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (w i)
  have hpos : 0 < ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p :=
    add_pos_of_pos_of_nonneg (pow_pos hε _) <|
      mul_nonneg (inv_nonneg.mpr hW)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hz i) _))
  exact (hinner.contDiffAt).rpow_const_of_ne hpos.ne'

/-- On the nonnegative orthant, `regPowerMean ε p w` is $\mathcal{C}^\infty$. -/
theorem contDiffOn_regPowerMean {ε : ℝ} (hε : 0 < ε) (p : ℕ) (w : ι → ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (regPowerMean ε p w) {z | ∀ i, 0 ≤ z i} :=
  fun _ hz ↦ (contDiffAt_regPowerMean hε w hz).contDiffWithinAt

/-! ### Piecewise representations -/

/-- When all coordinates of $y$ are nonnegative, `smoothMin` reduces to the geometric-mean
branch. -/
theorem smoothMin_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) {p : ℕ} (hp : 0 < p) (w : ι → ℕ)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) :
    smoothMin ε p w y =
      Real.sqrt (regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2)) - Real.sqrt ε := by
  rw [smoothMin_def, regPowerMean_eq_of_eq_zero hε hp w
    (fun i ↦ by rw [negPart_eq_zero (hy i), zero_pow two_ne_zero])]

/-- When at least one coordinate of $y$ is nonpositive, `smoothMin` reduces to the power-mean
branch. -/
theorem smoothMin_of_exists_nonpos [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (p : ℕ)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) {y : ι → ℝ} (hy : ∃ i, y i ≤ 0) :
    smoothMin ε p w y =
      Real.sqrt ε - Real.sqrt (regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2)) := by
  obtain ⟨i₀, hi₀⟩ := hy
  rw [smoothMin_def, regGeomMean_eq_of_exists_zero hε hw
    ⟨i₀, by rw [posPart_eq_zero hi₀, zero_pow two_ne_zero]⟩]

/-- When all coordinates of $y$ are nonpositive, `smoothMax` reduces to the geometric-mean
branch. -/
theorem smoothMax_of_nonpos {ε : ℝ} (hε : 0 ≤ ε) {p : ℕ} (hp : 0 < p) (w : ι → ℕ)
    {y : ι → ℝ} (hy : ∀ i, y i ≤ 0) :
    smoothMax ε p w y =
      Real.sqrt ε - Real.sqrt (regGeomMean ε w (fun i ↦ (negPart (y i)) ^ 2)) := by
  rw [smoothMax_eq_sub, regPowerMean_eq_of_eq_zero hε hp w
    (fun i ↦ by rw [posPart_eq_zero (hy i), zero_pow two_ne_zero])]

/-- When at least one coordinate of $y$ is nonnegative, `smoothMax` reduces to the power-mean
branch. -/
theorem smoothMax_of_exists_nonneg [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (p : ℕ)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) {y : ι → ℝ} (hy : ∃ i, 0 ≤ y i) :
    smoothMax ε p w y =
      Real.sqrt (regPowerMean ε p w (fun i ↦ (posPart (y i)) ^ 2)) - Real.sqrt ε := by
  obtain ⟨i₀, hi₀⟩ := hy
  rw [smoothMax_eq_sub, regGeomMean_eq_of_exists_zero hε hw
    ⟨i₀, by rw [negPart_eq_zero hi₀, zero_pow two_ne_zero]⟩]

/-! ### Global $\mathcal{C}^1$ smoothness and $\varepsilon = 0$ sharpness -/

/-- For $\varepsilon > 0$, $p > 0$, and positive integer weights, `smoothMin ε p w` is globally
$\mathcal{C}^1$ on $\mathbb{R}^{\iota}$. -/
theorem contDiff_smoothMin [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    ContDiff ℝ 1 (smoothMin ε p w) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hposMap : ContDiff ℝ 1 (fun x : ι → ℝ ↦ fun i ↦ (posPart (x i)) ^ 2) :=
    contDiff_pi.mpr fun i ↦ contDiff_posPart_sq.comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  have hnegMap : ContDiff ℝ 1 (fun x : ι → ℝ ↦ fun i ↦ (negPart (x i)) ^ 2) :=
    contDiff_pi.mpr fun i ↦ contDiff_negPart_sq.comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  have hM0 : ContDiffAt ℝ 1 (fun x ↦ regGeomMean ε w (fun i ↦ (posPart (x i)) ^ 2)) y := by
    have hc := ((contDiffAt_regGeomMean hε w (fun i ↦ posPart_sq_nonneg (y i))).of_le
      (by simp)).comp y hposMap.contDiffAt
    exact hc
  have hMp : ContDiffAt ℝ 1 (fun x ↦ regPowerMean ε p w (fun i ↦ (negPart (x i)) ^ 2)) y := by
    have hc := ((contDiffAt_regPowerMean (p := p) hε w (fun i ↦ negPart_sq_nonneg (y i))).of_le
      (by simp)).comp y hnegMap.contDiffAt
    exact hc
  have hM0_pos : 0 < regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2) :=
    regGeomMean_pos hε hw fun i ↦ posPart_sq_nonneg (y i)
  have hMp_pos : 0 < regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2) :=
    regPowerMean_pos hε hp w fun i ↦ negPart_sq_nonneg (y i)
  have hsqrt0 :
      ContDiffAt ℝ 1 (fun x ↦ (regGeomMean ε w (fun i ↦ (posPart (x i)) ^ 2)) ^ ((2 : ℝ)⁻¹)) y :=
    hM0.rpow_const_of_ne hM0_pos.ne'
  have hsqrtp :
      ContDiffAt ℝ 1 (fun x ↦ (regPowerMean ε p w (fun i ↦ (negPart (x i)) ^ 2)) ^ ((2 : ℝ)⁻¹)) y :=
    hMp.rpow_const_of_ne hMp_pos.ne'
  have hfun : smoothMin ε p w =
      fun x ↦ (regGeomMean ε w (fun i ↦ (posPart (x i)) ^ 2)) ^ ((2 : ℝ)⁻¹) -
        (regPowerMean ε p w (fun i ↦ (negPart (x i)) ^ 2)) ^ ((2 : ℝ)⁻¹) :=
    funext (smoothMin_eq_rpow ε p w)
  rw [hfun]
  exact hsqrt0.sub hsqrtp

/-- For $\varepsilon > 0$, $p > 0$, and positive integer weights, `smoothMax ε p w` is globally
$\mathcal{C}^1$ on $\mathbb{R}^{\iota}$. -/
theorem contDiff_smoothMax [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    ContDiff ℝ 1 (smoothMax ε p w) := by
  have hfun : smoothMax ε p w = fun y ↦ -smoothMin ε p w (-y) :=
    funext (smoothMax_eq_neg_smoothMin_neg ε p w)
  rw [hfun]
  exact ((contDiff_smoothMin hε hp hw).comp contDiff_neg).neg

/-- Sharpness of the regularization assumption $\varepsilon > 0$: at $\varepsilon = 0$, $p = 1$,
and unit weights on $\mathrm{Fin}\, 2$, the ray $t \mapsto {}^{\wedge} h_{1, (1, 1)}^0(t, 1)$
equals $\sqrt{t}$ for $t \ge 0$ and fails to be differentiable at $t = 0$. -/
theorem not_differentiableAt_smoothMin_zero_fin2 :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ smoothMin 0 1 ![1, 1] ![t, 1]) 0 := by
  have hval : ∀ t : ℝ, 0 ≤ t → smoothMin 0 1 ![1, 1] ![t, 1] = Real.sqrt t := by
    intro t ht
    rw [smoothMin_of_nonneg le_rfl Nat.one_pos ![1, 1] (fun i ↦ by fin_cases i <;> simp [ht])]
    rw [Real.sqrt_zero, sub_zero,
      regGeomMean_zero (w := (![1, 1] : Fin 2 → ℕ)) (fun i ↦ by fin_cases i <;> simp)]
    have hW : weightSum (![1, 1] : Fin 2 → ℕ) = 2 := by
      rw [weightSum_def, Fin.sum_univ_two]
      norm_num
    rw [hW, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, posPart_eq_self ht,
      posPart_eq_self zero_le_one, pow_one, one_pow, mul_one]
    have h2 : ((t ^ 2) ^ ((2 : ℝ)⁻¹)) = t := by
      simpa using pow_rpow_inv_self ht (by norm_num : 0 < 2)
    rw [h2]
  intro hdiff
  have hderiv :
      Tendsto (fun t : ℝ ↦ (smoothMin 0 1 ![1, 1] ![t, 1] - smoothMin 0 1 ![1, 1] ![0, 1]) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun t : ℝ ↦ smoothMin 0 1 ![1, 1] ![t, 1]) 0)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ ne_of_gt ht
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub)
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [zero_add, smul_eq_mul, div_eq_inv_mul]
  have h_eq :
      (fun t : ℝ ↦ (smoothMin 0 1 ![1, 1] ![t, 1] - smoothMin 0 1 ![1, 1] ![0, 1]) / t) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (Real.sqrt t)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hval t ht.le, hval 0 le_rfl, Real.sqrt_zero, sub_zero]
    have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp
    exact Real.sq_sqrt ht.le
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Real.sqrt_pos.mpr ht
    exact tendsto_inv_nhdsGT_zero.comp hsqrt
  exact not_tendsto_atTop_of_tendsto_nhds (hderiv.congr' h_eq) hinv

/-- At $\varepsilon = 0$, $p = 1$, and unit weights on $\mathrm{Fin}\, 2$, the multivariate function
`smoothMin 0 1 ![1, 1]` fails to be Fréchet differentiable at `![0, 1]`. -/
theorem not_differentiableAt_smoothMin_zero_fin2_pi :
    ¬ DifferentiableAt ℝ (smoothMin 0 1 ![1, 1]) ![0, 1] := by
  intro hdiff
  have hpath : DifferentiableAt ℝ (fun t : ℝ ↦ (![t, 1] : Fin 2 → ℝ)) 0 := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · simp
    · simp
  have hcomp : DifferentiableAt ℝ (smoothMin 0 1 ![1, 1] ∘ fun t : ℝ ↦ (![t, 1] : Fin 2 → ℝ)) 0 :=
    hdiff.comp 0 hpath
  exact not_differentiableAt_smoothMin_zero_fin2 hcomp

/-! ### Exact sign preservation relative to coordinatewise extrema -/

/-- The regularized geometric mean of $|y|_+^2$ strictly exceeds $\varepsilon$ if and only if
every coordinate of $y$ is strictly positive. -/
theorem regGeomMean_posPart_sq_gt_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    ε < regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2) ↔ ∀ i, 0 < y i := by
  have hW : 0 < ∑ i : ι, w i := sum_weights_pos hw
  have hW_real : 0 < weightSum w := weightSum_pos hw
  have hbase_pos : 0 < ε ^ (∑ i : ι, w i) := pow_pos hε _
  have hprod_nn : 0 ≤ ∏ i : ι, ((posPart (y i)) ^ 2) ^ (w i) :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (posPart_sq_nonneg _) _
  have hstep1 :
      ε < regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2) ↔
        0 < ∏ i : ι, ((posPart (y i)) ^ 2) ^ (w i) := by
    rw [regGeomMean_def]
    constructor
    · intro hlt
      have hpow := Real.rpow_lt_rpow hε.le hlt hW_real
      rw [← Real.rpow_mul (add_nonneg hbase_pos.le hprod_nn), inv_mul_cancel₀ hW_real.ne',
        Real.rpow_one, weightSum_eq_natCast, Real.rpow_natCast] at hpow
      linarith
    · intro hpos
      have hlt : ε ^ (∑ i : ι, w i) <
          ε ^ (∑ i : ι, w i) + ∏ i : ι, ((posPart (y i)) ^ 2) ^ (w i) :=
        lt_add_of_pos_right _ hpos
      have hrpow := Real.rpow_lt_rpow hbase_pos.le hlt (inv_pos.mpr hW_real)
      rw [weightSum_eq_natCast]
      rw [weightSum_eq_natCast, pow_rpow_inv_self hε.le hW] at hrpow
      exact hrpow
  rw [hstep1]
  constructor
  · intro hprod i
    by_contra hi
    push Not at hi
    have hzero : ∏ j : ι, ((posPart (y j)) ^ 2) ^ (w j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) <| by
        rw [posPart_eq_zero hi, zero_pow two_ne_zero, zero_pow (hw i).ne']
    exact hprod.ne' hzero
  · intro hy
    refine Finset.prod_pos fun i _ ↦ pow_pos ?_ _
    rw [posPart_eq_self (hy i).le]
    exact sq_pos_of_pos (hy i)

/-- The regularized power mean of $|y|_-^2$ strictly exceeds $\varepsilon$ if and only if at least
one coordinate of $y$ is strictly negative. -/
theorem regPowerMean_negPart_sq_gt_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    ε < regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2) ↔ ∃ i, y i < 0 := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hW_pos : 0 < weightSum w := weightSum_pos hw
  have hbase_pos : 0 < ε ^ p := pow_pos hε _
  have hsum_nn : 0 ≤ (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * ((negPart (y i)) ^ 2) ^ p :=
    mul_nonneg (inv_nonneg.mpr hW_pos.le) <| Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (negPart_sq_nonneg _) _)
  have hstep1 :
      ε < regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2) ↔
        0 < ∑ i : ι, (w i : ℝ) * ((negPart (y i)) ^ 2) ^ p := by
    rw [regPowerMean_def]
    constructor
    · intro hlt
      have hpow := Real.rpow_lt_rpow hε.le hlt hp_real
      rw [← Real.rpow_mul (add_nonneg hbase_pos.le hsum_nn), inv_mul_cancel₀ hp_real.ne',
        Real.rpow_one, Real.rpow_natCast] at hpow
      have hmul : 0 < (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * ((negPart (y i)) ^ 2) ^ p := by
        linarith
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hW_pos)).mp hmul
    · intro hsum
      have hlt : ε ^ p <
          ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * ((negPart (y i)) ^ 2) ^ p :=
        lt_add_of_pos_right _ (mul_pos (inv_pos.mpr hW_pos) hsum)
      have hrpow := Real.rpow_lt_rpow hbase_pos.le hlt (inv_pos.mpr hp_real)
      rwa [pow_rpow_inv_self hε.le hp] at hrpow
  rw [hstep1]
  constructor
  · intro hsum
    by_contra hall
    push Not at hall
    have hzero : ∑ i : ι, (w i : ℝ) * ((negPart (y i)) ^ 2) ^ p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [negPart_eq_zero (hall i), zero_pow two_ne_zero, zero_pow hp.ne', mul_zero]
    exact hsum.ne' hzero
  · rintro ⟨i₀, hi₀⟩
    refine Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (negPart_sq_nonneg _) _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (Nat.cast_pos.mpr (hw i₀)) ?_⟩
    rw [negPart_eq_self hi₀.le]
    exact pow_pos (sq_pos_of_neg hi₀) _

/-- `smoothMin ε p w y < 0` if and only if the coordinatewise minimum of $y$ is negative. -/
theorem smoothMin_lt_zero_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    smoothMin ε p w y < 0 ↔ Finset.univ.inf' Finset.univ_nonempty y < 0 := by
  have hM0_ge : ε ≤ regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2) :=
    le_regGeomMean hε.le hw fun i ↦ posPart_sq_nonneg (y i)
  rw [smoothMin_def, sub_lt_zero, Real.sqrt_lt_sqrt_iff (hε.le.trans hM0_ge),
    Finset.inf'_lt_iff]
  simp only [Finset.mem_univ, true_and]
  rw [← regPowerMean_negPart_sq_gt_iff hε hp hw y]
  constructor
  · intro hlt
    exact hM0_ge.trans_lt hlt
  · intro hgt
    have hex : ∃ i, y i < 0 := (regPowerMean_negPart_sq_gt_iff hε hp hw y).mp hgt
    obtain ⟨i₀, hi₀⟩ := hex
    have hM0_eq : regGeomMean ε w (fun i ↦ (posPart (y i)) ^ 2) = ε :=
      regGeomMean_eq_of_exists_zero hε.le hw
        ⟨i₀, by rw [posPart_eq_zero hi₀.le, zero_pow two_ne_zero]⟩
    rwa [hM0_eq]

/-- `0 < smoothMin ε p w y` if and only if the coordinatewise minimum of $y$ is positive. -/
theorem smoothMin_pos_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    0 < smoothMin ε p w y ↔ 0 < Finset.univ.inf' Finset.univ_nonempty y := by
  have hMp_ge : ε ≤ regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2) :=
    le_regPowerMean hε.le hp w fun i ↦ negPart_sq_nonneg (y i)
  rw [smoothMin_def, sub_pos, Real.sqrt_lt_sqrt_iff (hε.le.trans hMp_ge),
    Finset.lt_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]
  rw [← regGeomMean_posPart_sq_gt_iff hε hw y]
  constructor
  · intro hlt
    exact hMp_ge.trans_lt hlt
  · intro hgt
    have hall : ∀ i, 0 < y i := (regGeomMean_posPart_sq_gt_iff hε hw y).mp hgt
    have hMp_eq : regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2) = ε :=
      regPowerMean_eq_of_eq_zero hε.le hp w
        (fun i ↦ by rw [negPart_eq_zero (hall i).le, zero_pow two_ne_zero])
    rwa [hMp_eq]

/-- `smoothMin ε p w y = 0` if and only if the coordinatewise minimum of $y$ is zero. -/
theorem smoothMin_eq_zero_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    smoothMin ε p w y = 0 ↔ Finset.univ.inf' Finset.univ_nonempty y = 0 := by
  have hlt := smoothMin_lt_zero_iff hε hp hw y
  have hgt := smoothMin_pos_iff hε hp hw y
  constructor
  · intro h0
    rcases lt_trichotomy (Finset.univ.inf' Finset.univ_nonempty y) 0 with h | h | h
    · exact absurd (hlt.mpr h) (by rw [h0]; exact lt_irrefl 0)
    · exact h
    · exact absurd (hgt.mpr h) (by rw [h0]; exact lt_irrefl 0)
  · intro h0
    rcases lt_trichotomy (smoothMin ε p w y) 0 with h | h | h
    · exact absurd (hlt.mp h) (by rw [h0]; exact lt_irrefl 0)
    · exact h
    · exact absurd (hgt.mp h) (by rw [h0]; exact lt_irrefl 0)

/-- `0 ≤ smoothMin ε p w y` if and only if the coordinatewise minimum of $y$ is nonnegative. -/
theorem smoothMin_nonneg_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    0 ≤ smoothMin ε p w y ↔ 0 ≤ Finset.univ.inf' Finset.univ_nonempty y := by
  rw [← not_lt, ← not_lt, smoothMin_lt_zero_iff hε hp hw y]

private lemma inf'_neg [Nonempty ι] (y : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (-y) = -Finset.univ.sup' Finset.univ_nonempty y := by
  apply le_antisymm
  · rw [Finset.inf'_le_iff]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
    exact ⟨i₀, Finset.mem_univ i₀, by simp [hi₀]⟩
  · rw [Finset.le_inf'_iff]
    intro i _
    exact neg_le_neg (Finset.le_sup' y (Finset.mem_univ i))

/-- `smoothMax ε p w y < 0` if and only if the coordinatewise maximum of $y$ is negative. -/
theorem smoothMax_lt_zero_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    smoothMax ε p w y < 0 ↔ Finset.univ.sup' Finset.univ_nonempty y < 0 := by
  rw [smoothMax_eq_neg_smoothMin_neg, neg_lt_zero, smoothMin_pos_iff hε hp hw (-y), inf'_neg,
    neg_pos]

/-- `0 < smoothMax ε p w y` if and only if the coordinatewise maximum of $y$ is positive. -/
theorem smoothMax_pos_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    0 < smoothMax ε p w y ↔ 0 < Finset.univ.sup' Finset.univ_nonempty y := by
  rw [smoothMax_eq_neg_smoothMin_neg, neg_pos, smoothMin_lt_zero_iff hε hp hw (-y), inf'_neg,
    neg_lt_zero]

/-- `smoothMax ε p w y = 0` if and only if the coordinatewise maximum of $y$ is zero. -/
theorem smoothMax_eq_zero_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    smoothMax ε p w y = 0 ↔ Finset.univ.sup' Finset.univ_nonempty y = 0 := by
  rw [smoothMax_eq_neg_smoothMin_neg, neg_eq_zero, smoothMin_eq_zero_iff hε hp hw (-y), inf'_neg,
    neg_eq_zero]

/-- `0 ≤ smoothMax ε p w y` if and only if the coordinatewise maximum of $y$ is nonnegative. -/
theorem smoothMax_nonneg_iff [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (y : ι → ℝ) :
    0 ≤ smoothMax ε p w y ↔ 0 ≤ Finset.univ.sup' Finset.univ_nonempty y := by
  rw [← not_lt, ← not_lt, smoothMax_lt_zero_iff hε hp hw y]

/-! ### Asymptotic limits as $p \to \infty$ -/

private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcomp : Tendsto ((fun x : ℝ ↦ c ^ x) ∘ fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp hinv
  simpa [Function.comp_def, Real.rpow_zero] using hcomp

/-- As $p \to \infty$, the regularized weighted $p$-power mean converges to
$\max(\varepsilon, \max_{i} z_i)$. -/
theorem tendsto_regPowerMean_atTop [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    Tendsto (fun p : ℕ ↦ regPowerMean ε p w z) atTop
      (𝓝 (max ε (Finset.univ.sup' Finset.univ_nonempty z))) := by
  set M := max ε (Finset.univ.sup' Finset.univ_nonempty z)
  have hM_pos : 0 < M := hε.trans_le (le_max_left _ _)
  have hW_pos : 0 < weightSum w := weightSum_pos hw
  have h_upper : ∀ᶠ p : ℕ in atTop, regPowerMean ε p w z ≤ (2 : ℝ) ^ ((p : ℝ)⁻¹) * M := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : 0 < p := hp
    have hεM : ε ^ p ≤ M ^ p := pow_le_pow_left₀ hε.le (le_max_left _ _) p
    have hsumM : ∑ i : ι, (w i : ℝ) * (z i) ^ p ≤ weightSum w * M ^ p := by
      rw [weightSum_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hzi : z i ≤ M := (Finset.le_sup' z (Finset.mem_univ i)).trans (le_max_right _ _)
      exact pow_le_pow_left₀ (hz i) hzi p
    have hinner :
        ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p ≤ 2 * M ^ p := by
      have h1 : (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p ≤ M ^ p := by
        calc
          (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p
              ≤ (weightSum w)⁻¹ * (weightSum w * M ^ p) :=
                mul_le_mul_of_nonneg_left hsumM (inv_nonneg.mpr hW_pos.le)
          _ = M ^ p := inv_mul_cancel_left₀ hW_pos.ne' _
      linarith
    have hinner_nn : 0 ≤ ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p :=
      add_nonneg (pow_nonneg hε.le _) <|
        mul_nonneg (inv_nonneg.mpr hW_pos.le) <|
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hz i) _)
    calc
      regPowerMean ε p w z
          = (ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p) ^ ((p : ℝ)⁻¹) := rfl
      _ ≤ (2 * M ^ p) ^ ((p : ℝ)⁻¹) :=
            Real.rpow_le_rpow hinner_nn hinner (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ = (2 : ℝ) ^ ((p : ℝ)⁻¹) * (M ^ p) ^ ((p : ℝ)⁻¹) :=
            Real.mul_rpow zero_le_two (pow_nonneg hM_pos.le _)
      _ = (2 : ℝ) ^ ((p : ℝ)⁻¹) * M := by rw [pow_rpow_inv_self hM_pos.le hp_pos]
  have htend_upper : Tendsto (fun p : ℕ ↦ (2 : ℝ) ^ ((p : ℝ)⁻¹) * M) atTop (𝓝 M) := by
    simpa [one_mul] using (tendsto_const_rpow_inv_nat zero_lt_two).mul_const M
  rcases le_total (Finset.univ.sup' Finset.univ_nonempty z) ε with hle | hle
  · have hM_eq : M = ε := max_eq_left hle
    have h_lower : ∀ᶠ p : ℕ in atTop, M ≤ regPowerMean ε p w z := by
      filter_upwards [eventually_ge_atTop 1] with p hp
      rw [hM_eq]
      exact le_regPowerMean hε.le hp w hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper h_lower h_upper
  · have hM_eq : M = Finset.univ.sup' Finset.univ_nonempty z := max_eq_right hle
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
    set c := (weightSum w)⁻¹ * (w i₀ : ℝ)
    have hc_pos : 0 < c := mul_pos (inv_pos.mpr hW_pos) (Nat.cast_pos.mpr (hw i₀))
    have h_lower : ∀ᶠ p : ℕ in atTop, c ^ ((p : ℝ)⁻¹) * M ≤ regPowerMean ε p w z := by
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hterm :
          (w i₀ : ℝ) * (z i₀) ^ p ≤ ∑ i : ι, (w i : ℝ) * (z i) ^ p :=
        Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hz i) _)) (Finset.mem_univ i₀)
      have hinner :
          c * M ^ p ≤ ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p := by
        have h1 : c * M ^ p ≤ (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p := by
          rw [hM_eq, hi₀, mul_assoc]
          exact mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hW_pos.le)
        linarith [pow_nonneg hε.le p]
      calc
        c ^ ((p : ℝ)⁻¹) * M
            = c ^ ((p : ℝ)⁻¹) * (M ^ p) ^ ((p : ℝ)⁻¹) := by
              rw [pow_rpow_inv_self hM_pos.le hp]
        _ = (c * M ^ p) ^ ((p : ℝ)⁻¹) :=
              (Real.mul_rpow hc_pos.le (pow_nonneg hM_pos.le _)).symm
        _ ≤ (ε ^ p + (weightSum w)⁻¹ * ∑ i : ι, (w i : ℝ) * (z i) ^ p) ^ ((p : ℝ)⁻¹) :=
              Real.rpow_le_rpow (mul_nonneg hc_pos.le (pow_nonneg hM_pos.le _)) hinner
                (inv_nonneg.mpr (Nat.cast_nonneg p))
        _ = regPowerMean ε p w z := rfl
    have htend_lower : Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹) * M) atTop (𝓝 M) := by
      simpa [one_mul] using (tendsto_const_rpow_inv_nat hc_pos).mul_const M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lower htend_upper h_lower h_upper

private lemma sup'_negPart_sq_of_inf'_neg [Nonempty ι] {y : ι → ℝ}
    (hy : Finset.univ.inf' Finset.univ_nonempty y < 0) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (negPart (y i)) ^ 2) =
      |Finset.univ.inf' Finset.univ_nonempty y| ^ 2 := by
  set m := Finset.univ.inf' Finset.univ_nonempty y
  have hm_sq : |m| ^ 2 = m ^ 2 := sq_abs m
  rw [hm_sq]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    by_cases h : y i ≤ 0
    · rw [negPart_eq_self h]
      have hmi : m ≤ y i := Finset.inf'_le y (Finset.mem_univ i)
      nlinarith
    · push Not at h
      rw [negPart_eq_zero h.le, zero_pow two_ne_zero]
      exact sq_nonneg m
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
    have hm_eq : m = y i₀ := hi₀
    have hi₀_neg : y i₀ ≤ 0 := by rw [← hm_eq]; exact hy.le
    calc
      m ^ 2 = (negPart (y i₀)) ^ 2 := by rw [negPart_eq_self hi₀_neg, hm_eq]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (negPart (y i)) ^ 2) :=
        Finset.le_sup' (fun i ↦ (negPart (y i)) ^ 2) (Finset.mem_univ i₀)

/-- General $p \to \infty$ limit of `smoothMin` whenever the coordinatewise minimum is negative. -/
theorem tendsto_smoothMin_atTop_general [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {y : ι → ℝ} (hy : Finset.univ.inf' Finset.univ_nonempty y < 0) :
    Tendsto (fun p : ℕ ↦ smoothMin ε p w y) atTop
      (𝓝 (Real.sqrt ε - max (Real.sqrt ε) |Finset.univ.inf' Finset.univ_nonempty y|)) := by
  have hex : ∃ i, y i ≤ 0 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
    exact ⟨i₀, hi₀ ▸ hy.le⟩
  have hfun : (fun p : ℕ ↦ smoothMin ε p w y) =
      fun p : ℕ ↦ Real.sqrt ε - Real.sqrt (regPowerMean ε p w (fun i ↦ (negPart (y i)) ^ 2)) :=
    funext fun p ↦ smoothMin_of_exists_nonpos hε.le p hw hex
  rw [hfun]
  have hpow := tendsto_regPowerMean_atTop hε hw (fun i ↦ negPart_sq_nonneg (y i))
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hpow
  have hlim :
      Real.sqrt (max ε (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (negPart (y i)) ^ 2))) =
        max (Real.sqrt ε) |Finset.univ.inf' Finset.univ_nonempty y| := by
    rw [sup'_negPart_sq_of_inf'_neg hy, Monotone.map_max (fun _ _ h ↦ Real.sqrt_le_sqrt h),
      Real.sqrt_sq (abs_nonneg _)]
  rw [hlim] at hsqrt
  exact tendsto_const_nhds.sub hsqrt

/-- When $\min_i y_i < 0$ and $\sqrt{\varepsilon} \le |\min_i y_i|$, `smoothMin ε p w y` converges
to $\min_i y_i + \sqrt{\varepsilon}$ as $p \to \infty$. -/
theorem tendsto_smoothMin_atTop [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {y : ι → ℝ} (hy : Finset.univ.inf' Finset.univ_nonempty y < 0)
    (hε_le : Real.sqrt ε ≤ |Finset.univ.inf' Finset.univ_nonempty y|) :
    Tendsto (fun p : ℕ ↦ smoothMin ε p w y) atTop
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty y + Real.sqrt ε)) := by
  have hgen := tendsto_smoothMin_atTop_general hε hw hy
  rw [max_eq_right hε_le, abs_of_neg hy, sub_neg_eq_add, add_comm] at hgen
  exact hgen

/-- General $p \to \infty$ limit of `smoothMax` whenever the coordinatewise maximum is positive. -/
theorem tendsto_smoothMax_atTop_general [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {y : ι → ℝ} (hy : 0 < Finset.univ.sup' Finset.univ_nonempty y) :
    Tendsto (fun p : ℕ ↦ smoothMax ε p w y) atTop
      (𝓝 (max (Real.sqrt ε) (Finset.univ.sup' Finset.univ_nonempty y) - Real.sqrt ε)) := by
  have hneg : Finset.univ.inf' Finset.univ_nonempty (-y) < 0 := by
    rw [inf'_neg]
    exact neg_lt_zero.mpr hy
  have hgen := (tendsto_smoothMin_atTop_general hε hw hneg).neg
  have hfun : (fun p : ℕ ↦ -smoothMin ε p w (-y)) = fun p : ℕ ↦ smoothMax ε p w y :=
    funext fun p ↦ (smoothMax_eq_neg_smoothMin_neg ε p w y).symm
  rw [hfun, inf'_neg, abs_neg, abs_of_pos hy, neg_sub] at hgen
  exact hgen

/-- When $\max_i y_i > 0$ and $\sqrt{\varepsilon} \le \max_i y_i$, `smoothMax ε p w y` converges
to $\max_i y_i - \sqrt{\varepsilon}$ as $p \to \infty$. -/
theorem tendsto_smoothMax_atTop [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {y : ι → ℝ} (hy : 0 < Finset.univ.sup' Finset.univ_nonempty y)
    (hε_le : Real.sqrt ε ≤ Finset.univ.sup' Finset.univ_nonempty y) :
    Tendsto (fun p : ℕ ↦ smoothMax ε p w y) atTop
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty y - Real.sqrt ε)) := by
  have hgen := tendsto_smoothMax_atTop_general hε hw hy
  rw [max_eq_right hε_le] at hgen
  exact hgen

end Means

end PaperLib.SmoothExtrema
