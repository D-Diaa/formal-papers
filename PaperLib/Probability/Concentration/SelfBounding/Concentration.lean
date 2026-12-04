module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Concentration.SelfBounding.Hierarchy
public import TauCeti.MeasureTheory.Integral.Entropy

import PaperLib.Probability.Concentration.EntropyMethod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Self-Bounding Concentration Inequalities via Lower-Anchor Modified Log-Sobolev Theory

This module develops the Boucheron–Lugosi–Massart entropy-method concentration theory for the
self-bounding function hierarchy (`PaperLib.Probability.Concentration.SelfBounding.Hierarchy`) on
finite product probability spaces `Measure.pi μ` and for arbitrary mutually independent families
`ProbabilityTheory.iIndepFun`:

1. **One-coordinate lower-anchor modified logarithmic Sobolev inequalities**:
   - `PaperLib.ProbabilityTheory.entropy_exp_le_integral_exp_mul_psi`: variational lower-anchor
     bound `μ.entropy (exp ∘ Z) ≤ ∫ y, exp (Z y) * (exp (-(Z y - v)) + (Z y - v) - 1) ∂μ`.
   - `PaperLib.ProbabilityTheory.entropy_exp_mul_le_sq_of_ae_ge`: quadratic upper-tail bound under
     `∀ᵐ y ∂μ, v ≤ Z y`.
   - `PaperLib.ProbabilityTheory.entropy_exp_neg_mul_le_of_ae_mem_Icc`: linear-increment lower-tail
     bound under `∀ᵐ y ∂μ, v ≤ Z y ∧ Z y ≤ v + 1`.
2. **Measurable essential-infimum replacement (`PaperLib.ProbabilityTheory.coordEssInf`)**:
   countable rational supremum replacement along each coordinate marginal `μ i`, establishing
   product-space measurability, domination of arbitrary (possibly non-measurable) lower
   witnesses `g i`, slice-wise almost-everywhere lower bounding, global `Measure.pi μ`-a.e.
   domination, and transfer of `IsNonnegDiffWeaklySelfBounding` and `IsABSelfBounding` without
   losing the sharp factor `2`.
3. **Upper-tail sub-gamma concentration**:
   - `PaperLib.ProbabilityTheory.entropy_exp_mul_le_of_isNonnegDiffWeaklySelfBounding`: product
     entropy differential inequality
     `(Measure.pi μ).entropy (exp (lam * f)) ≤ (lam ^ 2 / 2) * ∫ exp (lam * f) * (a * f + b)`.
   - `PaperLib.ProbabilityTheory.hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding`:
     exact `(a * ∫ f + b, a / 2)` sub-gamma MGF bound (for all `a ≥ 0`, `b ≥ 0`, including
     `a = 0`).
   - `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding`,
     `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding`, and
     `PaperLib.ProbabilityTheory.iIndepFun` pushforward corollaries.
4. **Lower-tail sub-Gaussian concentration**:
   - `PaperLib.ProbabilityTheory.mgf_neg_sub_integral_le_of_isABSelfBounding`,
     `PaperLib.ProbabilityTheory.hasSubGammaMGF_neg_sub_integral_of_isABSelfBounding`: sub-Gaussian
     lower-tail MGF bound with variance proxy `max a 1 * ∫ f + b`.
   - `PaperLib.ProbabilityTheory.measureReal_sub_integral_le_neg_le_of_isABSelfBounding`,
     `PaperLib.ProbabilityTheory.measureReal_sub_integral_le_neg_le_of_isABSelfBounding_zero`, and
     `PaperLib.ProbabilityTheory.iIndepFun` specializations.

## Main definitions

* `PaperLib.ProbabilityTheory.coordEssInf`

## Main results

All declarations below live in `namespace PaperLib.ProbabilityTheory`:

* `entropy_exp_le_integral_exp_mul_psi`, `entropy_exp_mul_le_sq_of_ae_ge`,
  `entropy_exp_neg_mul_le_of_ae_mem_Icc`
* `coordEssInf_def`, `coordEssInf_mem_Icc`, `measurable_coordEssInf`,
  `le_coordEssInf_of_dropCoord_le`, `ae_coordEssInf_slice_le`, `ae_coordEssInf_update_le`,
  `ae_coordEssInf_le_self`, `exists_measurable_approx_of_isNonnegDiffWeaklySelfBounding`,
  `exists_measurable_approx_of_isABSelfBounding`
* `entropy_exp_mul_le_of_isNonnegDiffWeaklySelfBounding`,
  `hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding`,
  `measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding`,
  `measureReal_sub_integral_ge_eq_zero_of_isNonnegDiffWeaklySelfBounding`,
  `measureReal_sub_integral_gt_quantile_le_of_isNonnegDiffWeaklySelfBounding`,
  `hasSubGammaMGF_sub_integral_of_isWeaklySelfBounding`,
  `measureReal_sub_integral_ge_le_of_isWeaklySelfBounding`,
  `iIndepFun.hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding`,
  `iIndepFun.measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding`,
  `iIndepFun.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding`,
  `iIndepFun.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding_zero`
* `mgf_neg_sub_integral_le_of_isABSelfBounding_of_one_le`,
  `mgf_neg_sub_integral_le_of_isABSelfBounding`,
  `hasSubGammaMGF_neg_sub_integral_of_isABSelfBounding`,
  `measureReal_sub_integral_le_neg_le_of_isABSelfBounding_of_one_le`,
  `measureReal_sub_integral_le_neg_le_of_isABSelfBounding`,
  `measureReal_sub_integral_le_neg_le_of_isABSelfBounding_zero`,
  `measureReal_sub_integral_le_neg_eq_zero_of_isABSelfBounding`,
  `iIndepFun.measureReal_sub_integral_le_neg_le_of_isABSelfBounding`,
  `iIndepFun.measureReal_sub_integral_le_neg_le_of_isABSelfBounding_zero`

## References

* S. Boucheron, G. Lugosi, and P. Massart, *A sharp concentration inequality with applications*,
  Random Structures and Algorithms 16 (2000), 277–292,
  DOI: 10.1002/(SICI)1098-2418(200005)16:3<277::AID-RSA4>3.0.CO;2-1.
* S. Boucheron, G. Lugosi, and P. Massart, *On concentration of self-bounding functions*,
  Electronic Journal of Probability 14 (2009), 1884–1899,
  DOI: 10.1214/EJP.v14-690.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013,
  DOI: 10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. One-Coordinate Lower-Anchor Modified Log-Sobolev Inequalities -/

section ModifiedLSI

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} {M : ℝ} (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M) :
    Integrable Z μ :=
  Integrable.of_bound hZ.aestronglyMeasurable M (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact hM y)

private lemma integrable_exp_mul_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} {M c : ℝ} (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M) :
    Integrable (fun y ↦ Real.exp (c * Z y)) μ :=
  integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hZ.aemeasurable
    (ae_of_all _ fun y ↦ abs_le.mp (hM y))

private lemma integrable_exp_mul_Z_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} {M c : ℝ} (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M) :
    Integrable (fun y ↦ Real.exp (c * Z y) * Z y) μ := by
  refine Integrable.of_bound ((hZ.const_mul c).exp.mul hZ).aestronglyMeasurable
    (Real.exp (|c| * M) * M) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg c))))
    (hM y) (abs_nonneg _) (Real.exp_nonneg _)

private lemma integrable_exp_mul_log_exp_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} {M c : ℝ}
    (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M) :
    Integrable (fun y ↦ Real.exp (c * Z y) * Real.log (Real.exp (c * Z y))) μ := by
  simp_rw [Real.log_exp, show ∀ y, Real.exp (c * Z y) * (c * Z y) =
    c * (Real.exp (c * Z y) * Z y) from fun y ↦ by ring]
  exact (integrable_exp_mul_Z_bounded hZ hM).const_mul c

private lemma integrable_exp_mul_psi_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} {M c v : ℝ} (hZ : Measurable Z)
    (hM : ∀ y, |Z y| ≤ M) :
    Integrable (fun y ↦ Real.exp (c * Z y) *
      (Real.exp (-(c * Z y - c * v)) + (c * Z y - c * v) - 1)) μ := by
  have hsplit : (fun y ↦ Real.exp (c * Z y) *
      (Real.exp (-(c * Z y - c * v)) + (c * Z y - c * v) - 1)) =
      fun y ↦ Real.exp (c * v) + c * (Real.exp (c * Z y) * Z y) -
        (c * v + 1) * Real.exp (c * Z y) := by
    funext y
    have hmul : Real.exp (c * Z y) * Real.exp (-(c * Z y - c * v)) = Real.exp (c * v) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (c * Z y) * (Real.exp (-(c * Z y - c * v)) + (c * Z y - c * v) - 1)
        = Real.exp (c * Z y) * Real.exp (-(c * Z y - c * v)) +
            c * (Real.exp (c * Z y) * Z y) - (c * v + 1) * Real.exp (c * Z y) := by ring
      _ = Real.exp (c * v) + c * (Real.exp (c * Z y) * Z y) -
            (c * v + 1) * Real.exp (c * Z y) := by rw [hmul]
  rw [hsplit]
  exact ((integrable_const _).add ((integrable_exp_mul_Z_bounded hZ hM).const_mul c)).sub
    ((integrable_exp_mul_bounded hZ hM).const_mul (c * v + 1))

private lemma exp_neg_add_sub_one_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) + u - 1 ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (Real.exp (-x) + x - 1)
  have hd : ∀ x : ℝ, HasDerivAt g (x + Real.exp (-x) - 1) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_id x).pow 2).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) + t - 1) (-Real.exp (-x) + 1) x := by
      simpa using ((hasDerivAt_id x).neg.exp.add (hasDerivAt_id x)).sub_const 1
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.add_one_le_exp (-x)])
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  dsimp only [g] at h0; norm_num at h0; linarith

/-- **One-coordinate lower-anchor variational entropy inequality**: for any probability measure `μ`,
bounded measurable `Z : α → ℝ`, and anchor `v : ℝ`,
`μ.entropy (fun y ↦ Real.exp (Z y)) ≤
  ∫ y, Real.exp (Z y) * (Real.exp (-(Z y - v)) + (Z y - v) - 1) ∂μ`. -/
theorem entropy_exp_le_integral_exp_mul_psi {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} {M : ℝ}
    (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M) (v : ℝ) :
    μ.entropy (fun y ↦ Real.exp (Z y)) ≤
      ∫ y, Real.exp (Z y) * (Real.exp (-(Z y - v)) + (Z y - v) - 1) ∂μ := by
  have hE_int : Integrable (fun y ↦ Real.exp (Z y)) μ := by
    simpa only [one_mul] using integrable_exp_mul_bounded (c := 1) hZ hM
  have hEZ_int : Integrable (fun y ↦ Real.exp (Z y) * Z y) μ := by
    simpa only [one_mul] using integrable_exp_mul_Z_bounded (c := 1) hZ hM
  set E : ℝ := ∫ y, Real.exp (Z y) ∂μ
  have hE_pos : 0 < E := integral_exp_pos hE_int
  have hsplit : (fun y ↦ Real.exp (Z y) * (Real.exp (-(Z y - v)) + (Z y - v) - 1)) =
      fun y ↦ (Real.exp v + Real.exp (Z y) * Z y) - (v + 1) * Real.exp (Z y) := by
    funext y
    have hmul : Real.exp (Z y) * Real.exp (-(Z y - v)) = Real.exp v := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (Z y) * (Real.exp (-(Z y - v)) + (Z y - v) - 1)
        = Real.exp (Z y) * Real.exp (-(Z y - v)) + Real.exp (Z y) * Z y -
            (v + 1) * Real.exp (Z y) := by ring
      _ = (Real.exp v + Real.exp (Z y) * Z y) - (v + 1) * Real.exp (Z y) := by rw [hmul]
  have h1 := integral_sub ((integrable_const (Real.exp v)).add hEZ_int)
    (hE_int.const_mul (v + 1))
  have h2 := integral_add (integrable_const (Real.exp v)) hEZ_int
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  have hrhs_eq : ∫ y, Real.exp (Z y) * (Real.exp (-(Z y - v)) + (Z y - v) - 1) ∂μ =
      Real.exp v + (∫ y, Real.exp (Z y) * Z y ∂μ) - (v + 1) * E := by
    rw [hsplit, h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul]
  have hent_eq : μ.entropy (fun y ↦ Real.exp (Z y)) =
      (∫ y, Real.exp (Z y) * Z y ∂μ) - E * Real.log E := by
    rw [Measure.entropy_def]; simp_rw [Real.log_exp]; rfl
  have hgap : 0 ≤ E * (Real.exp (v - Real.log E) - (v - Real.log E) - 1) :=
    mul_nonneg hE_pos.le (by linarith [Real.add_one_le_exp (v - Real.log E)])
  have hdiff : E * (Real.exp (v - Real.log E) - (v - Real.log E) - 1) =
      (Real.exp v + (∫ y, Real.exp (Z y) * Z y ∂μ) - (v + 1) * E) -
        ((∫ y, Real.exp (Z y) * Z y ∂μ) - E * Real.log E) := by
    rw [Real.exp_sub, Real.exp_log hE_pos, mul_sub, mul_sub, mul_div_cancel₀ _ hE_pos.ne']; ring
  rw [hrhs_eq, hent_eq]; linarith

/-- **One-coordinate lower-anchor quadratic modified LSI (upper tail)**: for any probability
measure `μ`, bounded measurable `Z : α → ℝ` satisfying `v ≤ Z y` `μ`-almost everywhere, and
`0 ≤ lam`,
`μ.entropy (exp (lam * Z)) ≤ (lam ^ 2 / 2) * ∫ y, exp (lam * Z y) * (Z y - v) ^ 2 ∂μ`. -/
theorem entropy_exp_mul_le_sq_of_ae_ge {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} {M v lam : ℝ}
    (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M) (hv : ∀ᵐ y ∂μ, v ≤ Z y) (hlam : 0 ≤ lam) :
    μ.entropy (fun y ↦ Real.exp (lam * Z y)) ≤
      (lam ^ 2 / 2) * ∫ y, Real.exp (lam * Z y) * (Z y - v) ^ 2 ∂μ := by
  have hlZ : Measurable (fun y ↦ lam * Z y) := hZ.const_mul lam
  have hlM : ∀ y, |lam * Z y| ≤ lam * M := fun y ↦ by
    rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (hM y) hlam
  have hbase := entropy_exp_le_integral_exp_mul_psi (μ := μ) hlZ hlM (lam * v)
  have hrhs_int : Integrable (fun y ↦ Real.exp (lam * Z y) * (Z y - v) ^ 2) μ := by
    refine Integrable.of_bound ((hlZ.exp).mul ((hZ.sub_const v).pow_const 2)).aestronglyMeasurable
      (Real.exp (lam * M) * (M + |v|) ^ 2) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    have hsq : (Z y - v) ^ 2 ≤ (M + |v|) ^ 2 := by
      rw [← sq_abs (Z y - v)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (Z y) v).trans (add_le_add (hM y) le_rfl)) 2
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hlM y))) hsq
      (sq_nonneg _) (Real.exp_nonneg _)
  have hmono : ∫ y, Real.exp (lam * Z y) *
        (Real.exp (-(lam * Z y - lam * v)) + (lam * Z y - lam * v) - 1) ∂μ ≤
      ∫ y, (lam ^ 2 / 2) * (Real.exp (lam * Z y) * (Z y - v) ^ 2) ∂μ := by
    refine integral_mono_ae (integrable_exp_mul_psi_bounded hZ hM)
      (hrhs_int.const_mul (lam ^ 2 / 2)) ?_
    filter_upwards [hv] with y hy
    have hpt := exp_neg_add_sub_one_le_sq_div_two (mul_nonneg hlam (sub_nonneg.mpr hy))
    rw [show lam * Z y - lam * v = lam * (Z y - v) by ring]
    calc Real.exp (lam * Z y) * (Real.exp (-(lam * (Z y - v))) + lam * (Z y - v) - 1)
        ≤ Real.exp (lam * Z y) * ((lam * (Z y - v)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg _)
      _ = (lam ^ 2 / 2) * (Real.exp (lam * Z y) * (Z y - v) ^ 2) := by ring
  rw [integral_const_mul] at hmono
  exact hbase.trans hmono

/-- **One-coordinate lower-anchor linear-increment modified LSI (lower tail)**: for any
probability measure `μ`, bounded measurable `Z : α → ℝ` satisfying `v ≤ Z y ≤ v + 1`
`μ`-almost everywhere, and `0 ≤ lam`,
`μ.entropy (exp (-lam * Z)) ≤ (Real.exp lam - lam - 1) * ∫ y, exp (-lam * Z y) * (Z y - v) ∂μ`.
-/
theorem entropy_exp_neg_mul_le_of_ae_mem_Icc {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} {M v lam : ℝ}
    (hZ : Measurable Z) (hM : ∀ y, |Z y| ≤ M)
    (hv : ∀ᵐ y ∂μ, v ≤ Z y ∧ Z y ≤ v + 1) (hlam : 0 ≤ lam) :
    μ.entropy (fun y ↦ Real.exp (-lam * Z y)) ≤
      (Real.exp lam - lam - 1) * ∫ y, Real.exp (-lam * Z y) * (Z y - v) ∂μ := by
  have hlZ : Measurable (fun y ↦ -lam * Z y) := hZ.const_mul (-lam)
  have hlM : ∀ y, |-lam * Z y| ≤ lam * M := fun y ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (hM y) hlam
  have hbase := entropy_exp_le_integral_exp_mul_psi (μ := μ) hlZ hlM (-lam * v)
  have hrhs_int : Integrable (fun y ↦ Real.exp (-lam * Z y) * (Z y - v)) μ := by
    refine Integrable.of_bound ((hlZ.exp).mul (hZ.sub_const v)).aestronglyMeasurable
      (Real.exp (lam * M) * (M + |v|)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hlM y)))
      ((abs_sub (Z y) v).trans (add_le_add (hM y) le_rfl)) (abs_nonneg _) (Real.exp_nonneg _)
  have hmono : ∫ y, Real.exp (-lam * Z y) *
        (Real.exp (-(-lam * Z y - -lam * v)) + (-lam * Z y - -lam * v) - 1) ∂μ ≤
      ∫ y, (Real.exp lam - lam - 1) * (Real.exp (-lam * Z y) * (Z y - v)) ∂μ := by
    refine integral_mono_ae (integrable_exp_mul_psi_bounded hZ hM)
      (hrhs_int.const_mul (Real.exp lam - lam - 1)) ?_
    filter_upwards [hv] with y hy
    set d : ℝ := Z y - v
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ lam)
      (by dsimp only [d]; linarith [hy.2] : 0 ≤ 1 - d) (sub_nonneg.mpr hy.1 : 0 ≤ d)
      (by ring : (1 - d) + d = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    rw [mul_comm] at hconv
    have hpsi : Real.exp (lam * d) - lam * d - 1 ≤ (Real.exp lam - lam - 1) * d := by
      dsimp only [d] at hconv; linarith
    rw [show -(-lam * Z y - -lam * v) = lam * d by dsimp only [d]; ring,
      show -lam * Z y - -lam * v = -(lam * d) by dsimp only [d]; ring]
    calc Real.exp (-lam * Z y) * (Real.exp (lam * d) + -(lam * d) - 1)
        = Real.exp (-lam * Z y) * (Real.exp (lam * d) - lam * d - 1) := by ring
      _ ≤ Real.exp (-lam * Z y) * ((Real.exp lam - lam - 1) * d) :=
          mul_le_mul_of_nonneg_left hpsi (Real.exp_nonneg _)
      _ = (Real.exp lam - lam - 1) * (Real.exp (-lam * Z y) * (Z y - v)) := by
          dsimp only [d]; ring
  rw [integral_const_mul] at hmono
  exact hbase.trans hmono

end ModifiedLSI

/-! ### 2. Measurable Essential-Infimum Replacement -/

section EssInfReplacement

private lemma measurable_piSplitAt_symm {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (i : ι) :
    Measurable (fun p : α × ({j : ι // j ≠ i} → α) ↦
      (Equiv.piSplitAt i (fun _ ↦ α)).symm p) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    have heq : (fun p : α × ({k : ι // k ≠ j} → α) ↦
        (Equiv.piSplitAt j (fun _ ↦ α)).symm p j) = fun p ↦ p.1 :=
      funext fun p ↦ by simp [Equiv.piSplitAt_symm_apply]
    rw [heq]; exact measurable_fst
  · have heq : (fun p : α × ({k : ι // k ≠ i} → α) ↦
        (Equiv.piSplitAt i (fun _ ↦ α)).symm p j) = fun p ↦ p.2 ⟨j, hj⟩ :=
      funext fun p ↦ by simp [Equiv.piSplitAt_symm_apply, hj]
    rw [heq]; exact (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ≠ i})).comp measurable_snd

private lemma piSplitAt_symm_dropCoord {ι α : Type*} [DecidableEq ι] (i : ι) (x : ι → α)
    (y : α) :
    (Equiv.piSplitAt i (fun _ ↦ α)).symm (y, dropCoord i x) = Function.update x i y := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, hj, dropCoord_apply]

private lemma dropCoord_piSplitAt_symm {ι α : Type*} [DecidableEq ι] (i : ι) (y : α)
    (u : {j : ι // j ≠ i} → α) :
    dropCoord i ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) = u := by
  funext j; simp [dropCoord_apply, Equiv.piSplitAt_symm_apply, j.2]

private lemma measurable_dropCoord {ι α : Type*} [MeasurableSpace α] (i : ι) :
    Measurable (dropCoord (α := α) i) := by
  rw [measurable_pi_iff]; intro j; simpa only [dropCoord_apply] using measurable_pi_apply j.1

/-- Measurable essential-infimum replacement along coordinate `i` under marginal measure `ν`:
given `f : (ι → α) → ℝ` bounded by `M` and `q₀ := min ⌊-M⌋ ⌊M + 1⌋`,
`coordEssInf ν f M i u` is the supremum of rationals `q ∈ ℚ ∩ [q₀, M + 1]` such that
`ν {y | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q} = 0`. -/
@[expose] noncomputable def coordEssInf {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) (f : (ι → α) → ℝ) (M : ℝ) (i : ι)
    (u : {j : ι // j ≠ i} → α) : ℝ :=
  ⨆ q : {q : ℚ // ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1},
    if ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1} = 0
    then (q.1 : ℝ) else ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.coordEssInf`. -/
lemma coordEssInf_def {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) (f : (ι → α) → ℝ) (M : ℝ) (i : ι)
    (u : {j : ι // j ≠ i} → α) :
    coordEssInf ν f M i u =
      ⨆ q : {q : ℚ // ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1},
        if ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1} = 0
        then (q.1 : ℝ) else ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) :=
  rfl

private lemma coordEssInf_q0_le_neg (M : ℝ) : ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ -M :=
  (show ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ (⌊-M⌋ : ℝ) by
    exact_mod_cast min_le_left ⌊-M⌋ ⌊M + 1⌋).trans (Int.floor_le (-M))

private lemma coordEssInf_q0_le_add_one (M : ℝ) :
    ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ M + 1 :=
  (show ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ (⌊M + 1⌋ : ℝ) by
    exact_mod_cast min_le_right ⌊-M⌋ ⌊M + 1⌋).trans (Int.floor_le (M + 1))

private lemma coordEssInf_nonempty (M : ℝ) :
    Nonempty {q : ℚ // ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1} :=
  ⟨⟨((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℚ), by simp,
    by simpa only [Rat.cast_intCast] using coordEssInf_q0_le_add_one M⟩⟩

private lemma coordEssInf_bddAbove {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) (f : (ι → α) → ℝ) (M : ℝ) (i : ι) (u : {j : ι // j ≠ i} → α) :
    BddAbove (Set.range fun q : {q : ℚ // ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1} ↦
      if ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1} = 0
      then (q.1 : ℝ) else ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ)) := by
  refine ⟨M + 1, ?_⟩
  rintro _ ⟨q, rfl⟩
  dsimp only
  split_ifs
  · exact q.2.2
  · exact coordEssInf_q0_le_add_one M

/-- `coordEssInf ν f M i u` always takes values in `[min ⌊-M⌋ ⌊M + 1⌋, M + 1]`. -/
theorem coordEssInf_mem_Icc {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) (f : (ι → α) → ℝ) (M : ℝ) (i : ι) (u : {j : ι // j ≠ i} → α) :
    ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ coordEssInf ν f M i u ∧
      coordEssInf ν f M i u ≤ M + 1 := by
  let q₀ : ℤ := min ⌊-M⌋ ⌊M + 1⌋
  let qBase : {q : ℚ // (q₀ : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1} :=
    ⟨(q₀ : ℚ), by simp, by simpa only [Rat.cast_intCast] using coordEssInf_q0_le_add_one M⟩
  have hbdd := coordEssInf_bddAbove ν f M i u
  have : Nonempty {q : ℚ // (q₀ : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1} := coordEssInf_nonempty M
  rw [coordEssInf_def]
  refine ⟨le_trans ?_ (le_ciSup hbdd qBase), ciSup_le fun q ↦ ?_⟩
  · split_ifs
    · exact qBase.2.1
    · exact le_rfl
  · split_ifs
    · exact q.2.2
    · exact coordEssInf_q0_le_add_one M

/-- For any measurable `f : (ι → α) → ℝ` and any `SFinite` measure `ν`, the essential-infimum
replacement `coordEssInf ν f M i` is measurable on `{j : ι // j ≠ i} → α`. -/
theorem measurable_coordEssInf {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] {f : (ι → α) → ℝ} (hf : Measurable f) (M : ℝ) (i : ι) :
    Measurable (coordEssInf ν f M i) := by
  change Measurable fun u ↦
    ⨆ q : {q : ℚ // ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1},
      if ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1} = 0
      then (q.1 : ℝ) else ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ)
  refine Measurable.iSup fun q ↦ ?_
  let S : Set (α × ({j : ι // j ≠ i} → α)) :=
    {p | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm p) < (q.1 : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_lt (hf.comp (measurable_piSplitAt_symm i)) measurable_const
  have hmeas_nu : Measurable fun u : {j : ι // j ≠ i} → α ↦
      ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1} := by
    simpa only [S, Set.preimage, Set.mem_ofPred_eq] using
      measurable_measure_prodMk_right (μ := ν) hS
  exact Measurable.ite (hmeas_nu (measurableSet_singleton 0)) measurable_const measurable_const

/-- Any (possibly non-measurable) lower approximation `g` satisfying `g (dropCoord i x) ≤ f x`
everywhere is pointwise dominated by `coordEssInf ν f M i`. -/
theorem le_coordEssInf_of_dropCoord_le {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : (ι → α) → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (i : ι) {g : ({j : ι // j ≠ i} → α) → ℝ} (hg : ∀ x, g (dropCoord i x) ≤ f x)
    (u : {j : ι // j ≠ i} → α) :
    g u ≤ coordEssInf ν f M i u := by
  let q₀ : ℤ := min ⌊-M⌋ ⌊M + 1⌋
  have hgu_le_M : g u ≤ M := by
    have h1 := hg ((Equiv.piSplitAt i (fun _ ↦ α)).symm
      ((nonempty_of_isProbabilityMeasure ν).some, u))
    rw [dropCoord_piSplitAt_symm] at h1
    exact h1.trans ((le_abs_self _).trans (hM _))
  by_contra hlt
  push Not at hlt
  have hq0_le : (q₀ : ℝ) ≤ coordEssInf ν f M i u := (coordEssInf_mem_Icc ν f M i u).1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (hq0_le.trans_lt hlt) hlt)
  have hq_lo : (q₀ : ℝ) ≤ (q : ℝ) := ((le_max_left _ _).trans_lt hq1).le
  have hq_hi : (q : ℝ) ≤ M + 1 := hq2.le.trans (hgu_le_M.trans (by linarith))
  have hnull : ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q} = 0 := by
    have hempty :
        {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < (q : ℝ)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h1 := hg ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u))
      rw [dropCoord_piSplitAt_symm] at h1
      exact hq2.le.trans h1
    rw [hempty, measure_empty]
  have hle_sup : (q : ℝ) ≤ coordEssInf ν f M i u := by
    rw [coordEssInf_def]
    simpa [hnull] using le_ciSup (coordEssInf_bddAbove ν f M i u) ⟨q, hq_lo, hq_hi⟩
  linarith [le_max_right (q₀ : ℝ) (coordEssInf ν f M i u)]

/-- For every fixed `u : {j : ι // j ≠ i} → α`, `coordEssInf ν f M i u ≤ f (y ⊕ᵢ u)` holds
`ν`-almost everywhere in `y`. -/
theorem ae_coordEssInf_slice_le {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) {f : (ι → α) → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (i : ι)
    (u : {j : ι // j ≠ i} → α) :
    ∀ᵐ y ∂ν, coordEssInf ν f M i u ≤ f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) := by
  let Q := {q : ℚ // ((min ⌊-M⌋ ⌊M + 1⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ M + 1}
  let N : Q → Set α := fun q ↦
    if ν {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1} = 0
    then {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1}
    else ∅
  have hN_null : ∀ q : Q, ν (N q) = 0 := fun q ↦ by
    dsimp only [N]; split_ifs with hq; exacts [hq, measure_empty]
  have hae : ∀ᵐ y ∂ν, ∀ q : Q, y ∉ N q :=
    ae_all_iff.mpr fun q ↦ ae_iff.mpr (by simpa using hN_null q)
  filter_upwards [hae] with y hy
  have : Nonempty Q := coordEssInf_nonempty M
  rw [coordEssInf_def]
  refine ciSup_le fun q ↦ ?_
  split_ifs with hq
  · have hnot : ¬ f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) < q.1 := by
      have h1 := hy q; simpa [N, hq] using h1
    exact not_lt.mp hnot
  · exact (coordEssInf_q0_le_neg M).trans ((neg_le_neg (hM _)).trans (neg_abs_le _))

/-- Coordinate-update version of `ae_coordEssInf_slice_le`: for every configuration `x : ι → α`,
`coordEssInf ν f M i (dropCoord i x) ≤ f (Function.update x i y)` holds `ν`-almost everywhere in
`y`. -/
theorem ae_coordEssInf_update_le {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) {f : (ι → α) → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (i : ι) (x : ι → α) :
    ∀ᵐ y ∂ν, coordEssInf ν f M i (dropCoord i x) ≤ f (Function.update x i y) := by
  filter_upwards [ae_coordEssInf_slice_le ν hM i (dropCoord i x)] with y hy
  rwa [← piSplitAt_symm_dropCoord i x y]

/-- On a finite product of probability spaces `Measure.pi μ`,
`coordEssInf (μ i) f M i (dropCoord i x) ≤ f x` holds `Measure.pi μ`-almost everywhere. -/
theorem ae_coordEssInf_le_self {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ j, IsProbabilityMeasure (μ j)] {f : (ι → α) → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (i : ι) :
    ∀ᵐ x ∂Measure.pi μ, coordEssInf (μ i) f M i (dropCoord i x) ≤ f x := by
  let E : Set (ι → α) := {x | f x < coordEssInf (μ i) f M i (dropCoord i x)}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt hf ((measurable_coordEssInf (μ i) hf M i).comp (measurable_dropCoord i))
  let E' : Set (α × ({j : ι // j ≠ i} → α)) :=
    (Equiv.piSplitAt i (fun _ ↦ α)).symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := (measurable_piSplitAt_symm i) hE_meas
  have hE_pre : E = (Equiv.piSplitAt i (fun _ ↦ α)) ⁻¹' E' := by ext x; simp [E']
  have hnull : (Measure.pi μ) E = 0 := by
    rw [hE_pre, (TauCeti.measurePreserving_piSplitAt μ i).measure_preimage
      hE'_meas.nullMeasurableSet, Measure.prod_apply_symm hE'_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u ↦ ?_)
    have hslice : ((fun y : α ↦ (y, u)) ⁻¹' E') =
        {y : α | f ((Equiv.piSplitAt i (fun _ ↦ α)).symm (y, u)) <
          coordEssInf (μ i) f M i u} := by
      ext y; simp only [E', Set.mem_preimage, Set.mem_ofPred_eq, E, dropCoord_piSplitAt_symm]
    change (μ i) ((fun y : α ↦ (y, u)) ⁻¹' E') = 0
    rw [hslice]
    simpa only [not_le] using ae_iff.mp (ae_coordEssInf_slice_le (μ i) hM i u)
  exact ae_iff.mpr (by simpa [E] using hnull)

/-- Under `IsNonnegDiffWeaklySelfBounding`, `coordEssInf` provides a family of measurable
coordinate-dropping approximations inheriting the nonnegative-difference weakly self-bounding
inequalities `Measure.pi μ`-almost everywhere and the slice lower bound `μ i`-a.e. for every
configuration `x`. -/
theorem exists_measurable_approx_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a b : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) :
    ∃ gTilde : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
      (∀ i, Measurable (gTilde i)) ∧
      (∀ x i, ∀ᵐ y ∂μ i, gTilde i (dropCoord i x) ≤ f (Function.update x i y)) ∧
      (∀ᵐ x ∂Measure.pi μ,
        (∀ i, 0 ≤ f x - gTilde i (dropCoord i x)) ∧
        ∑ i : ι, (f x - gTilde i (dropCoord i x)) ^ 2 ≤ a * f x + b) := by
  rw [isNonnegDiffWeaklySelfBounding_iff] at hsb
  rcases hsb with ⟨_, _, g, hg_nonneg, hg_sum⟩
  let gTilde : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ := fun i ↦ coordEssInf (μ i) f M i
  refine ⟨gTilde, fun i ↦ measurable_coordEssInf (μ i) hf M i,
    fun x i ↦ ae_coordEssInf_update_le (μ i) hM i x, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_coordEssInf_le_self μ hf hM i] with x hx
  refine ⟨fun i ↦ sub_nonneg.mpr (hx i), (Finset.sum_le_sum fun i _ ↦ ?_).trans (hg_sum x)⟩
  have hdom := le_coordEssInf_of_dropCoord_le (μ i) hM i
    (fun x' ↦ sub_nonneg.mp (hg_nonneg x' i)) (dropCoord i x)
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hx i)) (by linarith) 2

/-- Under `IsABSelfBounding`, `coordEssInf` provides a family of measurable coordinate-dropping
approximations satisfying `0 ≤ f (update x i y) - gTilde i (dropCoord i x) ≤ 1` `μ i`-a.e. for
every `x`, and `0 ≤ f x - gTilde i (dropCoord i x) ≤ 1` and
`∑ i, (f x - gTilde i (dropCoord i x)) ≤ a * f x + b` `Measure.pi μ`-almost everywhere. -/
theorem exists_measurable_approx_of_isABSelfBounding
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a b : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsABSelfBounding f a b) :
    ∃ gTilde : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ,
      (∀ i, Measurable (gTilde i)) ∧
      (∀ x i, ∀ᵐ y ∂μ i,
        0 ≤ f (Function.update x i y) - gTilde i (dropCoord i x) ∧
        f (Function.update x i y) - gTilde i (dropCoord i x) ≤ 1) ∧
      (∀ᵐ x ∂Measure.pi μ,
        (∀ i, 0 ≤ f x - gTilde i (dropCoord i x) ∧ f x - gTilde i (dropCoord i x) ≤ 1) ∧
        ∑ i : ι, (f x - gTilde i (dropCoord i x)) ≤ a * f x + b) := by
  rw [isABSelfBounding_iff] at hsb
  rcases hsb with ⟨_, _, g, hg_bdd, hg_sum⟩
  let gTilde : ∀ i : ι, ({j : ι // j ≠ i} → α) → ℝ := fun i ↦ coordEssInf (μ i) f M i
  have hdom : ∀ i u, g i u ≤ gTilde i u := fun i u ↦
    le_coordEssInf_of_dropCoord_le (μ i) hM i (fun x' ↦ sub_nonneg.mp (hg_bdd x' i).1) u
  refine ⟨gTilde, fun i ↦ measurable_coordEssInf (μ i) hf M i, fun x i ↦ ?_, ?_⟩
  · filter_upwards [ae_coordEssInf_update_le (μ i) hM i x] with y hy
    have hup : f (Function.update x i y) - g i (dropCoord i x) ≤ 1 := by
      simpa only [dropCoord_update_self] using (hg_bdd (Function.update x i y) i).2
    exact ⟨sub_nonneg.mpr hy, by linarith [hdom i (dropCoord i x)]⟩
  · filter_upwards [ae_all_iff.mpr fun i ↦ ae_coordEssInf_le_self μ hf hM i] with x hx
    refine ⟨fun i ↦ ⟨sub_nonneg.mpr (hx i),
      by linarith [hdom i (dropCoord i x), (hg_bdd x i).2]⟩,
      (Finset.sum_le_sum fun i _ ↦ by linarith [hdom i (dropCoord i x)]).trans (hg_sum x)⟩

end EssInfReplacement

/-! ### 3. Upper-Tail Sub-Gamma Concentration -/

section UpperTail

private lemma bounded_of_isWeaklySelfBounding {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b : ℝ} (hsb : IsWeaklySelfBounding f a b) :
    ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  let x₀ : ι → α := fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some
  exact ⟨(∑ _ : ι, (1 : ℝ)) + |f x₀|, fun x ↦ hsb.hasBoundedDifferences.abs_le_sum_add_abs x₀ x⟩

private lemma mul_integral_add_nonneg_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {P : Measure (ι → α)} [IsProbabilityMeasure P]
    {f : (ι → α) → ℝ} {M a b : ℝ} (hf : AEMeasurable f P) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) :
    0 ≤ a * (∫ y, f y ∂P) + b := by
  have hf_int : Integrable f P :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hM x)
  have hmono : ∫ _, (0 : ℝ) ∂P ≤ ∫ x, (a * f x + b) ∂P :=
    integral_mono (integrable_zero _ _ P) ((hf_int.const_mul a).add (integrable_const b))
      (fun x ↦ hsb.zero_le_mul_add x)
  rw [integral_zero, integral_add (hf_int.const_mul a) (integrable_const b),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  exact hmono

private lemma iIndepFun_map_pi_eq {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P) :
    P.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ P.map (X i)) ∧
      (∀ i, IsProbabilityMeasure (P.map (X i))) :=
  ⟨(iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp h_indep, fun i ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX_meas i) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

private lemma iIndepFun_integral_and_measureReal {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} (hf : Measurable f) {S : Set (ι → α)} (hS : MeasurableSet S) :
    (∫ ω, f (fun i ↦ X i ω) ∂P = ∫ y, f y ∂Measure.pi (fun i ↦ P.map (X i))) ∧
      P.real ((fun ω i ↦ X i ω) ⁻¹' S) = (Measure.pi (fun i ↦ P.map (X i))).real S := by
  have hΦ_meas : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX_meas
  have hΦ_map := (iIndepFun_map_pi_eq h_indep hX_meas).1
  refine ⟨by rw [← hΦ_map, integral_map hΦ_meas hf.aestronglyMeasurable], ?_⟩
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ_meas hS, hΦ_map, ← measureReal_def]

private lemma hasSubGammaMGF_sub_integral_zero_of_entropy_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {M b : ℝ} (hZ : Measurable Z) (hM : ∀ ω, |Z ω| ≤ M) (hb : 0 ≤ b)
    (hent : ∀ lam : ℝ, 0 < lam →
      P.entropy (fun ω ↦ Real.exp (lam * Z ω)) ≤
        (lam ^ 2 / 2) * b * ∫ ω, Real.exp (lam * Z ω) ∂P) :
    HasSubGammaMGF (fun ω ↦ Z ω - ∫ y, Z y ∂P) (Real.toNNReal b) 0 P := by
  set μZ : ℝ := ∫ y, Z y ∂P
  have hE_int : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P := fun _ ↦
    integrable_exp_mul_bounded hZ hM
  have hexp_shift : ∀ t : ℝ, (fun ω ↦ Real.exp (t * (Z ω - μZ))) =
      fun ω ↦ Real.exp (-(t * μZ)) * Real.exp (t * Z ω) := fun t ↦
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  refine hasSubGammaMGF_iff.mpr
    ⟨fun t _ _ ↦ by rw [hexp_shift]; exact (hE_int t).const_mul _, fun t ht _ ↦ ?_⟩
  rw [Real.coe_toNNReal b hb, NNReal.coe_zero, zero_mul, sub_zero, mul_one]
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [mgf]
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (s * Z ω) ∂P
  let F : ℝ → ℝ := fun s ↦ Real.log (φ s)
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ integral_exp_pos (hE_int s)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F ((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s) s :=
    fun s ↦ (hasDerivAt_mgf (by simp [integrableExpSet, hE_int])).log (hφ_pos s).ne'
  let g : ℝ → ℝ := fun s ↦ F s / s - (b / 2) * s
  have hg_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt g (((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s * s - F s * 1) / s ^ 2 -
        b / 2) s := fun s (hs : 0 < s) ↦
    ((hF_deriv s).div (hasDerivAt_id s) hs.ne').sub
      (by simpa using (hasDerivAt_id s).const_mul (b / 2))
  have hg_anti : AntitoneOn g (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 < s := interior_subset hs
        rw [(hg_deriv s hs0).deriv]
        have hent_s := hent s hs0
        rw [Measure.entropy_def] at hent_s
        simp_rw [show ∀ ω, Real.exp (s * Z ω) * Real.log (Real.exp (s * Z ω)) =
          s * (Z ω * Real.exp (s * Z ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
          integral_const_mul] at hent_s
        set I : ℝ := ∫ ω, Z ω * Real.exp (s * Z ω) ∂P
        rw [show (I / φ s * s - F s * 1) / s ^ 2 - b / 2 =
            (s * I - φ s * F s - (s ^ 2 / 2) * b * φ s) / (s ^ 2 * φ s) by
          field_simp [hs0.ne', (hφ_pos s).ne']]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_nonneg (sq_nonneg _) (hφ_pos s).le))
  have hdiv_tend : Tendsto (fun s ↦ F s / s) (𝓝[>] 0) (𝓝 μZ) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa [φ, μZ] using hF_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt hs)).congr
      fun s ↦ by simp [slope_def_field, F, φ]
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 μZ) := by
    have hbs : Tendsto (fun s : ℝ ↦ (b / 2) * s) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).trans_eq (by simp)
    simpa using hdiv_tend.sub hbs
  have hgt_le : g t ≤ μZ := ge_of_tendsto hg_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun s hs ↦ hg_anti hs.1 ht_pos hs.2.le
  have hFt_le : F t - t * μZ ≤ b * t ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgt_le ht_pos.le
    rw [show t * g t = F t - (b * t ^ 2 / 2) by dsimp only [g]; field_simp [ht_pos.ne']] at hmul
    linarith
  rw [mgf, hexp_shift, integral_const_mul,
    show Real.exp (-(t * μZ)) * φ t = Real.exp (F t - t * μZ) by
      rw [Real.exp_sub, Real.exp_log (hφ_pos t), Real.exp_neg, div_eq_inv_mul]]
  exact Real.exp_le_exp.mpr hFt_le

private lemma entropy_pi_le_of_slice_update {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (ι → α) → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g (Measure.pi μ))
    (hglog_int : Integrable (fun x ↦ g x * Real.log (g x)) (Measure.pi μ))
    {H : ι → (ι → α) → ℝ} (hH_int : ∀ i, Integrable (H i) (Measure.pi μ)) {c : ℝ}
    (hslice : ∀ i x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ≤
      c * ∫ y, H i (Function.update x i y) ∂(μ i)) :
    (Measure.pi μ).entropy g ≤ c * ∫ x, ∑ i, H i x ∂(Measure.pi μ) := by
  set P := Measure.pi μ
  have hstep : ∀ i, ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂P ≤
      c * ∫ x, H i x ∂P := fun i ↦ by
    have hlhs := Measure.integrable_entropy_update_pi μ hg_nn hg_int hglog_int i
    have hrhs := ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      (hH_int i)).integral_prod_left.const_mul c
    calc ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂P
        ≤ ∫ x, c * ∫ y, H i (Function.update x i y) ∂(μ i) ∂P :=
          integral_mono hlhs hrhs (hslice i)
      _ = c * ∫ x, H i x ∂P := by
          rw [integral_const_mul, TauCeti.integral_integral_update_pi μ i (hH_int i)]
  calc P.entropy g
      ≤ ∑ i, ∫ x, (μ i).entropy (fun y ↦ g (Function.update x i y)) ∂P :=
        Measure.entropy_pi_le μ hg_nn hg_int hglog_int
    _ ≤ ∑ i, c * ∫ x, H i x ∂P := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = c * ∫ x, ∑ i, H i x ∂P := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ ↦ hH_int i]

/-- **Self-bounding entropy differential inequality**: for any bounded measurable observable `f` on
a finite product of probability spaces `Measure.pi μ` satisfying
`IsNonnegDiffWeaklySelfBounding f a b` and any `0 ≤ lam`,
`(Measure.pi μ).entropy (exp (lam * f)) ≤ (lam ^ 2 / 2) * ∫ x, exp (lam * f x) * (a * f x + b)`.
-/
theorem entropy_exp_mul_le_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a b lam : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) (hlam : 0 ≤ lam) :
    (Measure.pi μ).entropy (fun x ↦ Real.exp (lam * f x)) ≤
      (lam ^ 2 / 2) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂(Measure.pi μ) := by
  classical
  set P : Measure (ι → α) := Measure.pi μ
  have ha0 : 0 ≤ a := (isNonnegDiffWeaklySelfBounding_iff.mp hsb).1
  obtain ⟨gTilde, hg_meas, hg_slice, hg_ae⟩ :=
    exists_measurable_approx_of_isNonnegDiffWeaklySelfBounding μ hf hM hsb
  have hE_meas : Measurable (fun x ↦ Real.exp (lam * f x)) := (hf.const_mul lam).exp
  have hE_int : Integrable (fun x ↦ Real.exp (lam * f x)) P := integrable_exp_mul_bounded hf hM
  have hElog_int : Integrable
      (fun x ↦ Real.exp (lam * f x) * Real.log (Real.exp (lam * f x))) P :=
    integrable_exp_mul_log_exp_bounded hf hM
  let H : ι → (ι → α) → ℝ := fun i x ↦
    Real.exp (lam * f x) * (f x - gTilde i (dropCoord i x)) ^ 2
  have hH_int : ∀ i : ι, Integrable (H i) P := fun i ↦ by
    have hHm : Measurable (H i) :=
      hE_meas.mul ((hf.sub ((hg_meas i).comp (measurable_dropCoord i))).pow_const 2)
    refine Integrable.of_bound hHm.aestronglyMeasurable
      (Real.exp (lam * M) * (a * M + b)) ?_
    filter_upwards [hg_ae] with x ⟨_, hsum⟩
    have hsq_le : (f x - gTilde i (dropCoord i x)) ^ 2 ≤ a * f x + b :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f x - gTilde j (dropCoord j x)))
        (Finset.mem_univ i)).trans hsum
    have haf_le : a * f x + b ≤ a * M + b := by
      linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) ha0]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hlam))
      (hsq_le.trans haf_le) (sq_nonneg _) (Real.exp_nonneg _)
  have hpi := entropy_pi_le_of_slice_update μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int
    hH_int fun i x ↦ by
      simpa only [H, dropCoord_update_self] using entropy_exp_mul_le_sq_of_ae_ge (μ := μ i)
        (Z := fun y ↦ f (Function.update x i y)) (M := M) (v := gTilde i (dropCoord i x))
        (hf.comp (measurable_update x)) (fun y ↦ hM _) (hg_slice x i) hlam
  have hrhs_int : Integrable (fun x ↦ Real.exp (lam * f x) * (a * f x + b)) P := by
    refine Integrable.of_bound
      (hE_meas.mul ((hf.const_mul a).add measurable_const)).aestronglyMeasurable
      (Real.exp (lam * M) * (a * M + b)) (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ a * f x + b := hsb.zero_le_mul_add x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnn)]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hlam))
      (by linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) ha0])
      hnn (Real.exp_nonneg _)
  refine hpi.trans (mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_finsetSum _ fun i _ ↦ hH_int i) hrhs_int ?_) (by positivity))
  filter_upwards [hg_ae] with x ⟨_, hsum⟩
  simp only [H, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)

/-- **Sub-gamma MGF bound for weakly self-bounding functions**: if `f : (ι → α) → ℝ` is bounded
and measurable on `Measure.pi μ` and satisfies `IsNonnegDiffWeaklySelfBounding f a b`, then
`f - ∫ f` satisfies `HasSubGammaMGF` with variance factor `Real.toNNReal (a * ∫ f + b)` and scale
parameter `Real.toNNReal (a / 2)`. -/
theorem hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a b : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) :
    HasSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
      (Real.toNNReal (a * (∫ y, f y ∂Measure.pi μ) + b))
      (Real.toNNReal (a / 2)) (Measure.pi μ) := by
  set P : Measure (ι → α) := Measure.pi μ
  set m : ℝ := ∫ y, f y ∂P
  have ha0 : 0 ≤ a := (isNonnegDiffWeaklySelfBounding_iff.mp hsb).1
  have hb0 : 0 ≤ b := (isNonnegDiffWeaklySelfBounding_iff.mp hsb).2.1
  have ham_nn : 0 ≤ a * m + b :=
    mul_integral_add_nonneg_of_isNonnegDiffWeaklySelfBounding hf.aemeasurable hM hsb
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_add, zero_div, Real.toNNReal_zero]
    refine hasSubGammaMGF_sub_integral_zero_of_entropy_exp_le hf hM hb0 fun lam hlam ↦ ?_
    refine (entropy_exp_mul_le_of_isNonnegDiffWeaklySelfBounding μ hf hM hsb hlam.le).trans_eq ?_
    simp only [zero_mul, zero_add, integral_mul_const]; ring
  · have ha2 : 0 < a / 2 := by linarith
    have hent : ∀ lam : ℝ, 0 < lam → lam < 1 / (a / 2) →
        P.entropy (fun x ↦ Real.exp (lam * f x)) ≤
          lam ^ 2 * ∫ x, Real.exp (lam * f x) * ((a / 2) * f x + b / 2) ∂P := by
      intro lam hlam _
      refine (entropy_exp_mul_le_of_isNonnegDiffWeaklySelfBounding μ hf hM hsb hlam.le).trans_eq ?_
      rw [show (fun x ↦ Real.exp (lam * f x) * (a * f x + b)) =
          fun x ↦ 2 * (Real.exp (lam * f x) * ((a / 2) * f x + b / 2)) from
        funext fun x ↦ by ring, integral_const_mul]
      ring
    have hsg := hasSubGammaMGF_sub_integral_of_entropy_exp_le hf hM ha2 (by linarith) hent
    have hv_eq : (⟨2 * ((a / 2) * m + b / 2), by linarith⟩ : ℝ≥0) =
        Real.toNNReal (a * m + b) := by
      apply NNReal.eq
      change 2 * ((a / 2) * m + b / 2) = (Real.toNNReal (a * m + b) : ℝ)
      rw [Real.coe_toNNReal _ ham_nn]; ring
    have hc_eq : (⟨a / 2, ha2.le⟩ : ℝ≥0) = Real.toNNReal (a / 2) := by
      apply NNReal.eq
      change a / 2 = (Real.toNNReal (a / 2) : ℝ)
      rw [Real.coe_toNNReal _ ha2.le]
    rwa [hv_eq, hc_eq] at hsg

/-- **Upper-tail sub-gamma Bernstein inequality on `Measure.pi`**: for any bounded measurable
`f : (ι → α) → ℝ` satisfying `IsNonnegDiffWeaklySelfBounding f a b` and any `t ≥ 0`,
`(Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
  Real.exp (-t ^ 2 / (2 * (a * ∫ y, f y ∂Measure.pi μ + b) + a * t))`. -/
theorem measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a b t : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b) + a * t)) := by
  have ha0 : 0 ≤ a := (isNonnegDiffWeaklySelfBounding_iff.mp hsb).1
  have htail := (hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding μ hf hM
    hsb).measureReal_ge_le ht
  rw [Real.coe_toNNReal _ (mul_integral_add_nonneg_of_isNonnegDiffWeaklySelfBounding
    hf.aemeasurable hM hsb), Real.coe_toNNReal _ (by positivity)] at htail
  exact htail.trans_eq (by congr 2; ring)

/-- **Degenerate upper-tail collapse at `(a, b) = (0, 0)`**: if
`IsNonnegDiffWeaklySelfBounding f 0 0`, then `f ≤ ∫ f` almost everywhere under `Measure.pi μ`, so
for every `t > 0`, `(Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} = 0`. -/
theorem measureReal_sub_integral_ge_eq_zero_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M t : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f 0 0) (ht : 0 < t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} = 0 := by
  have hsg := hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding μ hf hM hsb
  simp only [zero_mul, zero_add, zero_div, Real.toNNReal_zero] at hsg
  exact hsg.measureReal_ge_eq_zero_of_zero_of_pos ht

/-- **Upper-tail sub-gamma quantile inequality on `Measure.pi`**: for any bounded measurable
`f : (ι → α) → ℝ` satisfying `IsNonnegDiffWeaklySelfBounding f a b` and any `s ≥ 0`,
`(Measure.pi μ).real
  {x | √(2 * (a * ∫ y, f y ∂Measure.pi μ + b) * s) + (a / 2) * s < f x - ∫ y, f y ∂Measure.pi μ} ≤
  Real.exp (-s)`. -/
theorem measureReal_sub_integral_gt_quantile_le_of_isNonnegDiffWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a b s : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) (hs : 0 ≤ s) :
    (Measure.pi μ).real
        {x | √(2 * (a * (∫ y, f y ∂Measure.pi μ) + b) * s) + (a / 2) * s <
          f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-s) := by
  have ha0 : 0 ≤ a := (isNonnegDiffWeaklySelfBounding_iff.mp hsb).1
  have htail := (hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding μ hf hM
    hsb).measureReal_gt_quantile_le hs
  rwa [Real.coe_toNNReal _ (mul_integral_add_nonneg_of_isNonnegDiffWeaklySelfBounding
    hf.aemeasurable hM hsb), Real.coe_toNNReal _ (by positivity)] at htail

/-- **Sub-gamma MGF bound for unit-increment weakly self-bounding functions** (boundedness
is automatic from `IsWeaklySelfBounding.hasBoundedDifferences`). -/
theorem hasSubGammaMGF_sub_integral_of_isWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b : ℝ} (hf : Measurable f)
    (hsb : IsWeaklySelfBounding f a b) :
    HasSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
      (Real.toNNReal (a * (∫ y, f y ∂Measure.pi μ) + b))
      (Real.toNNReal (a / 2)) (Measure.pi μ) := by
  obtain ⟨M, hM⟩ := bounded_of_isWeaklySelfBounding μ hsb
  exact hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding μ hf hM
    hsb.to_isNonnegDiffWeaklySelfBounding

/-- **Upper-tail sub-gamma Bernstein inequality for unit-increment weakly self-bounding functions**
on `Measure.pi μ` (without requiring a separate boundedness hypothesis). -/
theorem measureReal_sub_integral_ge_le_of_isWeaklySelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b t : ℝ} (hf : Measurable f)
    (hsb : IsWeaklySelfBounding f a b) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b) + a * t)) := by
  obtain ⟨M, hM⟩ := bounded_of_isWeaklySelfBounding μ hsb
  exact measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding μ hf hM
    hsb.to_isNonnegDiffWeaklySelfBounding ht

/-- **Upper-tail sub-gamma MGF bound for mutually independent families (`iIndepFun`)**: if
`X : ι → Ω → α` is mutually independent under `P` and `f : (ι → α) → ℝ` is bounded measurable
satisfying `IsNonnegDiffWeaklySelfBounding f a b`, then `ω ↦ f (fun i ↦ X i ω) - ∫ ...` has a
sub-gamma MGF with parameters `(a * ∫ f(X) + b, a / 2)`. -/
theorem iIndepFun.hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} {M a b : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) :
    HasSubGammaMGF (fun ω ↦ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P)
      (Real.toNNReal (a * (∫ ω', f (fun i ↦ X i ω') ∂P) + b))
      (Real.toNNReal (a / 2)) P := by
  have hΦ_meas : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX_meas
  obtain ⟨hΦ_map, hμ_prob⟩ := iIndepFun_map_pi_eq h_indep hX_meas
  have hint_eq : ∫ ω', f (fun i ↦ X i ω') ∂P = ∫ y, f y ∂Measure.pi (fun i ↦ P.map (X i)) := by
    rw [← hΦ_map, integral_map hΦ_meas hf.aestronglyMeasurable]
  rw [hint_eq]
  have hpi :=
    PaperLib.ProbabilityTheory.hasSubGammaMGF_sub_integral_of_isNonnegDiffWeaklySelfBounding
      (fun i ↦ P.map (X i)) hf hM hsb
  exact HasSubGammaMGF.of_map hΦ_meas (by rw [hΦ_map]; exact hpi)

/-- **Upper-tail sub-gamma Bernstein inequality for mutually independent families (`iIndepFun`)**
and bounded measurable `IsNonnegDiffWeaklySelfBounding` observables. -/
theorem iIndepFun.measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} {M a b t : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsNonnegDiffWeaklySelfBounding f a b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P} ≤
      Real.exp (-t ^ 2 / (2 * (a * (∫ ω', f (fun i ↦ X i ω') ∂P) + b) + a * t)) := by
  let S : Set (ι → α) := {x | t ≤ f x - ∫ y, f y ∂Measure.pi (fun i ↦ P.map (X i))}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hf.sub measurable_const)
  have hμ_prob := (iIndepFun_map_pi_eq h_indep hX_meas).2
  obtain ⟨hint_eq, hreal_eq⟩ := iIndepFun_integral_and_measureReal h_indep hX_meas hf hS
  have hpre : {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P} =
      (fun ω i ↦ X i ω) ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hint_eq]
  rw [hpre, hreal_eq, hint_eq]
  exact
    PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding
      (fun i ↦ P.map (X i)) hf hM hsb ht

/-- **Upper-tail sub-gamma Bernstein inequality for mutually independent families (`iIndepFun`)**
and unit-increment weakly self-bounding observables `IsWeaklySelfBounding f a b`. -/
theorem iIndepFun.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} {a b t : ℝ} (hf : Measurable f)
    (hsb : IsWeaklySelfBounding f a b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P} ≤
      Real.exp (-t ^ 2 / (2 * (a * (∫ ω', f (fun i ↦ X i ω') ∂P) + b) + a * t)) := by
  obtain ⟨_, hμ_prob⟩ := iIndepFun_map_pi_eq h_indep hX_meas
  obtain ⟨M, hM⟩ := bounded_of_isWeaklySelfBounding (fun i ↦ P.map (X i)) hsb
  exact iIndepFun.measureReal_sub_integral_ge_le_of_isNonnegDiffWeaklySelfBounding
    h_indep hX_meas hf hM hsb.to_isNonnegDiffWeaklySelfBounding ht

/-- Specialization of `iIndepFun.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding` to
`b = 0`: `P.real {ω | t ≤ f (X · ω) - E[f(X)]} ≤ exp (-t ^ 2 / (2 * a * E[f(X)] + a * t))`. -/
theorem iIndepFun.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding_zero
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} {a t : ℝ} (hf : Measurable f)
    (hsb : IsWeaklySelfBounding f a 0) (ht : 0 ≤ t) :
    P.real {ω | t ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P} ≤
      Real.exp (-t ^ 2 / (2 * a * (∫ ω', f (fun i ↦ X i ω') ∂P) + a * t)) := by
  simpa only [add_zero, mul_assoc] using
    iIndepFun.measureReal_sub_integral_ge_le_of_isWeaklySelfBounding h_indep hX_meas hf hsb ht

end UpperTail

/-! ### 4. Lower-Tail Sub-Gaussian Concentration -/

section LowerTail

private lemma add_mul_exp_sub_le_exp_mul_sub_one_div {a s : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) :
    s + a * (Real.exp s - s - 1) ≤ (Real.exp (a * s) - 1) / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let δ' : ℝ → ℝ := fun u ↦ a * Real.exp (a * u) - a - a ^ 2 * (Real.exp u - 1)
  let δ : ℝ → ℝ := fun u ↦ Real.exp (a * u) - 1 - a * u - a ^ 2 * (Real.exp u - u - 1)
  have hδ'_deriv : ∀ u : ℝ, HasDerivAt δ' (a ^ 2 * (Real.exp (a * u) - Real.exp u)) u := fun u ↦
    ((((((hasDerivAt_id u).const_mul a).exp.const_mul a).sub_const a).sub
      (((hasDerivAt_id u).exp.sub_const 1).const_mul (a ^ 2))).congr_deriv (by simp; ring))
  have hδ'_nn : ∀ u ∈ Ici (0 : ℝ), 0 ≤ δ' u := fun u (hu : 0 ≤ u) ↦ by
    have hmono : MonotoneOn δ' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hδ'_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hδ'_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hδ'_deriv t).deriv]
          exact mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))))
    simpa [δ'] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  have hδ_deriv : ∀ u : ℝ, HasDerivAt δ (δ' u) u := fun u ↦
    ((((((hasDerivAt_id u).const_mul a).exp.sub_const 1).sub
      ((hasDerivAt_id u).const_mul a)).sub
      ((((hasDerivAt_id u).exp.sub (hasDerivAt_id u)).sub_const 1).const_mul (a ^ 2))).congr_deriv
      (by simp [δ']; ring))
  have hδ_mono : MonotoneOn δ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hδ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hδ_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hδ_deriv t).deriv]; exact hδ'_nn t (interior_subset ht))
  have h0 := hδ_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
  dsimp only [δ] at h0; norm_num at h0
  rw [le_div_iff₀ ha_pos]; linarith

private lemma entropy_exp_neg_mul_le_of_isABSelfBounding_zero
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {M a s : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hsb : IsABSelfBounding f a 0) (ha_pos : 0 < a) (hs : 0 ≤ s) :
    (Measure.pi μ).entropy (fun x ↦ Real.exp (-s * f x)) ≤
      (Real.exp s - s - 1) * a * ∫ x, f x * Real.exp (-s * f x) ∂(Measure.pi μ) := by
  classical
  set P : Measure (ι → α) := Measure.pi μ
  have hf_nn : ∀ x, 0 ≤ f x := hsb.nonneg_of_zero ha_pos
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some)
  obtain ⟨gTilde, hg_meas, hg_slice, hg_ae⟩ :=
    exists_measurable_approx_of_isABSelfBounding μ hf hM hsb
  have hE_meas : Measurable (fun x ↦ Real.exp (-s * f x)) := (hf.const_mul (-s)).exp
  have hE_int : Integrable (fun x ↦ Real.exp (-s * f x)) P := integrable_exp_mul_bounded hf hM
  have hElog_int : Integrable
      (fun x ↦ Real.exp (-s * f x) * Real.log (Real.exp (-s * f x))) P :=
    integrable_exp_mul_log_exp_bounded hf hM
  let H : ι → (ι → α) → ℝ := fun i x ↦ Real.exp (-s * f x) * (f x - gTilde i (dropCoord i x))
  have hH_int : ∀ i : ι, Integrable (H i) P := fun i ↦ by
    refine Integrable.of_bound (hE_meas.mul
      (hf.sub ((hg_meas i).comp (measurable_dropCoord i)))).aestronglyMeasurable
      (Real.exp (s * M) * 1) ?_
    filter_upwards [hg_ae] with x ⟨hbdd_x, _⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hbdd_x i).1)]
    have hE_le : Real.exp (-s * f x) ≤ Real.exp (s * M) :=
      Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left (hf_nn x) hs, mul_le_mul_of_nonneg_left hM0 hs])
    exact mul_le_mul hE_le (hbdd_x i).2 (hbdd_x i).1 (Real.exp_nonneg _)
  have hpi := entropy_pi_le_of_slice_update μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int
    hH_int fun i x ↦ by
      simpa only [H, dropCoord_update_self] using entropy_exp_neg_mul_le_of_ae_mem_Icc (μ := μ i)
        (Z := fun y ↦ f (Function.update x i y)) (M := M) (v := gTilde i (dropCoord i x))
        (hf.comp (measurable_update x)) (fun y ↦ hM _)
        ((hg_slice x i).mono fun _ hy ↦ ⟨sub_nonneg.mp hy.1, by linarith [hy.2]⟩) hs
  have hrhs_int : Integrable (fun x ↦ a * (f x * Real.exp (-s * f x))) P := by
    simpa only [mul_comm (Real.exp (-s * f _))] using
      (integrable_exp_mul_Z_bounded (c := -s) hf hM).const_mul a
  have hphi_nonneg : 0 ≤ Real.exp s - s - 1 := by linarith [Real.add_one_le_exp s]
  refine hpi.trans ((mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_finsetSum _ fun i _ ↦ hH_int i) hrhs_int ?_) hphi_nonneg).trans_eq ?_)
  · filter_upwards [hg_ae] with x ⟨_, hsum⟩
    simp only [H, ← Finset.mul_sum]
    calc Real.exp (-s * f x) * ∑ i : ι, (f x - gTilde i (dropCoord i x))
        ≤ Real.exp (-s * f x) * (a * f x + 0) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)
      _ = a * (f x * Real.exp (-s * f x)) := by ring
  · rw [integral_const_mul]; ring

private lemma mgf_neg_sub_integral_le_of_entropy_exp_neg_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} {M a lam : ℝ} (hW : Measurable W) (hM : ∀ ω, |W ω| ≤ M)
    (hW_nn : ∀ ω, 0 ≤ W ω) (ha1 : 1 ≤ a) (hlam : 0 ≤ lam)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        (Real.exp s - s - 1) * a * ∫ ω, W ω * Real.exp (-s * W ω) ∂P) :
    ∫ ω, Real.exp (lam * (∫ y, W y ∂P - W ω)) ∂P ≤
      Real.exp (a * (∫ y, W y ∂P) * lam ^ 2 / 2) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  set m : ℝ := ∫ y, W y ∂P
  have hm_nn : 0 ≤ m := integral_nonneg hW_nn
  rcases hlam.eq_or_lt with rfl | hlam_pos; · simp
  have hE_int : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * (-W ω))) P := fun s ↦ by
    simpa only [mul_neg, neg_mul] using integrable_exp_mul_bounded (c := -s) hW hM
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (-s * W ω) ∂P
  let F : ℝ → ℝ := fun s ↦ Real.log (φ s)
  have hφ_eq : ∀ s : ℝ, φ s = mgf (fun ω ↦ -W ω) P s := fun s ↦ by
    simp only [φ, mgf, mul_neg, neg_mul]
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ by rw [hφ_eq]; exact mgf_pos (hE_int s)
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F (-(∫ ω, W ω * Real.exp (-s * W ω) ∂P) / φ s) s := fun s ↦ by
    have huniv : integrableExpSet (fun ω ↦ -W ω) P = Set.univ := by
      ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]; exact hE_int t
    have hd := (hasDerivAt_mgf (by rw [huniv, interior_univ]; trivial)).log
      (by rw [← hφ_eq]; exact (hφ_pos s).ne')
    have hfn : (fun t ↦ Real.log (mgf (fun ω ↦ -W ω) P t)) = F :=
      funext fun t ↦ by dsimp only [F]; rw [hφ_eq]
    rw [hfn, ← hφ_eq] at hd
    have hnum : ∫ ω, (-W ω) * Real.exp (s * (-W ω)) ∂P =
        -(∫ ω, W ω * Real.exp (-s * W ω) ∂P) := by
      rw [← integral_neg]; congr 1; ext ω; ring_nf
    rwa [hnum] at hd
  let d : ℝ → ℝ := fun s ↦ 1 - Real.exp (-a * s)
  have hd_pos : ∀ s : ℝ, 0 < s → 0 < d s := fun s hs ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hd_deriv : ∀ s : ℝ, HasDerivAt d (a * Real.exp (-a * s)) s := fun s ↦
    ((((hasDerivAt_id s).const_mul (-a)).exp).const_sub 1).congr_deriv (by simp; ring)
  let H : ℝ → ℝ := fun s ↦ F s / d s
  have hH_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt H (((-(∫ ω, W ω * Real.exp (-s * W ω) ∂P) / φ s) * d s -
        F s * (a * Real.exp (-a * s))) / (d s) ^ 2) s := fun s hs ↦
    (hF_deriv s).div (hd_deriv s) (hd_pos s hs).ne'
  have hH_anti : AntitoneOn H (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs ↦ (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 < s := interior_subset hs
        rw [(hH_deriv s hs0).deriv]
        have hent_s := hent s hs0
        rw [Measure.entropy_def] at hent_s
        simp_rw [show ∀ ω, Real.exp (-s * W ω) * Real.log (Real.exp (-s * W ω)) =
          (-s) * (W ω * Real.exp (-s * W ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
          integral_const_mul] at hent_s
        set I : ℝ := ∫ ω, W ω * Real.exp (-s * W ω) ∂P
        have hF'_s : -(I / φ s) ≤ 0 := by
          rw [← neg_div]
          exact div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (integral_nonneg fun ω ↦ mul_nonneg (hW_nn ω) (Real.exp_nonneg _)))
            (hφ_pos s).le
        have hlin : (s + a * (Real.exp s - s - 1)) * (-(I / φ s)) - F s ≤ 0 := by
          have hdiv := div_le_div_of_nonneg_right hent_s (hφ_pos s).le
          rw [show ((-s) * I - φ s * F s) / φ s = s * (-(I / φ s)) - F s by
            field_simp [(hφ_pos s).ne'],
            show ((Real.exp s - s - 1) * a * I) / φ s =
              -(a * (Real.exp s - s - 1) * (-(I / φ s))) by ring] at hdiv
          linarith
        have hode : ((Real.exp (a * s) - 1) / a) * (-(I / φ s)) - F s ≤ 0 := by
          have hineq := add_mul_exp_sub_le_exp_mul_sub_one_div ha1 hs0.le; nlinarith
        have hexp : Real.exp (-a * s) * (Real.exp (a * s) - 1) = d s := by
          dsimp only [d]
          rw [mul_sub, ← Real.exp_add, show -a * s + a * s = 0 by ring, Real.exp_zero, mul_one]
        have hrew : (-(I / φ s) * d s - F s * (a * Real.exp (-a * s))) / (d s) ^ 2 =
            (a * Real.exp (-a * s) / (d s) ^ 2) *
              (((Real.exp (a * s) - 1) / a) * (-(I / φ s)) - F s) := by
          rw [← hexp]; field_simp [ha_pos.ne', (hd_pos s hs0).ne', (hφ_pos s).ne']
        rw [neg_div, hrew]
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (mul_nonneg ha_pos.le (Real.exp_nonneg _)) (sq_nonneg _)) hode)
  have hF_div : Tendsto (fun s ↦ F s / s) (𝓝[>] 0) (𝓝 (-m)) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa [φ, m] using hF_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt hs)).congr
      fun s ↦ by simp [slope_def_field, F, φ]
  have hd_div : Tendsto (fun s ↦ d s / s) (𝓝[>] 0) (𝓝 a) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa using hd_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt hs)).congr
      fun s ↦ by simp [slope_def_field, d]
  have hH_tend : Tendsto H (𝓝[>] 0) (𝓝 (-m / a)) :=
    (hF_div.div hd_div ha_pos.ne').congr'
      (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
        change (F s / s) / (d s / s) = F s / d s; field_simp [hs.ne'])
  have hH_le : H lam ≤ -m / a := ge_of_tendsto hH_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hlam_pos) fun s hs ↦ hH_anti hs.1 hlam_pos hs.2.le
  have hF_le : F lam ≤ -(m / a) * (1 - Real.exp (-a * lam)) := by
    have hmul := mul_le_mul_of_nonneg_right hH_le (hd_pos lam hlam_pos).le
    dsimp only [H] at hmul; rw [div_mul_cancel₀ _ (hd_pos lam hlam_pos).ne'] at hmul
    linarith [show (-m / a) * d lam = -(m / a) * (1 - Real.exp (-a * lam)) by dsimp only [d]; ring]
  have hFlm_le : F lam + lam * m ≤ a * m * lam ^ 2 / 2 := by
    have h1 : F lam + lam * m ≤ (m / a) * (Real.exp (-a * lam) + a * lam - 1) := by
      have hrew : (m / a) * (Real.exp (-a * lam) + a * lam - 1) =
          -(m / a) * (1 - Real.exp (-a * lam)) + lam * m := by field_simp [ha_pos.ne']; ring
      linarith
    have h2 : (m / a) * (Real.exp (-a * lam) + a * lam - 1) ≤ (m / a) * ((a * lam) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using
        exp_neg_add_sub_one_le_sq_div_two (mul_nonneg ha_pos.le hlam_pos.le))
        (div_nonneg hm_nn ha_pos.le)
    refine (h1.trans h2).trans_eq ?_; field_simp [ha_pos.ne']
  have heq : ∫ ω, Real.exp (lam * (m - W ω)) ∂P = Real.exp (F lam + lam * m) := by
    rw [show (fun ω ↦ Real.exp (lam * (m - W ω))) =
        fun ω ↦ Real.exp (lam * m) * Real.exp (-lam * W ω) from
      funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
    change Real.exp (lam * m) * φ lam = Real.exp (F lam + lam * m)
    rw [← Real.exp_log (hφ_pos lam), ← Real.exp_add]; congr 1; dsimp only [F]; ring
  rw [heq]; exact Real.exp_le_exp.mpr hFlm_le

/-- **Lower-tail sub-Gaussian MGF bound (`a ≥ 1`, `b ≥ 0`)**: for any measurable
`(a, b)`-self-bounding function `f : (ι → α) → ℝ` with `1 ≤ a` under `Measure.pi μ`,
`∫ x, Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) ∂Measure.pi μ ≤
  Real.exp ((a * ∫ y, f y ∂Measure.pi μ + b) * lam ^ 2 / 2)` for every `0 ≤ lam`. -/
theorem mgf_neg_sub_integral_le_of_isABSelfBounding_of_one_le
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b lam : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (ha1 : 1 ≤ a) (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) ∂Measure.pi μ ≤
      Real.exp ((a * (∫ y, f y ∂Measure.pi μ) + b) * lam ^ 2 / 2) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  let fTilde : (ι → α) → ℝ := fun x ↦ f x + b / a
  have hfTilde_meas : Measurable fTilde := hf.add_const (b / a)
  have hsb_Tilde : IsABSelfBounding fTilde a 0 := by
    rw [isABSelfBounding_iff] at hsb ⊢
    rcases hsb with ⟨ha0, _, g, hg_bdd, hg_sum⟩
    refine ⟨ha0, le_rfl, fun i u ↦ g i u + b / a, fun x i ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [fTilde]; simpa only [add_sub_add_right_eq_sub] using hg_bdd x i
    · dsimp only [fTilde]; simp_rw [add_sub_add_right_eq_sub]
      refine (hg_sum x).trans_eq ?_; field_simp [ha_pos.ne']; ring
  obtain ⟨M, hM⟩ := bounded_of_isWeaklySelfBounding μ hsb.to_isWeaklySelfBounding
  obtain ⟨MT, hMT⟩ := bounded_of_isWeaklySelfBounding μ hsb_Tilde.to_isWeaklySelfBounding
  have hm_eq : ∫ y, fTilde y ∂Measure.pi μ = (∫ y, f y ∂Measure.pi μ) + b / a := by
    dsimp only [fTilde]
    rw [integral_add (integrable_of_abs_le hf hM) (integrable_const (b / a)),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hmain := mgf_neg_sub_integral_le_of_entropy_exp_neg_le hfTilde_meas hMT
    (hsb_Tilde.nonneg_of_zero ha_pos) ha1 hlam fun s hs ↦
      entropy_exp_neg_mul_le_of_isABSelfBounding_zero μ hfTilde_meas hMT hsb_Tilde ha_pos hs.le
  have hint_eq : (fun x ↦ Real.exp (lam * (∫ y, fTilde y ∂Measure.pi μ - fTilde x))) =
      fun x ↦ Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) := by
    ext x; rw [hm_eq]; dsimp only [fTilde]; ring_nf
  have hconst_eq : a * (∫ y, fTilde y ∂Measure.pi μ) = a * (∫ y, f y ∂Measure.pi μ) + b := by
    rw [hm_eq]; field_simp [ha_pos.ne']
  rwa [hint_eq, hconst_eq] at hmain

/-- **Lower-tail sub-Gaussian MGF bound (`max a 1`)**: for any measurable `(a, b)`-self-bounding
function `f : (ι → α) → ℝ` on `Measure.pi μ` with either `1 ≤ a` or `∀ x, 0 ≤ f x`,
`∫ x, Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) ∂Measure.pi μ ≤
  Real.exp ((max a 1 * ∫ y, f y ∂Measure.pi μ + b) * lam ^ 2 / 2)` for every `0 ≤ lam`. -/
theorem mgf_neg_sub_integral_le_of_isABSelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b lam : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (hnonneg : 1 ≤ a ∨ ∀ x, 0 ≤ f x) (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) ∂Measure.pi μ ≤
      Real.exp ((max a 1 * (∫ y, f y ∂Measure.pi μ) + b) * lam ^ 2 / 2) := by
  rcases hnonneg with ha1 | hf0
  · simpa only [max_eq_left ha1] using
      mgf_neg_sub_integral_le_of_isABSelfBounding_of_one_le μ hf hsb ha1 hlam
  · exact mgf_neg_sub_integral_le_of_isABSelfBounding_of_one_le μ hf
      (hsb.mono (le_max_left a 1) le_rfl hf0) (le_max_right a 1) hlam

private lemma max_one_mul_integral_add_nonneg_of_isABSelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (hnonneg : 1 ≤ a ∨ ∀ x, 0 ≤ f x) :
    0 ≤ max a 1 * (∫ y, f y ∂Measure.pi μ) + b := by
  rcases hnonneg with ha1 | hf0
  · obtain ⟨M, hM⟩ := bounded_of_isWeaklySelfBounding μ hsb.to_isWeaklySelfBounding
    rw [max_eq_left ha1]
    exact mul_integral_add_nonneg_of_isNonnegDiffWeaklySelfBounding
      hf.aemeasurable hM hsb.to_isNonnegDiffWeaklySelfBounding
  · have hm_nn : 0 ≤ ∫ y, f y ∂Measure.pi μ := integral_nonneg hf0
    have hb0 : 0 ≤ b := (isABSelfBounding_iff.mp hsb).2.1
    have hmax : 0 ≤ max a 1 := le_trans zero_le_one (le_max_right a 1)
    exact add_nonneg (mul_nonneg hmax hm_nn) hb0

/-- **Lower-tail sub-Gaussian MGF packaged as `HasSubGammaMGF ... 0`**: for any measurable
`(a, b)`-self-bounding function `f` with `1 ≤ a ∨ ∀ x, 0 ≤ f x`, the negated centered variable
`x ↦ ∫ f - f x` satisfies `HasSubGammaMGF` with variance factor
`Real.toNNReal (max a 1 * ∫ f + b)` and scale parameter `0`. -/
theorem hasSubGammaMGF_neg_sub_integral_of_isABSelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (hnonneg : 1 ≤ a ∨ ∀ x, 0 ≤ f x) :
    HasSubGammaMGF (fun x ↦ ∫ y, f y ∂Measure.pi μ - f x)
      (Real.toNNReal (max a 1 * (∫ y, f y ∂Measure.pi μ) + b)) 0 (Measure.pi μ) := by
  obtain ⟨M, hM⟩ := bounded_of_isWeaklySelfBounding μ hsb.to_isWeaklySelfBounding
  have hvar_nn := max_one_mul_integral_add_nonneg_of_isABSelfBounding μ hf hsb hnonneg
  refine hasSubGammaMGF_iff.mpr ⟨fun t _ _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · exact integrable_exp_mul_of_mem_Icc
      (a := (∫ y, f y ∂Measure.pi μ) - M) (b := (∫ y, f y ∂Measure.pi μ) + M)
      (measurable_const.sub hf).aemeasurable
      (ae_of_all _ fun x ↦ ⟨by linarith [(le_abs_self _).trans (hM x)],
        by linarith [(neg_le_abs _).trans (hM x)]⟩)
  · rw [Real.coe_toNNReal _ hvar_nn, NNReal.coe_zero, zero_mul, sub_zero, mul_one, mgf]
    exact mgf_neg_sub_integral_le_of_isABSelfBounding μ hf hsb hnonneg ht

private lemma set_sub_le_neg_eq {β : Type*} (f : β → ℝ) (m t : ℝ) :
    {x : β | f x - m ≤ -t} = {x : β | t ≤ m - f x} := by
  ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

/-- **Lower-tail sub-Gaussian inequality on `Measure.pi` (`max a 1`)**: for any measurable
`(a, b)`-self-bounding `f : (ι → α) → ℝ` with `1 ≤ a ∨ ∀ x, 0 ≤ f x` and any `t ≥ 0`,
`(Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
  Real.exp (-t ^ 2 / (2 * (max a 1 * ∫ y, f y ∂Measure.pi μ + b)))`. -/
theorem measureReal_sub_integral_le_neg_le_of_isABSelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b t : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (hnonneg : 1 ≤ a ∨ ∀ x, 0 ≤ f x) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (max a 1 * (∫ y, f y ∂Measure.pi μ) + b))) := by
  have htail := (hasSubGammaMGF_neg_sub_integral_of_isABSelfBounding μ hf hsb
    hnonneg).measureReal_ge_le ht
  rw [set_sub_le_neg_eq]
  rwa [Real.coe_toNNReal _ (max_one_mul_integral_add_nonneg_of_isABSelfBounding μ hf hsb hnonneg),
    NNReal.coe_zero, zero_mul, add_zero] at htail

/-- **Lower-tail sub-Gaussian inequality on `Measure.pi` (`a ≥ 1`, `b ≥ 0`)**: for any
measurable `(a, b)`-self-bounding `f : (ι → α) → ℝ` with `1 ≤ a` and any `t ≥ 0`,
`(Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
  Real.exp (-t ^ 2 / (2 * (a * ∫ y, f y ∂Measure.pi μ + b)))`. -/
theorem measureReal_sub_integral_le_neg_le_of_isABSelfBounding_of_one_le
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b t : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (ha1 : 1 ≤ a) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b))) := by
  simpa only [max_eq_left ha1] using
    measureReal_sub_integral_le_neg_le_of_isABSelfBounding μ hf hsb (Or.inl ha1) ht

/-- **Lower-tail sub-Gaussian inequality for `(a, 0)`-self-bounding functions** (`0 < a`):
since `IsABSelfBounding f a 0` with `0 < a` automatically implies `0 ≤ f x` pointwise, no separate
nonnegativity hypothesis is required. -/
theorem measureReal_sub_integral_le_neg_le_of_isABSelfBounding_zero
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a t : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a 0) (ha : 0 < a) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (max a 1 * (∫ y, f y ∂Measure.pi μ)))) := by
  simpa only [add_zero] using
    measureReal_sub_integral_le_neg_le_of_isABSelfBounding μ hf hsb
      (Or.inr (hsb.nonneg_of_zero ha)) ht

/-- **Degenerate lower-tail collapse at `max a 1 * ∫ f + b = 0`**: when
`max a 1 * ∫ y, f y ∂Measure.pi μ + b = 0` and `0 < t`,
`(Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} = 0`. -/
theorem measureReal_sub_integral_le_neg_eq_zero_of_isABSelfBounding
    {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → α) → ℝ} {a b t : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (hnonneg : 1 ≤ a ∨ ∀ x, 0 ≤ f x)
    (hzero : max a 1 * (∫ y, f y ∂Measure.pi μ) + b = 0) (ht : 0 < t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} = 0 := by
  have hsg := hasSubGammaMGF_neg_sub_integral_of_isABSelfBounding μ hf hsb hnonneg
  rw [hzero, Real.toNNReal_zero] at hsg
  rw [set_sub_le_neg_eq]
  exact hsg.measureReal_ge_eq_zero_of_zero_of_pos ht

/-- **Lower-tail sub-Gaussian inequality for mutually independent families (`iIndepFun`)**: for
`X : ι → Ω → α` mutually independent under `P` and measurable `IsABSelfBounding f a b` with
`1 ≤ a ∨ ∀ x, 0 ≤ f x`,
`P.real {ω | f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P ≤ -t} ≤
  Real.exp (-t ^ 2 / (2 * (max a 1 * ∫ ω', f (fun i ↦ X i ω') ∂P + b)))`. -/
theorem iIndepFun.measureReal_sub_integral_le_neg_le_of_isABSelfBounding
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} {a b t : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a b) (hnonneg : 1 ≤ a ∨ ∀ x, 0 ≤ f x) (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (max a 1 * (∫ ω', f (fun i ↦ X i ω') ∂P) + b))) := by
  let S : Set (ι → α) := {x | f x - ∫ y, f y ∂Measure.pi (fun i ↦ P.map (X i)) ≤ -t}
  have hS : MeasurableSet S := measurableSet_le (hf.sub measurable_const) measurable_const
  have hμ_prob := (iIndepFun_map_pi_eq h_indep hX_meas).2
  obtain ⟨hint_eq, hreal_eq⟩ := iIndepFun_integral_and_measureReal h_indep hX_meas hf hS
  have hpre : {ω | f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P ≤ -t} =
      (fun ω i ↦ X i ω) ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hint_eq]
  rw [hpre, hreal_eq, hint_eq]
  exact PaperLib.ProbabilityTheory.measureReal_sub_integral_le_neg_le_of_isABSelfBounding
    (fun i ↦ P.map (X i)) hf hsb hnonneg ht

/-- Specialization of `iIndepFun.measureReal_sub_integral_le_neg_le_of_isABSelfBounding` to
`(a, 0)`-self-bounding functions with `0 < a` (no explicit nonnegativity hypothesis needed). -/
theorem iIndepFun.measureReal_sub_integral_le_neg_le_of_isABSelfBounding_zero
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → α}
    (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {f : (ι → α) → ℝ} {a t : ℝ} (hf : Measurable f)
    (hsb : IsABSelfBounding f a 0) (ha : 0 < a) (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * max a 1 * (∫ ω', f (fun i ↦ X i ω') ∂P))) := by
  simpa only [add_zero, mul_assoc] using
    iIndepFun.measureReal_sub_integral_le_neg_le_of_isABSelfBounding h_indep hX_meas hf hsb
      (Or.inr (hsb.nonneg_of_zero ha)) ht

end LowerTail

/-! ### 5. Domain-Authentic `[Nontrivial]` Bernoulli Witness and Sharpness Checks -/

section Witnesses

/-- Active `[Nontrivial]` sparse Bernoulli product witness on `Fin 10 → Set.Icc (0 : ℝ) 1` with
marginal success probability `p = 1 / 10`: exhibits both the coordinate sum `f₁` (self-bounding)
and the empirical mean `f₂` (weakly `(1 / 10, 0)`-self-bounding), verifying strictly `< 1` upper-
and lower-tail concentration bounds that strictly sharpen McDiarmid's bounded-differences exponent
and the naive `(1, 0)`-self-bounding exponent. -/
private theorem exists_nontrivial_selfBounding_concentration_witness :
    ∃ (α : Type) (_ : MeasurableSpace α) (_ : Nontrivial α)
      (ν : Measure α) (_ : IsProbabilityMeasure ν)
      (f₁ f₂ : (Fin 10 → α) → ℝ),
      Measurable f₁ ∧ Measurable f₂ ∧
      IsSelfBounding f₁ ∧ IsWeaklySelfBounding f₂ (1 / 10 : ℝ) 0 ∧
      ∫ x, f₁ x ∂(Measure.pi fun _ : Fin 10 ↦ ν) = 1 ∧
      ∫ x, f₂ x ∂(Measure.pi fun _ : Fin 10 ↦ ν) = 1 / 10 ∧
      (Measure.pi fun _ : Fin 10 ↦ ν).real {x | 1 ≤ f₁ x - 1} ≤ Real.exp (-1 / 3) ∧
      (Measure.pi fun _ : Fin 10 ↦ ν).real {x | f₁ x - 1 ≤ -1} ≤ Real.exp (-1 / 2) ∧
      (Measure.pi fun _ : Fin 10 ↦ ν).real {x | (1 / 10 : ℝ) ≤ f₂ x - 1 / 10} ≤
        Real.exp (-1 / 3) ∧
      Real.exp (-1 / 3 : ℝ) < Real.exp (-2 * 1 ^ 2 / ∑ _ : Fin 10, (1 : ℝ) ^ 2) ∧
      Real.exp (-1 / 2 : ℝ) < Real.exp (-2 * 1 ^ 2 / ∑ _ : Fin 10, (1 : ℝ) ^ 2) ∧
      Real.exp (-1 / 3 : ℝ) <
        Real.exp (-(1 / 10 : ℝ) ^ 2 / (2 * (1 * (1 / 10 : ℝ) + 0) + 1 * (1 / 10 : ℝ))) ∧
      Real.exp (-1 / 3 : ℝ) < 1 ∧
      Real.exp (-1 / 2 : ℝ) < 1 := by
  let α : Type := Set.Icc (0 : ℝ) 1
  let z0 : α := ⟨0, le_rfl, zero_le_one⟩
  let z1 : α := ⟨1, zero_le_one, le_rfl⟩
  let p : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
  let ν : Measure α := bernoulliMeasure z1 z0 p
  let P : Measure (Fin 10 → α) := Measure.pi fun _ : Fin 10 ↦ ν
  let f₁ : (Fin 10 → α) → ℝ := fun x ↦ ∑ i : Fin 10, (x i : ℝ)
  let f₂ : (Fin 10 → α) → ℝ := fun x ↦ (∑ i : Fin 10, (x i : ℝ)) / Fintype.card (Fin 10)
  have hf₁_meas : Measurable f₁ :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_subtype_coe.comp (measurable_pi_apply i)
  have hf₂_meas : Measurable f₂ := hf₁_meas.div_const _
  have hf₁_sb : IsSelfBounding f₁ := isSelfBounding_sum_Icc
  have hf₂_wsb : IsWeaklySelfBounding f₂ (1 / 10 : ℝ) 0 := by
    have h : IsWeaklySelfBounding (fun x : Fin 10 → Set.Icc (0 : ℝ) 1 ↦
        (∑ i : Fin 10, (x i : ℝ)) / Fintype.card (Fin 10)) (1 / Fintype.card (Fin 10)) 0 :=
      isWeaklySelfBounding_sampleMean_Icc (by decide)
    convert h using 2
    norm_num [Fintype.card_fin]
  have hν_int : ∫ y : α, (y : ℝ) ∂ν = 1 / 10 := by
    rw [show ν = bernoulliMeasure z1 z0 p from rfl, integral_bernoulliMeasure]
    simp only [smul_eq_mul, z1, z0, p, mul_zero, add_zero]; norm_num
  have hcoord_int : ∀ i : Fin 10, Integrable (fun x : Fin 10 → α ↦ (x i : ℝ)) P := fun i ↦
    Integrable.of_bound (measurable_subtype_coe.comp (measurable_pi_apply i)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (x i).2.1]; exact (x i).2.2)
  have hf₁_int : ∫ x, f₁ x ∂P = 1 := by
    dsimp only [f₁]; rw [integral_finsetSum _ fun i _ ↦ hcoord_int i]
    have hterm : ∀ i : Fin 10, ∫ x : Fin 10 → α, (x i : ℝ) ∂P = 1 / 10 := fun i ↦ by
      rw [integral_comp_eval (μ := fun _ : Fin 10 ↦ ν) (i := i)
        measurable_subtype_coe.aestronglyMeasurable, hν_int]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hf₂_int : ∫ x, f₂ x ∂P = 1 / 10 := by
    dsimp only [f₂]
    rw [integral_div, show (∫ x, ∑ i : Fin 10, (x i : ℝ) ∂P) = 1 from hf₁_int]
    simp [Fintype.card_fin]
  have hup₁ := measureReal_sub_integral_ge_le_of_isWeaklySelfBounding (fun _ : Fin 10 ↦ ν)
    hf₁_meas hf₁_sb.to_isWeaklySelfBounding (t := 1) zero_le_one
  rw [hf₁_int] at hup₁
  have hlo₁ := measureReal_sub_integral_le_neg_le_of_isABSelfBounding_zero (fun _ : Fin 10 ↦ ν)
    hf₁_meas hf₁_sb.to_isABSelfBounding zero_lt_one (t := 1) zero_le_one
  rw [hf₁_int] at hlo₁
  have hup₂ := measureReal_sub_integral_ge_le_of_isWeaklySelfBounding (fun _ : Fin 10 ↦ ν)
    hf₂_meas hf₂_wsb (t := 1 / 10) (by norm_num)
  rw [hf₂_int] at hup₂
  have hmcd : (-2 * 1 ^ 2 / ∑ _ : Fin 10, (1 : ℝ) ^ 2) = -1 / 5 := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; norm_num
  refine ⟨α, inferInstance, inferInstance, ν, inferInstance, f₁, f₂,
    hf₁_meas, hf₂_meas, hf₁_sb, hf₂_wsb, hf₁_int, hf₂_int,
    hup₁.trans_eq (by congr 1; norm_num),
    hlo₁.trans_eq (by congr 1; norm_num),
    hup₂.trans_eq (by congr 1; norm_num),
    Real.exp_lt_exp.mpr (by rw [hmcd]; norm_num),
    Real.exp_lt_exp.mpr (by rw [hmcd]; norm_num),
    Real.exp_lt_exp.mpr (by norm_num),
    Real.exp_lt_one_iff.mpr (by norm_num),
    Real.exp_lt_one_iff.mpr (by norm_num)⟩

end Witnesses

end PaperLib.ProbabilityTheory
