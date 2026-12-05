/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo
import PaperLib.Probability.Concentration.AndersonSidak
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gluskin's Polytope Volume Estimate

This module formalizes Gluskin's volume estimate for convex hulls of unit vectors in
finite-dimensional real inner product spaces:

1. **Gaussian tail, exponential, and unit-ball volume estimates**:
   - `PaperLib.Geometry.Convex.Polytope.gaussianReal_abs_gt_le` and
     `PaperLib.Geometry.Convex.Polytope.gaussianReal_abs_le_ge`: standard one-dimensional
     Gaussian tail bound $\gamma_1(\{s : |s| > t\}) \le e^{-t^2/2}$ and complement bound
     $\gamma_1(\{s : |s| \le t\}) \ge 1 - e^{-t^2/2}$ for $t \ge 0$.
   - `PaperLib.Geometry.Convex.Polytope.one_sub_ge_exp_neg_two_mul`: $1 - u \ge e^{-2u}$ on
     $[0, 1/2]$.
   - `PaperLib.Geometry.Convex.Polytope.volume_real_closedBall_one_pos`,
     `PaperLib.Geometry.Convex.Polytope.volume_real_closedBall_one_le`, and
     `PaperLib.Geometry.Convex.Polytope.volume_real_closedBall_one_rpow_le`: positivity and
     Gaussian upper bound $\mathrm{Vol}_E(B_E)^{1/n} \le \sqrt{2\pi e / n}$ for $n \ge 1$.
2. **Symmetric polytope polarity and Gaussian lower bound**:
   - One-sided polar characterization of $K = \mathrm{conv}\{\pm x_i : i \in \iota\}$ and its
     positive dilations (`oneSidedPolar_convexHull_symm`, `smul_oneSidedPolar_convexHull_symm`).
   - `PaperLib.Geometry.Convex.Polytope.zero_mem_interior_of_convex_neg_eq_of_measure_pos`:
     positive Haar measure of an origin-symmetric convex set forces $0 \in \mathrm{int}(K)$.
   - `PaperLib.Geometry.Convex.Polytope.stdGaussian_real_abs_inner_le_ge` and
     `PaperLib.Geometry.Convex.Polytope.volume_real_oneSidedPolar_convexHull_symm_ge`:
     Šidák-type Gaussian and Lebesgue volume lower bounds on $K^\circ$.
3. **Gluskin's polytope volume estimate**:
   - `PaperLib.Geometry.Convex.Polytope.volume_real_convexHull_div_closedBall_rpow_le`:
     $(\mathrm{Vol}_E(P) / \mathrm{Vol}_E(B_E))^{1/n} \le
     (\mathrm{Vol}_E(K) / \mathrm{Vol}_E(B_E))^{1/n} \le
     \sqrt{2}\,e^{5/2}\sqrt{\log(1 + N / n) / n}$ proved under standard Lean axioms.
   - `PaperLib.Geometry.Convex.Polytope.exists_gluskin_polytope_volume_bound`: $\mathbb{R}^n$
     corollary with explicit universal constant $C > 0$.

## References

* E. D. Gluskin, "Extremal properties of orthogonal parallelepipeds and their applications to the
  geometry of Banach spaces", *Mat. Sb. (N.S.)* **136(178)** (1988), no. 1, 85–96 /
  *Math. USSR-Sb.* **64** (1989), no. 1, 85–96, DOI `10.1070/SM1989v064n01ABEH003295`.
* Z. Šidák, "Rectangular confidence regions for the means of multivariate normal distributions",
  *J. Amer. Statist. Assoc.* **62** (1967), no. 318, 626–633,
  DOI `10.1080/01621459.1967.10482935`.
* S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis, Part I*,
  Math. Surveys Monogr. **202**, Amer. Math. Soc., 2015, DOI `10.1090/surv/202`.
* R. Vershynin, *High-Dimensional Probability*, Cambridge Univ. Press, 2018,
  ISBN 978-1-108-41519-4, DOI `10.1017/9781108231596`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Polytope

/-! ### 1. Gaussian Tail, Exponential, and Unit-Ball Volume Estimates -/

section AnalyticLemmas

private lemma integrable_gaussianPDFReal_zero_one :
    Integrable (gaussianPDFReal 0 1) volume := by
  have hdef : gaussianPDFReal 0 1 = fun s : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
    ext s
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
    congr 2
    ring
  rw [hdef]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

private lemma setIntegral_Ioi_gaussianPDFReal_zero :
    ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
  have hint : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal_zero_one
  have heven : ∀ u : ℝ, gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := fun u ↦ by
    simp [gaussianPDFReal_def]
  have hIio : ∫ u in Iio (0 : ℝ), gaussianPDFReal 0 1 u =
      ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext u; simp
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    calc ∫ u in Iio (0 : ℝ), gaussianPDFReal 0 1 u
        = ∫ u in (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ), gaussianPDFReal 0 1 (-u) :=
            (hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
              (gaussianPDFReal 0 1) (Iio 0)).symm
      _ = ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
            rw [hpre]
            refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ heven u
  have huniv : ∫ u : ℝ, gaussianPDFReal 0 1 u = 1 :=
    integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hsplit : ∫ u : ℝ, gaussianPDFReal 0 1 u =
      (∫ u in Iio (0 : ℝ), gaussianPDFReal 0 1 u) +
        (∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u) := by
    have hcompl : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext u
      simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, ne_iff_lt_or_gt.mp⟩
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1 h2
    have hzero : ∫ u in ({(0 : ℝ)} : Set ℝ), gaussianPDFReal 0 1 u = 0 := by
      rw [Measure.restrict_eq_zero.mpr (measure_singleton 0), integral_zero_measure]
    have hsc := setIntegral_compl (measurableSet_singleton (0 : ℝ)) hint
    rw [hzero, sub_zero] at hsc
    rw [← hsc, ← hcompl,
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  linarith

/-- **Standard one-dimensional Gaussian tail bound (upper tail)**: for every $t \ge 0$,
$\gamma_1(\{s \in \mathbb{R} : |s| > t\}) \le e^{-t^2 / 2}$. -/
theorem gaussianReal_abs_gt_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {s : ℝ | t < |s|} ≤ Real.exp (-t ^ 2 / 2) := by
  have hset : {s : ℝ | t < |s|} = Iio (-t) ∪ Ioi t := by
    ext s
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    rw [or_comm, lt_neg]
  have hdisj : Disjoint (Iio (-t)) (Ioi t) :=
    Set.disjoint_left.mpr fun s h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  have hint : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal_zero_one
  have hIio_eq : (gaussianReal 0 1).real (Iio (-t)) = (gaussianReal 0 1).real (Ioi t) := by
    rw [Measure.real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      gaussianReal_apply_eq_integral 0 one_ne_zero]
    congr 2
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-t) = Ioi t := by
      ext s; simp only [mem_preimage, mem_Iio, mem_Ioi, neg_lt_neg_iff]
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    calc ∫ s in Iio (-t), gaussianPDFReal 0 1 s
        = ∫ s in (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-t), gaussianPDFReal 0 1 (-s) :=
            (hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
              (gaussianPDFReal 0 1) (Iio (-t))).symm
      _ = ∫ s in Ioi t, gaussianPDFReal 0 1 s := by
            rw [hpre]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            simp [gaussianPDFReal_def]
  have htrans : ∫ s in Ioi t, gaussianPDFReal 0 1 s =
      ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) := by
    have hpre : (t + ·) ⁻¹' Ioi t = Ioi (0 : ℝ) := by
      ext u; simp only [mem_preimage, mem_Ioi, lt_add_iff_pos_right]
    have hmp : MeasurePreserving (t + ·) volume volume :=
      measurePreserving_add_left volume t
    calc ∫ s in Ioi t, gaussianPDFReal 0 1 s
        = ∫ u in (t + ·) ⁻¹' Ioi t, gaussianPDFReal 0 1 (t + u) :=
            (hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft t)
              (gaussianPDFReal 0 1) (Ioi t)).symm
      _ = ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) := by rw [hpre]
  have hint_shift : IntegrableOn (fun u : ℝ ↦ gaussianPDFReal 0 1 (t + u)) (Ioi 0) volume :=
    (hint.comp_add_left t).integrableOn
  have hbound : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) ≤
      Real.exp (-t ^ 2 / 2) * ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_shift (hint.integrableOn.const_mul _) measurableSet_Ioi
      fun u hu ↦ ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (t + u) ^ 2 ≥ t ^ 2 + u ^ 2 := by nlinarith
    linarith
  rw [hset, measureReal_union hdisj measurableSet_Ioi, hIio_eq]
  have hreal_Ioi : (gaussianReal 0 1).real (Ioi t) = ∫ s in Ioi t, gaussianPDFReal 0 1 s := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  rw [hreal_Ioi, htrans]
  have hhalf := setIntegral_Ioi_gaussianPDFReal_zero
  rw [hhalf] at hbound
  linarith

/-- **Standard one-dimensional Gaussian tail bound (complement lower bound)**: for every $t \ge 0$,
$\gamma_1(\{s \in \mathbb{R} : |s| \le t\}) \ge 1 - e^{-t^2 / 2}$. -/
theorem gaussianReal_abs_le_ge {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t ^ 2 / 2) ≤ (gaussianReal 0 1).real {s : ℝ | |s| ≤ t} := by
  have hcompl : {s : ℝ | |s| ≤ t} = ({s : ℝ | t < |s|})ᶜ := by
    ext s; simp [not_lt]
  have hm : MeasurableSet {s : ℝ | t < |s|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable)
  rw [hcompl, measureReal_compl hm]
  simp only [probReal_univ]
  linarith [gaussianReal_abs_gt_le ht]

/-- **Exponential lower bound on `[0, 1/2]`**: for every $u \in [0, 1/2]$, $1 - u \ge e^{-2u}$. -/
theorem one_sub_ge_exp_neg_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  let g : ℝ → ℝ := fun v ↦ (1 - v) * Real.exp (2 * v)
  have hderiv : ∀ v ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt g ((1 - 2 * v) * Real.exp (2 * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := (hasDerivAt_id v).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * v) * 2) v := by
      simpa using ((hasDerivAt_id' v).const_mul 2).exp
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v ↦ (1 - 2 * v) * Real.exp (2 * v))
      (convex_Icc 0 (1 / 2)) (by fun_prop) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (hderiv v (Ioo_subset_Icc_self hv)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv1 : 0 ≤ 1 - 2 * v := by linarith [hv.2]
      exact mul_nonneg hv1 (Real.exp_pos _).le
  have hgu : 1 ≤ g u := by
    have h0 := hmono (left_mem_Icc.mpr (by norm_num)) ⟨hu0, hu1⟩ hu0
    simpa [g] using h0
  calc Real.exp (-2 * u)
      = 1 * Real.exp (-2 * u) := (one_mul _).symm
    _ ≤ g u * Real.exp (-2 * u) := mul_le_mul_of_nonneg_right hgu (Real.exp_pos _).le
    _ = 1 - u := by
        dsimp only [g]
        rw [mul_assoc, ← Real.exp_add]
        simp

/-- **Unit-ball volume positivity**: in any finite-dimensional real inner product space $E$,
$\mathrm{Vol}_E(B_E) > 0$. -/
theorem volume_real_closedBall_one_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < volume.real (Metric.closedBall (0 : E) 1) := by
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    Metric.isBounded_closedBall.measure_lt_top.ne

/-- **Upper bound on the unit-ball volume**: for $\dim_{\mathbb{R}} E = n \ge 1$,
$\mathrm{Vol}_E(B_E) \le (\sqrt{2\pi e} / \sqrt{n})^n$. -/
theorem volume_real_closedBall_one_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ Module.finrank ℝ E) :
    volume.real (Metric.closedBall (0 : E) 1) ≤
      (√(2 * π * Real.exp 1) / √(Module.finrank ℝ E : ℝ)) ^ (Module.finrank ℝ E) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set r : ℝ := √(n : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hball_smul : Metric.closedBall (0 : E) r = r • Metric.closedBall (0 : E) 1 := by
    ext y
    simp only [mem_closedBall, dist_zero_right, mem_smul_set]
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_le_iff₀ hr_pos).mpr (by simpa using hy)
      · rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le hz
  have hvol_scale : volume (Metric.closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.closedBall (0 : E) 1) := by
    rw [hball_smul, Measure.addHaar_smul_of_nonneg volume hr_pos.le]
  have hdens := TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hbound_ennreal :
      ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) *
          volume (Metric.closedBall (0 : E) r) ≤
        stdGaussian E (Metric.closedBall (0 : E) r) := by
    rw [hdens, withDensity_apply _ measurableSet_closedBall]
    calc ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) *
          volume (Metric.closedBall (0 : E) r)
        = ∫⁻ _ in Metric.closedBall (0 : E) r,
            ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.closedBall (0 : E) r,
            ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) ∂volume := by
            refine setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_
            refine ENNReal.ofReal_le_ofReal ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hny : ‖y‖ ^ 2 ≤ n := by
              have hy' : ‖y‖ ≤ √(n : ℝ) := by simpa [r] using hy
              calc ‖y‖ ^ 2 ≤ (√(n : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg y) hy' 2
                _ = n := Real.sq_sqrt hn_pos.le
            linarith
  have hle_one : stdGaussian E (Metric.closedBall (0 : E) r) ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq measure_univ
  have hreal_ineq : (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2) *
      (r ^ n * volume.real (Metric.closedBall (0 : E) 1)) ≤ 1 := by
    have hcomp := hbound_ennreal.trans hle_one
    rw [hvol_scale, ← mul_assoc] at hcomp
    have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hcomp
    have hfin : volume (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
      Metric.isBounded_closedBall.measure_lt_top.ne
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _),
      ENNReal.toReal_one, ← measureReal_def] at htoReal
    simpa [mul_assoc] using htoReal
  have hfactor : (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2) * r ^ n =
      ((√(2 * π * Real.exp 1) / r) ^ n)⁻¹ := by
    have h2pi_pos : 0 < 2 * π := by positivity
    have h1 : (√(2 * π * Real.exp 1)) ^ n =
        (2 * π) ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast (√(2 * π * Real.exp 1)) n,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.mul_rpow h2pi_pos.le (Real.exp_pos 1).le, Real.exp_one_rpow]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [div_pow, inv_div, div_eq_mul_inv (r ^ n), h1, mul_inv,
      ← Real.rpow_neg h2pi_pos.le, ← Real.exp_neg, neg_div]
    ring_nf
  rw [← mul_assoc, hfactor] at hreal_ineq
  have hpow_pos : 0 < (√(2 * π * Real.exp 1) / r) ^ n := by positivity
  calc volume.real (Metric.closedBall (0 : E) 1)
      = (√(2 * π * Real.exp 1) / r) ^ n *
          (((√(2 * π * Real.exp 1) / r) ^ n)⁻¹ * volume.real (Metric.closedBall (0 : E) 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
    _ ≤ (√(2 * π * Real.exp 1) / r) ^ n * 1 :=
          mul_le_mul_of_nonneg_left hreal_ineq hpow_pos.le
    _ = (√(2 * π * Real.exp 1) / √(n : ℝ)) ^ n := by rw [mul_one]

/-- **Upper bound on the unit-ball volume radius**: for $\dim_{\mathbb{R}} E = n \ge 1$,
$\mathrm{Vol}_E(B_E)^{1/n} \le \sqrt{2\pi e} / \sqrt{n}$. -/
theorem volume_real_closedBall_one_rpow_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ Module.finrank ℝ E) :
    volume.real (Metric.closedBall (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      √(2 * π * Real.exp 1) / √(Module.finrank ℝ E : ℝ) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle := volume_real_closedBall_one_le (E := E) hn
  have hrhs_nn : 0 ≤ √(2 * π * Real.exp 1) / √(n : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow measureReal_nonneg hle (inv_nonneg.mpr hn_pos.le)
  rwa [← Real.rpow_natCast (√(2 * π * Real.exp 1) / √(n : ℝ)) n,
    ← Real.rpow_mul hrhs_nn, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hrpow

end AnalyticLemmas

/-! ### 2. Symmetric Polytope Polarity and Gaussian Measure Lower Bound -/

section PolarAndGaussian

/-- Monotonicity of convex hull: $\mathrm{conv}\{x_i : i \in \iota\} \subseteq
\mathrm{conv}\{\pm x_i : i \in \iota\}$. -/
theorem convexHull_range_subset_symm {E ι : Type*} [AddCommGroup E] [Module ℝ E] (x : ι → E) :
    convexHull ℝ (Set.range x) ⊆ convexHull ℝ (Set.range x ∪ -Set.range x) :=
  convexHull_mono subset_union_left

/-- Nonemptiness of the symmetric polytope $\mathrm{conv}\{\pm x_i : i \in \iota\}$ for a
nonempty index set $\iota$. -/
theorem convexHull_symm_nonempty {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Nonempty ι]
    (x : ι → E) :
    (convexHull ℝ (Set.range x ∪ -Set.range x)).Nonempty :=
  ((Set.range_nonempty x).mono subset_union_left).convexHull

/-- Compactness of $\mathrm{conv}\{\pm x_i : i \in \iota\}$ in a finite-dimensional real normed
space for a finite index set $\iota$. -/
theorem isCompact_convexHull_symm {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] (x : ι → E) :
    IsCompact (convexHull ℝ (Set.range x ∪ -Set.range x)) :=
  ((Set.finite_range x).union (Set.finite_range x).neg).isCompact.convexHull

/-- Origin symmetry of $\mathrm{conv}\{\pm x_i : i \in \iota\}$: $-K = K$. -/
theorem neg_convexHull_symm {E ι : Type*} [AddCommGroup E] [Module ℝ E] (x : ι → E) :
    -(convexHull ℝ (Set.range x ∪ -Set.range x)) = convexHull ℝ (Set.range x ∪ -Set.range x) := by
  rw [← convexHull_neg]
  congr 1
  ext z
  simp only [Set.mem_neg, mem_union, neg_neg]
  tauto

/-- Explicit slab characterization of the one-sided polar of
$K = \mathrm{conv}\{\pm x_i : i \in \iota\}$:
$K^\circ = \{y \in E : \forall i \in \iota,\; |\langle x_i, y \rangle| \le 1\}$. -/
theorem oneSidedPolar_convexHull_symm {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ι → E) :
    InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range x ∪ -Set.range x)) =
      {y : E | ∀ i : ι, |⟪x i, y⟫_ℝ| ≤ 1} := by
  rw [InnerProductSpace.oneSidedPolar_convexHull]
  ext y
  simp only [InnerProductSpace.mem_oneSidedPolar, mem_union, mem_range, Set.mem_neg,
    mem_ofPred_eq]
  constructor
  · intro hy i
    rw [abs_le]
    refine ⟨?_, hy (x i) (Or.inl ⟨i, rfl⟩)⟩
    have hneg := hy (-x i) (Or.inr ⟨i, (neg_neg (x i)).symm⟩)
    rw [inner_neg_left] at hneg
    linarith
  · rintro hy z (⟨i, rfl⟩ | ⟨i, hi⟩)
    · exact (abs_le.mp (hy i)).2
    · have h1 := (abs_le.mp (hy i)).1
      have hzx : z = -x i := neg_eq_iff_eq_neg.mp hi.symm
      rw [hzx, inner_neg_left]
      linarith

/-- Positive dilation of the one-sided polar of $K = \mathrm{conv}\{\pm x_i : i \in \iota\}$:
for $t > 0$, $t K^\circ = \{y \in E : \forall i \in \iota,\; |\langle x_i, y \rangle| \le t\}$. -/
theorem smul_oneSidedPolar_convexHull_symm {E ι : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ι → E) {t : ℝ} (ht : 0 < t) :
    t • InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range x ∪ -Set.range x)) =
      {y : E | ∀ i : ι, |⟪x i, y⟫_ℝ| ≤ t} := by
  rw [oneSidedPolar_convexHull_symm]
  ext y
  simp only [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_ofPred_eq, inner_smul_right,
    abs_mul, abs_of_pos (inv_pos.mpr ht)]
  refine forall_congr' fun i ↦ ?_
  rw [inv_mul_le_iff₀ ht, mul_one]

/-- **Positive measure forces the origin into the interior**: if $\mu$ is an additive Haar
measure on a finite-dimensional real normed space $E$ and $K \subseteq E$ is a nonempty convex
origin-symmetric set ($-K = K$) with $\mu(K) > 0$, then $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_of_convex_neg_eq_of_measure_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : Set E} (hK_ne : K.Nonempty)
    (hK_conv : Convex ℝ K) (hK_symm : -K = K) (hK_pos : 0 < μ K) :
    (0 : E) ∈ interior K := by
  obtain ⟨p, hp⟩ := hK_ne
  have hint_ne : (interior K).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hspan_ne_top : affineSpan ℝ K ≠ ⊤ := by
      intro htop
      exact absurd (hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
        (by simp [h_empty])
    let W : Submodule ℝ E := (affineSpan ℝ K).direction
    have hW_ne_top : W ≠ ⊤ := fun hW ↦ hspan_ne_top (by
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, subset_affineSpan ℝ K hp⟩]
      exact hW)
    have hsub : K ⊆ (fun x ↦ p + x) '' (W : Set E) := by
      intro q hq
      refine ⟨q - p, ?_, by simp⟩
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hq)
        (subset_affineSpan ℝ K hp)
    have hW0 : μ (W : Set E) = 0 := Measure.addHaar_submodule μ W hW_ne_top
    have himg_eq : (fun x ↦ p + x) '' (W : Set E) = (fun y ↦ -p + y) ⁻¹' (W : Set E) := by
      ext y; simp
    have himg0 : μ ((fun x ↦ p + x) '' (W : Set E)) = 0 := by
      rw [himg_eq, (measurePreserving_add_left μ (-p)).measure_preimage
        W.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
      exact hW0
    exact hK_pos.ne' (measure_mono_null hsub himg0)
  obtain ⟨y, hy⟩ := hint_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hrK : Metric.ball y r ⊆ K := hr_sub.trans interior_subset
  have hneg_ball : Metric.ball (-y) r ⊆ K := by
    intro w hw
    have hneg_w : -w ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, show -w - y = -(y + w) by abel, norm_neg, add_comm]
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hmem : -w ∈ K := hrK hneg_w
    have hw_neg : w ∈ -K := by simpa [Set.mem_neg] using hmem
    rwa [hK_symm] at hw_neg
  have h0_ball : Metric.ball (0 : E) r ⊆ K := by
    intro z hz
    have hz1 : y + z ∈ Metric.ball y r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz2 : -y + z ∈ Metric.ball (-y) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hmid : (1 / 2 : ℝ) • (y + z) + (1 / 2 : ℝ) • (-y + z) ∈ K :=
      hK_conv (hrK hz1) (hneg_ball hz2) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • (y + z) + (1 / 2 : ℝ) • (-y + z) = z := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, ← smul_add]
      norm_num
    rwa [hcomb] at hmid
  have h0_int : (0 : E) ∈ interior (Metric.ball (0 : E) r) := by
    rw [isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr_pos
  exact interior_mono h0_ball h0_int

/-- **Gaussian lower bound on the polar polytope**: for a finite-dimensional real inner product
space $E$, $N \ge 1$, unit vectors $x_1, \dots, x_N \in S_E$, and $t \ge 0$,
$\gamma_E(\{y \in E : \forall i,\; |\langle x_i, y \rangle| \le t\}) \ge (1 - e^{-t^2 / 2})^N$. -/
theorem stdGaussian_real_abs_inner_le_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (x : Fin N → E) (hx : ∀ i, ‖x i‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 - Real.exp (-t ^ 2 / 2)) ^ N ≤
      (stdGaussian E).real {y : E | ∀ i : Fin N, |⟪x i, y⟫_ℝ| ≤ t} := by
  set n : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let L : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, b j⟫_ℝ
  let T : E →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    L.toEuclideanLin.toContinuousLinearMap.comp b.repr.toContinuousLinearMap
  have hT_apply : ∀ y : E, ∀ i : Fin N, T y i = ⟪x i, y⟫_ℝ := by
    intro y i
    change (L.toEuclideanLin (b.repr y)) i = ⟪x i, y⟫_ℝ
    rw [Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply,
      OrthonormalBasis.repr_apply_apply]
    simpa [mul_comm] using b.sum_inner_mul_inner (x i) y
  have hmap_repr : (stdGaussian E).map b.repr = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    stdGaussian_map b.repr
  have hmap_T : (stdGaussian E).map T = multivariateGaussian 0 (L * L.transpose) := by
    have hT_eq : (T : E → EuclideanSpace ℝ (Fin N)) =
        (fun z : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin z + 0) ∘ b.repr := by
      ext y i; simp [T]
    rw [hT_eq, ← Measure.map_map (by fun_prop) b.repr.continuous.measurable, hmap_repr,
      ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0
        (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)) L 0]
    simp
  have hPSD : (L * L.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose L
  have hdiag : ∀ i : Fin N, (L * L.transpose) i i = 1 := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply, ← sq]
    rw [b.sum_sq_inner_left (x i), hx i, one_pow]
  have hsidak := ProbabilityTheory.sidak_multivariateGaussian (L * L.transpose) hPSD
    (fun _ ↦ t) (fun _ ↦ ht)
  have hprod : (1 - Real.exp (-t ^ 2 / 2)) ^ N ≤
      ∏ i : Fin N, (gaussianReal 0 ((L * L.transpose) i i).toNNReal).real {s : ℝ | |s| ≤ t} := by
    calc (1 - Real.exp (-t ^ 2 / 2)) ^ N
        = ∏ _i : Fin N, (1 - Real.exp (-t ^ 2 / 2)) := by
            simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin N,
            (gaussianReal 0 ((L * L.transpose) i i).toNNReal).real {s : ℝ | |s| ≤ t} := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ ?_) (fun i _ ↦ ?_)
            · have : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
                nlinarith [sq_nonneg t])
              linarith
            · rw [hdiag i, Real.toNNReal_one]
              exact gaussianReal_abs_le_ge ht
  have hpre : {y : E | ∀ i : Fin N, |⟪x i, y⟫_ℝ| ≤ t} =
      T ⁻¹' {w : EuclideanSpace ℝ (Fin N) | ∀ i, |w i| ≤ t} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, hT_apply]
  have hm_rect : MeasurableSet {w : EuclideanSpace ℝ (Fin N) | ∀ i, |w i| ≤ t} := by
    have heq : {w : EuclideanSpace ℝ (Fin N) | ∀ i, |w i| ≤ t} =
        ⋂ i : Fin N, {w : EuclideanSpace ℝ (Fin N) | |w i| ≤ t} := by
      ext w; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
      continuous_const).measurableSet
  have hmeasure_eq : (multivariateGaussian 0 (L * L.transpose)).real
      {w : EuclideanSpace ℝ (Fin N) | ∀ i, |w i| ≤ t} =
      (stdGaussian E).real {y : E | ∀ i : Fin N, |⟪x i, y⟫_ℝ| ≤ t} := by
    rw [← hmap_T, hpre, Measure.real, Measure.real,
      Measure.map_apply T.continuous.measurable hm_rect]
  exact hprod.trans (hsidak.trans_eq hmeasure_eq)

/-- **Volume lower bound on the polar polytope**: for $\dim_{\mathbb{R}} E = n$,
unit vectors $x_1, \dots, x_N \in S_E$, $t > 0$, and $0 \in \mathrm{int}(K)$,
$\mathrm{Vol}_E(K^\circ) \ge (2\pi)^{n/2} t^{-n} (1 - e^{-t^2 / 2})^N$. -/
theorem volume_real_oneSidedPolar_convexHull_symm_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (x : Fin N → E)
    (hx : ∀ i, ‖x i‖ = 1) {t : ℝ} (ht : 0 < t)
    (hK0 : (0 : E) ∈ interior (convexHull ℝ (Set.range x ∪ -Set.range x))) :
    (2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℤ)) *
        (1 - Real.exp (-t ^ 2 / 2)) ^ N ≤
      volume.real
        (InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range x ∪ -Set.range x))) := by
  set n : ℕ := Module.finrank ℝ E
  set Kset : Set E := convexHull ℝ (Set.range x ∪ -Set.range x)
  have : Nonempty (Fin N) := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have hrange : Set.range x = ∅ := Set.range_eq_empty x
    dsimp only [Kset] at hK0
    rw [hrange, neg_empty, union_self, convexHull_empty, interior_empty] at hK0
    exact hK0
  let Kbody : ConvexBody E :=
    ⟨Kset, convex_convexHull ℝ _, isCompact_convexHull_symm x, convexHull_symm_nonempty x⟩
  have hKpolar_comp : IsCompact (InnerProductSpace.oneSidedPolar Kset) :=
    Kbody.isCompact_oneSidedPolar hK0
  have htKpolar_comp : IsCompact (t • InnerProductSpace.oneSidedPolar Kset) :=
    hKpolar_comp.smul t
  have hset_eq : {y : E | ∀ i : Fin N, |⟪x i, y⟫_ℝ| ≤ t} =
      t • InnerProductSpace.oneSidedPolar Kset :=
    (smul_oneSidedPolar_convexHull_symm x ht).symm
  have hgauss_lb := stdGaussian_real_abs_inner_le_ge x hx ht.le
  rw [hset_eq] at hgauss_lb
  have hdens := TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hgauss_ub_ennreal : stdGaussian E (t • InnerProductSpace.oneSidedPolar Kset) ≤
      ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2)) *
        volume (t • InnerProductSpace.oneSidedPolar Kset) := by
    rw [hdens, withDensity_apply _ htKpolar_comp.measurableSet]
    calc ∫⁻ y in t • InnerProductSpace.oneSidedPolar Kset,
          ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) ∂volume
        ≤ ∫⁻ _ in t • InnerProductSpace.oneSidedPolar Kset,
            ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2)) ∂volume := by
          refine setLIntegral_mono' htKpolar_comp.measurableSet fun y _ ↦
            ENNReal.ofReal_le_ofReal ?_
          have hexp : Real.exp (-‖y‖ ^ 2 / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg ‖y‖)) (by norm_num))
          exact mul_le_of_le_one_right (by positivity) hexp
      _ = ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2)) *
            volume (t • InnerProductSpace.oneSidedPolar Kset) := by
          rw [setLIntegral_const]
  have hvol_smul : volume.real (t • InnerProductSpace.oneSidedPolar Kset) =
      t ^ n * volume.real (InnerProductSpace.oneSidedPolar Kset) := by
    rw [Measure.real, Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _), ← Measure.real]
  have hfin : volume (t • InnerProductSpace.oneSidedPolar Kset) ≠ ⊤ :=
    htKpolar_comp.measure_lt_top.ne
  have hgauss_ub : (stdGaussian E).real (t • InnerProductSpace.oneSidedPolar Kset) ≤
      (2 * π) ^ (-(n : ℝ) / 2) * (t ^ n * volume.real (InnerProductSpace.oneSidedPolar Kset)) := by
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      hgauss_ub_ennreal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real,
      ← Measure.real, hvol_smul] at htoReal
    exact htoReal
  have hcombined := hgauss_lb.trans hgauss_ub
  have hscale_pos : 0 < (2 * π) ^ (-(n : ℝ) / 2) * t ^ n := by positivity
  have hinv : ((2 * π) ^ (-(n : ℝ) / 2) * t ^ n)⁻¹ =
      (2 * π) ^ ((n : ℝ) / 2) * t ^ (-(n : ℤ)) := by
    rw [mul_inv, ← Real.rpow_neg (by positivity), zpow_neg, zpow_natCast]
    ring_nf
  calc (2 * π) ^ ((n : ℝ) / 2) * t ^ (-(n : ℤ)) * (1 - Real.exp (-t ^ 2 / 2)) ^ N
      = ((2 * π) ^ (-(n : ℝ) / 2) * t ^ n)⁻¹ * (1 - Real.exp (-t ^ 2 / 2)) ^ N := by
          rw [hinv]
    _ ≤ ((2 * π) ^ (-(n : ℝ) / 2) * t ^ n)⁻¹ *
          ((2 * π) ^ (-(n : ℝ) / 2) *
            (t ^ n * volume.real (InnerProductSpace.oneSidedPolar Kset))) :=
          mul_le_mul_of_nonneg_left hcombined (inv_nonneg.mpr hscale_pos.le)
    _ = ((2 * π) ^ (-(n : ℝ) / 2) * t ^ n)⁻¹ * ((2 * π) ^ (-(n : ℝ) / 2) * t ^ n) *
          volume.real (InnerProductSpace.oneSidedPolar Kset) := by ring
    _ = volume.real (InnerProductSpace.oneSidedPolar Kset) := by
          rw [inv_mul_cancel₀ hscale_pos.ne', one_mul]

end PolarAndGaussian

/-! ### 3. Gluskin's Polytope Volume Estimate and Boundary Witnesses -/

section MainTheorems

/-- **Gluskin's polytope volume estimate with explicit constant**: for any finite-dimensional
real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E \ge 1$, any finite nonempty
index set $\iota$ of cardinality $N = |\iota| \ge 1$, and any unit vectors $x : \iota \to E$,
setting $P = \mathrm{conv}\{x_i : i \in \iota\}$ and $K = \mathrm{conv}\{\pm x_i : i \in \iota\}$,
\[
  \left(\frac{\mathrm{Vol}_E(P)}{\mathrm{Vol}_E(B_E)}\right)^{1/n}
  \le \left(\frac{\mathrm{Vol}_E(K)}{\mathrm{Vol}_E(B_E)}\right)^{1/n}
  \le \sqrt{2}\,e^{5/2} \sqrt{\frac{\log(1 + N / n)}{n}}.
\] -/
theorem volume_real_convexHull_div_closedBall_rpow_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] (hn : 1 ≤ Module.finrank ℝ E) (x : ι → E)
    (hx : ∀ i, ‖x i‖ = 1) :
    (volume.real (convexHull ℝ (Set.range x)) /
        volume.real (Metric.closedBall (0 : E) 1)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      (volume.real (convexHull ℝ (Set.range x ∪ -Set.range x)) /
        volume.real (Metric.closedBall (0 : E) 1)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ∧
    (volume.real (convexHull ℝ (Set.range x ∪ -Set.range x)) /
        volume.real (Metric.closedBall (0 : E) 1)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      √2 * Real.exp (5 / 2 : ℝ) *
        √(Real.log (1 + (Fintype.card ι : ℝ) / (Module.finrank ℝ E : ℝ)) /
          (Module.finrank ℝ E : ℝ)) := by
  set n : ℕ := Module.finrank ℝ E
  set N : ℕ := Fintype.card ι
  set P : Set E := convexHull ℝ (Set.range x)
  set K : Set E := convexHull ℝ (Set.range x ∪ -Set.range x)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    volume_real_closedBall_one_pos
  have hK_comp : IsCompact K := isCompact_convexHull_symm x
  have hPK : P ⊆ K := convexHull_range_subset_symm x
  have hvol_PK : volume.real P ≤ volume.real K :=
    measureReal_mono hPK hK_comp.measure_lt_top.ne
  have hfirst :
      (volume.real P / volume.real (Metric.closedBall (0 : E) 1)) ^ ((n : ℝ)⁻¹) ≤
        (volume.real K / volume.real (Metric.closedBall (0 : E) 1)) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (div_nonneg measureReal_nonneg hB_pos.le)
      (div_le_div_of_nonneg_right hvol_PK hB_pos.le) (inv_nonneg.mpr hn_pos.le)
  refine ⟨hfirst, ?_⟩
  have hrhs_nn : 0 ≤ √2 * Real.exp (5 / 2 : ℝ) *
      √(Real.log (1 + (N : ℝ) / n) / n) := by positivity
  by_cases hK_zero : volume.real K = 0
  · rw [hK_zero, zero_div, Real.zero_rpow (inv_ne_zero hn_pos.ne')]
    exact hrhs_nn
  · have hK_pos : 0 < volume.real K :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hK_zero)
    have hK_enn_pos : 0 < volume K := by
      by_contra hle
      have h0 : volume K = 0 := le_antisymm (not_lt.mp hle) bot_le
      exact hK_zero (by simp [Measure.real, h0])
    have hn_le_N : n ≤ N := by
      by_contra hlt
      have hN_lt_n : N < n := lt_of_not_ge hlt
      let W : Submodule ℝ E := Submodule.span ℝ (Set.range x)
      have hK_sub_W : K ⊆ (W : Set E) := by
        refine convexHull_min ?_ W.convex
        rintro z (⟨i, rfl⟩ | ⟨i, hi⟩)
        · exact Submodule.subset_span ⟨i, rfl⟩
        · have hzx : z = -x i := neg_eq_iff_eq_neg.mp hi.symm
          rw [hzx]
          exact W.neg_mem (Submodule.subset_span ⟨i, rfl⟩)
      have hW_ne : W ≠ ⊤ := fun htop ↦ by
        have hle : n ≤ N := finrank_le_of_span_eq_top (R := ℝ) htop
        omega
      have hW_zero : volume (W : Set E) = 0 := Measure.addHaar_submodule volume W hW_ne
      have hK_enn_zero : volume K = 0 := measure_mono_null hK_sub_W hW_zero
      exact hK_enn_pos.ne' hK_enn_zero
    have hK0 : (0 : E) ∈ interior K :=
      zero_mem_interior_of_convex_neg_eq_of_measure_pos (convexHull_symm_nonempty x)
        (convex_convexHull ℝ _) (neg_convexHull_symm x) hK_enn_pos
    let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
    let x' : Fin N → E := x ∘ e
    have hx' : ∀ j : Fin N, ‖x' j‖ = 1 := fun j ↦ hx (e j)
    have hrange_eq : Set.range x' = Set.range x := e.surjective.range_comp x
    have hK_eq : convexHull ℝ (Set.range x' ∪ -Set.range x') = K := by
      rw [hrange_eq]
    have hK0' : (0 : E) ∈ interior (convexHull ℝ (Set.range x' ∪ -Set.range x')) := by
      rwa [hK_eq]
    set t : ℝ := √(2 * Real.log (1 + (N : ℝ) / n))
    have hratio_ge : (2 : ℝ) ≤ 1 + (N : ℝ) / n := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) / n :=
        (one_le_div hn_pos).mpr (by exact_mod_cast hn_le_N)
      linarith
    have hlog_pos : 0 < Real.log (1 + (N : ℝ) / n) :=
      Real.log_pos (by linarith)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = 2 * Real.log (1 + (N : ℝ) / n) :=
      Real.sq_sqrt (by positivity)
    set u : ℝ := Real.exp (-t ^ 2 / 2)
    have hu_eq : u = (1 + (N : ℝ) / n)⁻¹ := by
      dsimp only [u]
      rw [ht_sq, show -(2 * Real.log (1 + (N : ℝ) / n)) / 2 = -Real.log (1 + (N : ℝ) / n) by ring,
        Real.exp_neg, Real.exp_log (by linarith)]
    have hu0 : 0 ≤ u := (Real.exp_pos _).le
    have hu1 : u ≤ 1 / 2 := by
      rw [hu_eq, inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hone_sub : Real.exp (-2 * u) ≤ 1 - u := one_sub_ge_exp_neg_two_mul hu0 hu1
    have huN_le : u * N ≤ n := by
      rw [hu_eq, one_add_div hn_pos.ne', inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hexp_pow : Real.exp (-2 * (n : ℝ)) ≤ (1 - u) ^ N := by
      calc Real.exp (-2 * (n : ℝ))
          ≤ Real.exp (-2 * (u * N)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-2 * u)) ^ N := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ (1 - u) ^ N := pow_le_pow_left₀ (Real.exp_pos _).le hone_sub N
    have hpolar_lb_aux :=
      volume_real_oneSidedPolar_convexHull_symm_ge x' hx' ht_pos hK0'
    rw [hK_eq] at hpolar_lb_aux
    have hpolar_lb : (√(2 * π) / (Real.exp 2 * t)) ^ n ≤
        volume.real (InnerProductSpace.oneSidedPolar K) := by
      have hcoeff : (√(2 * π) / (Real.exp 2 * t)) ^ n =
          (2 * π) ^ ((n : ℝ) / 2) * t ^ (-(n : ℤ)) * Real.exp (-2 * (n : ℝ)) := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (√(2 * π)) n, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul, zpow_neg, zpow_natCast]
        have h1 : ((1 / 2 : ℝ) * n) = (n : ℝ) / 2 := by ring
        rw [h1, div_eq_mul_inv, mul_inv, ← Real.exp_neg,
          show -((n : ℝ) * 2) = -2 * (n : ℝ) by ring]
        ring_nf
      rw [hcoeff]
      refine le_trans ?_ hpolar_lb_aux
      refine mul_le_mul_of_nonneg_left hexp_pow (by positivity)
    have hpolar_pos : 0 < (√(2 * π) / (Real.exp 2 * t)) ^ n := by positivity
    let Kbody : ConvexBody E :=
      ⟨K, convex_convexHull ℝ _, hK_comp, convexHull_symm_nonempty x⟩
    have hKbody_symm : Kbody.IsOriginSymmetric := by
      rw [ConvexBody.isOriginSymmetric_iff]
      intro z hz
      change -z ∈ K
      dsimp only [K]
      rw [← neg_convexHull_symm x]
      exact Set.neg_mem_neg.mpr hz
    have hbs := ConvexBody.volume_mul_volume_polarBody_le hKbody_symm hK0
    rw [ConvexBody.coe_polarBody] at hbs
    have hprod_le : volume.real K * (√(2 * π) / (Real.exp 2 * t)) ^ n ≤
        volume.real (Metric.closedBall (0 : E) 1) ^ 2 := by
      refine le_trans ?_ hbs
      exact mul_le_mul_of_nonneg_left hpolar_lb measureReal_nonneg
    have hdiv_le : volume.real K / volume.real (Metric.closedBall (0 : E) 1) ≤
        volume.real (Metric.closedBall (0 : E) 1) * (Real.exp 2 * t / √(2 * π)) ^ n := by
      rw [div_le_iff₀ hB_pos]
      have hinv_pow : (Real.exp 2 * t / √(2 * π)) ^ n =
          ((√(2 * π) / (Real.exp 2 * t)) ^ n)⁻¹ := by
        rw [← inv_div (√(2 * π)) (Real.exp 2 * t), inv_pow]
      calc volume.real K
          = (volume.real K * (√(2 * π) / (Real.exp 2 * t)) ^ n) *
              ((√(2 * π) / (Real.exp 2 * t)) ^ n)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hpolar_pos.ne', mul_one]
        _ ≤ volume.real (Metric.closedBall (0 : E) 1) ^ 2 *
              ((√(2 * π) / (Real.exp 2 * t)) ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hpolar_pos.le)
        _ = volume.real (Metric.closedBall (0 : E) 1) *
              (Real.exp 2 * t / √(2 * π)) ^ n * volume.real (Metric.closedBall (0 : E) 1) := by
              rw [hinv_pow]; ring
    have hrpow_le := Real.rpow_le_rpow (div_nonneg measureReal_nonneg hB_pos.le)
      hdiv_le (inv_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow measureReal_nonneg (by positivity),
      ← Real.rpow_natCast (Real.exp 2 * t / √(2 * π)) n,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hrpow_le
    have hball_rpow := volume_real_closedBall_one_rpow_le (E := E) hn
    have hcomb := hrpow_le.trans (mul_le_mul_of_nonneg_right hball_rpow (by positivity))
    have hfinal_eq : √(2 * π * Real.exp 1) / √(n : ℝ) * (Real.exp 2 * t / √(2 * π)) =
        √2 * Real.exp (5 / 2 : ℝ) * √(Real.log (1 + (N : ℝ) / n) / n) := by
      have h2pi_pos : 0 < √(2 * π) := by positivity
      have hsqrt_e : √(Real.exp 1) = Real.exp (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_one_rpow (1 / 2 : ℝ)]
      have hexp_mul : Real.exp (1 / 2 : ℝ) * Real.exp 2 = Real.exp (5 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      have ht_simp : t = √2 * √(Real.log (1 + (N : ℝ) / n)) := by
        dsimp only [t]
        rw [Real.sqrt_mul (by norm_num)]
      rw [Real.sqrt_mul (by positivity), hsqrt_e, ht_simp]
      calc √(2 * π) * Real.exp (1 / 2 : ℝ) / √(n : ℝ) *
            (Real.exp 2 * (√2 * √(Real.log (1 + (N : ℝ) / n))) / √(2 * π))
          = (√(2 * π) / √(2 * π)) * (Real.exp (1 / 2 : ℝ) * Real.exp 2) *
              √2 * (√(Real.log (1 + (N : ℝ) / n)) / √(n : ℝ)) := by ring
        _ = 1 * Real.exp (5 / 2 : ℝ) * √2 * √(Real.log (1 + (N : ℝ) / n) / n) := by
              rw [div_self h2pi_pos.ne', hexp_mul, Real.sqrt_div hlog_pos.le]
        _ = √2 * Real.exp (5 / 2 : ℝ) * √(Real.log (1 + (N : ℝ) / n) / n) := by ring
    exact hcomb.trans_eq hfinal_eq

/-- **Gluskin's polytope volume estimate in $\mathbb{R}^n$**: there exists an absolute constant
$C > 0$ such that for all $n, N \ge 1$ and all unit vectors $x_1, \dots, x_N \in S^{n-1}
\subseteq \mathbb{R}^n$,
\[
  \left(\frac{\mathrm{Vol}_n(\mathrm{conv}\{x_1, \dots, x_N\})}{\mathrm{Vol}_n(B_2^n)}\right)^{1/n}
  \le C \sqrt{\frac{\log(1 + N / n)}{n}}.
\] -/
theorem exists_gluskin_polytope_volume_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin n)), (∀ i, ‖x i‖ = 1) →
        (volume.real (convexHull ℝ (Set.range x)) /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ ((n : ℝ)⁻¹) ≤
          C * √(Real.log (1 + (N : ℝ) / (n : ℝ)) / (n : ℝ)) := by
  refine ⟨√2 * Real.exp (5 / 2 : ℝ), by positivity, fun n N hn hN x hx ↦ ?_⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hmain := volume_real_convexHull_div_closedBall_rpow_le
    (E := EuclideanSpace ℝ (Fin n)) (ι := Fin N) (by rw [hdim]; exact hn) x hx
  have hle := hmain.1.trans hmain.2
  simpa [hdim, Fintype.card_fin] using hle

/- **Boundary witness (1): singleton polytope**: for $n \ge 1$ and $N = 1$ with $x_1 = e_1$,
$P = \{e_1\}$ has $\mathrm{Vol}_n(P) = 0$ and $(\mathrm{Vol}_n(P)/\mathrm{Vol}_n(B_2^n))^{1/n} = 0
< \sqrt{2}\,e^{5/2}\sqrt{\log(1 + 1/n)/n}$. -/
example {n : ℕ} (hn : 1 ≤ n) (e₁ : EuclideanSpace ℝ (Fin n))
    (he₁ : e₁ = EuclideanSpace.single ⟨0, hn⟩ 1) :
    ‖e₁‖ = 1 ∧
      convexHull ℝ (Set.range (fun _ : Fin 1 ↦ e₁)) = {e₁} ∧
      volume.real ({e₁} : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧
      (volume.real ({e₁} : Set (EuclideanSpace ℝ (Fin n))) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ ((n : ℝ)⁻¹) = 0 ∧
      0 < √2 * Real.exp (5 / 2 : ℝ) * √(Real.log (1 + 1 / (n : ℝ)) / (n : ℝ)) := by
  have hnorm : ‖e₁‖ = 1 := by simp [he₁]
  have hconv : convexHull ℝ (Set.range (fun _ : Fin 1 ↦ e₁)) = {e₁} := by
    rw [Set.range_const, convexHull_singleton]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨e₁, 0, fun h ↦ ?_⟩⟩
    have h0 := hnorm
    rw [h, norm_zero] at h0
    norm_num at h0
  have hvol0 : volume.real ({e₁} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    simp [Measure.real]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow0 : (volume.real ({e₁} : Set (EuclideanSpace ℝ (Fin n))) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ ((n : ℝ)⁻¹) = 0 := by
    rw [hvol0, zero_div, Real.zero_rpow (inv_ne_zero hn_pos.ne')]
  have hlog : 0 < Real.log (1 + 1 / (n : ℝ)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  exact ⟨hnorm, hconv, hvol0, hpow0, by positivity⟩

/- **Boundary witness (2): one-dimensional full interval**: for $n = 1$ and $N = 2$ with
$x_1 = 1$, $x_2 = -1$, $P = B_2^1$ satisfies $(\mathrm{Vol}_1(P)/\mathrm{Vol}_1(B_2^1))^{1/1} = 1 <
\sqrt{2}\,e^{5/2}\sqrt{\log 3}$. -/
example (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (hx_def : x = ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)]) :
    (∀ i, ‖x i‖ = 1) ∧
      convexHull ℝ (Set.range x) = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      (volume.real (convexHull ℝ (Set.range x)) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ^ ((1 : ℝ)⁻¹) = 1 ∧
      1 < √2 * Real.exp (5 / 2 : ℝ) * √(Real.log 3) := by
  have hx : ∀ i : Fin 2, ‖x i‖ = 1 := by
    intro i
    fin_cases i <;> simp [hx_def]
  have hconv : convexHull ℝ (Set.range x) = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    apply Subset.antisymm
    · refine convexHull_min ?_ (convex_closedBall 0 1)
      rintro z ⟨i, rfl⟩
      rw [mem_closedBall_zero_iff, hx i]
    · intro z hz
      have hzv : |z 0| ≤ 1 := by
        simpa [EuclideanSpace.norm_eq] using hz
      have ht0 : 0 ≤ (1 + z 0) / 2 := by linarith [abs_le.mp hzv]
      have ht1 : 0 ≤ (1 - z 0) / 2 := by linarith [abs_le.mp hzv]
      have hsum : (1 + z 0) / 2 + (1 - z 0) / 2 = 1 := by ring
      have hcomb : ((1 + z 0) / 2) • x 0 + ((1 - z 0) / 2) • x 1 = z := by
        ext i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        simp only [hx_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true]
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (Set.range x)) (subset_convexHull ℝ _ ⟨0, rfl⟩)
        (subset_convexHull ℝ _ ⟨1, rfl⟩) ht0 ht1 hsum
  have hB_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    volume_real_closedBall_one_pos
  have hratio : (volume.real (convexHull ℝ (Set.range x)) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ^ ((1 : ℝ)⁻¹) = 1 := by
    rw [hconv, div_self hB_pos.ne', Real.one_rpow]
  have hrhs_gt : 1 < √2 * Real.exp (5 / 2 : ℝ) * √(Real.log 3) := by
    have hlog3 : 1 < Real.log 3 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    have hsqrt_log3 : 1 < √(Real.log 3) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hlog3
    have hsqrt2 : 1 < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hexp52 : 1 < Real.exp (5 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    have h12 : 1 < √2 * Real.exp (5 / 2 : ℝ) := by nlinarith
    nlinarith
  exact ⟨hx, hconv, hratio, hrhs_gt⟩

/- **Boundary witness (3): standard cross-polytope**: for $n \ge 1$ and $N = n$ with the
standard orthonormal basis $x_i = e_i$, $K = \mathrm{conv}\{\pm e_1, \dots, \pm e_n\}$ contains
$\overline{B}(0, n^{-1/2})$ and therefore satisfies $0 \in \mathrm{int}(K)$ and
$\mathrm{Vol}_n(K) > 0$. -/
example {n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin n))
    (hx_def : x = fun i ↦ EuclideanSpace.single i 1)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_def : K = convexHull ℝ (Set.range x ∪ -Set.range x)) :
    (∀ i, ‖x i‖ = 1) ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹ ⊆ K ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K ∧
      0 < volume.real K := by
  subst hK_def
  set K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range x ∪ -Set.range x)
  have hx : ∀ i : Fin n, ‖x i‖ = 1 := fun i ↦ by simp [hx_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹ ⊆ K := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hsum_abs : ∑ i : Fin n, |z i| ≤ 1 := by
      have hcs : ∑ i : Fin n, |z i| * (1 : ℝ) ≤
          √(∑ i : Fin n, |z i| ^ 2) * √(∑ _i : Fin n, (1 : ℝ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |z i|) (fun _ ↦ 1)
      have hnorm_sq : √(∑ i : Fin n, |z i| ^ 2) = ‖z‖ := by
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
      have hones : √(∑ _i : Fin n, (1 : ℝ) ^ 2) = √(n : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hnorm_sq, hones] at hcs
      calc ∑ i : Fin n, |z i|
          = ∑ i : Fin n, |z i| * 1 := by simp
        _ ≤ ‖z‖ * √(n : ℝ) := hcs
        _ ≤ (√(n : ℝ))⁻¹ * √(n : ℝ) := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
        _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne'
    let i₀ : Fin n := ⟨0, hn⟩
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
      have hmid : (1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • (-x i₀) = 0 := by
        rw [← smul_add, add_neg_cancel, smul_zero]
      rw [← hmid]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Or.inl ⟨i₀, rfl⟩))
        (subset_convexHull ℝ _ (Or.inr ⟨i₀, (neg_neg (x i₀)).symm⟩))
        (by norm_num) (by norm_num) (by norm_num)
    let t₀ : ℝ := 1 - ∑ i : Fin n, |z i|
    let s : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if 0 ≤ z i then x i else -x i
    have hs_mem : ∀ i : Fin n, s i ∈ K := by
      intro i
      dsimp only [s]
      split_ifs
      · exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
      · exact subset_convexHull ℝ _ (Or.inr ⟨i, (neg_neg (x i)).symm⟩)
    have hcomb_mem : t₀ • (0 : EuclideanSpace ℝ (Fin n)) +
        ∑ i : Fin n, |z i| • s i ∈ K := by
      have hsum_mem : ∑ i : Fin n, |z i| • s i + t₀ • (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
        have ht₀_nn : 0 ≤ t₀ := sub_nonneg.mpr hsum_abs
        let w : Option (Fin n) → ℝ := Option.elim' t₀ (fun i ↦ |z i|)
        let v : Option (Fin n) → EuclideanSpace ℝ (Fin n) := Option.elim' 0 s
        have hw_nn : ∀ j ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w j := by
          rintro (_ | i) _
          · exact ht₀_nn
          · exact abs_nonneg _
        have hw_sum : ∑ j : Option (Fin n), w j = 1 := by
          dsimp only [w, t₀]
          rw [Fintype.sum_option]
          simp
        have hv_mem : ∀ j ∈ (Finset.univ : Finset (Option (Fin n))), v j ∈ K := by
          rintro (_ | i) _
          · exact h0_mem
          · exact hs_mem i
        have hcenter :=
          (convex_convexHull ℝ (Set.range x ∪ -Set.range x)).sum_mem hw_nn hw_sum hv_mem
        dsimp only [w, v] at hcenter
        rw [Fintype.sum_option] at hcenter
        simpa [add_comm] using hcenter
      simpa [add_comm] using hsum_mem
    have hcomb_eq : t₀ • (0 : EuclideanSpace ℝ (Fin n)) + ∑ i : Fin n, |z i| • s i = z := by
      rw [smul_zero, zero_add]
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, s]
      rw [Finset.sum_eq_single j]
      · split_ifs with hzj
        · simp [hx_def, abs_of_nonneg hzj]
        · simp [hx_def, abs_of_neg (not_le.mp hzj)]
      · intro i _ hij
        split_ifs <;> simp [hx_def, hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rwa [← hcomb_eq]
  have hr_pos : 0 < (√(n : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have h0_ball_int : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(n : ℝ))⁻¹) := by
    refine interior_mono Metric.ball_subset_closedBall ?_
    rw [isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr_pos
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K :=
    interior_mono hball_sub h0_ball_int
  have hK_pos : 0 < volume.real K :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume ⟨0, h0_int⟩).trans_le
        (measure_mono interior_subset)).ne'
      (isCompact_convexHull_symm x).measure_lt_top.ne
  exact ⟨hx, hball_sub, h0_int, hK_pos⟩

end MainTheorems

end PaperLib.Geometry.Convex.Polytope
