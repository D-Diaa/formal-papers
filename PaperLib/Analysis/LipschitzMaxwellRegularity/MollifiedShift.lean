module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Mollified Normal Shift and Squashing Function on $\mathbb{R}^2$

Provides the smooth bounded strictly increasing squashing map
$s_\delta(t) = t / \sqrt{1 + (t/\delta)^2}$ and the $C^{1,1}$ mollified normal shift
$F_f(y', s) = s \int_{\mathbb{R}^2} \rho_2(z)\, f(y' - s z)\,dz$ for globally Lipschitz vector
fields $f : \mathbb{R}^2 \to \mathbb{R}^2$, together with explicit derivative formulas and global
Lipschitz estimates for $D_{y'} F_f$ and $\partial_s F_f$.

## Main declarations

* `MeasureTheory.Eucl2D`: two-dimensional real Euclidean space $\mathbb{R}^2$.
* `MeasureTheory.cRho1`, `MeasureTheory.cRho2`: universal $L^1$ mollifier constants.
* `MeasureTheory.squash`: smooth bounded strictly increasing squashing map $s_\delta$.
* `MeasureTheory.mollifiedShift`, `MeasureTheory.mollifiedShiftDerivY`,
  `MeasureTheory.mollifiedShiftDerivS`: mollified shift and its spatial/vertical derivatives.
* `MeasureTheory.hasFDerivAt_mollifiedShift`: global Fréchet differentiability of $F_f$.
* `MeasureTheory.lipschitz_mollifiedShiftDerivY`,
  `MeasureTheory.lipschitz_mollifiedShiftDerivS`: global Lipschitz bounds on the derivatives.
-/

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-- Ambient two-dimensional real Euclidean space $\mathbb{R}^2$. -/
public abbrev Eucl2D : Type := EuclideanSpace ℝ (Fin 2)

section MollifierAndSquash

/-- Standard radial smooth bump function on $\mathbb{R}^2$ supported in $\overline{B(0, 1)}$. -/
private def rhoBump2 : ContDiffBump (0 : Eucl2D) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized $C_c^\infty(\mathbb{R}^2)$ mollifier kernel with $\int \rho_2 = 1$ and
support in $\overline{B(0, 1)}$. -/
private def rho2 : Eucl2D → ℝ := rhoBump2.normed volume

private lemma contDiff_rho2 : ContDiff ℝ ∞ rho2 := rhoBump2.contDiff_normed

private lemma contDiff_rho2_one : ContDiff ℝ 1 rho2 := contDiff_rho2.of_le (by simp)

private lemma hasCompactSupport_rho2 : HasCompactSupport rho2 := rhoBump2.hasCompactSupport_normed

private lemma tsupport_rho2_eq : tsupport rho2 = closedBall (0 : Eucl2D) 1 :=
  rhoBump2.tsupport_normed_eq

private lemma rho2_nonneg (z : Eucl2D) : 0 ≤ rho2 z := rhoBump2.nonneg_normed z

private lemma integral_rho2 : ∫ z : Eucl2D, rho2 z = 1 := rhoBump2.integral_normed

private lemma rho2_eq_zero_of_norm_gt_one {z : Eucl2D} (hz : 1 < ‖z‖) : rho2 z = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  rw [tsupport_rho2_eq, mem_closedBall_zero_iff]
  exact not_le.mpr hz

private lemma fderiv_rho2_eq_zero_of_norm_gt_one {z : Eucl2D} (hz : 1 < ‖z‖) :
    fderiv ℝ rho2 z = 0 := by
  refine fderiv_of_notMem_tsupport ℝ ?_
  rw [tsupport_rho2_eq, mem_closedBall_zero_iff]
  exact not_le.mpr hz

private lemma hasCompactSupport_of_vanish_gt_one {E : Type*} [Zero E] {g : Eucl2D → E}
    (hg : ∀ z : Eucl2D, 1 < ‖z‖ → g z = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Eucl2D) 1) ?_
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hz (hg z hnot)

private lemma integral_fderiv_rho2_apply (v : Eucl2D) :
    ∫ z : Eucl2D, fderiv ℝ rho2 z v = 0 :=
  TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    contDiff_rho2_one hasCompactSupport_rho2 v

private lemma integral_fderiv_rho2_self :
    ∫ z : Eucl2D, fderiv ℝ rho2 z z = -2 := by
  have h1 : ContDiff ℝ 1 rho2 := contDiff_rho2_one
  have hint_coord : ∀ i : Fin 2,
      Integrable (fun z : Eucl2D ↦ z i * fderiv ℝ rho2 z (EuclideanSpace.single i 1)) volume := by
    intro i
    have hcont : Continuous (fun z : Eucl2D ↦ z i * fderiv ℝ rho2 z (EuclideanSpace.single i 1)) :=
      (EuclideanSpace.proj i : Eucl2D →L[ℝ] ℝ).continuous.mul
        ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_gt_one fun z hz ↦ by
        simp [fderiv_rho2_eq_zero_of_norm_gt_one hz])
  have hcoord : ∀ i : Fin 2,
      ∫ z : Eucl2D, z i * fderiv ℝ rho2 z (EuclideanSpace.single i 1) = -1 := by
    intro i
    let e : Eucl2D := EuclideanSpace.single i 1
    let g : Eucl2D → ℝ := fun z ↦ z i * rho2 z
    have hg_cd : ContDiff ℝ 1 g :=
      ((EuclideanSpace.proj i : Eucl2D →L[ℝ] ℝ).contDiff (n := 1)).mul h1
    have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hg_cd hasCompactSupport_rho2.mul_left e
    have hfd : ∀ z : Eucl2D, fderiv ℝ g z e = rho2 z + z i * fderiv ℝ rho2 z e := by
      intro z
      have hp : HasFDerivAt (fun x : Eucl2D ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hr : HasFDerivAt rho2 (fderiv ℝ rho2 z) z :=
        (h1.differentiable one_ne_zero z).hasFDerivAt
      rw [(hp.fun_mul hr).fderiv]
      simp [e, EuclideanSpace.proj]
      ring
    have hint1 : Integrable rho2 volume :=
      h1.continuous.integrable_of_hasCompactSupport hasCompactSupport_rho2
    simp_rw [hfd] at h0
    rw [integral_add hint1 (hint_coord i), integral_rho2] at h0
    linarith
  have hsum : ∀ z : Eucl2D,
      fderiv ℝ rho2 z z =
        z 0 * fderiv ℝ rho2 z (EuclideanSpace.single 0 1) +
        z 1 * fderiv ℝ rho2 z (EuclideanSpace.single 1 1) := by
    intro z
    have hz : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => arg 2; rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp_rw [hsum]
  rw [integral_add (hint_coord 0) (hint_coord 1), hcoord 0, hcoord 1]
  norm_num

/-- Kernel $\psi_2(z) = -\rho_2(z) - D\rho_2(z)(z)$ appearing in the $s$-derivative of the
mollified normal shift. -/
private def psi2 (z : Eucl2D) : ℝ := -rho2 z - fderiv ℝ rho2 z z

private lemma continuous_psi2 : Continuous psi2 :=
  (contDiff_rho2.continuous.neg).sub
    ((contDiff_rho2_one.continuous_fderiv one_ne_zero).clm_apply continuous_id)

private lemma psi2_eq_zero_of_norm_gt_one {z : Eucl2D} (hz : 1 < ‖z‖) : psi2 z = 0 := by
  simp [psi2, rho2_eq_zero_of_norm_gt_one hz, fderiv_rho2_eq_zero_of_norm_gt_one hz]

private lemma hasCompactSupport_psi2 : HasCompactSupport psi2 :=
  hasCompactSupport_of_vanish_gt_one fun _ hz ↦ psi2_eq_zero_of_norm_gt_one hz

private lemma integral_psi2 : ∫ z : Eucl2D, psi2 z = 1 := by
  have hint1 : Integrable (fun z ↦ -rho2 z) volume :=
    contDiff_rho2.continuous.neg.integrable_of_hasCompactSupport hasCompactSupport_rho2.neg
  have hcont2 : Continuous (fun z : Eucl2D ↦ fderiv ℝ rho2 z z) :=
    (contDiff_rho2_one.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hint2 : Integrable (fun z : Eucl2D ↦ fderiv ℝ rho2 z z) volume :=
    hcont2.integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_gt_one fun z hz ↦ by
        simp [fderiv_rho2_eq_zero_of_norm_gt_one hz])
  change ∫ z, (-rho2 z - fderiv ℝ rho2 z z) = 1
  rw [integral_sub hint1 hint2, integral_neg, integral_rho2, integral_fderiv_rho2_self]
  norm_num

private lemma integrable_norm_fderiv_rho2 :
    Integrable (fun z : Eucl2D ↦ ‖fderiv ℝ rho2 z‖) volume := by
  have hcont : Continuous (fun z : Eucl2D ↦ ‖fderiv ℝ rho2 z‖) :=
    (contDiff_rho2_one.continuous_fderiv one_ne_zero).norm
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish_gt_one fun z hz ↦ by
      simp [fderiv_rho2_eq_zero_of_norm_gt_one hz])

private lemma integrable_abs_psi2 : Integrable (fun z : Eucl2D ↦ |psi2 z|) volume :=
  continuous_psi2.abs.integrable_of_hasCompactSupport hasCompactSupport_psi2.abs

public section

/-- Universal $L^1$ norm constant for $\|D\rho_2\|$. -/
def cRho1 : ℝ := ∫ z : Eucl2D, ‖fderiv ℝ rho2 z‖

/-- Universal $L^1$ norm constant for $1 + \int |\psi_2|$. -/
def cRho2 : ℝ := 1 + ∫ z : Eucl2D, |psi2 z|

lemma cRho1_nonneg : 0 ≤ cRho1 := integral_nonneg fun _ ↦ norm_nonneg _

lemma cRho2_pos : 0 < cRho2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Smooth bounded strictly increasing squashing function
$s_\delta(t) = t / \sqrt{1 + (t/\delta)^2}$. -/
def squash (δ t : ℝ) : ℝ := t / Real.sqrt (1 + (t / δ) ^ 2)

@[simp] lemma squash_zero (δ : ℝ) : squash δ 0 = 0 := by simp [squash]

private lemma denom_squash_pos (δ t : ℝ) : 0 < 1 + (t / δ) ^ 2 := by positivity

private lemma sqrt_denom_squash_pos (δ t : ℝ) : 0 < Real.sqrt (1 + (t / δ) ^ 2) :=
  Real.sqrt_pos.mpr (denom_squash_pos δ t)

private lemma one_le_sqrt_denom_squash (δ t : ℝ) : 1 ≤ Real.sqrt (1 + (t / δ) ^ 2) := by
  have h1 : (1 : ℝ) ≤ 1 + (t / δ) ^ 2 := by linarith [sq_nonneg (t / δ)]
  simpa using Real.sqrt_le_sqrt h1

lemma abs_squash_le_abs (δ t : ℝ) : |squash δ t| ≤ |t| := by
  rw [squash, abs_div, abs_of_pos (sqrt_denom_squash_pos δ t)]
  exact div_le_self (abs_nonneg t) (one_le_sqrt_denom_squash δ t)

lemma abs_squash_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |squash δ t| < δ := by
  rw [squash, abs_div, abs_of_pos (sqrt_denom_squash_pos δ t),
    div_lt_iff₀ (sqrt_denom_squash_pos δ t)]
  rw [← sq_lt_sq₀ (abs_nonneg t) (by positivity), sq_abs, mul_pow,
    Real.sq_sqrt (denom_squash_pos δ t).le]
  have h1 : δ ^ 2 * (1 + (t / δ) ^ 2) = δ ^ 2 + t ^ 2 := by field_simp
  rw [h1]
  nlinarith

lemma squash_pos_of_pos {δ t : ℝ} (ht : 0 < t) : 0 < squash δ t :=
  div_pos ht (sqrt_denom_squash_pos δ t)

lemma squash_neg_of_neg {δ t : ℝ} (ht : t < 0) : squash δ t < 0 :=
  div_neg_of_neg_of_pos ht (sqrt_denom_squash_pos δ t)

private lemma hasDerivAt_squash_inner (δ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + (x / δ) ^ 2) (2 * t / δ ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / δ) (1 / δ) t := (hasDerivAt_id t).div_const δ
  have h2 := (h1.pow 2).const_add 1
  refine h2.congr_deriv ?_
  ring

lemma hasDerivAt_squash {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (squash δ) (1 / ((1 + (t / δ) ^ 2) * Real.sqrt (1 + (t / δ) ^ 2))) t := by
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + (x / δ) ^ 2))
      ((2 * t / δ ^ 2) / (2 * Real.sqrt (1 + (t / δ) ^ 2))) t :=
    (hasDerivAt_squash_inner δ t).sqrt (denom_squash_pos δ t).ne'
  have hdiv : HasDerivAt (squash δ)
      ((1 * Real.sqrt (1 + (t / δ) ^ 2) -
        t * ((2 * t / δ ^ 2) / (2 * Real.sqrt (1 + (t / δ) ^ 2)))) /
        Real.sqrt (1 + (t / δ) ^ 2) ^ 2) t :=
    (hasDerivAt_id t).div hsq (sqrt_denom_squash_pos δ t).ne'
  refine hdiv.congr_deriv ?_
  have hpos := sqrt_denom_squash_pos δ t
  have hsq_eq : Real.sqrt (1 + (t / δ) ^ 2) ^ 2 = 1 + (t / δ) ^ 2 :=
    Real.sq_sqrt (denom_squash_pos δ t).le
  have hden_ne : (1 + (t / δ) ^ 2) ≠ 0 := (denom_squash_pos δ t).ne'
  have hpos_ne : Real.sqrt (1 + (t / δ) ^ 2) ≠ 0 := hpos.ne'
  rw [hsq_eq]
  have hnum : 1 * Real.sqrt (1 + (t / δ) ^ 2) -
      t * (2 * t / δ ^ 2 / (2 * Real.sqrt (1 + (t / δ) ^ 2))) =
      1 / Real.sqrt (1 + (t / δ) ^ 2) := by
    rw [eq_div_iff hpos_ne]
    have hmul : (1 * Real.sqrt (1 + (t / δ) ^ 2) -
        t * (2 * t / δ ^ 2 / (2 * Real.sqrt (1 + (t / δ) ^ 2)))) *
        Real.sqrt (1 + (t / δ) ^ 2) =
        Real.sqrt (1 + (t / δ) ^ 2) ^ 2 - (t / δ) ^ 2 := by
      field_simp
    rw [hmul, hsq_eq]
    ring
  rw [hnum, div_div, mul_comm]

lemma deriv_squash_eq {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (squash δ) t = 1 / ((1 + (t / δ) ^ 2) * Real.sqrt (1 + (t / δ) ^ 2)) :=
  (hasDerivAt_squash hδ t).deriv

@[simp] lemma deriv_squash_zero {δ : ℝ} (hδ : 0 < δ) : deriv (squash δ) 0 = 1 := by
  simp [deriv_squash_eq hδ]

lemma deriv_squash_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < deriv (squash δ) t := by
  rw [deriv_squash_eq hδ]
  have h1 := denom_squash_pos δ t
  have h2 := sqrt_denom_squash_pos δ t
  positivity

lemma deriv_squash_le_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : deriv (squash δ) t ≤ 1 := by
  rw [deriv_squash_eq hδ, div_le_one (mul_pos (denom_squash_pos δ t) (sqrt_denom_squash_pos δ t))]
  have h1 : 1 ≤ 1 + (t / δ) ^ 2 := by linarith [sq_nonneg (t / δ)]
  have h2 := one_le_sqrt_denom_squash δ t
  nlinarith

lemma lipschitz_squash {δ : ℝ} (hδ : 0 < δ) : LipschitzWith 1 (squash δ) :=
  lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_squash hδ t).differentiableAt) fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (deriv_squash_pos hδ t), NNReal.coe_one]
    exact deriv_squash_le_one hδ t

lemma lipschitz_deriv_squash {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (NNReal.mk (3 / δ) (by positivity)) (deriv (squash δ)) := by
  let g : ℝ → ℝ := fun t ↦ ((1 + (t / δ) ^ 2) * Real.sqrt (1 + (t / δ) ^ 2))⁻¹
  have hg_eq : deriv (squash δ) = g := funext fun t ↦ by simp [g, deriv_squash_eq hδ]
  rw [hg_eq]
  have hdiff : ∀ t : ℝ, HasDerivAt g
      (-3 * t / (δ ^ 2 * (1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2))) t := by
    intro t
    have h_in := hasDerivAt_squash_inner δ t
    have h_sq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + (x / δ) ^ 2))
        ((2 * t / δ ^ 2) / (2 * Real.sqrt (1 + (t / δ) ^ 2))) t :=
      h_in.sqrt (denom_squash_pos δ t).ne'
    have h_inv : HasDerivAt g
        (-(2 * t / δ ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) +
          (1 + (t / δ) ^ 2) * (2 * t / δ ^ 2 / (2 * Real.sqrt (1 + (t / δ) ^ 2)))) /
          ((1 + (t / δ) ^ 2) * Real.sqrt (1 + (t / δ) ^ 2)) ^ 2) t :=
      (h_in.mul h_sq).inv (mul_pos (denom_squash_pos δ t) (sqrt_denom_squash_pos δ t)).ne'
    refine h_inv.congr_deriv ?_
    have hpos := sqrt_denom_squash_pos δ t
    have hsq_eq : Real.sqrt (1 + (t / δ) ^ 2) ^ 2 = 1 + (t / δ) ^ 2 :=
      Real.sq_sqrt (denom_squash_pos δ t).le
    have hden_ne : (1 + (t / δ) ^ 2) ≠ 0 := (denom_squash_pos δ t).ne'
    have hpos_ne : Real.sqrt (1 + (t / δ) ^ 2) ≠ 0 := hpos.ne'
    have hnum : 2 * t / δ ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) +
        (1 + (t / δ) ^ 2) * (2 * t / δ ^ 2 / (2 * Real.sqrt (1 + (t / δ) ^ 2))) =
        (3 * t / δ ^ 2) * Real.sqrt (1 + (t / δ) ^ 2) := by
      have h1 : (1 + (t / δ) ^ 2) / Real.sqrt (1 + (t / δ) ^ 2) =
          Real.sqrt (1 + (t / δ) ^ 2) := by
        rw [div_eq_iff hpos_ne, ← sq, hsq_eq]
      calc 2 * t / δ ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) +
            (1 + (t / δ) ^ 2) * (2 * t / δ ^ 2 / (2 * Real.sqrt (1 + (t / δ) ^ 2)))
          = 2 * t / δ ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) +
            (t / δ ^ 2) * ((1 + (t / δ) ^ 2) / Real.sqrt (1 + (t / δ) ^ 2)) := by
            field_simp
        _ = 2 * t / δ ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) +
            (t / δ ^ 2) * Real.sqrt (1 + (t / δ) ^ 2) := by rw [h1]
        _ = (3 * t / δ ^ 2) * Real.sqrt (1 + (t / δ) ^ 2) := by ring
    rw [hnum, mul_pow, hsq_eq]
    have hfrac : Real.sqrt (1 + (t / δ) ^ 2) / ((1 + (t / δ) ^ 2) ^ 2 * (1 + (t / δ) ^ 2)) =
        1 / ((1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2)) := by
      have hden_pos := denom_squash_pos δ t
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc Real.sqrt (1 + (t / δ) ^ 2) * ((1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2))
          = (1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) ^ 2 := by ring
        _ = (1 + (t / δ) ^ 2) ^ 2 * (1 + (t / δ) ^ 2) := by rw [hsq_eq]
        _ = 1 * ((1 + (t / δ) ^ 2) ^ 2 * (1 + (t / δ) ^ 2)) := by ring
    calc -(3 * t / δ ^ 2 * Real.sqrt (1 + (t / δ) ^ 2)) /
          ((1 + (t / δ) ^ 2) ^ 2 * (1 + (t / δ) ^ 2))
        = -(3 * t / δ ^ 2) * (Real.sqrt (1 + (t / δ) ^ 2) /
            ((1 + (t / δ) ^ 2) ^ 2 * (1 + (t / δ) ^ 2))) := by ring
      _ = -(3 * t / δ ^ 2) *
            (1 / ((1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2))) := by rw [hfrac]
      _ = -3 * t / (δ ^ 2 * (1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2)) := by
          rw [neg_mul, mul_one_div, div_div, ← neg_div, ← neg_mul, mul_assoc]
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) fun t ↦ ?_
  rw [(hdiff t).deriv]
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs]
  change |-3 * t / (δ ^ 2 * (1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2))| ≤ 3 / δ
  have h1 : 1 ≤ 1 + (t / δ) ^ 2 := by linarith [sq_nonneg (t / δ)]
  have h2 := one_le_sqrt_denom_squash δ t
  have hden : 0 < δ ^ 2 * (1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) := by positivity
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden hδ]
  have habs : |-3 * t| = 3 * |t| := by rw [abs_mul]; norm_num
  rw [habs]
  have ht_le : |t| / δ ≤ 1 + (t / δ) ^ 2 := by
    have : 0 ≤ (|t| / δ - 1) ^ 2 := sq_nonneg _
    have hsq : (|t| / δ) ^ 2 = (t / δ) ^ 2 := by rw [div_pow, sq_abs, div_pow]
    nlinarith
  have ht_le' : |t| ≤ δ * (1 + (t / δ) ^ 2) := by rwa [div_le_iff₀ hδ, mul_comm] at ht_le
  have hprod : 1 + (t / δ) ^ 2 ≤ (1 + (t / δ) ^ 2) ^ 2 * Real.sqrt (1 + (t / δ) ^ 2) := by
    have : (1 + (t / δ) ^ 2) ≤ (1 + (t / δ) ^ 2) ^ 2 := by nlinarith
    nlinarith
  nlinarith

end

end MollifierAndSquash

section MollifiedShiftDefs

private lemma continuous_shift_arg {f : Eucl2D → Eucl2D} (hf_cont : Continuous f)
    (y' : Eucl2D) (s : ℝ) : Continuous (fun z : Eucl2D ↦ f (y' - s • z)) := by
  fun_prop

private lemma integrable_fderiv_rho2_smulRight {f : Eucl2D → Eucl2D}
    (hf_cont : Continuous f) (y' : Eucl2D) (s : ℝ) :
    Integrable (fun z : Eucl2D ↦ (fderiv ℝ rho2 z).smulRight (f (y' - s • z))) volume := by
  have hcont : Continuous (fun z : Eucl2D ↦ (fderiv ℝ rho2 z).smulRight (f (y' - s • z))) :=
    (ContinuousLinearMap.smulRightL ℝ Eucl2D Eucl2D).continuous₂.comp
      ((contDiff_rho2_one.continuous_fderiv one_ne_zero).prodMk (continuous_shift_arg hf_cont y' s))
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish_gt_one fun z hz ↦ by simp [fderiv_rho2_eq_zero_of_norm_gt_one hz])

private lemma integrable_fderiv_rho2_apply_smul {f : Eucl2D → Eucl2D}
    (hf_cont : Continuous f) (y' : Eucl2D) (s : ℝ) (v : Eucl2D) :
    Integrable (fun z : Eucl2D ↦ (fderiv ℝ rho2 z v) • f (y' - s • z)) volume :=
  (ContinuousLinearMap.apply ℝ Eucl2D v).integrable_comp
    (integrable_fderiv_rho2_smulRight hf_cont y' s)

private lemma integrable_psi2_smul {f : Eucl2D → Eucl2D} (hf_cont : Continuous f)
    (y' : Eucl2D) (s : ℝ) :
    Integrable (fun z : Eucl2D ↦ psi2 z • f (y' - s • z)) volume := by
  have hcont : Continuous (fun z : Eucl2D ↦ psi2 z • f (y' - s • z)) :=
    continuous_psi2.smul (continuous_shift_arg hf_cont y' s)
  exact hcont.integrable_of_hasCompactSupport hasCompactSupport_psi2.smul_right

private lemma integrable_rho2_smul {f : Eucl2D → Eucl2D} (hf_cont : Continuous f)
    (y' : Eucl2D) (s : ℝ) :
    Integrable (fun z : Eucl2D ↦ rho2 z • f (y' - s • z)) volume := by
  have hcont : Continuous (fun z : Eucl2D ↦ rho2 z • f (y' - s • z)) :=
    contDiff_rho2.continuous.smul (continuous_shift_arg hf_cont y' s)
  exact hcont.integrable_of_hasCompactSupport hasCompactSupport_rho2.smul_right

public section

/-- Mollified normal shift $F_f(y', s) = s \int_{\mathbb{R}^2} \rho_2(z)\, f(y' - s z)\,dz$. -/
def mollifiedShift (f : Eucl2D → Eucl2D) (y' : Eucl2D) (s : ℝ) : Eucl2D :=
  s • ∫ z : Eucl2D, rho2 z • f (y' - s • z)

/-- Spatial derivative $v \mapsto \int D\rho_2(z)(v)\, f(y' - s z)\,dz$ of `mollifiedShift`. -/
def mollifiedShiftDerivY (f : Eucl2D → Eucl2D) (y' : Eucl2D) (s : ℝ) :
    Eucl2D →L[ℝ] Eucl2D :=
  ∫ z : Eucl2D, (fderiv ℝ rho2 z).smulRight (f (y' - s • z))

/-- Vertical derivative $\int \psi_2(z)\, f(y' - s z)\,dz$ of `mollifiedShift`. -/
def mollifiedShiftDerivS (f : Eucl2D → Eucl2D) (y' : Eucl2D) (s : ℝ) : Eucl2D :=
  ∫ z : Eucl2D, psi2 z • f (y' - s • z)

@[simp] lemma mollifiedShift_zero (f : Eucl2D → Eucl2D) (y' : Eucl2D) :
    mollifiedShift f y' 0 = 0 := by simp [mollifiedShift]

@[simp] lemma mollifiedShiftDerivY_zero (f : Eucl2D → Eucl2D) (y' : Eucl2D) :
    mollifiedShiftDerivY f y' 0 = 0 := by
  ext v
  have hcont : Continuous (fun z : Eucl2D ↦ (fderiv ℝ rho2 z).smulRight (f y')) :=
    (ContinuousLinearMap.smulRightL ℝ Eucl2D Eucl2D).continuous₂.comp
      ((contDiff_rho2_one.continuous_fderiv one_ne_zero).prodMk continuous_const)
  have hint : Integrable (fun z : Eucl2D ↦ (fderiv ℝ rho2 z).smulRight (f y')) volume :=
    hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_gt_one fun z hz ↦ by
        simp [fderiv_rho2_eq_zero_of_norm_gt_one hz])
  simp only [mollifiedShiftDerivY, zero_smul, sub_zero]
  rw [ContinuousLinearMap.integral_apply hint v]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [integral_smul_const, integral_fderiv_rho2_apply, zero_smul]
  rfl

@[simp] lemma mollifiedShiftDerivS_zero (f : Eucl2D → Eucl2D) (y' : Eucl2D) :
    mollifiedShiftDerivS f y' 0 = f y' := by
  simp only [mollifiedShiftDerivS, zero_smul, sub_zero]
  rw [integral_smul_const, integral_psi2, one_smul]

lemma norm_mollifiedShift_le {f : Eucl2D → Eucl2D} {M : ℝ}
    (hf_bd : ∀ x, ‖f x‖ ≤ M) (y' : Eucl2D) (s : ℝ) :
    ‖mollifiedShift f y' s‖ ≤ M * |s| := by
  rw [mollifiedShift, norm_smul, Real.norm_eq_abs]
  have hint : ‖∫ z : Eucl2D, rho2 z • f (y' - s • z)‖ ≤ M := by
    calc ‖∫ z : Eucl2D, rho2 z • f (y' - s • z)‖
        ≤ ∫ z : Eucl2D, ‖rho2 z • f (y' - s • z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : Eucl2D, rho2 z * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((contDiff_rho2.continuous.integrable_of_hasCompactSupport
              hasCompactSupport_rho2).mul_const M) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rho2_nonneg z)]
          exact mul_le_mul_of_nonneg_left (hf_bd _) (rho2_nonneg z)
      _ = M := by rw [integral_mul_const, integral_rho2, one_mul]
  calc |s| * ‖∫ z : Eucl2D, rho2 z • f (y' - s • z)‖ ≤ |s| * M :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg s)
    _ = M * |s| := mul_comm _ _

lemma norm_mollifiedShift_sub_smul_le {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖)
    (y' : Eucl2D) (s : ℝ) :
    ‖mollifiedShift f y' s - s • f y'‖ ≤ M * s ^ 2 := by
  have hsub : mollifiedShift f y' s - s • f y' =
      s • ∫ z : Eucl2D, rho2 z • (f (y' - s • z) - f y') := by
    have hconst : Integrable (fun z : Eucl2D ↦ rho2 z • f y') volume :=
      (contDiff_rho2.continuous.smul continuous_const).integrable_of_hasCompactSupport
        hasCompactSupport_rho2.smul_right
    have hdiff_int : Integrable (fun z : Eucl2D ↦ rho2 z • (f (y' - s • z) - f y')) volume := by
      have heq : (fun z : Eucl2D ↦ rho2 z • (f (y' - s • z) - f y')) =
          fun z ↦ rho2 z • f (y' - s • z) - rho2 z • f y' := funext fun z ↦ smul_sub _ _ _
      rw [heq]; exact (integrable_rho2_smul hf_cont y' s).sub hconst
    have hadd : (fun z : Eucl2D ↦ rho2 z • f (y' - s • z)) =
        fun z ↦ rho2 z • (f (y' - s • z) - f y') + rho2 z • f y' :=
      funext fun z ↦ by rw [smul_sub, sub_add_cancel]
    rw [mollifiedShift, hadd, integral_add hdiff_int hconst, integral_smul_const, integral_rho2,
      one_smul, smul_add, add_sub_cancel_right]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hint : ‖∫ z : Eucl2D, rho2 z • (f (y' - s • z) - f y')‖ ≤ M * |s| := by
    calc ‖∫ z : Eucl2D, rho2 z • (f (y' - s • z) - f y')‖
        ≤ ∫ z : Eucl2D, ‖rho2 z • (f (y' - s • z) - f y')‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : Eucl2D, rho2 z * (M * |s|) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((contDiff_rho2.continuous.integrable_of_hasCompactSupport
              hasCompactSupport_rho2).mul_const _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          by_cases hz : ‖z‖ ≤ 1
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rho2_nonneg z)]
            refine mul_le_mul_of_nonneg_left ?_ (rho2_nonneg z)
            have hlip := hf_lip (y' - s • z) y'
            rw [show y' - s • z - y' = -(s • z) by abel, norm_neg, norm_smul,
              Real.norm_eq_abs] at hlip
            calc ‖f (y' - s • z) - f y'‖ ≤ M * (|s| * ‖z‖) := hlip
              _ ≤ M * (|s| * 1) := by gcongr
              _ = M * |s| := by ring
          · push Not at hz; simp [rho2_eq_zero_of_norm_gt_one hz]
      _ = M * |s| := by rw [integral_mul_const, integral_rho2, one_mul]
  calc |s| * ‖∫ z : Eucl2D, rho2 z • (f (y' - s • z) - f y')‖
      ≤ |s| * (M * |s|) := mul_le_mul_of_nonneg_left hint (abs_nonneg s)
    _ = M * |s| ^ 2 := by ring
    _ = M * s ^ 2 := by rw [sq_abs]

lemma norm_mollifiedShiftDerivY_le {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖)
    (y' : Eucl2D) (s : ℝ) :
    ‖mollifiedShiftDerivY f y' s‖ ≤ cRho1 * M * |s| := by
  have hc1 := cRho1_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hint_clm := integrable_fderiv_rho2_smulRight hf_cont y' s
  have hint_v := integrable_fderiv_rho2_apply_smul hf_cont y' s v
  have hcont_const : Continuous (fun z : Eucl2D ↦ (fderiv ℝ rho2 z v) • f y') :=
    ((contDiff_rho2_one.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      continuous_const
  have hint_const : Integrable (fun z : Eucl2D ↦ (fderiv ℝ rho2 z v) • f y') volume :=
    hcont_const.integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_gt_one fun z hz ↦ by
        simp [fderiv_rho2_eq_zero_of_norm_gt_one hz])
  have hint_sub : Integrable (fun z : Eucl2D ↦
      (fderiv ℝ rho2 z v) • (f (y' - s • z) - f y')) volume := by
    have heq : (fun z : Eucl2D ↦ (fderiv ℝ rho2 z v) • (f (y' - s • z) - f y')) =
        fun z ↦ (fderiv ℝ rho2 z v) • f (y' - s • z) - (fderiv ℝ rho2 z v) • f y' :=
      funext fun z ↦ smul_sub _ _ _
    rw [heq]; exact hint_v.sub hint_const
  rw [mollifiedShiftDerivY, ContinuousLinearMap.integral_apply hint_clm v]
  have hsplit : (∫ z : Eucl2D, (fderiv ℝ rho2 z v) • f (y' - s • z)) =
      ∫ z : Eucl2D, (fderiv ℝ rho2 z v) • (f (y' - s • z) - f y') := by
    have h0 : ∫ z : Eucl2D, (fderiv ℝ rho2 z v) • f y' = 0 := by
      rw [integral_smul_const, integral_fderiv_rho2_apply, zero_smul]
    have hadd : (fun z : Eucl2D ↦ (fderiv ℝ rho2 z v) • f (y' - s • z)) =
        fun z ↦ (fderiv ℝ rho2 z v) • (f (y' - s • z) - f y') + (fderiv ℝ rho2 z v) • f y' :=
      funext fun z ↦ by rw [smul_sub, sub_add_cancel]
    rw [hadd, integral_add hint_sub hint_const, h0, add_zero]
  change ‖∫ z : Eucl2D, (fderiv ℝ rho2 z v) • f (y' - s • z)‖ ≤ _
  rw [hsplit]
  calc ‖∫ z : Eucl2D, (fderiv ℝ rho2 z v) • (f (y' - s • z) - f y')‖
      ≤ ∫ z : Eucl2D, ‖(fderiv ℝ rho2 z v) • (f (y' - s • z) - f y')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Eucl2D, ‖fderiv ℝ rho2 z‖ * (M * |s| * ‖v‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_norm_fderiv_rho2.mul_const _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : ‖z‖ ≤ 1
        · rw [norm_smul, Real.norm_eq_abs]
          have h1 : |fderiv ℝ rho2 z v| ≤ ‖fderiv ℝ rho2 z‖ * ‖v‖ :=
            (fderiv ℝ rho2 z).le_opNorm v
          have h2 : ‖f (y' - s • z) - f y'‖ ≤ M * |s| := by
            have := hf_lip (y' - s • z) y'
            rw [show y' - s • z - y' = -(s • z) by abel, norm_neg, norm_smul,
              Real.norm_eq_abs] at this
            calc ‖f (y' - s • z) - f y'‖ ≤ M * (|s| * ‖z‖) := this
              _ ≤ M * (|s| * 1) := by gcongr
              _ = M * |s| := by ring
          calc |fderiv ℝ rho2 z v| * ‖f (y' - s • z) - f y'‖
              ≤ (‖fderiv ℝ rho2 z‖ * ‖v‖) * (M * |s|) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = ‖fderiv ℝ rho2 z‖ * (M * |s| * ‖v‖) := by ring
        · push Not at hz; simp [fderiv_rho2_eq_zero_of_norm_gt_one hz]
    _ = cRho1 * M * |s| * ‖v‖ := by rw [integral_mul_const, cRho1]; ring

lemma norm_mollifiedShiftDerivS_sub_le {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖)
    (y' : Eucl2D) (s : ℝ) :
    ‖mollifiedShiftDerivS f y' s - f y'‖ ≤ cRho2 * M * |s| := by
  have hint_const : Integrable (fun z : Eucl2D ↦ psi2 z • f y') volume :=
    (continuous_psi2.smul continuous_const).integrable_of_hasCompactSupport
      hasCompactSupport_psi2.smul_right
  have hint_sub : Integrable (fun z : Eucl2D ↦ psi2 z • (f (y' - s • z) - f y')) volume := by
    have heq : (fun z : Eucl2D ↦ psi2 z • (f (y' - s • z) - f y')) =
        fun z ↦ psi2 z • f (y' - s • z) - psi2 z • f y' := funext fun z ↦ smul_sub _ _ _
    rw [heq]; exact (integrable_psi2_smul hf_cont y' s).sub hint_const
  have hdiff : mollifiedShiftDerivS f y' s - f y' =
      ∫ z : Eucl2D, psi2 z • (f (y' - s • z) - f y') := by
    have hadd : (fun z : Eucl2D ↦ psi2 z • f (y' - s • z)) =
        fun z ↦ psi2 z • (f (y' - s • z) - f y') + psi2 z • f y' :=
      funext fun z ↦ by rw [smul_sub, sub_add_cancel]
    rw [mollifiedShiftDerivS, hadd, integral_add hint_sub hint_const, integral_smul_const,
      integral_psi2, one_smul, add_sub_cancel_right]
  rw [hdiff]
  calc ‖∫ z : Eucl2D, psi2 z • (f (y' - s • z) - f y')‖
      ≤ ∫ z : Eucl2D, ‖psi2 z • (f (y' - s • z) - f y')‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Eucl2D, |psi2 z| * (M * |s|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_abs_psi2.mul_const _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : ‖z‖ ≤ 1
        · rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖f (y' - s • z) - f y'‖ ≤ M * |s| := by
            have := hf_lip (y' - s • z) y'
            rw [show y' - s • z - y' = -(s • z) by abel, norm_neg, norm_smul,
              Real.norm_eq_abs] at this
            calc ‖f (y' - s • z) - f y'‖ ≤ M * (|s| * ‖z‖) := this
              _ ≤ M * (|s| * 1) := by gcongr
              _ = M * |s| := by ring
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        · push Not at hz; simp [psi2_eq_zero_of_norm_gt_one hz]
    _ = (∫ z : Eucl2D, |psi2 z|) * (M * |s|) := integral_mul_const _ _
    _ ≤ cRho2 * M * |s| := by
        have hle : ∫ z : Eucl2D, |psi2 z| ≤ cRho2 := by simp [cRho2]
        nlinarith [mul_nonneg hM (abs_nonneg s)]

end

private lemma hasFDerivAt_mollifiedShift_at_zero {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖) (y₀ : Eucl2D) :
    HasFDerivAt (fun p : Eucl2D × ℝ ↦ mollifiedShift f p.1 p.2)
      ((ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (f y₀)) (y₀, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  let r : ℝ := c / (2 * M + 1)
  have hr : 0 < r := div_pos hc (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Eucl2D × ℝ) hr] with h hh
  rw [mem_ball_zero_iff] at hh
  change ‖mollifiedShift f (y₀ + h.1) (0 + h.2) - mollifiedShift f y₀ 0 -
      ((ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (f y₀) h)‖ ≤ c * ‖h‖
  rw [zero_add, mollifiedShift_zero, sub_zero, ContinuousLinearMap.smulRight_apply]
  change ‖mollifiedShift f (y₀ + h.1) h.2 - h.2 • f y₀‖ ≤ c * ‖h‖
  have hint_const : Integrable (fun z : Eucl2D ↦ rho2 z • f y₀) volume :=
    (contDiff_rho2.continuous.smul continuous_const).integrable_of_hasCompactSupport
      hasCompactSupport_rho2.smul_right
  have hint_sub :
      Integrable (fun z : Eucl2D ↦ rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀)) volume := by
    have heq : (fun z : Eucl2D ↦ rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀)) =
        fun z ↦ rho2 z • f (y₀ + h.1 - h.2 • z) - rho2 z • f y₀ := funext fun z ↦ smul_sub _ _ _
    rw [heq]; exact (integrable_rho2_smul hf_cont (y₀ + h.1) h.2).sub hint_const
  have hrew : mollifiedShift f (y₀ + h.1) h.2 - h.2 • f y₀ =
      h.2 • ∫ z : Eucl2D, rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀) := by
    have hadd : (fun z : Eucl2D ↦ rho2 z • f (y₀ + h.1 - h.2 • z)) =
        fun z ↦ rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀) + rho2 z • f y₀ :=
      funext fun z ↦ by rw [smul_sub, sub_add_cancel]
    rw [mollifiedShift, hadd, integral_add hint_sub hint_const, integral_smul_const,
      integral_rho2, one_smul, smul_add, add_sub_cancel_right]
  rw [hrew, norm_smul, Real.norm_eq_abs]
  have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have h2 : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
  have hint_le : ‖∫ z : Eucl2D, rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀)‖ ≤ 2 * M * ‖h‖ := by
    calc ‖∫ z : Eucl2D, rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀)‖
        ≤ ∫ z : Eucl2D, ‖rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Eucl2D, rho2 z * (2 * M * ‖h‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((contDiff_rho2.continuous.integrable_of_hasCompactSupport
              hasCompactSupport_rho2).mul_const _)
            (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          by_cases hz : ‖z‖ ≤ 1
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rho2_nonneg z)]
            refine mul_le_mul_of_nonneg_left ?_ (rho2_nonneg z)
            have hlip := hf_lip (y₀ + h.1 - h.2 • z) y₀
            rw [show y₀ + h.1 - h.2 • z - y₀ = h.1 - h.2 • z by abel] at hlip
            have htri : ‖h.1 - h.2 • z‖ ≤ 2 * ‖h‖ := by
              calc ‖h.1 - h.2 • z‖ ≤ ‖h.1‖ + ‖h.2 • z‖ := norm_sub_le _ _
                _ = ‖h.1‖ + |h.2| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ‖h‖ + ‖h‖ * 1 := by gcongr
                _ = 2 * ‖h‖ := by ring
            calc ‖f (y₀ + h.1 - h.2 • z) - f y₀‖ ≤ M * ‖h.1 - h.2 • z‖ := hlip
              _ ≤ M * (2 * ‖h‖) := by gcongr
              _ = 2 * M * ‖h‖ := by ring
          · push Not at hz; simp [rho2_eq_zero_of_norm_gt_one hz]
      _ = 2 * M * ‖h‖ := by rw [integral_mul_const, integral_rho2, one_mul]
  calc |h.2| * ‖∫ z : Eucl2D, rho2 z • (f (y₀ + h.1 - h.2 • z) - f y₀)‖
      ≤ ‖h‖ * (2 * M * ‖h‖) := mul_le_mul h2 hint_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ (2 * M + 1) * r * ‖h‖ := by
      have h2M : 2 * M * ‖h‖ ≤ (2 * M + 1) * r := by nlinarith [norm_nonneg h, hh.le, hM, hr]
      nlinarith [norm_nonneg h]
    _ = c * ‖h‖ := by simp only [r]; field_simp

private lemma integral_change_var_euclid2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Eucl2D → F) (y' : Eucl2D) {s : ℝ} (hs : s ≠ 0) :
    ∫ w : Eucl2D, g (s⁻¹ • (y' - w)) = (s ^ 2) • ∫ z : Eucl2D, g z := by
  have hsub : (∫ w : Eucl2D, g (s⁻¹ • (y' - w))) = ∫ u : Eucl2D, g (s⁻¹ • u) :=
    integral_sub_left_eq_self (fun u ↦ g (s⁻¹ • u)) volume y'
  rw [hsub, Measure.integral_comp_smul volume g s⁻¹]
  have hdim : Module.finrank ℝ Eucl2D = 2 := by simp
  rw [hdim, inv_pow, inv_inv, abs_of_pos (sq_pos_of_ne_zero hs)]

private lemma mollifiedShift_eq_change_var (f : Eucl2D → Eucl2D) (y' : Eucl2D) {s : ℝ}
    (hs : s ≠ 0) :
    mollifiedShift f y' s = ∫ w : Eucl2D, (s⁻¹ * rho2 (s⁻¹ • (y' - w))) • f w := by
  have h2 := integral_change_var_euclid2 (fun z ↦ rho2 z • f (y' - s • z)) y' hs
  have hpt : ∀ w : Eucl2D,
      rho2 (s⁻¹ • (y' - w)) • f (y' - s • (s⁻¹ • (y' - w))) =
        rho2 (s⁻¹ • (y' - w)) • f w := fun w ↦ by
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul, sub_sub_cancel]
  simp_rw [hpt] at h2
  have h3 : ∫ w : Eucl2D, (s⁻¹ * rho2 (s⁻¹ • (y' - w))) • f w =
      s⁻¹ • ∫ w : Eucl2D, rho2 (s⁻¹ • (y' - w)) • f w := by
    rw [← integral_smul]; congr 1; ext w; rw [mul_smul]
  rw [h3, h2, smul_smul, show s⁻¹ * s ^ 2 = s by field_simp, mollifiedShift]

private lemma hasFDerivAt_mollifiedShift_of_ne_zero {f : Eucl2D → Eucl2D}
    (hf_cont : Continuous f) (y₀ : Eucl2D) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    HasFDerivAt (fun p : Eucl2D × ℝ ↦ mollifiedShift f p.1 p.2)
      ((mollifiedShiftDerivY f y₀ s₀).comp (ContinuousLinearMap.fst ℝ Eucl2D ℝ) +
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (mollifiedShiftDerivS f y₀ s₀))
      (y₀, s₀) := by
  let r₀ : ℝ := |s₀| / 2
  have hr₀ : 0 < r₀ := by positivity
  let u : Set (Eucl2D × ℝ) := ball y₀ 1 ×ˢ ball s₀ r₀
  have hu_open : IsOpen u := isOpen_ball.prod isOpen_ball
  have hu_mem : (y₀, s₀) ∈ u := ⟨mem_ball_self zero_lt_one, mem_ball_self hr₀⟩
  have hu_nhds : u ∈ 𝓝 (y₀, s₀) := hu_open.mem_nhds hu_mem
  have hs_ne : ∀ p ∈ u, p.2 ≠ 0 := fun p hp ↦ by
    have hdist : |p.2 - s₀| < |s₀| / 2 := by simpa [Real.dist_eq, r₀] using hp.2
    intro h0; rw [h0, zero_sub, abs_neg] at hdist; linarith [abs_pos.mpr hs₀]
  have hs_le : ∀ p ∈ u, |p.2| ≤ 2 * |s₀| := fun p hp ↦ by
    have hdist : |p.2 - s₀| < |s₀| / 2 := by simpa [Real.dist_eq, r₀] using hp.2
    have := abs_sub_abs_le_abs_sub p.2 s₀; linarith [abs_nonneg s₀]
  let R : ℝ := 2 * |s₀| + 2
  let k : Set Eucl2D := closedBall y₀ R
  have hk_comp : IsCompact k := isCompact_closedBall y₀ R
  let K : (Eucl2D × ℝ) → Eucl2D → Eucl2D :=
    fun p w ↦ (p.2⁻¹ * rho2 (p.2⁻¹ • (p.1 - w))) • f w
  have hK_supp : ∀ p ∈ u, ∀ w ∉ k, K p w = 0 := by
    intro p hp w hw
    have hw_gt : R < ‖w - y₀‖ := by simpa [k, mem_closedBall, dist_eq_norm, not_le] using hw
    have hp1 : ‖p.1 - y₀‖ < 1 := by simpa [dist_eq_norm] using hp.1
    have hpw : 2 * |s₀| + 1 < ‖p.1 - w‖ := by
      have htri : ‖w - y₀‖ ≤ ‖w - p.1‖ + ‖p.1 - y₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - p.1) (p.1 - y₀)
      rw [norm_sub_rev w p.1] at htri; linarith
    have hnorm : 1 < ‖p.2⁻¹ • (p.1 - w)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div,
        one_lt_div (abs_pos.mpr (hs_ne p hp))]
      linarith [hs_le p hp]
    simp [K, rho2_eq_zero_of_norm_gt_one hnorm]
  have hEq : (fun p : Eucl2D × ℝ ↦ mollifiedShift f p.1 p.2) =ᶠ[𝓝 (y₀, s₀)]
      fun p : Eucl2D × ℝ ↦ ∫ w in k, K p w := by
    filter_upwards [hu_nhds] with p hp
    rw [mollifiedShift_eq_change_var f p.1 (hs_ne p hp)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ hK_supp p hp w hw).symm
  let K' : (Eucl2D × ℝ) → Eucl2D → (Eucl2D × ℝ) →L[ℝ] Eucl2D := fun p w ↦
    let z : Eucl2D := p.2⁻¹ • (p.1 - w)
    ((p.2 ^ 2)⁻¹ • (fderiv ℝ rho2 z).comp (ContinuousLinearMap.fst ℝ Eucl2D ℝ) +
      ((p.2 ^ 2)⁻¹ * psi2 z) • ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (f w)
  have hK_diff : ∀ p ∈ u, ∀ w : Eucl2D, HasFDerivAt (fun q ↦ K q w) (K' p w) p := by
    intro p hp w
    have hps : p.2 ≠ 0 := hs_ne p hp
    have hinv : HasFDerivAt (fun q : Eucl2D × ℝ ↦ q.2⁻¹)
        (-(p.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ Eucl2D ℝ) p := by
      have h1 := (hasDerivAt_inv hps).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
      refine h1.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
      simp
    have hdiff_sub : HasFDerivAt (fun q : Eucl2D × ℝ ↦ q.1 - w)
        (ContinuousLinearMap.fst ℝ Eucl2D ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ)).sub_const w
    have harg : HasFDerivAt (fun q : Eucl2D × ℝ ↦ q.2⁻¹ • (q.1 - w))
        (p.2⁻¹ • ContinuousLinearMap.fst ℝ Eucl2D ℝ +
          (-(p.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (p.1 - w)) p :=
      hinv.smul hdiff_sub
    have hrho := ((contDiff_rho2_one.differentiable one_ne_zero _).hasFDerivAt).comp p harg
    have hsmul : HasFDerivAt (fun q : Eucl2D × ℝ ↦ K q w)
        ((p.2⁻¹ • ((fderiv ℝ rho2 (p.2⁻¹ • (p.1 - w))).comp
            (p.2⁻¹ • ContinuousLinearMap.fst ℝ Eucl2D ℝ +
              (-(p.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (p.1 - w))) +
          rho2 (p.2⁻¹ • (p.1 - w)) •
            (-(p.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ Eucl2D ℝ)).smulRight (f w)) p :=
      (hinv.mul hrho).smul_const (f w)
    refine hsmul.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    simp only [K', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      add_apply, smul_apply, psi2, map_add, map_smul, smul_eq_mul]
    congr 1
    have hlin : fderiv ℝ rho2 (p.2⁻¹ • (p.1 - w)) (p.1 - w) =
        p.2 * fderiv ℝ rho2 (p.2⁻¹ • (p.1 - w)) (p.2⁻¹ • (p.1 - w)) := by
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hps, one_mul]
    rw [hlin]
    field_simp
    ring
  have hK_cont : ContinuousOn (Function.uncurry K) (u ×ˢ k) := by
    have h1 : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦ x.1.2⁻¹) (u ×ˢ k) :=
      continuousOn_inv₀.comp (continuous_snd.comp continuous_fst).continuousOn
        fun x hx ↦ hs_ne x.1 hx.1
    have h2 : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦
        rho2 (x.1.2⁻¹ • (x.1.1 - x.2))) (u ×ˢ k) :=
      contDiff_rho2.continuous.comp_continuousOn
        (h1.smul ((continuous_fst.comp continuous_fst).sub continuous_snd).continuousOn)
    exact (h1.mul h2).smul (hf_cont.comp continuous_snd).continuousOn
  have hK'_cont : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦
      fderiv ℝ (fun q ↦ K q x.2) x.1) (u ×ˢ k) := by
    refine ContinuousOn.congr ?_ fun x hx ↦ (hK_diff x.1 hx.1 x.2).fderiv
    have hinv : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦ x.1.2⁻¹) (u ×ˢ k) :=
      continuousOn_inv₀.comp (continuous_snd.comp continuous_fst).continuousOn
        fun x hx ↦ hs_ne x.1 hx.1
    have hinv2 : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦ (x.1.2 ^ 2)⁻¹) (u ×ˢ k) :=
      continuousOn_inv₀.comp ((continuous_snd.comp continuous_fst).pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (hs_ne x.1 hx.1)
    have hz_cont : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦
        x.1.2⁻¹ • (x.1.1 - x.2)) (u ×ˢ k) :=
      hinv.smul ((continuous_fst.comp continuous_fst).sub continuous_snd).continuousOn
    have hterm1 : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦
        (x.1.2 ^ 2)⁻¹ • (fderiv ℝ rho2 (x.1.2⁻¹ • (x.1.1 - x.2))).comp
          (ContinuousLinearMap.fst ℝ Eucl2D ℝ)) (u ×ˢ k) := by
      have hfd : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦
          fderiv ℝ rho2 (x.1.2⁻¹ • (x.1.1 - x.2))) (u ×ˢ k) :=
        (contDiff_rho2_one.continuous_fderiv one_ne_zero).comp_continuousOn hz_cont
      exact hinv2.smul (((ContinuousLinearMap.compL ℝ (Eucl2D × ℝ) Eucl2D ℝ).flip
        (ContinuousLinearMap.fst ℝ Eucl2D ℝ)).continuous.comp_continuousOn hfd)
    have hterm2 : ContinuousOn (fun x : (Eucl2D × ℝ) × Eucl2D ↦
        ((x.1.2 ^ 2)⁻¹ * psi2 (x.1.2⁻¹ • (x.1.1 - x.2))) •
          ContinuousLinearMap.snd ℝ Eucl2D ℝ) (u ×ˢ k) :=
      (hinv2.mul (continuous_psi2.comp_continuousOn hz_cont)).smul continuousOn_const
    exact (ContinuousLinearMap.smulRightL ℝ (Eucl2D × ℝ) Eucl2D).continuous₂.comp_continuousOn
      ((hterm1.add hterm2).prodMk (hf_cont.comp continuous_snd).continuousOn)
  have hderiv_int := hasFDerivAt_integral_of_continuousOn_fderiv hu_nhds hk_comp
    measurableSet_closedBall (hk_comp.measure_lt_top (μ := volume)).ne Subset.rfl hK_cont
    (fun w _ p hp ↦ (hK_diff p hp w).differentiableAt.differentiableWithinAt) hK'_cont
  have hderiv_eq : (∫ w in k, fderiv ℝ (fun q ↦ K q w) (y₀, s₀)) =
      (mollifiedShiftDerivY f y₀ s₀).comp (ContinuousLinearMap.fst ℝ Eucl2D ℝ) +
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (mollifiedShiftDerivS f y₀ s₀) := by
    have hcongr_k : (∫ w in k, fderiv ℝ (fun q ↦ K q w) (y₀, s₀)) = ∫ w, K' (y₀, s₀) w := by
      rw [setIntegral_congr_fun measurableSet_closedBall fun w _ ↦
        (hK_diff (y₀, s₀) hu_mem w).fderiv]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
      have hw_gt : R < ‖w - y₀‖ := by simpa [k, mem_closedBall, dist_eq_norm, not_le] using hw
      have hnorm : 1 < ‖s₀⁻¹ • (y₀ - w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div,
          one_lt_div (abs_pos.mpr hs₀), norm_sub_rev]
        dsimp only [R] at hw_gt
        linarith [abs_nonneg s₀]
      simp [K', fderiv_rho2_eq_zero_of_norm_gt_one hnorm, psi2_eq_zero_of_norm_gt_one hnorm]
    rw [hcongr_k]
    let g : Eucl2D → (Eucl2D × ℝ) →L[ℝ] Eucl2D := fun z ↦
      ((s₀ ^ 2)⁻¹ • (fderiv ℝ rho2 z).comp (ContinuousLinearMap.fst ℝ Eucl2D ℝ) +
        ((s₀ ^ 2)⁻¹ * psi2 z) • ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (f (y₀ - s₀ • z))
    have hg_eq : ∀ w : Eucl2D, K' (y₀, s₀) w = g (s₀⁻¹ • (y₀ - w)) := fun w ↦ by
      simp only [K', g, smul_smul, mul_inv_cancel₀ hs₀, one_smul, sub_sub_cancel]
    simp_rw [hg_eq]
    rw [integral_change_var_euclid2 g y₀ hs₀, ← integral_smul]
    have hgs : ∀ z : Eucl2D, s₀ ^ 2 • g z =
        ((fderiv ℝ rho2 z).smulRight (f (y₀ - s₀ • z))).comp (ContinuousLinearMap.fst ℝ Eucl2D ℝ) +
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (psi2 z • f (y₀ - s₀ • z)) := fun z ↦ by
      refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
      simp only [g, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
        add_apply, smul_apply, smul_eq_mul, smul_smul]
      rw [← add_smul]
      congr 1
      field_simp
    simp_rw [hgs]
    have hint1 := integrable_fderiv_rho2_smulRight hf_cont y₀ s₀
    have hint2 := integrable_psi2_smul hf_cont y₀ s₀
    have hint1' : Integrable (fun z : Eucl2D ↦
        ((fderiv ℝ rho2 z).smulRight (f (y₀ - s₀ • z))).comp
          (ContinuousLinearMap.fst ℝ Eucl2D ℝ)) volume :=
      ((ContinuousLinearMap.compL ℝ (Eucl2D × ℝ) Eucl2D Eucl2D).flip
        (ContinuousLinearMap.fst ℝ Eucl2D ℝ)).integrable_comp hint1
    have hint2' : Integrable (fun z : Eucl2D ↦
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (psi2 z • f (y₀ - s₀ • z))) volume :=
      ((ContinuousLinearMap.smulRightL ℝ (Eucl2D × ℝ) Eucl2D)
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ)).integrable_comp hint2
    rw [integral_add hint1' hint2']
    congr 1
    · exact ((ContinuousLinearMap.compL ℝ (Eucl2D × ℝ) Eucl2D Eucl2D).flip
        (ContinuousLinearMap.fst ℝ Eucl2D ℝ)).integral_comp_comm hint1
    · exact ((ContinuousLinearMap.smulRightL ℝ (Eucl2D × ℝ) Eucl2D)
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ)).integral_comp_comm hint2
  rw [hderiv_eq] at hderiv_int
  exact hderiv_int.congr_of_eventuallyEq hEq

private lemma norm_shift_arg_sub_le (p q : Eucl2D × ℝ) {z : Eucl2D} (hz : ‖z‖ ≤ 1) :
    ‖(p.1 - p.2 • z) - (q.1 - q.2 • z)‖ ≤ 2 * ‖p - q‖ := by
  have heq : (p.1 - p.2 • z) - (q.1 - q.2 • z) = (p.1 - q.1) - (p.2 - q.2) • z := by
    rw [sub_smul]; abel
  rw [heq]
  have hfst : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hsnd : |p.2 - q.2| ≤ ‖p - q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (p - q)
  calc ‖(p.1 - q.1) - (p.2 - q.2) • z‖
      ≤ ‖p.1 - q.1‖ + ‖(p.2 - q.2) • z‖ := norm_sub_le _ _
    _ = ‖p.1 - q.1‖ + |p.2 - q.2| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p - q‖ + ‖p - q‖ * 1 := by gcongr
    _ = 2 * ‖p - q‖ := by ring

public section

theorem hasFDerivAt_mollifiedShift {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖) (p : Eucl2D × ℝ) :
    HasFDerivAt (fun q : Eucl2D × ℝ ↦ mollifiedShift f q.1 q.2)
      ((mollifiedShiftDerivY f p.1 p.2).comp (ContinuousLinearMap.fst ℝ Eucl2D ℝ) +
        (ContinuousLinearMap.snd ℝ Eucl2D ℝ).smulRight (mollifiedShiftDerivS f p.1 p.2)) p := by
  rcases eq_or_ne p.2 0 with hs0 | hsne
  · rcases p with ⟨y₀, s₀⟩; simp only at hs0; subst hs0
    rw [mollifiedShiftDerivY_zero, ContinuousLinearMap.zero_comp, zero_add,
      mollifiedShiftDerivS_zero]
    exact hasFDerivAt_mollifiedShift_at_zero hM hf_cont hf_lip y₀
  · exact hasFDerivAt_mollifiedShift_of_ne_zero hf_cont p.1 hsne

theorem lipschitz_mollifiedShiftDerivY {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖)
    (p q : Eucl2D × ℝ) :
    ‖mollifiedShiftDerivY f p.1 p.2 - mollifiedShiftDerivY f q.1 q.2‖ ≤
      2 * cRho1 * M * ‖p - q‖ := by
  have hc1 := cRho1_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hint : ∀ r : Eucl2D × ℝ, Integrable (fun z : Eucl2D ↦
      (fderiv ℝ rho2 z).smulRight (f (r.1 - r.2 • z))) volume :=
    fun r ↦ integrable_fderiv_rho2_smulRight hf_cont r.1 r.2
  have hintv : ∀ r : Eucl2D × ℝ, Integrable (fun z : Eucl2D ↦
      (fderiv ℝ rho2 z v) • f (r.1 - r.2 • z)) volume :=
    fun r ↦ integrable_fderiv_rho2_apply_smul hf_cont r.1 r.2 v
  rw [sub_apply, mollifiedShiftDerivY, mollifiedShiftDerivY,
    ContinuousLinearMap.integral_apply (hint p) v,
    ContinuousLinearMap.integral_apply (hint q) v]
  change ‖(∫ z, (fderiv ℝ rho2 z v) • f (p.1 - p.2 • z)) -
      ∫ z, (fderiv ℝ rho2 z v) • f (q.1 - q.2 • z)‖ ≤ _
  rw [← integral_sub (hintv p) (hintv q)]
  calc ‖∫ z, ((fderiv ℝ rho2 z v) • f (p.1 - p.2 • z) -
          (fderiv ℝ rho2 z v) • f (q.1 - q.2 • z))‖
      ≤ ∫ z, ‖(fderiv ℝ rho2 z v) • (f (p.1 - p.2 • z) - f (q.1 - q.2 • z))‖ := by
        simp_rw [← smul_sub]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖fderiv ℝ rho2 z‖ * (2 * M * ‖p - q‖ * ‖v‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_norm_fderiv_rho2.mul_const _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : ‖z‖ ≤ 1
        · rw [norm_smul, Real.norm_eq_abs]
          have h1 : |fderiv ℝ rho2 z v| ≤ ‖fderiv ℝ rho2 z‖ * ‖v‖ := (fderiv ℝ rho2 z).le_opNorm v
          have h2 : ‖f (p.1 - p.2 • z) - f (q.1 - q.2 • z)‖ ≤ 2 * M * ‖p - q‖ := by
            calc ‖f (p.1 - p.2 • z) - f (q.1 - q.2 • z)‖
                ≤ M * ‖(p.1 - p.2 • z) - (q.1 - q.2 • z)‖ := hf_lip _ _
              _ ≤ M * (2 * ‖p - q‖) := by gcongr; exact norm_shift_arg_sub_le p q hz
              _ = 2 * M * ‖p - q‖ := by ring
          calc |fderiv ℝ rho2 z v| * ‖f (p.1 - p.2 • z) - f (q.1 - q.2 • z)‖
              ≤ (‖fderiv ℝ rho2 z‖ * ‖v‖) * (2 * M * ‖p - q‖) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = ‖fderiv ℝ rho2 z‖ * (2 * M * ‖p - q‖ * ‖v‖) := by ring
        · push Not at hz; simp [fderiv_rho2_eq_zero_of_norm_gt_one hz]
    _ = 2 * cRho1 * M * ‖p - q‖ * ‖v‖ := by rw [integral_mul_const, cRho1]; ring

theorem lipschitz_mollifiedShiftDerivS {f : Eucl2D → Eucl2D} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_lip : ∀ a b, ‖f a - f b‖ ≤ M * ‖a - b‖)
    (p q : Eucl2D × ℝ) :
    ‖mollifiedShiftDerivS f p.1 p.2 - mollifiedShiftDerivS f q.1 q.2‖ ≤
      2 * cRho2 * M * ‖p - q‖ := by
  rw [mollifiedShiftDerivS, mollifiedShiftDerivS,
    ← integral_sub (integrable_psi2_smul hf_cont p.1 p.2) (integrable_psi2_smul hf_cont q.1 q.2)]
  calc ‖∫ z, (psi2 z • f (p.1 - p.2 • z) - psi2 z • f (q.1 - q.2 • z))‖
      ≤ ∫ z, ‖psi2 z • (f (p.1 - p.2 • z) - f (q.1 - q.2 • z))‖ := by
        simp_rw [← smul_sub]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, |psi2 z| * (2 * M * ‖p - q‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_abs_psi2.mul_const _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : ‖z‖ ≤ 1
        · rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖f (p.1 - p.2 • z) - f (q.1 - q.2 • z)‖
              ≤ M * ‖(p.1 - p.2 • z) - (q.1 - q.2 • z)‖ := hf_lip _ _
            _ ≤ M * (2 * ‖p - q‖) := by gcongr; exact norm_shift_arg_sub_le p q hz
            _ = 2 * M * ‖p - q‖ := by ring
        · push Not at hz; simp [psi2_eq_zero_of_norm_gt_one hz]
    _ = (∫ z, |psi2 z|) * (2 * M * ‖p - q‖) := integral_mul_const _ _
    _ ≤ 2 * cRho2 * M * ‖p - q‖ := by
        have hle : ∫ z, |psi2 z| ≤ cRho2 := by simp [cRho2]
        nlinarith [mul_nonneg hM (norm_nonneg (p - q))]

end

end MollifiedShiftDefs

end MeasureTheory
