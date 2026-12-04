module

public import PaperLib.Analysis.MvPolynomial.SphericalSteklov

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Green's Kernel, $L^p$ Poincaré Inequality, and Global Smoothing Bounds

Building on `PaperLib.Analysis.MvPolynomial.SphericalSteklov`, on the Euclidean unit sphere
$\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`3 ≤ n`) with surface measure `volume.toSphere` (`σₛ n`)
and $L^p(\mathbb{S}^{n-1})$ (`1 ≤ p ≤ ∞`), we establish:

1. **Spherical Green's kernel** (`spherePoincareWeight`):
   nonnegative angular weight $w_P(u)$ on $(0, \pi)$ with total mass $\le \pi^2 / 4$ and
   Legendre–Gegenbauer integral identity $-j(j+n-2)\int_0^\pi w_P(u) P_j^n(\cos u)\,du = -1$
   for $j \ge 1$.
2. **Exact $L^p$ Green's representation and spherical Poincaré inequality**:
   for `HasWeakSphereLaplaceBeltrami n p hn 1 g h`,
   $g - Y_0 g = -\int_0^\pi w_P(u) S_u h\,du$ and $\|g - Y_0 g\|_p \le (\pi^2 / 4) \|h\|_p$.
3. **Global translation, iterated difference, and Voronovskaya–Taylor bounds**:
   * Single-step and iterated bounds on $[0, \pi / 2]$:
     $\|S_\theta g - g\|_p \le G(\theta) \|h\|_p \le (\theta^2 / 2) \|h\|_p$ and
     $\|\Delta_\theta^r g\|_p \le (\theta^2 / 2)^r \|h\|_p$.
   * Global bounds on all of $[0, \pi]$:
     $\|\Delta_\theta^r g\|_p \le (2\theta^2)^r \|h\|_p$ and
     $\|S_\theta g - g\|_p \le 2\theta^2 \|h\|_p$.
   * Two-term Voronovskaya–Taylor bound on $(0, \pi / 2]$:
     $\|S_\theta g - g - G(\theta) h\|_p \le G(\theta)^2 \|h_2\|_p \le (\theta^4 / 4) \|h_2\|_p$.

## Main declarations

* `MvPolynomial.spherePoincareWeight`, `MvPolynomial.spherePoincareWeight_def`,
  `MvPolynomial.spherePoincareWeight_of_mem`,
  `MvPolynomial.spherePoincareWeight_eq_zero_of_not_mem`,
  `MvPolynomial.spherePoincareWeight_zero`, `MvPolynomial.spherePoincareWeight_pi`,
  `MvPolynomial.spherePoincareWeight_nonneg`,
  `MvPolynomial.intervalIntegrable_spherePoincareWeight`,
  `MvPolynomial.integral_spherePoincareWeight_le`,
  `MvPolynomial.integral_spherePoincareWeight_mul_sphericalLegendrePoly`.
* `MvPolynomial.sub_zonalProjectionLp_zero_eq_neg_sphericalAngularIntegralLp`,
  `MvPolynomial.norm_sub_zonalProjectionLp_zero_le`.
* `MvPolynomial.norm_sphericalTranslationLp_sub_self_le_steklovMass`,
  `MvPolynomial.norm_sphericalTranslationLp_sub_self_le_half_sq`,
  `MvPolynomial.norm_sphericalTranslationLp_sub_self_le_of_hasWeakSphereLaplaceBeltrami`,
  `MvPolynomial.norm_sphericalDiffOp_le_half_sq_pow`,
  `MvPolynomial.norm_sphericalDiffOp_le_of_hasWeakSphereLaplaceBeltrami`,
  `MvPolynomial.norm_sphericalTranslationLp_sub_self_sub_steklovMass_smul_le`,
  `MvPolynomial.norm_sphericalTranslationLp_sub_self_sub_steklovMass_smul_le_quartic`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MvPolynomial

noncomputable section

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Private 1D integration and operator-norm helpers -/

private lemma ae_ne_restrict_volume (s : Set ℝ) (c : ℝ) :
    ∀ᵐ u : ℝ ∂volume.restrict s, u ≠ c :=
  ae_iff.mpr (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le)

private lemma sin_pow_nonneg_of_Icc {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    0 ≤ Real.sin t ^ m :=
  pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi) m

private lemma sin_pow_pos_of_Ioo {m : ℕ} {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < Real.sin t ^ m :=
  pow_pos (Real.sin_pos_of_pos_of_lt_pi ht0 htpi) m

private lemma intervalIntegrable_sin_pow (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ m) volume a b :=
  (Real.continuous_sin.pow m).intervalIntegrable a b

private lemma integral_sin_pow_split (m : ℕ) (τ : ℝ) :
    (∫ t in (0 : ℝ)..τ, Real.sin t ^ m) + (∫ t in τ..Real.pi, Real.sin t ^ m) =
      ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ m :=
  intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_pow m 0 τ) (intervalIntegrable_sin_pow m τ Real.pi)

private lemma integral_sin_pow_tail_le {m : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτpi : τ ≤ Real.pi) :
    ∫ t in τ..Real.pi, Real.sin t ^ m ≤ ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ m := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..τ, Real.sin t ^ m :=
    intervalIntegral.integral_nonneg hτ0 fun t ht ↦ sin_pow_nonneg_of_Icc ht.1 (ht.2.trans hτpi)
  linarith [integral_sin_pow_split m τ]

private lemma integral_sin_pow_zero_le {m : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτhalf : τ ≤ Real.pi / 2) :
    ∫ u in (0 : ℝ)..τ, Real.sin u ^ m ≤ τ * Real.sin τ ^ m :=
  (intervalIntegral.integral_mono_on hτ0 (intervalIntegrable_sin_pow m 0 τ)
    intervalIntegrable_const fun u hu ↦ pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi hu.1
        ((hu.2.trans hτhalf).trans (half_le_self Real.pi_pos.le)))
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, Real.pi_pos]) hτhalf hu.2)
      m).trans_eq (by simp)

private lemma integral_sin_pow_pi_le {m : ℕ} {τ : ℝ} (hτhalf : Real.pi / 2 ≤ τ)
    (hτpi : τ ≤ Real.pi) :
    ∫ t in τ..Real.pi, Real.sin t ^ m ≤ (Real.pi - τ) * Real.sin τ ^ m :=
  (intervalIntegral.integral_mono_on (g := fun _ ↦ Real.sin τ ^ m) hτpi
    (intervalIntegrable_sin_pow m τ Real.pi) intervalIntegrable_const fun t ht ↦ pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos, ht.1]) ht.2)
      (by rw [← Real.sin_pi_sub t, ← Real.sin_pi_sub τ]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.2])
            (by linarith [hτhalf]) (by linarith [ht.1])) m).trans_eq (by simp)

private lemma inv_sin_pow_mul_tail_le {m : ℕ} {τ : ℝ} (hτhalf : Real.pi / 2 ≤ τ)
    (hτpi : τ < Real.pi) :
    (Real.sin τ ^ m)⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ m ≤ Real.pi - τ := by
  have hsin_pos := sin_pow_pos_of_Ioo (m := m) (Real.pi_div_two_pos.trans_le hτhalf) hτpi
  calc (Real.sin τ ^ m)⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ m
      ≤ (Real.sin τ ^ m)⁻¹ * ((Real.pi - τ) * Real.sin τ ^ m) :=
        mul_le_mul_of_nonneg_left (integral_sin_pow_pi_le hτhalf hτpi.le)
          (inv_nonneg.mpr hsin_pos.le)
    _ = Real.pi - τ := by field_simp [hsin_pos.ne']

private lemma opNorm_clm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (r : ℕ) : ‖T ^ r‖ ≤ ‖T‖ ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  | succ r ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.opNorm_comp_le T (T ^ r)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg T))

/-! ### Section 1: Spherical Green's kernel and Legendre integral identity -/

section SpherePoincareKernel

/-- Nonnegative Green's angular weight for the spherical Laplace–Beltrami operator on `(0, π)`:
$$w_P(u) = \Bigl(\int_0^\pi \sin^{n-2} t\,dt\Bigr)^{-1} \sin^{n-2} u
  \int_u^\pi \sin^{-(n-2)}\tau \Bigl(\int_\tau^\pi \sin^{n-2} t\,dt\Bigr)\,d\tau$$
for `u ∈ (0, π)`, extended by `0` outside `(0, π)`. -/
def spherePoincareWeight (n : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) Real.pi then
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))⁻¹ * Real.sin u ^ (n - 2) *
      ∫ τ in u..Real.pi, (Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)
  else 0

/-- Definitional unfolding of `MvPolynomial.spherePoincareWeight`. -/
theorem spherePoincareWeight_def (n : ℕ) (u : ℝ) :
    spherePoincareWeight n u =
      if u ∈ Ioo (0 : ℝ) Real.pi then
        (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))⁻¹ * Real.sin u ^ (n - 2) *
          ∫ τ in u..Real.pi,
            (Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)
      else 0 := rfl

/-- Evaluation of `spherePoincareWeight` on `(0, π)`. -/
theorem spherePoincareWeight_of_mem {n : ℕ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) Real.pi) :
    spherePoincareWeight n u =
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))⁻¹ * Real.sin u ^ (n - 2) *
        ∫ τ in u..Real.pi,
          (Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) := by
  simp [spherePoincareWeight_def, hu]

/-- `spherePoincareWeight` vanishes outside `(0, π)`. -/
@[simp]
theorem spherePoincareWeight_eq_zero_of_not_mem {n : ℕ} {u : ℝ}
    (hu : u ∉ Ioo (0 : ℝ) Real.pi) :
    spherePoincareWeight n u = 0 := by
  simp [spherePoincareWeight_def, hu]

/-- `spherePoincareWeight` vanishes at `0`. -/
theorem spherePoincareWeight_zero (n : ℕ) : spherePoincareWeight n 0 = 0 :=
  spherePoincareWeight_eq_zero_of_not_mem (by simp)

/-- `spherePoincareWeight` vanishes at `π`. -/
theorem spherePoincareWeight_pi (n : ℕ) : spherePoincareWeight n Real.pi = 0 :=
  spherePoincareWeight_eq_zero_of_not_mem (by simp)

/-- Nonnegativity of `spherePoincareWeight n u` for all `u : ℝ`. -/
theorem spherePoincareWeight_nonneg (n : ℕ) (u : ℝ) : 0 ≤ spherePoincareWeight n u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) Real.pi
  · rw [spherePoincareWeight_of_mem hu]
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (integral_sin_pow_pos _).le)
      (sin_pow_nonneg_of_Icc hu.1.le hu.2.le)) ?_
    exact intervalIntegral.integral_nonneg hu.2.le fun τ hτ ↦
      mul_nonneg (inv_nonneg.mpr (sin_pow_nonneg_of_Icc (hu.1.le.trans hτ.1) hτ.2))
        (intervalIntegral.integral_nonneg hτ.2 fun t ht ↦
          sin_pow_nonneg_of_Icc ((hu.1.le.trans hτ.1).trans ht.1) ht.2)
  · rw [spherePoincareWeight_eq_zero_of_not_mem hu]

private lemma spherePoincareKernel_le {n : ℕ} {u τ : ℝ} (hu0 : 0 < u) (huτ : u ≤ τ)
    (hτpi : τ < Real.pi) :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))⁻¹ * Real.sin u ^ (n - 2) *
      ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) ≤
      1 + (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))⁻¹ * Real.pi := by
  set S : ℝ := ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)
  have hSpos : 0 < S := integral_sin_pow_pos _
  have hsinτ : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi (hu0.trans_le huτ) hτpi
  by_cases hτhalf : τ ≤ Real.pi / 2
  · have hratio : Real.sin u ^ (n - 2) * (Real.sin τ ^ (n - 2))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hsinτ _)]
      exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (huτ.trans hτpi.le))
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hτhalf huτ) _
    have h1 : S⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hSpos]
      exact integral_sin_pow_tail_le (hu0.le.trans huτ) hτpi.le
    have hnn : 0 ≤ Real.sin u ^ (n - 2) * (Real.sin τ ^ (n - 2))⁻¹ :=
      mul_nonneg (sin_pow_nonneg_of_Icc hu0.le (huτ.trans hτpi.le))
        (inv_nonneg.mpr (pow_nonneg hsinτ.le _))
    calc S⁻¹ * Real.sin u ^ (n - 2) *
            ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2))
        = (S⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
            (Real.sin u ^ (n - 2) * (Real.sin τ ^ (n - 2))⁻¹) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 hratio hnn zero_le_one
      _ ≤ 1 + S⁻¹ * Real.pi := by nlinarith [inv_pos.mpr hSpos, Real.pi_pos]
  · push Not at hτhalf
    have htail :
        (Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) ≤ Real.pi :=
      (inv_sin_pow_mul_tail_le hτhalf.le hτpi).trans (by linarith [hu0.trans_le huτ])
    have hsinu_le : Real.sin u ^ (n - 2) ≤ 1 :=
      pow_le_one₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (huτ.trans hτpi.le))
        (Real.sin_le_one u)
    calc S⁻¹ * Real.sin u ^ (n - 2) *
            ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2))
        ≤ (S⁻¹ * 1) * Real.pi :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsinu_le (inv_nonneg.mpr hSpos.le)) htail
            (mul_nonneg (inv_nonneg.mpr (pow_nonneg hsinτ.le _))
              (intervalIntegral.integral_nonneg hτpi.le fun t ht ↦
                sin_pow_nonneg_of_Icc ((hu0.le.trans huτ).trans ht.1) ht.2)) (by positivity)
      _ ≤ 1 + S⁻¹ * Real.pi := by linarith

private lemma spherePoincareWeight_fubini (n : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun u : ℝ ↦ spherePoincareWeight n u * φ u) volume 0 Real.pi ∧
      IntervalIntegrable (fun τ : ℝ ↦
        ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
          ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u) volume 0 Real.pi ∧
      ∫ u in (0 : ℝ)..Real.pi, spherePoincareWeight n u * φ u =
        (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2))⁻¹ *
          ∫ τ in (0 : ℝ)..Real.pi,
            ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
              ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u := by
  set S : ℝ := ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)
  have hSpos : 0 < S := integral_sin_pow_pos _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
    hφ.continuousOn
  let K : ℝ → ℝ → ℝ := fun u τ ↦
    S⁻¹ * Real.sin u ^ (n - 2) *
      ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) * φ u
  have hK_sm : StronglyMeasurable (Function.uncurry K) := by
    have htail_cont : Continuous fun τ : ℝ ↦ ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) := by
      have hprim := intervalIntegral.continuous_primitive (μ := volume)
        (intervalIntegrable_sin_pow (n - 2)) (0 : ℝ)
      have heq : (fun τ : ℝ ↦ ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) =
          fun τ ↦ S - ∫ t in (0 : ℝ)..τ, Real.sin t ^ (n - 2) :=
        funext fun τ ↦ by linarith [integral_sin_pow_split (n - 2) τ]
      rw [heq]; exact continuous_const.sub hprim
    exact (((continuous_const.mul ((Real.continuous_sin.pow _).comp continuous_fst)).measurable.mul
      ((((Real.continuous_sin.pow _).comp continuous_snd).measurable.inv).mul
        (htail_cont.comp continuous_snd).measurable)).mul
      (hφ.comp continuous_fst).measurable).stronglyMeasurable
  obtain ⟨hL_int, hR_int, hswap⟩ := intervalIntegral_triangle_swap_and_integrable Real.pi_pos hK_sm
    (C := (1 + S⁻¹ * Real.pi) * max M 0) fun u τ hu0 huτ hτpi ↦ by
    dsimp only [K]
    have hsinτ : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi (hu0.trans huτ) hτpi
    have hnn_f : 0 ≤ S⁻¹ * Real.sin u ^ (n - 2) *
        ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) :=
      mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hSpos.le) (sin_pow_nonneg_of_Icc hu0.le (huτ.trans hτpi).le))
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hsinτ.le _))
          (intervalIntegral.integral_nonneg hτpi.le fun t ht ↦
            sin_pow_nonneg_of_Icc ((hu0.trans huτ).le.trans ht.1) ht.2))
    rw [abs_mul, abs_of_nonneg hnn_f]
    have hφ_bd : |φ u| ≤ M := by
      simpa [Real.norm_eq_abs] using hM u ⟨hu0.le, (huτ.trans hτpi).le⟩
    exact mul_le_mul (spherePoincareKernel_le hu0 huτ.le hτpi)
      (hφ_bd.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hL_ae : (fun u : ℝ ↦ ∫ τ in u..Real.pi, K u τ) =ᵐ[volume.restrict (Ioc 0 Real.pi)]
      fun u ↦ spherePoincareWeight n u * φ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_ne_restrict_volume (Ioc 0 Real.pi) Real.pi] with u hu hne
    rw [spherePoincareWeight_of_mem ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩]
    have hpull : (fun τ : ℝ ↦ K u τ) = fun τ ↦ (S⁻¹ * Real.sin u ^ (n - 2) * φ u) *
        ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) :=
      funext fun _ ↦ by dsimp only [K]; ring
    rw [hpull, intervalIntegral.integral_const_mul]; ring
  have hR_eq : (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, K u τ) = fun τ ↦
      S⁻¹ * (((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
        ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u) :=
    funext fun τ ↦ by
      have hpull : (fun u : ℝ ↦ K u τ) = fun u ↦
          (S⁻¹ * ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2))) *
            (Real.sin u ^ (n - 2) * φ u) := funext fun _ ↦ by dsimp only [K]; ring
      rw [hpull, intervalIntegral.integral_const_mul]; ring
  have hR_int' : IntervalIntegrable (fun τ : ℝ ↦
      ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
        ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * φ u) volume 0 Real.pi := by
    have hmul := (hR_eq ▸ hR_int).const_mul S
    refine hmul.congr fun τ _ ↦ ?_
    exact mul_inv_cancel_left₀ hSpos.ne' _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hL_int).congr hL_ae),
    hR_int', ?_⟩
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_congr_ae hL_ae,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, hswap, hR_eq,
    intervalIntegral.integral_const_mul]

/-- Interval integrability of `spherePoincareWeight n` on `[0, π]`. -/
theorem intervalIntegrable_spherePoincareWeight (n : ℕ) :
    IntervalIntegrable (spherePoincareWeight n) volume 0 Real.pi := by
  simpa only [mul_one] using (spherePoincareWeight_fubini n continuous_const (φ := fun _ ↦ 1)).1

/-- **Mass bound for the spherical Green's kernel**:
`∫ u in 0..π, spherePoincareWeight n u ≤ π ^ 2 / 4`. -/
theorem integral_spherePoincareWeight_le (n : ℕ) :
    ∫ u in (0 : ℝ)..Real.pi, spherePoincareWeight n u ≤ Real.pi ^ 2 / 4 := by
  set S : ℝ := ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)
  have hSpos : 0 < S := integral_sin_pow_pos _
  obtain ⟨_, hF_int, hswap⟩ := spherePoincareWeight_fubini n continuous_const (φ := fun _ ↦ 1)
  simp only [mul_one] at hF_int hswap
  rw [hswap]
  let F : ℝ → ℝ := fun τ ↦
    ((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
      ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2)
  have hF_bd : ∀ τ ∈ Ioo (0 : ℝ) Real.pi, F τ ≤ S * min τ (Real.pi - τ) := fun τ hτ ↦ by
    have hsin_pos := sin_pow_pos_of_Ioo (m := n - 2) hτ.1 hτ.2
    have hsum := integral_sin_pow_split (n - 2) τ
    have hA_nn : 0 ≤ ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) :=
      intervalIntegral.integral_nonneg hτ.1.le fun u hu ↦
        sin_pow_nonneg_of_Icc hu.1 (hu.2.trans hτ.2.le)
    have hB_nn : 0 ≤ ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) :=
      intervalIntegral.integral_nonneg hτ.2.le fun t ht ↦
        sin_pow_nonneg_of_Icc (hτ.1.le.trans ht.1) ht.2
    by_cases hτhalf : τ ≤ Real.pi / 2
    · rw [min_eq_left (by linarith)]
      calc F τ
          = (∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
              ((Real.sin τ ^ (n - 2))⁻¹ * ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2)) := by
            dsimp only [F]; ring
        _ ≤ S * ((Real.sin τ ^ (n - 2))⁻¹ * (τ * Real.sin τ ^ (n - 2))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
              (integral_sin_pow_zero_le hτ.1.le hτhalf) (inv_nonneg.mpr hsin_pos.le))
              (mul_nonneg (inv_nonneg.mpr hsin_pos.le) hA_nn) hSpos.le
        _ = S * τ := by field_simp [hsin_pos.ne']
    · push Not at hτhalf
      rw [min_eq_right (by linarith)]
      have hB :
          (Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) ≤ Real.pi - τ :=
        inv_sin_pow_mul_tail_le hτhalf.le hτ.2
      exact (mul_le_mul hB (by linarith) hA_nn (by linarith [hτ.2])).trans_eq (mul_comm _ _)
  have h1 : ∫ τ in (0 : ℝ)..(Real.pi / 2), F τ ≤ S * (Real.pi ^ 2 / 8) := by
    have hF1 := hF_int.mono_set (by
      rw [uIcc_of_le Real.pi_div_two_pos.le, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc_right (half_le_self Real.pi_pos.le))
    have hmono : ∫ τ in (0 : ℝ)..(Real.pi / 2), F τ ≤ ∫ τ in (0 : ℝ)..(Real.pi / 2), S * τ := by
      refine intervalIntegral.integral_mono_ae_restrict Real.pi_div_two_pos.le hF1
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (Real.pi / 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_ne_restrict_volume (Icc 0 (Real.pi / 2)) 0] with τ hτ hne
      exact (hF_bd τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne),
        hτ.2.trans_lt (half_lt_self Real.pi_pos)⟩).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hSpos.le)
    have hval : ∫ τ in (0 : ℝ)..(Real.pi / 2), S * τ = S * (Real.pi ^ 2 / 8) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    linarith
  have h2 : ∫ τ in (Real.pi / 2)..Real.pi, F τ ≤ S * (Real.pi ^ 2 / 8) := by
    have hF2 := hF_int.mono_set (by
      rw [uIcc_of_le (half_le_self Real.pi_pos.le), uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc_left Real.pi_div_two_pos.le)
    have hmono : ∫ τ in (Real.pi / 2)..Real.pi, F τ ≤
        ∫ τ in (Real.pi / 2)..Real.pi, S * (Real.pi - τ) := by
      refine intervalIntegral.integral_mono_ae_restrict (half_le_self Real.pi_pos.le) hF2
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_ne_restrict_volume (Icc (Real.pi / 2) Real.pi) Real.pi] with τ hτ hne
      exact (hF_bd τ ⟨Real.pi_div_two_pos.trans_le hτ.1, lt_of_le_of_ne hτ.2 hne⟩).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hSpos.le)
    have hval : ∫ τ in (Real.pi / 2)..Real.pi, S * (Real.pi - τ) = S * (Real.pi ^ 2 / 8) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ ↦ Real.pi) (g := fun τ ↦ τ)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]; ring
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF_int.mono_set (by
      rw [uIcc_of_le Real.pi_div_two_pos.le, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc_right (half_le_self Real.pi_pos.le)))
    (hF_int.mono_set (by
      rw [uIcc_of_le (half_le_self Real.pi_pos.le), uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc_left Real.pi_div_two_pos.le))
  exact (mul_le_mul_of_nonneg_left (show ∫ τ in (0 : ℝ)..Real.pi, F τ ≤ S * (Real.pi ^ 2 / 4) by
    linarith) (inv_nonneg.mpr hSpos.le)).trans_eq (by field_simp [hSpos.ne'])

/-- **Legendre integral identity for the spherical Green's kernel** (`3 ≤ n`, `1 ≤ j`):
`-j(j + n - 2) * ∫ u in 0..π, spherePoincareWeight n u * P_j^n(cos u) = -1`. -/
theorem integral_spherePoincareWeight_mul_sphericalLegendrePoly {n j : ℕ} (hn : 3 ≤ n)
    (hj : 1 ≤ j) :
    -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
        ∫ u in (0 : ℝ)..Real.pi,
          spherePoincareWeight n u * (sphericalLegendrePoly n j).eval (Real.cos u) = -1 := by
  set S : ℝ := ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2)
  have hSpos : 0 < S := integral_sin_pow_pos _
  set P : Polynomial ℝ := sphericalLegendrePoly n j
  have hφ_cont : Continuous fun u : ℝ ↦ P.eval (Real.cos u) :=
    P.continuous.comp Real.continuous_cos
  rw [(spherePoincareWeight_fubini n hφ_cont).2.2, mul_left_comm,
    ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ τ in (0 : ℝ)..Real.pi,
      -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
        (((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
          ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * P.eval (Real.cos u)) =
      ∫ τ in (0 : ℝ)..Real.pi,
        (P.derivative.eval (Real.cos τ) * (-Real.sin τ)) *
          ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_ne_restrict_volume (Ioc 0 Real.pi) Real.pi] with τ hτ hne
    have hsin_ne := (sin_pow_pos_of_Ioo (m := n - 2) hτ.1 (lt_of_le_of_ne hτ.2 hne)).ne'
    have hpow : Real.sin τ ^ (n - 1) = Real.sin τ ^ (n - 2) * Real.sin τ := by
      rw [← pow_succ]; congr 1; omega
    have hode := sin_pow_mul_deriv_sphericalLegendrePoly_eq_integral hn j τ
    calc -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
            (((Real.sin τ ^ (n - 2))⁻¹ * ∫ t in τ..Real.pi, Real.sin t ^ (n - 2)) *
              ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * P.eval (Real.cos u))
        = (Real.sin τ ^ (n - 2))⁻¹ *
            (-((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) *
              ∫ u in (0 : ℝ)..τ, Real.sin u ^ (n - 2) * P.eval (Real.cos u)) *
            ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) := by ring
      _ = (Real.sin τ ^ (n - 2))⁻¹ *
            (-(Real.sin τ ^ (n - 1)) * P.derivative.eval (Real.cos τ)) *
            ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) := by rw [← hode]
      _ = (P.derivative.eval (Real.cos τ) * (-Real.sin τ)) *
            ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) := by rw [hpow]; field_simp [hsin_ne]
  rw [hcongr]
  have hderiv_tail : ∀ τ : ℝ, HasDerivAt
      (fun t : ℝ ↦ ∫ s in t..Real.pi, Real.sin s ^ (n - 2))
      (-(Real.sin τ ^ (n - 2))) τ := fun τ ↦ by
    have heq : (fun t : ℝ ↦ ∫ s in t..Real.pi, Real.sin s ^ (n - 2)) =
        fun t ↦ S - ∫ s in (0 : ℝ)..t, Real.sin s ^ (n - 2) :=
      funext fun t ↦ by linarith [integral_sin_pow_split (n - 2) t]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.sin s ^ (n - 2))
        (Real.sin τ ^ (n - 2)) τ :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_sin_pow _ 0 τ)
        ((Real.continuous_sin.pow _).stronglyMeasurableAtFilter _ _)
        ((Real.continuous_sin.pow _).continuousAt)
    exact h2.const_sub S
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun τ ↦ P.eval (Real.cos τ))
    (u' := fun τ ↦ P.derivative.eval (Real.cos τ) * (-Real.sin τ))
    (v := fun τ ↦ ∫ s in τ..Real.pi, Real.sin s ^ (n - 2))
    (v' := fun τ ↦ -(Real.sin τ ^ (n - 2)))
    (fun τ _ ↦ (P.hasDerivAt (Real.cos τ)).comp τ (Real.hasDerivAt_cos τ))
    (fun τ _ ↦ hderiv_tail τ)
    (((P.derivative.continuous.comp Real.continuous_cos).mul
      Real.continuous_sin.neg).intervalIntegrable 0 Real.pi)
    ((Real.continuous_sin.pow _).neg.intervalIntegrable 0 Real.pi)
  have horth : ∫ τ in (0 : ℝ)..Real.pi, P.eval (Real.cos τ) * -(Real.sin τ ^ (n - 2)) = 0 := by
    have hlam : (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) ≠ 0 := by
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpi := sin_pow_mul_deriv_sphericalLegendrePoly_eq_integral hn j Real.pi
    rw [Real.sin_pi, zero_pow (by omega), neg_zero, zero_mul] at hpi
    have h0 : ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (n - 2) * P.eval (Real.cos u) = 0 :=
      (mul_eq_zero.mp hpi.symm).resolve_left (neg_ne_zero.mpr hlam)
    have hneg : (fun τ : ℝ ↦ P.eval (Real.cos τ) * -(Real.sin τ ^ (n - 2))) =
        fun τ ↦ -(Real.sin τ ^ (n - 2) * P.eval (Real.cos τ)) := funext fun _ ↦ by ring
    rw [hneg, intervalIntegral.integral_neg, h0, neg_zero]
  have hval : ∫ τ in (0 : ℝ)..Real.pi,
      (P.derivative.eval (Real.cos τ) * (-Real.sin τ)) *
        ∫ t in τ..Real.pi, Real.sin t ^ (n - 2) = -S := by
    have hbv : P.eval (Real.cos Real.pi) * (∫ s in Real.pi..Real.pi, Real.sin s ^ (n - 2)) -
        P.eval (Real.cos 0) * (∫ s in (0 : ℝ)..Real.pi, Real.sin s ^ (n - 2)) = -S := by
      rw [intervalIntegral.integral_same, mul_zero, zero_sub, Real.cos_zero,
        eval_sphericalLegendrePoly_one hn j, one_mul]
    linarith [hibp, horth, hbv]
  rw [hval, mul_neg, inv_mul_cancel₀ hSpos.ne']

end SpherePoincareKernel

/-! ### Section 2: $L^p$ spherical Poincaré inequality and global smoothing/Taylor bounds -/

section PoincareAndGlobalBounds

/-- **Exact $L^p$ spherical Green's representation** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
if `HasWeakSphereLaplaceBeltrami n p hn 1 g h`, then
`g - Y_0 g = -(sphericalAngularIntegralLp n p hn (spherePoincareWeight n) _ h)`. -/
theorem sub_zonalProjectionLp_zero_eq_neg_sphericalAngularIntegralLp {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {hn : 3 ≤ n} {g h : Lp ℝ p (σₛ n)}
    (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h) :
    g - zonalProjectionLp n p hn 0 g =
      -(sphericalAngularIntegralLp n p hn (spherePoincareWeight n)
        (intervalIntegrable_spherePoincareWeight n) h) := by
  refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [map_sub, map_sub, map_neg, zonalProjectionLp_zonalProjectionLp hn,
    zonalProjectionLp_sphericalAngularIntegralLp, hgh j, pow_one, smul_smul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hode := integral_spherePoincareWeight_mul_sphericalLegendrePoly hn hj
    simp only [hj.ne', ↓reduceIte, sub_zero]
    rw [mul_comm, hode, neg_one_smul, neg_neg, sub_self]

/-- **$L^p$ spherical Poincaré inequality** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
if `HasWeakSphereLaplaceBeltrami n p hn 1 g h`, then
`‖g - Y_0 g‖ ≤ (π ^ 2 / 4) * ‖h‖`. -/
theorem norm_sub_zonalProjectionLp_zero_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n}
    {g h : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h) :
    ‖g - zonalProjectionLp n p hn 0 g‖ ≤ (Real.pi ^ 2 / 4) * ‖h‖ := by
  rw [sub_zonalProjectionLp_zero_eq_neg_sphericalAngularIntegralLp hgh, norm_neg]
  have habs : ∫ u in (0 : ℝ)..Real.pi, |spherePoincareWeight n u| =
      ∫ u in (0 : ℝ)..Real.pi, spherePoincareWeight n u :=
    intervalIntegral.integral_congr fun u _ ↦ abs_of_nonneg (spherePoincareWeight_nonneg n u)
  exact (norm_sphericalAngularIntegralLp_le hn _ h).trans (by
    rw [habs]
    exact mul_le_mul_of_nonneg_right (integral_spherePoincareWeight_le n) (norm_nonneg h))

/-- Single-step translation bound in terms of `steklovMass`: for `0 < θ < π` and
`HasWeakSphereLaplaceBeltrami n p hn 1 g h`, `‖S_θ g - g‖ ≤ steklovMass n θ * ‖h‖`. -/
theorem norm_sphericalTranslationLp_sub_self_le_steklovMass {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) {g h : Lp ℝ p (σₛ n)}
    (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h) :
    ‖sphericalTranslationLp n p hn θ g - g‖ ≤ steklovMass n θ * ‖h‖ := by
  rw [sphericalTranslationLp_sub_self_eq_steklovMass_smul hθ0 hθpi hgh, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (steklovMass_nonneg hθ0.le hθpi.le)]
  exact mul_le_mul_of_nonneg_left (norm_sphericalSteklovLp_le hn θ h)
    (steklovMass_nonneg hθ0.le hθpi.le)

/-- Single-step translation bound on `[0, π / 2]`: for `θ ∈ [0, π / 2]` and
`HasWeakSphereLaplaceBeltrami n p hn 1 g h`, `‖S_θ g - g‖ ≤ (θ ^ 2 / 2) * ‖h‖`. -/
theorem norm_sphericalTranslationLp_sub_self_le_half_sq {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ Real.pi / 2) {g h : Lp ℝ p (σₛ n)}
    (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h) :
    ‖sphericalTranslationLp n p hn θ g - g‖ ≤ (θ ^ 2 / 2) * ‖h‖ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · simp [sphericalTranslationLp_zero]
  · exact (norm_sphericalTranslationLp_sub_self_le_steklovMass hθpos
      (hθhalf.trans_lt (half_lt_self Real.pi_pos)) hgh).trans
      (mul_le_mul_of_nonneg_right (steklovMass_le hθpos hθhalf) (norm_nonneg h))

/-- **Iterated difference bound on `[0, π / 2]`** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for `r : ℕ`, `θ ∈ [0, π / 2]`, and `HasWeakSphereLaplaceBeltrami n p hn r g h`,
`‖Δ_θ^r g‖ ≤ (θ ^ 2 / 2) ^ r * ‖h‖`. -/
theorem norm_sphericalDiffOp_le_half_sq_pow {n r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ Real.pi / 2) {g h : Lp ℝ p (σₛ n)}
    (hgh : HasWeakSphereLaplaceBeltrami n p hn r g h) :
    ‖sphericalDiffOp n p hn r θ g‖ ≤ (θ ^ 2 / 2) ^ r * ‖h‖ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · rcases eq_or_ne r 0 with rfl | hr
    · rw [HasWeakSphereLaplaceBeltrami.zero_order_iff.mp hgh]; simp
    · rw [sphericalDiffOp_at_zero hn (Nat.one_le_iff_ne_zero.mpr hr), zero_apply, norm_zero]
      exact mul_nonneg (pow_nonneg (by positivity) r) (norm_nonneg h)
  · have hθpi : θ < Real.pi := hθhalf.trans_lt (half_lt_self Real.pi_pos)
    rw [sphericalDiffOp_eq_steklovMass_pow_smul hθpos hθpi hgh, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (steklovMass_nonneg hθ0 hθpi.le) r)]
    have hVpow : ‖((sphericalSteklovLp n p hn θ) ^ r) h‖ ≤ ‖h‖ :=
      (ContinuousLinearMap.le_opNorm _ h).trans <|
        mul_le_of_le_one_left (norm_nonneg h) <|
          (opNorm_clm_pow_le _ r).trans <|
            pow_le_one₀ (norm_nonneg _) (opNorm_sphericalSteklovLp_le hn θ)
    exact (mul_le_mul_of_nonneg_left hVpow (pow_nonneg (steklovMass_nonneg hθ0 hθpi.le) r)).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (steklovMass_nonneg hθ0 hθpi.le) (steklovMass_le hθpos hθhalf) r)
        (norm_nonneg h))

/-- **Global iterated difference bound on `[0, π]`** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for `r : ℕ`, `θ ∈ [0, π]`, and `HasWeakSphereLaplaceBeltrami n p hn r g h`,
`‖Δ_θ^r g‖ ≤ (2 * θ ^ 2) ^ r * ‖h‖`. -/
theorem norm_sphericalDiffOp_le_of_hasWeakSphereLaplaceBeltrami {n r : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {g h : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn r g h) :
    ‖sphericalDiffOp n p hn r θ g‖ ≤ (2 * θ ^ 2) ^ r * ‖h‖ := by
  by_cases hθhalf : θ ≤ Real.pi / 2
  · exact (norm_sphericalDiffOp_le_half_sq_pow hθ0 hθhalf hgh).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg θ]) r) (norm_nonneg h))
  · push Not at hθhalf
    rcases eq_or_ne r 0 with rfl | hr
    · rw [HasWeakSphereLaplaceBeltrami.zero_order_iff.mp hgh]; simp
    · let K : Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
        -(sphericalAngularIntegralLp n p hn (spherePoincareWeight n)
          (intervalIntegrable_spherePoincareWeight n))
      have hK_norm : ‖K‖ ≤ Real.pi ^ 2 / 4 := by
        rw [norm_neg]
        have habs : ∫ u in (0 : ℝ)..Real.pi, |spherePoincareWeight n u| =
            ∫ u in (0 : ℝ)..Real.pi, spherePoincareWeight n u :=
          intervalIntegral.integral_congr fun u _ ↦ abs_of_nonneg (spherePoincareWeight_nonneg n u)
        exact (opNorm_sphericalAngularIntegralLp_le hn _).trans (by
          rw [habs]; exact integral_spherePoincareWeight_le n)
      have hrep : sphericalDiffOp n p hn r θ g = sphericalDiffOp n p hn r θ ((K ^ r) h) := by
        have hKpow : ∀ (k j : ℕ) (u : Lp ℝ p (σₛ n)),
            zonalProjectionLp n p hn j ((K ^ k) u) =
              (-(∫ t in (0 : ℝ)..Real.pi,
                spherePoincareWeight n t * (sphericalLegendrePoly n j).eval (Real.cos t))) ^ k •
                zonalProjectionLp n p hn j u := fun k j u ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              neg_apply, map_neg, zonalProjectionLp_sphericalAngularIntegralLp, ih, smul_smul,
              ← neg_smul, pow_succ']; congr 1; ring
        refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
        rw [map_sub, zonalProjectionLp_sphericalDiffOp, zonalProjectionLp_sphericalDiffOp,
          hKpow r j h, hgh j, smul_smul, smul_smul]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [zero_pow hr]
        · have hcoef : (-(∫ t in (0 : ℝ)..Real.pi,
                spherePoincareWeight n t * (sphericalLegendrePoly n j).eval (Real.cos t))) ^ r *
              (-((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2))) ^ r = 1 := by
            rw [← mul_pow]
            have h1 : -(∫ t in (0 : ℝ)..Real.pi,
                spherePoincareWeight n t * (sphericalLegendrePoly n j).eval (Real.cos t)) *
                (-((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2))) = 1 := by
              linarith [integral_spherePoincareWeight_mul_sphericalLegendrePoly hn hj]
            rw [h1, one_pow]
          rw [mul_assoc, hcoef, mul_one, sub_self]
      rw [hrep]
      have h1 : ‖sphericalDiffOp n p hn r θ ((K ^ r) h)‖ ≤ (Real.pi ^ 2 / 2) ^ r * ‖h‖ := by
        calc ‖sphericalDiffOp n p hn r θ ((K ^ r) h)‖
            ≤ (2 : ℝ) ^ r * ‖(K ^ r) h‖ := norm_sphericalDiffOp_le hn r θ _
          _ ≤ (2 : ℝ) ^ r * ((Real.pi ^ 2 / 4) ^ r * ‖h‖) :=
              mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right
                  ((opNorm_clm_pow_le K r).trans
                    (pow_le_pow_left₀ (norm_nonneg K) hK_norm r)) (norm_nonneg h)))
                (by positivity)
          _ = (Real.pi ^ 2 / 2) ^ r * ‖h‖ := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) r) (norm_nonneg h))

/-- **Global single-step translation bound on `[0, π]`** (`3 ≤ n`, `1 ≤ p ≤ ∞`):
for `θ ∈ [0, π]` and `HasWeakSphereLaplaceBeltrami n p hn 1 g h`,
`‖S_θ g - g‖ ≤ 2 * θ ^ 2 * ‖h‖`. -/
theorem norm_sphericalTranslationLp_sub_self_le_of_hasWeakSphereLaplaceBeltrami {n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {g h : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h) :
    ‖sphericalTranslationLp n p hn θ g - g‖ ≤ 2 * θ ^ 2 * ‖h‖ := by
  simpa only [sphericalDiffOp_one, sub_apply, ContinuousLinearMap.id_apply, pow_one] using
    norm_sphericalDiffOp_le_of_hasWeakSphereLaplaceBeltrami hθ0 hθpi hgh

/-- **Two-term Voronovskaya–Taylor bound** (`3 ≤ n`, `1 ≤ p ≤ ∞`, `0 < θ ≤ π / 2`):
if `HasWeakSphereLaplaceBeltrami n p hn 1 g h` and `HasWeakSphereLaplaceBeltrami n p hn 1 h h₂`,
then `‖S_θ g - g - G(θ) • h‖ ≤ G(θ) ^ 2 * ‖h₂‖`. -/
theorem norm_sphericalTranslationLp_sub_self_sub_steklovMass_smul_le {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2)
    {g h h₂ : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h)
    (hh₂ : HasWeakSphereLaplaceBeltrami n p hn 1 h h₂) :
    ‖sphericalTranslationLp n p hn θ g - g - (steklovMass n θ) • h‖ ≤
      (steklovMass n θ) ^ 2 * ‖h₂‖ := by
  have hθpi : θ < Real.pi := hθhalf.trans_lt (half_lt_self Real.pi_pos)
  have hGnn : 0 ≤ steklovMass n θ := steklovMass_nonneg hθ0.le hθpi.le
  rw [sphericalTranslationLp_sub_self_eq_steklovMass_smul hθ0 hθpi hgh, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hGnn]
  have hω : sphericalModulusOfSmoothness n p hn 1 h θ ≤ steklovMass n θ * ‖h₂‖ := by
    rw [sphericalModulusOfSmoothness_le_iff hn 1 h θ (mul_nonneg hGnn (norm_nonneg h₂))]
    intro u hu
    rw [sphericalDiffOp_one, sub_apply, ContinuousLinearMap.id_apply]
    exact (norm_sphericalTranslationLp_sub_self_le_steklovMass hu.1 (hu.2.trans_lt hθpi) hh₂).trans
      (mul_le_mul_of_nonneg_right (steklovMass_mono hu.1.le hu.2 hθpi) (norm_nonneg h₂))
  calc steklovMass n θ * ‖sphericalSteklovLp n p hn θ h - h‖
      ≤ steklovMass n θ * sphericalModulusOfSmoothness n p hn 1 h θ :=
        mul_le_mul_of_nonneg_left (norm_sphericalSteklovLp_sub_self_le hn hθ0 hθpi h) hGnn
    _ ≤ steklovMass n θ * (steklovMass n θ * ‖h₂‖) := mul_le_mul_of_nonneg_left hω hGnn
    _ = (steklovMass n θ) ^ 2 * ‖h₂‖ := by ring

/-- **Quartic Voronovskaya–Taylor bound** (`3 ≤ n`, `1 ≤ p ≤ ∞`, `0 < θ ≤ π / 2`):
`‖S_θ g - g - G(θ) • h‖ ≤ (θ ^ 4 / 4) * ‖h₂‖`. -/
theorem norm_sphericalTranslationLp_sub_self_sub_steklovMass_smul_le_quartic {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {hn : 3 ≤ n} {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2)
    {g h h₂ : Lp ℝ p (σₛ n)} (hgh : HasWeakSphereLaplaceBeltrami n p hn 1 g h)
    (hh₂ : HasWeakSphereLaplaceBeltrami n p hn 1 h h₂) :
    ‖sphericalTranslationLp n p hn θ g - g - (steklovMass n θ) • h‖ ≤ (θ ^ 4 / 4) * ‖h₂‖ := by
  have hθpi : θ < Real.pi := hθhalf.trans_lt (half_lt_self Real.pi_pos)
  have hsq : (steklovMass n θ) ^ 2 ≤ θ ^ 4 / 4 :=
    (pow_le_pow_left₀ (steklovMass_nonneg hθ0.le hθpi.le) (steklovMass_le hθ0 hθhalf) 2).trans_eq
      (by ring)
  exact (norm_sphericalTranslationLp_sub_self_sub_steklovMass_smul_le hθ0 hθhalf hgh hh₂).trans
    (mul_le_mul_of_nonneg_right hsq (norm_nonneg h₂))

end PoincareAndGlobalBounds

end

end MvPolynomial
