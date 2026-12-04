module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussDecay

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Tail and Boundary-Layer Estimates for Anisotropic Gaussian Operators

This module establishes the off-dilated-box $L^1$ tail decay and box-constant $L^2$ boundary-layer
estimates for `anisoGaussAvg`:
- `dilAnisoBox`, `measurableSet_dilAnisoBox`, `anisoBox_subset_dilAnisoBox`, `volume_dilAnisoBox`;
- `lintegral_anisoGaussAvg_tail_le` (off-dilated-box $L^1$ tail bound for $k < r$);
- `lintegral_anisoGaussAvg_sub_self_sq_le_of_box_const` (box-constant $L^2$ boundary layer for
  $k \le m$).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.ContinuousPolyVar

section TailAndBoundary

/-- 1D first-moment integrability and bound for the Gaussian kernel:
`∫ |t| * s⁻¹ exp(-π (t/s)²) ≤ s`. -/
private lemma integrable_abs_mul_gauss1D (s : ℝ) (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ |t| * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2))) volume := by
  have h1 : Integrable (fun t : ℝ ↦ s * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2))) volume := by
    have hg := integrable_exp_neg_mul_sq (show 0 < Real.pi / (2 * s ^ 2) by positivity)
    exact ((hg.const_mul s⁻¹).const_mul s).congr (ae_of_all _ fun t ↦ by
      dsimp only; congr 3; ring)
  refine Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hu : |t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2) ≤ 1 := by
    have hquad : |t / s| ≤ 1 + Real.pi * (t / s) ^ 2 / 2 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hsq : |t / s| ^ 2 = (t / s) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|t / s| - 1), hsq, hpi, sq_nonneg (t / s)]
    have hexp : 1 + Real.pi * (t / s) ^ 2 / 2 ≤ Real.exp (Real.pi * (t / s) ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (Real.pi * (t / s) ^ 2 / 2)]
    calc |t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2)
        ≤ Real.exp (Real.pi * (t / s) ^ 2 / 2) * Real.exp (-Real.pi * (t / s) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hquad.trans hexp) (Real.exp_nonneg _)
      _ = 1 := by
          rw [← Real.exp_add, show Real.pi * (t / s) ^ 2 / 2 + -Real.pi * (t / s) ^ 2 / 2 = 0
            by ring, Real.exp_zero]
  have hsplit : Real.exp (-Real.pi * (t / s) ^ 2) =
      Real.exp (-Real.pi * (t / s) ^ 2 / 2) * Real.exp (-Real.pi * (t / s) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hts : |t| * s⁻¹ = |t / s| := by rw [abs_div, abs_of_pos hs, div_eq_mul_inv]
  calc |t| * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2))
      = (|t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) *
          Real.exp (-Real.pi * (t / s) ^ 2 / 2) := by rw [← mul_assoc, hts, hsplit]; ring
    _ ≤ 1 * Real.exp (-Real.pi * (t / s) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
    _ = s * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) := by field_simp [hs.ne']

private lemma integral_abs_mul_gauss1D_le (s : ℝ) (hs : 0 < s) :
    ∫ t : ℝ, |t| * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2)) ≤ s := by
  have hpt : ∀ t : ℝ,
      |t| * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2)) ≤
        (s / Real.sqrt 2) * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) := by
    intro t
    have hu : |t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2) ≤ 1 / Real.sqrt 2 := by
      have hquad : Real.sqrt 2 * |t / s| ≤ 1 + Real.pi * (t / s) ^ 2 / 2 := by
        have hpi : 2 ≤ Real.pi := Real.two_le_pi
        have hsq : |t / s| ^ 2 = (t / s) ^ 2 := sq_abs _
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [sq_nonneg (|t / s| - Real.sqrt 2 / 2), h2, hsq, hpi, sq_nonneg (t / s)]
      have hexp : 1 + Real.pi * (t / s) ^ 2 / 2 ≤ Real.exp (Real.pi * (t / s) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (Real.pi * (t / s) ^ 2 / 2)]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      calc |t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2) * Real.sqrt 2
          = Real.sqrt 2 * |t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2) := by ring
        _ ≤ Real.exp (Real.pi * (t / s) ^ 2 / 2) * Real.exp (-Real.pi * (t / s) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (hquad.trans hexp) (Real.exp_nonneg _)
        _ = 1 := by
            rw [← Real.exp_add, show Real.pi * (t / s) ^ 2 / 2 + -Real.pi * (t / s) ^ 2 / 2 = 0
              by ring, Real.exp_zero]
    have hsplit : Real.exp (-Real.pi * (t / s) ^ 2) =
        Real.exp (-Real.pi * (t / s) ^ 2 / 2) * Real.exp (-Real.pi * (t / s) ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hts : |t| * s⁻¹ = |t / s| := by rw [abs_div, abs_of_pos hs, div_eq_mul_inv]
    calc |t| * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2))
        = (|t / s| * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) *
            Real.exp (-Real.pi * (t / s) ^ 2 / 2) := by rw [← mul_assoc, hts, hsplit]; ring
      _ ≤ (1 / Real.sqrt 2) * Real.exp (-Real.pi * (t / s) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
      _ = (s / Real.sqrt 2) * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) := by
          field_simp [hs.ne']
  have hintW : Integrable (fun t : ℝ ↦ s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) volume := by
    have hg := integrable_exp_neg_mul_sq (show 0 < Real.pi / (2 * s ^ 2) by positivity)
    exact (hg.const_mul s⁻¹).congr (ae_of_all _ fun t ↦ by dsimp only; congr 2; ring)
  have h1d : ∫ t : ℝ, s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2) = Real.sqrt 2 := by
    have hrw : (fun t : ℝ ↦ Real.exp (-Real.pi * (t / s) ^ 2 / 2)) =
        fun t ↦ (fun u : ℝ ↦ Real.exp (-(Real.pi / 2) * u ^ 2)) (t / s) := by
      ext t; congr 1; ring
    rw [integral_const_mul, hrw,
      Measure.integral_comp_div (fun u : ℝ ↦ Real.exp (-(Real.pi / 2) * u ^ 2)) s,
      abs_of_pos hs, smul_eq_mul, integral_gaussian (Real.pi / 2),
      show Real.pi / (Real.pi / 2) = 2 by field_simp [Real.pi_ne_zero],
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  calc ∫ t : ℝ, |t| * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2))
      ≤ ∫ t : ℝ, (s / Real.sqrt 2) * (s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2)) :=
        integral_mono (integrable_abs_mul_gauss1D s hs) (hintW.const_mul _) hpt
    _ = (s / Real.sqrt 2) * ∫ t : ℝ, s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2 / 2) :=
        integral_const_mul _ _
    _ = s := by
        rw [h1d]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-- $d$-dimensional first-moment bound for `anisoGaussKernel d k`:
`∫⁻ |z j| * K_k(z) ≤ anisoScale j k`. -/
private lemma lintegral_abs_coord_mul_anisoGaussKernel_le (d k : ℕ) (j : Fin d) :
    ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (|z j| * anisoGaussKernel d k z) ≤
      ENNReal.ofReal (anisoScale j k) := by
  classical
  let φ : Fin d → ℝ → ℝ := fun i t ↦
    if i = j then |t| * ((anisoScale i k)⁻¹ * Real.exp (-Real.pi * (t / anisoScale i k) ^ 2))
    else (anisoScale i k)⁻¹ * Real.exp (-Real.pi * (t / anisoScale i k) ^ 2)
  have hφ_nn : ∀ i t, 0 ≤ φ i t := fun i t ↦ by
    have hi := anisoScale_pos i k
    dsimp [φ]; split_ifs <;> positivity
  have hprod : ∀ z : Fin d → ℝ, |z j| * anisoGaussKernel d k z = ∏ i : Fin d, φ i (z i) := by
    intro z
    have hK : anisoGaussKernel d k z = ∏ i : Fin d,
        (anisoScale i k)⁻¹ * Real.exp (-Real.pi * (z i / anisoScale i k) ^ 2) := by
      simp only [anisoGaussKernel_def, anisoScale_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      · rw [zpow_neg, ← Nat.cast_add_one, ← Nat.cast_mul, zpow_natCast, mul_comm]
      · congr 1; rw [mul_comm k]
    rw [hK, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ φ i (z i)) (Finset.mem_univ j), ← mul_assoc]
    congr 1
    · simp [φ]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [φ, (Finset.mem_erase.mp hi).1]
  have hint_prod : Integrable (fun z : Fin d → ℝ ↦ ∏ i : Fin d, φ i (z i)) volume := by
    refine MeasureTheory.Integrable.fintype_prod fun i ↦ ?_
    dsimp [φ]; split_ifs
    · exact integrable_abs_mul_gauss1D (anisoScale i k) (anisoScale_pos i k)
    · exact integrable_gauss1D (anisoScale i k) (anisoScale_pos i k)
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
      (ae_of_all _ fun z ↦ Finset.prod_nonneg fun i _ ↦ hφ_nn i (z i)),
    MeasureTheory.integral_fintype_prod_volume_eq_prod (f := φ),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hother : ∀ i ∈ Finset.univ.erase j, ∫ t : ℝ, φ i t = 1 := fun i hi ↦ by
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp only [φ, hne, ↓reduceIte]
    exact integral_gauss1D (anisoScale i k) (anisoScale_pos i k)
  rw [Finset.prod_eq_one hother, mul_one]
  simp only [φ, ↓reduceIte]
  exact ENNReal.ofReal_le_ofReal (integral_abs_mul_gauss1D_le (anisoScale j k) (anisoScale_pos j k))

/-- Concentric `3`-fold anisotropic dilation of `anisoBox d r m`. -/
public noncomputable def dilAnisoBox (d r : ℕ) (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j : Fin d ↦
    Set.Ico (((m j : ℝ) - 1) * anisoScale j r) (((m j : ℝ) + 2) * anisoScale j r)

public theorem measurableSet_dilAnisoBox (d r : ℕ) (m : Fin d → ℤ) :
    MeasurableSet (dilAnisoBox d r m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

public theorem anisoBox_subset_dilAnisoBox (d r : ℕ) (m : Fin d → ℤ) :
    anisoBox d r m ⊆ dilAnisoBox d r m := fun _ hx j _ ↦ by
  have hx' := hx j trivial; rw [Set.mem_Ico] at hx' ⊢
  constructor <;> linarith [anisoScale_pos j r]

public theorem volume_dilAnisoBox (d r : ℕ) (m : Fin d → ℤ) :
    volume (dilAnisoBox d r m) = ENNReal.ofReal ((3 : ℝ) ^ d) * volume (anisoBox d r m) := by
  rw [dilAnisoBox, volume_pi_pi]
  have hcoord : ∀ j : Fin d,
      volume (Set.Ico (((m j : ℝ) - 1) * anisoScale j r) (((m j : ℝ) + 2) * anisoScale j r)) =
        ENNReal.ofReal 3 * ENNReal.ofReal (anisoScale j r) := fun j ↦ by
    rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3) d]
  congr 1
  rw [volume_anisoBox, two_pow_anisoDim_mul,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (anisoScale_pos j r).le]

/-- **Off-dilated-box tail bound**: if `k < r` and `b` is supported on `anisoBox d r m`, then
`∫⁻_{x ∉ dilAnisoBox d r m} ‖G_k b x‖ₑ ≤ (2 d 2^{-(r-k)}) * ∫⁻ ‖b‖ₑ`. -/
public theorem lintegral_anisoGaussAvg_tail_le {d k r : ℕ} (hkr : k < r) (m : Fin d → ℤ)
    {b : (Fin d → ℝ) → ℂ} (hb : Measurable b)
    (hb_supp : ∀ y, y ∉ anisoBox d r m → b y = 0) :
    ∫⁻ x in (dilAnisoBox d r m)ᶜ, ‖anisoGaussAvg d k b x‖ₑ ≤
      ENNReal.ofReal (2 * (d : ℝ) * (2 : ℝ) ^ (-(r - k : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖b y‖ₑ := by
  have hsep : ∀ x ∈ (dilAnisoBox d r m)ᶜ, ∀ y ∈ anisoBox d r m,
      (1 : ℝ) ≤ ∑ j : Fin d, |y j - x j| / anisoScale j r := by
    intro x hx y hy
    have hex : ∃ j : Fin d, x j ∉
        Set.Ico (((m j : ℝ) - 1) * anisoScale j r) (((m j : ℝ) + 2) * anisoScale j r) := by
      by_contra hall; push Not at hall
      exact hx fun j _ ↦ hall j
    obtain ⟨j, hj⟩ := hex
    have hyj := hy j trivial; rw [Set.mem_Ico] at hyj hj; push Not at hj
    have hdist : anisoScale j r ≤ |y j - x j| := by
      by_cases hlt : x j < ((m j : ℝ) - 1) * anisoScale j r
      · rw [abs_of_nonneg (by linarith [anisoScale_pos j r])]; linarith
      · have hge := hj (not_lt.mp hlt)
        rw [abs_of_neg (by linarith [anisoScale_pos j r])]; linarith
    calc (1 : ℝ) ≤ |y j - x j| / anisoScale j r :=
          (one_le_div (anisoScale_pos j r)).mpr hdist
      _ ≤ ∑ i : Fin d, |y i - x i| / anisoScale i r :=
          Finset.single_le_sum (f := fun i : Fin d ↦ |y i - x i| / anisoScale i r)
            (fun i _ ↦ div_nonneg (abs_nonneg _) (anisoScale_pos i r).le)
            (Finset.mem_univ j)
  have hpt : ∀ x ∈ (dilAnisoBox d r m)ᶜ,
      ‖anisoGaussAvg d k b x‖ₑ ≤
        ∑ j : Fin d, ∫⁻ y : Fin d → ℝ,
          ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
            ‖b y‖ₑ := by
    intro x hx
    have hshift : anisoGaussAvg d k b x =
        ∫ y : Fin d → ℝ, (anisoGaussKernel d k (y - x) : ℂ) * b y := by
      simp only [anisoGaussAvg_def]
      rw [← integral_add_right_eq_self
        (fun y ↦ (anisoGaussKernel d k y : ℂ) * b (x + y)) (-x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sub_eq_add_neg])
    rw [hshift]
    calc ‖∫ y : Fin d → ℝ, (anisoGaussKernel d k (y - x) : ℂ) * b y‖ₑ
        ≤ ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k (y - x) : ℂ) * b y‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y : Fin d → ℝ,
            ∑ j : Fin d,
              ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
                ‖b y‖ₑ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ anisoBox d r m
          · rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
              anisoGaussKernel_eq_anisoGaussKernelZ,
              Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (k : ℤ) (y - x)),
              ← Finset.sum_mul,
              ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg
                (div_nonneg (abs_nonneg _) (anisoScale_pos j r).le)
                (anisoGaussKernelZ_nonneg d (k : ℤ) (y - x)))]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            rw [← Finset.sum_mul]
            exact le_mul_of_one_le_left (anisoGaussKernelZ_nonneg d (k : ℤ) (y - x))
              (hsep x hx y hy)
          · simp [hb_supp y hy]
      _ = ∑ j : Fin d, ∫⁻ y : Fin d → ℝ,
            ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
              ‖b y‖ₑ := by
          refine lintegral_finsetSum Finset.univ fun j _ ↦ ?_
          have hK_m : Measurable (fun y : Fin d → ℝ ↦ anisoGaussKernel d k (y - x)) :=
            ((continuous_anisoGaussKernelZ d (k : ℤ)).comp
              (continuous_id.sub (continuous_const (y := x)))
              |>.congr fun y ↦ by simp [anisoGaussKernel_eq_anisoGaussKernelZ]).measurable
          have hm1 : Measurable (fun y : Fin d → ℝ ↦ |y j - x j| / anisoScale j r) :=
            ((continuous_abs.comp ((continuous_apply j).sub continuous_const)).div_const
              _).measurable
          exact (ENNReal.measurable_ofReal.comp (hm1.mul hK_m)).mul hb.eNorm
  have hjoint_all : ∀ j : Fin d, Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ENNReal.ofReal (|p.2 j - p.1 j| / anisoScale j r * anisoGaussKernel d k (p.2 - p.1)) *
        ‖b p.2‖ₑ := fun j ↦ by
    have hK_m : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        anisoGaussKernel d k (p.2 - p.1) :=
      ((continuous_anisoGaussKernelZ d (k : ℤ)).comp (continuous_snd.sub continuous_fst)
        |>.congr fun p ↦ by simp [anisoGaussKernel_eq_anisoGaussKernelZ]).measurable
    have hm1 : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        |p.2 j - p.1 j| / anisoScale j r :=
      ((continuous_abs.comp (((continuous_apply j).comp continuous_snd).sub
        ((continuous_apply j).comp continuous_fst))).div_const _).measurable
    exact (ENNReal.measurable_ofReal.comp (hm1.mul hK_m)).mul (hb.eNorm.comp measurable_snd)
  calc ∫⁻ x in (dilAnisoBox d r m)ᶜ, ‖anisoGaussAvg d k b x‖ₑ
      ≤ ∫⁻ x in (dilAnisoBox d r m)ᶜ,
          ∑ j : Fin d, ∫⁻ y : Fin d → ℝ,
            ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
              ‖b y‖ₑ :=
        setLIntegral_mono_ae' (measurableSet_dilAnisoBox d r m).compl
          (ae_of_all _ fun x hx ↦ hpt x hx)
    _ ≤ ∫⁻ x : Fin d → ℝ,
          ∑ j : Fin d, ∫⁻ y : Fin d → ℝ,
            ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
              ‖b y‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∑ j : Fin d, ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ,
          ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
            ‖b y‖ₑ :=
        lintegral_finsetSum Finset.univ fun j _ ↦ (hjoint_all j).lintegral_prod_right'
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * (2 : ℝ) ^ (-(r - k : ℤ))) *
          ∫⁻ y : Fin d → ℝ, ‖b y‖ₑ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [lintegral_lintegral_swap (hjoint_all j).aemeasurable]
        have hinner : ∀ y : Fin d → ℝ,
            ∫⁻ x : Fin d → ℝ,
              ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
                ‖b y‖ₑ ≤
              ENNReal.ofReal (2 * (2 : ℝ) ^ (-(r - k : ℤ))) * ‖b y‖ₑ := fun y ↦ by
          rw [lintegral_mul_const' _ _ eNorm_ne_top]
          refine mul_le_mul_left ?_ _
          have hsub_eq : (fun x : Fin d → ℝ ↦
                ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x))) =
              fun x ↦ ENNReal.ofReal ((anisoScale j r)⁻¹) *
                ENNReal.ofReal (|(x + (-y)) j| * anisoGaussKernel d k (x + (-y))) := by
            ext x
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (anisoScale_pos j r).le)]
            congr 1
            have hKneg : anisoGaussKernel d k (y - x) = anisoGaussKernel d k (x + (-y)) := by
              simp only [anisoGaussKernel_eq_anisoGaussKernelZ]
              rw [← anisoGaussKernelZ_neg]; congr 1; abel
            have habs : |y j - x j| = |(x + (-y)) j| := by
              rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, abs_sub_comm]
            rw [hKneg, habs, div_eq_inv_mul, mul_assoc]
          rw [hsub_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right_eq_self
              (fun z : Fin d → ℝ ↦ ENNReal.ofReal (|z j| * anisoGaussKernel d k z)) (-y)]
          calc ENNReal.ofReal ((anisoScale j r)⁻¹) *
                ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (|z j| * anisoGaussKernel d k z)
              ≤ ENNReal.ofReal ((anisoScale j r)⁻¹) * ENNReal.ofReal (anisoScale j k) :=
                mul_le_mul_right (lintegral_abs_coord_mul_anisoGaussKernel_le d k j) _
            _ = ENNReal.ofReal (anisoScale j k / anisoScale j r) := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (anisoScale_pos j r).le),
                  inv_mul_eq_div]
            _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(r - k : ℤ))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hdiv : anisoScale j k / anisoScale j r =
                    (2 : ℝ) ^ (-(((r - k : ℕ) * (j.1 + 1) : ℕ) : ℤ)) := by
                  simp only [anisoScale_def, ← zpow_natCast,
                    ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
                  congr 1; push_cast [Nat.cast_sub hkr.le]; ring
                rw [hdiv]
                have hle : (2 : ℝ) ^ (-(((r - k : ℕ) * (j.1 + 1) : ℕ) : ℤ)) ≤
                    (2 : ℝ) ^ (-(r - k : ℤ)) := by
                  refine zpow_le_zpow_right₀ (by norm_num) ?_
                  have h1 : (r - k : ℕ) ≤ (r - k) * (j.1 + 1) :=
                    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                  omega
                linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(r - k : ℤ))]
        calc ∫⁻ y : Fin d → ℝ, ∫⁻ x : Fin d → ℝ,
                ENNReal.ofReal (|y j - x j| / anisoScale j r * anisoGaussKernel d k (y - x)) *
                  ‖b y‖ₑ
            ≤ ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (2 * (2 : ℝ) ^ (-(r - k : ℤ))) * ‖b y‖ₑ :=
              lintegral_mono hinner
          _ = ENNReal.ofReal (2 * (2 : ℝ) ^ (-(r - k : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖b y‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * (d : ℝ) * (2 : ℝ) ^ (-(r - k : ℤ))) * ∫⁻ y : Fin d → ℝ, ‖b y‖ₑ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; ring

/-- **Boundary-layer $L^2$ estimate**: if `h` is constant on every `m`-box and `k ≤ m`, then
`∫⁻ ‖G_k h - h‖ₑ² ≤ 8 d 2^(-(m - k)) * ∫⁻ ‖h‖ₑ²`. -/
public theorem lintegral_anisoGaussAvg_sub_self_sq_le_of_box_const {d k m : ℕ} (hkm : k ≤ m)
    {h : (Fin d → ℝ) → ℂ} (hh : Measurable h) (hh2 : MemLp h 2 volume)
    (hconst : ∀ n : Fin d → ℤ, ∀ x ∈ anisoBox d m n, ∀ y ∈ anisoBox d m n, h x = h y) :
    ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k h x - h x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (8 * (d : ℝ) * (2 : ℝ) ^ (-(m - k : ℤ))) *
        ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := by
  have hmeas_ne : ∀ w : Fin d → ℝ,
      MeasurableSet {x : Fin d → ℝ | anisoBoxIndex d m (x + w) ≠ anisoBoxIndex d m x} := by
    intro w
    have hcomp : {x : Fin d → ℝ | anisoBoxIndex d m (x + w) = anisoBoxIndex d m x} =
        ⋃ n : Fin d → ℤ, ((· + w) ⁻¹' anisoBox d m n) ∩ anisoBox d m n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, mem_anisoBox_iff]
      exact ⟨fun h ↦ ⟨anisoBoxIndex d m x, h, rfl⟩, fun ⟨n, h1, h2⟩ ↦ h1.trans h2.symm⟩
    have heq_m :
        MeasurableSet {x : Fin d → ℝ | anisoBoxIndex d m (x + w) = anisoBoxIndex d m x} := by
      rw [hcomp]
      exact MeasurableSet.iUnion fun n ↦
        ((measurable_id.add measurable_const) (measurableSet_anisoBox d m n)).inter
          (measurableSet_anisoBox d m n)
    exact heq_m.compl
  have hshift_sq : ∀ y : Fin d → ℝ,
      ∫⁻ x : Fin d → ℝ, ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (4 * ∑ j : Fin d, |y j| / anisoScale j m) *
          ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := by
    intro y
    let E : Set (Fin d → ℝ) := {x | anisoBoxIndex d m (x + y) ≠ anisoBoxIndex d m x}
    have hE_meas : MeasurableSet E := hmeas_ne y
    have hvan : ∀ x, x ∉ E → h (x + y) - h x = 0 := fun x hx ↦ by
      have heq : anisoBoxIndex d m (x + y) = anisoBoxIndex d m x := by
        by_contra hne; exact hx hne
      have hxy : x + y ∈ anisoBox d m (anisoBoxIndex d m x) := by
        rw [← heq]; exact mem_anisoBox_self d m (x + y)
      rw [hconst _ (x + y) hxy x (mem_anisoBox_self d m x), sub_self]
    have hE_int_all : ∀ w : Fin d → ℝ,
        ∫⁻ x in {x | anisoBoxIndex d m (x + w) ≠ anisoBoxIndex d m x}, ‖h x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (∑ j : Fin d, |w j| / anisoScale j m) *
            ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := by
      intro w
      let Ew : Set (Fin d → ℝ) := {x | anisoBoxIndex d m (x + w) ≠ anisoBoxIndex d m x}
      have hEw_meas : MeasurableSet Ew := hmeas_ne w
      have hEw_split : ∀ n : Fin d → ℤ,
          volume (Ew ∩ anisoBox d m n) ≤
            ENNReal.ofReal (∑ j : Fin d, |w j| / anisoScale j m) * volume (anisoBox d m n) := by
        intro n
        let B : Fin d → Set (Fin d → ℝ) := fun j ↦
          Set.univ.pi fun i : Fin d ↦
            if i = j then
              Set.Ico ((n i : ℝ) * anisoScale i m) (((n i : ℝ) + 1) * anisoScale i m) ∩
                (Set.Ico ((n i : ℝ) * anisoScale i m - w i)
                  (((n i : ℝ) + 1) * anisoScale i m - w i))ᶜ
            else Set.Ico ((n i : ℝ) * anisoScale i m) (((n i : ℝ) + 1) * anisoScale i m)
        have hsub : Ew ∩ anisoBox d m n ⊆ ⋃ j : Fin d, B j := by
          intro x ⟨hxE, hxQ⟩
          have hnot : x + w ∉ anisoBox d m n := fun hxy ↦
            hxE (by rw [mem_anisoBox_iff.mp hxy, mem_anisoBox_iff.mp hxQ])
          have hex : ∃ j : Fin d,
              x j + w j ∉ Set.Ico ((n j : ℝ) * anisoScale j m)
                (((n j : ℝ) + 1) * anisoScale j m) := by
            by_contra hall; push Not at hall
            exact hnot fun j _ ↦ hall j
          obtain ⟨j, hj⟩ := hex
          refine Set.mem_iUnion.mpr ⟨j, fun i _ ↦ ?_⟩
          dsimp [B]; split_ifs with hij
          · subst hij
            refine ⟨hxQ i trivial, fun hmem ↦ hj ?_⟩
            rw [Set.mem_Ico] at hmem ⊢; constructor <;> linarith
          · exact hxQ i trivial
        have hBvol : ∀ j : Fin d,
            volume (B j) ≤ ENNReal.ofReal (|w j| / anisoScale j m) * volume (anisoBox d m n) := by
          intro j
          classical
          rw [volume_pi_pi]
          let a := (n j : ℝ) * anisoScale j m
          let b := ((n j : ℝ) + 1) * anisoScale j m
          have h1d : volume (Set.Ico a b ∩ (Set.Ico (a - w j) (b - w j))ᶜ) ≤
              ENNReal.ofReal |w j| := by
            by_cases hw0 : 0 ≤ w j
            · have hsub1 : Set.Ico a b ∩ (Set.Ico (a - w j) (b - w j))ᶜ ⊆
                  Set.Ico (b - w j) b := fun t ⟨ht1, ht2⟩ ↦ by
                rw [Set.mem_Ico] at ht1 ⊢
                refine ⟨?_, ht1.2⟩
                by_contra hlt; push Not at hlt
                exact ht2 ⟨by linarith, hlt⟩
              exact (measure_mono hsub1).trans_eq (by
                rw [Real.volume_Ico, sub_sub_cancel, abs_of_nonneg hw0])
            · have hw' : w j ≤ 0 := le_of_not_ge hw0
              have hsub1 : Set.Ico a b ∩ (Set.Ico (a - w j) (b - w j))ᶜ ⊆
                  Set.Ico a (a - w j) := fun t ⟨ht1, ht2⟩ ↦ by
                rw [Set.mem_Ico] at ht1 ⊢
                refine ⟨ht1.1, ?_⟩
                by_contra hge; push Not at hge
                exact ht2 ⟨hge, by linarith⟩
              exact (measure_mono hsub1).trans_eq (by
                rw [Real.volume_Ico, sub_sub_cancel_left, abs_of_nonpos hw'])
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hvol_split : volume (anisoBox d m n) =
              ENNReal.ofReal (anisoScale j m) *
                ∏ i ∈ Finset.univ.erase j,
                  volume (Set.Ico ((n i : ℝ) * anisoScale i m)
                    (((n i : ℝ) + 1) * anisoScale i m)) := by
            rw [anisoBox_def, volume_pi_pi,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            congr 1; rw [Real.volume_Ico]; congr 1; ring
          rw [hvol_split, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _)
            (anisoScale_pos j m).le), div_mul_cancel₀ _ (anisoScale_pos j m).ne']
          have herase : ∏ i ∈ Finset.univ.erase j,
                volume (if i = j then
                  Set.Ico ((n i : ℝ) * anisoScale i m) (((n i : ℝ) + 1) * anisoScale i m) ∩
                    (Set.Ico ((n i : ℝ) * anisoScale i m - w i)
                      (((n i : ℝ) + 1) * anisoScale i m - w i))ᶜ
                else Set.Ico ((n i : ℝ) * anisoScale i m) (((n i : ℝ) + 1) * anisoScale i m)) =
              ∏ i ∈ Finset.univ.erase j,
                volume (Set.Ico ((n i : ℝ) * anisoScale i m) (((n i : ℝ) + 1) * anisoScale i m)) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
          rw [herase]; simp only [↓reduceIte]
          exact mul_le_mul_left h1d _
        calc volume (Ew ∩ anisoBox d m n)
            ≤ volume (⋃ j : Fin d, B j) := measure_mono hsub
          _ ≤ ∑ j : Fin d, volume (B j) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ j : Fin d, ENNReal.ofReal (|w j| / anisoScale j m) * volume (anisoBox d m n) :=
              Finset.sum_le_sum fun j _ ↦ hBvol j
          _ = ENNReal.ofReal (∑ j : Fin d, |w j| / anisoScale j m) * volume (anisoBox d m n) := by
              rw [← Finset.sum_mul,
                ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (abs_nonneg _)
                  (anisoScale_pos j m).le]
      have hunion : Ew = ⋃ n : Fin d → ℤ, Ew ∩ anisoBox d m n := by
        rw [← Set.inter_iUnion, iUnion_anisoBox, Set.inter_univ]
      have hdisj : Pairwise (Function.onFun Disjoint fun n : Fin d → ℤ ↦ Ew ∩ anisoBox d m n) :=
        fun n₁ n₂ hne ↦ (pairwiseDisjoint_anisoBox d m hne).mono Set.inter_subset_right
          Set.inter_subset_right
      change ∫⁻ x in Ew, ‖h x‖ₑ ^ (2 : ℝ) ≤ _
      rw [hunion, lintegral_iUnion (fun n ↦ hEw_meas.inter (measurableSet_anisoBox d m n)) hdisj,
        ← setLIntegral_univ (f := fun x ↦ ‖h x‖ₑ ^ (2 : ℝ)), ← iUnion_anisoBox d m,
        lintegral_iUnion (measurableSet_anisoBox d m) (pairwiseDisjoint_anisoBox d m),
        ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      let c := h (anisoBoxCorner d m n)
      have hcn : ∀ x ∈ anisoBox d m n, ‖h x‖ₑ ^ (2 : ℝ) = ‖c‖ₑ ^ (2 : ℝ) := fun x hx ↦ by
        rw [hconst n x hx (anisoBoxCorner d m n) (anisoBoxCorner_mem d m n)]
      rw [setLIntegral_congr_fun (hEw_meas.inter (measurableSet_anisoBox d m n))
          (fun x hx ↦ hcn x hx.2), setLIntegral_const,
        setLIntegral_congr_fun (measurableSet_anisoBox d m n) hcn, setLIntegral_const,
        mul_left_comm]
      exact mul_le_mul_right (hEw_split n) _
    have hE_int : ∫⁻ x in E, ‖h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (∑ j : Fin d, |y j| / anisoScale j m) *
          ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := hE_int_all y
    have hE_shift : ∫⁻ x in E, ‖h (x + y)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (∑ j : Fin d, |y j| / anisoScale j m) *
          ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := by
      let E' : Set (Fin d → ℝ) := {z | anisoBoxIndex d m (z + (-y)) ≠ anisoBoxIndex d m z}
      have hE'_meas : MeasurableSet E' := hmeas_ne (-y)
      have hpre : (· + y) ⁻¹' E' = E := by ext x; simp [E, E', eq_comm]
      have hshift_eq : ∫⁻ x in E, ‖h (x + y)‖ₑ ^ (2 : ℝ) =
          ∫⁻ z in E', ‖h z‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_indicator hE_meas, ← lintegral_indicator hE'_meas,
          ← lintegral_add_right_eq_self (E'.indicator fun z ↦ ‖h z‖ₑ ^ (2 : ℝ)) y]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ E
        · have hx' : x + y ∈ E' := by rwa [← hpre] at hx
          simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : x + y ∉ E' := by rwa [← hpre] at hx
          simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hshift_eq]
      simpa only [Pi.neg_apply, abs_neg] using hE_int_all (-y)
    have htri : ∀ x : Fin d → ℝ,
        ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) ≤
          2 * ‖h (x + y)‖ₑ ^ (2 : ℝ) + 2 * ‖h x‖ₑ ^ (2 : ℝ) := fun x ↦ by
      have h1 : ‖h (x + y) - h x‖ₑ ≤ ‖h (x + y)‖ₑ + ‖h x‖ₑ := eNorm_sub_le
      have h2 : (‖h (x + y)‖ₑ + ‖h x‖ₑ) ^ (2 : ℝ) ≤
          2 * ‖h (x + y)‖ₑ ^ (2 : ℝ) + 2 * ‖h x‖ₑ ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
          ENNReal.rpow_natCast, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
        set a : NNReal := ‖h (x + y)‖₊
        set b : NNReal := ‖h x‖₊
        have hcoe : ((a + b : NNReal) ^ 2 : NNReal) ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
          rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
        simpa [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_mul] using
          ENNReal.coe_le_coe.mpr hcoe
      exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans h2
    calc ∫⁻ x : Fin d → ℝ, ‖h (x + y) - h x‖ₑ ^ (2 : ℝ)
        = ∫⁻ x in E, ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) := by
          rw [← lintegral_indicator hE_meas]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ E
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx, hvan x hx]
      _ ≤ ∫⁻ x in E, (2 * ‖h (x + y)‖ₑ ^ (2 : ℝ) + 2 * ‖h x‖ₑ ^ (2 : ℝ)) :=
          setLIntegral_mono_ae' hE_meas (ae_of_all _ fun x _ ↦ htri x)
      _ = 2 * (∫⁻ x in E, ‖h (x + y)‖ₑ ^ (2 : ℝ)) + 2 * (∫⁻ x in E, ‖h x‖ₑ ^ (2 : ℝ)) := by
          have hm1 : Measurable fun x : Fin d → ℝ ↦ 2 * ‖h (x + y)‖ₑ ^ (2 : ℝ) :=
            measurable_const.mul ((hh.comp (measurable_id.add measurable_const)).eNorm.pow_const 2)
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ 2 * (ENNReal.ofReal (∑ j : Fin d, |y j| / anisoScale j m) *
              ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ)) +
            2 * (ENNReal.ofReal (∑ j : Fin d, |y j| / anisoScale j m) *
              ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ)) :=
          add_le_add (mul_le_mul_right hE_shift 2) (mul_le_mul_right hE_int 2)
      _ = ENNReal.ofReal (4 * ∑ j : Fin d, |y j| / anisoScale j m) *
            ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := by
          rw [← add_mul, ← mul_assoc, show (2 : ℝ≥0∞) + 2 = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hsub_ae : ∀ᵐ x : Fin d → ℝ ∂volume,
      ‖anisoGaussAvg d k h x - h x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ y : Fin d → ℝ,
          ENNReal.ofReal (anisoGaussKernel d k y) * ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) := by
    filter_upwards [integrable_anisoGaussKernelZ_mul_shift_ae d (k : ℤ) one_le_two
      ENNReal.ofNat_ne_top hh hh2] with x hx
    have hK_int1 : ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * h x = h x := by
      simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ]
      rw [integral_mul_const, integral_complex_ofReal, integral_anisoGaussKernelZ,
        Complex.ofReal_one, one_mul]
    have hK_integrable : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k y : ℂ) * h x)
        volume := by
      simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ]
      exact (integrable_anisoGaussKernelZ d (k : ℤ)).ofReal.mul_const _
    have hdiff_eq : anisoGaussAvg d k h x - h x =
        ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * (h (x + y) - h x) := by
      have hx' : Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernel d k y : ℂ) * h (x + y))
          volume := by simpa only [anisoGaussKernel_eq_anisoGaussKernelZ] using hx
      have hG_eq : anisoGaussAvg d k h x =
          ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * h (x + y) := by
        rw [anisoGaussAvg_eq_anisoGaussAvgZ, anisoGaussAvgZ_def]
        simp_rw [← anisoGaussKernel_eq_anisoGaussKernelZ]
      calc anisoGaussAvg d k h x - h x
          = (∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * h (x + y)) -
              ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * h x := by rw [hG_eq, hK_int1]
        _ = ∫ y : Fin d → ℝ, ((anisoGaussKernel d k y : ℂ) * h (x + y) -
              (anisoGaussKernel d k y : ℂ) * h x) := (integral_sub hx' hK_integrable).symm
        _ = ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * (h (x + y) - h x) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have h1 : ‖anisoGaussAvg d k h x - h x‖ₑ ≤
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) * ‖h (x + y) - h x‖ₑ := by
      rw [hdiff_eq]
      calc ‖∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * (h (x + y) - h x)‖ₑ
          ≤ ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernel d k y : ℂ) * (h (x + y) - h x)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) * ‖h (x + y) - h x‖ₑ :=
            lintegral_congr fun y ↦ by
              rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
                anisoGaussKernel_eq_anisoGaussKernelZ,
                Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (k : ℤ) y)]
    have hKm : Measurable (fun y : Fin d → ℝ ↦ ENNReal.ofReal (anisoGaussKernel d k y)) :=
      ENNReal.measurable_ofReal.comp ((continuous_anisoGaussKernelZ d (k : ℤ)).congr
        fun y ↦ (anisoGaussKernel_eq_anisoGaussKernelZ d k y).symm).measurable
    have hsplit : ∀ y, ENNReal.ofReal (anisoGaussKernel d k y) * ‖h (x + y) - h x‖ₑ =
        ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ)) * ‖h (x + y) - h x‖ₑ) :=
      fun y ↦ by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun y ↦ ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ)))
      (g := fun y ↦ ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ)) * ‖h (x + y) - h x‖ₑ)
      (hKm.pow_const _).aemeasurable
      ((hKm.pow_const _).mul ((hh.comp (measurable_const.add measurable_id)).sub
        measurable_const).eNorm).aemeasurable
    have hpow := ENNReal.rpow_le_rpow ((h1.trans_eq (lintegral_congr hsplit)).trans hcs)
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hK1 : ∫⁻ y : Fin d → ℝ,
        (ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = 1 := by
      have heq : ∀ y, (ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) =
          ‖(anisoGaussKernelZ d (k : ℤ) y : ℂ)‖ₑ := fun y ↦ by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          ← ofReal_norm, Complex.norm_real, anisoGaussKernel_eq_anisoGaussKernelZ,
          Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (k : ℤ) y)]
      simp_rw [heq]; exact lintegral_enorm_anisoGaussKernelZ d (k : ℤ)
    have hK2 : ∀ y,
        (ENNReal.ofReal (anisoGaussKernel d k y) ^ (1 / (2 : ℝ)) * ‖h (x + y) - h x‖ₑ) ^ (2 : ℝ) =
          ENNReal.ofReal (anisoGaussKernel d k y) * ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) := fun y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [hK1, one_mul] at hpow
    simpa only [hK2] using hpow
  have hjoint : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ENNReal.ofReal (anisoGaussKernel d k p.2) * ‖h (p.1 + p.2) - h p.1‖ₑ ^ (2 : ℝ) :=
    (ENNReal.measurable_ofReal.comp
      (((continuous_anisoGaussKernelZ d (k : ℤ)).congr
        fun y ↦ (anisoGaussKernel_eq_anisoGaussKernelZ d k y).symm).measurable.comp
        measurable_snd)).mul
      (((hh.comp (measurable_fst.add measurable_snd)).sub
        (hh.comp measurable_fst)).eNorm.pow_const 2)
  have hF2 : ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have hlt := hh2.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable] at hlt
    simp only [eLpNorm', ENNReal.toReal_ofNat] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt).ne
  calc ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k h x - h x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ,
          ENNReal.ofReal (anisoGaussKernel d k y) * ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_ae hsub_ae
    _ = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) *
          ∫⁻ x : Fin d → ℝ, ‖h (x + y) - h x‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
        refine lintegral_congr fun y ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ y : Fin d → ℝ,
          (ENNReal.ofReal (anisoGaussKernel d k y) *
            ENNReal.ofReal (4 * ∑ j : Fin d, |y j| / anisoScale j m)) *
            ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono fun y ↦ by rw [mul_assoc]; exact mul_le_mul_right (hshift_sq y) _
    _ = (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) *
            ENNReal.ofReal (4 * ∑ j : Fin d, |y j| / anisoScale j m)) *
          ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) :=
        lintegral_mul_const' _ _ hF2
    _ ≤ ENNReal.ofReal (8 * (d : ℝ) * (2 : ℝ) ^ (-(m - k : ℤ))) *
          ∫⁻ x : Fin d → ℝ, ‖h x‖ₑ ^ (2 : ℝ) := by
        refine mul_le_mul_left ?_ _
        have hexpand : ∀ y : Fin d → ℝ,
            ENNReal.ofReal (anisoGaussKernel d k y) *
                ENNReal.ofReal (4 * ∑ j : Fin d, |y j| / anisoScale j m) =
              ∑ j : Fin d, ENNReal.ofReal (4 * (anisoScale j m)⁻¹) *
                ENNReal.ofReal (|y j| * anisoGaussKernel d k y) := fun y ↦ by
          have hKnn : 0 ≤ anisoGaussKernel d k y := by
            rw [anisoGaussKernel_eq_anisoGaussKernelZ]
            exact anisoGaussKernelZ_nonneg d (k : ℤ) y
          rw [← ENNReal.ofReal_mul hKnn, ← mul_assoc, Finset.mul_sum,
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg hKnn (by norm_num))
                (div_nonneg (abs_nonneg _) (anisoScale_pos j m).le)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num)
            (inv_nonneg.mpr (anisoScale_pos j m).le))]
          congr 1; ring
        have hm_j : ∀ j : Fin d, Measurable fun y : Fin d → ℝ ↦
            ENNReal.ofReal (4 * (anisoScale j m)⁻¹) *
              ENNReal.ofReal (|y j| * anisoGaussKernel d k y) := fun j ↦
          measurable_const.mul (ENNReal.measurable_ofReal.comp
            ((continuous_abs.comp (continuous_apply j)).mul
              ((continuous_anisoGaussKernelZ d (k : ℤ)).congr
                fun y ↦ (anisoGaussKernel_eq_anisoGaussKernelZ d k y).symm)).measurable)
        simp_rw [hexpand]
        rw [lintegral_finsetSum Finset.univ fun j _ ↦ hm_j j]
        calc ∑ j : Fin d, ∫⁻ y : Fin d → ℝ,
                ENNReal.ofReal (4 * (anisoScale j m)⁻¹) *
                  ENNReal.ofReal (|y j| * anisoGaussKernel d k y)
            ≤ ∑ _j : Fin d, ENNReal.ofReal (8 * (2 : ℝ) ^ (-(m - k : ℤ))) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              calc ENNReal.ofReal (4 * (anisoScale j m)⁻¹) *
                      ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (|y j| * anisoGaussKernel d k y)
                  ≤ ENNReal.ofReal (4 * (anisoScale j m)⁻¹) * ENNReal.ofReal (anisoScale j k) :=
                    mul_le_mul_right (lintegral_abs_coord_mul_anisoGaussKernel_le d k j) _
                _ = ENNReal.ofReal (4 * (anisoScale j k / anisoScale j m)) := by
                    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num)
                      (inv_nonneg.mpr (anisoScale_pos j m).le))]
                    congr 1; ring
                _ ≤ ENNReal.ofReal (8 * (2 : ℝ) ^ (-(m - k : ℤ))) := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    have hdiv : anisoScale j k / anisoScale j m =
                        (2 : ℝ) ^ (-(((m - k : ℕ) * (j.1 + 1) : ℕ) : ℤ)) := by
                      simp only [anisoScale_def, ← zpow_natCast,
                        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
                      congr 1; push_cast [Nat.cast_sub hkm]; ring
                    rw [hdiv]
                    have hle : (2 : ℝ) ^ (-(((m - k : ℕ) * (j.1 + 1) : ℕ) : ℤ)) ≤
                        (2 : ℝ) ^ (-(m - k : ℤ)) := by
                      refine zpow_le_zpow_right₀ (by norm_num) ?_
                      have h1 : (m - k : ℕ) ≤ (m - k) * (j.1 + 1) :=
                        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                      omega
                    linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(m - k : ℤ))]
          _ = ENNReal.ofReal (8 * (d : ℝ) * (2 : ℝ) ^ (-(m - k : ℤ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; ring

end TailAndBoundary

end MeasureTheory.ContinuousPolyVar
