/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Geometry.Riemannian.SphereHelmholtz.Moments

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Geometry.Riemannian.SphereMoments
import PaperLib.Geometry.Riemannian.SphereSobolev.Stereographic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Short-Range Chordal Bessel Parametrix for Spherical Helmholtz Kernels

Constructs the cutoff-free chordal Euclidean Bessel parametrix `P_ε(x, y)` on unit round spheres
`Sⁿ = Metric.sphere (0 : E) 1` (`2 ≤ n`, `0 < ε`), proves its exact global regularization PDE via
Macdonald derivatives and the spherical Laplace–Beltrami chain rule, establishes the uniform `O(ε²)`
weighted `L¹` approximation bound `∫_{Sⁿ} (1 + d(x, y) / ε) |K_ε(x, y) - P_ε(x, y)| ≤ C ε²`,
and provides concrete `S²` witnesses.

## Main declarations

* `SphereHelmholtz.besselRadialProfile`, `SphereHelmholtz.chordalBesselParametrix`,
  `SphereHelmholtz.integrableOn_sin_pow_mul_besselRadialProfile`,
  `SphereHelmholtz.integrable_chordalBesselParametrix`: chordal Euclidean Bessel parametrix,
  radial profile, symmetry, non-negativity, off-diagonal positivity, and `L¹` integrability.
* `SphereHelmholtz.exists_weighted_L1_sub_chordalBesselParametrix_le`: uniform `O(ε²)` weighted
  `L¹` approximation `∫ (1 + d(x, y) / ε) |K_ε(x, y) - P_ε(x, y)| dV(x) ≤ C ε²` for all `ε > 0`.
* `SphereHelmholtz.chordalBesselParametrix_sphereTwo_witness`: concrete `S²` witness.
-/

public section

open Bundle Manifold MeasureTheory Metric Module Set Filter Function
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

noncomputable section

namespace SphereHelmholtz

/-! ### Section 1: Chordal Bessel Parametrix, Radial Profile, and `L¹` Integrability -/

section ParametrixDefs

/-- Radial profile `b_ε(r)` of the chordal Bessel parametrix, supported on `(0, π]`. -/
def besselRadialProfile (n : ℕ) (ε r : ℝ) : ℝ :=
  Set.indicator (Ioc 0 Real.pi)
    (fun r ↦ (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ)) *
      (2 * Real.sin (r / 2) / ε) ^ (1 - (n : ℝ) / 2) *
      Real.besselK ((n : ℝ) / 2 - 1) (2 * Real.sin (r / 2) / ε)) r

/-- Unfolding formula for `besselRadialProfile`. -/
theorem besselRadialProfile_def (n : ℕ) (ε r : ℝ) :
    besselRadialProfile n ε r =
      Set.indicator (Ioc 0 Real.pi)
        (fun r ↦ (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ)) *
          (2 * Real.sin (r / 2) / ε) ^ (1 - (n : ℝ) / 2) *
          Real.besselK ((n : ℝ) / 2 - 1) (2 * Real.sin (r / 2) / ε)) r := (rfl)

/-- Evaluation of `besselRadialProfile n ε r` on `(0, π]`. -/
theorem besselRadialProfile_of_mem (n : ℕ) (ε : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 Real.pi) :
    besselRadialProfile n ε r =
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ)) *
        (2 * Real.sin (r / 2) / ε) ^ (1 - (n : ℝ) / 2) *
        Real.besselK ((n : ℝ) / 2 - 1) (2 * Real.sin (r / 2) / ε) :=
  Set.indicator_of_mem hr _

/-- Vanishing of `besselRadialProfile n ε r` outside `(0, π]`. -/
@[simp] theorem besselRadialProfile_of_notMem (n : ℕ) (ε : ℝ) {r : ℝ}
    (hr : r ∉ Ioc 0 Real.pi) : besselRadialProfile n ε r = 0 :=
  Set.indicator_of_notMem hr _

/-- Strict positivity of `besselRadialProfile n ε r` on `(0, π]` for `0 < ε`. -/
theorem besselRadialProfile_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) {r : ℝ}
    (hr : r ∈ Ioc 0 Real.pi) : 0 < besselRadialProfile n ε r := by
  have hsin : 0 < Real.sin (r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hr.1) (by linarith [hr.2, Real.pi_pos])
  have hz : 0 < 2 * Real.sin (r / 2) / ε := div_pos (by positivity) hε
  rw [besselRadialProfile_of_mem n ε hr]
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hε _)) (Real.rpow_pos_of_pos hz _)) (Real.besselK_pos _ hz)

/-- Global non-negativity of `besselRadialProfile n ε r` for `0 < ε`. -/
theorem besselRadialProfile_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ besselRadialProfile n ε r := by
  by_cases hr : r ∈ Ioc 0 Real.pi
  · exact (besselRadialProfile_pos n hε hr).le
  · simp [hr]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cutoff-free chordal Euclidean Bessel parametrix `P_ε(x, y) := b_ε(d(x, y))` on
`S(E) × S(E)`. -/
def chordalBesselParametrix (n : ℕ) (ε : ℝ) (x y : sphere (0 : E) 1) : ℝ :=
  besselRadialProfile n ε (TauCeti.sphereDist x y)

/-- Unfolding formula for `chordalBesselParametrix`. -/
theorem chordalBesselParametrix_def (n : ℕ) (ε : ℝ) (x y : sphere (0 : E) 1) :
    chordalBesselParametrix n ε x y = besselRadialProfile n ε (TauCeti.sphereDist x y) := (rfl)

/-- Diagonal vanishing `chordalBesselParametrix n ε y y = 0`. -/
@[simp] theorem chordalBesselParametrix_self (n : ℕ) (ε : ℝ) (y : sphere (0 : E) 1) :
    chordalBesselParametrix n ε y y = 0 := by simp [chordalBesselParametrix_def]

/-- Off-diagonal chordal Euclidean formula for `chordalBesselParametrix`. -/
theorem chordalBesselParametrix_of_ne (n : ℕ) (ε : ℝ) {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    chordalBesselParametrix n ε x y =
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ)) *
        (‖(x : E) - (y : E)‖ / ε) ^ (1 - (n : ℝ) / 2) *
        Real.besselK ((n : ℝ) / 2 - 1) (‖(x : E) - (y : E)‖ / ε) := by
  rw [chordalBesselParametrix_def, besselRadialProfile_of_mem n ε
    ⟨TauCeti.sphereDist_pos_iff.mpr hxy, TauCeti.sphereDist_le_pi x y⟩,
    TauCeti.norm_sub_eq_two_mul_sin]

/-- Symmetry `chordalBesselParametrix n ε x y = chordalBesselParametrix n ε y x`. -/
theorem chordalBesselParametrix_symm (n : ℕ) (ε : ℝ) (x y : sphere (0 : E) 1) :
    chordalBesselParametrix n ε x y = chordalBesselParametrix n ε y x := by
  simp only [chordalBesselParametrix_def, TauCeti.sphereDist_symm]

/-- Geodesic radiality of `chordalBesselParametrix`: equal `sphereDist` gives equal values. -/
theorem chordalBesselParametrix_eq_of_sphereDist (n : ℕ) (ε : ℝ) {x y x' y' : sphere (0 : E) 1}
    (h : TauCeti.sphereDist x y = TauCeti.sphereDist x' y') :
    chordalBesselParametrix n ε x y = chordalBesselParametrix n ε x' y' := by
  simp only [chordalBesselParametrix_def, h]

/-- Strict off-diagonal positivity of `chordalBesselParametrix` for `0 < ε`. -/
theorem chordalBesselParametrix_pos_of_ne (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    0 < chordalBesselParametrix n ε x y := by
  rw [chordalBesselParametrix_def]
  exact besselRadialProfile_pos n hε
    ⟨TauCeti.sphereDist_pos_iff.mpr hxy, TauCeti.sphereDist_le_pi x y⟩

/-- Global non-negativity of `chordalBesselParametrix` for `0 < ε`. -/
theorem chordalBesselParametrix_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (x y : sphere (0 : E) 1) :
    0 ≤ chordalBesselParametrix n ε x y :=
  besselRadialProfile_nonneg n hε _

private lemma sin_half_pos_lt_one {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    0 < Real.sin (r / 2) ∧ Real.sin (r / 2) < 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (half_pos hr.1) (by linarith [hr.2, Real.pi_pos]), by
    simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
      ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [hr.2] : r / 2 < Real.pi / 2)⟩

private lemma cos_half_nonneg {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) : 0 ≤ Real.cos (r / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2]⟩

private lemma sin_eq_mul_cos_half (r : ℝ) :
    Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
  conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sin_two_mul]

private lemma rpow_nat_sub_one {x : ℝ} {n : ℕ} (hn : 1 ≤ n) : x ^ (n - 1) = x ^ ((n : ℝ) - 1) := by
  rw [← Real.rpow_natCast x (n - 1), Nat.cast_sub hn, Nat.cast_one]

private lemma rpow_sub_one_mul_neg {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    x ^ (n - 1) * x ^ (-(n : ℝ)) = x⁻¹ := by
  rw [rpow_nat_sub_one hn, ← Real.rpow_add hx, show ((n : ℝ) - 1) + -(n : ℝ) = -1 by ring,
    Real.rpow_neg_one]

private lemma le_pi_mul_sin_half {r : ℝ} (h0 : 0 ≤ r) (hpi : r ≤ Real.pi) :
    r ≤ Real.pi * Real.sin (r / 2) :=
  (show r = Real.pi * ((2 / Real.pi) * (r / 2)) by field_simp [Real.pi_pos.ne']).trans_le
    (mul_le_mul_of_nonneg_left (Real.mul_le_sin (by linarith) (by linarith)) Real.pi_pos.le)

private lemma roundSphereVolume_mul_two_pi_neg_half {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.roundSphereVolume (n - 1) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) =
      2 * (2 : ℝ) ^ (-((n : ℝ) / 2)) / Real.Gamma ((n : ℝ) / 2) := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1),
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Real.mul_rpow zero_le_two Real.pi_pos.le, Real.rpow_neg zero_le_two]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos two_pos ((n : ℝ) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne']

private lemma rpow_mul_besselK_le {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    z ^ ν * Real.besselK ν z ≤ (2 : ℝ) ^ (ν - 1) * Real.Gamma ν := by
  have hg : IntegrableOn (fun u : ℝ ↦ u ^ (ν - 1) * Real.exp (-(z / 2 * u))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ν - 1) (b := z / 2) (by linarith)
      one_pos (half_pos hz)).congr_fun (fun _ _ ↦ by dsimp only; rw [Real.rpow_one]; ring_nf)
      measurableSet_Ioi
  have hmono := setIntegral_mono_on (Real.integrableOn_bassetMacdonald ν hz) hg measurableSet_Ioi
    fun u (hu : 0 < u) ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [show (0 : ℝ) ≤ (z / 2) * u⁻¹ by positivity])) (Real.rpow_nonneg hu.le _)
  rw [Real.besselK_eq_basset_integral ν hz]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono.trans_eq (by
    simpa [one_div_div] using Real.integral_rpow_mul_exp_neg_mul_Ioi hν (half_pos hz)))
    (by norm_num)) (Real.rpow_nonneg hz.le _)).trans_eq ?_
  rw [Real.div_rpow zero_le_two hz.le, show (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) by
    conv_lhs => rw [show ν = 1 + (ν - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]]
  field_simp [(Real.rpow_pos_of_pos hz ν).ne']

private lemma measurable_besselK (ν : ℝ) : Measurable (Real.besselK ν) := by
  rw [show Real.besselK ν = fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) from funext (Real.besselK_def ν)]
  exact ((Real.continuous_exp.comp ((continuous_snd.neg).mul
    (Real.continuous_cosh.comp continuous_fst))).mul (Real.continuous_cosh.comp
      (continuous_const.mul continuous_fst))).stronglyMeasurable.integral_prod_left'.measurable

/-- Integrability of `r ↦ (sin r)^{n - 1} b_ε(r)` on `(0, π)` for `2 ≤ n` and `0 < ε`. -/
theorem integrableOn_sin_pow_mul_besselRadialProfile {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ ↦ Real.sin r ^ (n - 1) * besselRadialProfile n ε r)
      (Set.Ioo 0 Real.pi) := by
  have hmeas : AEStronglyMeasurable (fun r ↦ Real.sin r ^ (n - 1) * besselRadialProfile n ε r)
      (volume.restrict (Ioo 0 Real.pi)) := by
    have hsin : Measurable fun r : ℝ ↦ 2 * Real.sin (r / 2) / ε := by fun_prop
    exact ((Real.continuous_sin.measurable.pow_const _).mul (((measurable_const.mul
      (hsin.pow_const _)).mul ((measurable_besselK ((n : ℝ) / 2 - 1)).comp hsin)).indicator
      measurableSet_Ioc)).aestronglyMeasurable
  let M : ℝ := if n = 2 then (2 * Real.pi) ^ (-1 : ℝ) * ε ^ (-1 : ℝ) * (2 + 2 / ε)
    else (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-1 : ℝ) * (2 / ε) *
      (2 ^ (((n : ℝ) / 2 - 1) - 1) * Real.Gamma ((n : ℝ) / 2 - 1))
  refine (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le
  let z : ℝ := 2 * Real.sin (r / 2) / ε
  have hz_pos : 0 < z := div_pos (mul_pos two_pos (sin_half_pos_lt_one hr).1) hε
  have hz_le : z ≤ 2 / ε :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right zero_le_two (Real.sin_le_one _)) hε.le
  have hpow_sin : Real.sin r ^ (n - 1) ≤ ε ^ ((n : ℝ) - 1) * z ^ ((n : ℝ) - 1) := by
    rw [← rpow_nat_sub_one (by omega), ← rpow_nat_sub_one (by omega), ← mul_pow]
    refine pow_le_pow_left₀ hsin_nn ?_ _
    rw [show ε * z = 2 * Real.sin (r / 2) from mul_div_cancel₀ _ hε.ne', sin_eq_mul_cos_half r]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two (sin_half_pos_lt_one hr).1.le)
      (Real.cos_le_one _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hsin_nn _)
    (besselRadialProfile_nonneg n hε r)), besselRadialProfile_of_mem n ε ⟨hr.1, hr.2.le⟩]
  have hcore : Real.sin r ^ (n - 1) * ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ)) *
        z ^ (1 - (n : ℝ) / 2) * Real.besselK ((n : ℝ) / 2 - 1) z) ≤
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-1 : ℝ) *
        (z ^ ((n : ℝ) / 2) * Real.besselK ((n : ℝ) / 2 - 1) z) := by
    refine (mul_le_mul_of_nonneg_right hpow_sin
      (mul_nonneg (by positivity) (Real.besselK_pos _ hz_pos).le)).trans_eq ?_
    have hc : ε ^ ((n : ℝ) - 1) * z ^ ((n : ℝ) - 1) *
        (ε ^ (-(n : ℝ)) * z ^ (1 - (n : ℝ) / 2)) = ε ^ (-1 : ℝ) * z ^ ((n : ℝ) / 2) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hε, ← Real.rpow_add hz_pos]
      congr 1 <;> congr 1 <;> ring
    linear_combination (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.besselK ((n : ℝ) / 2 - 1) z * hc
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [show M = (2 * Real.pi) ^ (-1 : ℝ) * ε ^ (-1 : ℝ) * (2 + 2 / ε) from ite_eq_left rfl]
    norm_num at hcore ⊢
    have hzk : z * Real.besselK 0 z ≤ 2 + 2 / ε := by
      rcases le_or_gt z 2 with hz2 | hz2
      · have h1 := mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_sub_one_of_pos
            (div_pos two_pos hz_pos)) (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)))
            hz_pos.le
        rw [sub_add_cancel, mul_div_cancel₀ _ hz_pos.ne'] at h1
        linarith [mul_le_mul_of_nonneg_left (Real.besselK_zero_le_log_two_div_add_exp_neg_one
          hz_pos hz2) hz_pos.le, show (0 : ℝ) ≤ 2 / ε by positivity]
      · have hzk1 : Real.besselK 0 z ≤ 1 := (Real.besselK_zero_le_sqrt_two_div_mul_exp_neg
          hz_pos).trans ((mul_le_mul (Real.sqrt_le_one.mpr ((div_le_one hz_pos).mpr hz2.le))
          (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one).trans_eq
          (one_mul 1))
        linarith [mul_le_mul hz_le hzk1 (Real.besselK_pos _ hz_pos).le (by positivity)]
    simpa [Real.rpow_one, Real.rpow_neg_one] using hcore.trans (mul_le_mul_of_nonneg_left hzk
      (by positivity : 0 ≤ (2 * Real.pi) ^ (-1 : ℝ) * ε ^ (-1 : ℝ)))
  · dsimp [M]; rw [ite_eq_right (by omega)]
    have hn_gt : (2 : ℝ) < n := by exact_mod_cast hn3
    have hprod := mul_le_mul hz_le (rpow_mul_besselK_le (ν := (n : ℝ) / 2 - 1)
      (by linarith) hz_pos) (mul_nonneg (Real.rpow_nonneg hz_pos.le _)
      (Real.besselK_pos _ hz_pos).le) (by positivity)
    rw [← mul_assoc, show z * z ^ ((n : ℝ) / 2 - 1) = z ^ ((n : ℝ) / 2) by
      rw [← Real.rpow_one_add' hz_pos.le (by linarith)]; congr 1; ring] at hprod
    exact hcore.trans ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring))

section SphereIntegrability

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `2 ≤ n` and `0 < ε`, `x ↦ chordalBesselParametrix n ε x y` is `L¹`-integrable on `Sⁿ`. -/
theorem integrable_chordalBesselParametrix (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) :
    Integrable (fun x : sphere (0 : E) 1 ↦ chordalBesselParametrix n ε x y)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  simp_rw [chordalBesselParametrix_def]
  rw [TauCeti.integrable_comp_sphereDist_riemannianVolume_iff (by omega : 1 ≤ n) y]
  simpa only [smul_eq_mul] using integrableOn_sin_pow_mul_besselRadialProfile hn hε

end SphereIntegrability

end ParametrixDefs

/-! ### Section 2: Regularized Parametrix PDE, Fubini Representation, and Weighted `L¹` Bound -/

section WeightedL1Bound

private lemma two_mul_one_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : sphere (0 : E) 1) : 2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) = ‖(x : E) - (y : E)‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; ring

private lemma one_sub_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : sphere (0 : E) 1) : 0 ≤ 1 - ⟪(x : E), (y : E)⟫_ℝ := by
  nlinarith [two_mul_one_sub_inner x y, sq_nonneg ‖(x : E) - (y : E)‖]

private def besselPow (ν z : ℝ) : ℝ := z ^ (-ν) * Real.besselK ν z

private lemma besselPow_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) : 0 < besselPow ν z :=
  mul_pos (Real.rpow_pos_of_pos hz _) (Real.besselK_pos ν hz)

private lemma besselPow_anti {ν x y : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (hxy : x ≤ y) :
    besselPow ν y ≤ besselPow ν x :=
  mul_le_mul (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hν))
    (Real.besselK_anti_right ν hx hxy) (Real.besselK_pos ν (hx.trans_le hxy)).le
    (Real.rpow_nonneg hx.le _)

private lemma contDiffAt_besselPow (ν : ℝ) {z : ℝ} (hz : 0 < z) : ContDiffAt ℝ ∞ (besselPow ν) z :=
  (contDiffAt_id.rpow_const_of_ne hz.ne').mul
    ((Real.contDiffOn_besselK_Ioi ν).contDiffAt (isOpen_Ioi.mem_nhds hz))

private lemma measurable_besselPow {α : Type*} [MeasurableSpace α] (ν : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ besselPow ν (f x)) :=
  (hf.pow_const (-ν)).mul ((measurable_besselK ν).comp hf)

private lemma hasDerivAt_besselPow (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselPow ν) (-z * besselPow (ν + 1) z) z := by
  have hd2 : HasDerivAt (Real.besselK ν) (ν / z * Real.besselK ν z - Real.besselK (ν + 1) z) z :=
    Real.deriv_besselK ν hz ▸ (Real.hasDerivAt_besselK ν hz).differentiableAt.hasDerivAt
  refine ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).mul hd2).congr_deriv ?_
  have h2 : z ^ (-ν) = z * z ^ (-(ν + 1)) := by
    rw [show -ν = 1 + -(ν + 1) by ring, Real.rpow_add hz, Real.rpow_one]
  dsimp [besselPow]; rw [Real.rpow_sub_one hz.ne' (-ν), h2]; field_simp [hz.ne']; ring

private def regArg (ε δ u : ℝ) : ℝ := Real.sqrt (2 * u + δ ^ 2) / ε

private lemma regArg_pos {ε δ u : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (_ : 0 ≤ u) : 0 < regArg ε δ u :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) hε

private lemma hasDerivAt_regArg {ε δ u : ℝ} (hε : 0 < ε) (hpos : 0 < 2 * u + δ ^ 2) :
    HasDerivAt (regArg ε δ) ((ε ^ 2 * regArg ε δ u)⁻¹) u := by
  have hd_sq : HasDerivAt (fun v : ℝ ↦ Real.sqrt (2 * v + δ ^ 2))
      (2 / (2 * Real.sqrt (2 * u + δ ^ 2))) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul 2).add_const (δ ^ 2)).sqrt hpos.ne'
  refine (hd_sq.div_const ε).congr_deriv ?_
  dsimp [regArg]; field_simp [hε.ne', (Real.sqrt_pos.mpr hpos).ne']

private lemma hasDerivAt_besselPow_regArg (ν : ℝ) {ε δ u : ℝ} (hε : 0 < ε)
    (hpos : 0 < 2 * u + δ ^ 2) :
    HasDerivAt (fun v ↦ besselPow ν (regArg ε δ v))
      (-(ε ^ 2)⁻¹ * besselPow (ν + 1) (regArg ε δ u)) u := by
  have hz : 0 < regArg ε δ u := div_pos (Real.sqrt_pos.mpr hpos) hε
  refine ((hasDerivAt_besselPow ν hz).comp u (hasDerivAt_regArg hε hpos)).congr_deriv ?_
  field_simp [hε.ne', hz.ne']

private lemma contDiffAt_besselPow_regArg (ν : ℝ) {ε δ u : ℝ} (hε : 0 < ε)
    (hpos : 0 < 2 * u + δ ^ 2) : ContDiffAt ℝ ∞ (fun v ↦ besselPow ν (regArg ε δ v)) u :=
  (contDiffAt_besselPow ν (div_pos (Real.sqrt_pos.mpr hpos) hε)).comp u
    ((((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).sqrt hpos.ne').div_const ε)

private lemma laplaceBeltrami_regParametrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (y x : sphere (0 : E) 1) :
    let c : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ))
    let u : ℝ := 1 - ⟪(x : E), (y : E)⟫_ℝ
    let z : ℝ := regArg ε δ u
    let H : ℝ → ℝ := fun v ↦ c * besselPow ((n : ℝ) / 2 - 1) (regArg ε δ v)
    let A : ℝ := δ ^ 2 * (c / ε ^ 2) * besselPow ((n : ℝ) / 2 + 1) z
    let R : ℝ := ε ^ 2 * u * (u * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) z) +
      (n : ℝ) * (-(c / ε ^ 2) * besselPow ((n : ℝ) / 2) z))
    ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun q : sphere (0 : E) 1 ↦ H (1 - ⟪(q : E), (y : E)⟫_ℝ)) x ∧
      H u - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n)
          (fun q : sphere (0 : E) 1 ↦ H (1 - ⟪(q : E), (y : E)⟫_ℝ)) x = A + R := by
  intro c u z H A R; let K : ℝ → ℝ := fun t ↦ H (1 - t)
  let h_in : sphere (0 : E) 1 → ℝ := fun q ↦ ⟪(y : E), (q : E)⟫_ℝ; let t : ℝ := h_in x
  have ht_eq : 1 - t = u := by simp only [t, h_in, u, real_inner_comm]
  have hpos_u : 0 < 2 * u + δ ^ 2 := by have := one_sub_inner_nonneg x y; positivity
  have hz_pos : 0 < z := regArg_pos hε hδ (one_sub_inner_nonneg x y)
  have hpos_t : 0 < 2 * (1 - t) + δ ^ 2 := ht_eq ▸ hpos_u
  have hK_cd : ContDiffAt ℝ ∞ K t :=
    (contDiffAt_const.mul (contDiffAt_besselPow_regArg ((n : ℝ) / 2 - 1) hε hpos_t)).comp t
      (contDiffAt_const.sub contDiffAt_id)
  have hh_cd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h_in :=
    ((innerSL ℝ (y : E)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have hcomp_eq : (fun q : sphere (0 : E) 1 ↦ H (1 - ⟪(q : E), (y : E)⟫_ℝ)) = K ∘ h_in :=
    funext fun q ↦ by simp only [Function.comp_apply, K, h_in, real_inner_comm]
  refine ⟨hcomp_eq ▸ hK_cd.comp_contMDiffAt (I := 𝓡 n) (f := h_in) (hh_cd x), ?_⟩
  have hsub_d : ∀ w : ℝ, HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) w := fun w ↦
    ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).congr_deriv (by ring)
  have hd1_all : ∀ w ∈ {w : ℝ | 0 < 2 * (1 - w) + δ ^ 2}, HasDerivAt K
      ((c / ε ^ 2) * besselPow ((n : ℝ) / 2) (regArg ε δ (1 - w))) w := fun w hw ↦
    ((((hasDerivAt_besselPow_regArg ((n : ℝ) / 2 - 1) hε hw).const_mul c).congr_deriv
      (by rw [show ((n : ℝ) / 2 - 1) + 1 = (n : ℝ) / 2 by ring])).comp w
        (hsub_d w)).congr_deriv (by ring)
  have hd1 : deriv K t = (c / ε ^ 2) * besselPow ((n : ℝ) / 2) z := by
    rw [(hd1_all t hpos_t).deriv, ht_eq]
  have hev_d1 : deriv K =ᶠ[𝓝 t]
      fun w ↦ (c / ε ^ 2) * besselPow ((n : ℝ) / 2) (regArg ε δ (1 - w)) :=
    Filter.mem_of_superset ((isOpen_Ioi.preimage ((continuous_const.mul
      (continuous_const.sub continuous_id)).add continuous_const)).mem_nhds hpos_t)
      fun w hw ↦ (hd1_all w hw).deriv
  have hd2 : deriv (deriv K) t = (c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) z :=
    ((((((hasDerivAt_besselPow_regArg ((n : ℝ) / 2) hε hpos_t).comp t (hsub_d t)).const_mul
      (c / ε ^ 2)).congr_deriv (by rw [ht_eq]; dsimp [z]; ring)).congr_of_eventuallyEq
      hev_d1)).deriv
  have h2_le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hΔ := TauCeti.Manifold.laplaceBeltrami_comp_of_contDiffAt (I := 𝓡 n)
    (M := sphere (0 : E) 1) (h := K) (f := h_in) (x := x)
    (hK_cd.of_le h2_le) ((hh_cd x).of_le h2_le)
  rw [hcomp_eq, hΔ, hd1, hd2,
    PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere,
    TauCeti.norm_mgradient_inner_coe_sphere_sq, norm_eq_of_mem_sphere y, one_pow,
    show ⟪(y : E), (x : E)⟫_ℝ = 1 - u by dsimp [u]; rw [real_inner_comm]; ring]
  have hz_rec : z * Real.besselK ((n : ℝ) / 2 + 1) z - z * Real.besselK ((n : ℝ) / 2 - 1) z =
      (n : ℝ) * Real.besselK ((n : ℝ) / 2) z := by
    have h := congrArg (z * ·) (Real.besselK_add_one_sub_besselK_sub_one ((n : ℝ) / 2) hz_pos)
    rw [mul_sub] at h; rw [h]; field_simp [hz_pos.ne']
  have h2u : 2 * u = ε ^ 2 * z ^ 2 - δ ^ 2 := by
    dsimp [z, regArg]; rw [div_pow, Real.sq_sqrt hpos_u.le]; field_simp [hε.ne']; ring
  have hpow_m1 : z ^ (-((n : ℝ) / 2 - 1)) = z * z ^ (-((n : ℝ) / 2)) := by
    rw [show -((n : ℝ) / 2 - 1) = 1 + -((n : ℝ) / 2) by ring, Real.rpow_add hz_pos, Real.rpow_one]
  have hpow_p1 : z ^ (-((n : ℝ) / 2 + 1)) = z ^ (-((n : ℝ) / 2)) / z := by
    rw [show -((n : ℝ) / 2 + 1) = -((n : ℝ) / 2) - 1 by ring, Real.rpow_sub_one hz_pos.ne']
  have hkill : H u - 2 * u * ε ^ 2 * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) z) -
      (n : ℝ) * ε ^ 2 * (-(c / ε ^ 2) * besselPow ((n : ℝ) / 2) z) = A := by
    dsimp [H, A, besselPow]
    rw [show regArg ε δ u = z from rfl, h2u, hpow_m1, hpow_p1, ← sub_eq_zero]
    let p := z ^ (-((n : ℝ) / 2)); let K0 := Real.besselK ((n : ℝ) / 2 - 1) z
    let K1 := Real.besselK ((n : ℝ) / 2) z; let K2 := Real.besselK ((n : ℝ) / 2 + 1) z
    have hid : c * (z * p * K0) - (ε ^ 2 * z ^ 2 - δ ^ 2) * ε ^ 2 * (c / ε ^ 4 * (p / z * K2)) -
        (n : ℝ) * ε ^ 2 * (-(c / ε ^ 2) * (p * K1)) - δ ^ 2 * (c / ε ^ 2) * (p / z * K2) =
        -(c * p) * (z * K2 - z * K0 - (n : ℝ) * K1) := by field_simp [hε.ne', hz_pos.ne']; ring
    rw [hid, show z * K2 - z * K0 - (n : ℝ) * K1 = 0 by linear_combination hz_rec, mul_zero]
  dsimp [R]; linear_combination hkill

private def chordalRemRad (n : ℕ) (ε sgn : ℝ) : ℝ → ℝ :=
  Set.indicator (Ioo 0 Real.pi) fun r ↦
    let c : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ))
    let u : ℝ := 2 * Real.sin (r / 2) ^ 2; let z : ℝ := 2 * Real.sin (r / 2) / ε
    ε ^ 2 * u * (u * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) z) +
      sgn * (n : ℝ) * ((c / ε ^ 2) * besselPow ((n : ℝ) / 2) z))

private def chordalRem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (ε sgn : ℝ) (z y : sphere (0 : E) 1) : ℝ :=
  Set.indicator ({y}ᶜ) (fun q : sphere (0 : E) 1 ↦
    let c : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ))
    let u : ℝ := 1 - ⟪(q : E), (y : E)⟫_ℝ; let r : ℝ := regArg ε 0 u
    ε ^ 2 * u * (u * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) r) +
      sgn * (n : ℝ) * ((c / ε ^ 2) * besselPow ((n : ℝ) / 2) r))) z

private lemma measurable_chordalRemRad (n : ℕ) (ε sgn : ℝ) :
    Measurable (chordalRemRad n ε sgn) := by
  have hu : Measurable fun r : ℝ ↦ 2 * Real.sin (r / 2) ^ 2 := by fun_prop
  have hz : Measurable fun r : ℝ ↦ 2 * Real.sin (r / 2) / ε := by fun_prop
  exact ((measurable_const.mul hu).mul
    ((hu.mul (measurable_const.mul (measurable_besselPow _ hz))).add
      (measurable_const.mul (measurable_const.mul (measurable_besselPow _ hz))))).indicator
    measurableSet_Ioo

private lemma chordalRem_eq_rad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {ε sgn : ℝ} {z y : sphere (0 : E) 1} (hzy : z ≠ y) (hzny : z ≠ -y) :
    chordalRemRad n ε sgn (TauCeti.sphereDist z y) = chordalRem n ε sgn z y := by
  have hu_eq := (TauCeti.one_sub_inner_eq_two_mul_sin_sq z y).symm
  have hreg_eq : regArg ε 0 (1 - ⟪(z : E), (y : E)⟫_ℝ) =
      2 * Real.sin (TauCeti.sphereDist z y / 2) / ε := by
    have hsin_nn := TauCeti.sin_sphereDist_half_nonneg z y
    dsimp [regArg]; rw [← hu_eq, zero_pow two_ne_zero, add_zero,
      show 2 * (2 * Real.sin (TauCeti.sphereDist z y / 2) ^ 2) =
        (2 * Real.sin (TauCeti.sphereDist z y / 2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hm1 : TauCeti.sphereDist z y ∈ Ioo 0 Real.pi :=
    ⟨TauCeti.sphereDist_pos_iff.mpr hzy, TauCeti.sphereDist_lt_pi_iff.mpr hzny⟩
  have hm2 : z ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hzy
  dsimp [chordalRemRad, chordalRem]
  rw [indicator_of_mem hm1, indicator_of_mem hm2, hu_eq, hreg_eq]

private lemma integrableOn_rpow_besselK_mellin {ν p : ℝ} (hp : |ν| < p + 1) :
    IntegrableOn (fun v : ℝ ↦ v ^ p * Real.besselK ν v) (Ioi 0) := by
  simpa [add_sub_cancel_right] using Real.integrableOn_rpow_mul_besselK (ν := ν) (s := p + 1) hp

private lemma rpow_besselK_nonneg (ν p v : ℝ) : 0 ≤ v ^ p * Real.besselK ν v := by
  rcases le_or_gt v 0 with hv | hv
  · rw [Real.besselK_def, integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos
      ν hv), mul_zero]
  · exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.besselK_pos _ hv).le

private lemma pull_half_sin {ε : ℝ} (hε : 0 < ε) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) :
    IntegrableOn (fun r ↦ (Real.cos (r / 2) / ε) * G (2 * Real.sin (r / 2) / ε)) (Ioo 0 Real.pi) ∧
      ∫ r in Ioo (0 : ℝ) Real.pi, (Real.cos (r / 2) / ε) * G (2 * Real.sin (r / 2) / ε) =
        ∫ v in Ioo (0 : ℝ) (2 / ε), G v := by
  let φ : ℝ → ℝ := fun r ↦ 2 * Real.sin (r / 2) / ε
  have him_φ : φ '' Ioo 0 Real.pi = Ioo 0 (2 / ε) := by
    ext v; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨div_pos (mul_pos two_pos (sin_half_pos_lt_one hr).1) hε,
        div_lt_div_of_pos_right (by linarith [(sin_half_pos_lt_one hr).2]) hε⟩
    · rintro ⟨_, hv2⟩
      have harg : ε * v / 2 ∈ Ioo 0 1 :=
        ⟨by positivity, (div_lt_one zero_lt_two).mpr ((lt_div_iff₀' hε).mp hv2)⟩
      refine ⟨2 * Real.arcsin (ε * v / 2), ⟨mul_pos zero_lt_two (Real.arcsin_pos.mpr harg.1),
        by linarith [(Real.arcsin_lt_pi_div_two).mpr harg.2]⟩, ?_⟩
      dsimp [φ]; rw [mul_div_cancel_left₀ _ two_ne_zero,
        Real.sin_arcsin (by linarith [harg.1] : -1 ≤ ε * v / 2) harg.2.le]; field_simp [hε.ne']
  have hinj_φ : InjOn φ (Ioo 0 Real.pi) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    have hsin : Real.sin (r₁ / 2) = Real.sin (r₂ / 2) := by
      dsimp [φ] at h; field_simp [hε.ne'] at h; linarith
    linarith [Real.strictMonoOn_sin.injOn ⟨by linarith [hr₁.1, Real.pi_pos], by linarith [hr₁.2]⟩
      ⟨by linarith [hr₂.1, Real.pi_pos], by linarith [hr₂.2]⟩ hsin]
  have hderiv_φ : ∀ r ∈ Ioo 0 Real.pi,
      HasDerivWithinAt φ (Real.cos (r / 2) / ε) (Ioo 0 Real.pi) r := fun r _ ↦
    (((((hasDerivAt_id r).div_const 2).sin.const_mul 2).div_const ε).congr_deriv
      (by dsimp; ring)).hasDerivWithinAt
  have heq : ∀ r ∈ Ioo (0 : ℝ) Real.pi,
      |Real.cos (r / 2) / ε| • G (φ r) = (Real.cos (r / 2) / ε) * G (φ r) := fun r hr ↦ by
    rw [smul_eq_mul, abs_of_nonneg (div_nonneg (cos_half_nonneg hr) hε.le)]
  refine ⟨((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv_φ
    hinj_φ G).mp (him_φ.symm ▸ hG.mono_set Ioo_subset_Ioi_self)).congr_fun heq measurableSet_Ioo,
    ?_⟩
  rw [← him_φ, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_φ hinj_φ]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ (heq r hr).symm

private def besselTailMoment (n : ℕ) (p : ℝ) : ℝ :=
  TauCeti.roundSphereVolume (n - 1) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
    ((1 / 4 : ℝ) * (∫ v in Ioi (0 : ℝ), v ^ ((n : ℝ) / 2 + 2 + p) *
        Real.besselK ((n : ℝ) / 2 + 1) v) +
      ((n : ℝ) / 2) * (∫ v in Ioi (0 : ℝ), v ^ ((n : ℝ) / 2 + 1 + p) *
        Real.besselK ((n : ℝ) / 2) v))

private lemma besselTailMoment_nonneg (n : ℕ) (p : ℝ) : 0 ≤ besselTailMoment n p := by
  have hnn : ∀ ν q : ℝ, 0 ≤ ∫ v in Ioi (0 : ℝ), v ^ q * Real.besselK ν v :=
    fun _ _ ↦ setIntegral_nonneg measurableSet_Ioi fun v _ ↦ rpow_besselK_nonneg _ _ v
  dsimp [besselTailMoment]
  exact mul_nonneg (mul_nonneg (TauCeti.roundSphereVolume_pos (n - 1)).le (by positivity))
    (add_nonneg (mul_nonneg (by norm_num) (hnn _ _))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg n) zero_le_two) (hnn _ _)))

private lemma integral_bessel_tail_bound {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    IntegrableOn (fun r ↦ (r / ε) ^ k * (Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r))
        (Ioo 0 Real.pi) ∧
      TauCeti.roundSphereVolume (n - 1) *
          ∫ r in Ioo (0 : ℝ) Real.pi,
            (r / ε) ^ k * (Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r) ≤
        (Real.pi / 2) ^ k * besselTailMoment n k * ε ^ 2 := by
  let G : ℝ → ℝ → ℝ := fun p v ↦
    (1 / 4 : ℝ) * (v ^ ((n : ℝ) / 2 + 2 + p) * Real.besselK ((n : ℝ) / 2 + 1) v) +
      ((n : ℝ) / 2) * (v ^ ((n : ℝ) / 2 + 1 + p) * Real.besselK ((n : ℝ) / 2) v)
  have hi : ∀ {ν s : ℝ}, 0 ≤ ν → ν < s + 1 →
      IntegrableOn (fun v ↦ v ^ (s + k) * Real.besselK ν v) (Ioi 0) :=
    fun hν hs ↦ integrableOn_rpow_besselK_mellin (by rw [abs_of_nonneg hν]; linarith)
  have hG1 := (hi (ν := (n : ℝ) / 2 + 1) (s := (n : ℝ) / 2 + 2)
    (by positivity) (by linarith)).const_mul (1 / 4 : ℝ)
  have hG2 := (hi (ν := (n : ℝ) / 2) (s := (n : ℝ) / 2 + 1)
    (by positivity) (by linarith)).const_mul ((n : ℝ) / 2)
  have hG_int : IntegrableOn (G k) (Ioi 0) := hG1.add hG2
  obtain ⟨hpull_int, hpull_eq⟩ := pull_half_sin hε hG_int
  let φ : ℝ → ℝ := fun r ↦ 2 * Real.sin (r / 2) / ε
  have hpt : ∀ r ∈ Ioo (0 : ℝ) Real.pi,
      0 ≤ (r / ε) ^ k * (Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r) ∧
      (r / ε) ^ k * (Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r) ≤
        ε ^ 2 * (Real.pi / 2) ^ k * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
          ((Real.cos (r / 2) / ε) * G k (φ r)) := by
    intro r hr; have hc_nn := cos_half_nonneg hr
    have hz_pos : 0 < φ r := div_pos (mul_pos two_pos (sin_half_pos_lt_one hr).1) hε
    have h0_nn : 0 ≤ Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r :=
      mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le) _) (by
        dsimp [chordalRemRad]; rw [indicator_of_mem hr]
        exact mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (besselPow_pos _ hz_pos).le))
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (besselPow_pos _ hz_pos).le))))
    refine ⟨mul_nonneg (pow_nonneg (div_nonneg hr.1.le hε.le) _) h0_nn, ?_⟩
    have hpow : ∀ a b : ℝ, φ r ^ (n - 1) * φ r ^ a * φ r ^ b = φ r ^ ((n : ℝ) - 1 + a + b) :=
      fun a b ↦ by rw [rpow_nat_sub_one (by omega), ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]
    have hp1 : φ r ^ (n - 1) * (φ r ^ 2 * φ r ^ 2) * φ r ^ (-((n : ℝ) / 2 + 1)) =
        φ r ^ ((n : ℝ) / 2 + 2 + 0) := by
      rw [← Real.rpow_natCast (φ r) 2, ← Real.rpow_add hz_pos, hpow]; congr 1; ring
    have hp2 : φ r ^ (n - 1) * φ r ^ 2 * φ r ^ (-((n : ℝ) / 2)) =
        φ r ^ ((n : ℝ) / 2 + 1 + 0) := by rw [← Real.rpow_natCast (φ r) 2, hpow]; congr 1; ring
    have heq : Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r =
        ε * Real.cos (r / 2) ^ (n - 1) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * G 0 (φ r) := by
      dsimp [chordalRemRad, besselPow, G]
      rw [indicator_of_mem hr, show Real.sin r = ε * φ r * Real.cos (r / 2) by
          dsimp [φ]; rw [sin_eq_mul_cos_half r]; field_simp [hε.ne'],
        show 2 * Real.sin (r / 2) ^ 2 = (1 / 2 : ℝ) * ε ^ 2 * φ r ^ 2 by
          dsimp [φ]; field_simp [hε.ne'],
        show 2 * Real.sin (r / 2) / ε = φ r from rfl, mul_pow, mul_pow]
      calc _ = (1 / 4 : ℝ) * Real.cos (r / 2) ^ (n - 1) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
            ((ε ^ (n - 1) * ε ^ (-(n : ℝ))) * ε ^ 2) *
            ((φ r ^ (n - 1) * (φ r ^ 2 * φ r ^ 2) * φ r ^ (-((n : ℝ) / 2 + 1))) *
              Real.besselK ((n : ℝ) / 2 + 1) (φ r)) +
            ((n : ℝ) / 2) * Real.cos (r / 2) ^ (n - 1) * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
            ((ε ^ (n - 1) * ε ^ (-(n : ℝ))) * ε ^ 2) *
            ((φ r ^ (n - 1) * φ r ^ 2 * φ r ^ (-((n : ℝ) / 2))) *
              Real.besselK ((n : ℝ) / 2) (φ r)) := by field_simp [hε.ne']; ring
        _ = _ := by rw [rpow_sub_one_mul_neg hε (by omega), hp1, hp2]; field_simp [hε.ne']
    have hcos_pow : Real.cos (r / 2) ^ (n - 1) ≤ Real.cos (r / 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      exact mul_le_of_le_one_right hc_nn (pow_le_one₀ hc_nn (Real.cos_le_one _))
    have hr_le : (r / ε) ^ k ≤ (Real.pi / 2) ^ k * φ r ^ k := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (div_nonneg hr.1.le hε.le) ?_ k
      rw [div_le_iff₀ hε, show (Real.pi / 2) * φ r * ε = Real.pi * Real.sin (r / 2) by
        dsimp [φ]; field_simp [hε.ne']]
      exact le_pi_mul_sin_half hr.1.le hr.2.le
    have hG_rel : φ r ^ k * G 0 (φ r) = G k (φ r) := by
      have hp : ∀ a : ℝ, φ r ^ k * φ r ^ (a + 0) = φ r ^ (a + k) := fun a ↦ by
        rw [← Real.rpow_natCast (φ r) k, ← Real.rpow_add hz_pos]; congr 1; ring
      dsimp [G]; linear_combination (1 / 4 : ℝ) * Real.besselK ((n : ℝ) / 2 + 1) (φ r) *
        hp ((n : ℝ) / 2 + 2) + ((n : ℝ) / 2) * Real.besselK ((n : ℝ) / 2) (φ r) *
        hp ((n : ℝ) / 2 + 1)
    have hbase : Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r ≤
        ε ^ 2 * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ((Real.cos (r / 2) / ε) * G 0 (φ r)) := by
      have hG0_nn : 0 ≤ G 0 (φ r) := add_nonneg
        (mul_nonneg (by positivity) (rpow_besselK_nonneg _ _ _))
        (mul_nonneg (by positivity) (rpow_besselK_nonneg _ _ _))
      rw [heq]; refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcos_pow hε.le) (by positivity)) hG0_nn).trans_eq ?_
      set g0 := G 0 (φ r); field_simp [hε.ne']
    exact (mul_le_mul hr_le hbase h0_nn (by positivity)).trans_eq (by rw [← hG_rel]; ring)
  have hint : IntegrableOn (fun r ↦ (r / ε) ^ k * (Real.sin r ^ (n - 1) * chordalRemRad n ε 1 r))
      (Ioo 0 Real.pi) := (hpull_int.const_mul _).mono'
    ((((measurable_id.div_const ε).pow_const k).mul ((Real.continuous_sin.measurable.pow_const
      (n - 1)).mul (measurable_chordalRemRad n ε 1))).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt r hr).1]; exact (hpt r hr).2)
  have hG_mono : ∫ v in Ioo (0 : ℝ) (2 / ε), G k v ≤ ∫ v in Ioi (0 : ℝ), G k v :=
    setIntegral_mono_set hG_int (.of_forall fun _ ↦ add_nonneg
      (mul_nonneg (by positivity) (rpow_besselK_nonneg _ _ _))
      (mul_nonneg (by positivity) (rpow_besselK_nonneg _ _ _)))
      Ioo_subset_Ioi_self.eventuallySubset
  have hm := ((setIntegral_mono_on hint (hpull_int.const_mul _) measurableSet_Ioo
    fun r hr ↦ (hpt r hr).2).trans_eq (by rw [integral_const_mul, hpull_eq])).trans
    (mul_le_mul_of_nonneg_left hG_mono (by positivity))
  rw [show ∫ v in Ioi (0 : ℝ), G k v = (1 / 4 : ℝ) * (∫ v in Ioi (0 : ℝ),
      v ^ ((n : ℝ) / 2 + 2 + k) * Real.besselK ((n : ℝ) / 2 + 1) v) + ((n : ℝ) / 2) *
      (∫ v in Ioi (0 : ℝ), v ^ ((n : ℝ) / 2 + 1 + k) * Real.besselK ((n : ℝ) / 2) v) from
    (integral_add hG1 hG2).trans (by rw [integral_const_mul, integral_const_mul])] at hm
  exact ⟨hint, (mul_le_mul_of_nonneg_left hm (TauCeti.roundSphereVolume_pos (n - 1)).le).trans_eq
    (by dsimp [besselTailMoment]; ring)⟩

private lemma integrableOn_rpow_mul_one_add_sq_rpow_half (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * (1 + ρ ^ 2) ^ (-(((n : ℝ) + 2) / 2))) (Ioi 0) := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ ^ (n - 1) * (1 + ρ ^ 2) ^ (-(((n : ℝ) + 2) / 2))) :=
    (continuous_pow _).mul ((continuous_const.add (continuous_pow 2)).rpow_const
      fun ρ ↦ Or.inl (by positivity : (1 : ℝ) + ρ ^ 2 ≠ 0))
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨(integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
      hcont.aestronglyMeasurable ?_,
    ((integrableOn_Ioi_rpow_iff (s := -3) one_pos).mpr (by norm_num)).mono'
      hcont.aestronglyMeasurable ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    rw [Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg hρ.1.le _) (Real.rpow_nonneg (by positivity) _))]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
      (pow_le_one₀ hρ.1.le hρ.2)).trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith) (neg_nonpos.mpr (by positivity)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 1 < ρ)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by positivity) _))]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by linarith))
      (by linarith : ρ ^ 2 ≤ 1 + ρ ^ 2) (neg_nonpos.mpr (by positivity)))
      (pow_nonneg (by linarith) _)).trans_eq ?_
    rw [rpow_nat_sub_one (by omega), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul (by linarith),
      ← Real.rpow_add (by linarith)]; congr 1; ring

private lemma tendsto_integral_regApprox {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let c : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ))
    Tendsto (fun k : ℕ ↦ TauCeti.roundSphereVolume (n - 1) *
        ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) *
          (δ k ^ 2 * (c / ε ^ 2) *
            besselPow ((n : ℝ) / 2 + 1) (regArg ε (δ k) (2 * Real.sin (r / 2) ^ 2))))
      atTop (𝓝 1) := by
  intro δ c
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun _ ↦ by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let G : ℝ → ℝ := fun ρ ↦ ρ ^ (n - 1) * (1 + ρ ^ 2) ^ (-(((n : ℝ) + 2) / 2))
  have hG_int := integrableOn_rpow_mul_one_add_sq_rpow_half n hn
  have hG_val : ∫ ρ in Ioi (0 : ℝ), G ρ = 1 / (n : ℝ) := by
    have hbeta := TauCeti.integral_rpow_mul_one_add_sq_rpow (s := (n : ℝ)) (r := (n : ℝ) + 2)
      (by positivity) (by linarith)
    rw [show G = fun ρ : ℝ ↦ ρ ^ ((n : ℝ) - 1) * (1 + ρ ^ 2) ^ (-((n : ℝ) + 2) / 2) from
        funext fun ρ ↦ by dsimp [G]; rw [rpow_nat_sub_one (by omega)]; congr 2; ring,
      hbeta, show ((n : ℝ) + 2 - n) / 2 = 1 by ring, ProbabilityTheory.beta, Real.Gamma_one,
      mul_one, show (n : ℝ) / 2 + 1 = ((n : ℝ) / 2) + 1 by ring, Real.Gamma_add_one (by positivity)]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne']
  let F : ℕ → ℝ → ℝ := fun k ↦ Set.indicator (Iio (Real.pi / δ k)) fun ρ ↦
    (2 * Real.pi) ^ (-((n : ℝ) / 2)) * (Real.sin (δ k * ρ) / δ k) ^ (n - 1) *
      ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2)) *
      ((regArg ε (δ k) (2 * Real.sin (δ k * ρ / 2) ^ 2)) ^ ((n : ℝ) / 2 + 1) *
        Real.besselK ((n : ℝ) / 2 + 1) (regArg ε (δ k) (2 * Real.sin (δ k * ρ / 2) ^ 2)))
  let M : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * (Real.pi / 2) ^ (n + 2) *
    ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Ioi 0)) := fun k ↦ by
    have harg : Measurable fun ρ : ℝ ↦ regArg ε (δ k) (2 * Real.sin (δ k * ρ / 2) ^ 2) := by
      dsimp [regArg]; fun_prop
    exact ((by fun_prop : Measurable fun ρ : ℝ ↦ (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        (Real.sin (δ k * ρ) / δ k) ^ (n - 1) * ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) ^
        (-(((n : ℝ) + 2) / 2))).mul ((harg.pow_const _).mul
      ((measurable_besselK _).comp harg))).indicator measurableSet_Iio |>.aestronglyMeasurable
  have hF_dom : ∀ k : ℕ, ∀ᵐ ρ ∂(volume.restrict (Ioi 0)), ‖F k ρ‖ ≤ M * G ρ := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
    dsimp [F]; by_cases hlt : ρ < Real.pi / δ k
    · rw [indicator_of_mem hlt]
      have hδρ : 0 < δ k * ρ := mul_pos (hδ_pos k) hρ
      have hδρ_pi : δ k * ρ < Real.pi := (lt_div_iff₀' (hδ_pos k)).mp hlt
      have hsin_nn : 0 ≤ Real.sin (δ k * ρ) / δ k :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hδρ.le hδρ_pi.le) (hδ_pos k).le
      have hsin_le : Real.sin (δ k * ρ) / δ k ≤ ρ :=
        (div_le_iff₀ (hδ_pos k)).mpr ((Real.sin_le hδρ.le).trans_eq (mul_comm _ _))
      have hs2 : (2 / Real.pi) * ρ ≤ 2 * Real.sin (δ k * ρ / 2) / δ k :=
        (le_div_iff₀ (hδ_pos k)).mpr
          (by linarith [Real.mul_le_sin (x := δ k * ρ / 2) (by positivity) (by linarith)])
      have hS_ge :
          (4 / Real.pi ^ 2) * (1 + ρ ^ 2) ≤ (2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1 := by
        have : 4 / Real.pi ^ 2 ≤ 1 :=
          (div_le_one (by positivity)).mpr (by nlinarith [Real.two_le_pi])
        nlinarith [pow_le_pow_left₀ (by positivity) hs2 2,
          show ((2 / Real.pi) * ρ) ^ 2 = (4 / Real.pi ^ 2) * ρ ^ 2 by ring]
      have hS_rpow : ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2)) ≤
          (Real.pi / 2) ^ (n + 2) * (1 + ρ ^ 2) ^ (-(((n : ℝ) + 2) / 2)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hS_ge
          (neg_nonpos.mpr (by positivity))).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity),
          show (4 / Real.pi ^ 2 : ℝ) = (Real.pi / 2) ^ (-2 : ℝ) by
            rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_pow, inv_div]; norm_num,
          ← Real.rpow_mul (by positivity),
          show (-2 : ℝ) * -(((n : ℝ) + 2) / 2) = ↑(n + 2) by push_cast; ring, Real.rpow_natCast]
      have hz_pos := regArg_pos hε (hδ_pos k) (by positivity : 0 ≤ 2 * Real.sin (δ k * ρ / 2) ^ 2)
      have hzk := rpow_mul_besselK_le (by positivity : (0 : ℝ) < (n : ℝ) / 2 + 1) hz_pos
      rw [show ((n : ℝ) / 2 + 1) - 1 = (n : ℝ) / 2 by ring] at hzk
      have hbk_nn := (Real.besselK_pos ((n : ℝ) / 2 + 1) hz_pos).le
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hsin_nn _))
        (by positivity)) (mul_nonneg (by positivity) hbk_nn))]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hsin_nn hsin_le (n - 1)) (by positivity)) hS_rpow (by positivity)
        (by positivity)) hzk (mul_nonneg (by positivity) hbk_nn) (by positivity)).trans_eq
        (by dsimp [M, G]; ring)
    · rw [indicator_of_notMem hlt, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hρ.le _) (by positivity))
  have hF_lim : ∀ᵐ ρ ∂(volume.restrict (Ioi 0)), Tendsto (fun k ↦ F k ρ) atTop
      (𝓝 ((2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) * G ρ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
    have ht0 : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hδ0, .of_forall fun k ↦ mem_Ioi.mpr (hδ_pos k)⟩
    have hev : ∀ᶠ k in atTop, ρ < Real.pi / δ k :=
      ((Tendsto.const_mul_atTop Real.pi_pos (tendsto_inv_nhdsGT_zero.comp ht0)).eventually_gt_atTop
        ρ).mono fun k hk ↦ by rwa [div_eq_mul_inv]
    have hsin_lim : ∀ a > 0, Tendsto (fun k ↦ Real.sin (δ k * a) / δ k) atTop (𝓝 a) := fun a ha ↦ by
      have h0 : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
        simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
      have ht : Tendsto (fun k ↦ δ k * a) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hδ0.mul_const a, .of_forall fun k ↦ mem_Ioi.mpr (mul_pos (hδ_pos k) ha)⟩
      simpa only [Function.comp_def, mul_one] using ((tendsto_const_nhds (x := a)).mul
        (h0.comp ht)).congr fun k ↦ by dsimp [Function.comp_def]; field_simp [(hδ_pos k).ne']
    have hsin2 : Tendsto (fun k ↦ 2 * Real.sin (δ k * ρ / 2) / δ k) atTop (𝓝 ρ) := by
      simpa [show (2 : ℝ) * (ρ / 2) = ρ by ring] using
        ((hsin_lim (ρ / 2) (half_pos hρ)).const_mul 2).congr fun k ↦ by
          rw [← mul_div_assoc, show δ k * (ρ / 2) = δ k * ρ / 2 by ring]
    have hS : Tendsto
        (fun k ↦ ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2)))
        atTop (𝓝 ((ρ ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2)))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).tendsto.comp
        ((hsin2.pow 2).add tendsto_const_nhds)
    have hz0 : Tendsto (fun k ↦ regArg ε (δ k) (2 * Real.sin (δ k * ρ / 2) ^ 2)) atTop (𝓝 0) := by
      have hs : Tendsto (fun k ↦ Real.sin (δ k * ρ / 2)) atTop (𝓝 0) := by
        simpa [Real.sin_zero, Function.comp_def] using
          (Real.continuous_sin.tendsto 0).comp (by simpa using (hδ0.mul_const ρ).div_const 2)
      simpa only [regArg, Function.comp_def, Real.sqrt_zero, zero_div] using
        ((Real.continuous_sqrt.tendsto 0).comp (by
          simpa using (((hs.pow 2).const_mul 2).const_mul 2).add (hδ0.pow 2))).div_const ε
    have hzk := (Real.tendsto_rpow_mul_besselK_nhdsGT_zero
      (by positivity : (0 : ℝ) < (n : ℝ) / 2 + 1)).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz0, .of_forall fun k ↦ mem_Ioi.mpr (regArg_pos hε (hδ_pos k) (by positivity))⟩)
    rw [show ((n : ℝ) / 2 + 1) - 1 = (n : ℝ) / 2 by ring] at hzk
    have hlim' : Tendsto (fun k ↦ F k ρ) atTop (𝓝 ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * ρ ^ (n - 1) *
        (ρ ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2)) *
        ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)))) :=
      (((((hsin_lim ρ hρ).pow (n - 1)).const_mul _).mul hS).mul hzk).congr'
        (hev.mono fun k hk ↦ by dsimp [F, Function.comp_def]; rw [indicator_of_mem hk])
    refine hlim'.trans_eq (congrArg 𝓝 ?_); dsimp [G]; rw [add_comm 1 (ρ ^ 2)]; ring
  have hlim_int := tendsto_integral_of_dominated_convergence (fun ρ ↦ M * G ρ) hF_meas
    (hG_int.const_mul M) hF_dom hF_lim
  have hsub : ∀ k : ℕ, ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) *
      (δ k ^ 2 * (c / ε ^ 2) *
        besselPow ((n : ℝ) / 2 + 1) (regArg ε (δ k) (2 * Real.sin (r / 2) ^ 2))) =
      ∫ ρ in Ioi (0 : ℝ), F k ρ := fun k ↦ by
    have him : (fun ρ : ℝ ↦ δ k * ρ) '' Ioo 0 (Real.pi / δ k) = Ioo 0 Real.pi := by
      ext r; exact ⟨fun ⟨ρ, hρ, h⟩ ↦ h ▸ ⟨mul_pos (hδ_pos k) hρ.1,
          (lt_div_iff₀' (hδ_pos k)).mp hρ.2⟩,
        fun hr ↦ ⟨r / δ k, ⟨div_pos hr.1 (hδ_pos k), div_lt_div_of_pos_right hr.2 (hδ_pos k)⟩,
          mul_div_cancel₀ _ (hδ_pos k).ne'⟩⟩
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun ρ _ ↦ by simpa using ((hasDerivAt_id ρ).const_mul (δ k)).hasDerivWithinAt)
        (fun _ _ _ _ hxy ↦ mul_left_cancel₀ (hδ_pos k).ne' hxy),
      show Ioo (0 : ℝ) (Real.pi / δ k) = Ioi 0 ∩ Iio (Real.pi / δ k) from Ioi_inter_Iio,
      inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← integral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    dsimp [F]; by_cases hlt : ρ < Real.pi / δ k
    · rw [indicator_of_mem hlt, indicator_of_mem hlt, abs_of_pos (hδ_pos k)]
      set S : ℝ := Real.sqrt ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
      have hz_eq : regArg ε (δ k) (2 * Real.sin (δ k * ρ / 2) ^ 2) = (δ k / ε) * S := by
        dsimp [regArg, S]; rw [show 2 * (2 * Real.sin (δ k * ρ / 2) ^ 2) + δ k ^ 2 =
            δ k ^ 2 * ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) by field_simp [(hδ_pos k).ne'],
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hδ_pos k).le]; ring
      have hbp_eq : besselPow ((n : ℝ) / 2 + 1) ((δ k / ε) * S) = ((δ k / ε) * S) ^ (-(n + 2 : ℝ)) *
          (((δ k / ε) * S) ^ ((n : ℝ) / 2 + 1) *
            Real.besselK ((n : ℝ) / 2 + 1) ((δ k / ε) * S)) := by
        dsimp [besselPow]; rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < (δ k / ε) * S)]
        congr 2; ring
      have hpow_S : S ^ (-(n + 2 : ℝ)) =
          ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2)) := by
        dsimp [S]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hδ_pow : δ k * (δ k ^ (n - 1) * δ k ^ 2 * (ε ^ (-(n : ℝ)) / ε ^ 2) *
          (δ k / ε) ^ (-(n + 2 : ℝ))) = 1 := by
        rw [show -(n + 2 : ℝ) = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (div_nonneg (hδ_pos k).le hε.le), Real.rpow_natCast, div_pow, inv_div,
          Real.rpow_neg hε.le, Real.rpow_natCast, pow_add ε n 2,
          show δ k ^ (n + 2) = δ k * (δ k ^ (n - 1) * δ k ^ 2) by
            rw [← mul_assoc, ← pow_succ', ← pow_add, show n - 1 + 1 + 2 = n + 2 by omega]]
        field_simp [(hδ_pos k).ne', hε.ne']
      rw [hz_eq, hbp_eq, Real.mul_rpow (by positivity) hS_pos.le, hpow_S,
        show Real.sin (δ k * ρ) ^ (n - 1) = δ k ^ (n - 1) * (Real.sin (δ k * ρ) / δ k) ^ (n - 1) by
          rw [← mul_pow, mul_div_cancel₀ _ (hδ_pos k).ne']]
      set P := ((2 * Real.sin (δ k * ρ / 2) / δ k) ^ 2 + 1) ^ (-(((n : ℝ) + 2) / 2))
      set K := ((δ k / ε) * S) ^ ((n : ℝ) / 2 + 1) * Real.besselK ((n : ℝ) / 2 + 1) ((δ k / ε) * S)
      dsimp [c]; linear_combination (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        (Real.sin (δ k * ρ) / δ k) ^ (n - 1) * P * K * hδ_pow
    · rw [indicator_of_notMem hlt, indicator_of_notMem hlt]
  have hconst_prod : TauCeti.roundSphereVolume (n - 1) * ((2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) * (1 / (n : ℝ))) = 1 := by
    rw [← mul_assoc, ← mul_assoc, roundSphereVolume_mul_two_pi_neg_half (by omega : 1 ≤ n),
      Real.rpow_neg zero_le_two, Real.Gamma_add_one (by positivity)]
    field_simp [(by positivity : (n : ℝ) ≠ 0), (Real.rpow_pos_of_pos two_pos ((n : ℝ) / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne']
  have hlim_final := hlim_int.const_mul (TauCeti.roundSphereVolume (n - 1))
  rw [integral_const_mul, hG_val, hconst_prod] at hlim_final
  exact hlim_final.congr fun k ↦ by rw [hsub k]

private lemma ae_ne_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (y : sphere (0 : E) 1) :
    ∀ᵐ z ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1), z ≠ y :=
  ae_iff.mpr (by simpa using TauCeti.riemannianVolume_sphere_singleton (E := E) hn y)

private lemma chordalRem_ae_eq_rad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ε sgn : ℝ) (y : sphere (0 : E) 1) :
    (fun z : sphere (0 : E) 1 ↦ chordalRemRad n ε sgn (TauCeti.sphereDist z y)) =ᵐ[
      TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)] (chordalRem n ε sgn · y) :=
  ((ae_ne_sphere hn y).and (ae_ne_sphere hn (-y))).mono fun _ ⟨h1, h2⟩ ↦ chordalRem_eq_rad h1 h2

private lemma measurable_chordalRem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) (ε sgn : ℝ) (y : sphere (0 : E) 1) :
    Measurable (chordalRem n ε sgn · y) := by
  have hu : Measurable fun q : sphere (0 : E) 1 ↦ 1 - ⟪(q : E), (y : E)⟫_ℝ := by fun_prop
  have hr : Measurable fun q : sphere (0 : E) 1 ↦ regArg ε 0 (1 - ⟪(q : E), (y : E)⟫_ℝ) := by
    dsimp [regArg]; fun_prop
  exact ((measurable_const.mul hu).mul ((hu.mul (measurable_const.mul (measurable_besselPow _
    hr))).add (measurable_const.mul (measurable_const.mul (measurable_besselPow _ hr))))).indicator
    (measurableSet_singleton y).compl

private lemma chordalRem_term_abs_le {n : ℕ} {ε c u r₁ r₂ : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    |ε ^ 2 * u * (u * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) r₂) +
      sgn * (n : ℝ) * ((c / ε ^ 2) * besselPow ((n : ℝ) / 2) r₂))| ≤
    ε ^ 2 * u * (u * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) r₁) +
      1 * (n : ℝ) * ((c / ε ^ 2) * besselPow ((n : ℝ) / 2) r₁)) := by
  have hr₂ := hr₁.trans_le hr
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hu)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (mul_nonneg (sq_nonneg _) hu)
  rw [abs_of_nonneg (mul_nonneg hu (mul_nonneg (by positivity) (besselPow_pos _ hr₂).le)),
    abs_mul, abs_mul, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg (mul_nonneg (by positivity) (besselPow_pos _ hr₂).le), one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (besselPow_anti (by positivity) hr₁ hr) (by positivity)) hu)
    (mul_le_mul ((mul_le_mul_of_nonneg_right hsgn (Nat.cast_nonneg n)).trans_eq (one_mul _))
      (mul_le_mul_of_nonneg_left (besselPow_anti (by positivity) hr₁ hr) (by positivity))
      (mul_nonneg (by positivity) (besselPow_pos _ hr₂).le) (Nat.cast_nonneg n))

private lemma integrable_bessel_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ε : ℝ} (hε : 0 < ε) (y : sphere (0 : E) 1) :
    Integrable (chordalRem n ε 1 · y) (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
      Integrable (fun z ↦ (TauCeti.sphereDist z y / ε) * chordalRem n ε 1 z y)
        (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
      Integrable (chordalRem n ε (-1) · y) (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
      (∀ z : sphere (0 : E) 1, |chordalRem n ε (-1) z y| ≤ chordalRem n ε 1 z y) := by
  have hcongr := chordalRem_ae_eq_rad (E := E) (by omega : 1 ≤ n) ε 1 y
  have hint_abs := ((TauCeti.integrable_comp_sphereDist_riemannianVolume_iff (by omega : 1 ≤ n)
    y).mpr (by simpa only [pow_zero, one_mul, smul_eq_mul] using
      (integral_bessel_tail_bound hn hε 0).1)).congr hcongr
  have hint_w := ((TauCeti.integrable_comp_sphereDist_riemannianVolume_iff (by omega : 1 ≤ n) y
      (g := fun r ↦ (r / ε) * chordalRemRad n ε 1 r)).mpr
    ((integral_bessel_tail_bound hn hε 1).1.congr_fun
      (fun _ _ ↦ by dsimp only; rw [smul_eq_mul, pow_one]; ring) measurableSet_Ioo)).congr
    (hcongr.mono fun _ hz ↦ congrArg _ hz)
  have hle : ∀ z : sphere (0 : E) 1, |chordalRem n ε (-1) z y| ≤ chordalRem n ε 1 z y := fun z ↦ by
    by_cases hzy : z = y
    · subst hzy; simp [chordalRem]
    · have hreg : 0 < regArg ε 0 (1 - ⟪(z : E), (y : E)⟫_ℝ) := by
        dsimp [regArg]; rw [zero_pow two_ne_zero, add_zero, two_mul_one_sub_inner z y,
          Real.sqrt_sq (norm_nonneg _)]
        exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hzy))) hε
      have hzm : z ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hzy
      dsimp [chordalRem]; rw [indicator_of_mem hzm, indicator_of_mem hzm]
      exact chordalRem_term_abs_le (n := n) (ε := ε)
        (c := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ)))
        (by positivity) (one_sub_inner_nonneg z y) hreg le_rfl (-1) (by norm_num)
  exact ⟨hint_abs, hint_w, hint_abs.mono' (measurable_chordalRem n ε (-1) y).aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hle z), hle⟩

private lemma aestronglyMeasurable_helmholtzKernel_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        helmholtzKernel n ε p.1 p.2)
      ((TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)).prod
        (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1))) := by
  let S : Set (sphere (0 : E) 1 × sphere (0 : E) 1) := {p | p.1 ≠ p.2}
  have hS_open : IsOpen S := isOpen_ne_fun continuous_fst continuous_snd
  rw [show (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ helmholtzKernel n ε p.1 p.2) =
      S.indicator (fun p ↦ helmholtzPrefactor n ε *
        helmholtzInnerSeq (((n : ℝ) - 1) / 2) ε 0 ⟪(p.1 : E), (p.2 : E)⟫_ℝ) by
      ext ⟨x, z⟩; by_cases hxz : x = z
      · subst hxz; simp [S]
      · have hz : (x, z) ∈ S := hxz; rw [indicator_of_mem hz, helmholtzKernel_eq_inner n ε hxz],
    aestronglyMeasurable_indicator_iff hS_open.measurableSet]
  exact (continuousOn_const.mul ((helmholtzInnerSeq_contDiffOn_infty (by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith) hε).continuousOn.comp
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).continuousOn fun p (hp : p ∈ S) ↦
    mem_Iio.mpr ((sub_nonneg.mp (one_sub_inner_nonneg p.1 p.2)).lt_of_ne fun heq ↦
      absurd (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere p.1)
        (norm_eq_of_mem_sphere p.2)).mp heq)) hp))).aestronglyMeasurable hS_open.measurableSet

private lemma distributional_chordalBesselParametrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) {φ : sphere (0 : E) 1 → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) :
    ∫ x : sphere (0 : E) 1, chordalBesselParametrix n ε x y *
        (φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x)
      ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      φ y + ∫ z : sphere (0 : E) 1, chordalRem n ε (-1) z y * φ z
        ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have : IsFiniteMeasure vol := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  have hci : ∀ {f : sphere (0 : E) 1 → ℝ}, Continuous f → Integrable f vol :=
    fun hc ↦ hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hci_mul : ∀ {f₁ f₂ : sphere (0 : E) 1 → ℝ},
      Continuous f₁ → Continuous f₂ → Integrable (fun x ↦ f₁ x * f₂ x) vol :=
    fun h1 h2 ↦ hci (h1.mul h2)
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹; have hδ_pos : ∀ k, 0 < δ k := fun _ ↦ by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let c : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ε ^ (-(n : ℝ))
  let u : sphere (0 : E) 1 → ℝ := fun x ↦ 1 - ⟪(x : E), (y : E)⟫_ℝ
  let z : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦ regArg ε (δ k) (u x)
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ one_sub_inner_nonneg x y
  have hz_pos : ∀ k x, 0 < z k x := fun k x ↦ regArg_pos hε (hδ_pos k) (hu_nn x)
  let ψ : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦ c * besselPow ((n : ℝ) / 2 - 1) (z k x)
  let A : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦
    δ k ^ 2 * (c / ε ^ 2) * besselPow ((n : ℝ) / 2 + 1) (z k x)
  let R : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦ ε ^ 2 * u x *
    (u x * ((c / ε ^ 4) * besselPow ((n : ℝ) / 2 + 1) (z k x)) +
      (n : ℝ) * (-(c / ε ^ 2) * besselPow ((n : ℝ) / 2) (z k x)))
  have hψ_cd : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) 2 (ψ k) := fun k x ↦
    ((laplaceBeltrami_regParametrix (E := E) (n := n) hε (hδ_pos k) y x).1).of_le (by simp)
  have hbp_cont : ∀ (k : ℕ) (ν : ℝ), Continuous fun x : sphere (0 : E) 1 ↦ besselPow ν (z k x) :=
    fun k ν ↦ continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_besselPow ν (hz_pos k x)).continuousAt.comp
        (by dsimp [z, regArg, u]; fun_prop : Continuous (z k)).continuousAt
  have hA_cont : ∀ k, Continuous (A k) := fun k ↦ continuous_const.mul (hbp_cont k _)
  have hR_cont : ∀ k, Continuous (R k) := fun k ↦ by
    have hu_c : Continuous u := by dsimp [u]; fun_prop
    exact (continuous_const.mul hu_c).mul ((hu_c.mul (continuous_const.mul (hbp_cont k _))).add
      (continuous_const.mul (continuous_const.mul (hbp_cont k _))))
  let g : sphere (0 : E) 1 → ℝ := fun x ↦ φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x
  have hΔφ_c := TauCeti.Manifold.continuous_laplaceBeltrami (hφ.of_le (by simp))
  have hg_cont : Continuous g := hφ.continuous.sub (continuous_const.mul hΔφ_c)
  let Fg : C(sphere (0 : E) 1, ℝ) := ⟨g, hg_cont⟩
  let Fφ : C(sphere (0 : E) 1, ℝ) := ⟨φ, hφ.continuous⟩
  have hIBP : ∀ k, ∫ x, ψ k x * g x ∂vol = ∫ x, A k x * φ x ∂vol + ∫ x, R k x * φ x ∂vol := by
    intro k
    have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left (I := 𝓡 n)
      (M := sphere (0 : E) 1) (hψ_cd k) (HasCompactSupport.of_compactSpace _) (hφ.of_le (by simp))
    rw [show (fun x ↦ ψ k x * g x) = fun x ↦ ψ k x * φ x -
          ε ^ 2 * (ψ k x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x) from
        funext fun _ ↦ by dsimp [g]; ring,
      integral_sub (hci_mul (hψ_cd k).continuous hφ.continuous)
        ((hci_mul (hψ_cd k).continuous hΔφ_c).const_mul _), integral_const_mul, hgreen,
      ← integral_const_mul, ← integral_sub (hci_mul (hψ_cd k).continuous hφ.continuous)
        ((hci_mul (TauCeti.Manifold.continuous_laplaceBeltrami (hψ_cd k))
          hφ.continuous).const_mul _),
      ← integral_add (hci_mul (hA_cont k) hφ.continuous) (hci_mul (hR_cont k) hφ.continuous)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hlap := (laplaceBeltrami_regParametrix (E := E) (n := n) hε (hδ_pos k) y x).2
    change ψ k x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) (ψ k) x = A k x + R k x at hlap
    dsimp only; linear_combination φ x * hlap
  have hae_ne := ae_ne_sphere (E := E) (by omega : 1 ≤ n) y
  have hz0_eq : ∀ {x}, x ≠ y → regArg ε 0 (u x) = ‖(x : E) - (y : E)‖ / ε := fun {x} _ ↦ by
    dsimp [u, regArg]; rw [zero_pow two_ne_zero, add_zero, two_mul_one_sub_inner x y,
      Real.sqrt_sq (norm_nonneg _)]
  have hz0_pos : ∀ {x}, x ≠ y → 0 < regArg ε 0 (u x) := fun {x} hxy ↦
    (hz0_eq hxy).symm ▸ div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))) hε
  have hz_le : ∀ k x, regArg ε 0 (u x) ≤ z k x := fun k x ↦
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ k)])) hε.le
  have hψ_eq : ∀ {x}, x ≠ y →
      c * besselPow ((n : ℝ) / 2 - 1) (regArg ε 0 (u x)) = chordalBesselParametrix n ε x y :=
    fun {x} hxy ↦ by
      rw [chordalBesselParametrix_of_ne n ε hxy, ← hz0_eq hxy]; dsimp [besselPow, c]
      rw [show -((n : ℝ) / 2 - 1) = 1 - (n : ℝ) / 2 by ring]; ring
  have hbp_lim : ∀ (ν : ℝ) {x}, x ≠ y → Tendsto (fun k ↦ besselPow ν (z k x)) atTop
      (𝓝 (besselPow ν (regArg ε 0 (u x)))) := fun ν {x} hxy ↦
    ((contDiffAt_besselPow ν (hz0_pos hxy)).continuousAt.tendsto).comp
      (((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hδ0.pow 2))).div_const ε)
  have hLHS : Tendsto (fun k ↦ ∫ x, ψ k x * g x ∂vol) atTop
      (𝓝 (∫ x, chordalBesselParametrix n ε x y * g x ∂vol)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ chordalBesselParametrix n ε x y * ‖Fg‖)
      (fun k ↦ ((hψ_cd k).continuous.mul hg_cont).aestronglyMeasurable)
      ((integrable_chordalBesselParametrix hn hε y).mul_const _) (fun k ↦ ?_) ?_
    · filter_upwards [hae_ne] with x hxy
      have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (by positivity) (besselPow_pos _ (hz_pos k x)).le)]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (besselPow_anti (by linarith) (hz0_pos hxy)
        (hz_le k x)) (by positivity)).trans_eq (hψ_eq hxy)) (Fg.norm_coe_le_norm x) (abs_nonneg _)
        (chordalBesselParametrix_nonneg n hε x y)
    · filter_upwards [hae_ne] with x hxy
      simpa [hψ_eq hxy] using ((hbp_lim ((n : ℝ) / 2 - 1) hxy).const_mul c).mul_const (g x)
  obtain ⟨hint_abs, -, -, -⟩ := integrable_bessel_tail hn hε y
  have hR_lim : Tendsto (fun k ↦ ∫ x, R k x * φ x ∂vol) atTop
      (𝓝 (∫ z, chordalRem n ε (-1) z y * φ z ∂vol)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ chordalRem n ε 1 x y * ‖Fφ‖)
      (fun k ↦ ((hR_cont k).mul hφ.continuous).aestronglyMeasurable) (hint_abs.mul_const _)
      (fun k ↦ ?_) ?_
    · filter_upwards [hae_ne] with x hxy
      have hxm : x ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hxy
      have hR_le : |R k x| ≤ chordalRem n ε 1 x y := by
        dsimp [R, chordalRem]; rw [indicator_of_mem hxm,
          show (n : ℝ) * (-(c / ε ^ 2) * besselPow ((n : ℝ) / 2) (z k x)) =
            (-1) * (n : ℝ) * ((c / ε ^ 2) * besselPow ((n : ℝ) / 2) (z k x)) by ring]
        exact chordalRem_term_abs_le (n := n) (ε := ε) (c := c) (by positivity) (hu_nn x)
          (hz0_pos hxy) (hz_le k x) (-1) (by norm_num)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hR_le (Fφ.norm_coe_le_norm x) (abs_nonneg _) ((abs_nonneg _).trans hR_le)
    · filter_upwards [hae_ne] with x hxy
      have hxm : x ∈ ({y}ᶜ : Set (sphere (0 : E) 1)) := hxy
      convert (((((hbp_lim ((n : ℝ) / 2 + 1) hxy).const_mul (c / ε ^ 4)).const_mul (u x)).add
        ((((hbp_lim ((n : ℝ) / 2) hxy).const_mul (-(c / ε ^ 2))).const_mul (n : ℝ)))).const_mul
        (ε ^ 2 * u x)).mul_const (φ x) using 2
      dsimp [chordalRem]; rw [indicator_of_mem hxm]; ring
  let mass : ℕ → ℝ := fun k ↦ ∫ x, A k x ∂vol
  have hmass_lim : Tendsto mass atTop (𝓝 1) := by
    refine (tendsto_integral_regApprox hn hε).congr fun k ↦ ?_
    dsimp [mass, vol]; simp_rw [A, z, u, TauCeti.one_sub_inner_eq_two_mul_sin_sq]
    rw [TauCeti.integral_comp_sphereDist_riemannianVolume (E := E) (by omega : 1 ≤ n) y
      (fun r ↦ δ k ^ 2 * (c / ε ^ 2) *
        besselPow ((n : ℝ) / 2 + 1) (regArg ε (δ k) (2 * Real.sin (r / 2) ^ 2)))]
    simp_rw [smul_eq_mul]; rfl
  have hA_nn : ∀ k x, 0 ≤ A k x := fun k x ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (besselPow_pos _ (hz_pos k x)).le
  have hA_diff_lim : Tendsto (fun k ↦ ∫ x, A k x * (φ x - φ y) ∂vol) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro γ hγ
    obtain ⟨r₀, hr₀, hφ_loc⟩ := Metric.continuousAt_iff.mp
      (hφ.continuous.continuousAt (x := y)) (γ / 4) (by positivity)
    let C_off : ℝ := (c / ε ^ 2) * besselPow ((n : ℝ) / 2 + 1) (r₀ / ε)
    have hCoff_nn : 0 ≤ C_off := mul_nonneg (by positivity) (besselPow_pos _ (div_pos hr₀ hε)).le
    have hoff_lt := ((by simpa [mul_assoc] using ((hδ0.pow 2).const_mul
        ((2 * ‖Fφ‖) * C_off)).mul_const (vol.real univ) :
      Tendsto (fun k ↦ (2 * ‖Fφ‖) * C_off * δ k ^ 2 * vol.real univ) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < γ / 2)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hmass_lim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))).and hoff_lt)
    refine ⟨N, fun k hk ↦ ?_⟩; obtain ⟨hmass_k, hoff_k⟩ := hN k hk
    have hA_int := hci (hA_cont k)
    have hint_diff : Integrable (fun x ↦ A k x * (φ x - φ y)) vol :=
      hci_mul (hA_cont k) (hφ.continuous.sub continuous_const)
    have hnorm : ∀ x, ‖A k x * (φ x - φ y)‖ = A k x * |φ x - φ y| := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA_nn k x)]
    have hin : ‖∫ x in ball y r₀, A k x * (φ x - φ y) ∂vol‖ ≤ γ / 2 := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        hint_diff.integrableOn.norm (hA_int.integrableOn.const_mul (γ / 4)) measurableSet_ball
        fun x hx ↦ by
          rw [hnorm, mul_comm]; exact mul_le_mul_of_nonneg_right
            (Real.dist_eq (φ x) (φ y) ▸ (hφ_loc hx).le) (hA_nn k x)).trans ?_)
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral hA_int (.of_forall (hA_nn k)))
        (by positivity)).trans ((mul_le_mul_of_nonneg_left hmass_k (by positivity)).trans_eq
          (by ring))
    have hout : ‖∫ x in (ball y r₀)ᶜ, A k x * (φ x - φ y) ∂vol‖ < γ / 2 := by
      refine (norm_integral_le_integral_norm _).trans_lt ((setIntegral_mono_on
        hint_diff.integrableOn.norm
        (integrable_const (C_off * δ k ^ 2 * (2 * ‖Fφ‖))).integrableOn
        measurableSet_ball.compl fun x hx ↦ ?_).trans_lt ?_)
      · have hdist : r₀ ≤ ‖(x : E) - (y : E)‖ := by
          simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hx
        have h2u : r₀ ^ 2 ≤ 2 * u x :=
          (two_mul_one_sub_inner x y).symm ▸ pow_le_pow_left₀ hr₀.le hdist 2
        have hrz : r₀ / ε ≤ z k x := div_le_div_of_nonneg_right ((Real.sqrt_sq hr₀.le).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ k)]))) hε.le
        have hA_off : A k x ≤ C_off * δ k ^ 2 :=
          (mul_le_mul_of_nonneg_left (besselPow_anti (by positivity) (div_pos hr₀ hε) hrz)
            (by positivity)).trans_eq (by dsimp [A, C_off]; ring)
        rw [hnorm]; exact (mul_le_mul hA_off (((abs_sub _ _).trans (add_le_add
          (Fφ.norm_coe_le_norm x) (Fφ.norm_coe_le_norm y))).trans_eq (two_mul ‖Fφ‖).symm)
          (abs_nonneg _) (mul_nonneg hCoff_nn (sq_nonneg _))).trans_eq (by ring)
      · rw [setIntegral_const, smul_eq_mul, mul_comm (vol.real _)]
        exact ((mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
          (mul_nonneg (mul_nonneg hCoff_nn (sq_nonneg _)) (by positivity))).trans_eq
          (by ring)).trans_lt hoff_k
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs,
      ← integral_add_compl (s := ball y r₀) measurableSet_ball hint_diff]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hin hout).trans_eq (add_halves γ))
  have hA_lim : Tendsto (fun k ↦ ∫ x, A k x * φ x ∂vol) atTop (𝓝 (φ y)) := by
    have heq : ∀ k, ∫ x, A k x * φ x ∂vol = ∫ x, A k x * (φ x - φ y) ∂vol + φ y * mass k := by
      intro k; dsimp only [mass]
      have hsub_c : Continuous fun x ↦ φ x - φ y := hφ.continuous.sub continuous_const
      rw [← integral_const_mul, ← integral_add (hci_mul (hA_cont k) hsub_c)
        ((hci (hA_cont k)).const_mul (φ y))]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    simpa [heq] using hA_diff_lim.add (hmass_lim.const_mul (φ y))
  exact tendsto_nhds_unique hLHS (by simpa [hIBP] using hA_lim.add hR_lim)

private lemma sub_chordalBesselParametrix_ae_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) :
    ∀ᵐ x ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1),
      chordalBesselParametrix n ε x y - helmholtzKernel n ε x y =
        ∫ z : sphere (0 : E) 1, helmholtzKernel n ε x z * chordalRem n ε (-1) z y
          ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have : IsFiniteMeasure vol := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  obtain ⟨-, -, hint_rem, -⟩ := integrable_bessel_tail hn hε y
  have hprod_aesm : AEStronglyMeasurable
      (uncurry fun x z : sphere (0 : E) 1 ↦ helmholtzKernel n ε x z * chordalRem n ε (-1) z y)
      (vol.prod vol) := (aestronglyMeasurable_helmholtzKernel_prod (E := E) hn hε).mul
    ((measurable_chordalRem n ε (-1) y).comp measurable_snd).aestronglyMeasurable
  have hprod_int : Integrable
      (uncurry fun x z : sphere (0 : E) 1 ↦ helmholtzKernel n ε x z * chordalRem n ε (-1) z y)
      (vol.prod vol) := by
    rw [integrable_prod_iff' hprod_aesm]
    refine ⟨.of_forall fun z ↦ by
        simpa [uncurry] using (integrable_helmholtzKernel hn hε z).mul_const _,
      hint_rem.abs.congr (.of_forall fun z ↦ ?_)⟩
    dsimp only [uncurry]
    rw [show ∫ x, ‖helmholtzKernel n ε x z * chordalRem n ε (-1) z y‖ ∂vol =
        |chordalRem n ε (-1) z y| * ∫ x, helmholtzKernel n ε x z ∂vol by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (helmholtzKernel_nonneg hn hε x z), mul_comm]),
      integral_helmholtzKernel_eq_one hn hε z, mul_one]
  let K' : sphere (0 : E) 1 → ℝ := fun x ↦
    chordalBesselParametrix n ε x y - ∫ z, helmholtzKernel n ε x z * chordalRem n ε (-1) z y ∂vol
  have hEq : ∀ φ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ →
      ∫ x, K' x * (φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x) ∂vol = φ y :=
    fun φ hφ ↦ by
      let g : sphere (0 : E) 1 → ℝ :=
        fun x ↦ φ x - ε ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x
      have hg_cont : Continuous g := hφ.continuous.sub
        (continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami (hφ.of_le (by simp))))
      let Fg : C(sphere (0 : E) 1, ℝ) := ⟨g, hg_cont⟩
      have hgprod_int : Integrable (uncurry fun x z : sphere (0 : E) 1 ↦
          (helmholtzKernel n ε x z * chordalRem n ε (-1) z y) * g x) (vol.prod vol) :=
        (hprod_int.bdd_mul (hg_cont.comp continuous_fst).aestronglyMeasurable
          (.of_forall fun p ↦ Fg.norm_coe_le_norm p.1)).congr
          (.of_forall fun ⟨x, z⟩ ↦ by dsimp [uncurry]; ring)
      have hrhs : ∫ z, (∫ x, (helmholtzKernel n ε x z * chordalRem n ε (-1) z y) * g x ∂vol) ∂vol =
          ∫ z, chordalRem n ε (-1) z y * φ z ∂vol := integral_congr_ae (.of_forall fun z ↦ by
        dsimp only; rw [show (fun x ↦ (helmholtzKernel n ε x z * chordalRem n ε (-1) z y) * g x) =
            fun x ↦ chordalRem n ε (-1) z y * (helmholtzKernel n ε x z * g x) from
            funext fun _ ↦ by ring,
          integral_const_mul, integral_helmholtzKernel_mul_sub_laplaceBeltrami_of_infty hn hε z hφ])
      have hleft : Integrable (fun x ↦ chordalBesselParametrix n ε x y * g x) vol :=
        (integrable_chordalBesselParametrix hn hε y).mul_bdd hg_cont.aestronglyMeasurable
          (.of_forall fun x ↦ Fg.norm_coe_le_norm x)
      have hright : Integrable
          (fun x ↦ (∫ z, helmholtzKernel n ε x z * chordalRem n ε (-1) z y ∂vol) * g x) vol :=
        (hprod_int.integral_prod_left.congr (.of_forall fun _ ↦ rfl)).mul_bdd
          hg_cont.aestronglyMeasurable (.of_forall fun x ↦ Fg.norm_coe_le_norm x)
      rw [show (fun x ↦ K' x * g x) = fun x ↦ chordalBesselParametrix n ε x y * g x -
            (∫ z, helmholtzKernel n ε x z * chordalRem n ε (-1) z y ∂vol) * g x from
          funext fun _ ↦ by dsimp [K']; ring,
        integral_sub hleft hright, distributional_chordalBesselParametrix hn hε y hφ,
        integral_congr_ae (.of_forall fun x ↦ (integral_mul_const _ _).symm),
        integral_integral_swap hgprod_int, hrhs, add_sub_cancel_right]
  exact (eq_ae_helmholtzKernel_of_forall_integral_eq hn hε y
    ((integrable_chordalBesselParametrix hn hε y).sub hprod_int.integral_prod_left) hEq).mono
    fun x hx ↦ by dsimp [K'] at hx; linarith

private lemma integrable_weighted_sub_chordalBesselParametrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : E) 1) :
    Integrable (fun x : sphere (0 : E) 1 ↦ (1 + TauCeti.sphereDist x y / ε) *
        |helmholtzKernel n ε x y - chordalBesselParametrix n ε x y|)
      (TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
  ((integrable_helmholtzKernel hn hε y).sub
    (integrable_chordalBesselParametrix hn hε y)).abs.bdd_mul (c := 1 + Real.pi / ε)
    (continuous_const.add ((TauCeti.continuous_sphereDist.comp
      (continuous_id.prodMk continuous_const)).div_const ε)).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (add_nonneg zero_le_one
        (div_nonneg (TauCeti.sphereDist_nonneg x y) hε.le))]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (TauCeti.sphereDist_le_pi x y) hε.le))

/-- **Uniform `O(ε²)` weighted `L¹` Bessel parametrix approximation:** for `2 ≤ n`, there
exists `C > 0` (depending only on `n`) such that for every `ε > 0` and `y ∈ Sⁿ`,
`∫_{Sⁿ} (1 + d(x, y) / ε) |K_ε(x, y) - P_ε(x, y)| dV(x) ≤ C ε²`. -/
theorem exists_weighted_L1_sub_chordalBesselParametrix_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), 0 < ε → ∀ y : sphere (0 : E) 1,
      ∫ x : sphere (0 : E) 1, (1 + TauCeti.sphereDist x y / ε) *
          |helmholtzKernel n ε x y - chordalBesselParametrix n ε x y|
        ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤ C * ε ^ 2 := by
  let C₁ : ℝ := besselTailMoment n 0; let C₂ : ℝ := (Real.pi / 2) * besselTailMoment n 1
  let C : ℝ := (2 + (n : ℝ) * Real.pi ^ 2 / 2) * C₁ + C₂ + 1
  have hC₁_nn : 0 ≤ C₁ := besselTailMoment_nonneg n 0
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by positivity) (besselTailMoment_nonneg n 1)
  refine ⟨C, by positivity, fun ε hε y ↦ ?_⟩
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have : IsFiniteMeasure vol := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  obtain ⟨-, hb₁⟩ := integral_bessel_tail_bound hn hε 0
  obtain ⟨-, hb₂⟩ := integral_bessel_tail_bound hn hε 1
  simp only [pow_zero, one_mul, Nat.cast_zero] at hb₁; simp only [pow_one, Nat.cast_one] at hb₂
  obtain ⟨hint_abs, hint_w, -, hle⟩ := integrable_bessel_tail hn hε y
  have hcongr_abs := chordalRem_ae_eq_rad (E := E) (by omega : 1 ≤ n) ε 1 y
  have hint_c1 : ∫ z, chordalRem n ε 1 z y ∂vol ≤ C₁ * ε ^ 2 := by
    rw [← integral_congr_ae hcongr_abs,
      TauCeti.integral_comp_sphereDist_riemannianVolume (by omega : 1 ≤ n) y]
    simpa only [smul_eq_mul] using hb₁
  have hint_c2 : ∫ z, (TauCeti.sphereDist z y / ε) * chordalRem n ε 1 z y ∂vol ≤ C₂ * ε ^ 2 := by
    rw [← integral_congr_ae (hcongr_abs.mono fun _ hz ↦ congrArg _ hz),
      TauCeti.integral_comp_sphereDist_riemannianVolume (by omega : 1 ≤ n) y
        (fun r ↦ (r / ε) * chordalRemRad n ε 1 r)]
    simp_rw [smul_eq_mul, mul_left_comm (Real.sin _ ^ (n - 1))]; exact hb₂
  let m₁ : ℝ := TauCeti.roundSphereVolume (n - 1) *
    ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * ((r / ε) * helmholtzRadialProfile n ε r)
  have hm1_eq : ∀ z : sphere (0 : E) 1,
      ∫ x, (TauCeti.sphereDist x z / ε) * helmholtzKernel n ε x z ∂vol = m₁ := fun z ↦ by
    dsimp only [vol]; simp_rw [helmholtzKernel_def]
    rw [TauCeti.integral_comp_sphereDist_riemannianVolume (by omega : 1 ≤ n) z
      (fun r ↦ (r / ε) * helmholtzRadialProfile n ε r)]
    simp_rw [smul_eq_mul]; rfl
  have hm1_le : m₁ ≤ 1 + (n : ℝ) * Real.pi ^ 2 / 2 :=
    (hm1_eq y).symm ▸ integral_sphereDist_div_mul_helmholtzKernel_le hn hε y
  let F : sphere (0 : E) 1 → sphere (0 : E) 1 → ℝ := fun x z ↦
    ((1 + TauCeti.sphereDist x z / ε) + TauCeti.sphereDist z y / ε) *
      helmholtzKernel n ε x z * chordalRem n ε 1 z y
  have hF_aesm : AEStronglyMeasurable (uncurry F) (vol.prod vol) :=
    (((measurable_const.add (TauCeti.continuous_sphereDist.measurable.div_const ε)).add
      ((TauCeti.continuous_sphereDist.measurable.comp
        (measurable_snd.prodMk measurable_const)).div_const ε)).aestronglyMeasurable.mul
      (aestronglyMeasurable_helmholtzKernel_prod (E := E) hn hε)).mul
      ((measurable_chordalRem n ε 1 y).comp measurable_snd).aestronglyMeasurable
  have hrem_nn : ∀ z, 0 ≤ chordalRem n ε 1 z y := fun z ↦ (abs_nonneg _).trans (hle z)
  have hF_split : ∀ z, (fun x ↦ F x z) = fun x ↦
      ((1 + TauCeti.sphereDist z y / ε) * chordalRem n ε 1 z y) * helmholtzKernel n ε x z +
      chordalRem n ε 1 z y * ((TauCeti.sphereDist x z / ε) * helmholtzKernel n ε x z) :=
    fun z ↦ funext fun x ↦ by dsimp [F]; ring
  have hF_inner : ∀ z, ∫ x, F x z ∂vol =
      (1 + m₁) * chordalRem n ε 1 z y + (TauCeti.sphereDist z y / ε) * chordalRem n ε 1 z y :=
    fun z ↦ by
      rw [hF_split z, integral_add ((integrable_helmholtzKernel hn hε z).const_mul _)
        ((integrable_sphereDist_div_mul_helmholtzKernel hn hε z).const_mul _),
        integral_const_mul, integral_const_mul, integral_helmholtzKernel_eq_one hn hε z,
        hm1_eq z]; ring
  have hF_int : Integrable (uncurry F) (vol.prod vol) := by
    rw [integrable_prod_iff' hF_aesm]
    refine ⟨.of_forall fun z ↦ by
        dsimp only [uncurry]; rw [hF_split z]
        exact ((integrable_helmholtzKernel hn hε z).const_mul _).add
          ((integrable_sphereDist_div_mul_helmholtzKernel hn hε z).const_mul _),
      ((hint_abs.const_mul (1 + m₁)).add hint_w).congr (.of_forall fun z ↦ by
        dsimp only [Pi.add_apply, uncurry]; rw [← hF_inner z]
        exact integral_congr_ae (.of_forall fun x ↦ (Real.norm_of_nonneg (mul_nonneg (mul_nonneg
          (add_nonneg (add_nonneg zero_le_one (div_nonneg (TauCeti.sphereDist_nonneg x z) hε.le))
          (div_nonneg (TauCeti.sphereDist_nonneg z y) hε.le)) (helmholtzKernel_nonneg hn hε x z))
          (hrem_nn z))).symm))⟩
  have hmono_ae : ∫ x, (1 + TauCeti.sphereDist x y / ε) *
      |helmholtzKernel n ε x y - chordalBesselParametrix n ε x y| ∂vol ≤
      ∫ x, (∫ z, F x z ∂vol) ∂vol := by
    refine integral_mono_ae (integrable_weighted_sub_chordalBesselParametrix hn hε y)
      hF_int.integral_prod_left ?_
    filter_upwards [sub_chordalBesselParametrix_ae_eq hn hε y,
      ((integrable_prod_iff hF_aesm).mp hF_int).1] with x hx hFz_int
    have hK_aesm : AEStronglyMeasurable (fun z ↦ helmholtzKernel n ε x z) vol :=
      (integrable_helmholtzKernel hn hε x).aestronglyMeasurable.congr
        (.of_forall fun z ↦ helmholtzKernel_symm n ε z x)
    have hK1_int : Integrable (fun z ↦ helmholtzKernel n ε x z * chordalRem n ε 1 z y) vol :=
      hFz_int.mono' (hK_aesm.mul (measurable_chordalRem n ε 1 y).aestronglyMeasurable)
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (helmholtzKernel_nonneg hn hε x z) (hrem_nn z))]
          have h1 : (1 : ℝ) ≤ (1 + TauCeti.sphereDist x z / ε) + TauCeti.sphereDist z y / ε := by
            linarith [div_nonneg (TauCeti.sphereDist_nonneg x z) hε.le,
              div_nonneg (TauCeti.sphereDist_nonneg z y) hε.le]
          exact (one_mul _).symm.trans_le ((mul_le_mul_of_nonneg_right h1
            (mul_nonneg (helmholtzKernel_nonneg hn hε x z) (hrem_nn z))).trans_eq
            (by dsimp [F]; ring)))
    have hKm1_bd : ∀ z, ‖helmholtzKernel n ε x z * chordalRem n ε (-1) z y‖ ≤
        helmholtzKernel n ε x z * chordalRem n ε 1 z y := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzKernel_nonneg hn hε x z)]
      exact mul_le_mul_of_nonneg_left (hle z) (helmholtzKernel_nonneg hn hε x z)
    rw [abs_sub_comm, hx, ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (integral_mono
      (hK1_int.mono' (hK_aesm.mul (measurable_chordalRem n ε (-1) y).aestronglyMeasurable).norm
        (.of_forall fun z ↦ by rw [norm_norm]; exact hKm1_bd z)) hK1_int hKm1_bd))
      (add_nonneg zero_le_one (div_nonneg (TauCeti.sphereDist_nonneg x y) hε.le))).trans ?_
    rw [← integral_const_mul]
    exact integral_mono (hK1_int.const_mul _) hFz_int fun z ↦ by
      have hd : TauCeti.sphereDist x y / ε ≤
          TauCeti.sphereDist x z / ε + TauCeti.sphereDist z y / ε := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (PaperLib.sphereDist_triangle x z y) hε.le
      exact (mul_le_mul_of_nonneg_right (by linarith : 1 + TauCeti.sphereDist x y / ε ≤
        (1 + TauCeti.sphereDist x z / ε) + TauCeti.sphereDist z y / ε)
        (mul_nonneg (helmholtzKernel_nonneg hn hε x z) (hrem_nn z))).trans_eq (by dsimp [F]; ring)
  refine (hmono_ae.trans_eq (integral_integral_swap hF_int)).trans ?_
  rw [show ∫ z, (∫ x, F x z ∂vol) ∂vol = (1 + m₁) * (∫ z, chordalRem n ε 1 z y ∂vol) +
      ∫ z, (TauCeti.sphereDist z y / ε) * chordalRem n ε 1 z y ∂vol by
    simp_rw [hF_inner]; rw [integral_add (hint_abs.const_mul _) hint_w, integral_const_mul]]
  have hm1_bd := mul_le_mul (by linarith : 1 + m₁ ≤ 2 + (n : ℝ) * Real.pi ^ 2 / 2) hint_c1
    (integral_nonneg hrem_nn) (by positivity)
  exact (add_le_add hm1_bd hint_c2).trans (by dsimp [C]; nlinarith [sq_nonneg ε])

end WeightedL1Bound

/-! ### Section 3: Concrete `S²` Witness -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Concrete `S²` parametrix witness (`n = 2`):** at `e₀ = (1, 0, 0)` and `e₁ = (0, 1, 0)`,
both `P_ε(e₁, e₀)` and `P_ε(-e₀, e₀)` are strictly positive, `P_ε(e₀, e₁) = P_ε(e₁, e₀)`, and
`P_ε(·, e₀)` is integrable on `S²`. -/
theorem chordalBesselParametrix_sphereTwo_witness {ε : ℝ} (hε : 0 < ε) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    0 < chordalBesselParametrix 2 ε e₁ e₀ ∧
      0 < chordalBesselParametrix 2 ε (-e₀) e₀ ∧
      chordalBesselParametrix 2 ε e₀ e₁ = chordalBesselParametrix 2 ε e₁ e₀ ∧
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        chordalBesselParametrix 2 ε x e₀)
        (TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  intro e₀ e₁
  have hne1 : e₁ ≠ e₀ := fun h ↦ by
    simpa [e₀, e₁] using congrArg (fun p : sphere _ 1 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0) h
  have hne2 : -e₀ ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun p : sphere _ 1 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [e₀] at h0; norm_num at h0
  exact ⟨chordalBesselParametrix_pos_of_ne 2 hε hne1, chordalBesselParametrix_pos_of_ne 2 hε hne2,
    chordalBesselParametrix_symm 2 ε e₀ e₁, integrable_chordalBesselParametrix (by norm_num) hε e₀⟩

end Witnesses

end SphereHelmholtz
end
