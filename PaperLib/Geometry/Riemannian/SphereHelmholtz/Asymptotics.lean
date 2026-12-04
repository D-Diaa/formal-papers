/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Geometry.Riemannian.BoundedVariation.SphereJacobian
public import PaperLib.Geometry.Riemannian.SphereHelmholtz.Moments
public import PaperLib.Geometry.Riemannian.SphereHelmholtz.Parametrix

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Short-Range First-Moment and Radial Asymptotics for Spherical Helmholtz Kernels

Building on `PaperLib.Geometry.Riemannian.SphereHelmholtz.Parametrix`, establishes the exact
scaled first-moment limit
`lim_{ε → 0⁺} k_n ∫_{Sⁿ} (d(x, y) / ε) K_ε(x, y) dV(x) = 1`, the scaled radial asymptotic limit
`(σ_{n - 1} / ε) ∫₀^π k_ε(r) (sin r)^{n - 1} g(r) dr → D / k_n` for general `O(r)` profiles with
`g(r) / r → D`, and a concrete `S²` realization.

## Main declarations

* `SphereHelmholtz.tendsto_sphereVolumeRatio_mul_firstMoment_helmholtzKernel`: exact scaled
  first-moment limit on `Sⁿ` (`2 ≤ n`).
* `SphereHelmholtz.tendsto_scaled_radial_integral_helmholtzKernel`: scaled radial integral limit
  for `O(r)` profiles as `ε → 0⁺`.
* `SphereHelmholtz.firstMoment_helmholtzKernel_sphereTwo_tendsto`: concrete `S²` witness (`π / 2`).
-/

public section

open Bundle Manifold MeasureTheory Metric Module Set Filter Function
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

noncomputable section

namespace SphereHelmholtz

section Helpers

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

private lemma measurable_besselK (ν : ℝ) : Measurable (Real.besselK ν) := by
  rw [show Real.besselK ν = fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) from funext (Real.besselK_def ν)]
  exact ((Real.continuous_exp.comp ((continuous_snd.neg).mul
    (Real.continuous_cosh.comp continuous_fst))).mul (Real.continuous_cosh.comp
      (continuous_const.mul continuous_fst))).stronglyMeasurable.integral_prod_left'.measurable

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

end Helpers

/-! ### Section 1: Exact First-Moment and Scaled Radial Asymptotic Limits -/

section FirstMomentLimit

private lemma tendsto_arcsin_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.arcsin t / t) (𝓝[>] 0) (𝓝 1) := by
  simpa [Real.arcsin_zero, div_eq_inv_mul] using
    (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).tendsto_slope_zero_right

/-- **Exact scaled first-moment limit:** for `2 ≤ n` and `y ∈ Sⁿ`,
`lim_{ε → 0⁺} k_n ∫_{Sⁿ} (d(x, y) / ε) K_ε(x, y) dV(x) = 1`. -/
theorem tendsto_sphereVolumeRatio_mul_firstMoment_helmholtzKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 2 ≤ n) [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (y : sphere (0 : E) 1) :
    Tendsto (fun ε : ℝ ↦ RiemannianBV.sphereVolumeRatio n *
        ∫ x : sphere (0 : E) 1,
          (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y
          ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1))
      (𝓝[>] 0) (𝓝 1) := by
  let vol := TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  let M_K : ℝ → ℝ := fun ε ↦ ∫ x, (TauCeti.sphereDist x y / ε) * helmholtzKernel n ε x y ∂vol
  let M_P : ℝ → ℝ :=
    fun ε ↦ ∫ x, (TauCeti.sphereDist x y / ε) * chordalBesselParametrix n ε x y ∂vol
  obtain ⟨C, -, hC⟩ := exists_weighted_L1_sub_chordalBesselParametrix_le (E := E) hn
  have hdiff : Tendsto (fun ε ↦ M_K ε - M_P ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      ((by fun_prop : Continuous fun ε : ℝ ↦ C * ε ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hK_int := integrable_sphereDist_div_mul_helmholtzKernel hn hε y
    have hP_int : Integrable (fun x ↦ (TauCeti.sphereDist x y / ε) *
        chordalBesselParametrix n ε x y) vol :=
      (integrable_chordalBesselParametrix hn hε y).bdd_mul
        ((TauCeti.continuous_sphereDist.comp (continuous_id.prodMk continuous_const)).div_const
          ε).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (TauCeti.sphereDist_nonneg x y) hε.le)]
          exact div_le_div_of_nonneg_right (TauCeti.sphereDist_le_pi x y) hε.le)
    rw [show M_K ε - M_P ε = ∫ x, (TauCeti.sphereDist x y / ε) *
        (helmholtzKernel n ε x y - chordalBesselParametrix n ε x y) ∂vol from
      (integral_sub hK_int hP_int).symm.trans (integral_congr_ae (.of_forall fun _ ↦ by ring))]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((hK_int.sub hP_int).congr (.of_forall fun _ ↦ by dsimp [Pi.sub_apply]; ring)).norm
      (integrable_weighted_sub_chordalBesselParametrix hn hε y) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg (TauCeti.sphereDist_nonneg x y) hε.le)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans (hC ε hε y))
  let G0 : ℝ → ℝ → ℝ := fun ε v ↦ (Real.arcsin (ε * v / 2) / (ε * v / 2)) *
    Real.sqrt (1 - (ε * v / 2) ^ 2) ^ (n - 2) *
    (v ^ ((n : ℝ) / 2 + 1) * Real.besselK ((n : ℝ) / 2 - 1) v)
  let G : ℝ → ℝ → ℝ := fun ε ↦ Set.indicator (Ioo 0 (2 / ε)) (G0 ε)
  let B : ℝ → ℝ :=
    fun v ↦ (Real.pi / 2) * (v ^ ((n : ℝ) / 2 + 1) * Real.besselK ((n : ℝ) / 2 - 1) v)
  have hB_int : IntegrableOn B (Ioi 0) := (integrableOn_rpow_besselK_mellin (by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [abs_of_nonneg (by linarith)]; linarith)).const_mul _
  have hG_meas : ∀ ε, AEStronglyMeasurable (G ε) (volume.restrict (Ioi 0)) := fun ε ↦ by
    have hl : Measurable fun v : ℝ ↦ ε * v / 2 := (measurable_const.mul measurable_id).div_const 2
    exact ((((Real.continuous_arcsin.measurable.comp hl).div hl).mul
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (hl.pow_const 2))).pow_const _)).mul
      ((measurable_id.pow_const _).mul (measurable_besselK _))).indicator
      measurableSet_Ioo |>.aestronglyMeasurable
  have hG_dom : ∀ {ε}, 0 < ε → ∀ᵐ v ∂(volume.restrict (Ioi 0)), ‖G ε v‖ ≤ B v := fun {ε} hε ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    dsimp [G]; by_cases hvm : v ∈ Ioo 0 (2 / ε)
    · rw [indicator_of_mem hvm]
      have ht0 : 0 < ε * v / 2 := div_pos (mul_pos hε hvm.1) two_pos
      have ht1 : ε * v / 2 < 1 := (div_lt_one two_pos).mpr ((lt_div_iff₀' hε).mp hvm.2)
      have ha_le : Real.arcsin (ε * v / 2) / (ε * v / 2) ≤ Real.pi / 2 := by
        have h2 := le_pi_mul_sin_half (mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr ht0.le))
          (by linarith [Real.arcsin_le_pi_div_two (ε * v / 2)])
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) ht1.le] at h2
        exact (div_le_iff₀ ht0).mpr (by linarith)
      have hsq := Real.sqrt_nonneg (1 - (ε * v / 2) ^ 2)
      have hbk := rpow_besselK_nonneg ((n : ℝ) / 2 - 1) ((n : ℝ) / 2 + 1) v
      dsimp [G0]; rw [abs_of_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (Real.arcsin_nonneg.mpr ht0.le) ht0.le) (pow_nonneg hsq _)) hbk)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul ha_le (pow_le_one₀ hsq
        (Real.sqrt_le_one.mpr (by nlinarith))) (pow_nonneg hsq _)
        (by positivity)).trans_eq (mul_one _)) hbk
    · rw [indicator_of_notMem hvm, abs_zero]
      exact mul_nonneg (by positivity) (rpow_besselK_nonneg _ _ v)
  have hMP_eq : ∀ {ε}, 0 < ε → M_P ε = TauCeti.roundSphereVolume (n - 1) *
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ∫ v in Ioi (0 : ℝ), G ε v := fun {ε} hε ↦ by
    have hrw : ∀ r ∈ Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * ((r / ε) *
        besselRadialProfile n ε r) = (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        ((Real.cos (r / 2) / ε) * G ε (2 * Real.sin (r / 2) / ε)) := fun r hr ↦ by
      obtain ⟨hs_pos, hs_lt⟩ := sin_half_pos_lt_one hr; let v : ℝ := 2 * Real.sin (r / 2) / ε
      have hv : v ∈ Ioo 0 (2 / ε) :=
        ⟨div_pos (mul_pos two_pos hs_pos) hε, div_lt_div_of_pos_right (by linarith) hε⟩
      rw [besselRadialProfile_of_mem n ε ⟨hr.1, hr.2.le⟩]
      change _ = (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ((Real.cos (r / 2) / ε) * G ε v)
      dsimp [G, G0]; rw [indicator_of_mem hv,
        show ε * v / 2 = Real.sin (r / 2) by dsimp [v]; field_simp [hε.ne'],
        Real.arcsin_sin (by linarith [hr.1, Real.pi_pos]) (by linarith [hr.2]), ← Real.cos_sq',
        Real.sqrt_sq (cos_half_nonneg hr),
        show (r / 2) / Real.sin (r / 2) = (r / ε) / v by dsimp [v]; field_simp [hε.ne', hs_pos.ne'],
        show v ^ ((n : ℝ) / 2 + 1) = v * v ^ ((n : ℝ) / 2) by
          rw [add_comm, Real.rpow_add hv.1, Real.rpow_one],
        show 2 * Real.sin (r / 2) / ε = v from rfl, sin_eq_mul_cos_half r,
        show 2 * Real.sin (r / 2) = ε * v from (mul_div_cancel₀ _ hε.ne').symm, mul_pow, mul_pow]
      have hpv : v ^ (n - 1) * v ^ (1 - (n : ℝ) / 2) = v ^ ((n : ℝ) / 2) := by
        rw [rpow_nat_sub_one (by omega), ← Real.rpow_add hv.1]; congr 1; ring
      have hcp : Real.cos (r / 2) ^ (n - 1) = Real.cos (r / 2) * Real.cos (r / 2) ^ (n - 2) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      calc _ = (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.cos (r / 2) ^ (n - 1) *
            (ε ^ (n - 1) * ε ^ (-(n : ℝ))) * (r / ε) * (v ^ (n - 1) * v ^ (1 - (n : ℝ) / 2)) *
            Real.besselK ((n : ℝ) / 2 - 1) v := by ring
        _ = _ := by rw [rpow_sub_one_mul_neg hε (by omega), hpv, hcp]; field_simp [hε.ne', hv.1.ne']
    obtain ⟨-, hpull⟩ := pull_half_sin hε (hB_int.mono' (hG_meas _) (hG_dom hε))
    dsimp [M_P]; simp_rw [chordalBesselParametrix_def]
    rw [TauCeti.integral_comp_sphereDist_riemannianVolume (by omega : 1 ≤ n) y
      (fun r ↦ (r / ε) * besselRadialProfile n ε r)]
    simp_rw [smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hrw, integral_const_mul, hpull,
      show ∫ v in Ioo (0 : ℝ) (2 / ε), G ε v = ∫ v in Ioi (0 : ℝ), G ε v by
        rw [show ∫ v in Ioi (0 : ℝ), G ε v = ∫ v in Ioi 0 ∩ Ioo 0 (2 / ε), G0 ε v from
            setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ hv ↦ indicator_of_mem hv _]
    ring
  have hG_lim : Tendsto (fun ε : ℝ ↦ ∫ v in Ioi (0 : ℝ), G ε v) (𝓝[>] 0)
      (𝓝 (∫ v in Ioi (0 : ℝ), v ^ ((n : ℝ) / 2 + 1) * Real.besselK ((n : ℝ) / 2 - 1) v)) := by
    refine tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hG_meas)
      (eventually_nhdsWithin_of_forall fun _ hε ↦ hG_dom hε) hB_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v ∈ Ioo 0 (2 / ε) := Filter.mem_of_superset
      (Ioo_mem_nhdsGT (div_pos two_pos hv))
      fun _ hε ↦ ⟨hv, (lt_div_iff₀ hε.1).mpr ((lt_div_iff₀' hv).mp hε.2)⟩
    have ht : Tendsto (fun ε : ℝ ↦ ε * v / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mem_Ioi.mpr (by positivity)⟩
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ ε * v / 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hsq : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 - (ε * v / 2) ^ 2) ^ (n - 2)) (𝓝[>] 0) (𝓝 1) :=
      by simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        Real.sqrt (1 - (ε * v / 2) ^ 2) ^ (n - 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact (by simpa only [Function.comp_def, one_mul] using
        (((tendsto_arcsin_div_nhdsGT_zero.comp ht).mul hsq).mul tendsto_const_nhds) :
      Tendsto (fun ε ↦ G0 ε v) (𝓝[>] 0)
        (𝓝 (v ^ ((n : ℝ) / 2 + 1) * Real.besselK ((n : ℝ) / 2 - 1) v))).congr'
      (hev.mono fun _ hε ↦ (indicator_of_mem hε _).symm)
  have hmel : ∫ v in Ioi (0 : ℝ), v ^ ((n : ℝ) / 2 + 1) * Real.besselK ((n : ℝ) / 2 - 1) v =
      (2 : ℝ) ^ ((n : ℝ) / 2) * ((1 / 2 : ℝ) * Real.sqrt Real.pi) *
        Real.Gamma (((n : ℝ) + 1) / 2) := by
    have hm := Real.integral_rpow_mul_besselK (ν := (n : ℝ) / 2 - 1) (s := (n : ℝ) / 2 + 2) (by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [show ((n : ℝ) / 2 + 2) - 1 = (n : ℝ) / 2 + 1 by ring,
      show ((n : ℝ) / 2 + 2) - 2 = (n : ℝ) / 2 by ring,
      show (((n : ℝ) / 2 + 2) - ((n : ℝ) / 2 - 1)) / 2 = (1 / 2 : ℝ) + 1 by ring,
      show (((n : ℝ) / 2 + 2) + ((n : ℝ) / 2 - 1)) / 2 = ((n : ℝ) + 1) / 2 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at hm
  have hprod : RiemannianBV.sphereVolumeRatio n * (TauCeti.roundSphereVolume (n - 1) *
      (2 * Real.pi) ^ (-((n : ℝ) / 2))) * ((2 : ℝ) ^ ((n : ℝ) / 2) *
        ((1 / 2 : ℝ) * Real.sqrt Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) = 1 := by
    rw [RiemannianBV.sphereVolumeRatio_eq_gamma hn,
      roundSphereVolume_mul_two_pi_neg_half (by omega), Real.rpow_neg zero_le_two]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.rpow_pos_of_pos two_pos ((n : ℝ) / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < ((n : ℝ) + 1) / 2)).ne']
  have hMP_lim : Tendsto (fun ε ↦ RiemannianBV.sphereVolumeRatio n * M_P ε) (𝓝[>] 0) (𝓝 1) := by
    have hlim' := hG_lim.const_mul (RiemannianBV.sphereVolumeRatio n *
      (TauCeti.roundSphereVolume (n - 1) * (2 * Real.pi) ^ (-((n : ℝ) / 2))))
    rw [hmel, hprod] at hlim'
    exact hlim'.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦ by
      dsimp only; rw [hMP_eq hε]; ring)
  have htot := (hdiff.const_mul (RiemannianBV.sphereVolumeRatio n)).add hMP_lim
  rw [mul_zero, zero_add] at htot; exact htot.congr fun _ ↦ by dsimp [M_K, M_P]; ring

section RadialAsymptotic

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Scaled radial asymptotic limit for `O(r)` profiles:** for `2 ≤ n`, if `g` is measurable on
`(0, π)` with `|g r| ≤ L r` on `(0, π)` for some `L : ℝ` and `g r / r → D` as `r → 0⁺`, then
`(σ_{n - 1} / ε) ∫₀^π k_ε(r) (sin r)^{n - 1} g(r) dr → D / k_n` as `ε → 0⁺`. -/
theorem tendsto_scaled_radial_integral_helmholtzKernel
    {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo 0 Real.pi)))
    (hg_bound : ∃ L : ℝ, ∀ r ∈ Set.Ioo 0 Real.pi, |g r| ≤ L * r) {D : ℝ}
    (hg_lim : Tendsto (fun r : ℝ ↦ g r / r) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun ε : ℝ ↦ (TauCeti.roundSphereVolume (n - 1) / ε) *
        ∫ r in Set.Ioo 0 Real.pi, helmholtzRadialProfile n ε r * Real.sin r ^ (n - 1) * g r)
      (𝓝[>] 0) (𝓝 (D / RiemannianBV.sphereVolumeRatio n)) := by
  obtain ⟨L, hL⟩ := hg_bound
  let σ : ℝ := TauCeti.roundSphereVolume (n - 1)
  let y₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let w : ℝ → ℝ → ℝ := fun ε r ↦ helmholtzRadialProfile n ε r * Real.sin r ^ (n - 1)
  let M : ℕ → ℝ → ℝ := fun p ε ↦ σ *
    ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * ((r / ε) ^ p * helmholtzRadialProfile n ε r)
  have hM_eq : ∀ (p : ℝ → ℝ) (ε : ℝ), σ *
      ∫ r in Ioo (0 : ℝ) Real.pi, Real.sin r ^ (n - 1) * (p r * helmholtzRadialProfile n ε r) =
      ∫ x, p (TauCeti.sphereDist x y₀) * helmholtzKernel n ε x y₀
        ∂TauCeti.riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    fun p ε ↦ by
      dsimp only [σ]
      simp_rw [helmholtzKernel_def, TauCeti.integral_comp_sphereDist_riemannianVolume
        (by omega : 1 ≤ n) y₀ (fun r ↦ p r * helmholtzRadialProfile n ε r), smul_eq_mul]
  have hM₁_lim : Tendsto (M 1) (𝓝[>] 0) (𝓝 (1 / RiemannianBV.sphereVolumeRatio n)) := by
    have hk := (tendsto_sphereVolumeRatio_mul_firstMoment_helmholtzKernel hn y₀).const_mul
      (RiemannianBV.sphereVolumeRatio n)⁻¹
    rw [mul_one, ← one_div] at hk
    exact hk.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ by
      dsimp [M]; simp_rw [pow_one]; rw [← hM_eq (· / ε) ε, one_div, ← mul_assoc,
        inv_mul_cancel₀ (RiemannianBV.sphereVolumeRatio_pos hn).ne', one_mul])
  have hint_w : ∀ {ε} {f : ℝ → ℝ} (c : ℝ), 0 < ε →
      AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi)) →
      (∀ r ∈ Ioo 0 Real.pi, |f r| ≤ c) → IntegrableOn (fun r ↦ w ε r * f r) (Ioo 0 Real.pi) :=
    fun c hε hf hc ↦ ((integrableOn_sin_pow_mul_helmholtzRadialProfile hn hε).bdd_mul (c := c) hf
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        rw [Real.norm_eq_abs]; exact hc r hr)).congr (.of_forall fun _ ↦ by dsimp only [w]; ring)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  let B₁ : ℝ := 1 + (n : ℝ) * Real.pi ^ 2 / 2; let B₂ : ℝ := (n : ℝ) * Real.pi ^ 2 / 2
  let θ : ℝ := η / (3 * B₁); have hB₁_pos : 0 < B₁ := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀_loc⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_lim θ (by positivity)
  let δ : ℝ := min (δ₀ / 2) Real.pi; have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) Real.pi_pos
  obtain ⟨γ₁, hγ₁, hγ₁_loc⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hM₁_lim.const_mul D) (η / 3) (by positivity)
  let A : ℝ := (|L| + |D|) / δ * B₂ + 1; have hA_pos : 0 < A := by positivity
  refine ⟨min γ₁ (η / (3 * A)), lt_min hγ₁ (by positivity), fun {ε} (hε0 : 0 < ε) hε ↦ ?_⟩
  have hε_lt : ε < min γ₁ (η / (3 * A)) := by rwa [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε
  have hD_err : |D * M 1 ε - D / RiemannianBV.sphereVolumeRatio n| < η / 3 := by
    simpa only [Real.dist_eq, mul_one_div] using hγ₁_loc hε0
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_lt.trans_le (min_le_left _ _))
  have hε_err : ε * ((|L| + |D|) / δ * B₂) < η / 3 := by
    have h3A_pos : 0 < 3 * A := by positivity
    have hε_bound : ε * (3 * A) < η := (lt_div_iff₀ h3A_pos).mp (hε_lt.trans_le (min_le_right _ _))
    calc ε * ((|L| + |D|) / δ * B₂)
        ≤ ε * A := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) hε0.le
      _ < η / 3 := by linarith
  have hpt : ∀ r ∈ Ioo (0 : ℝ) Real.pi, |g r - D * r| ≤ θ * r + ((|L| + |D|) / δ) * r ^ 2 :=
    fun r hr ↦ by
      by_cases hrd : r < δ
      · have hloc := hδ₀_loc hr.1 (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
          exact hrd.trans ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))
        rw [Real.dist_eq, show g r / r - D = (g r - D * r) / r by field_simp [hr.1.ne'],
          abs_div, abs_of_pos hr.1, div_lt_iff₀ hr.1] at hloc
        exact hloc.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg r)))
      · have hsub : |g r - D * r| ≤ (|L| + |D|) * r := (abs_sub _ _).trans (by
          rw [abs_mul, abs_of_pos hr.1]
          linarith [hL r hr, mul_le_mul_of_nonneg_right (le_abs_self L) hr.1.le])
        have hr_sq : r ≤ r ^ 2 / δ := by rw [le_div_iff₀ hδ_pos]; nlinarith [hr.1, not_lt.mp hrd]
        exact (hsub.trans ((mul_le_mul_of_nonneg_left hr_sq (by positivity)).trans_eq
          (by ring))).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hr.1.le))
  have hint_g := hint_w (|L| * Real.pi) hε0 hg_meas fun r hr ↦ (hL r hr).trans
    (mul_le_mul (le_abs_self L) hr.2.le hr.1.le (abs_nonneg L))
  have hint_pow : ∀ p : ℕ, IntegrableOn (fun r ↦ w ε r * r ^ p) (Ioo 0 Real.pi) := fun p ↦
    hint_w (Real.pi ^ p) hε0 (by fun_prop : Continuous fun r : ℝ ↦ r ^ p).aestronglyMeasurable
      fun r hr ↦ by
        rw [abs_of_nonneg (pow_nonneg hr.1.le _)]; exact pow_le_pow_left₀ hr.1.le hr.2.le p
  have hint_r := hint_pow 1; simp only [pow_one] at hint_r
  have hint_r2 := hint_pow 2
  have hint_Dr : IntegrableOn (fun r ↦ w ε r * (D * r)) (Ioo 0 Real.pi) :=
    (hint_r.const_mul D).congr (.of_forall fun _ ↦ by dsimp only; ring)
  have hM₁_le : M 1 ε ≤ B₁ := by
    dsimp [M]; simp_rw [pow_one]; rw [hM_eq (· / _) _]
    exact integral_sphereDist_div_mul_helmholtzKernel_le hn hε0 y₀
  have hM₂_le : M 2 ε ≤ B₂ := by
    dsimp [M]; simp_rw [div_pow]; rw [hM_eq (fun r ↦ r ^ 2 / _ ^ 2) _]
    exact integral_sphereDist_sq_div_sq_mul_helmholtzKernel_le hn hε0 y₀
  have hM1_rw : (σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * r = M 1 ε := by
    dsimp [M]; simp_rw [pow_one]; rw [div_eq_mul_inv, mul_assoc, ← integral_const_mul]
    exact congrArg (σ * ·) (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [w]; ring)
  have hM2_rw : (σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * r ^ 2 = ε * M 2 ε := by
    dsimp [M]; rw [div_eq_mul_inv, mul_assoc, mul_left_comm ε σ]; congr 1
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      dsimp [w]; rw [div_pow]; field_simp [hε0.ne']
  have hw_nn : ∀ r ∈ Ioo (0 : ℝ) Real.pi, 0 ≤ w ε r := fun r hr ↦ mul_nonneg
    (helmholtzRadialProfile_nonneg hn hε0 r)
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2.le) _)
  have hκ_nn : 0 ≤ σ / ε := div_nonneg (TauCeti.roundSphereVolume_pos (n - 1)).le hε0.le
  have hsub_eq : ((σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * g r) - D * M 1 ε =
      (σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * (g r - D * r) := by
    have hDr_int : D * M 1 ε = (σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * (D * r) := by
      rw [← hM1_rw, mul_left_comm D (σ / ε), ← integral_const_mul]
      exact congrArg ((σ / ε) * ·) (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring)
    rw [hDr_int, ← mul_sub, ← integral_sub hint_g hint_Dr]
    exact congrArg ((σ / ε) * ·) (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring)
  have hbd_int := (hint_r.const_mul θ).add (hint_r2.const_mul ((|L| + |D|) / δ))
  have hint_sub : IntegrableOn (fun r ↦ w ε r * (g r - D * r)) (Ioo 0 Real.pi) :=
    (hint_g.sub hint_Dr).congr (.of_forall fun _ ↦ (mul_sub _ _ _).symm)
  have hmono := setIntegral_mono_on hint_sub.norm hbd_int measurableSet_Ioo fun r hr ↦ by
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn r hr)]
    exact (mul_le_mul_of_nonneg_left (hpt r hr) (hw_nn r hr)).trans_eq (by ring)
  have hbd_eq : (σ / ε) * ∫ r in Ioo 0 Real.pi,
      ((fun r ↦ θ * (w ε r * r)) + fun r ↦ ((|L| + |D|) / δ) * (w ε r * r ^ 2)) r =
      θ * M 1 ε + ε * ((|L| + |D|) / δ * M 2 ε) := by
    dsimp only [Pi.add_apply]
    rw [integral_add (hint_r.const_mul θ) (hint_r2.const_mul ((|L| + |D|) / δ)),
      integral_const_mul, integral_const_mul, mul_add, mul_left_comm (σ / ε) θ, hM1_rw,
      mul_left_comm (σ / ε) ((|L| + |D|) / δ), hM2_rw]; ring
  have hmain_err : |((σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * g r) - D * M 1 ε| ≤
      θ * B₁ + ε * ((|L| + |D|) / δ * B₂) := by
    rw [hsub_eq, abs_mul, abs_of_nonneg hκ_nn, ← Real.norm_eq_abs]
    refine ((mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hmono)
      hκ_nn).trans_eq hbd_eq).trans (add_le_add (mul_le_mul_of_nonneg_left hM₁_le (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM₂_le (by positivity)) hε0.le))
  have hθB₁ : θ * B₁ = η / 3 := by dsimp [θ]; field_simp [hB₁_pos.ne']
  rw [Real.dist_eq]
  calc |((TauCeti.roundSphereVolume (n - 1) / ε) *
            ∫ r in Ioo 0 Real.pi, helmholtzRadialProfile n ε r * Real.sin r ^ (n - 1) * g r) -
          D / RiemannianBV.sphereVolumeRatio n|
      ≤ |((σ / ε) * ∫ r in Ioo 0 Real.pi, w ε r * g r) - D * M 1 ε| +
          |D * M 1 ε - D / RiemannianBV.sphereVolumeRatio n| := abs_sub_le _ _ _
    _ < (θ * B₁ + η / 3) + η / 3 :=
        add_lt_add_of_le_of_lt (hmain_err.trans_lt
          (add_lt_add_of_le_of_lt le_rfl hε_err)).le hD_err
    _ = η := by rw [hθB₁]; ring

end RadialAsymptotic

end FirstMomentLimit

/-! ### Section 2: Concrete `S²` Witness -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Concrete `S²` scaled first-moment limit (`n = 2`):** at `e₀ = (1, 0, 0) ∈ S²`,
`lim_{ε → 0⁺} ∫_{S²} (d(x, e₀) / ε) K_ε(x, e₀) dV(x) = π / 2`. -/
theorem firstMoment_helmholtzKernel_sphereTwo_tendsto :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    Tendsto (fun ε : ℝ ↦
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (TauCeti.sphereDist x e₀ / ε) * helmholtzKernel 2 ε x e₀
          ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  intro e₀
  have hlim := (tendsto_sphereVolumeRatio_mul_firstMoment_helmholtzKernel
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by norm_num) e₀).const_mul (Real.pi / 2)
  rw [RiemannianBV.sphereVolumeRatio_two, mul_one] at hlim
  exact hlim.congr fun ε ↦ by have := Real.pi_pos.ne'; field_simp

end Witnesses

end SphereHelmholtz
end
