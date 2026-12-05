module

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.VectorHarmonics

/-!
# Vector Multipole Waves, Spherical Multipole Curl, Shell Energy, and Plane-Wave Coefficients

This module develops vector electromagnetic multipole waves $M_{n,\zeta}^m$, $N_{n,\zeta}^m$,
$\nabla \times M_{n,\zeta}^m$, and $\nabla \times N_{n,\zeta}^m$ built on
`Complex.sphericalBesselJ`, `Complex.sphericalHankel1`, `Complex.riccatiBesselJ`,
`Complex.riccatiHankel1`, and the vector spherical harmonics $(U_n^m, V_n^m, Y_n^m \hat{x})$ from
`VectorHarmonics.lean`.

## Main declarations

* Vector multipole waves and modal basis expansion: `Electromagnetism.multipoleM`,
  `Electromagnetism.multipoleN`, `Electromagnetism.curlMultipoleM`,
  `Electromagnetism.curlMultipoleN`, `Electromagnetism.multipoleElectricMode`,
  `Electromagnetism.multipoleMagneticMode`, `Electromagnetism.multipoleModeCoeffU`,
  `Electromagnetism.multipoleModeCoeffV`, `Electromagnetism.multipoleModeCoeffR`,
  `Electromagnetism.multipoleElectricMode_eq_basis`.
* Spherical multipole curl operator and exact time-harmonic Maxwell equations:
  `Electromagnetism.sphericalMultipoleCurl`, `Electromagnetism.sphericalMultipoleCurlCombo`,
  `Electromagnetism.sphericalMultipoleCurl_radialField`,
  `Electromagnetism.sphericalMultipoleCurl_multipoleM`,
  `Electromagnetism.sphericalMultipoleCurl_curlMultipoleM`,
  `Electromagnetism.sphericalMultipoleCurl_multipoleN`,
  `Electromagnetism.sphericalMultipoleCurl_curlMultipoleN`,
  `Electromagnetism.multipole_maxwell_curl_electric`,
  `Electromagnetism.multipole_maxwell_curl_magnetic`.
* Tangential boundary traces on concentric spheres:
  `Electromagnetism.tangentialTrace_multipoleM`,
  `Electromagnetism.tangentialTrace_curlMultipoleM`,
  `Electromagnetism.tangentialTrace_multipoleN`,
  `Electromagnetism.tangentialTrace_curlMultipoleN`,
  `Electromagnetism.tangentialTrace_multipoleElectricMode`,
  `Electromagnetism.tangentialTrace_multipoleMagneticMode`.
* Radial shell $L^2$ energy: `Electromagnetism.continuousOn_sphericalHankel1_scale`,
  `Electromagnetism.continuousOn_riccatiHankel1_scale`,
  `Electromagnetism.radialShellAngularEnergy`, `Electromagnetism.radialShellModeIntegrand`,
  `Electromagnetism.radialShellModeEnergy_eq`,
  `Electromagnetism.intervalIntegrable_radialShellModeIntegrand`,
  `Electromagnetism.radialShellModeL2NormSq`, `Electromagnetism.radialShellModeL2NormSq_split`.
* Plane-wave multipole boundary and free-space coefficients:
  `Electromagnetism.planeWaveBdryCoeff1`, `Electromagnetism.planeWaveBdryCoeff2`,
  `Electromagnetism.planeWaveBdryCoeff1_eq`, `Electromagnetism.planeWaveBdryCoeff2_eq`,
  `Electromagnetism.planeWaveFreeCoeffA`, `Electromagnetism.planeWaveFreeCoeffB`,
  `Electromagnetism.planeWaveFreeCoeffA_eq`, `Electromagnetism.planeWaveFreeCoeffB_eq`,
  `Electromagnetism.norm_planeWaveFreeCoeffA_eq`,
  `Electromagnetism.norm_planeWaveFreeCoeffB_eq`,
  `Electromagnetism.norm_planeWaveFreeCoeffA_le`,
  `Electromagnetism.norm_planeWaveFreeCoeffB_le`.
-/

@[expose] public section

namespace Electromagnetism

open Filter Matrix MeasureTheory
open scoped Topology

/-! ### Vector Multipole Waves and Modal Basis Expansion -/

section MultipoleWaves

/-- Entire magnetic vector multipole wave
$M_{n,\zeta}^m(x) = -\sqrt{n(n+1)}\, j_n(\zeta \|x\|_2)\, V_n^m(\hat{x})$. -/
noncomputable def multipoleM (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) : Vec3C :=
  (-(degreeFactor M.degree : ℂ) * Complex.sphericalBesselJ M.degree (ζ * (euclidNormR x : ℂ))) •
    vectorHarmonicV M x

lemma multipoleM_def (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) :
    multipoleM M ζ x =
      (-(degreeFactor M.degree : ℂ) *
        Complex.sphericalBesselJ M.degree (ζ * (euclidNormR x : ℂ))) •
        vectorHarmonicV M x := rfl

@[simp] lemma multipoleM_zero (M : AngularHarmonic) (ζ : ℂ) : multipoleM M ζ 0 = 0 := by
  simp [multipoleM]

/-- Radiating magnetic vector multipole wave
$N_{n,\zeta}^m(x) = -\sqrt{n(n+1)}\, h_n^{(1)}(\zeta \|x\|_2)\, V_n^m(\hat{x})$. -/
noncomputable def multipoleN (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) : Vec3C :=
  (-(degreeFactor M.degree : ℂ) * Complex.sphericalHankel1 M.degree (ζ * (euclidNormR x : ℂ))) •
    vectorHarmonicV M x

lemma multipoleN_def (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) :
    multipoleN M ζ x =
      (-(degreeFactor M.degree : ℂ) *
        Complex.sphericalHankel1 M.degree (ζ * (euclidNormR x : ℂ))) •
        vectorHarmonicV M x := rfl

@[simp] lemma multipoleN_zero (M : AngularHarmonic) (ζ : ℂ) : multipoleN M ζ 0 = 0 := by
  simp [multipoleN]

/-- Curl of the entire vector multipole wave:
$\nabla \times M_{n,\zeta}^m(x) = \frac{\sqrt{n(n+1)}}{\|x\|_2} \mathcal{J}_n(\zeta \|x\|_2)
U_n^m(\hat{x}) + \frac{n(n+1)}{\|x\|_2} j_n(\zeta \|x\|_2) Y_n^m(\hat{x}) \hat{x}$. -/
noncomputable def curlMultipoleM (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) : Vec3C :=
  (((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) *
      Complex.riccatiBesselJ M.degree (ζ * (euclidNormR x : ℂ))) • vectorHarmonicU M x +
    (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (euclidNormR x : ℂ)) *
      Complex.sphericalBesselJ M.degree (ζ * (euclidNormR x : ℂ))) • radialHarmonicVec M x

lemma curlMultipoleM_def (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) :
    curlMultipoleM M ζ x =
      (((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) *
          Complex.riccatiBesselJ M.degree (ζ * (euclidNormR x : ℂ))) • vectorHarmonicU M x +
        (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (euclidNormR x : ℂ)) *
          Complex.sphericalBesselJ M.degree (ζ * (euclidNormR x : ℂ))) • radialHarmonicVec M x :=
  rfl

/-- Curl of the radiating vector multipole wave:
$\nabla \times N_{n,\zeta}^m(x) = \frac{\sqrt{n(n+1)}}{\|x\|_2} \mathcal{H}_n(\zeta \|x\|_2)
U_n^m(\hat{x}) + \frac{n(n+1)}{\|x\|_2} h_n^{(1)}(\zeta \|x\|_2) Y_n^m(\hat{x}) \hat{x}$. -/
noncomputable def curlMultipoleN (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) : Vec3C :=
  (((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) *
      Complex.riccatiHankel1 M.degree (ζ * (euclidNormR x : ℂ))) • vectorHarmonicU M x +
    (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (euclidNormR x : ℂ)) *
      Complex.sphericalHankel1 M.degree (ζ * (euclidNormR x : ℂ))) • radialHarmonicVec M x

lemma curlMultipoleN_def (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) :
    curlMultipoleN M ζ x =
      (((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) *
          Complex.riccatiHankel1 M.degree (ζ * (euclidNormR x : ℂ))) • vectorHarmonicU M x +
        (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (euclidNormR x : ℂ)) *
          Complex.sphericalHankel1 M.degree (ζ * (euclidNormR x : ℂ))) • radialHarmonicVec M x :=
  rfl

/-- Single-mode electric multipole combination
$E = \gamma M_{n,\zeta}^m + \eta \nabla \times M_{n,\zeta}^m +
c N_{n,\zeta}^m + d \nabla \times N_{n,\zeta}^m$. -/
noncomputable def multipoleElectricMode (M : AngularHarmonic) (ζ γ η c d : ℂ) (x : Vec3R) :
    Vec3C :=
  γ • multipoleM M ζ x + η • curlMultipoleM M ζ x +
    c • multipoleN M ζ x + d • curlMultipoleN M ζ x

lemma multipoleElectricMode_def (M : AngularHarmonic) (ζ γ η c d : ℂ) (x : Vec3R) :
    multipoleElectricMode M ζ γ η c d x =
      γ • multipoleM M ζ x + η • curlMultipoleM M ζ x +
        c • multipoleN M ζ x + d • curlMultipoleN M ζ x := rfl

@[simp] lemma multipoleElectricMode_zero_coeffs (M : AngularHarmonic) (ζ : ℂ) (x : Vec3R) :
    multipoleElectricMode M ζ 0 0 0 0 x = 0 := by simp [multipoleElectricMode]

/-- Companion single-mode magnetic multipole combination
$H = (i \omega \mu_0)^{-1} (\zeta^2 \eta M_{n,\zeta}^m + \gamma \nabla \times M_{n,\zeta}^m +
\zeta^2 d N_{n,\zeta}^m + c \nabla \times N_{n,\zeta}^m)$. -/
noncomputable def multipoleMagneticMode (M : AngularHarmonic) (μ₀ ω ζ γ η c d : ℂ) (x : Vec3R) :
    Vec3C :=
  (Complex.I * ω * μ₀)⁻¹ •
    ((ζ ^ 2 * η) • multipoleM M ζ x + γ • curlMultipoleM M ζ x +
      (ζ ^ 2 * d) • multipoleN M ζ x + c • curlMultipoleN M ζ x)

lemma multipoleMagneticMode_def (M : AngularHarmonic) (μ₀ ω ζ γ η c d : ℂ) (x : Vec3R) :
    multipoleMagneticMode M μ₀ ω ζ γ η c d x =
      (Complex.I * ω * μ₀)⁻¹ •
        ((ζ ^ 2 * η) • multipoleM M ζ x + γ • curlMultipoleM M ζ x +
          (ζ ^ 2 * d) • multipoleN M ζ x + c • curlMultipoleN M ζ x) := rfl

@[simp] lemma multipoleMagneticMode_zero_coeffs (M : AngularHarmonic) (μ₀ ω ζ : ℂ) (x : Vec3R) :
    multipoleMagneticMode M μ₀ ω ζ 0 0 0 0 x = 0 := by simp [multipoleMagneticMode]

/-- Radial coefficient along $U_n^m(\hat{x})$ in a four-term multipole electric mode:
$f_U(r) = \frac{\sqrt{n(n+1)}}{r} (\eta \mathcal{J}_n(\zeta r) + d \mathcal{H}_n(\zeta r))$. -/
noncomputable def multipoleModeCoeffU (n : ℕ) (ζ η d : ℂ) (r : ℝ) : ℂ :=
  ((degreeFactor n : ℂ) / (r : ℂ)) *
    (η * Complex.riccatiBesselJ n (ζ * (r : ℂ)) + d * Complex.riccatiHankel1 n (ζ * (r : ℂ)))

lemma multipoleModeCoeffU_def (n : ℕ) (ζ η d : ℂ) (r : ℝ) :
    multipoleModeCoeffU n ζ η d r =
      ((degreeFactor n : ℂ) / (r : ℂ)) *
        (η * Complex.riccatiBesselJ n (ζ * (r : ℂ)) +
          d * Complex.riccatiHankel1 n (ζ * (r : ℂ))) := rfl

@[simp] lemma multipoleModeCoeffU_zero_coeffs (n : ℕ) (ζ : ℂ) (r : ℝ) :
    multipoleModeCoeffU n ζ 0 0 r = 0 := by simp [multipoleModeCoeffU]

/-- Radial coefficient along $V_n^m(\hat{x})$ in a four-term multipole electric mode:
$f_V(r) = -\sqrt{n(n+1)} (\gamma j_n(\zeta r) + c h_n^{(1)}(\zeta r))$. -/
noncomputable def multipoleModeCoeffV (n : ℕ) (ζ γ c : ℂ) (r : ℝ) : ℂ :=
  -(degreeFactor n : ℂ) *
    (γ * Complex.sphericalBesselJ n (ζ * (r : ℂ)) + c * Complex.sphericalHankel1 n (ζ * (r : ℂ)))

lemma multipoleModeCoeffV_def (n : ℕ) (ζ γ c : ℂ) (r : ℝ) :
    multipoleModeCoeffV n ζ γ c r =
      -(degreeFactor n : ℂ) *
        (γ * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
          c * Complex.sphericalHankel1 n (ζ * (r : ℂ))) := rfl

@[simp] lemma multipoleModeCoeffV_zero_coeffs (n : ℕ) (ζ : ℂ) (r : ℝ) :
    multipoleModeCoeffV n ζ 0 0 r = 0 := by simp [multipoleModeCoeffV]

/-- Radial coefficient along $Y_n^m(\hat{x}) \hat{x}$ in a four-term multipole electric mode:
$f_R(r) = \frac{n(n+1)}{r} (\eta j_n(\zeta r) + d h_n^{(1)}(\zeta r))$. -/
noncomputable def multipoleModeCoeffR (n : ℕ) (ζ η d : ℂ) (r : ℝ) : ℂ :=
  ((n : ℂ) * ((n : ℂ) + 1) / (r : ℂ)) *
    (η * Complex.sphericalBesselJ n (ζ * (r : ℂ)) + d * Complex.sphericalHankel1 n (ζ * (r : ℂ)))

lemma multipoleModeCoeffR_def (n : ℕ) (ζ η d : ℂ) (r : ℝ) :
    multipoleModeCoeffR n ζ η d r =
      ((n : ℂ) * ((n : ℂ) + 1) / (r : ℂ)) *
        (η * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
          d * Complex.sphericalHankel1 n (ζ * (r : ℂ))) := rfl

@[simp] lemma multipoleModeCoeffR_zero_coeffs (n : ℕ) (ζ : ℂ) (r : ℝ) :
    multipoleModeCoeffR n ζ 0 0 r = 0 := by simp [multipoleModeCoeffR]

/-- Decomposition of `multipoleElectricMode` into the $(U_n^m, V_n^m, Y_n^m \hat{x})$ frame. -/
theorem multipoleElectricMode_eq_basis (M : AngularHarmonic) (ζ γ η c d : ℂ) (x : Vec3R) :
    multipoleElectricMode M ζ γ η c d x =
      multipoleModeCoeffU M.degree ζ η d (euclidNormR x) • vectorHarmonicU M x +
        multipoleModeCoeffV M.degree ζ γ c (euclidNormR x) • vectorHarmonicV M x +
        multipoleModeCoeffR M.degree ζ η d (euclidNormR x) • radialHarmonicVec M x := by
  ext i
  simp only [multipoleElectricMode, multipoleM, multipoleN, curlMultipoleM, curlMultipoleN,
    multipoleModeCoeffU, multipoleModeCoeffV, multipoleModeCoeffR,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end MultipoleWaves

/-! ### Spherical Multipole Curl Operator and Time-Harmonic Maxwell Equations -/

section SphericalMultipoleCurl

/-- Spherical-harmonic multipole curl operator $\nabla_{\mathrm{sph}} \times F$ acting on a
single-mode vector field
$F(x) = f_U(\|x\|_2) U_n^m(\hat{x}) + f_V(\|x\|_2) V_n^m(\hat{x}) +
f_R(\|x\|_2) Y_n^m(\hat{x}) \hat{x}$ using the real derivative `deriv`. -/
noncomputable def sphericalMultipoleCurl (M : AngularHarmonic) (fU fV fR : ℝ → ℂ) (x : Vec3R) :
    Vec3C :=
  let r : ℝ := euclidNormR x
  let rC : ℂ := (r : ℂ)
  (-(rC⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ) * fV t) r)) • vectorHarmonicU M x +
    (rC⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ) * fU t) r -
      ((degreeFactor M.degree : ℂ) / rC) * fR r) • vectorHarmonicV M x +
    (-(((degreeFactor M.degree : ℂ) / rC) * fV r)) • radialHarmonicVec M x

lemma sphericalMultipoleCurl_def (M : AngularHarmonic) (fU fV fR : ℝ → ℂ) (x : Vec3R) :
    sphericalMultipoleCurl M fU fV fR x =
      (-(((euclidNormR x : ℂ))⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ) * fV t) (euclidNormR x))) •
          vectorHarmonicU M x +
        (((euclidNormR x : ℂ))⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ) * fU t) (euclidNormR x) -
          ((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) * fR (euclidNormR x)) •
          vectorHarmonicV M x +
        (-(((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) * fV (euclidNormR x))) •
          radialHarmonicVec M x := rfl

/-- Action of `sphericalMultipoleCurl` on a purely radial harmonic field
$g(\|x\|_2) Y_n^m(\hat{x}) \hat{x}$:
$\nabla_{\mathrm{sph}} \times (g(\|x\|_2) Y_n^m(\hat{x}) \hat{x}) =
-\frac{\sqrt{n(n+1)}}{\|x\|_2} g(\|x\|_2) V_n^m(\hat{x})$. -/
theorem sphericalMultipoleCurl_radialField (M : AngularHarmonic) (g : ℝ → ℂ) (x : Vec3R) :
    sphericalMultipoleCurl M 0 0 g x =
      (-(((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) * g (euclidNormR x))) •
        vectorHarmonicV M x := by
  have hzero : deriv (fun t : ℝ ↦ (t : ℂ) * (0 : ℝ → ℂ) t) (euclidNormR x) = 0 := by
    simp
  rw [sphericalMultipoleCurl_def, hzero]
  simp

/-- Action of `sphericalMultipoleCurl` on $x j_n(\zeta \|x\|_2) Y_n^m(\hat{x})$ recovers
$M_{n,\zeta}^m(x)$ away from the origin. -/
theorem sphericalMultipoleCurl_radialBessel (M : AngularHarmonic) (ζ : ℂ) {x : Vec3R}
    (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurl M 0 0
        (fun t ↦ (t : ℂ) * Complex.sphericalBesselJ M.degree (ζ * (t : ℂ))) x =
      multipoleM M ζ x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [sphericalMultipoleCurl_radialField, multipoleM]
  congr 1
  field_simp [hrC]

private lemma hasDerivAt_comp_scale_ofReal {f : ℂ → ℂ} {f' ζ : ℂ} {r : ℝ}
    (hf : HasDerivAt f f' (ζ * (r : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ f (ζ * (t : ℂ))) (ζ * f') r := by
  have hscale : HasDerivAt (fun t : ℝ ↦ ζ * (t : ℂ)) ζ r := by
    simpa only [Complex.ofReal_one, mul_one] using ((hasDerivAt_id' r).ofReal_comp).const_mul ζ
  exact ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hscale).congr_deriv (by
    simp [mul_comm])

private lemma hasDerivAt_ofReal_mul_comp_scale {f : ℂ → ℂ} {f' ζ : ℂ} {r : ℝ}
    (hf : HasDerivAt f f' (ζ * (r : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f (ζ * (t : ℂ)))
      (f (ζ * (r : ℂ)) + (ζ * (r : ℂ)) * f') r :=
  (((hasDerivAt_id' r).ofReal_comp).mul (hasDerivAt_comp_scale_ofReal hf)).congr_deriv (by
    simp [Complex.ofReal_one]; ring)

private lemma hasDerivAt_ofReal_mul_V_wave {f : ℂ → ℂ} {f' ζ : ℂ} {n : ℕ} {r : ℝ}
    (hf : HasDerivAt f f' (ζ * (r : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (-(degreeFactor n : ℂ) * f (ζ * (t : ℂ))))
      (-(degreeFactor n : ℂ) * (f (ζ * (r : ℂ)) + (ζ * (r : ℂ)) * f')) r := by
  have hfun : (fun t : ℝ ↦ (t : ℂ) * (-(degreeFactor n : ℂ) * f (ζ * (t : ℂ)))) =
      fun t : ℝ ↦ -(degreeFactor n : ℂ) * ((t : ℂ) * f (ζ * (t : ℂ))) := by
    ext t; ring
  rw [hfun]
  exact (hasDerivAt_ofReal_mul_comp_scale hf).const_mul (-(degreeFactor n : ℂ))

private lemma hasDerivAt_ofReal_mul_U_wave {g : ℂ → ℂ} {g' ζ : ℂ} {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (hg : HasDerivAt g g' (ζ * (r : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (((degreeFactor n : ℂ) / (t : ℂ)) * g (ζ * (t : ℂ))))
      ((degreeFactor n : ℂ) * (ζ * g')) r := by
  have hev : (fun t : ℝ ↦ (t : ℂ) * (((degreeFactor n : ℂ) / (t : ℂ)) * g (ζ * (t : ℂ)))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (degreeFactor n : ℂ) * g (ζ * (t : ℂ)) := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    field_simp [htC]
  exact ((hasDerivAt_comp_scale_ofReal hg).const_mul (degreeFactor n : ℂ)).congr_of_eventuallyEq hev

private lemma sphericalMultipoleCurl_V_aux (M : AngularHarmonic) {f g : ℂ → ℂ} {f' ζ : ℂ}
    {x : Vec3R} (hr : euclidNormR x ≠ 0)
    (hf : HasDerivAt f f' (ζ * (euclidNormR x : ℂ)))
    (hg : f (ζ * (euclidNormR x : ℂ)) + (ζ * (euclidNormR x : ℂ)) * f' =
      g (ζ * (euclidNormR x : ℂ))) :
    sphericalMultipoleCurl M 0 (fun t ↦ -(degreeFactor M.degree : ℂ) * f (ζ * (t : ℂ))) 0 x =
      (((degreeFactor M.degree : ℂ) / (euclidNormR x : ℂ)) * g (ζ * (euclidNormR x : ℂ))) •
        vectorHarmonicU M x +
      (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (euclidNormR x : ℂ)) *
        f (ζ * (euclidNormR x : ℂ))) • radialHarmonicVec M x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd := hasDerivAt_ofReal_mul_V_wave (n := M.degree) hf
  have hzero : deriv (fun t : ℝ ↦ (t : ℂ) * (0 : ℝ → ℂ) t) (euclidNormR x) = 0 := by simp
  rw [sphericalMultipoleCurl_def, hd.deriv, hg, hzero]
  simp only [Pi.zero_apply, mul_zero, sub_zero, zero_smul, add_zero]
  congr 1
  · congr 1; field_simp [hrC]
  · congr 1
    generalize f (ζ * (euclidNormR x : ℂ)) = fval
    have hsq := sq_degreeFactor_cast M.degree
    field_simp [hrC]
    linear_combination fval * hsq

private lemma sphericalMultipoleCurl_U_aux (M : AngularHarmonic) {f g : ℂ → ℂ} {ζ : ℂ} {x : Vec3R}
    (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0)
    (hg : HasDerivAt g
      (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (ζ * (euclidNormR x : ℂ)) -
        ζ * (euclidNormR x : ℂ)) * f (ζ * (euclidNormR x : ℂ))) (ζ * (euclidNormR x : ℂ))) :
    sphericalMultipoleCurl M
        (fun t ↦ ((degreeFactor M.degree : ℂ) / (t : ℂ)) * g (ζ * (t : ℂ))) 0
        (fun t ↦ ((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (t : ℂ)) * f (ζ * (t : ℂ))) x =
      (ζ ^ 2 * (-(degreeFactor M.degree : ℂ) * f (ζ * (euclidNormR x : ℂ)))) •
        vectorHarmonicV M x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd := hasDerivAt_ofReal_mul_U_wave (n := M.degree) hr hg
  have hzero : deriv (fun t : ℝ ↦ (t : ℂ) * (0 : ℝ → ℂ) t) (euclidNormR x) = 0 := by simp
  rw [sphericalMultipoleCurl_def, hd.deriv, hzero]
  simp only [Pi.zero_apply, mul_zero, neg_zero, zero_smul, zero_add, add_zero]
  congr 1
  generalize f (ζ * (euclidNormR x : ℂ)) = fval
  field_simp [hζ, hrC]
  ring

/-- Exact curl of the entire vector multipole wave:
$\nabla_{\mathrm{sph}} \times M_{n,\zeta}^m(x) = (\nabla \times M_{n,\zeta}^m)(x)$ for
$\zeta \ne 0$ and $\|x\|_2 \ne 0$. -/
theorem sphericalMultipoleCurl_multipoleM (M : AngularHarmonic) {ζ : ℂ} {x : Vec3R}
    (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurl M 0
        (fun t ↦ -(degreeFactor M.degree : ℂ) *
          Complex.sphericalBesselJ M.degree (ζ * (t : ℂ))) 0 x =
      curlMultipoleM M ζ x := by
  have hz : ζ * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr hr)
  exact sphericalMultipoleCurl_V_aux M hr (Complex.hasDerivAt_sphericalBesselJ M.degree hz)
    (by rw [Complex.riccatiBesselJ_def, Complex.deriv_sphericalBesselJ M.degree hz])

/-- Exact double-curl identity for the entire vector multipole wave:
$\nabla_{\mathrm{sph}} \times (\nabla \times M_{n,\zeta}^m)(x) = \zeta^2 M_{n,\zeta}^m(x)$ for
$\zeta \ne 0$ and $\|x\|_2 \ne 0$. -/
theorem sphericalMultipoleCurl_curlMultipoleM (M : AngularHarmonic) {ζ : ℂ} {x : Vec3R}
    (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurl M
        (fun t ↦ ((degreeFactor M.degree : ℂ) / (t : ℂ)) *
          Complex.riccatiBesselJ M.degree (ζ * (t : ℂ))) 0
        (fun t ↦ ((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (t : ℂ)) *
          Complex.sphericalBesselJ M.degree (ζ * (t : ℂ))) x =
      ζ ^ 2 • multipoleM M ζ x := by
  have hz : ζ * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr hr)
  rw [multipoleM, smul_smul]
  exact sphericalMultipoleCurl_U_aux M hζ hr (Complex.hasDerivAt_riccatiBesselJ M.degree hz)

/-- Exact curl of the radiating vector multipole wave:
$\nabla_{\mathrm{sph}} \times N_{n,\zeta}^m(x) = (\nabla \times N_{n,\zeta}^m)(x)$ for
$\zeta \ne 0$ and $\|x\|_2 \ne 0$. -/
theorem sphericalMultipoleCurl_multipoleN (M : AngularHarmonic) {ζ : ℂ} {x : Vec3R}
    (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurl M 0
        (fun t ↦ -(degreeFactor M.degree : ℂ) *
          Complex.sphericalHankel1 M.degree (ζ * (t : ℂ))) 0 x =
      curlMultipoleN M ζ x := by
  have hz : ζ * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr hr)
  exact sphericalMultipoleCurl_V_aux M hr (Complex.hasDerivAt_sphericalHankel1 M.degree hz)
    (by rw [Complex.riccatiHankel1_def, Complex.deriv_sphericalHankel1 M.degree hz])

/-- Exact double-curl identity for the radiating vector multipole wave:
$\nabla_{\mathrm{sph}} \times (\nabla \times N_{n,\zeta}^m)(x) = \zeta^2 N_{n,\zeta}^m(x)$ for
$\zeta \ne 0$ and $\|x\|_2 \ne 0$. -/
theorem sphericalMultipoleCurl_curlMultipoleN (M : AngularHarmonic) {ζ : ℂ} {x : Vec3R}
    (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurl M
        (fun t ↦ ((degreeFactor M.degree : ℂ) / (t : ℂ)) *
          Complex.riccatiHankel1 M.degree (ζ * (t : ℂ))) 0
        (fun t ↦ ((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (t : ℂ)) *
          Complex.sphericalHankel1 M.degree (ζ * (t : ℂ))) x =
      ζ ^ 2 • multipoleN M ζ x := by
  have hz : ζ * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr hr)
  rw [multipoleN, smul_smul]
  exact sphericalMultipoleCurl_U_aux M hζ hr (Complex.hasDerivAt_riccatiHankel1 M.degree hz)

/-- Spherical multipole curl applied to the four-term multipole electric mode
`multipoleElectricMode M ζ γ η c d`. -/
noncomputable def sphericalMultipoleCurlCombo (M : AngularHarmonic) (ζ γ η c d : ℂ) (x : Vec3R) :
    Vec3C :=
  sphericalMultipoleCurl M (multipoleModeCoeffU M.degree ζ η d)
    (multipoleModeCoeffV M.degree ζ γ c) (multipoleModeCoeffR M.degree ζ η d) x

lemma sphericalMultipoleCurlCombo_def (M : AngularHarmonic) (ζ γ η c d : ℂ) (x : Vec3R) :
    sphericalMultipoleCurlCombo M ζ γ η c d x =
      sphericalMultipoleCurl M (multipoleModeCoeffU M.degree ζ η d)
        (multipoleModeCoeffV M.degree ζ γ c) (multipoleModeCoeffR M.degree ζ η d) x := rfl

/-- Closed-form evaluation of `sphericalMultipoleCurlCombo` for $\zeta \ne 0$ and $\|x\|_2 \ne 0$:
$\nabla_{\mathrm{sph}} \times (\gamma M + \eta \nabla \times M + c N + d \nabla \times N) =
\zeta^2 \eta M + \gamma \nabla \times M + \zeta^2 d N + c \nabla \times N$. -/
theorem sphericalMultipoleCurlCombo_eq (M : AngularHarmonic) {ζ : ℂ} (γ η c d : ℂ) {x : Vec3R}
    (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurlCombo M ζ γ η c d x =
      (ζ ^ 2 * η) • multipoleM M ζ x + γ • curlMultipoleM M ζ x +
        (ζ ^ 2 * d) • multipoleN M ζ x + c • curlMultipoleN M ζ x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hz : ζ * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hζ hrC
  have hdJ := hasDerivAt_ofReal_mul_V_wave (n := M.degree)
    (Complex.hasDerivAt_sphericalBesselJ M.degree hz)
  have hdH := hasDerivAt_ofReal_mul_V_wave (n := M.degree)
    (Complex.hasDerivAt_sphericalHankel1 M.degree hz)
  have hdRJ := hasDerivAt_ofReal_mul_U_wave (n := M.degree) hr
    (Complex.hasDerivAt_riccatiBesselJ M.degree hz)
  have hdRH := hasDerivAt_ofReal_mul_U_wave (n := M.degree) hr
    (Complex.hasDerivAt_riccatiHankel1 M.degree hz)
  have hdV : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * multipoleModeCoeffV M.degree ζ γ c t)
      (γ * (-(degreeFactor M.degree : ℂ) *
          Complex.riccatiBesselJ M.degree (ζ * (euclidNormR x : ℂ))) +
        c * (-(degreeFactor M.degree : ℂ) *
          Complex.riccatiHankel1 M.degree (ζ * (euclidNormR x : ℂ))))
      (euclidNormR x) := by
    have hfun : (fun t : ℝ ↦ (t : ℂ) * multipoleModeCoeffV M.degree ζ γ c t) =
        fun t : ℝ ↦ γ * ((t : ℂ) * (-(degreeFactor M.degree : ℂ) *
            Complex.sphericalBesselJ M.degree (ζ * (t : ℂ)))) +
          c * ((t : ℂ) * (-(degreeFactor M.degree : ℂ) *
            Complex.sphericalHankel1 M.degree (ζ * (t : ℂ)))) := by
      ext t; simp only [multipoleModeCoeffV]; ring
    rw [hfun]
    refine ((hdJ.const_mul γ).add (hdH.const_mul c)).congr_deriv ?_
    rw [Complex.riccatiBesselJ_def, Complex.deriv_sphericalBesselJ M.degree hz,
      Complex.riccatiHankel1_def, Complex.deriv_sphericalHankel1 M.degree hz]
  have hdU : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * multipoleModeCoeffU M.degree ζ η d t)
      (η * ((degreeFactor M.degree : ℂ) *
          (ζ * (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (ζ * (euclidNormR x : ℂ)) -
              ζ * (euclidNormR x : ℂ)) *
            Complex.sphericalBesselJ M.degree (ζ * (euclidNormR x : ℂ))))) +
        d * ((degreeFactor M.degree : ℂ) *
          (ζ * (((M.degree : ℂ) * ((M.degree : ℂ) + 1) / (ζ * (euclidNormR x : ℂ)) -
              ζ * (euclidNormR x : ℂ)) *
            Complex.sphericalHankel1 M.degree (ζ * (euclidNormR x : ℂ))))))
      (euclidNormR x) := by
    have hfun : (fun t : ℝ ↦ (t : ℂ) * multipoleModeCoeffU M.degree ζ η d t) =
        fun t : ℝ ↦ η * ((t : ℂ) * (((degreeFactor M.degree : ℂ) / (t : ℂ)) *
            Complex.riccatiBesselJ M.degree (ζ * (t : ℂ)))) +
          d * ((t : ℂ) * (((degreeFactor M.degree : ℂ) / (t : ℂ)) *
            Complex.riccatiHankel1 M.degree (ζ * (t : ℂ)))) := by
      ext t; simp only [multipoleModeCoeffU]; ring
    rw [hfun]
    exact (hdRJ.const_mul η).add (hdRH.const_mul d)
  rw [sphericalMultipoleCurlCombo, sphericalMultipoleCurl_def, hdV.deriv, hdU.deriv]
  have hsq := sq_degreeFactor_cast M.degree
  ext i
  simp only [multipoleM, multipoleN, curlMultipoleM, curlMultipoleN, multipoleModeCoeffV,
    multipoleModeCoeffR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize Complex.sphericalBesselJ M.degree (ζ * (euclidNormR x : ℂ)) = jval
  generalize Complex.sphericalHankel1 M.degree (ζ * (euclidNormR x : ℂ)) = hval
  generalize Complex.riccatiBesselJ M.degree (ζ * (euclidNormR x : ℂ)) = Jval
  generalize Complex.riccatiHankel1 M.degree (ζ * (euclidNormR x : ℂ)) = Hval
  rw [← hsq]
  field_simp [hζ, hrC]
  ring

/-- First time-harmonic Maxwell curl equation for a general multipole mode:
$\nabla_{\mathrm{sph}} \times E = i \omega \mu_0 H$. -/
theorem multipole_maxwell_curl_electric (M : AngularHarmonic) {μ₀ ω ζ : ℂ} (γ η c d : ℂ)
    {x : Vec3R} (hμ : μ₀ ≠ 0) (hω : ω ≠ 0) (hζ : ζ ≠ 0) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurlCombo M ζ γ η c d x =
      (Complex.I * ω * μ₀) • multipoleMagneticMode M μ₀ ω ζ γ η c d x := by
  have hIωμ : Complex.I * ω * μ₀ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hω) hμ
  rw [sphericalMultipoleCurlCombo_eq M γ η c d hζ hr, multipoleMagneticMode, smul_inv_smul₀ hIωμ]

/-- Second time-harmonic Maxwell curl equation for a general multipole mode under the dispersion
relation $\zeta^2 = \mu_0 \varepsilon_0 \omega^2$:
$\nabla_{\mathrm{sph}} \times H = -i \omega \varepsilon_0 E$. -/
theorem multipole_maxwell_curl_magnetic (M : AngularHarmonic) {μ₀ ε₀ ω ζ : ℂ} (γ η c d : ℂ)
    {x : Vec3R} (hμ : μ₀ ≠ 0) (hω : ω ≠ 0) (hζ : ζ ≠ 0)
    (hdisp : ζ ^ 2 = μ₀ * ε₀ * ω ^ 2) (hr : euclidNormR x ≠ 0) :
    sphericalMultipoleCurlCombo M ζ
        ((Complex.I * ω * μ₀)⁻¹ * (ζ ^ 2 * η)) ((Complex.I * ω * μ₀)⁻¹ * γ)
        ((Complex.I * ω * μ₀)⁻¹ * (ζ ^ 2 * d)) ((Complex.I * ω * μ₀)⁻¹ * c) x =
      (-Complex.I * ω * ε₀) • multipoleElectricMode M ζ γ η c d x := by
  have hIωμ : Complex.I * ω * μ₀ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hω) hμ
  have hcoeff : (Complex.I * ω * μ₀)⁻¹ * ζ ^ 2 = -Complex.I * ω * ε₀ := by
    apply mul_left_cancel₀ hIωμ
    rw [mul_inv_cancel_left₀ hIωμ, hdisp]
    linear_combination μ₀ * ε₀ * ω ^ 2 * Complex.I_sq
  rw [sphericalMultipoleCurlCombo_eq M _ _ _ _ hζ hr, multipoleElectricMode]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (γ * multipoleM M ζ x i + η * curlMultipoleM M ζ x i +
      c * multipoleN M ζ x i + d * curlMultipoleN M ζ x i) * hcoeff

end SphericalMultipoleCurl

/-! ### Tangential Boundary Traces on Concentric Spheres -/

section TangentialTraces

/-- Tangential trace of $M_{n,\zeta}^m$ on the sphere $\|x\|_2 = R > 0$:
$\hat{x} \times M_{n,\zeta}^m(x) = \sqrt{n(n+1)}\, j_n(\zeta R)\, U_n^m(\hat{x})$. -/
theorem tangentialTrace_multipoleM {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ζ : ℂ)
    {R : ℝ} {x : Vec3R} (hR : 0 < R) (hx : euclidNormR x = R) :
    tangentialTrace unitRadialNormal (multipoleM M ζ) x =
      ((degreeFactor M.degree : ℂ) * Complex.sphericalBesselJ M.degree (ζ * (R : ℂ))) •
        vectorHarmonicU M x := by
  have hxne : x ≠ 0 := ne_zero_of_euclidNormR_pos (hx.symm ▸ hR)
  rw [tangentialTrace_apply, multipoleM, map_smul, cross_unitRadialNormal_vectorHarmonicV hM hxne,
    hx, smul_neg, ← neg_smul]
  congr 1; ring

/-- Tangential trace of $\nabla \times M_{n,\zeta}^m$ on the sphere $\|x\|_2 = R$:
$\hat{x} \times (\nabla \times M_{n,\zeta}^m)(x) =
\frac{\sqrt{n(n+1)}}{R} \mathcal{J}_n(\zeta R)\, V_n^m(\hat{x})$. -/
theorem tangentialTrace_curlMultipoleM (M : AngularHarmonic) (ζ : ℂ) {R : ℝ} {x : Vec3R}
    (hx : euclidNormR x = R) :
    tangentialTrace unitRadialNormal (curlMultipoleM M ζ) x =
      (((degreeFactor M.degree : ℂ) / (R : ℂ)) *
        Complex.riccatiBesselJ M.degree (ζ * (R : ℂ))) • vectorHarmonicV M x := by
  rw [tangentialTrace_apply, curlMultipoleM, map_add, map_smul, map_smul,
    cross_unitRadialNormal_vectorHarmonicU, cross_unitRadialNormal_radialHarmonicVec,
    smul_zero, add_zero, hx]

/-- Tangential trace of $N_{n,\zeta}^m$ on the sphere $\|x\|_2 = R > 0$:
$\hat{x} \times N_{n,\zeta}^m(x) = \sqrt{n(n+1)}\, h_n^{(1)}(\zeta R)\, U_n^m(\hat{x})$. -/
theorem tangentialTrace_multipoleN {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ζ : ℂ)
    {R : ℝ} {x : Vec3R} (hR : 0 < R) (hx : euclidNormR x = R) :
    tangentialTrace unitRadialNormal (multipoleN M ζ) x =
      ((degreeFactor M.degree : ℂ) * Complex.sphericalHankel1 M.degree (ζ * (R : ℂ))) •
        vectorHarmonicU M x := by
  have hxne : x ≠ 0 := ne_zero_of_euclidNormR_pos (hx.symm ▸ hR)
  rw [tangentialTrace_apply, multipoleN, map_smul, cross_unitRadialNormal_vectorHarmonicV hM hxne,
    hx, smul_neg, ← neg_smul]
  congr 1; ring

/-- Tangential trace of $\nabla \times N_{n,\zeta}^m$ on the sphere $\|x\|_2 = R$:
$\hat{x} \times (\nabla \times N_{n,\zeta}^m)(x) =
\frac{\sqrt{n(n+1)}}{R} \mathcal{H}_n(\zeta R)\, V_n^m(\hat{x})$. -/
theorem tangentialTrace_curlMultipoleN (M : AngularHarmonic) (ζ : ℂ) {R : ℝ} {x : Vec3R}
    (hx : euclidNormR x = R) :
    tangentialTrace unitRadialNormal (curlMultipoleN M ζ) x =
      (((degreeFactor M.degree : ℂ) / (R : ℂ)) *
        Complex.riccatiHankel1 M.degree (ζ * (R : ℂ))) • vectorHarmonicV M x := by
  rw [tangentialTrace_apply, curlMultipoleN, map_add, map_smul, map_smul,
    cross_unitRadialNormal_vectorHarmonicU, cross_unitRadialNormal_radialHarmonicVec,
    smul_zero, add_zero, hx]

/-- Tangential trace of a four-term electric multipole mode on $\|x\|_2 = R > 0$. -/
theorem tangentialTrace_multipoleElectricMode {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    (ζ γ η c d : ℂ) {R : ℝ} {x : Vec3R} (hR : 0 < R) (hx : euclidNormR x = R) :
    tangentialTrace unitRadialNormal (multipoleElectricMode M ζ γ η c d) x =
      ((degreeFactor M.degree : ℂ) *
          (γ * Complex.sphericalBesselJ M.degree (ζ * (R : ℂ)) +
            c * Complex.sphericalHankel1 M.degree (ζ * (R : ℂ)))) • vectorHarmonicU M x +
        (((degreeFactor M.degree : ℂ) / (R : ℂ)) *
          (η * Complex.riccatiBesselJ M.degree (ζ * (R : ℂ)) +
            d * Complex.riccatiHankel1 M.degree (ζ * (R : ℂ)))) • vectorHarmonicV M x := by
  have hM' := tangentialTrace_multipoleM hM ζ hR hx
  have hcM' := tangentialTrace_curlMultipoleM M ζ hx
  have hN' := tangentialTrace_multipoleN hM ζ hR hx
  have hcN' := tangentialTrace_curlMultipoleN M ζ hx
  rw [tangentialTrace_apply] at hM' hcM' hN' hcN' ⊢
  rw [multipoleElectricMode, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    hM', hcM', hN', hcN']
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Tangential trace of a four-term magnetic multipole mode on $\|x\|_2 = R > 0$. -/
theorem tangentialTrace_multipoleMagneticMode {M : AngularHarmonic} (hM : IsAngularHarmonic M)
    (μ₀ ω ζ γ η c d : ℂ) {R : ℝ} {x : Vec3R} (hR : 0 < R) (hx : euclidNormR x = R) :
    tangentialTrace unitRadialNormal (multipoleMagneticMode M μ₀ ω ζ γ η c d) x =
      (Complex.I * ω * μ₀)⁻¹ •
        (((degreeFactor M.degree : ℂ) * ζ ^ 2 *
            (η * Complex.sphericalBesselJ M.degree (ζ * (R : ℂ)) +
              d * Complex.sphericalHankel1 M.degree (ζ * (R : ℂ)))) • vectorHarmonicU M x +
          (((degreeFactor M.degree : ℂ) / (R : ℂ)) *
            (γ * Complex.riccatiBesselJ M.degree (ζ * (R : ℂ)) +
              c * Complex.riccatiHankel1 M.degree (ζ * (R : ℂ)))) • vectorHarmonicV M x) := by
  have hM' := tangentialTrace_multipoleM hM ζ hR hx
  have hcM' := tangentialTrace_curlMultipoleM M ζ hx
  have hN' := tangentialTrace_multipoleN hM ζ hR hx
  have hcN' := tangentialTrace_curlMultipoleN M ζ hx
  rw [tangentialTrace_apply] at hM' hcM' hN' hcN' ⊢
  rw [multipoleMagneticMode, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, hM', hcM', hN', hcN']
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end TangentialTraces

/-! ### Radial Shell $L^2$ Energy -/

section RadialShellEnergy

private lemma continuousOn_polyFactor_div_scale {P f : ℂ → ℂ} (n : ℕ) {ζ : ℂ} {R₁ R₂ : ℝ}
    (hP : Continuous P) (hζ : ζ ≠ 0) (hR₁ : 0 < R₁)
    (heq : ∀ {z : ℂ}, z ≠ 0 → f z = P z / z ^ (n + 1)) :
    ContinuousOn (fun r : ℝ ↦ f (ζ * (r : ℂ))) (Set.Icc R₁ R₂) := by
  have hne : ∀ r ∈ Set.Icc R₁ R₂, ζ * (r : ℂ) ≠ 0 := fun r hr ↦
    mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR₁ hr.1).ne')
  refine (ContinuousOn.div
    (hP.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    (((continuous_const.mul Complex.continuous_ofReal).pow (n + 1)).continuousOn)
    fun r hr ↦ pow_ne_zero (n + 1) (hne r hr)).congr fun r hr ↦ heq (hne r hr)

/-- Continuity of $r \mapsto h_n^{(1)}(\zeta r)$ on $[R_1, R_2]$ for $\zeta \ne 0$ and
$0 < R_1$. -/
theorem continuousOn_sphericalHankel1_scale (n : ℕ) {ζ : ℂ} {R₁ R₂ : ℝ} (hζ : ζ ≠ 0)
    (hR₁ : 0 < R₁) :
    ContinuousOn (fun r : ℝ ↦ Complex.sphericalHankel1 n (ζ * (r : ℂ))) (Set.Icc R₁ R₂) :=
  continuousOn_polyFactor_div_scale n (Complex.continuous_hankelPolyFactor n) hζ hR₁
    (Complex.sphericalHankel1_eq_hankelPolyFactor_div n)

/-- Continuity of $r \mapsto \mathcal{H}_n(\zeta r)$ on $[R_1, R_2]$ for $\zeta \ne 0$ and
$0 < R_1$. -/
theorem continuousOn_riccatiHankel1_scale (n : ℕ) {ζ : ℂ} {R₁ R₂ : ℝ} (hζ : ζ ≠ 0)
    (hR₁ : 0 < R₁) :
    ContinuousOn (fun r : ℝ ↦ Complex.riccatiHankel1 n (ζ * (r : ℂ))) (Set.Icc R₁ R₂) :=
  continuousOn_polyFactor_div_scale n (Complex.continuous_riccatiHankelPolyFactor n) hζ hR₁
    (Complex.riccatiHankel1_eq_riccatiHankelPolyFactor_div n)

/-- Radial-shell angular energy density $r^2 (|f_U(r)|^2 + |f_V(r)|^2 + |f_R(r)|^2)$ of a
single-mode vector field decomposed in the $L^2(\mathbb{S}^2)$-orthonormal frame
$(U_n^m, V_n^m, Y_n^m \hat{x})$. -/
noncomputable def radialShellAngularEnergy (fU fV fR : ℝ → ℂ) (r : ℝ) : ℝ :=
  r ^ 2 * (‖fU r‖ ^ 2 + ‖fV r‖ ^ 2 + ‖fR r‖ ^ 2)

lemma radialShellAngularEnergy_def (fU fV fR : ℝ → ℂ) (r : ℝ) :
    radialShellAngularEnergy fU fV fR r = r ^ 2 * (‖fU r‖ ^ 2 + ‖fV r‖ ^ 2 + ‖fR r‖ ^ 2) := rfl

/-- Explicit radial integrand of the $L^2(B_{R_2} \setminus \overline{B_{R_1}})$ squared norm of
a four-term multipole electric mode:
$n(n+1) |\gamma j_n(\zeta r) + c h_n^{(1)}(\zeta r)|^2 r^2 +
n(n+1) |\eta \mathcal{J}_n(\zeta r) + d \mathcal{H}_n(\zeta r)|^2 +
(n(n+1))^2 |\eta j_n(\zeta r) + d h_n^{(1)}(\zeta r)|^2$. -/
noncomputable def radialShellModeIntegrand (n : ℕ) (ζ γ η c d : ℂ) (r : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) *
      ‖γ * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
        c * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2 * r ^ 2 +
    (n : ℝ) * ((n : ℝ) + 1) *
      ‖η * Complex.riccatiBesselJ n (ζ * (r : ℂ)) +
        d * Complex.riccatiHankel1 n (ζ * (r : ℂ))‖ ^ 2 +
    ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 *
      ‖η * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
        d * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2

lemma radialShellModeIntegrand_def (n : ℕ) (ζ γ η c d : ℂ) (r : ℝ) :
    radialShellModeIntegrand n ζ γ η c d r =
      (n : ℝ) * ((n : ℝ) + 1) *
          ‖γ * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
            c * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2 * r ^ 2 +
        (n : ℝ) * ((n : ℝ) + 1) *
          ‖η * Complex.riccatiBesselJ n (ζ * (r : ℂ)) +
            d * Complex.riccatiHankel1 n (ζ * (r : ℂ))‖ ^ 2 +
        ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 *
          ‖η * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
            d * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2 := rfl

/-- Non-negativity of `radialShellModeIntegrand`. -/
theorem radialShellModeIntegrand_nonneg (n : ℕ) (ζ γ η c d : ℂ) (r : ℝ) :
    0 ≤ radialShellModeIntegrand n ζ γ η c d r := by
  rw [radialShellModeIntegrand]; positivity

/-- Cancellation of $r^2$ in `radialShellAngularEnergy` for a four-term multipole mode when
$r \ne 0$. -/
theorem radialShellModeEnergy_eq (n : ℕ) (ζ γ η c d : ℂ) {r : ℝ} (hr : r ≠ 0) :
    radialShellAngularEnergy (multipoleModeCoeffU n ζ η d) (multipoleModeCoeffV n ζ γ c)
        (multipoleModeCoeffR n ζ η d) r =
      radialShellModeIntegrand n ζ γ η c d r := by
  have hn : ‖(n : ℂ) * ((n : ℂ) + 1)‖ = (n : ℝ) * ((n : ℝ) + 1) := by
    rw [show (n : ℂ) * ((n : ℂ) + 1) = (((n : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  rw [radialShellAngularEnergy, radialShellModeIntegrand, multipoleModeCoeffU, multipoleModeCoeffV,
    multipoleModeCoeffR]
  simp only [norm_mul, norm_div, norm_neg, hn, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    div_pow, sq_degreeFactor, sq_abs]
  field_simp [hr]; ring

private lemma continuousOn_radialComboSq {f g : ℝ → ℂ} {R₁ R₂ : ℝ} (c₁ c₂ : ℂ) (C : ℝ)
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) (hg : ContinuousOn g (Set.Icc R₁ R₂)) :
    ContinuousOn (fun r : ℝ ↦ C * ‖c₁ * f r + c₂ * g r‖ ^ 2) (Set.Icc R₁ R₂) :=
  continuousOn_const.mul
    ((((continuousOn_const.mul hf).add (continuousOn_const.mul hg)).norm).pow 2)

private lemma intervalIntegrable_radialParts (n : ℕ) {ζ : ℂ} (γ η c d : ℂ) {R₁ R₂ : ℝ}
    (hζ : ζ ≠ 0) (hR₁ : 0 < R₁) (hR₂ : R₁ ≤ R₂) :
    IntervalIntegrable (fun r : ℝ ↦ (n : ℝ) * ((n : ℝ) + 1) *
        ‖γ * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
          c * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2 * r ^ 2) volume R₁ R₂ ∧
      IntervalIntegrable (fun r : ℝ ↦ (n : ℝ) * ((n : ℝ) + 1) *
        ‖η * Complex.riccatiBesselJ n (ζ * (r : ℂ)) +
          d * Complex.riccatiHankel1 n (ζ * (r : ℂ))‖ ^ 2) volume R₁ R₂ ∧
      IntervalIntegrable (fun r : ℝ ↦ ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 *
        ‖η * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
          d * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2) volume R₁ R₂ := by
  have hj : ContinuousOn (fun r : ℝ ↦ Complex.sphericalBesselJ n (ζ * (r : ℂ))) (Set.Icc R₁ R₂) :=
    ((Complex.continuous_sphericalBesselJ n).comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hJ : ContinuousOn (fun r : ℝ ↦ Complex.riccatiBesselJ n (ζ * (r : ℂ))) (Set.Icc R₁ R₂) :=
    ((Complex.continuous_riccatiBesselJ n).comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hh := continuousOn_sphericalHankel1_scale (R₂ := R₂) n hζ hR₁
  have hH := continuousOn_riccatiHankel1_scale (R₂ := R₂) n hζ hR₁
  exact ⟨((continuousOn_radialComboSq γ c _ hj hh).mul
      (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hR₂,
    (continuousOn_radialComboSq η d _ hJ hH).intervalIntegrable_of_Icc hR₂,
    (continuousOn_radialComboSq η d _ hj hh).intervalIntegrable_of_Icc hR₂⟩

/-- Interval integrability of `radialShellModeIntegrand` on $[R_1, R_2]$ for $\zeta \ne 0$ and
$0 < R_1 \le R_2$. -/
theorem intervalIntegrable_radialShellModeIntegrand (n : ℕ) {ζ : ℂ} (γ η c d : ℂ) {R₁ R₂ : ℝ}
    (hζ : ζ ≠ 0) (hR₁ : 0 < R₁) (hR₂ : R₁ ≤ R₂) :
    IntervalIntegrable (radialShellModeIntegrand n ζ γ η c d) volume R₁ R₂ := by
  obtain ⟨hi1, hi2, hi3⟩ := intervalIntegrable_radialParts n γ η c d hζ hR₁ hR₂
  exact (hi1.add hi2).add hi3

/-- Radial-shell $L^2(B_{R_2} \setminus \overline{B_{R_1}})$ squared norm of a single-mode
multipole field. -/
noncomputable def radialShellModeL2NormSq (n : ℕ) (ζ γ η c d : ℂ) (R₁ R₂ : ℝ) : ℝ :=
  ∫ r in R₁..R₂, radialShellModeIntegrand n ζ γ η c d r

lemma radialShellModeL2NormSq_def (n : ℕ) (ζ γ η c d : ℂ) (R₁ R₂ : ℝ) :
    radialShellModeL2NormSq n ζ γ η c d R₁ R₂ =
      ∫ r in R₁..R₂, radialShellModeIntegrand n ζ γ η c d r := rfl

/-- Non-negativity of `radialShellModeL2NormSq` when $R_1 \le R_2$. -/
theorem radialShellModeL2NormSq_nonneg (n : ℕ) (ζ γ η c d : ℂ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    0 ≤ radialShellModeL2NormSq n ζ γ η c d R₁ R₂ :=
  intervalIntegral.integral_nonneg hR fun r _ ↦ radialShellModeIntegrand_nonneg n ζ γ η c d r

/-- Equivalence between `radialShellModeL2NormSq` and the radial integral of
`radialShellAngularEnergy` for $0 < R_1 \le R_2$. -/
theorem radialShellModeL2NormSq_eq_angularEnergy (n : ℕ) (ζ γ η c d : ℂ) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : R₁ ≤ R₂) :
    radialShellModeL2NormSq n ζ γ η c d R₁ R₂ =
      ∫ r in R₁..R₂,
        radialShellAngularEnergy (multipoleModeCoeffU n ζ η d) (multipoleModeCoeffV n ζ γ c)
          (multipoleModeCoeffR n ζ η d) r := by
  rw [radialShellModeL2NormSq]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hR₂] at hr
  exact (radialShellModeEnergy_eq n ζ γ η c d (lt_of_lt_of_le hR₁ hr.1).ne').symm

/-- Decomposition of `radialShellModeL2NormSq` into the sum of its three radial integrals
($V$-mode, $U$-mode, and radial $Y \hat{x}$-mode) for $\zeta \ne 0$ and $0 < R_1 \le R_2$. -/
theorem radialShellModeL2NormSq_split (n : ℕ) {ζ : ℂ} (γ η c d : ℂ) {R₁ R₂ : ℝ}
    (hζ : ζ ≠ 0) (hR₁ : 0 < R₁) (hR₂ : R₁ ≤ R₂) :
    radialShellModeL2NormSq n ζ γ η c d R₁ R₂ =
      (∫ r in R₁..R₂, (n : ℝ) * ((n : ℝ) + 1) *
          ‖γ * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
            c * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2 * r ^ 2) +
        (∫ r in R₁..R₂, (n : ℝ) * ((n : ℝ) + 1) *
          ‖η * Complex.riccatiBesselJ n (ζ * (r : ℂ)) +
            d * Complex.riccatiHankel1 n (ζ * (r : ℂ))‖ ^ 2) +
        (∫ r in R₁..R₂, ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 *
          ‖η * Complex.sphericalBesselJ n (ζ * (r : ℂ)) +
            d * Complex.sphericalHankel1 n (ζ * (r : ℂ))‖ ^ 2) := by
  obtain ⟨hi1, hi2, hi3⟩ := intervalIntegrable_radialParts n γ η c d hζ hR₁ hR₂
  rw [radialShellModeL2NormSq]
  change (∫ r in R₁..R₂, (_ + _) + _) = _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]

end RadialShellEnergy

/-! ### Plane-Wave Multipole Boundary and Free-Space Coefficients -/

section PlaneWaveCoefficients

/-- First plane-wave boundary multipole coefficient
$f_{nm}^{(1)}(d, P) = \frac{4\pi}{n(n+1) i^n} \langle M_{n,\omega}^m(2d), P \rangle$. -/
noncomputable def planeWaveBdryCoeff1 (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) : ℂ :=
  ((4 * (Real.pi : ℂ)) / ((M.degree : ℂ) * ((M.degree : ℂ) + 1) * Complex.I ^ M.degree)) *
    hermitianDot (multipoleM M (ω : ℂ) ((2 : ℝ) • d)) P

lemma planeWaveBdryCoeff1_def (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) :
    planeWaveBdryCoeff1 M ω d P =
      ((4 * (Real.pi : ℂ)) / ((M.degree : ℂ) * ((M.degree : ℂ) + 1) * Complex.I ^ M.degree)) *
        hermitianDot (multipoleM M (ω : ℂ) ((2 : ℝ) • d)) P := rfl

/-- Second plane-wave boundary multipole coefficient
$f_{nm}^{(2)}(d, P) = \frac{4\pi}{n(n+1) \omega i^{n-1}}
\langle (\nabla \times M_{n,\omega}^m)(2d), P \rangle$. -/
noncomputable def planeWaveBdryCoeff2 (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) : ℂ :=
  ((4 * (Real.pi : ℂ)) /
      ((M.degree : ℂ) * ((M.degree : ℂ) + 1) * (ω : ℂ) * Complex.I ^ (M.degree - 1))) *
    hermitianDot (curlMultipoleM M (ω : ℂ) ((2 : ℝ) • d)) P

lemma planeWaveBdryCoeff2_def (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) :
    planeWaveBdryCoeff2 M ω d P =
      ((4 * (Real.pi : ℂ)) /
          ((M.degree : ℂ) * ((M.degree : ℂ) + 1) * (ω : ℂ) * Complex.I ^ (M.degree - 1))) *
        hermitianDot (curlMultipoleM M (ω : ℂ) ((2 : ℝ) • d)) P := rfl

/-- Closed form of `planeWaveBdryCoeff1` for a unit propagation direction $\|d\|_2 = 1$:
$f_{nm}^{(1)}(d, P) = -\frac{4\pi}{\sqrt{n(n+1)} i^n} j_n(2\omega)
\langle V_n^m(d), P \rangle$. -/
theorem planeWaveBdryCoeff1_eq {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) (P : Vec3C) :
    planeWaveBdryCoeff1 M ω d P =
      -((4 * (Real.pi : ℂ)) / ((degreeFactor M.degree : ℂ) * Complex.I ^ M.degree)) *
        Complex.sphericalBesselJ M.degree (2 * (ω : ℂ)) *
        hermitianDot (vectorHarmonicV M d) P := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hnorm2 : euclidNormR ((2 : ℝ) • d) = 2 := by
    rw [euclidNormR_smul_nonneg h2.le, hd, mul_one]
  have harg : (ω : ℂ) * ((2 : ℝ) : ℂ) = (((2 * ω : ℝ) : ℂ)) := by push_cast; ring
  have harg' : 2 * (ω : ℂ) = (((2 * ω : ℝ) : ℂ)) := by push_cast; ring
  have hdeg : (degreeFactor M.degree : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hM.one_le_degree
  have hI : Complex.I ^ M.degree ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [planeWaveBdryCoeff1, multipoleM, hnorm2, vectorHarmonicV_smul_pos hM h2 d,
    hermitianDot_smul_left, harg, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_sphericalBesselJ_ofReal, ← harg',
    ← sq_degreeFactor_cast M.degree]
  field_simp [hdeg, hI]

/-- Closed form of `planeWaveBdryCoeff2` for a unit propagation direction $\|d\|_2 = 1$ and
transverse polarization $d \cdot P = 0$:
$f_{nm}^{(2)}(d, P) = \frac{2\pi}{\sqrt{n(n+1)} \omega i^{n-1}} \mathcal{J}_n(2\omega)
\langle U_n^m(d), P \rangle$. -/
theorem planeWaveBdryCoeff2_eq {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) {P : Vec3C} (hP : realToComplexVec d ⬝ᵥ P = 0) :
    planeWaveBdryCoeff2 M ω d P =
      ((2 * (Real.pi : ℂ)) /
          ((degreeFactor M.degree : ℂ) * (ω : ℂ) * Complex.I ^ (M.degree - 1))) *
        Complex.riccatiBesselJ M.degree (2 * (ω : ℂ)) *
        hermitianDot (vectorHarmonicU M d) P := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hnorm2 : euclidNormR ((2 : ℝ) • d) = 2 := by
    rw [euclidNormR_smul_nonneg h2.le, hd, mul_one]
  have hunit : unitRadialNormal d = d := by rw [unitRadialNormal_def, hd, inv_one, one_smul]
  have hrad : hermitianDot (radialHarmonicVec M d) P = 0 := by
    rw [radialHarmonicVec_def, hunit, hermitianDot_smul_left, hermitianDot_realToComplexVec_left,
      hP, mul_zero]
  have harg : (ω : ℂ) * ((2 : ℝ) : ℂ) = (((2 * ω : ℝ) : ℂ)) := by push_cast; ring
  have harg' : 2 * (ω : ℂ) = (((2 * ω : ℝ) : ℂ)) := by push_cast; ring
  have hdeg : (degreeFactor M.degree : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hM.one_le_degree
  have hI : Complex.I ^ (M.degree - 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [planeWaveBdryCoeff2, curlMultipoleM, hnorm2, vectorHarmonicU_smul_pos hM h2 d,
    radialHarmonicVec_smul_pos hM h2 d, hermitianDot_add_left, hermitianDot_smul_left,
    hermitianDot_smul_left, hrad, mul_zero, add_zero, harg, star_mul', star_div₀,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_riccatiBesselJ_ofReal, ← harg', ← sq_degreeFactor_cast M.degree]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    push_cast
    field_simp [hdeg, hI, hωC]
    ring

/-- Free-space interior multipole coefficient $a_n^m = f_{nm}^{(1)} / j_n(2\omega)$. -/
noncomputable def planeWaveFreeCoeffA (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) : ℂ :=
  planeWaveBdryCoeff1 M ω d P / Complex.sphericalBesselJ M.degree (2 * (ω : ℂ))

lemma planeWaveFreeCoeffA_def (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) :
    planeWaveFreeCoeffA M ω d P =
      planeWaveBdryCoeff1 M ω d P / Complex.sphericalBesselJ M.degree (2 * (ω : ℂ)) := rfl

/-- Free-space interior multipole coefficient $b_n^m = 2 f_{nm}^{(2)} / \mathcal{J}_n(2\omega)$. -/
noncomputable def planeWaveFreeCoeffB (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) : ℂ :=
  2 * planeWaveBdryCoeff2 M ω d P / Complex.riccatiBesselJ M.degree (2 * (ω : ℂ))

lemma planeWaveFreeCoeffB_def (M : AngularHarmonic) (ω : ℝ) (d : Vec3R) (P : Vec3C) :
    planeWaveFreeCoeffB M ω d P =
      2 * planeWaveBdryCoeff2 M ω d P / Complex.riccatiBesselJ M.degree (2 * (ω : ℂ)) := rfl

/-- Exact cancellation for `planeWaveFreeCoeffA` when $j_n(2\omega) \ne 0$:
$a_n^m = -\frac{4\pi}{\sqrt{n(n+1)} i^n} \langle V_n^m(d), P \rangle$. -/
theorem planeWaveFreeCoeffA_eq {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) (P : Vec3C)
    (hj : Complex.sphericalBesselJ M.degree (2 * (ω : ℂ)) ≠ 0) :
    planeWaveFreeCoeffA M ω d P =
      -((4 * (Real.pi : ℂ)) / ((degreeFactor M.degree : ℂ) * Complex.I ^ M.degree)) *
        hermitianDot (vectorHarmonicV M d) P := by
  rw [planeWaveFreeCoeffA, planeWaveBdryCoeff1_eq hM ω hd P]
  field_simp [hj]

/-- Exact cancellation for `planeWaveFreeCoeffB` when $\mathcal{J}_n(2\omega) \ne 0$:
$b_n^m = \frac{4\pi}{\sqrt{n(n+1)} \omega i^{n-1}} \langle U_n^m(d), P \rangle$. -/
theorem planeWaveFreeCoeffB_eq {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) {P : Vec3C} (hP : realToComplexVec d ⬝ᵥ P = 0)
    (hJ : Complex.riccatiBesselJ M.degree (2 * (ω : ℂ)) ≠ 0) :
    planeWaveFreeCoeffB M ω d P =
      ((4 * (Real.pi : ℂ)) /
          ((degreeFactor M.degree : ℂ) * (ω : ℂ) * Complex.I ^ (M.degree - 1))) *
        hermitianDot (vectorHarmonicU M d) P := by
  rw [planeWaveFreeCoeffB, planeWaveBdryCoeff2_eq hM ω hd hP]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hdeg : (degreeFactor M.degree : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hM.one_le_degree
    have hI : Complex.I ^ (M.degree - 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    field_simp [hJ, hωC, hdeg, hI]
    ring

/-- Exact modulus formula for `planeWaveFreeCoeffA`:
$|a_n^m| = \frac{4\pi}{\sqrt{n(n+1)}} |\langle V_n^m(d), P \rangle|$. -/
theorem norm_planeWaveFreeCoeffA_eq {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) (P : Vec3C)
    (hj : Complex.sphericalBesselJ M.degree (2 * (ω : ℂ)) ≠ 0) :
    ‖planeWaveFreeCoeffA M ω d P‖ =
      (4 * Real.pi / degreeFactor M.degree) * ‖hermitianDot (vectorHarmonicV M d) P‖ := by
  rw [planeWaveFreeCoeffA_eq hM ω hd P hj, norm_mul, norm_neg, norm_div, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, norm_degreeFactor_cast, norm_pow,
    Complex.norm_I, one_pow, mul_one]

/-- Exact modulus formula for `planeWaveFreeCoeffB`:
$|b_n^m| = \frac{4\pi}{\sqrt{n(n+1)} |\omega|} |\langle U_n^m(d), P \rangle|$. -/
theorem norm_planeWaveFreeCoeffB_eq {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) {P : Vec3C} (hP : realToComplexVec d ⬝ᵥ P = 0)
    (hJ : Complex.riccatiBesselJ M.degree (2 * (ω : ℂ)) ≠ 0) :
    ‖planeWaveFreeCoeffB M ω d P‖ =
      (4 * Real.pi / (degreeFactor M.degree * |ω|)) * ‖hermitianDot (vectorHarmonicU M d) P‖ := by
  rw [planeWaveFreeCoeffB_eq hM ω hd hP hJ, norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, norm_degreeFactor_cast,
    Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_I, one_pow, mul_one]

/-- Cauchy--Schwarz modulus bound for `planeWaveFreeCoeffA`:
$|a_n^m| \le \frac{4\pi}{\sqrt{n(n+1)}} \|U_n^m(d)\|_2 \|P\|_2$ (frequency-independent
$\mathcal{O}(1)$). -/
theorem norm_planeWaveFreeCoeffA_le {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) (P : Vec3C)
    (hj : Complex.sphericalBesselJ M.degree (2 * (ω : ℂ)) ≠ 0) :
    ‖planeWaveFreeCoeffA M ω d P‖ ≤
      (4 * Real.pi / degreeFactor M.degree) *
        (Real.sqrt (complexVecNormSq (vectorHarmonicU M d)) * Real.sqrt (complexVecNormSq P)) := by
  have hdne : d ≠ 0 := ne_zero_of_euclidNormR_pos (hd.symm ▸ one_pos)
  rw [norm_planeWaveFreeCoeffA_eq hM ω hd P hj, ← complexVecNormSq_vectorHarmonicV hM hdne]
  exact mul_le_mul_of_nonneg_left (norm_hermitianDot_le _ _)
    (div_nonneg (by positivity) (degreeFactor_nonneg _))

/-- Cauchy--Schwarz modulus bound for `planeWaveFreeCoeffB`:
$|b_n^m| \le \frac{4\pi}{\sqrt{n(n+1)} |\omega|} \|U_n^m(d)\|_2 \|P\|_2$
($\mathcal{O}(|\omega|^{-1})$). -/
theorem norm_planeWaveFreeCoeffB_le {M : AngularHarmonic} (hM : IsAngularHarmonic M) (ω : ℝ)
    {d : Vec3R} (hd : euclidNormR d = 1) {P : Vec3C} (hP : realToComplexVec d ⬝ᵥ P = 0)
    (hJ : Complex.riccatiBesselJ M.degree (2 * (ω : ℂ)) ≠ 0) :
    ‖planeWaveFreeCoeffB M ω d P‖ ≤
      (4 * Real.pi / (degreeFactor M.degree * |ω|)) *
        (Real.sqrt (complexVecNormSq (vectorHarmonicU M d)) * Real.sqrt (complexVecNormSq P)) := by
  rw [norm_planeWaveFreeCoeffB_eq hM ω hd hP hJ]
  exact mul_le_mul_of_nonneg_left (norm_hermitianDot_le _ _)
    (div_nonneg (by positivity) (mul_nonneg (degreeFactor_nonneg _) (abs_nonneg _)))

end PlaneWaveCoefficients

end Electromagnetism
