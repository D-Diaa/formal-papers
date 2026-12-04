module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Group.Integral

import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Talenti Extremal Profile and Sharp Euclidean Sobolev Constant

This module develops the critical Sobolev exponent `p*`, the Talenti extremal profile and bubble
family on `EuclideanSpace ℝ (Fin n)`, the sharp Euclidean `W^{1,p}` Sobolev constant `S_{n,p}`,
polar Beta-function integration identities, global `C¹` regularity, explicit Fréchet derivatives,
and scale-invariant critical `L^{p*}` and `L^p` gradient integrals.

Second moments, the critical dimension threshold `n = 3p - 2`, exterior tail bounds, and local
subcritical decay estimates are developed in
`PaperLib.Analysis.Sobolev.SharpEuclidean.Moments`.

## Main declarations

* `TauCeti.sobolevConjugate`: critical Sobolev exponent `p* = n p / (n - p)`.
* `TauCeti.talentiRaw`, `TauCeti.talentiNormConst`, `TauCeti.sharpSobolevConst`:
  unnormalized radial profile, `L^{p*}` constant, and sharp Sobolev constant `S_{n,p}`.
* `TauCeti.talentiProfile`, `TauCeti.talentiBubble`:
  normalized Talenti profile and translated/dilated bubble family on `EuclideanSpace ℝ (Fin n)`.
* `TauCeti.integral_norm_comp`, `TauCeti.integral_rpow_mul_one_add_rpow_neg`,
  `TauCeti.integral_norm_rpow_mul_one_add_rpow_neg`:
  polar integration on `ℝⁿ` and power-substituted Euler Beta integrals.
* `TauCeti.contDiff_talentiProfile`, `TauCeti.fderiv_talentiProfile`,
  `TauCeti.norm_fderiv_talentiProfile`, `TauCeti.norm_fderiv_talentiBubble_le`:
  global `C¹` regularity, explicit Fréchet derivative, and pointwise radial gradient bound.
* `TauCeti.integral_talentiProfile_rpow_sobolevConjugate`,
  `TauCeti.integral_norm_fderiv_talentiProfile_rpow`,
  `TauCeti.integral_talentiBubble_rpow_sobolevConjugate`,
  `TauCeti.integral_norm_fderiv_talentiBubble_rpow`:
  unit `L^{p*}` mass, exact `L^p` gradient energy `S_{n,p}^{-p}`, and scale invariance.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set Topology

/-! ### 1. Critical Sobolev exponent -/

/-- The critical Sobolev exponent `p* = n p / (n - p)` in dimension `n`. -/
def sobolevConjugate (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p / ((n : ℝ) - p)

/-- Unfolding lemma for `TauCeti.sobolevConjugate`. -/
theorem sobolevConjugate_def (n : ℕ) (p : ℝ) :
    sobolevConjugate n p = (n : ℝ) * p / ((n : ℝ) - p) := rfl

@[simp, grind =]
theorem sobolevConjugate_zero_left (p : ℝ) : sobolevConjugate 0 p = 0 := by
  simp [sobolevConjugate_def]

@[simp, grind =]
theorem sobolevConjugate_zero_right (n : ℕ) : sobolevConjugate n 0 = 0 := by
  simp [sobolevConjugate_def]

/-- For `0 < p < n`, `0 < sobolevConjugate n p`. -/
theorem sobolevConjugate_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    0 < sobolevConjugate n p :=
  div_pos (mul_pos (hp.trans hpn) hp) (sub_pos.mpr hpn)

/-- For `0 < p < n`, `p < sobolevConjugate n p`. -/
theorem lt_sobolevConjugate {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    p < sobolevConjugate n p := by
  rw [sobolevConjugate_def, lt_div_iff₀ (sub_pos.mpr hpn)]; nlinarith [sq_pos_of_pos hp]

/-- For `1 < p < n`, `1 < sobolevConjugate n p`. -/
theorem one_lt_sobolevConjugate {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    1 < sobolevConjugate n p :=
  hp.trans (lt_sobolevConjugate (zero_lt_one.trans hp) hpn)

/-- Sobolev conjugate reciprocal identity `1 / p* + 1 / n = 1 / p` for `0 < p < n`. -/
theorem one_div_sobolevConjugate_add_one_div {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    1 / sobolevConjugate n p + 1 / (n : ℝ) = 1 / p := by
  have hn : (0 : ℝ) < n := hp.trans hpn
  have hsub : (0 : ℝ) < n - p := sub_pos.mpr hpn
  rw [sobolevConjugate_def]; field_simp; ring

/-- Ratio identity `p* / p = n / (n - p)` for `p ≠ 0`. -/
@[simp, grind =]
theorem sobolevConjugate_div_self (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    sobolevConjugate n p / p = (n : ℝ) / ((n : ℝ) - p) := by
  rw [sobolevConjugate_def, mul_div_right_comm, mul_div_cancel_right₀ _ hp]

/-- Product identity `((n - p) / p) * p* = n` for `p ≠ 0` and `p < n`. -/
theorem sub_div_mul_sobolevConjugate {n : ℕ} {p : ℝ} (hp : p ≠ 0) (hpn : p < n) :
    ((n : ℝ) - p) / p * sobolevConjugate n p = n := by
  have hsub : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  rw [sobolevConjugate_def]; field_simp

/-- `2 < sobolevConjugate n p` holds iff `2 * n / (n + 2) < p` when `p < n`. -/
theorem two_lt_sobolevConjugate_iff {n : ℕ} {p : ℝ} (hpn : p < n) :
    2 < sobolevConjugate n p ↔ 2 * (n : ℝ) / ((n : ℝ) + 2) < p := by
  rw [sobolevConjugate_def, lt_div_iff₀ (sub_pos.mpr hpn), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- When `2 * n / (n + 2) < p` and `p < n`, `2 < sobolevConjugate n p`. -/
theorem two_lt_sobolevConjugate {n : ℕ} {p : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n) :
    2 < sobolevConjugate n p :=
  (two_lt_sobolevConjugate_iff hpn).mpr hp

/-! ### 2. Polar integration and radial Beta identities on `ℝⁿ` -/

/-- Sphere-to-ball normalization `n * |B(0, 1)| = |S^{n-1}|` on `EuclideanSpace ℝ (Fin n)`. -/
theorem natCast_mul_volume_real_unitBall_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      roundSphereVolume (n - 1) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  have h1 := euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at h1
  have h2 := euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin n)) hdim
  have hreal := congrArg ENNReal.toReal (h2.symm.trans h1)
  rw [ENNReal.toReal_ofReal (roundSphereVolume_pos _).le, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← measureReal_def] at hreal
  exact hreal.symm

private theorem nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- Radial integrability criterion in polar coordinates on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem integrable_norm_comp_iff {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) ↔
      IntegrableOn (fun r : ℝ ↦ g r * r ^ (n - 1)) (Ioi 0) := by
  have := nontrivial_euclideanSpace hn
  rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) (f := g),
    finrank_euclideanSpace_fin]
  exact integrableOn_congr_fun (fun r _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi

/-- Exact radial integration formula on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`):
`∫ y, g ‖y‖ = |S^{n-1}| * ∫_{0}^∞ g(r) r^{n-1} dr`. -/
theorem integral_norm_comp {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n), g ‖y‖ =
      roundSphereVolume (n - 1) * ∫ r in Ioi (0 : ℝ), g r * r ^ (n - 1) := by
  have := nontrivial_euclideanSpace hn
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) g,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    natCast_mul_volume_real_unitBall_eq_roundSphereVolume hn]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Radial integrability on `ball 0 R` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem integrableOn_ball_norm_comp_iff {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {R : ℝ} :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) (ball 0 R) ↔
      IntegrableOn (fun r : ℝ ↦ g r * r ^ (n - 1)) (Ioo 0 R) := by
  have := nontrivial_euclideanSpace hn
  rw [integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) (f := g),
    finrank_euclideanSpace_fin]
  exact integrableOn_congr_fun (fun r _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioo

/-- Exact radial integration formula on `ball 0 R` (`1 ≤ n`). -/
theorem setIntegral_ball_norm_comp {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) (R : ℝ) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R, g ‖y‖ =
      roundSphereVolume (n - 1) * ∫ r in Ioo (0 : ℝ) R, g r * r ^ (n - 1) := by
  have hind : (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun y ↦ g ‖y‖) =
      fun y ↦ (Iio R).indicator g ‖y‖ := by
    ext y; by_cases hy : ‖y‖ < R <;> simp [indicator, hy]
  rw [← integral_indicator measurableSet_ball, hind, integral_norm_comp hn]
  congr 1
  have heq : EqOn (fun r : ℝ ↦ (Iio R).indicator g r * r ^ (n - 1))
      ((Ioo 0 R).indicator fun r : ℝ ↦ g r * r ^ (n - 1)) (Ioi 0) := fun r (hr : 0 < r) ↦ by
    by_cases hrR : r < R
    · simp [indicator_of_mem, hr, hrR]
    · simp [indicator_of_notMem (mt mem_Iio.mp hrR),
        indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self]

/-- Exact radial integration formula on `{y | R ≤ ‖y‖}` (`0 < R`, `1 ≤ n`). -/
theorem setIntegral_compl_ball_norm_comp {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ y in {y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y‖}, g ‖y‖ =
      roundSphereVolume (n - 1) * ∫ r in Ioi R, g r * r ^ (n - 1) := by
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hind : ({y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y‖}).indicator (fun y ↦ g ‖y‖) =
      fun y ↦ (Ici R).indicator g ‖y‖ := by
    ext y; by_cases hy : R ≤ ‖y‖ <;> simp [indicator, hy]
  rw [← integral_indicator hmeas, hind, integral_norm_comp hn]
  congr 1
  have heq : EqOn (fun r : ℝ ↦ (Ici R).indicator g r * r ^ (n - 1))
      ((Ici R).indicator fun r : ℝ ↦ g r * r ^ (n - 1)) (Ioi 0) := fun r _ ↦ by
    by_cases hrR : R ≤ r <;> simp [indicator, hrR]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (fun r hr ↦ hR.trans_le hr), integral_Ici_eq_integral_Ioi]

/-- Power-substituted Euler second Beta integral: for `0 < q`, `0 < σ`, and `σ / q < τ`,
`r ↦ r ^ (σ - 1) * (1 + r ^ q) ^ (-τ)` integrates on `(0, ∞)` to `q⁻¹ * B(σ / q, τ - σ / q)`. -/
theorem integral_rpow_mul_one_add_rpow_neg {q σ τ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (hτ : σ / q < τ) :
    ∫ r in Ioi (0 : ℝ), r ^ (σ - 1) * (1 + r ^ q) ^ (-τ) =
      q⁻¹ * beta (σ / q) (τ - σ / q) := by
  set a := σ / q
  set b := τ - σ / q
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) hq
  rw [integral_rpow_mul_one_add_rpow (div_pos hσ hq) (sub_pos.mpr hτ)] at hsub
  rw [← hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hpow : r ^ (q - 1) * (r ^ q) ^ (a - 1) = r ^ (σ - 1) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 1; dsimp [a]; field_simp [hq.ne']; ring
  have hab : -(a + b) = -τ := by dsimp [a, b]; ring
  simp only [smul_eq_mul, hab, ← hpow]; field_simp [hq.ne']

/-- Integrability of `r ^ (σ - 1) * (1 + r ^ q) ^ (-τ)` on `(0, ∞)` when `0 < q`, `0 < σ`, and
`σ / q < τ`. -/
theorem integrableOn_rpow_mul_one_add_rpow_neg {q σ τ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (hτ : σ / q < τ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (σ - 1) * (1 + r ^ q) ^ (-τ)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rpow_mul_one_add_rpow_neg hq hσ hτ]
  have hb := beta_pos (div_pos hσ hq) (sub_pos.mpr hτ)
  positivity

/-- Radial Beta integrability on `EuclideanSpace ℝ (Fin n)`:
`y ↦ ‖y‖ ^ θ * (1 + ‖y‖ ^ q) ^ (-τ)` is integrable when `1 ≤ n`, `0 < q`, `0 < n + θ`, and
`(n + θ) / q < τ`. -/
theorem integrable_norm_rpow_mul_one_add_rpow_neg {n : ℕ} {θ q τ : ℝ} (hn : 1 ≤ n)
    (hq : 0 < q) (hσ : 0 < (n : ℝ) + θ) (hτ : ((n : ℝ) + θ) / q < τ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ θ * (1 + ‖y‖ ^ q) ^ (-τ)) := by
  refine (integrable_norm_comp_iff hn
    (g := fun r ↦ r ^ θ * (1 + r ^ q) ^ (-τ))).mpr
      ((integrableOn_rpow_mul_one_add_rpow_neg hq hσ hτ).congr_fun (fun r (hr : 0 < r) ↦ ?_)
        measurableSet_Ioi)
  dsimp only
  rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
    show r ^ θ * (1 + r ^ q) ^ (-τ) * r ^ ((n : ℝ) - 1) =
      (r ^ θ * r ^ ((n : ℝ) - 1)) * (1 + r ^ q) ^ (-τ) by ring,
    ← Real.rpow_add hr, show θ + ((n : ℝ) - 1) = (n : ℝ) + θ - 1 by ring]

/-- Exact radial Beta integral on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 < q`, `0 < n + θ`,
`(n + θ) / q < τ`). -/
theorem integral_norm_rpow_mul_one_add_rpow_neg {n : ℕ} {θ q τ : ℝ} (hn : 1 ≤ n)
    (hq : 0 < q) (hσ : 0 < (n : ℝ) + θ) (hτ : ((n : ℝ) + θ) / q < τ) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ θ * (1 + ‖y‖ ^ q) ^ (-τ) =
      roundSphereVolume (n - 1) * q⁻¹ * beta (((n : ℝ) + θ) / q) (τ - ((n : ℝ) + θ) / q) := by
  rw [integral_norm_comp hn (fun r ↦ r ^ θ * (1 + r ^ q) ^ (-τ))]
  have heq : EqOn (fun r : ℝ ↦ r ^ θ * (1 + r ^ q) ^ (-τ) * r ^ (n - 1))
      (fun r : ℝ ↦ r ^ ((n : ℝ) + θ - 1) * (1 + r ^ q) ^ (-τ)) (Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only
    rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one,
      show r ^ θ * (1 + r ^ q) ^ (-τ) * r ^ ((n : ℝ) - 1) =
        (r ^ θ * r ^ ((n : ℝ) - 1)) * (1 + r ^ q) ^ (-τ) by ring,
      ← Real.rpow_add hr, show θ + ((n : ℝ) - 1) = (n : ℝ) + θ - 1 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_rpow_mul_one_add_rpow_neg hq hσ hτ, mul_assoc]

/-! ### 3. Unnormalized Talenti profile, normalization constant, and sharp Sobolev constant -/

/-- The unnormalized radial Talenti profile
`w_{n,p}(r) = (1 + r ^ (p / (p - 1))) ^ (-(n - p) / p)`. -/
def talentiRaw (n : ℕ) (p r : ℝ) : ℝ := (1 + r ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)

/-- Unfolding lemma for `TauCeti.talentiRaw`. -/
theorem talentiRaw_def (n : ℕ) (p r : ℝ) :
    talentiRaw n p r = (1 + r ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) := rfl

@[simp, grind =]
theorem talentiRaw_zero_right (n : ℕ) {p : ℝ} (hp : 1 < p) : talentiRaw n p 0 = 1 := by
  rw [talentiRaw_def, Real.zero_rpow (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)).ne',
    add_zero, Real.one_rpow]

/-- Positivity of `talentiRaw n p r` for `0 ≤ r`. -/
theorem talentiRaw_pos (n : ℕ) (p : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 < talentiRaw n p r :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr _)) _

/-- Nonnegativity of `talentiRaw n p r` for `0 ≤ r`. -/
theorem talentiRaw_nonneg (n : ℕ) (p : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ talentiRaw n p r :=
  (talentiRaw_pos n p hr).le

/-- Upper bound `talentiRaw n p r ≤ 1` for `0 ≤ r` and `0 < p ≤ n`. -/
theorem talentiRaw_le_one {n : ℕ} {p r : ℝ} (hp : 0 < p) (hpn : p ≤ n) (hr : 0 ≤ r) :
    talentiRaw n p r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Real.rpow_nonneg hr _))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hpn)) hp.le)

private def talentiMassFactor (n : ℕ) (p : ℝ) : ℝ :=
  roundSphereVolume (n - 1) * ((p - 1) / p) * beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)

private theorem talentiMassFactor_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < talentiMassFactor n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hb := beta_pos (div_pos (mul_pos hn0 hp1) hp0) (div_pos hn0 hp0)
  have hs := roundSphereVolume_pos (n - 1)
  dsimp [talentiMassFactor]; positivity

/-- The `L^{p*}`-normalization constant `κ_{n,p}` of the Talenti extremal profile. -/
def talentiNormConst (n : ℕ) (p : ℝ) : ℝ :=
  (roundSphereVolume (n - 1) * ((p - 1) / p) *
    beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)) ^ (-((n : ℝ) - p) / ((n : ℝ) * p))

/-- Unfolding lemma for `TauCeti.talentiNormConst`. -/
theorem talentiNormConst_def (n : ℕ) (p : ℝ) :
    talentiNormConst n p =
      (roundSphereVolume (n - 1) * ((p - 1) / p) *
        beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)) ^ (-((n : ℝ) - p) / ((n : ℝ) * p)) := rfl

/-- Strict positivity of `talentiNormConst n p` for `1 < p < n`. -/
theorem talentiNormConst_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < talentiNormConst n p :=
  Real.rpow_pos_of_pos (talentiMassFactor_pos hp hpn) _

/-- The sharp Euclidean `W^{1,p}` Sobolev constant `S_{n,p}` (Aubin 1976, Talenti 1976). -/
def sharpSobolevConst (n : ℕ) (p : ℝ) : ℝ :=
  (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p) *
    (roundSphereVolume (n - 1) * ((p - 1) / p) *
      beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)) ^ (-(1 / (n : ℝ)))

/-- Unfolding lemma for `TauCeti.sharpSobolevConst`. -/
theorem sharpSobolevConst_def (n : ℕ) (p : ℝ) :
    sharpSobolevConst n p =
      (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p) *
        (roundSphereVolume (n - 1) * ((p - 1) / p) *
          beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)) ^ (-(1 / (n : ℝ))) := rfl

/-- Strict positivity of `sharpSobolevConst n p` for `1 < p < n`. -/
theorem sharpSobolevConst_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < sharpSobolevConst n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hM := talentiMassFactor_pos hp hpn
  rw [sharpSobolevConst_def]
  change 0 < (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p) *
    talentiMassFactor n p ^ (-(1 / (n : ℝ)))
  positivity

/-- Algebraic relation between `sharpSobolevConst` and `talentiNormConst` (`1 < p < n`). -/
theorem sharpSobolevConst_rpow_mul_normConst_rpow {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    sharpSobolevConst n p ^ p * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p =
      (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) * talentiNormConst n p ^ sobolevConjugate n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  set M := talentiMassFactor n p
  have hM : 0 < M := talentiMassFactor_pos hp hpn
  have hκp : talentiNormConst n p ^ sobolevConjugate n p = M ^ (-1 : ℝ) := by
    rw [talentiNormConst_def]
    change (M ^ (-((n : ℝ) - p) / ((n : ℝ) * p))) ^ sobolevConjugate n p = M ^ (-1 : ℝ)
    rw [← Real.rpow_mul hM.le]; congr 1; rw [sobolevConjugate_def]; field_simp
  rw [hκp, sharpSobolevConst_def]
  change ((p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p) *
    M ^ (-(1 / (n : ℝ)))) ^ p * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p = _
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (talentiNormConst_pos hp hpn).le (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hM.le, talentiNormConst_def]
  change ((p - 1) / ((n : ℝ) - p)) ^ p *
      (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p * p) * M ^ (-(1 / (n : ℝ)) * p) *
      ((M ^ (-((n : ℝ) - p) / ((n : ℝ) * p))) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p) =
    ((n : ℝ) - p) / ((n : ℝ) * (p - 1)) * M ^ (-1 : ℝ)
  rw [← Real.rpow_mul hM.le]
  have he1 : ((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / (p - 1)) = 1 by field_simp, Real.one_rpow]
  have he3 : M ^ (-(1 / (n : ℝ)) * p) * M ^ (-((n : ℝ) - p) / ((n : ℝ) * p) * p) =
      M ^ (-1 : ℝ) := by rw [← Real.rpow_add hM]; congr 1; field_simp; ring
  calc
    ((p - 1) / ((n : ℝ) - p)) ^ p *
        (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p * p) * M ^ (-(1 / (n : ℝ)) * p) *
        (M ^ (-((n : ℝ) - p) / ((n : ℝ) * p) * p) * (((n : ℝ) - p) / (p - 1)) ^ p)
        = (((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p) *
            (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p * p) *
            (M ^ (-(1 / (n : ℝ)) * p) * M ^ (-((n : ℝ) - p) / ((n : ℝ) * p) * p)) := by ring
    _ = _ := by rw [he1, one_div_mul_cancel hp0.ne', Real.rpow_one, he3, one_mul]

/-! ### 4. Normalized Talenti profile and bubble family on `EuclideanSpace ℝ (Fin n)` -/

/-- The `L^{p*}`-normalized Talenti profile `U_{n,p}(y) = κ_{n,p} * w_{n,p}(‖y‖)`. -/
def talentiProfile {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  talentiNormConst n p * talentiRaw n p ‖y‖

/-- Unfolding lemma for `TauCeti.talentiProfile`. -/
theorem talentiProfile_def {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiProfile p y = talentiNormConst n p * talentiRaw n p ‖y‖ := rfl

@[simp, grind =]
theorem talentiProfile_zero {n : ℕ} {p : ℝ} (hp : 1 < p) :
    talentiProfile p (0 : EuclideanSpace ℝ (Fin n)) = talentiNormConst n p := by
  rw [talentiProfile_def, norm_zero, talentiRaw_zero_right n hp, mul_one]

@[simp, grind =]
theorem talentiProfile_neg {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiProfile p (-y) = talentiProfile p y := by
  rw [talentiProfile_def, talentiProfile_def, norm_neg]

/-- Strict positivity of `talentiProfile p y` for `1 < p < n`. -/
theorem talentiProfile_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < talentiProfile p y :=
  mul_pos (talentiNormConst_pos hp hpn) (talentiRaw_pos n p (norm_nonneg y))

/-- Nonnegativity of `talentiProfile p y` for `1 < p < n`. -/
theorem talentiProfile_nonneg {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ talentiProfile p y :=
  (talentiProfile_pos hp hpn y).le

/-- The translated and dilated Talenti bubble
`U_{n,p; c, λ, y₀}(y) = c * λ ^ (-(n - p) / p) * U_{n,p}(λ⁻¹ • (y - y₀))`. -/
def talentiBubble {n : ℕ} (p c lam : ℝ) (y₀ y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * lam ^ (-((n : ℝ) - p) / p) * talentiProfile p (lam⁻¹ • (y - y₀))

/-- Unfolding lemma for `TauCeti.talentiBubble`. -/
theorem talentiBubble_def {n : ℕ} (p c lam : ℝ) (y₀ y : EuclideanSpace ℝ (Fin n)) :
    talentiBubble p c lam y₀ y =
      c * lam ^ (-((n : ℝ) - p) / p) * talentiProfile p (lam⁻¹ • (y - y₀)) := rfl

@[simp, grind =]
theorem talentiBubble_zero_amp {n : ℕ} (p lam : ℝ) (y₀ y : EuclideanSpace ℝ (Fin n)) :
    talentiBubble p 0 lam y₀ y = 0 := by simp [talentiBubble_def]

@[simp, grind =]
theorem talentiBubble_one_one_zero {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiBubble p 1 1 0 y = talentiProfile p y := by simp [talentiBubble_def]

/-- Strict positivity of `talentiBubble p c lam y₀ y` when `1 < p < n`, `0 < c`, and `0 < lam`. -/
theorem talentiBubble_pos {n : ℕ} {p c lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : 0 < c) (hlam : 0 < lam) (y₀ y : EuclideanSpace ℝ (Fin n)) :
    0 < talentiBubble p c lam y₀ y :=
  mul_pos (mul_pos hc (Real.rpow_pos_of_pos hlam _)) (talentiProfile_pos hp hpn _)

/-- Nonnegativity of `talentiBubble p c lam y₀ y` when `1 < p < n`, `0 ≤ c`, and `0 < lam`. -/
theorem talentiBubble_nonneg {n : ℕ} {p c lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : 0 ≤ c) (hlam : 0 < lam) (y₀ y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ talentiBubble p c lam y₀ y :=
  mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hlam.le _)) (talentiProfile_nonneg hp hpn _)

/-! ### 5. `C¹` regularity, explicit Fréchet derivative, and pointwise gradient bound -/

private theorem one_lt_conjugate_exp {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]; linarith

/-- `talentiProfile p` is globally `C¹` on `EuclideanSpace ℝ (Fin n)` whenever `1 < p`. -/
theorem contDiff_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (talentiProfile p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hbase : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖y‖ ^ (p / (p - 1))) :=
    contDiff_const.add (contDiff_norm_rpow (one_lt_conjugate_exp hp))
  refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun y ↦ ?_)
  exact (hbase.contDiffAt (x := y)).rpow_const_of_ne
    (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)).ne'

/-- Every Talenti bubble `talentiBubble p c lam y₀` is globally `C¹` when `1 < p`. -/
theorem contDiff_talentiBubble {n : ℕ} {p : ℝ} (hp : 1 < p) (c lam : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ 1 (talentiBubble p c lam y₀) :=
  contDiff_const.mul ((contDiff_talentiProfile hp).comp
    ((contDiff_id.sub contDiff_const).const_smul lam⁻¹))

/-- Explicit `HasFDerivAt` for `talentiProfile p` at every `y : EuclideanSpace ℝ (Fin n)`
(`1 < p`). -/
theorem hasFDerivAt_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (talentiProfile p)
      ((-(talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ ((2 - p) / (p - 1)) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p))) • innerSL ℝ y) y := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hpos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖z‖ ^ (p / (p - 1)))
      ((p / (p - 1) * ‖y‖ ^ (p / (p - 1) - 2)) • innerSL ℝ y) y := by
    simpa using (hasFDerivAt_norm_rpow y (one_lt_conjugate_exp hp)).const_add 1
  have houter : HasDerivAt (fun t : ℝ ↦ talentiNormConst n p * t ^ (-((n : ℝ) - p) / p))
      (talentiNormConst n p * (-((n : ℝ) - p) / p *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p - 1)))
      (1 + ‖y‖ ^ (p / (p - 1))) := by
    simpa [mul_comm] using
      (Real.hasDerivAt_rpow_const (p := -((n : ℝ) - p) / p) (Or.inl hpos.ne')).const_mul
        (talentiNormConst n p)
  refine (houter.comp_hasFDerivAt y hinner).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]
  rw [show p / (p - 1) - 2 = (2 - p) / (p - 1) by field_simp; ring,
    show -((n : ℝ) - p) / p - 1 = -(n : ℝ) / p by field_simp; ring]
  field_simp

/-- Explicit Fréchet derivative `fderiv ℝ (talentiProfile p) y` for `1 < p`. -/
theorem fderiv_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (talentiProfile p) y =
      (-(talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ ((2 - p) / (p - 1)) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p))) • innerSL ℝ y :=
  (hasFDerivAt_talentiProfile hp y).fderiv

/-- Operator norm of `fderiv ℝ (talentiProfile p) y` when `1 < p < n`. -/
theorem norm_fderiv_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (talentiProfile p) y‖ =
      talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  have hpos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  rw [fderiv_talentiProfile hp y, norm_smul, innerSL_apply_norm]
  by_cases hy : y = 0
  · subst hy; rw [norm_zero, Real.zero_rpow (one_div_ne_zero hp1.ne')]; ring
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hpow : ‖y‖ ^ ((2 - p) / (p - 1)) * ‖y‖ = ‖y‖ ^ (1 / (p - 1)) := by
      rw [← Real.rpow_add_one hyn.ne']; congr 1; field_simp [hp1.ne']; ring
    calc
      talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ ((2 - p) / (p - 1)) *
          (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) * ‖y‖
          = talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) *
              (‖y‖ ^ ((2 - p) / (p - 1)) * ‖y‖) *
              (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by ring
      _ = _ := by rw [hpow]

/-- Explicit `HasFDerivAt` for `talentiBubble p c lam y₀` when `1 < p`. -/
theorem hasFDerivAt_talentiBubble {n : ℕ} {p : ℝ} (hp : 1 < p) (c lam : ℝ)
    (y₀ y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (talentiBubble p c lam y₀)
      ((c * lam ^ (-((n : ℝ) - p) / p) * lam⁻¹) •
        fderiv ℝ (talentiProfile p) (lam⁻¹ • (y - y₀))) y := by
  have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ lam⁻¹ • (z - y₀))
      (lam⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    HasFDerivAt.const_smul ((hasFDerivAt_id y).sub_const y₀) lam⁻¹
  have hprof := (hasFDerivAt_talentiProfile hp (lam⁻¹ • (y - y₀))).fderiv ▸
    hasFDerivAt_talentiProfile hp (lam⁻¹ • (y - y₀))
  refine ((hprof.comp y haff).const_mul (c * lam ^ (-((n : ℝ) - p) / p))).congr_fderiv ?_
  ext v; simp [mul_assoc]

/-- Norm of `fderiv ℝ (talentiBubble p c lam y₀) y` in terms of `talentiProfile p` (`0 < lam`). -/
theorem norm_fderiv_talentiBubble {n : ℕ} {p : ℝ} (hp : 1 < p) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (y₀ y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (talentiBubble p c lam y₀) y‖ =
      |c| * lam ^ (-(n : ℝ) / p) * ‖fderiv ℝ (talentiProfile p) (lam⁻¹ • (y - y₀))‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [(hasFDerivAt_talentiBubble hp c lam y₀ y).fderiv, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam _), abs_of_pos (inv_pos.mpr hlam),
    mul_assoc |c|, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam,
    show -((n : ℝ) - p) / p + -1 = -(n : ℝ) / p by field_simp [hp0.ne']; ring]

/-- Pointwise radial gradient bound for `talentiBubble`: for `1 < p < n`, `0 ≤ c`, `0 < lam`,
and `y ≠ y₀`, `‖D U(y)‖ ≤ ((n - p) / (p - 1)) * U(y) / ‖y - y₀‖`. -/
theorem norm_fderiv_talentiBubble_le {n : ℕ} {p c lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : 0 ≤ c) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ y₀) :
    ‖fderiv ℝ (talentiBubble p c lam y₀) y‖ ≤
      ((n : ℝ) - p) / (p - 1) * talentiBubble p c lam y₀ y / ‖y - y₀‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  set z := lam⁻¹ • (y - y₀)
  have hy0 : 0 < ‖y - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hzn : ‖z‖ = lam⁻¹ * ‖y - y₀‖ := by rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam.le]
  have hz0 : 0 < ‖z‖ := by rw [hzn]; positivity
  have hpos1 : 0 < 1 + ‖z‖ ^ (p / (p - 1)) := by positivity
  rw [norm_fderiv_talentiBubble hp c hlam y₀ y, abs_of_nonneg hc,
    norm_fderiv_talentiProfile hp hpn z, talentiBubble_def, talentiProfile_def, talentiRaw_def]
  have hsplit : (1 + ‖z‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
      (1 + ‖z‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) * (1 + ‖z‖ ^ (p / (p - 1)))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos1]; congr 1; field_simp [hp0.ne']; ring
  have hle_z : ‖z‖ ^ (p / (p - 1)) ≤ 1 + ‖z‖ ^ (p / (p - 1)) :=
    le_add_of_nonneg_left zero_le_one
  have hdom : ‖z‖ ^ (1 / (p - 1)) * (1 + ‖z‖ ^ (p / (p - 1)))⁻¹ ≤ ‖z‖⁻¹ :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hz0 _) hle_z)
      (Real.rpow_nonneg hz0.le _)).trans_eq <| by
      rw [← Real.rpow_neg hz0.le, ← Real.rpow_add hz0,
        show 1 / (p - 1) + -(p / (p - 1)) = -1 by field_simp [hp1.ne']; ring, Real.rpow_neg_one]
  have hzinv : lam ^ (-(n : ℝ) / p) * ‖z‖⁻¹ = lam ^ (-((n : ℝ) - p) / p) / ‖y - y₀‖ := by
    rw [hzn, mul_inv, inv_inv, ← mul_assoc, div_eq_mul_inv]
    congr 1; rw [← Real.rpow_add_one hlam.ne']; congr 1; field_simp [hp0.ne']; ring
  rw [hsplit]
  set W := (1 + ‖z‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)
  have hW : 0 ≤ W := Real.rpow_nonneg hpos1.le _
  calc
    c * lam ^ (-(n : ℝ) / p) *
        (talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖z‖ ^ (1 / (p - 1)) *
          (W * (1 + ‖z‖ ^ (p / (p - 1)))⁻¹))
        = c * talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * W *
            lam ^ (-(n : ℝ) / p) * (‖z‖ ^ (1 / (p - 1)) * (1 + ‖z‖ ^ (p / (p - 1)))⁻¹) := by ring
    _ ≤ c * talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * W *
          lam ^ (-(n : ℝ) / p) * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left hdom (by positivity)
    _ = ((n : ℝ) - p) / (p - 1) *
          (c * lam ^ (-((n : ℝ) - p) / p) * (talentiNormConst n p * W)) / ‖y - y₀‖ := by
          rw [mul_assoc _ (lam ^ (-(n : ℝ) / p)), hzinv]; ring

/-! ### 6. Exact `L^{p*}` normalization, `L^p` gradient energy, and bubble scaling -/

/-- Pointwise `p*`-th power of `talentiProfile p` (`1 < p < n`). -/
theorem talentiProfile_rpow_sobolevConjugate {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    talentiProfile p y ^ sobolevConjugate n p =
      talentiNormConst n p ^ sobolevConjugate n p *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [talentiProfile_def,
    Real.mul_rpow (talentiNormConst_pos hp hpn).le (talentiRaw_nonneg n p (norm_nonneg y)),
    talentiRaw_def,
    ← Real.rpow_mul (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)).le,
    neg_div, neg_mul, sub_div_mul_sobolevConjugate hp0.ne' hpn]

/-- Pointwise `p`-th power of `‖fderiv ℝ (talentiProfile p) y‖` (`1 < p < n`). -/
theorem norm_fderiv_talentiProfile_rpow_self {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (talentiProfile p) y‖ ^ p =
      (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p *
        (‖y‖ ^ (p / (p - 1)) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  have hbase : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  rw [norm_fderiv_talentiProfile hp hpn y,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg y) _),
    ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul hbase.le,
    show 1 / (p - 1) * p = p / (p - 1) by ring,
    show -(n : ℝ) / p * p = -(n : ℝ) by field_simp [hp0.ne'], mul_assoc]

/-- Integrability of `U_{n,p} ^ p*` on `EuclideanSpace ℝ (Fin n)` for `1 < p < n`. -/
theorem integrable_talentiProfile_rpow_sobolevConjugate {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ sobolevConjugate n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  have hτ : ((n : ℝ) + 0) / (p / (p - 1)) < n := by
    rw [add_zero, div_div_eq_mul_div, div_lt_iff₀ hp0]; nlinarith
  exact ((integrable_norm_rpow_mul_one_add_rpow_neg hn1 (div_pos hp0 (sub_pos.mpr hp))
    (by linarith) hτ).const_mul (talentiNormConst n p ^ sobolevConjugate n p)).congr
    (.of_forall fun y ↦ by
      dsimp only; rw [Real.rpow_zero, one_mul, talentiProfile_rpow_sobolevConjugate hp hpn y])

/-- Unit `L^{p*}` normalization: `∫ y, (talentiProfile p y) ^ (sobolevConjugate n p) = 1`. -/
theorem integral_talentiProfile_rpow_sobolevConjugate {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    ∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ sobolevConjugate n p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  have hq : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hτ : ((n : ℝ) + 0) / (p / (p - 1)) < n := by
    rw [add_zero, div_div_eq_mul_div, div_lt_iff₀ hp0]; nlinarith
  have h0 : ∀ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ sobolevConjugate n p =
      talentiNormConst n p ^ sobolevConjugate n p *
        (‖y‖ ^ (0 : ℝ) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ))) := fun y ↦ by
    rw [Real.rpow_zero, one_mul, talentiProfile_rpow_sobolevConjugate hp hpn y]
  simp_rw [h0, integral_const_mul,
    integral_norm_rpow_mul_one_add_rpow_neg hn1 hq (by linarith) hτ, add_zero, inv_div]
  have hb_eq : beta ((n : ℝ) / (p / (p - 1))) ((n : ℝ) - (n : ℝ) / (p / (p - 1))) =
      beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p) := by
    congr 1
    · field_simp
    · field_simp; ring
  rw [hb_eq]
  set M := talentiMassFactor n p
  have hM : 0 < M := talentiMassFactor_pos hp hpn
  rw [show talentiNormConst n p ^ sobolevConjugate n p *
      (roundSphereVolume (n - 1) * ((p - 1) / p) *
        beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)) =
      talentiNormConst n p ^ sobolevConjugate n p * M by dsimp [M, talentiMassFactor],
    talentiNormConst_def]
  change (M ^ (-((n : ℝ) - p) / ((n : ℝ) * p))) ^ sobolevConjugate n p * M = 1
  rw [← Real.rpow_mul hM.le, ← Real.rpow_add_one hM.ne']
  have hnp : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  rw [show -((n : ℝ) - p) / ((n : ℝ) * p) * sobolevConjugate n p + 1 = 0 by
    rw [sobolevConjugate_def]; field_simp; ring, Real.rpow_zero]

/-- Integrability of `‖fderiv ℝ (talentiProfile p) y‖ ^ p` on `EuclideanSpace ℝ (Fin n)` for
`1 < p < n`. -/
theorem integrable_norm_fderiv_talentiProfile_rpow {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ (talentiProfile p) y‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hτ : ((n : ℝ) + q) / q < n := by
    have h1 : ((n : ℝ) + q) / q = (n : ℝ) * (p - 1) / p + 1 := by dsimp [q]; field_simp
    have h2 : (n : ℝ) - ((n : ℝ) * (p - 1) / p + 1) = ((n : ℝ) - p) / p := by field_simp; ring
    linarith [div_pos (sub_pos.mpr hpn) hp0]
  exact ((integrable_norm_rpow_mul_one_add_rpow_neg hn1 hq (by positivity) hτ).const_mul
    ((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p)).congr
    (.of_forall fun y ↦ (norm_fderiv_talentiProfile_rpow_self hp hpn y).symm)

/-- Exact `L^p` gradient energy:
`∫ y, ‖fderiv ℝ (talentiProfile p) y‖ ^ p = (sharpSobolevConst n p) ^ (-p)` for `1 < p < n`. -/
theorem integral_norm_fderiv_talentiProfile_rpow {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (talentiProfile p) y‖ ^ p =
      sharpSobolevConst n p ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  have hsq : ((n : ℝ) + q) / q = (n : ℝ) * (p - 1) / p + 1 := by dsimp [q]; field_simp
  have htq : (n : ℝ) - ((n : ℝ) * (p - 1) / p + 1) = (n : ℝ) / p - 1 := by field_simp; ring
  have hτ : ((n : ℝ) + q) / q < n := by rw [hsq]; linarith [htq, (one_lt_div hp0).mpr hpn]
  simp_rw [norm_fderiv_talentiProfile_rpow_self hp hpn, integral_const_mul]
  rw [integral_norm_rpow_mul_one_add_rpow_neg hn1 hq (by positivity) hτ, hsq, htq]
  have ha : 0 < (n : ℝ) * (p - 1) / p := by positivity
  have hb : 1 < (n : ℝ) / p := (one_lt_div hp0).mpr hpn
  have hbeta := (div_eq_iff (beta_pos ha (zero_lt_one.trans hb)).ne').mp
    (beta_add_one_sub_one_div ha hb)
  rw [hbeta, show q⁻¹ = (p - 1) / p from inv_div p (p - 1),
    show (n : ℝ) * (p - 1) / p / ((n : ℝ) / p - 1) = (n : ℝ) * (p - 1) / ((n : ℝ) - p) by
      field_simp]
  have hSpos := sharpSobolevConst_pos hp hpn
  rw [Real.rpow_neg hSpos.le]
  apply eq_inv_of_mul_eq_one_right
  set M := talentiMassFactor n p
  have hM : 0 < M := talentiMassFactor_pos hp hpn
  have hκp : talentiNormConst n p ^ sobolevConjugate n p * M = 1 := by
    rw [talentiNormConst_def]
    change (M ^ (-((n : ℝ) - p) / ((n : ℝ) * p))) ^ sobolevConjugate n p * M = 1
    rw [← Real.rpow_mul hM.le, ← Real.rpow_add_one hM.ne',
      show -((n : ℝ) - p) / ((n : ℝ) * p) * sobolevConjugate n p + 1 = 0 by
        rw [sobolevConjugate_def]; field_simp; ring, Real.rpow_zero]
  calc
    sharpSobolevConst n p ^ p *
        ((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p *
          (roundSphereVolume (n - 1) * ((p - 1) / p) *
            ((n : ℝ) * (p - 1) / ((n : ℝ) - p) *
              beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p))))
        = (sharpSobolevConst n p ^ p *
            (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p) *
            ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) * M := by dsimp [M, talentiMassFactor]; ring
    _ = (((n : ℝ) - p) / ((n : ℝ) * (p - 1)) *
          talentiNormConst n p ^ sobolevConjugate n p) *
          ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) * M := by
          rw [sharpSobolevConst_rpow_mul_normConst_rpow hp hpn]
    _ = talentiNormConst n p ^ sobolevConjugate n p * M := by field_simp
    _ = 1 := hκp

/-- Translation-and-dilation Jacobian identity on `EuclideanSpace ℝ (Fin n)` (`0 < lam`). -/
theorem integral_comp_inv_smul_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n), F (lam⁻¹ • (y - y₀)) =
      lam ^ (n : ℝ) * ∫ z : EuclideanSpace ℝ (Fin n), F z := by
  rw [integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin n) ↦ F (lam⁻¹ • y)) y₀,
    Measure.integral_comp_inv_smul_of_nonneg volume F hlam.le,
    finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_natCast]

/-- Scaling invariance of the critical `L^{p*}` integral of `talentiBubble` (`0 ≤ c`, `0 < lam`). -/
theorem integral_talentiBubble_rpow_sobolevConjugate {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hc : 0 ≤ c) (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), talentiBubble p c lam y₀ y ^ sobolevConjugate n p =
      c ^ sobolevConjugate n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      talentiBubble p c lam y₀ y ^ sobolevConjugate n p =
        c ^ sobolevConjugate n p * lam ^ (-(n : ℝ)) *
          talentiProfile p (lam⁻¹ • (y - y₀)) ^ sobolevConjugate n p := fun y ↦ by
    rw [talentiBubble_def,
      Real.mul_rpow (mul_nonneg hc (Real.rpow_nonneg hlam.le _)) (talentiProfile_nonneg hp hpn _),
      Real.mul_rpow hc (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
      neg_div, neg_mul, sub_div_mul_sobolevConjugate hp0.ne' hpn]
  simp_rw [hpoint, integral_const_mul]
  rw [integral_comp_inv_smul_sub hlam y₀
    (fun z ↦ talentiProfile p z ^ sobolevConjugate n p),
    integral_talentiProfile_rpow_sobolevConjugate hp hpn, mul_one,
    mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Scaling invariance of the `L^p` gradient energy of `talentiBubble` (`0 ≤ c`, `0 < lam`). -/
theorem integral_norm_fderiv_talentiBubble_rpow {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hc : 0 ≤ c) (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (talentiBubble p c lam y₀) y‖ ^ p =
      c ^ p * sharpSobolevConst n p ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (talentiBubble p c lam y₀) y‖ ^ p =
        c ^ p * lam ^ (-(n : ℝ)) *
          ‖fderiv ℝ (talentiProfile p) (lam⁻¹ • (y - y₀))‖ ^ p := fun y ↦ by
    rw [norm_fderiv_talentiBubble hp c hlam y₀ y, abs_of_nonneg hc,
      Real.mul_rpow (mul_nonneg hc (Real.rpow_nonneg hlam.le _)) (norm_nonneg _),
      Real.mul_rpow hc (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
      show -(n : ℝ) / p * p = -(n : ℝ) by field_simp [hp0.ne']]
  simp_rw [hpoint, integral_const_mul]
  rw [integral_comp_inv_smul_sub hlam y₀ (fun z ↦ ‖fderiv ℝ (talentiProfile p) z‖ ^ p),
    integral_norm_fderiv_talentiProfile_rpow hp hpn,
    ← mul_assoc (c ^ p * lam ^ (-(n : ℝ))), mul_assoc (c ^ p),
    ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, mul_one]

/-! ### 7. Concrete `[Nontrivial]` non-vacuity witness -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` at `p = 2`: normalized unit `L^6` integral
and exact `L^2` gradient integral `(sharpSobolevConst 3 2) ^ (-2)`. -/
theorem talentiProfile_fin_three_two_spec :
    sobolevConjugate 3 2 = 6 ∧
    (∫ y : EuclideanSpace ℝ (Fin 3), talentiProfile 2 y ^ (6 : ℝ)) = 1 ∧
    (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (talentiProfile 2) y‖ ^ (2 : ℝ)) =
      sharpSobolevConst 3 2 ^ (-2 : ℝ) := by
  have h6 : sobolevConjugate 3 2 = 6 := by norm_num [sobolevConjugate_def]
  exact ⟨h6, h6 ▸ integral_talentiProfile_rpow_sobolevConjugate (by norm_num) (by norm_num),
    integral_norm_fderiv_talentiProfile_rpow (by norm_num) (by norm_num)⟩

end TauCeti
