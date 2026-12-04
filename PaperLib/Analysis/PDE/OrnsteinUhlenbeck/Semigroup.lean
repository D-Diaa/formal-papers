module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Ornstein–Uhlenbeck Semigroup on `GaussianWeightedSpace`

The Ornstein–Uhlenbeck semigroup `\mathcal{S}(s)` on `ℝ^N` (`EuclideanSpace ℝ (Fin N)`) and its
mapping, conjugation, continuity, spectral-gap, and optimality properties on
`GaussianWeightedSpace`.

## Main declarations

* `TauCeti.PDE.mehlerKernel`: Mehler kernel `K_ω(y, x)`, positivity, mass-one property,
  weighted decay bounds, and identification with `TauCeti.heatKernel (1 - ω ^ 2) (y - ω • x)`.
* `TauCeti.PDE.ouSemigroupFun`: pointwise Ornstein–Uhlenbeck semigroup `S(s) f`, conjugation
  identity `ouSemigroupFun_conj`, positivity, mass preservation, Gaussian invariance, and semigroup
  property `ouSemigroupFun_add`.
* `TauCeti.PDE.ouSemigroupL`: bundled continuous linear map `X_{θ₁} →L[ℝ] X_θ` for
  `0 < θ ≤ θ₁ < 1` and `0 ≤ s`, with operator-norm bound `norm_ouSemigroupL_le`, projection
  commutation identities, and weight-loss strong continuity `continuousOn_ouSemigroupL`.
* `TauCeti.PDE.exists_ouSemigroup_spectralGap`,
  `TauCeti.PDE.exists_ouSemigroup_spectralGap_twoWeight`, `TauCeti.PDE.ouSpectralGapConst`:
  exponential spectral gap on `Q(X_θ)` and `Q(X_{θ₁})` with extracted positive constant.
* `TauCeti.PDE.ouGaussianDeriv`, `TauCeti.PDE.ouGaussianDerivX`,
  `TauCeti.PDE.ouSemigroupFun_ouGaussianDeriv`: sharpness of the spectral-gap exponent `1 / 2`
  via the first-order Hermite eigenfunctions `∂_{y_i} ρ`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Real Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### Part 1: Mehler kernel `mehlerKernel` and helper lemmas -/

section MehlerKernel

/-- The Mehler kernel `K_ω(y, x) = (4π(1 - ω²))^(-N/2) exp(-‖y - ω • x‖² / (4(1 - ω²)))`
on `ℝ^N`. Meaningful for `|ω| < 1`. -/
def mehlerKernel (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
    Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)))

/-- Defining formula for `mehlerKernel`. -/
theorem mehlerKernel_def (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    mehlerKernel N w y x =
      (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
        Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2))) := by rfl

/-- Identification of the Mehler kernel with the heat kernel:
`K_ω(y, x) = TauCeti.heatKernel (1 - ω²) (y - ω • x)`. -/
theorem mehlerKernel_eq_heatKernel {N : ℕ} (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    mehlerKernel N w y x = TauCeti.heatKernel (1 - w ^ 2) (y - w • x) := by
  rw [mehlerKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

private theorem one_sub_sq_pos {w : ℝ} (hw : |w| < 1) : 0 < 1 - w ^ 2 := by
  have : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
  linarith

private theorem abs_exp_neg_half_lt_one {s : ℝ} (hs : 0 < s) : |Real.exp (-s / 2)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith

private theorem integrable_exp_neg_div_four {N : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-θ * ‖x‖ ^ 2 / 4)) := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-θ * ‖x‖ ^ 2 / 4)) =
      fun x ↦ Real.exp (-(θ / 4) * ‖x‖ ^ 2) := funext fun x ↦ by congr 1; ring
  rw [h1]; exact integrable_exp_neg_mul_norm_sq (by positivity)

private theorem mul_exp_neg_le {c t : ℝ} (hc : 0 < c) : t * Real.exp (-c * t) ≤ 1 / c := by
  have h1 : c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
  have h2 := (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero])
  rw [le_div_iff₀ hc]; linarith

/-- Strict positivity of the Mehler kernel for `|ω| < 1`. -/
theorem mehlerKernel_pos {N : ℕ} {w : ℝ} (hw : |w| < 1) (y x : EuclideanSpace ℝ (Fin N)) :
    0 < mehlerKernel N w y x := by
  rw [mehlerKernel_eq_heatKernel]; exact TauCeti.heatKernel_pos (one_sub_sq_pos hw) (y - w • x)

/-- At `ω = 0`, the Mehler kernel reduces to the normalized Gaussian `ouGaussian`. -/
@[simp]
theorem mehlerKernel_zero_eq_ouGaussian (N : ℕ) (y x : EuclideanSpace ℝ (Fin N)) :
    mehlerKernel N 0 y x = ouGaussian N y := by simp [mehlerKernel_def, ouGaussian_def]

/-- Total integral of the Mehler kernel in the left variable `y` equals `1` for `|ω| < 1`. -/
theorem integral_mehlerKernel_left {N : ℕ} {w : ℝ} (hw : |w| < 1) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y, mehlerKernel N w y x = 1 := by
  simp_rw [mehlerKernel_eq_heatKernel]
  rw [integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin N) ↦
    TauCeti.heatKernel (1 - w ^ 2) y) (w • x), TauCeti.integral_heatKernel (one_sub_sq_pos hw)]

/-- Continuity of `x ↦ mehlerKernel N w y x` for fixed `w` and `y`. -/
theorem continuous_mehlerKernel_right {N : ℕ} (w : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun x ↦ mehlerKernel N w y x) := by
  simp_rw [mehlerKernel_eq_heatKernel]
  exact (TauCeti.contDiff_heatKernel (k := 0) (1 - w ^ 2)).continuous.comp (by fun_prop)

/-- Continuity of `y ↦ mehlerKernel N w y x` for fixed `w` and `x`. -/
theorem continuous_mehlerKernel_left {N : ℕ} (w : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun y ↦ mehlerKernel N w y x) := by
  simp_rw [mehlerKernel_eq_heatKernel]
  exact (TauCeti.contDiff_heatKernel (k := 0) (1 - w ^ 2)).continuous.comp (by fun_prop)

/-- Integrability of `x ↦ mehlerKernel N ω y x * f x` for `|ω| < 1` and `f ∈ X_θ` (`0 < θ`). -/
theorem integrable_mehlerKernel_mul {N : ℕ} {w θ : ℝ} (hw : |w| < 1) (hθ : 0 < θ)
    (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ mehlerKernel N w y x * f x) := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) * ‖f‖) *
        Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - θ * ‖x‖ ^ 2 / 4)) :=
    (@integrable_gaussian_shifted N w _ _ (one_sub_sq_pos hw) hθ y).const_mul _
  refine hdom.mono' ((continuous_mehlerKernel_right w y).mul f.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mehlerKernel_pos hw y x)]
  refine (mul_le_mul_of_nonneg_left (f.abs_apply_le x) (mehlerKernel_pos hw y x).le).trans_eq ?_
  rw [mehlerKernel_def, show -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - θ * ‖x‖ ^ 2 / 4 =
    -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) + -θ * ‖x‖ ^ 2 / 4 by ring, Real.exp_add]; ring

/-- Weighted integral of the Mehler kernel against `exp(-γ ‖x‖² / 4)`. -/
theorem integral_mehlerKernel_mul_exp {N : ℕ} {w γ : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hγ : 0 < γ) (y : EuclideanSpace ℝ (Fin N)) :
    ∫ x, mehlerKernel N w y x * Real.exp (-γ * ‖x‖ ^ 2 / 4) =
      (γ + (1 - γ) * w ^ 2) ^ (-(N : ℝ) / 2) *
        Real.exp (-γ * ‖y‖ ^ 2 / (4 * (γ + (1 - γ) * w ^ 2))) := by
  have hfun : (fun x ↦ mehlerKernel N w y x * Real.exp (-γ * ‖x‖ ^ 2 / 4)) =
      fun x ↦ (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
        Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - γ * ‖x‖ ^ 2 / 4) := funext fun x ↦ by
    rw [mehlerKernel_def, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfun, integral_const_mul]; exact integral_gaussian_mehler hw0 hw1 hγ y

end MehlerKernel

/-! ### Part 2: Pointwise Ornstein–Uhlenbeck semigroup `ouSemigroupFun` -/

section OuSemigroupFun

/-- Pointwise Ornstein–Uhlenbeck semigroup `(\mathcal{S}(s) f)(y)` on `ℝ^N`:
`f y` for `s ≤ 0`, and `∫ x, mehlerKernel N (exp (-s / 2)) y x * f x` for `s > 0`. -/
def ouSemigroupFun {N : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if s ≤ 0 then f y else ∫ x, mehlerKernel N (Real.exp (-s / 2)) y x * f x

theorem ouSemigroupFun_of_nonpos {N : ℕ} {s : ℝ} (hs : s ≤ 0)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun s f y = f y := ite_eq_left hs

@[simp]
theorem ouSemigroupFun_zero {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ouSemigroupFun 0 f y = f y :=
  ouSemigroupFun_of_nonpos le_rfl f y

@[simp]
theorem ouSemigroupFun_zero_fun {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    ouSemigroupFun 0 f = f := funext fun y ↦ ouSemigroupFun_zero f y

theorem ouSemigroupFun_of_pos {N : ℕ} {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun s f y = ∫ x, mehlerKernel N (Real.exp (-s / 2)) y x * f x :=
  ite_eq_right (not_le.mpr hs)

/-- Conjugation identity between the heat Cauchy potential and the Ornstein–Uhlenbeck semigroup:
for `0 < s < t`,
`heatCauchyPotential (fun z ↦ s^(-N/2) * h((√s)⁻¹ • z)) (t - s) x`
`= t^(-N/2) * ouSemigroupFun (log (t / s)) h ((√t)⁻¹ • x)`. -/
theorem ouSemigroupFun_conj {N : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (h : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    TauCeti.heatCauchyPotential (fun z ↦ s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • z)) (t - s) x =
      t ^ (-(N : ℝ) / 2) * ouSemigroupFun (Real.log (t / s)) h ((Real.sqrt t)⁻¹ • x) := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hlog : 0 < Real.log (t / s) := Real.log_pos ((one_lt_div hs).mpr hst)
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hw : Real.exp (-(Real.log (t / s)) / 2) = Real.sqrt (s / t) := by
    rw [show -(Real.log (t / s)) / 2 = Real.log (t / s) * (-1 / 2 : ℝ) by ring, Real.exp_mul,
      Real.exp_log (div_pos ht hs), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (div_nonneg ht.le hs.le), ← Real.inv_rpow (div_nonneg ht.le hs.le),
      inv_div, ← Real.sqrt_eq_rpow]
  have hw2 : 1 - (Real.sqrt (s / t)) ^ 2 = (t - s) / t := by
    rw [Real.sq_sqrt (div_nonneg hs.le ht.le)]; field_simp
  have hsub := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (fun z ↦ TauCeti.heatKernel (t - s) (x - z) *
      (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • z))) (Real.sqrt s)
  have hdet : |(Real.sqrt s ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))⁻¹| =
      (s ^ ((N : ℝ) / 2))⁻¹ := by
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hss _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 2; ring
  rw [TauCeti.heatCauchyPotential_eq_convolution _ hts, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hconv : (∫ z, TauCeti.heatKernel (t - s) z *
      (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • (x - z)))) =
      ∫ z, TauCeti.heatKernel (t - s) (x - z) *
        (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • z)) := by
    simpa using integral_sub_left_eq_self (fun z ↦ TauCeti.heatKernel (t - s) (x - z) *
      (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • z))) volume x
  have hsub_eq : (∫ z, TauCeti.heatKernel (t - s) (x - z) *
      (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • z))) =
      s ^ ((N : ℝ) / 2) * ∫ ξ, TauCeti.heatKernel (t - s) (x - Real.sqrt s • ξ) *
        (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • (Real.sqrt s • ξ))) := by
    rw [hsub, hdet, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hconv, hsub_eq, ouSemigroupFun_of_pos hlog, hw]
  have hint : (fun ξ : EuclideanSpace ℝ (Fin N) ↦
      TauCeti.heatKernel (t - s) (x - Real.sqrt s • ξ) *
        (s ^ (-(N : ℝ) / 2) * h ((Real.sqrt s)⁻¹ • (Real.sqrt s • ξ)))) =
      fun ξ ↦ (t ^ (-(N : ℝ) / 2) * s ^ (-(N : ℝ) / 2)) *
        (mehlerKernel N (Real.sqrt (s / t)) ((Real.sqrt t)⁻¹ • x) ξ * h ξ) := funext fun ξ ↦ by
    rw [smul_smul, inv_mul_cancel₀ hss.ne', one_smul]
    have hsc := TauCeti.heatKernel_mul_eq_mul_heatKernel_smul (s := (t - s) / t) ht.le
      (x - Real.sqrt s • ξ)
    have hpt : (Real.sqrt t)⁻¹ ^ N = t ^ (-(N : ℝ) / 2) := by
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        ← Real.rpow_neg ht.le]; congr 1; ring
    rw [mul_div_cancel₀ _ ht.ne', finrank_euclideanSpace_fin, hpt, smul_sub, smul_smul,
      show (Real.sqrt t)⁻¹ * Real.sqrt s = Real.sqrt (s / t) by
        rw [Real.sqrt_div hs.le, div_eq_inv_mul], ← hw2, ← mehlerKernel_eq_heatKernel] at hsc
    rw [hsc]; ring
  rw [hint, integral_const_mul, ← mul_assoc]
  congr 1; rw [neg_div, Real.rpow_neg hs.le]; field_simp

/-- Nonnegativity preservation of `ouSemigroupFun`. -/
theorem ouSemigroupFun_nonneg {N : ℕ} {s : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (y : EuclideanSpace ℝ (Fin N)) : 0 ≤ ouSemigroupFun s f y := by
  by_cases hs : s ≤ 0
  · rw [ouSemigroupFun_of_nonpos hs]; exact hf y
  · push Not at hs; rw [ouSemigroupFun_of_pos hs]
    exact integral_nonneg fun x ↦
      mul_nonneg (mehlerKernel_pos (abs_exp_neg_half_lt_one hs) y x).le (hf x)

/-- Strict positivity of `ouSemigroupFun s f` for `s > 0` when `f ≥ 0` is continuous, integrable
against the Mehler kernel, and `f x₀ > 0` at some point `x₀`. -/
theorem ouSemigroupFun_pos_of_nonneg_of_ne_zero {N : ℕ} {s : ℝ} (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint : ∀ y, Integrable (fun x ↦ mehlerKernel N (Real.exp (-s / 2)) y x * f x))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : 0 < f x₀) (y : EuclideanSpace ℝ (Fin N)) :
    0 < ouSemigroupFun s f y := by
  rw [ouSemigroupFun_of_pos hs]
  have hw := abs_exp_neg_half_lt_one hs
  exact (integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (mehlerKernel_pos hw y x).le (hf_nonneg x)) (hint y)).mpr <|
    ((continuous_mehlerKernel_right _ y).mul hf_cont).isOpen_support.measure_pos volume
      ⟨x₀, by
        simp only [Function.mem_support, ne_eq]
        exact (mul_pos (mehlerKernel_pos hw y x₀) hx₀).ne'⟩

/-- Invariance of the normalized Gaussian `ouGaussian N` under `ouSemigroupFun`. -/
theorem ouSemigroupFun_ouGaussian {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun s (ouGaussian N) y = ouGaussian N y := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · exact ouSemigroupFun_zero _ _
  · rw [ouSemigroupFun_of_pos hs']
    have hfun : (fun x ↦ mehlerKernel N (Real.exp (-s / 2)) y x * ouGaussian N x) =
        fun x ↦ (4 * Real.pi) ^ (-(N : ℝ) / 2) *
          (mehlerKernel N (Real.exp (-s / 2)) y x * Real.exp (-1 * ‖x‖ ^ 2 / 4)) :=
      funext fun x ↦ by
        rw [ouGaussian_def, show -1 * ‖x‖ ^ 2 / 4 = -‖x‖ ^ 2 / 4 by ring]; ring
    rw [hfun, integral_const_mul, integral_mehlerKernel_mul_exp (Real.exp_pos _).le
      (by rw [Real.exp_lt_one_iff]; linarith) one_pos y]
    simp only [sub_self, zero_mul, add_zero, Real.one_rpow, one_mul, mul_one, ouGaussian_def]
    congr 2; ring

private theorem integrable_prod_mehlerKernel_mul {N : ℕ} {s : ℝ} (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f) :
    Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      mehlerKernel N (Real.exp (-s / 2)) p.1 p.2 * f p.2) := by
  have hw := abs_exp_neg_half_lt_one hs
  have hb : 0 < 1 - (Real.exp (-s / 2)) ^ 2 := one_sub_sq_pos hw
  have hK : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      mehlerKernel N (Real.exp (-s / 2)) p.1 p.2) := by
    simp_rw [mehlerKernel_eq_heatKernel]
    exact (TauCeti.contDiff_heatKernel (k := 0) _).continuous.comp (by fun_prop)
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        mehlerKernel N (Real.exp (-s / 2)) p.1 p.2 * f p.2) (volume.prod volume) :=
    hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · simp_rw [mehlerKernel_eq_heatKernel]
    exact ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin N)) hb).comp_sub_right
      (Real.exp (-s / 2) • x)).mul_const (f x)
  · have hnorm : (fun x ↦ ∫ y, ‖mehlerKernel N (Real.exp (-s / 2)) y x * f x‖) = fun x ↦ |f x| :=
      funext fun x ↦ by
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mehlerKernel_pos hw _ x)]
        rw [integral_mul_const, integral_mehlerKernel_left hw x, one_mul]
    rw [hnorm]; exact hf.abs

/-- Preservation of total integral by `ouSemigroupFun`. -/
theorem integral_ouSemigroupFun {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f) :
    ∫ y, ouSemigroupFun s f y = ∫ x, f x := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [ouSemigroupFun_zero]
  · simp_rw [ouSemigroupFun_of_pos hs']
    rw [integral_integral_swap (integrable_prod_mehlerKernel_mul hs' hf)]
    simp_rw [integral_mul_const, integral_mehlerKernel_left (abs_exp_neg_half_lt_one hs'), one_mul]

/-- Semigroup property for `ouSemigroupFun` on integrable functions `f`. -/
theorem ouSemigroupFun_add {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun (s₁ + s₂) f y = ouSemigroupFun s₁ (ouSemigroupFun s₂ f) y := by
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
  · simp
  rcases eq_or_lt_of_le hs₂ with rfl | hs₂'
  · simp
  set t₁ : ℝ := Real.exp s₂
  set t₂ : ℝ := Real.exp (s₁ + s₂)
  have ht₁ : 1 < t₁ := Real.one_lt_exp_iff.mpr hs₂'
  have ht₁₂ : t₁ < t₂ := Real.exp_lt_exp.mpr (by linarith)
  have h1 : 0 < t₁ - 1 := sub_pos.mpr ht₁
  have h2 : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  have hc₂ : TauCeti.heatCauchyPotential f (t₂ - 1) ((Real.sqrt t₂) • y) =
      t₂ ^ (-(N : ℝ) / 2) * ouSemigroupFun (s₁ + s₂) f y := by
    have h := ouSemigroupFun_conj one_pos (ht₁.trans ht₁₂) f ((Real.sqrt t₂) • y)
    simp only [Real.one_rpow, one_mul, Real.sqrt_one, inv_one, one_smul, div_one, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (zero_lt_one.trans (ht₁.trans ht₁₂))).ne'] at h
    simpa [t₂] using h
  have hc₁₂ : TauCeti.heatCauchyPotential (fun z ↦ t₁ ^ (-(N : ℝ) / 2) *
        ouSemigroupFun s₂ f ((Real.sqrt t₁)⁻¹ • z)) (t₂ - t₁) ((Real.sqrt t₂) • y) =
      t₂ ^ (-(N : ℝ) / 2) * ouSemigroupFun s₁ (ouSemigroupFun s₂ f) y := by
    have h := ouSemigroupFun_conj (zero_lt_one.trans ht₁) ht₁₂ (ouSemigroupFun s₂ f)
      ((Real.sqrt t₂) • y)
    rw [show Real.log (t₂ / t₁) = s₁ by simp only [t₁, t₂, ← Real.exp_sub, Real.log_exp]; ring,
      smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (zero_lt_one.trans (ht₁.trans ht₁₂))).ne',
      one_smul] at h
    exact h
  have hS₂_eq : (fun z ↦ t₁ ^ (-(N : ℝ) / 2) * ouSemigroupFun s₂ f ((Real.sqrt t₁)⁻¹ • z)) =
      TauCeti.heatCauchyPotential f (t₁ - 1) := funext fun z ↦ by
    have h := ouSemigroupFun_conj one_pos ht₁ f z
    simp only [Real.one_rpow, one_mul, Real.sqrt_one, inv_one, one_smul, div_one] at h
    simpa [t₁] using h.symm
  have hconv_id : TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential f (t₁ - 1))
      (t₂ - t₁) ((Real.sqrt t₂) • y) =
      TauCeti.heatCauchyPotential f (t₂ - 1) ((Real.sqrt t₂) • y) := by
    rw [TauCeti.heatCauchyPotential_eq_convolution _ h2,
      TauCeti.heatCauchyPotential_eq_convolution_fun _ h1,
      TauCeti.heatCauchyPotential_eq_convolution _ (sub_pos.mpr (ht₁.trans ht₁₂))]
    have h_int12 : Integrable (Function.uncurry fun x' y' : EuclideanSpace ℝ (Fin N) ↦
        TauCeti.heatKernel (t₂ - t₁) y' *
          (TauCeti.heatKernel (t₁ - 1) (x' - y') * f (Real.sqrt t₂ • y - x')))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun x' y' : EuclideanSpace ℝ (Fin N) ↦
          TauCeti.heatKernel (t₂ - t₁) y' *
            (TauCeti.heatKernel (t₁ - 1) (x' - y') * f (Real.sqrt t₂ • y - x')))
          (volume.prod volume) :=
        (((TauCeti.contDiff_heatKernel (k := 0) _).continuous.comp
            continuous_snd).aestronglyMeasurable).mul
          ((((TauCeti.contDiff_heatKernel (k := 0) _).continuous.comp
            (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
            ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume _)).comp_fst))
      refine (integrable_prod_iff' hmeas).mpr ⟨hmeas.prodMk_right.mono fun y' hm_y' ↦ ?_, ?_⟩
      · refine ((hf.comp_sub_left (Real.sqrt t₂ • y)).norm.const_mul
          (TauCeti.heatKernel (t₂ - t₁) y' * (4 * Real.pi * (t₁ - 1)) ^ (-(N : ℝ) / 2))).mono'
          hm_y' (Eventually.of_forall fun x' ↦ ?_)
        rw [Function.uncurry_apply_pair, ← mul_assoc, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos h2 y'), abs_of_pos (TauCeti.heatKernel_pos h1 _),
          ← Real.norm_eq_abs (f _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le h1 (x' - y'))
          (TauCeti.heatKernel_pos h2 y').le) (norm_nonneg _)
      · refine ((TauCeti.integrable_heatKernel h2).mul_const
            ((4 * Real.pi * (t₁ - 1)) ^ (-(N : ℝ) / 2) * ∫ x', ‖f x'‖)).mono'
          hmeas.prod_swap.norm.integral_prod_right' (Eventually.of_forall fun y' ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        change (∫ x', ‖TauCeti.heatKernel (t₂ - t₁) y' *
          (TauCeti.heatKernel (t₁ - 1) (x' - y') * f (Real.sqrt t₂ • y - x'))‖) ≤ _
        have h1' : (fun x' : EuclideanSpace ℝ (Fin N) ↦ ‖TauCeti.heatKernel (t₂ - t₁) y' *
            (TauCeti.heatKernel (t₁ - 1) (x' - y') * f (Real.sqrt t₂ • y - x'))‖) =
            fun x' ↦ TauCeti.heatKernel (t₂ - t₁) y' *
              (TauCeti.heatKernel (t₁ - 1) (x' - y') * ‖f (Real.sqrt t₂ • y - x')‖) :=
          funext fun x' ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (TauCeti.heatKernel_pos h2 y'),
              abs_of_pos (TauCeti.heatKernel_pos h1 _)]; rfl
        rw [h1', integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos h2 y').le
        have hdom : Integrable (fun x' : EuclideanSpace ℝ (Fin N) ↦
            (4 * Real.pi * (t₁ - 1)) ^ (-(N : ℝ) / 2) * ‖f (Real.sqrt t₂ • y - x')‖) :=
          (hf.comp_sub_left (Real.sqrt t₂ • y)).norm.const_mul _
        have hmeas_x : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) ↦
            TauCeti.heatKernel (t₁ - 1) (z - y') * ‖f (Real.sqrt t₂ • y - z)‖) :=
          ((TauCeti.contDiff_heatKernel (k := 0) _).continuous.comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
            (hf.comp_sub_left _).norm.aestronglyMeasurable
        refine (integral_mono (hdom.mono' hmeas_x (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos h1 _).le (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            (by simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le h1 (z - y'))
            (norm_nonneg _))) hdom fun x' ↦ mul_le_mul_of_nonneg_right
            (by simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le h1 (x' - y'))
            (norm_nonneg _)).trans_eq ?_
        rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ ‖f z‖) volume (Real.sqrt t₂ • y)]
    have hce : ∀ {r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin N) → ℝ} (_ : Integrable g),
        ∀ᵐ z : EuclideanSpace ℝ (Fin N),
          ConvolutionExistsAt (TauCeti.heatKernel r) g z (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      fun {r} hr {g} hg ↦ ae_of_all _ fun z ↦
        convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
          (TauCeti.contDiff_heatKernel (k := 0) r).continuous.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hr u).le]
            exact TauCeti.heatKernel_le hr u) hg z
    have hassoc := convolution_assoc' (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (fun a b c ↦ mul_smul a b c) (x₀ := Real.sqrt t₂ • y)
      (hce h2 (TauCeti.integrable_heatKernel h1)) (hce h1 hf) h_int12
    rw [← hassoc, TauCeti.heatKernel_convolution_heatKernel h2 h1,
      show (t₂ - t₁) + (t₁ - 1) = t₂ - 1 by ring]
  rw [hS₂_eq, hconv_id, hc₂] at hc₁₂
  exact mul_left_cancel₀ (by positivity : (0 : ℝ) < t₂ ^ (-(N : ℝ) / 2)).ne' hc₁₂

end OuSemigroupFun

/-! ### Part 3: Bundled operator `ouSemigroupL` and weight-loss continuity -/

section OuSemigroupL

private theorem ouSemigroupFun_weighted_tail_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁)
    (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun s f y| ≤
      θ₁ ^ (-(N : ℝ) / 2) * ‖f‖ * Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) := by
  have hθ₁_pos : 0 < θ₁ := hθ.trans_le hθθ₁
  have hle1 : (1 : ℝ) ≤ θ₁ ^ (-(N : ℝ) / 2) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hθ₁_pos hθ₁.le
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rcases eq_or_lt_of_le hs with rfl | hs'
  · rw [ouSemigroupFun_zero]
    calc Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y|
        = Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) * (Real.exp (θ₁ * ‖y‖ ^ 2 / 4) * |f y|) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) * (θ₁ ^ (-(N : ℝ) / 2) * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            ((f.exp_mul_abs_apply_le y).trans (le_mul_of_one_le_left (norm_nonneg f) hle1))
            (Real.exp_pos _).le
      _ = θ₁ ^ (-(N : ℝ) / 2) * ‖f‖ * Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) := by ring
  · set w : ℝ := Real.exp (-s / 2)
    have hw0 : 0 ≤ w := (Real.exp_pos _).le
    have hw1 : w < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hw_abs : |w| < 1 := abs_exp_neg_half_lt_one hs'
    set D : ℝ := θ₁ + (1 - θ₁) * w ^ 2
    have hD_ge : θ₁ ≤ D := by nlinarith [sq_nonneg w]
    have hD_le : D ≤ 1 := by
      have hw2 : w ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hD_pos : 0 < D := hθ₁_pos.trans_le hD_ge
    rw [ouSemigroupFun_of_pos hs']
    have hint_g : Integrable (fun x ↦
        mehlerKernel N w y x * (‖f‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4))) := by
      have hfun : (fun x ↦ mehlerKernel N w y x * (‖f‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4))) =
          fun x ↦ ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) * ‖f‖) *
            Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - θ₁ * ‖x‖ ^ 2 / 4) := funext fun x ↦ by
        rw [mehlerKernel_def, show -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - θ₁ * ‖x‖ ^ 2 / 4 =
          -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) + -θ₁ * ‖x‖ ^ 2 / 4 by ring, Real.exp_add]; ring
      rw [hfun]; exact (integrable_gaussian_shifted (one_sub_sq_pos hw_abs) hθ₁_pos y).const_mul _
    have h_abs : |∫ x, mehlerKernel N w y x * f x| ≤
        ‖f‖ * (D ^ (-(N : ℝ) / 2) * Real.exp (-θ₁ * ‖y‖ ^ 2 / (4 * D))) := by
      calc |∫ x, mehlerKernel N w y x * f x|
          ≤ ∫ x, |mehlerKernel N w y x * f x| := abs_integral_le_integral_abs
        _ ≤ ∫ x, mehlerKernel N w y x * (‖f‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) :=
            integral_mono (integrable_mehlerKernel_mul hw_abs hθ₁_pos f y).abs hint_g fun x ↦ by
              rw [abs_mul, abs_of_pos (mehlerKernel_pos hw_abs y x)]
              exact mul_le_mul_of_nonneg_left (f.abs_apply_le x) (mehlerKernel_pos hw_abs y x).le
        _ = ‖f‖ * ∫ x, mehlerKernel N w y x * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) := by
            rw [← integral_const_mul]; congr 1 with x; ring
        _ = ‖f‖ * (D ^ (-(N : ℝ) / 2) * Real.exp (-θ₁ * ‖y‖ ^ 2 / (4 * D))) := by
            rw [integral_mehlerKernel_mul_exp hw0 hw1 hθ₁_pos y]
    have hD_pow : D ^ (-(N : ℝ) / 2) ≤ θ₁ ^ (-(N : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hD_pos.le, Real.rpow_neg hθ₁_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hθ₁_pos.le hD_ge (by positivity))
    have hD_exp : Real.exp (θ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖y‖ ^ 2 / (4 * D)) ≤
        Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hdiv : θ₁ * ‖y‖ ^ 2 / 4 ≤ θ₁ * ‖y‖ ^ 2 / (4 * D) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hneg : -(θ₁ * ‖y‖ ^ 2 / (4 * D)) = -θ₁ * ‖y‖ ^ 2 / (4 * D) := by ring
      linarith
    calc Real.exp (θ * ‖y‖ ^ 2 / 4) * |∫ x, mehlerKernel N w y x * f x|
        ≤ Real.exp (θ * ‖y‖ ^ 2 / 4) *
            (‖f‖ * (D ^ (-(N : ℝ) / 2) * Real.exp (-θ₁ * ‖y‖ ^ 2 / (4 * D)))) :=
          mul_le_mul_of_nonneg_left h_abs (Real.exp_pos _).le
      _ = D ^ (-(N : ℝ) / 2) * ‖f‖ *
            (Real.exp (θ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖y‖ ^ 2 / (4 * D))) := by ring
      _ ≤ θ₁ ^ (-(N : ℝ) / 2) * ‖f‖ * Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) := by gcongr

private theorem ouSemigroupFun_weighted_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁)
    (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun s f y| ≤ θ₁ ^ (-(N : ℝ) / 2) * ‖f‖ :=
  (ouSemigroupFun_weighted_tail_le hθ hθθ₁ hθ₁ hs f y).trans
    (mul_le_of_le_one_right (by have := hθ.trans_le hθθ₁; positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ ‖y‖ ^ 2 / 4 by positivity])))

/-- Continuity of `y ↦ ouSemigroupFun s f y` for `s ≥ 0` and `f ∈ X_{θ₁}` (`0 < θ₁`). -/
theorem continuous_ouSemigroupFun {N : ℕ} {θ₁ : ℝ} (hθ₁ : 0 < θ₁) {s : ℝ} (hs : 0 ≤ s)
    (f : GaussianWeightedSpace N θ₁) : Continuous (ouSemigroupFun s f) := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simpa [ouSemigroupFun_zero_fun] using f.continuous
  · set w : ℝ := Real.exp (-s / 2)
    have hw := abs_exp_neg_half_lt_one hs'
    have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos hw
    have hfun : ouSemigroupFun s f = fun y ↦ ∫ x, mehlerKernel N w y x * f x :=
      funext fun y ↦ ouSemigroupFun_of_pos hs' f y
    rw [hfun]
    refine continuous_of_dominated
      (bound := fun x ↦ (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
        (‖f‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)))
      (fun y ↦ (integrable_mehlerKernel_mul hw hθ₁ f y).aestronglyMeasurable)
      (fun y ↦ Eventually.of_forall fun x ↦ ?_)
      (((integrable_exp_neg_div_four hθ₁).const_mul ‖f‖).const_mul _)
      (Eventually.of_forall fun x ↦ (continuous_mehlerKernel_left w x).mul continuous_const)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mehlerKernel_pos hw y x)]
    have hKle : mehlerKernel N w y x ≤ (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) := by
      rw [mehlerKernel_eq_heatKernel]
      simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hb (y - w • x)
    exact mul_le_mul hKle (f.abs_apply_le x) (abs_nonneg _) (by positivity)

/-- The Ornstein–Uhlenbeck semigroup as a continuous linear operator
`ouSemigroupL : GaussianWeightedSpace N θ₁ →L[ℝ] GaussianWeightedSpace N θ`
for `0 < θ ≤ θ₁ < 1` and `0 ≤ s`. -/
def ouSemigroupL {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    GaussianWeightedSpace N θ₁ →L[ℝ] GaussianWeightedSpace N θ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ GaussianWeightedSpace.mkOfBound (θ := θ) (ouSemigroupFun s f)
         (continuous_ouSemigroupFun (hθ.trans_le hθθ₁) hs f)
         (ouSemigroupFun_weighted_le hθ hθθ₁ hθ₁ hs f)
       map_add' := fun f g ↦ by
         ext y
         simp only [GaussianWeightedSpace.add_apply, GaussianWeightedSpace.mkOfBound_apply]
         rcases eq_or_lt_of_le hs with rfl | hs'
         · simp
         · have hw := abs_exp_neg_half_lt_one hs'
           simp only [ouSemigroupFun_of_pos hs', GaussianWeightedSpace.add_apply, mul_add]
           exact integral_add (integrable_mehlerKernel_mul hw (hθ.trans_le hθθ₁) f y)
             (integrable_mehlerKernel_mul hw (hθ.trans_le hθθ₁) g y)
       map_smul' := fun c f ↦ by
         ext y
         simp only [RingHom.id_apply, GaussianWeightedSpace.smul_apply,
           GaussianWeightedSpace.mkOfBound_apply]
         rcases eq_or_lt_of_le hs with rfl | hs'
         · simp
         · simp only [ouSemigroupFun_of_pos hs', GaussianWeightedSpace.smul_apply]
           rw [← integral_const_mul]; congr 1 with x; ring } :
      GaussianWeightedSpace N θ₁ →ₗ[ℝ] GaussianWeightedSpace N θ)
    (θ₁ ^ (-(N : ℝ) / 2))
    (fun f ↦ GaussianWeightedSpace.norm_mkOfBound_le (θ := θ) (ouSemigroupFun s f)
      (continuous_ouSemigroupFun (hθ.trans_le hθθ₁) hs f)
      (by have := hθ.trans_le hθθ₁; positivity)
      (ouSemigroupFun_weighted_le hθ hθθ₁ hθ₁ hs f))

@[simp]
theorem ouSemigroupL_apply {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupL hθ hθθ₁ hθ₁ s hs f y = ouSemigroupFun s f y :=
  GaussianWeightedSpace.mkOfBound_apply _ _ _ y

/-- Operator-norm bound for the Ornstein–Uhlenbeck semigroup on Gaussian-weighted spaces:
`‖ouSemigroupL hθ hθθ₁ hθ₁ s hs‖ ≤ θ₁ ^ (-N/2)`. -/
theorem norm_ouSemigroupL_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖ouSemigroupL (N := N) hθ hθθ₁ hθ₁ s hs‖ ≤ θ₁ ^ (-(N : ℝ) / 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (hθ.trans_le hθθ₁).le _) _

@[simp]
theorem ouSemigroupL_zero {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (f : GaussianWeightedSpace N θ₁) :
    ouSemigroupL hθ hθθ₁ hθ₁ 0 le_rfl f = GaussianWeightedSpace.inclusionL hθθ₁ f := by
  ext y; simp

theorem ouSemigroupL_zero_same {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (f : GaussianWeightedSpace N θ) : ouSemigroupL hθ le_rfl hθ₁ 0 le_rfl f = f := by
  ext y; simp

/-- Semigroup law for `ouSemigroupL`: `S(s₁ + s₂) f = S(s₁) (S(s₂) f)` in `X_θ`. -/
theorem ouSemigroupL_add {N : ℕ} {θ θ₁ θ₂ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 1) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (f : GaussianWeightedSpace N θ₂) :
    ouSemigroupL hθ (hθ₁.trans h₁₂) hθ₂ (s₁ + s₂) (add_nonneg hs₁ hs₂) f =
      ouSemigroupL hθ hθ₁ (h₁₂.trans_lt hθ₂) s₁ hs₁
        (ouSemigroupL (hθ.trans_le hθ₁) h₁₂ hθ₂ s₂ hs₂ f) := by
  ext y
  simp only [ouSemigroupL_apply]
  have hfun : (ouSemigroupL (hθ.trans_le hθ₁) h₁₂ hθ₂ s₂ hs₂ f :
      EuclideanSpace ℝ (Fin N) → ℝ) = ouSemigroupFun s₂ f :=
    funext fun z ↦ ouSemigroupL_apply _ _ _ _ _ _ z
  rw [hfun]
  exact ouSemigroupFun_add hs₁ hs₂ (f.integrable ((hθ.trans_le hθ₁).trans_le h₁₂)) y

theorem inclusionL_comp_ouSemigroupL {N : ℕ} {θ θ₁ θ₂ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ θ₁)
    (h₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < 1) (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₂) :
    GaussianWeightedSpace.inclusionL hθ₁ (ouSemigroupL (hθ.trans_le hθ₁) h₁₂ hθ₂ s hs f) =
      ouSemigroupL hθ (hθ₁.trans h₁₂) hθ₂ s hs f := by
  ext y; simp

@[simp]
theorem ouSemigroupL_ouGaussianX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ouSemigroupL (N := N) hθ hθθ₁ hθ₁ s hs (ouGaussianX hθ₁.le) =
      ouGaussianX (hθθ₁.trans hθ₁.le) := by
  ext y
  rw [ouSemigroupL_apply, ouGaussianX_apply]
  have hfun : (ouGaussianX (N := N) hθ₁.le : EuclideanSpace ℝ (Fin N) → ℝ) = ouGaussian N :=
    funext fun z ↦ ouGaussianX_apply hθ₁.le z
  rw [hfun, ouSemigroupFun_ouGaussian hs]

theorem ouProjP_ouSemigroupL {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁) :
    ouProjP hθ (hθθ₁.trans hθ₁.le) (ouSemigroupL hθ hθθ₁ hθ₁ s hs f) =
      GaussianWeightedSpace.inclusionL hθθ₁ (ouProjP (hθ.trans_le hθθ₁) hθ₁.le f) := by
  ext y
  simp only [ouProjP_apply, GaussianWeightedSpace.smul_apply, ouGaussianX_apply,
    GaussianWeightedSpace.inclusionL_apply]
  have hfun : (fun z ↦ ouSemigroupL hθ hθθ₁ hθ₁ s hs f z) = ouSemigroupFun s f :=
    funext fun z ↦ ouSemigroupL_apply _ _ _ _ _ _ z
  rw [hfun, integral_ouSemigroupFun hs (f.integrable (hθ.trans_le hθθ₁))]

theorem ouSemigroupL_ouProjP {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁) :
    ouSemigroupL hθ hθθ₁ hθ₁ s hs (ouProjP (hθ.trans_le hθθ₁) hθ₁.le f) =
      GaussianWeightedSpace.inclusionL hθθ₁ (ouProjP (hθ.trans_le hθθ₁) hθ₁.le f) := by
  ext y
  simp only [ouProjP_apply, map_smul, ouSemigroupL_ouGaussianX, GaussianWeightedSpace.smul_apply,
    ouGaussianX_apply, GaussianWeightedSpace.inclusionL_apply]

theorem ouProjP_comp_ouSemigroupL {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (ouProjP (N := N) hθ (hθθ₁.trans hθ₁.le)).comp (ouSemigroupL hθ hθθ₁ hθ₁ s hs) =
      (GaussianWeightedSpace.inclusionL hθθ₁).comp (ouProjP (hθ.trans_le hθθ₁) hθ₁.le) :=
  ContinuousLinearMap.ext fun f ↦ ouProjP_ouSemigroupL hθ hθθ₁ hθ₁ s hs f

theorem ouSemigroupL_comp_ouProjP {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (ouSemigroupL (N := N) hθ hθθ₁ hθ₁ s hs).comp (ouProjP (hθ.trans_le hθθ₁) hθ₁.le) =
      (GaussianWeightedSpace.inclusionL hθθ₁).comp (ouProjP (hθ.trans_le hθθ₁) hθ₁.le) :=
  ContinuousLinearMap.ext fun f ↦ ouSemigroupL_ouProjP hθ hθθ₁ hθ₁ s hs f

theorem ouProjQ_comp_ouSemigroupL {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (ouProjQ (N := N) hθ (hθθ₁.trans hθ₁.le)).comp (ouSemigroupL hθ hθθ₁ hθ₁ s hs) =
      (ouSemigroupL hθ hθθ₁ hθ₁ s hs).comp (ouProjQ (hθ.trans_le hθθ₁) hθ₁.le) :=
  ContinuousLinearMap.ext fun f ↦ by
    change ouProjQ hθ (hθθ₁.trans hθ₁.le) (ouSemigroupL hθ hθθ₁ hθ₁ s hs f) =
      ouSemigroupL hθ hθθ₁ hθ₁ s hs (ouProjQ (hθ.trans_le hθθ₁) hθ₁.le f)
    have hI : ∫ y, ouSemigroupL hθ hθθ₁ hθ₁ s hs f y = ∫ y, f y := by
      have : (fun z ↦ ouSemigroupL hθ hθθ₁ hθ₁ s hs f z) = ouSemigroupFun s f :=
        funext fun z ↦ ouSemigroupL_apply _ _ _ _ _ _ z
      rw [this, integral_ouSemigroupFun hs (f.integrable (hθ.trans_le hθθ₁))]
    simp only [ouProjQ_apply, map_sub, map_smul, ouSemigroupL_ouGaussianX, hI]

/-- Conjugation formula for `S(s) f` in terms of `TauCeti.heatCauchyPotential`:
`S(s) f y = exp(s * N / 2) * heatCauchyPotential f (exp s - 1) (√(exp s) • y)`. -/
theorem ouSemigroupFun_eq_heatCauchyPotential {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun s f y =
      Real.exp (s * (N : ℝ) / 2) *
        TauCeti.heatCauchyPotential f (Real.exp s - 1) (Real.sqrt (Real.exp s) • y) := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp
  · have h := ouSemigroupFun_conj one_pos (Real.one_lt_exp_iff.mpr hs') f
      (Real.sqrt (Real.exp s) • y)
    simp only [Real.one_rpow, one_mul, Real.sqrt_one, inv_one, one_smul, div_one, Real.log_exp,
      smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (Real.exp_pos s)).ne'] at h
    rw [h, show (Real.exp s) ^ (-(N : ℝ) / 2) = Real.exp (-(s * (N : ℝ) / 2)) by
      rw [← Real.exp_mul]; congr 1; ring,
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Continuity of `s ↦ ouSemigroupL hθ hθθ₁.le hθ₁ s hs f` on `[0, ∞)` for `0 < θ < θ₁ < 1`
(strong continuity with weight loss). -/
theorem continuousOn_ouSemigroupL {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    (f : GaussianWeightedSpace N θ₁) :
    ContinuousOn (fun s : ℝ ↦ if hs : 0 ≤ s then
      ouSemigroupL hθ hθθ₁.le hθ₁ s hs f else 0) (Set.Ici 0) := by
  have hθ₁_pos : 0 < θ₁ := hθ.trans hθθ₁
  have hF_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      Real.exp (θ * ‖p.2‖ ^ 2 / 4) *
        (Real.exp (p.1 * (N : ℝ) / 2) *
          TauCeti.heatCauchyPotential f (Real.exp p.1 - 1) (Real.sqrt (Real.exp p.1) • p.2))) := by
    have hbdd : ∀ y : EuclideanSpace ℝ (Fin N), ‖f y‖ ≤ ‖f‖ := fun y ↦ by
      rw [Real.norm_eq_abs]
      exact (f.abs_apply_le y).trans (mul_le_of_le_one_right (norm_nonneg f)
        (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ ‖y‖ ^ 2 / 4 by positivity])))
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (Real.exp p.1 - 1, Real.sqrt (Real.exp p.1) • p.2)) :=
      ((Real.continuous_exp.comp continuous_fst).sub continuous_const).prodMk
        ((Real.continuous_sqrt.comp (Real.continuous_exp.comp continuous_fst)).smul continuous_snd)
    exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      Real.exp (θ * ‖p.2‖ ^ 2 / 4)).mul
      ((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        Real.exp (p.1 * (N : ℝ) / 2)).mul
        ((TauCeti.continuous_heatCauchyPotential f.continuous hbdd).comp h1))
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin N), R < ‖y‖ →
      θ₁ ^ (-(N : ℝ) / 2) * ‖f‖ * Real.exp (-(θ₁ - θ) * ‖y‖ ^ 2 / 4) < ε / 4 := by
    have htend : Tendsto (fun r : ℝ ↦
        θ₁ ^ (-(N : ℝ) / 2) * ‖f‖ * Real.exp (-(θ₁ - θ) / 4 * r ^ 2)) atTop (𝓝 0) := by
      have hlin := Tendsto.const_mul_atTop_of_neg (by linarith : -(θ₁ - θ) / 4 < 0)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (θ₁ ^ (-(N : ℝ) / 2) * ‖f‖)
    obtain ⟨R₀, hR₀⟩ :=
      (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).exists_forall_of_atTop
    refine ⟨max R₀ 1, by positivity, fun y hy ↦ ?_⟩
    simpa only [show -(θ₁ - θ) * ‖y‖ ^ 2 / 4 = -(θ₁ - θ) / 4 * ‖y‖ ^ 2 by ring] using
      hR₀ ‖y‖ ((le_max_left R₀ 1).trans hy.le)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Metric.closedBall 0 R
  have hK_cpt : IsCompact K :=
    isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
  have huc := hK_cpt.uniformContinuousOn_of_continuous hF_cont.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun s hs hdist ↦ ?_⟩
  have hs_nn : 0 ≤ s := hs
  have hs₀_nn : 0 ≤ s₀ := hs₀
  rw [dist_eq_norm, dite_eq_left hs_nn, dite_eq_left hs₀_nn]
  have hle : ‖ouSemigroupL hθ hθθ₁.le hθ₁ s hs_nn f - ouSemigroupL hθ hθθ₁.le hθ₁ s₀ hs₀_nn f‖ ≤
      ε / 2 := by
    rw [GaussianWeightedSpace.norm_le_iff (half_pos hε).le]
    intro y
    rw [GaussianWeightedSpace.sub_apply, ouSemigroupL_apply, ouSemigroupL_apply]
    by_cases hy : ‖y‖ ≤ R
    · have hp : (s, y) ∈ K :=
        ⟨⟨by rw [Real.dist_eq, abs_lt] at hdist; linarith [min_le_right δ₀ 1],
          by rw [Real.dist_eq, abs_lt] at hdist; linarith [min_le_right δ₀ 1]⟩,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩
      have hp₀ : (s₀, y) ∈ K :=
        ⟨⟨by linarith, by linarith⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩
      have hclose := hδ₀ (s, y) hp (s₀, y) hp₀ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist.trans_le (min_le_left δ₀ 1))
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
        ← ouSemigroupFun_eq_heatCauchyPotential hs_nn f y,
        ← ouSemigroupFun_eq_heatCauchyPotential hs₀_nn f y] at hclose
      exact hclose.le
    · push Not at hy
      have h1 := (ouSemigroupFun_weighted_tail_le hθ hθθ₁.le hθ₁ hs_nn f y).trans_lt (hR y hy)
      have h2 := (ouSemigroupFun_weighted_tail_le hθ hθθ₁.le hθ₁ hs₀_nn f y).trans_lt (hR y hy)
      calc Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun s f y - ouSemigroupFun s₀ f y|
          ≤ Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun s f y| +
            Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun s₀ f y| := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
        _ ≤ ε / 2 := by linarith
  exact hle.trans_lt (half_lt_self hε)

end OuSemigroupL

/-! ### Part 4: Spectral gap and sharpness -/

section SpectralGap

private theorem mehler_quad_form_lower_bound {N : ℕ} {θ w : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hw0 : 0 ≤ w) (hw : w ≤ Real.exp (-1 / 2)) (y x : EuclideanSpace ℝ (Fin N)) :
    (θ * (1 - θ) * (1 - Real.exp (-1)) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
      ‖y - w • x‖ ^ 2 / (1 - w ^ 2) + θ * ‖x‖ ^ 2 - θ * ‖y‖ ^ 2 := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hw2 : w ^ 2 ≤ Real.exp (-1) :=
    (pow_le_pow_left₀ hw0 hw 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
  set b : ℝ := 1 - w ^ 2
  have hb_ge : 1 - Real.exp (-1) ≤ b := by simp only [b]; linarith
  have hb_pos : 0 < b := (sub_pos.mpr he1).trans_le hb_ge
  have hb_le : b ≤ 1 := by simp only [b]; linarith [sq_nonneg w]
  set c₁ : ℝ := θ * (1 - θ) * (1 - Real.exp (-1)) / 2
  set A : ℝ := 1 / b - θ - c₁
  set B : ℝ := w ^ 2 / b + θ - c₁
  have htr_le : (1 + w ^ 2) / b ≤ 2 / (1 - Real.exp (-1)) :=
    div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr he1) hb_ge
  have hdet : (1 / b - θ) * (w ^ 2 / b + θ) - (w / b) ^ 2 = θ * (1 - θ) := by
    have hb_eq : 1 - w ^ 2 = b := rfl; field_simp; nlinarith [hb_eq]
  have hdisc : 0 ≤ A * B - (w / b) ^ 2 := by
    have hexp : A * B - (w / b) ^ 2 =
        ((1 / b - θ) * (w ^ 2 / b + θ) - (w / b) ^ 2) - c₁ * ((1 + w ^ 2) / b) + c₁ ^ 2 := by
      simp only [A, B]; ring
    rw [hexp, hdet]
    have hmul : c₁ * ((1 + w ^ 2) / b) ≤ θ * (1 - θ) :=
      (mul_le_mul_of_nonneg_left htr_le (by positivity)).trans_eq
        (by simp only [c₁]; have := (sub_pos.mpr he1).ne'; field_simp)
    nlinarith [sq_nonneg c₁]
  have hA_pos : 0 < A := by
    have h1 : 1 ≤ 1 / b := (one_le_div hb_pos).mpr hb_le
    have hc1_lt : c₁ < 1 - θ := by
      have : θ * (1 - Real.exp (-1)) / 2 < 1 := by nlinarith [Real.exp_pos (-1)]
      nlinarith [show c₁ = (1 - θ) * (θ * (1 - Real.exp (-1)) / 2) by simp only [c₁]; ring]
    simp only [A]; linarith
  have hnorm_sq : ‖y - w • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * w * ⟪y, x⟫ + w ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h1 : 2 * (w / b) * ⟪y, x⟫ ≤ 2 * (w / b) * (‖y‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm y x)) (by positivity)
  have h2 : 0 ≤ A * ‖y‖ ^ 2 - 2 * (w / b) * (‖y‖ * ‖x‖) + B * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (A * ‖y‖ - (w / b) * ‖x‖), mul_nonneg hdisc (sq_nonneg ‖x‖),
      show A * (A * ‖y‖ ^ 2 - 2 * (w / b) * (‖y‖ * ‖x‖) + B * ‖x‖ ^ 2) =
        (A * ‖y‖ - (w / b) * ‖x‖) ^ 2 + (A * B - (w / b) ^ 2) * ‖x‖ ^ 2 by ring]
  have heq : ‖y - w • x‖ ^ 2 / b + θ * ‖x‖ ^ 2 - θ * ‖y‖ ^ 2 - c₁ * (‖x‖ ^ 2 + ‖y‖ ^ 2) =
      A * ‖y‖ ^ 2 - 2 * (w / b) * ⟪y, x⟫ + B * ‖x‖ ^ 2 := by
    rw [hnorm_sq]; simp only [A, B]; field_simp; ring
  linarith

/-- Weighted Gaussian decay of the Mehler kernel for `0 ≤ w ≤ exp (-1 / 2)` and
`0 < θ' ≤ θ'' < 1`. -/
theorem mehlerKernel_weighted_decay {N : ℕ} {θ' θ'' w : ℝ} (hθ' : 0 < θ')
    (hθle : θ' ≤ θ'') (hθ'' : θ'' < 1) (hw0 : 0 ≤ w) (hw : w ≤ Real.exp (-1 / 2))
    (y x : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ' * ‖y‖ ^ 2 / 4) * mehlerKernel N w y x * Real.exp (-θ'' * ‖x‖ ^ 2 / 4) ≤
      (4 * Real.pi * (1 - Real.exp (-1))) ^ (-(N : ℝ) / 2) *
        Real.exp (-(θ' * (1 - θ') * (1 - Real.exp (-1)) / 8) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hw2 : w ^ 2 ≤ Real.exp (-1) :=
    (pow_le_pow_left₀ hw0 hw 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
  set b : ℝ := 1 - w ^ 2
  have hb_ge : 1 - Real.exp (-1) ≤ b := by simp only [b]; linarith
  have hb_pos : 0 < b := (sub_pos.mpr he1).trans_le hb_ge
  have hpre_le : (4 * Real.pi * b) ^ (-(N : ℝ) / 2) ≤
      (4 * Real.pi * (1 - Real.exp (-1))) ^ (-(N : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hb_ge (by positivity)) (by positivity))
  have hquad := mehler_quad_form_lower_bound hθ' (hθle.trans_lt hθ'') hw0 hw y x
  have hθx : θ' * ‖x‖ ^ 2 ≤ θ'' * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hθle (sq_nonneg _)
  have hexp_le : Real.exp (θ' * ‖y‖ ^ 2 / 4) * Real.exp (-‖y - w • x‖ ^ 2 / (4 * b)) *
      Real.exp (-θ'' * ‖x‖ ^ 2 / 4) ≤
      Real.exp (-(θ' * (1 - θ') * (1 - Real.exp (-1)) / 8) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hq' : θ' * (1 - θ') * (1 - Real.exp (-1)) / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
        ‖y - w • x‖ ^ 2 / b + θ'' * ‖x‖ ^ 2 - θ' * ‖y‖ ^ 2 := by simp only [b]; linarith
    have : θ' * ‖y‖ ^ 2 / 4 + -‖y - w • x‖ ^ 2 / (4 * b) + -θ'' * ‖x‖ ^ 2 / 4 =
        -(‖y - w • x‖ ^ 2 / b + θ'' * ‖x‖ ^ 2 - θ' * ‖y‖ ^ 2) / 4 := by field_simp; ring
    linarith
  rw [mehlerKernel_def]
  calc Real.exp (θ' * ‖y‖ ^ 2 / 4) *
        ((4 * Real.pi * b) ^ (-(N : ℝ) / 2) * Real.exp (-‖y - w • x‖ ^ 2 / (4 * b))) *
        Real.exp (-θ'' * ‖x‖ ^ 2 / 4)
      = (4 * Real.pi * b) ^ (-(N : ℝ) / 2) *
          (Real.exp (θ' * ‖y‖ ^ 2 / 4) * Real.exp (-‖y - w • x‖ ^ 2 / (4 * b)) *
            Real.exp (-θ'' * ‖x‖ ^ 2 / 4)) := by ring
    _ ≤ _ := mul_le_mul hpre_le hexp_le (by positivity) (by positivity)

/-- Derivative `∂_w K_w(y, x)` of the Mehler kernel with respect to `w`. -/
def mehlerKernelDerivW (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  mehlerKernel N w y x *
    ((N : ℝ) * w / (1 - w ^ 2) + ⟪y - w • x, x⟫ / (2 * (1 - w ^ 2)) -
      w * ‖y - w • x‖ ^ 2 / (2 * (1 - w ^ 2) ^ 2))

/-- Defining formula for `mehlerKernelDerivW`. -/
theorem mehlerKernelDerivW_def (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    mehlerKernelDerivW N w y x =
      mehlerKernel N w y x *
        ((N : ℝ) * w / (1 - w ^ 2) + ⟪y - w • x, x⟫ / (2 * (1 - w ^ 2)) -
          w * ‖y - w • x‖ ^ 2 / (2 * (1 - w ^ 2) ^ 2)) := by rfl

/-- Derivative of `w ↦ mehlerKernel N w y x` for `|w| < 1`. -/
theorem hasDerivAt_mehlerKernel_w {N : ℕ} {w : ℝ} (hw : |w| < 1)
    (y x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun u ↦ mehlerKernel N u y x) (mehlerKernelDerivW N w y x) w := by
  have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos hw
  have h4πb : 0 < 4 * Real.pi * (1 - w ^ 2) := by positivity
  have hdb : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * w) w :=
    ((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_id w).pow 2)).congr_deriv (by simp [pow_one])
  have hd_pre : HasDerivAt (fun u : ℝ ↦ (4 * Real.pi * (1 - u ^ 2)) ^ (-(N : ℝ) / 2))
      ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) * ((N : ℝ) * w / (1 - w ^ 2))) w := by
    refine ((hdb.const_mul (4 * Real.pi)).rpow_const (p := -(N : ℝ) / 2)
      (Or.inl h4πb.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one h4πb.ne']
    have h1 : (1 - w ^ 2) ≠ 0 := hb.ne'
    have h2 : (4 * Real.pi) ≠ 0 := by positivity
    field_simp
  have hd_norm : HasDerivAt (fun u : ℝ ↦ ‖y - u • x‖ ^ 2) (-2 * ⟪y - w • x, x⟫) w := by
    rw [show (fun u : ℝ ↦ ‖y - u • x‖ ^ 2) = fun u ↦ ‖y‖ ^ 2 - 2 * u * ⟪y, x⟫ + u ^ 2 * ‖x‖ ^ 2 from
      funext fun u ↦ by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring]
    refine (((hasDerivAt_const w (‖y‖ ^ 2)).sub
      (((hasDerivAt_id w).const_mul 2).mul_const ⟪y, x⟫)).add
      (((hasDerivAt_id w).pow 2).mul_const (‖x‖ ^ 2))).congr_deriv ?_
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [id_eq, mul_one, zero_sub]; ring
  have hd_arg : HasDerivAt (fun u : ℝ ↦ -‖y - u • x‖ ^ 2 / (4 * (1 - u ^ 2)))
      (⟪y - w • x, x⟫ / (2 * (1 - w ^ 2)) - w * ‖y - w • x‖ ^ 2 / (2 * (1 - w ^ 2) ^ 2)) w := by
    refine (hd_norm.neg.div (hdb.const_mul 4) (by positivity)).congr_deriv ?_
    simp only [Pi.neg_apply]; have : (1 - w ^ 2) ≠ 0 := hb.ne'; field_simp; ring
  exact (hd_pre.mul hd_arg.exp).congr_deriv
    (by simp only [mehlerKernelDerivW, mehlerKernel_def]; ring)

/-- Weighted Gaussian decay bound for `mehlerKernelDerivW` on `0 ≤ w ≤ exp (-1 / 2)` for
`0 < θ' ≤ θ'' < 1`. -/
theorem exists_bound_mehlerKernelDerivW {N : ℕ} {θ' θ'' : ℝ} (hθ' : 0 < θ')
    (hθle : θ' ≤ θ'') (hθ'' : θ'' < 1) :
    ∃ C > 0, ∀ {w : ℝ}, 0 ≤ w → w ≤ Real.exp (-1 / 2) →
      ∀ y x : EuclideanSpace ℝ (Fin N),
        Real.exp (θ' * ‖y‖ ^ 2 / 4) * |mehlerKernelDerivW N w y x| *
            Real.exp (-θ'' * ‖x‖ ^ 2 / 4) ≤
          C * Real.exp (-(θ' * (1 - θ') * (1 - Real.exp (-1)) / 16) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set b₀ : ℝ := 1 - Real.exp (-1)
  have hb₀ : 0 < b₀ := sub_pos.mpr he1
  set c₂ : ℝ := θ' * (1 - θ') * b₀ / 16
  have hc₂ : 0 < c₂ := by have := hθle.trans_lt hθ''; positivity
  set P₀ : ℝ := (4 * Real.pi * b₀) ^ (-(N : ℝ) / 2)
  set C : ℝ := P₀ * ((N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * (1 / c₂) + 1)
  refine ⟨C, by positivity, fun {w} hw0 hw y x ↦ ?_⟩
  have hw_le1 : w ≤ 1 := hw.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hw2 : w ^ 2 ≤ Real.exp (-1) :=
    (pow_le_pow_left₀ hw0 hw 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
  set b : ℝ := 1 - w ^ 2
  have hb_ge : b₀ ≤ b := by simp only [b, b₀]; linarith
  have hb_pos : 0 < b := hb₀.trans_le hb_ge
  have hw_abs : |w| < 1 := by
    rw [abs_of_nonneg hw0]; exact hw.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  set t : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have ht : 0 ≤ t := by positivity
  have hnorm_sub : ‖y - w • x‖ ^ 2 ≤ 2 * t := by
    have h1 : ‖y - w • x‖ ≤ ‖y‖ + ‖x‖ := (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hw0]; nlinarith [norm_nonneg x])
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by nlinarith [sq_nonneg (‖y‖ - ‖x‖)])
  have hinner : |⟪y - w • x, x⟫| ≤ 2 * t := by
    have h1 := abs_real_inner_le_norm (y - w • x) x
    have h2 : ‖y - w • x‖ * ‖x‖ ≤ (‖y - w • x‖ ^ 2 + ‖x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖y - w • x‖ - ‖x‖)]
    linarith [le_add_of_nonneg_right (a := ‖x‖ ^ 2) (sq_nonneg ‖y‖)]
  have hpoly : |(N : ℝ) * w / b + ⟪y - w • x, x⟫ / (2 * b) -
      w * ‖y - w • x‖ ^ 2 / (2 * b ^ 2)| ≤ (N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * t := by
    have h1 : |(N : ℝ) * w / b| ≤ (N : ℝ) / b₀ := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div₀ (Nat.cast_nonneg N) (mul_le_of_le_one_right (Nat.cast_nonneg N) hw_le1)
        hb₀ hb_ge
    have h2 : |⟪y - w • x, x⟫ / (2 * b)| ≤ (1 / b₀) * t := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * b)]
      calc |⟪y - w • x, x⟫| / (2 * b) ≤ (2 * t) / (2 * b) := by gcongr
        _ = t / b := by field_simp
        _ ≤ t / b₀ := div_le_div_of_nonneg_left ht hb₀ hb_ge
        _ = (1 / b₀) * t := by ring
    have h3 : |w * ‖y - w • x‖ ^ 2 / (2 * b ^ 2)| ≤ (1 / b₀ ^ 2) * t := by
      rw [abs_of_nonneg (by positivity)]
      have hnum : w * ‖y - w • x‖ ^ 2 ≤ 2 * t :=
        (mul_le_mul hw_le1 hnorm_sub (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc w * ‖y - w • x‖ ^ 2 / (2 * b ^ 2) ≤ (2 * t) / (2 * b ^ 2) := by gcongr
        _ = t / b ^ 2 := by field_simp
        _ ≤ t / b₀ ^ 2 := div_le_div_of_nonneg_left ht (by positivity)
            (pow_le_pow_left₀ hb₀.le hb_ge 2)
        _ = (1 / b₀ ^ 2) * t := by ring
    have htri1 := abs_sub ((N : ℝ) * w / b + ⟪y - w • x, x⟫ / (2 * b))
      (w * ‖y - w • x‖ ^ 2 / (2 * b ^ 2))
    have htri2 := abs_add_le ((N : ℝ) * w / b) (⟪y - w • x, x⟫ / (2 * b))
    linarith
  have hK_exp := mehlerKernel_weighted_decay hθ' hθle hθ'' hw0 hw y x
  have hexp_s : Real.exp (-(θ' * (1 - θ') * (1 - Real.exp (-1)) / 8) * t) =
      Real.exp (-c₂ * t) * Real.exp (-c₂ * t) := by
    rw [← Real.exp_add]; congr 1; simp only [c₂, b₀]; ring
  have habs : ((N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * t) * Real.exp (-c₂ * t) ≤
      (N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * (1 / c₂) + 1 := by
    have hte := mul_exp_neg_le hc₂ (t := t)
    have he1' : Real.exp (-c₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ((N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * t) * Real.exp (-c₂ * t)
        = (N : ℝ) / b₀ * Real.exp (-c₂ * t) +
            (1 / b₀ + 1 / b₀ ^ 2) * (t * Real.exp (-c₂ * t)) := by ring
      _ ≤ (N : ℝ) / b₀ * 1 + (1 / b₀ + 1 / b₀ ^ 2) * (1 / c₂) := by gcongr
      _ ≤ _ := by linarith
  rw [mehlerKernelDerivW, abs_mul, abs_of_pos (mehlerKernel_pos hw_abs y x)]
  calc Real.exp (θ' * ‖y‖ ^ 2 / 4) *
        (mehlerKernel N w y x *
          |(N : ℝ) * w / b + ⟪y - w • x, x⟫ / (2 * b) -
            w * ‖y - w • x‖ ^ 2 / (2 * b ^ 2)|) *
        Real.exp (-θ'' * ‖x‖ ^ 2 / 4)
      = (Real.exp (θ' * ‖y‖ ^ 2 / 4) * mehlerKernel N w y x *
            Real.exp (-θ'' * ‖x‖ ^ 2 / 4)) *
          |(N : ℝ) * w / b + ⟪y - w • x, x⟫ / (2 * b) -
            w * ‖y - w • x‖ ^ 2 / (2 * b ^ 2)| := by ring
    _ ≤ (P₀ * Real.exp (-(θ' * (1 - θ') * (1 - Real.exp (-1)) / 8) * t)) *
          ((N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * t) :=
        mul_le_mul hK_exp hpoly (abs_nonneg _) (by positivity)
    _ = P₀ * (((N : ℝ) / b₀ + (1 / b₀ + 1 / b₀ ^ 2) * t) * Real.exp (-c₂ * t)) *
          Real.exp (-c₂ * t) := by rw [hexp_s]; ring
    _ ≤ C * Real.exp (-c₂ * t) := by simp only [C]; gcongr

/-- Same-weight exponential spectral gap for the Ornstein–Uhlenbeck semigroup:
for `0 < θ < 1`, there exists `C > 0` such that for all `s ≥ 0` and `f ∈ X_θ`,
`‖S(s) (Q f)‖_θ ≤ C * exp(-s / 2) * ‖f‖_θ`. -/
theorem exists_ouSemigroup_spectralGap {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∀ (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ),
      ‖ouSemigroupL hθ le_rfl hθ1 s hs (ouProjQ hθ hθ1.le f)‖ ≤
        C * Real.exp (-s / 2) * ‖f‖ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_mehlerKernelDerivW (N := N) hθ le_rfl hθ1
  set c₂ : ℝ := θ * (1 - θ) * (1 - Real.exp (-1)) / 16
  have hc₂ : 0 < c₂ := by have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); positivity
  set M_short : ℝ := θ ^ (-(N : ℝ) / 2) * (1 + θ ^ (-(N : ℝ) / 2)) * Real.exp (1 / 2)
  set M_long : ℝ := C₁ * (Real.pi / c₂) ^ ((N : ℝ) / 2) * (1 + θ ^ (-(N : ℝ) / 2))
  refine ⟨max M_short M_long, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun s hs f ↦ ?_⟩
  set g : GaussianWeightedSpace N θ := ouProjQ hθ hθ1.le f
  have hg_norm : ‖g‖ ≤ (1 + θ ^ (-(N : ℝ) / 2)) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_ouProjQ_le hθ hθ1.le) (norm_nonneg f))
  by_cases hs1 : s ≤ 1
  · have h1 : ‖ouSemigroupL hθ le_rfl hθ1 s hs g‖ ≤ θ ^ (-(N : ℝ) / 2) * ‖g‖ :=
      (ContinuousLinearMap.le_opNorm _ g).trans
        (mul_le_mul_of_nonneg_right (norm_ouSemigroupL_le hθ le_rfl hθ1 s hs) (norm_nonneg g))
    have hexp : 1 ≤ Real.exp (1 / 2) * Real.exp (-s / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    calc ‖ouSemigroupL hθ le_rfl hθ1 s hs g‖
        ≤ θ ^ (-(N : ℝ) / 2) * ((1 + θ ^ (-(N : ℝ) / 2)) * ‖f‖) * 1 := by
          rw [mul_one]; exact h1.trans (mul_le_mul_of_nonneg_left hg_norm (by positivity))
      _ ≤ θ ^ (-(N : ℝ) / 2) * ((1 + θ ^ (-(N : ℝ) / 2)) * ‖f‖) *
            (Real.exp (1 / 2) * Real.exp (-s / 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = M_short * Real.exp (-s / 2) * ‖f‖ := by simp only [M_short]; ring
      _ ≤ max M_short M_long * Real.exp (-s / 2) * ‖f‖ := by gcongr; exact le_max_left _ _
  · push Not at hs1
    have hs_pos : 0 < s := by linarith
    set w : ℝ := Real.exp (-s / 2)
    have hw0 : 0 < w := Real.exp_pos _
    have hw_le : w ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hw_abs : |w| < 1 := abs_exp_neg_half_lt_one hs_pos
    rw [GaussianWeightedSpace.norm_le_iff (by positivity)]
    intro y
    rw [ouSemigroupL_apply, ouSemigroupFun_of_pos hs_pos]
    have hK0_int : ∫ x : EuclideanSpace ℝ (Fin N), mehlerKernel N 0 y x * g x = 0 := by
      simp_rw [mehlerKernel_zero_eq_ouGaussian, integral_const_mul]
      rw [integral_ouProjQ_eq_zero hθ hθ1.le f, mul_zero]
    have hdiff_eq : (∫ x, mehlerKernel N w y x * g x) =
        ∫ x, (mehlerKernel N w y x - mehlerKernel N 0 y x) * g x := by
      simp_rw [sub_mul]
      rw [integral_sub (integrable_mehlerKernel_mul hw_abs hθ g y)
        (by simp_rw [mehlerKernel_zero_eq_ouGaussian]; exact (g.integrable hθ).const_mul _),
        hK0_int, sub_zero]
    have hmvt : ∀ x : EuclideanSpace ℝ (Fin N),
        Real.exp (θ * ‖y‖ ^ 2 / 4) * |mehlerKernel N w y x - mehlerKernel N 0 y x| *
            Real.exp (-θ * ‖x‖ ^ 2 / 4) ≤ w * C₁ * Real.exp (-c₂ * ‖x‖ ^ 2) := fun x ↦ by
      have hdiff_on : ∀ u ∈ Set.Icc 0 w,
          HasDerivAt (fun r ↦ mehlerKernel N r y x) (mehlerKernelDerivW N u y x) u := fun u hu ↦
        hasDerivAt_mehlerKernel_w (by
          rw [abs_of_nonneg hu.1]
          exact (hu.2.trans hw_le).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))) y x
      obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ mehlerKernel N r y x)
        (fun r ↦ mehlerKernelDerivW N r y x) hw0
        (fun r hr ↦ (hdiff_on r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ hdiff_on r ⟨hr.1.le, hr.2.le⟩)
      have hsub_eq : mehlerKernel N w y x - mehlerKernel N 0 y x =
          w * mehlerKernelDerivW N u y x := by
        rw [sub_zero] at hu_eq; linarith [(eq_div_iff hw0.ne').mp hu_eq]
      have hu_bound := hC₁ hu_mem.1.le (hu_mem.2.le.trans hw_le) y x
      have hexp_y : Real.exp (-c₂ * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ≤ Real.exp (-c₂ * ‖x‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
      rw [hsub_eq, abs_mul, abs_of_pos hw0]
      calc Real.exp (θ * ‖y‖ ^ 2 / 4) * (w * |mehlerKernelDerivW N u y x|) *
            Real.exp (-θ * ‖x‖ ^ 2 / 4)
          = w * (Real.exp (θ * ‖y‖ ^ 2 / 4) * |mehlerKernelDerivW N u y x| *
              Real.exp (-θ * ‖x‖ ^ 2 / 4)) := by ring
        _ ≤ w * (C₁ * Real.exp (-c₂ * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hu_bound.trans (by gcongr)) hw0.le
        _ = w * C₁ * Real.exp (-c₂ * ‖x‖ ^ 2) := by ring
    have hint_diff : Integrable (fun x ↦ (mehlerKernel N w y x - mehlerKernel N 0 y x) * g x) := by
      simp_rw [sub_mul]
      exact (integrable_mehlerKernel_mul hw_abs hθ g y).sub
        (by simp_rw [mehlerKernel_zero_eq_ouGaussian]; exact (g.integrable hθ).const_mul _)
    rw [hdiff_eq]
    calc Real.exp (θ * ‖y‖ ^ 2 / 4) * |∫ x, (mehlerKernel N w y x - mehlerKernel N 0 y x) * g x|
        ≤ ∫ x, Real.exp (θ * ‖y‖ ^ 2 / 4) *
            |(mehlerKernel N w y x - mehlerKernel N 0 y x) * g x| := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ ≤ ∫ x, (w * C₁ * ‖g‖) * Real.exp (-c₂ * ‖x‖ ^ 2) :=
          integral_mono (hint_diff.abs.const_mul _)
            ((integrable_exp_neg_mul_norm_sq hc₂).const_mul _) fun x ↦ by
            rw [abs_mul]
            calc Real.exp (θ * ‖y‖ ^ 2 / 4) *
                    (|mehlerKernel N w y x - mehlerKernel N 0 y x| * |g x|)
                ≤ Real.exp (θ * ‖y‖ ^ 2 / 4) * (|mehlerKernel N w y x - mehlerKernel N 0 y x| *
                    (‖g‖ * Real.exp (-θ * ‖x‖ ^ 2 / 4))) := by gcongr; exact g.abs_apply_le x
              _ = ‖g‖ * (Real.exp (θ * ‖y‖ ^ 2 / 4) *
                    |mehlerKernel N w y x - mehlerKernel N 0 y x| *
                    Real.exp (-θ * ‖x‖ ^ 2 / 4)) := by ring
              _ ≤ (w * C₁ * ‖g‖) * Real.exp (-c₂ * ‖x‖ ^ 2) := by
                  have := mul_le_mul_of_nonneg_left (hmvt x) (norm_nonneg g); linarith
      _ = (w * C₁ * ‖g‖) * (Real.pi / c₂) ^ ((N : ℝ) / 2) := by
          rw [integral_const_mul, integral_exp_neg_mul_norm_sq hc₂]
      _ ≤ M_long * Real.exp (-s / 2) * ‖f‖ := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg_norm (by positivity : 0 ≤ w * C₁))
            (by positivity : 0 ≤ (Real.pi / c₂) ^ ((N : ℝ) / 2))
          simpa only [M_long, w, mul_assoc, mul_comm, mul_left_comm] using this
      _ ≤ max M_short M_long * Real.exp (-s / 2) * ‖f‖ := by gcongr; exact le_max_right _ _

/-- Two-weight exponential spectral gap for the Ornstein–Uhlenbeck semigroup:
for `0 < θ ≤ θ₁ < 1`, there exists `C > 0` such that for all `s ≥ 0` and `f ∈ X_{θ₁}`,
`‖S(s) (Q f)‖_θ ≤ C * exp(-s / 2) * ‖f‖_{θ₁}`. -/
theorem exists_ouSemigroup_spectralGap_twoWeight {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁)
    (hθ₁ : θ₁ < 1) :
    ∃ C > 0, ∀ (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁),
      ‖ouSemigroupL hθ hθθ₁ hθ₁ s hs (ouProjQ (hθ.trans_le hθθ₁) hθ₁.le f)‖ ≤
        C * Real.exp (-s / 2) * ‖f‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_ouSemigroup_spectralGap (N := N) hθ (hθθ₁.trans_lt hθ₁)
  refine ⟨C, hC_pos, fun s hs f ↦ ?_⟩
  have hcomm : ouSemigroupL hθ hθθ₁ hθ₁ s hs (ouProjQ (hθ.trans_le hθθ₁) hθ₁.le f) =
      ouSemigroupL hθ le_rfl (hθθ₁.trans_lt hθ₁) s hs
        (ouProjQ hθ (hθθ₁.trans hθ₁.le) (GaussianWeightedSpace.inclusionL hθθ₁ f)) := by
    ext y
    simp only [ouSemigroupL_apply]
    have hfun : (ouProjQ (hθ.trans_le hθθ₁) hθ₁.le f : EuclideanSpace ℝ (Fin N) → ℝ) =
        (ouProjQ hθ (hθθ₁.trans hθ₁.le) (GaussianWeightedSpace.inclusionL hθθ₁ f) :
          EuclideanSpace ℝ (Fin N) → ℝ) := funext fun z ↦ by
      simp only [ouProjQ_apply, GaussianWeightedSpace.sub_apply, GaussianWeightedSpace.smul_apply,
        ouGaussianX_apply, GaussianWeightedSpace.inclusionL_apply]
    rw [hfun]
  rw [hcomm]
  refine (hC s hs (GaussianWeightedSpace.inclusionL hθθ₁ f)).trans ?_
  have hinc : ‖GaussianWeightedSpace.inclusionL hθθ₁ f‖ ≤ ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (GaussianWeightedSpace.norm_inclusionL_le_one hθθ₁))
  gcongr

/-- Concrete positive spectral-gap constant `C_gap` for `0 < θ ≤ θ₁ < 1` in dimension `N`,
extracted from `exists_ouSemigroup_spectralGap_twoWeight`. -/
def ouSpectralGapConst (N : ℕ) {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1) : ℝ :=
  (exists_ouSemigroup_spectralGap_twoWeight (N := N) hθ hθθ₁ hθ₁).choose

/-- Positivity of `ouSpectralGapConst`. -/
theorem ouSpectralGapConst_pos (N : ℕ) {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1) :
    0 < ouSpectralGapConst N hθ hθθ₁ hθ₁ :=
  (exists_ouSemigroup_spectralGap_twoWeight (N := N) hθ hθθ₁ hθ₁).choose_spec.1

/-- Spectral-gap estimate using `ouSpectralGapConst`: for `0 < θ ≤ θ₁ < 1`, `s ≥ 0`, and
`f ∈ X_{θ₁}`, `‖S(s) (Q f)‖_θ ≤ ouSpectralGapConst N hθ hθθ₁ hθ₁ * exp(-s / 2) * ‖f‖_{θ₁}`. -/
theorem ouSpectralGapConst_spec {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1)
    (s : ℝ) (hs : 0 ≤ s) (f : GaussianWeightedSpace N θ₁) :
    ‖ouSemigroupL hθ hθθ₁ hθ₁ s hs (ouProjQ (hθ.trans_le hθθ₁) hθ₁.le f)‖ ≤
      ouSpectralGapConst N hθ hθθ₁ hθ₁ * Real.exp (-s / 2) * ‖f‖ :=
  (exists_ouSemigroup_spectralGap_twoWeight (N := N) hθ hθθ₁ hθ₁).choose_spec.2 s hs f

/-- Spectral-gap estimate for mean-zero functions `f ∈ X_{θ₁}` (`∫ f = 0`):
`‖S(s) f‖_θ ≤ ouSpectralGapConst N hθ hθθ₁ hθ₁ * exp(-s / 2) * ‖f‖_{θ₁}`. -/
theorem norm_ouSemigroupL_le_of_integral_eq_zero {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁)
    (hθ₁ : θ₁ < 1) (s : ℝ) (hs : 0 ≤ s) {f : GaussianWeightedSpace N θ₁}
    (hf : ∫ y, f y = 0) :
    ‖ouSemigroupL hθ hθθ₁ hθ₁ s hs f‖ ≤
      ouSpectralGapConst N hθ hθθ₁ hθ₁ * Real.exp (-s / 2) * ‖f‖ := by
  have hQ : ouProjQ (hθ.trans_le hθθ₁) hθ₁.le f = f :=
    ouProjQ_eq_self_of_integral_eq_zero (hθ.trans_le hθθ₁) hθ₁.le hf
  simpa only [hQ] using ouSpectralGapConst_spec hθ hθθ₁ hθ₁ s hs f

/-- First-order partial derivative `∂_{y_i} ρ(y) = -(y i / 2) * ouGaussian N y`. -/
def ouGaussianDeriv (N : ℕ) (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(y i / 2) * ouGaussian N y

theorem ouGaussianDeriv_def (N : ℕ) (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    ouGaussianDeriv N i y = -(y i / 2) * ouGaussian N y := by rfl

private theorem ouGaussianDeriv_weighted_le {N : ℕ} {θ : ℝ} (hθ1 : θ < 1) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouGaussianDeriv N i y| ≤
      (4 * Real.pi) ^ (-(N : ℝ) / 2) * (1 + 1 / ((1 - θ) / 4)) := by
  have h1θ : 0 < (1 - θ) / 4 := by linarith
  have hyi : |y i| / 2 ≤ 1 + ‖y‖ ^ 2 := by
    have h1 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    nlinarith [sq_nonneg (‖y‖ - 1), abs_nonneg (y i)]
  rw [ouGaussianDeriv_def, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (ouGaussian_pos N y), ouGaussian_def]
  have hexp : Real.exp (θ * ‖y‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / 4) =
      Real.exp (-((1 - θ) / 4) * ‖y‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hte := mul_exp_neg_le h1θ (t := ‖y‖ ^ 2)
  have he1 : Real.exp (-((1 - θ) / 4) * ‖y‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  calc Real.exp (θ * ‖y‖ ^ 2 / 4) *
        (|y i| / 2 * ((4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)))
      = (4 * Real.pi) ^ (-(N : ℝ) / 2) *
          ((|y i| / 2) * Real.exp (-((1 - θ) / 4) * ‖y‖ ^ 2)) := by rw [← hexp]; ring
    _ ≤ (4 * Real.pi) ^ (-(N : ℝ) / 2) *
          ((1 + ‖y‖ ^ 2) * Real.exp (-((1 - θ) / 4) * ‖y‖ ^ 2)) := by gcongr
    _ = (4 * Real.pi) ^ (-(N : ℝ) / 2) *
          (Real.exp (-((1 - θ) / 4) * ‖y‖ ^ 2) +
            ‖y‖ ^ 2 * Real.exp (-((1 - θ) / 4) * ‖y‖ ^ 2)) := by ring
    _ ≤ (4 * Real.pi) ^ (-(N : ℝ) / 2) * (1 + 1 / ((1 - θ) / 4)) := by gcongr

/-- `ouGaussianDeriv N i` as an element of `GaussianWeightedSpace N θ` for `θ < 1`. -/
def ouGaussianDerivX {N : ℕ} {θ : ℝ} (hθ1 : θ < 1) (i : Fin N) : GaussianWeightedSpace N θ :=
  GaussianWeightedSpace.mkOfBound (θ := θ) (ouGaussianDeriv N i)
    ((((EuclideanSpace.proj i).continuous.div_const 2).neg).mul
      (contDiff_ouGaussian (k := 0) N).continuous)
    (ouGaussianDeriv_weighted_le hθ1 i)

@[simp]
theorem ouGaussianDerivX_apply {N : ℕ} {θ : ℝ} (hθ1 : θ < 1) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin N)) :
    ouGaussianDerivX hθ1 i y = ouGaussianDeriv N i y :=
  GaussianWeightedSpace.mkOfBound_apply _ _ _ y

@[simp]
theorem integral_ouGaussianDeriv_eq_zero (N : ℕ) (i : Fin N) :
    ∫ y, ouGaussianDeriv N i y = 0 := by
  have hodd : ∀ y : EuclideanSpace ℝ (Fin N),
      ouGaussianDeriv N i (-y) = -ouGaussianDeriv N i y := fun y ↦ by
    simp only [ouGaussianDeriv_def, ouGaussian_def, PiLp.neg_apply, norm_neg]; ring
  have h1 := (integral_neg_eq_self (ouGaussianDeriv N i) volume).symm
  simp_rw [hodd, integral_neg] at h1; linarith

/-- Optimality of the spectral-gap decay rate: `S(s) (∂_{y_i} ρ) = exp(-s / 2) * ∂_{y_i} ρ`
for all `s ≥ 0`. -/
theorem ouSemigroupFun_ouGaussianDeriv {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun s (ouGaussianDeriv N i) y = Real.exp (-s / 2) * ouGaussianDeriv N i y := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp
  · set w : ℝ := Real.exp (-s / 2)
    have hw_abs : |w| < 1 := abs_exp_neg_half_lt_one hs'
    have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos hw_abs
    rw [ouSemigroupFun_of_pos hs']
    have hsq : ∀ x : EuclideanSpace ℝ (Fin N),
        mehlerKernel N w y x * ouGaussianDeriv N i x =
          (-(1 / 2) * ouGaussian N y * (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2)) *
            (x i * Real.exp (-(1 / (4 * (1 - w ^ 2))) * ‖x - w • y‖ ^ 2)) := fun x ↦ by
      have hexp : -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - ‖x‖ ^ 2 / 4 =
          -‖y‖ ^ 2 / 4 + -(1 / (4 * (1 - w ^ 2))) * ‖x - w • y‖ ^ 2 := by
        have h1 : ‖y - w • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * w * ⟪y, x⟫ + w ^ 2 * ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        have h2 : ‖x - w • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * w * ⟪y, x⟫ + w ^ 2 * ‖y‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x y, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [h1, h2]; field_simp; ring
      rw [mehlerKernel_def, ouGaussianDeriv_def, ouGaussian_def]
      calc (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
            Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2))) *
            (-(x i / 2) * ((4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4)))
          = (-(1 / 2) * (4 * Real.pi) ^ (-(N : ℝ) / 2) *
              (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2)) *
              (x i * (Real.exp (-‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2))) *
                Real.exp (-‖x‖ ^ 2 / 4))) := by ring
        _ = (-(1 / 2) * ((4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)) *
              (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2)) *
              (x i * Real.exp (-(1 / (4 * (1 - w ^ 2))) * ‖x - w • y‖ ^ 2)) := by
            rw [← Real.exp_add, show -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) + -‖x‖ ^ 2 / 4 =
              -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) - ‖x‖ ^ 2 / 4 by ring, hexp, Real.exp_add]; ring
        _ = (-(1 / 2) * ouGaussian N y * (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2)) *
              (x i * Real.exp (-(1 / (4 * (1 - w ^ 2))) * ‖x - w • y‖ ^ 2)) := by
            rw [ouGaussian_def]
    have hfun_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦
        mehlerKernel N w y x * ouGaussianDeriv N i x) = fun x ↦
        (-(1 / 2) * ouGaussian N y * (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2)) *
          (x i * Real.exp (-(1 / (4 * (1 - w ^ 2))) * ‖x - w • y‖ ^ 2)) := funext hsq
    rw [hfun_eq, integral_const_mul]
    set a : ℝ := 1 / (4 * (1 - w ^ 2))
    have ha : 0 < a := by positivity
    have hshift : (∫ x : EuclideanSpace ℝ (Fin N), x i * Real.exp (-a * ‖x - w • y‖ ^ 2)) =
        ∫ z : EuclideanSpace ℝ (Fin N), (z i + w * y i) * Real.exp (-a * ‖z‖ ^ 2) := by
      rw [← integral_add_right_eq_self
        (fun x : EuclideanSpace ℝ (Fin N) ↦ x i * Real.exp (-a * ‖x - w • y‖ ^ 2)) (w • y)]
      congr 1 with z
      rw [add_sub_cancel_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hodd_z : ∫ z : EuclideanSpace ℝ (Fin N), z i * Real.exp (-a * ‖z‖ ^ 2) = 0 := by
      have h1 := (integral_neg_eq_self
        (fun z : EuclideanSpace ℝ (Fin N) ↦ z i * Real.exp (-a * ‖z‖ ^ 2)) volume).symm
      have h2 : (fun z : EuclideanSpace ℝ (Fin N) ↦ (-z) i * Real.exp (-a * ‖-z‖ ^ 2)) =
          fun z ↦ -(z i * Real.exp (-a * ‖z‖ ^ 2)) := funext fun z ↦ by
        simp [PiLp.neg_apply, norm_neg]
      rw [h2, integral_neg] at h1; linarith
    have hint_z1 : Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦
        z i * Real.exp (-a * ‖z‖ ^ 2)) := by
      refine ((integrable_exp_neg_mul_norm_sq (by positivity : 0 < a / 2)).const_mul
        (1 + 1 / (a / 2))).mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hzi : |z i| ≤ 1 + ‖z‖ ^ 2 :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i : |z i| ≤ ‖z‖).trans
          (by nlinarith [sq_nonneg (‖z‖ - 1)])
      have hexp_s : Real.exp (-a * ‖z‖ ^ 2) =
          Real.exp (-(a / 2) * ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he1 : Real.exp (-(a / 2) * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
      have hte := mul_exp_neg_le (c := a / 2) (by positivity) (t := ‖z‖ ^ 2)
      calc |z i| * Real.exp (-a * ‖z‖ ^ 2)
          ≤ (1 + ‖z‖ ^ 2) * (Real.exp (-(a / 2) * ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2)) := by
            rw [hexp_s]; gcongr
        _ = (Real.exp (-(a / 2) * ‖z‖ ^ 2) + ‖z‖ ^ 2 * Real.exp (-(a / 2) * ‖z‖ ^ 2)) *
              Real.exp (-(a / 2) * ‖z‖ ^ 2) := by ring
        _ ≤ (1 + 1 / (a / 2)) * Real.exp (-(a / 2) * ‖z‖ ^ 2) := by gcongr
    have heval : ∫ z : EuclideanSpace ℝ (Fin N), (z i + w * y i) * Real.exp (-a * ‖z‖ ^ 2) =
        (w * y i) * (4 * Real.pi * (1 - w ^ 2)) ^ ((N : ℝ) / 2) := by
      simp_rw [add_mul]
      rw [integral_add hint_z1 ((integrable_exp_neg_mul_norm_sq ha).const_mul _), hodd_z, zero_add,
        integral_const_mul, integral_exp_neg_mul_norm_sq ha,
        show Real.pi / a = 4 * Real.pi * (1 - w ^ 2) by simp only [a]; field_simp]
    rw [hshift, heval, ouGaussianDeriv_def]
    have hcancel : (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
        (4 * Real.pi * (1 - w ^ 2)) ^ ((N : ℝ) / 2) = 1 := by
      rw [neg_div, Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
    calc -(1 / 2) * ouGaussian N y * (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
          (w * y i * (4 * Real.pi * (1 - w ^ 2)) ^ ((N : ℝ) / 2))
        = w * (-(y i / 2) * ouGaussian N y) *
            ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
              (4 * Real.pi * (1 - w ^ 2)) ^ ((N : ℝ) / 2)) := by ring
      _ = w * (-(y i / 2) * ouGaussian N y) := by rw [hcancel, mul_one]

end SpectralGap

end TauCeti.PDE
