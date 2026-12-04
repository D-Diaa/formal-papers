module

public import PaperLib.Analysis.HarmonicAnalysis.RoughKernel
public import PaperLib.Analysis.VariableExponent.Maximal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Rough Fractional Integral Operators and Constant-Exponent Boundedness

This module defines the extended nonnegative rough fractional integral operator
$$I_{|\Omega|, \theta}(f)(x) := \int_{\mathbb{R}^n} \frac{|\Omega(x - y)|}{|x - y|^{n - \theta}}
  \lVert f(y) \rVert \, dy$$
on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) with Lebesgue measure, establishes its basic API,
exterior polar integration, spherical $L^t(S^{n-1})$ monotonicity, Young's convolution inequality
for extended nonnegative functions, the local dyadic-ball rough maximal estimate, and
constant-exponent boundedness $L^p(\mathbb{R}^n) \to L^q(\mathbb{R}^n)$.

## Main declarations

* `MeasureTheory.eRoughRieszPotential`: extended nonnegative rough fractional integral operator
  with complete same-file API (`eRoughRieszPotential_def`, `eRoughRieszPotential_enorm`,
  `eRoughRieszPotential_mono_ae`, `eRoughRieszPotential_congr_ae`, `eRoughRieszPotential_zero`,
  `eRoughRieszPotential_const_smul`, `eRoughRieszPotential_const_mul_ennreal`,
  `eRoughRieszPotential_const_smul_kernel`, `eRoughRieszPotential_add_le`,
  `eRoughRieszPotential_tsum_le`, `measurable_eRoughRieszPotential`,
  `enorm_integral_roughRiesz_le`).
* `MeasureTheory.ae_zero_of_eSphereLpNorm_eq_zero`,
  `MeasureTheory.setLIntegral_compl_ball_roughKernel_rpow_eq`,
  `MeasureTheory.eSphereLpNorm_le_of_le`: vanishing propagation from the unit sphere, exterior
  polar integration for rough Riesz kernels, and monotonicity of spherical $L^t(S^{n-1})$ norms.
* `MeasureTheory.lintegral_conv_rpow_le`: Young's convolution inequality for extended nonnegative
  functions on additive Haar measure spaces.
* `MeasureTheory.setLIntegral_ball_roughRiesz_le`: inner-ball rough Riesz domination by the
  $s'$-power Hardy–Littlewood maximal function.
* `MeasureTheory.exists_eLpNorm_eRoughRieszPotential_le`: constant-exponent $L^p \to L^q$
  boundedness of `eRoughRieszPotential` via Hedberg's dyadic-ball optimization and the
  Hardy–Littlewood maximal inequality.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. The Rough Fractional Integral Operator (`def:varlp-rough-frac-op`) -/

section RoughRieszPotential

private lemma enorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-- Extended nonnegative rough fractional integral operator on `EuclideanSpace ℝ (Fin n)`:
`eRoughRieszPotential Ω θ f x = ∫⁻ y, ‖x - y‖ₑ ^ (θ - n) * ‖Ω (x - y)‖ₑ * ‖f y‖ₑ`. -/
noncomputable def eRoughRieszPotential {n : ℕ} {F : Type*} [ENorm F]
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * ‖f y‖ₑ

/-- Definitional unfolding of `MeasureTheory.eRoughRieszPotential`. -/
theorem eRoughRieszPotential_def {n : ℕ} {F : Type*} [ENorm F]
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ f x =
      ∫⁻ y, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * ‖f y‖ₑ := by rfl

/-- `eRoughRieszPotential` depends on `f` only through its pointwise `enorm`. -/
@[simp] theorem eRoughRieszPotential_enorm {n : ℕ} {F : Type*} [ENorm F]
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (f : EuclideanSpace ℝ (Fin n) → F) :
    eRoughRieszPotential Ω θ (fun y ↦ ‖f y‖ₑ) = eRoughRieszPotential Ω θ f := by
  funext x; simp only [eRoughRieszPotential_def, eNorm_eq_self]

/-- Almost-everywhere monotonicity of `eRoughRieszPotential` in the function argument. -/
theorem eRoughRieszPotential_mono_ae {n : ℕ} {F G : Type*} [ENorm F] [ENorm G]
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → F} {g : EuclideanSpace ℝ (Fin n) → G}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ f x ≤ eRoughRieszPotential Ω θ g x :=
  lintegral_mono_ae (h.mono fun _ hy ↦ by gcongr)

/-- Almost-everywhere congruence invariance of `eRoughRieszPotential` in the function argument. -/
theorem eRoughRieszPotential_congr_ae {n : ℕ} {F G : Type*} [ENorm F] [ENorm G]
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → F} {g : EuclideanSpace ℝ (Fin n) → G}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ = ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ f x = eRoughRieszPotential Ω θ g x :=
  lintegral_congr_ae (h.mono fun _ hy ↦ by simp only [hy])

/-- `eRoughRieszPotential` vanishes identically on the zero function. -/
@[simp] theorem eRoughRieszPotential_zero {n : ℕ} {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ (0 : EuclideanSpace ℝ (Fin n) → F) x = 0 := by
  simp [eRoughRieszPotential_def]

/-- Positive homogeneity of `eRoughRieszPotential` under scalar multiplication on the function. -/
@[simp] theorem eRoughRieszPotential_const_smul {n : ℕ} {𝕜 F : Type*} [NNNorm 𝕜] [ENorm F]
    [SMul 𝕜 F] [ENormSMulClass 𝕜 F] (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (c : 𝕜) (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ (c • f) x = ‖c‖ₑ * eRoughRieszPotential Ω θ f x := by
  rw [eRoughRieszPotential_def, eRoughRieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_congr fun y ↦ by simp only [Pi.smul_apply, eNorm_smul]; ring

/-- Positive homogeneity of `eRoughRieszPotential` under multiplication by a finite `ℝ≥0∞`
scalar. -/
theorem eRoughRieszPotential_const_mul_ennreal {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ (fun y ↦ c * u y) x = c * eRoughRieszPotential Ω θ u x := by
  rw [eRoughRieszPotential_def, eRoughRieszPotential_def, ← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun y ↦ by simp only [eNorm_eq_self]; ring

/-- Positive homogeneity of `eRoughRieszPotential` under scaling the rough kernel `Ω`. -/
theorem eRoughRieszPotential_const_smul_kernel {n : ℕ} {F : Type*} [ENorm F]
    (c : ℝ) (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential (c • Ω) θ f x = ‖c‖ₑ * eRoughRieszPotential Ω θ f x := by
  rw [eRoughRieszPotential_def, eRoughRieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_congr fun y ↦ by simp only [Pi.smul_apply, eNorm_smul]; ring

private lemma aemeasurable_roughKernel_sub {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEMeasurable (fun y ↦ ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ) volume :=
  ((continuous_const.sub continuous_id).eNorm.measurable.pow_const _).aemeasurable.mul
    (hΩ.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin n)))
        x).quasiMeasurePreserving)

/-- Subadditivity of `eRoughRieszPotential`. -/
theorem eRoughRieszPotential_add_le {n : ℕ} {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] {Ω : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    (hΩ : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume) {f g : EuclideanSpace ℝ (Fin n) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ (f + g) x ≤
      eRoughRieszPotential Ω θ f x + eRoughRieszPotential Ω θ g x := by
  rw [eRoughRieszPotential_def, eRoughRieszPotential_def, eRoughRieszPotential_def]
  exact (lintegral_mono fun y ↦ by
    simp only [Pi.mul_apply]; rw [← mul_add]
    exact mul_le_mul_right (eNorm_add_le (f y) (g y)) _).trans_eq
    (lintegral_add_left' ((aemeasurable_roughKernel_sub hΩ θ x).mul hf) _)

/-- Countable subadditivity of `eRoughRieszPotential` for extended nonnegative functions. -/
theorem eRoughRieszPotential_tsum_le {n : ℕ} {ι : Type*} [Countable ι]
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    (hΩ : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume)
    {u : ι → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hu : ∀ i, AEMeasurable (u i) volume) (x : EuclideanSpace ℝ (Fin n)) :
    eRoughRieszPotential Ω θ (fun y ↦ ∑' i, u i y) x ≤
      ∑' i, eRoughRieszPotential Ω θ (u i) x := by
  simp only [eRoughRieszPotential_def, eNorm_eq_self]
  have heq : (fun y ↦ ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * ∑' i, u i y) =
      fun y ↦ ∑' i, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u i y :=
    funext fun _ ↦ ENNReal.tsum_mul_left.symm
  rw [heq]
  exact (lintegral_tsum fun i ↦ (aemeasurable_roughKernel_sub hΩ θ x).mul (hu i)).le

/-- Borel measurability of `x ↦ eRoughRieszPotential Ω θ f x` whenever `‖Ω ·‖ₑ` and `‖f ·‖ₑ` are
Lebesgue-a.e. measurable. -/
theorem measurable_eRoughRieszPotential {n : ℕ} {F : Type*} [ENorm F]
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}
    (hΩ : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    Measurable (eRoughRieszPotential Ω θ f) := by
  let g := hΩ.mk (fun z ↦ ‖Ω z‖ₑ)
  let u := hf.mk (fun y ↦ ‖f y‖ₑ)
  have hfun : eRoughRieszPotential Ω θ f =
      fun x ↦ ∫⁻ y, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * g (x - y) * u y := by
    funext x
    rw [eRoughRieszPotential_def]
    have hsub := (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin n)))
      x).quasiMeasurePreserving.ae_eq_comp hΩ.ae_eq_mk
    refine lintegral_congr_ae ?_
    filter_upwards [hsub, hf.ae_eq_mk] with y hy1 hy2
    simp only [Function.comp_apply] at hy1
    rw [hy1, hy2]
  rw [hfun]
  have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 - p.2) := continuous_sub.measurable
  exact (((hsub.eNorm.pow_const _).mul (hΩ.measurable_mk.comp hsub)).mul
    (hf.measurable_mk.comp measurable_snd)).lintegral_prod_right'

/-- Pointwise domination of the Bochner rough fractional integral by `eRoughRieszPotential`. -/
theorem enorm_integral_roughRiesz_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∫ y, (‖x - y‖ ^ (θ - (n : ℝ)) * Ω (x - y)) • f y‖ₑ ≤ eRoughRieszPotential Ω θ f x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_smul, eNorm_mul]; gcongr
  rcases eq_or_ne (x - y) 0 with h0 | hne
  · rw [h0, norm_zero, eNorm_zero]
    rcases lt_trichotomy (θ - (n : ℝ)) 0 with hlt | heq | hgt
    · rw [Real.zero_rpow hlt.ne, eNorm_zero]; exact zero_le
    · rw [heq, Real.rpow_zero, ENNReal.rpow_zero]; simp
    · rw [Real.zero_rpow hgt.ne', eNorm_zero, ENNReal.zero_rpow_of_pos hgt]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos.le _), enorm_eq_ofReal_norm,
      ENNReal.ofReal_rpow_of_pos hpos]

end RoughRieszPotential

/-! ### 2. Exterior Polar Integration, Spherical Monotonicity, Young & Constant-Exponent Bound -/

section PolarYoungAndConstantExp

private lemma nontrivial_euclideanSpace {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)

/-- If a degree-zero homogeneous kernel `Ω` with strongly measurable sphere restriction has
`eSphereLpNorm s Ω = 0` for some `s > 0`, then `Ω = 0` Lebesgue-almost everywhere on `ℝⁿ`. -/
theorem ae_zero_of_eSphereLpNorm_eq_zero {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (h0 : eSphereLpNorm s Ω = 0) : Ω =ᵐ[volume] 0 := by
  have hint0 : ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω u‖ₑ ^ s
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
    rw [eSphereLpNorm_eq_lintegral_rpow hs hmeas, ENNReal.rpow_eq_zero_iff] at h0
    exact h0.elim And.left fun h ↦ by linarith [one_div_pos.mpr hs]
  have hΩ_vol : AEStronglyMeasurable Ω volume := hΩ.aestronglyMeasurable_volume hmeas
  have hball : ∀ k : ℕ, ∀ᵐ u ∂(volume.restrict (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))), Ω u = 0 := fun k ↦ by
    have hshell : {u : EuclideanSpace ℝ (Fin n) | 0 ≤ ‖u‖ ∧ ‖u‖ ≤ (k : ℝ) + 1} =
        Metric.closedBall 0 ((k : ℝ) + 1) := by ext u; simp [norm_nonneg]
    have hle := setLIntegral_radialShell_enorm_rpow_le (n := n) (r₁ := 0) (r₂ := (k : ℝ) + 1)
      le_rfl (by positivity) s hΩ hmeas
    rw [hshell, hint0, mul_zero] at hle
    filter_upwards [(lintegral_eq_zero_iff' (hΩ_vol.restrict.eNorm.pow_const s)).mp
      (nonpos_iff_eq_zero.mp hle)] with u hu
    simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff] at hu
    exact hu.elim (fun h ↦ eNorm_eq_zero.mp h.1) fun h ↦ by linarith
  have hunion : (⋃ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) =
      univ := by
    ext u; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    exact ⟨Nat.floor ‖u‖, (Nat.lt_floor_add_one ‖u‖).le⟩
  have hae := (ae_restrict_iUnion_iff (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (s := fun k : ℕ ↦ Metric.closedBall 0 ((k : ℝ) + 1)) (p := fun u ↦ Ω u = 0)).mpr hball
  simpa [hunion, Filter.EventuallyEq] using hae

/-- Exterior polar-coordinate `lintegral` identity for the rough Riesz kernel
`z ↦ (‖z‖ₑ ^ (θ - n) * ‖Ω z‖ₑ) ^ t` outside `Metric.ball 0 R` (`R > 0`, `t > 0`,
`(n - θ) * t > n`). -/
theorem setLIntegral_compl_ball_roughKernel_rpow_eq {n : ℕ} [NeZero n] {R θ t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hnt : (n : ℝ) < ((n : ℝ) - θ) * t)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
        (‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) ^ t =
      ENNReal.ofReal (R ^ ((θ - (n : ℝ)) * t + (n : ℝ)) / (((n : ℝ) - θ) * t - (n : ℝ))) *
        ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω u‖ₑ ^ t
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  let μ : Measure E := volume
  let S : Set E := (Metric.ball (0 : E) R)ᶜ
  let F : E → ℝ≥0∞ := S.indicator (fun z ↦ (‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) ^ t)
  have h1 : ∫⁻ z in S, (‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) ^ t ∂μ =
      ∫⁻ z : ({0}ᶜ : Set E), F z ∂(μ.comap Subtype.val) := by
    rw [← lintegral_indicator measurableSet_ball.compl,
      lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl, restrict_compl_singleton]
  let g_rad : Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun r ↦ (Ici R).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ ((θ - (n : ℝ)) * t))) (r : ℝ)
  have h2 : ∫⁻ z : ({0}ᶜ : Set E), F z ∂(μ.comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ), (‖Ω (p.1 : E)‖ₑ ^ t) * g_rad p.2
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      (homeomorphUnitSphereProd E).measurableEmbedding]
    refine lintegral_congr fun x ↦ ?_
    have hrad := TauCeti.homeomorphUnitSphereProd_snd_smul_fst x
    set p := homeomorphUnitSphereProd E x
    have hp_pos : 0 < (p.2 : ℝ) := p.2.2
    have hnorm : ‖(x : E)‖ = (p.2 : ℝ) := by
      rw [← hrad, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg hp_pos.le]
    have hval : Ω (x : E) = Ω (p.1 : E) := by rw [← hrad, hΩ hp_pos (p.1 : E)]
    by_cases hmem : R ≤ (p.2 : ℝ)
    · have hxS : (x : E) ∈ S := by simp [S, hnorm, hmem]
      simp only [F, indicator_of_mem hxS, g_rad,
        indicator_of_mem (show (p.2 : ℝ) ∈ Ici R from hmem)]
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul, hval, enorm_eq_ofReal_norm,
        hnorm, ENNReal.ofReal_rpow_of_pos hp_pos, mul_comm]
    · have hxS : (x : E) ∉ S := by simp [S, hnorm, hmem]
      simp only [F, indicator_of_notMem hxS, g_rad,
        indicator_of_notMem (show (p.2 : ℝ) ∉ Ici R from hmem), mul_zero]
  have hf₂ : AEMeasurable g_rad (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
    (((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
      measurableSet_Ici).comp measurable_subtype_coe).aemeasurable
  have hn1 : 1 ≤ n := NeZero.pos n
  set a : ℝ := (θ - (n : ℝ)) * t + (n : ℝ) - 1
  have ha_lt : a < -1 := by dsimp only [a]; linarith
  have hrad_calc : ∫⁻ r : Ioi (0 : ℝ), g_rad r ∂(Measure.volumeIoiPow (n - 1)) =
      ENNReal.ofReal (R ^ ((θ - (n : ℝ)) * t + (n : ℝ)) / (((n : ℝ) - θ) * t - (n : ℝ))) := by
    rw [TauCeti.lintegral_volumeIoiPow]
    have hcongr : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
          (Ici R).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ ((θ - (n : ℝ)) * t))) r =
        ∫⁻ r in Ioi (0 : ℝ), (Ici R).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ a)) r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
      by_cases hmem : r ∈ Ici R
      · simp only [indicator_of_mem hmem]
        rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← Real.rpow_natCast,
          ← Real.rpow_add hr0, Nat.cast_sub hn1, Nat.cast_one]
        congr 2; dsimp only [a]; ring
      · simp [indicator_of_notMem hmem]
    have hinter : Ici R ∩ Ioi (0 : ℝ) = Ici R :=
      inter_eq_left.mpr fun r (hr : R ≤ r) ↦ hR.trans_le hr
    rw [hcongr, setLIntegral_indicator measurableSet_Ici, hinter,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha_lt hR)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : R < r) ↦
          Real.rpow_nonneg (hR.trans hr).le a),
      integral_Ioi_rpow_of_lt ha_lt hR]
    congr 1
    have ha1 : a + 1 = (θ - (n : ℝ)) * t + (n : ℝ) := by dsimp only [a]; ring
    have ha2 : -(a + 1) = ((n : ℝ) - θ) * t - (n : ℝ) := by dsimp only [a]; ring
    rw [neg_div, ← div_neg, ha2, ha1]
  rw [show (volume : Measure E) = μ from rfl, h1, h2,
    lintegral_prod_mul (hmeas.eNorm.pow_const t) hf₂, finrank_euclideanSpace_fin, mul_comm,
    hrad_calc]

/-- Monotonicity of spherical $L^t(S^{n-1})$ norms for `0 < t ≤ s`. -/
theorem eSphereLpNorm_le_of_le {n : ℕ} {t s : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    eSphereLpNorm t Ω ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^ (1 / t - 1 / s) *
        eSphereLpNorm s Ω := by
  have hs : 0 < s := ht.trans_le hts
  rw [eSphereLpNorm_def, eSphereLpNorm_def, mul_comm]
  simpa [ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hs.le] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (ENNReal.ofReal_le_ofReal hts) (ENNReal.ofReal_pos.mpr ht)

/-- **Young's convolution inequality** for extended nonnegative functions on an additive Haar
measure space: if `1 < r`, `1 < p`, `1 < q`, and `1 / r + 1 / p = 1 + 1 / q`, then
`∫⁻ x, (∫⁻ y, k (x - y) * u y ∂μ) ^ q ∂μ ≤ (∫⁻ z, k z ^ r ∂μ) ^ (q / r) *
(∫⁻ y, u y ^ p ∂μ) ^ (q / p)`. -/
theorem lintegral_conv_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {r p q : ℝ} (hr : 1 < r) (hp : 1 < p) (hq : 1 < q)
    (hrel : 1 / r + 1 / p = 1 + 1 / q) {k u : E → ℝ≥0∞}
    (hk : AEMeasurable k μ) (hu : AEMeasurable u μ) :
    ∫⁻ x, (∫⁻ y, k (x - y) * u y ∂μ) ^ q ∂μ ≤
      (∫⁻ z, k z ^ r ∂μ) ^ (q / r) * (∫⁻ y, u y ^ p ∂μ) ^ (q / p) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let k' := hk.mk k; let u' := hu.mk u
  have hk'_meas : Measurable k' := hk.measurable_mk
  have hu'_meas : Measurable u' := hu.measurable_mk
  have hconv_eq : ∀ x, ∫⁻ y, k (x - y) * u y ∂μ = ∫⁻ y, k' (x - y) * u' y ∂μ := fun x ↦ by
    have hsub := (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae_eq_comp
      hk.ae_eq_mk
    refine lintegral_congr_ae ?_
    filter_upwards [hsub, hu.ae_eq_mk] with y hy1 hy2
    simp only [Function.comp_apply] at hy1; rw [hy1, hy2]
  have hk_eq : ∫⁻ z, k z ^ r ∂μ = ∫⁻ z, k' z ^ r ∂μ :=
    lintegral_congr_ae (hk.ae_eq_mk.mono fun _ hy ↦ congrArg (· ^ r) hy)
  have hu_eq : ∫⁻ y, u y ^ p ∂μ = ∫⁻ y, u' y ^ p ∂μ :=
    lintegral_congr_ae (hu.ae_eq_mk.mono fun _ hy ↦ congrArg (· ^ p) hy)
  simp_rw [hconv_eq]
  rw [hk_eq, hu_eq]
  set Kr : ℝ≥0∞ := ∫⁻ z, k' z ^ r ∂μ
  set Up : ℝ≥0∞ := ∫⁻ y, u' y ^ p ∂μ
  rcases eq_or_ne Kr 0 with hKr0 | hKr_ne0
  · have hk0 : ∀ᵐ z ∂μ, k' z = 0 :=
      ((lintegral_eq_zero_iff (hk'_meas.pow_const r)).mp hKr0).mono fun _ hz ↦
        (ENNReal.rpow_eq_zero_iff.mp hz).elim And.left fun h ↦ by linarith
    have hzero : ∀ x, ∫⁻ y, k' (x - y) * u' y ∂μ = 0 := fun x ↦
      (lintegral_congr_ae (((Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae
        hk0).mono fun y hy ↦ by simp [hy])).trans lintegral_zero
    simp [hzero, ENNReal.zero_rpow_of_pos hq0]
  rcases eq_or_ne Up 0 with hUp0 | hUp_ne0
  · have hu0 : ∀ᵐ y ∂μ, u' y = 0 :=
      ((lintegral_eq_zero_iff (hu'_meas.pow_const p)).mp hUp0).mono fun _ hy ↦
        (ENNReal.rpow_eq_zero_iff.mp hy).elim And.left fun h ↦ by linarith
    have hzero : ∀ x, ∫⁻ y, k' (x - y) * u' y ∂μ = 0 := fun x ↦
      (lintegral_congr_ae (hu0.mono fun y hy ↦ by simp [hy])).trans lintegral_zero
    simp [hzero, ENNReal.zero_rpow_of_pos hq0]
  rcases eq_or_ne Kr ⊤ with hKr_top | hKr_fin
  · rw [hKr_top, ENNReal.top_rpow_of_pos (div_pos hq0 hr0),
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hUp_ne0)
        (div_pos hq0 hp0).le).ne']
    exact le_top
  rcases eq_or_ne Up ⊤ with hUp_top | hUp_fin
  · rw [hUp_top, ENNReal.top_rpow_of_pos (div_pos hq0 hp0),
      ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hKr_ne0) hKr_fin).ne']
    exact le_top
  have h1p : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have h1r : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hr0).mpr hr)
  have hpq : p < q := (one_div_lt_one_div hq0 hp0).mp (by linarith)
  set p1 : ℝ := (1 - 1 / p)⁻¹
  have hp1_conj : p1.HolderConjugate p := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [p1]; rw [one_lt_inv_iff₀]; exact ⟨h1p, by linarith [one_div_pos.mpr hp0]⟩,
      by dsimp only [p1]; rw [inv_inv, one_div]; ring⟩
  set p2 : ℝ := q / p
  set q2 : ℝ := (1 - p / q)⁻¹
  have hp2_conj : p2.HolderConjugate q2 := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hp0).mpr hpq, by dsimp only [p2, q2]; rw [inv_div, inv_inv]; ring⟩
  set C0 : ℝ≥0∞ := Kr ^ (q * (1 - 1 / p)) * Up ^ (q * (1 / p - 1 / q))
  have hpt : ∀ x, (∫⁻ y, k' (x - y) * u' y ∂μ) ^ q ≤
      C0 * ∫⁻ y, k' (x - y) ^ r * u' y ^ p ∂μ := fun x ↦ by
    let B : E → ℝ≥0∞ := fun y ↦ k' (x - y) ^ (r * (1 - 1 / p))
    let AC : E → ℝ≥0∞ := fun y ↦ (k' (x - y) ^ r * u' y ^ p) ^ (1 / q) * u' y ^ (p * (1 - 1 / r))
    have hfac : ∀ y, k' (x - y) * u' y = B y * AC y := fun y ↦ by
      dsimp only [B, AC]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have he1 : r * (1 - 1 / p) + r * (1 / q) = 1 := by
        have : 1 - 1 / p + 1 / q = 1 / r := by linarith
        calc r * (1 - 1 / p) + r * (1 / q) = r * (1 - 1 / p + 1 / q) := by ring
          _ = r * (1 / r) := by rw [this]
          _ = 1 := mul_one_div_cancel hr0.ne'
      have he2 : p * (1 / q) + p * (1 - 1 / r) = 1 := by
        have : 1 / q + (1 - 1 / r) = 1 / p := by linarith
        calc p * (1 / q) + p * (1 - 1 / r) = p * (1 / q + (1 - 1 / r)) := by ring
          _ = p * (1 / p) := by rw [this]
          _ = 1 := mul_one_div_cancel hp0.ne'
      calc k' (x - y) * u' y
        _ = (k' (x - y) ^ (r * (1 - 1 / p)) * k' (x - y) ^ (r * (1 / q))) *
              (u' y ^ (p * (1 / q)) * u' y ^ (p * (1 - 1 / r))) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), he1,
              ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), he2,
              ENNReal.rpow_one, ENNReal.rpow_one]
        _ = _ := by ring
    have hk_sub : Measurable (fun y ↦ k' (x - y)) :=
      hk'_meas.comp (continuous_const.sub continuous_id).measurable
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp1_conj (f := B) (g := AC)
      (hk_sub.pow_const _).aemeasurable
      ((((hk_sub.pow_const r).mul (hu'_meas.pow_const p)).pow_const _).mul
        (hu'_meas.pow_const _)).aemeasurable
    simp_rw [Pi.mul_apply, ← hfac] at h1
    have hB_int : ∫⁻ y, B y ^ p1 ∂μ = Kr := by
      simp_rw [B, ← ENNReal.rpow_mul, mul_assoc, p1, mul_inv_cancel₀ h1p.ne', mul_one]
      exact lintegral_sub_left_eq_self (fun z ↦ k' z ^ r) x
    have hAC_int : ∫⁻ y, AC y ^ p ∂μ ≤
        (∫⁻ y, k' (x - y) ^ r * u' y ^ p ∂μ) ^ (p / q) * Up ^ (1 - p / q) := by
      have hACp : ∀ y, AC y ^ p =
          (k' (x - y) ^ r * u' y ^ p) ^ (p / q) * (u' y ^ p) ^ (1 - p / q) := fun y ↦ by
        dsimp only [AC]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, one_div_mul_eq_div]
        have : p * (1 - 1 / r) * p = p * (1 - p / q) := by
          have : 1 - 1 / r = 1 / p - 1 / q := by linarith
          rw [this]; field_simp [hp0.ne', hq0.ne']
        rw [this]
      have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp2_conj
        (((hk_sub.pow_const r).mul (hu'_meas.pow_const p)).pow_const (p / q)).aemeasurable
        ((hu'_meas.pow_const p).pow_const (1 - p / q)).aemeasurable
      simp_rw [Pi.mul_apply, ← hACp] at h2
      have h1pq : 0 < 1 - p / q := sub_pos.mpr ((div_lt_one hq0).mpr hpq)
      simp_rw [← ENNReal.rpow_mul, p2, q2, div_mul_div_cancel₀ hq0.ne', div_self hp0.ne',
        mul_inv_cancel_right₀ h1pq.ne' p, ENNReal.rpow_one, one_div_div, one_div, inv_inv] at h2
      exact h2
    rw [hB_int, show 1 / p1 = 1 - 1 / p by dsimp only [p1]; rw [one_div, inv_inv]] at h1
    have hstep := h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hAC_int (by positivity)) _)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hstep
    have hqstep := ENNReal.rpow_le_rpow hstep hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul] at hqstep
    have heA : p / q * (1 / p * q) = 1 := by field_simp [hp0.ne', hq0.ne']
    have heU : (1 - p / q) * (1 / p * q) = q * (1 / p - 1 / q) := by
      field_simp [hp0.ne', hq0.ne']
    rw [heA, ENNReal.rpow_one, heU, mul_comm (1 - 1 / p) q] at hqstep
    exact hqstep.trans_eq (by dsimp only [C0]; ring)
  have hC0_fin : C0 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hKr_fin)
    (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr
      (one_div_le_one_div_of_le hp0 hpq.le))) hUp_fin)
  have hton : ∫⁻ x, ∫⁻ y, k' (x - y) ^ r * u' y ^ p ∂μ ∂μ = Kr * Up := by
    have hprod : Measurable (fun z : E × E ↦ k' (z.1 - z.2) ^ r * u' z.2 ^ p) :=
      ((hk'_meas.comp continuous_sub.measurable).pow_const r).mul
        ((hu'_meas.comp measurable_snd).pow_const p)
    rw [lintegral_lintegral_swap hprod.aemeasurable]
    have hinner : ∀ y, ∫⁻ x, k' (x - y) ^ r * u' y ^ p ∂μ = Kr * u' y ^ p := fun y ↦ by
      have hm : Measurable (fun x : E ↦ k' (x - y) ^ r) :=
        (hk'_meas.comp (continuous_id.sub continuous_const).measurable).pow_const r
      rw [lintegral_mul_const _ hm]
      exact congrArg (· * u' y ^ p) (lintegral_sub_right_eq_self (fun z ↦ k' z ^ r) y)
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hKr_fin]
  calc
    ∫⁻ x, (∫⁻ y, k' (x - y) * u' y ∂μ) ^ q ∂μ
      ≤ ∫⁻ x, C0 * ∫⁻ y, k' (x - y) ^ r * u' y ^ p ∂μ ∂μ := lintegral_mono hpt
    _ = C0 * (Kr * Up) := by rw [lintegral_const_mul' _ _ hC0_fin, hton]
    _ = (Kr ^ (q * (1 - 1 / p)) * Kr ^ (1 : ℝ)) * (Up ^ (q * (1 / p - 1 / q)) * Up ^ (1 : ℝ)) := by
        dsimp only [C0]; simp only [ENNReal.rpow_one]; ring
    _ = Kr ^ (q / r) * Up ^ (q / p) := by
        have h1 : q * (1 - 1 / p) + 1 = q / r := by
          have : 1 - 1 / p + 1 / q = 1 / r := by linarith
          calc q * (1 - 1 / p) + 1 = q * (1 - 1 / p + 1 / q) := by field_simp [hq0.ne']
            _ = q * (1 / r) := by rw [this]
            _ = q / r := by ring
        have h2 : q * (1 / p - 1 / q) + 1 = q / p := by field_simp [hp0.ne', hq0.ne']; ring
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one, h1,
          ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hq0.le (sub_nonneg.mpr
            (one_div_le_one_div_of_le hp0 hpq.le))) zero_le_one, h2]

/-- **Local dyadic-ball rough maximal estimate**: for `n ≥ 1`, `0 < θ < n`, and `1 < s`, there
exists `C > 0` depending only on `n, θ, s` such that for every degree-zero homogeneous `Ω` with
strongly measurable sphere restriction, every `u : ℝⁿ → ℝ≥0∞` that is a.e. measurable, every
`x : ℝⁿ`, and every `r > 0`, the integral of `‖x - y‖ ^ (θ - n) * |Ω(x - y)| * u y` over
`Metric.ball x r` is bounded by
`C * r ^ θ * eSphereLpNorm s Ω * (maximalFunction volume (u ^ s') x) ^ (1 / s')` where
`s' = s / (s - 1)`. -/
theorem setLIntegral_ball_roughRiesz_le {n : ℕ} [NeZero n] {θ s : ℝ}
    (hθ : 0 < θ) (hθn : θ < (n : ℝ)) (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
      IsHomogeneousDegZero Ω →
      AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Ω u)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), AEMeasurable u volume →
        ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          ∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
            ENNReal.ofReal C * ENNReal.ofReal (r ^ θ) * eSphereLpNorm s Ω *
              (TauCeti.maximalFunction volume (fun y ↦ u y ^ (s / (s - 1))) x) ^
                (1 / (s / (s - 1))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs0 : 0 < s := zero_lt_one.trans hs
  set s' : ℝ := s / (s - 1)
  have hs'_conj : s.HolderConjugate s' := Real.holderConjugate_iff.mpr
    ⟨hs, by dsimp only [s']; field_simp [(sub_pos.mpr hs).ne']; ring⟩
  have hs'0 : 0 < s' := hs'_conj.symm.pos
  set ω_n : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    measure_ball_lt_top.ne
  have h2θ_lt : (2 : ℝ) ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ)
  have h2θ_pos : 0 < (2 : ℝ) ^ (-θ) := Real.rpow_pos_of_pos zero_lt_two _
  set C₀ : ℝ := (2 : ℝ) ^ ((n : ℝ) - θ) * ((n : ℝ)⁻¹) ^ (1 / s) * ω_n ^ (1 / s')
  have hC₀_pos : 0 < C₀ := mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_pos_of_pos (inv_pos.mpr hn_pos) _)) (Real.rpow_pos_of_pos hω_pos _)
  set C : ℝ := C₀ * (1 - (2 : ℝ) ^ (-θ))⁻¹
  refine ⟨C, mul_pos hC₀_pos (inv_pos.mpr (sub_pos.mpr h2θ_lt)), fun Ω hΩ hmeas u hu x {r} hr ↦ ?_⟩
  let S : ℕ → Set E := fun k ↦
    Metric.ball x (r / (2 : ℝ) ^ k) \ Metric.ball x (r / (2 : ℝ) ^ (k + 1))
  have hcov : Metric.ball x r \ {x} ⊆ ⋃ k : ℕ, S k := by
    intro y hy
    have hdist_pos : 0 < dist y x := dist_pos.mpr hy.2
    have hex : ∃ m : ℕ, r / (2 : ℝ) ^ (m + 1) ≤ dist y x := by
      have htend : Tendsto (fun m : ℕ ↦ r / (2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r)).mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).comp (tendsto_add_atTop_nat 1))
      rcases (htend.eventually (gt_mem_nhds hdist_pos)).exists with ⟨m, hm⟩
      exact ⟨m, hm.le⟩
    classical
    have hk_le : r / (2 : ℝ) ^ (Nat.find hex + 1) ≤ dist y x := Nat.find_spec hex
    have hk_lt : dist y x < r / (2 : ℝ) ^ Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
      · simpa [hk0] using hy.1
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        rw [hm]; exact lt_of_not_ge (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
    exact mem_iUnion.mpr ⟨Nat.find hex, hk_lt, not_lt.mpr hk_le⟩
  have hsing : ∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y =
      ∫⁻ y in Metric.ball x r \ {x}, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y :=
    setLIntegral_congr
      (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))).symm
  set M_x : ℝ≥0∞ := (TauCeti.maximalFunction volume (fun y ↦ u y ^ s') x) ^ (1 / s')
  have hterm : ∀ k : ℕ,
      ∫⁻ y in S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
        (ENNReal.ofReal C₀ * ENNReal.ofReal (r ^ θ) * eSphereLpNorm s Ω * M_x) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-θ))) ^ k := fun k ↦ by
    set rk : ℝ := r / (2 : ℝ) ^ k
    have hrk_pos : 0 < rk := div_pos hr (pow_pos zero_lt_two k)
    have hrk1_pos : 0 < r / (2 : ℝ) ^ (k + 1) := div_pos hr (pow_pos zero_lt_two (k + 1))
    have hpt : ∀ y ∈ S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
        ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) * (‖Ω (x - y)‖ₑ * u y) := by
      intro y hy
      have hge : r / (2 : ℝ) ^ (k + 1) ≤ ‖x - y‖ := by
        have h1 : r / (2 : ℝ) ^ (k + 1) ≤ dist y x := not_lt.mp hy.2
        rwa [dist_comm, dist_eq_norm] at h1
      have hpow : ‖x - y‖ₑ ^ (θ - (n : ℝ)) ≤
          ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) := by
        rw [← ENNReal.ofReal_rpow_of_pos hrk1_pos]
        exact ENNReal.rpow_le_rpow_of_nonpos
          (by rw [enorm_eq_ofReal_norm]; exact ENNReal.ofReal_le_ofReal hge) (by linarith)
      rw [mul_assoc]; exact mul_le_mul_left hpow _
    have hΩ_sub : AEStronglyMeasurable (fun y ↦ Ω (x - y)) volume :=
      (hΩ.aestronglyMeasurable_volume hmeas).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball x rk))
      hs'_conj hΩ_sub.restrict.eNorm hu.restrict
    simp only [Pi.mul_apply] at hhold
    have hΩ_ball : (∫⁻ y in Metric.ball x rk, ‖Ω (x - y)‖ₑ ^ s) ^ (1 / s) =
        ENNReal.ofReal (rk ^ ((n : ℝ) / s) * ((n : ℝ)⁻¹) ^ (1 / s)) * eSphereLpNorm s Ω := by
      rw [setLIntegral_ball_sub_enorm_rpow_eq x hrk_pos s hΩ hmeas,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← eSphereLpNorm_eq_lintegral_rpow hs0 hmeas,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < rk ^ n / (n : ℝ))]
      congr 2
      rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg hrk_pos.le _) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul hrk_pos.le, mul_one_div]
    have hu_ball : (∫⁻ y in Metric.ball x rk, u y ^ s') ^ (1 / s') ≤
        ENNReal.ofReal (rk ^ ((n : ℝ) / s') * ω_n ^ (1 / s')) * M_x := by
      have hmax := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (μ := volume)
        (f := fun y ↦ u y ^ s') (x := x) hrk_pos measure_ball_lt_top.ne
      simp only [eNorm_eq_self] at hmax
      rw [Measure.addHaar_ball volume x hrk_pos.le, finrank_euclideanSpace_fin,
        ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def,
        ← ENNReal.ofReal_mul (pow_nonneg hrk_pos.le _)] at hmax
      refine (ENNReal.rpow_le_rpow hmax (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < rk ^ n * ω_n),
        Real.mul_rpow (pow_nonneg hrk_pos.le _) hω_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hrk_pos.le, mul_one_div]
    have hreal_eq : (r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ)) *
        (rk ^ ((n : ℝ) / s) * ((n : ℝ)⁻¹) ^ (1 / s)) *
        (rk ^ ((n : ℝ) / s') * ω_n ^ (1 / s')) = C₀ * r ^ θ * ((2 : ℝ) ^ (-θ)) ^ k := by
      rw [show r / (2 : ℝ) ^ (k + 1) = rk / 2 by dsimp only [rk]; rw [pow_succ, div_div],
        Real.div_rpow hrk_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_sub]
      have hexp : rk ^ (θ - (n : ℝ)) * rk ^ ((n : ℝ) / s) * rk ^ ((n : ℝ) / s') = rk ^ θ := by
        rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
        congr 1
        have hs_sum : 1 / s + 1 / s' = 1 := by
          simpa only [one_div] using hs'_conj.inv_add_inv_eq_one
        calc θ - (n : ℝ) + (n : ℝ) / s + (n : ℝ) / s'
          _ = θ - (n : ℝ) + (n : ℝ) * (1 / s + 1 / s') := by ring
          _ = θ := by rw [hs_sum]; ring
      have hrk_θ : rk ^ θ = r ^ θ * ((2 : ℝ) ^ (-θ)) ^ k := by
        dsimp only [rk]
        rw [Real.div_rpow hr.le (pow_nonneg zero_le_two k), div_eq_mul_inv, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]
        congr 2; ring
      calc rk ^ (θ - (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - θ) *
            (rk ^ ((n : ℝ) / s) * ((n : ℝ)⁻¹) ^ (1 / s)) *
            (rk ^ ((n : ℝ) / s') * ω_n ^ (1 / s'))
        _ = (rk ^ (θ - (n : ℝ)) * rk ^ ((n : ℝ) / s) * rk ^ ((n : ℝ) / s')) * C₀ := by
            dsimp only [C₀]; ring
        _ = C₀ * r ^ θ * ((2 : ℝ) ^ (-θ)) ^ k := by rw [hexp, hrk_θ]; ring
    have hmul : ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) *
        ENNReal.ofReal (rk ^ ((n : ℝ) / s) * ((n : ℝ)⁻¹) ^ (1 / s)) *
        ENNReal.ofReal (rk ^ ((n : ℝ) / s') * ω_n ^ (1 / s')) =
        ENNReal.ofReal C₀ * ENNReal.ofReal (r ^ θ) * (ENNReal.ofReal ((2 : ℝ) ^ (-θ))) ^ k := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hreal_eq,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₀_pos.le,
        ENNReal.ofReal_pow h2θ_pos.le]
    calc
      ∫⁻ y in S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y
        ≤ ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) *
            ∫⁻ y in S k, ‖Ω (x - y)‖ₑ * u y :=
          (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt).trans_eq
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) *
            ((∫⁻ y in Metric.ball x rk, ‖Ω (x - y)‖ₑ ^ s) ^ (1 / s) *
              (∫⁻ y in Metric.ball x rk, u y ^ s') ^ (1 / s')) := by
          gcongr; exact (lintegral_mono_set sdiff_subset).trans hhold
      _ ≤ ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) *
            ((ENNReal.ofReal (rk ^ ((n : ℝ) / s) * ((n : ℝ)⁻¹) ^ (1 / s)) * eSphereLpNorm s Ω) *
              (ENNReal.ofReal (rk ^ ((n : ℝ) / s') * ω_n ^ (1 / s')) * M_x)) := by
          rw [hΩ_ball]; gcongr
      _ = (ENNReal.ofReal ((r / (2 : ℝ) ^ (k + 1)) ^ (θ - (n : ℝ))) *
            ENNReal.ofReal (rk ^ ((n : ℝ) / s) * ((n : ℝ)⁻¹) ^ (1 / s)) *
            ENNReal.ofReal (rk ^ ((n : ℝ) / s') * ω_n ^ (1 / s'))) *
            eSphereLpNorm s Ω * M_x := by ring
      _ = (ENNReal.ofReal C₀ * ENNReal.ofReal (r ^ θ) * eSphereLpNorm s Ω * M_x) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-θ))) ^ k := by rw [hmul]; ring
  calc
    ∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y
      ≤ ∑' k : ℕ, ∫⁻ y in S k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y :=
        hsing ▸ (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ (ENNReal.ofReal C₀ * ENNReal.ofReal (r ^ θ) * eSphereLpNorm s Ω * M_x) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-θ)))⁻¹ := by
        rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
    _ = ENNReal.ofReal C * ENNReal.ofReal (r ^ θ) * eSphereLpNorm s Ω * M_x := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h2θ_pos.le,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr h2θ_lt),
          show C = C₀ * (1 - (2 : ℝ) ^ (-θ))⁻¹ from rfl, ENNReal.ofReal_mul hC₀_pos.le]; ring

/-- **Constant-exponent boundedness of the rough fractional integral operator**: for `n ≥ 1`,
`0 < θ`, `1 < s`, `s' := s / (s - 1) < p < n / θ`, and `1 / q = 1 / p - θ / n`, there exists
`C > 0` depending only on `n, θ, s, p, q` such that for every degree-zero homogeneous
`Ω ∈ Lˢ(Sⁿ⁻¹)` and every `f : ℝⁿ → F` with `AEMeasurable (‖f ·‖ₑ) volume`,
`eLpNorm (eRoughRieszPotential Ω θ f) q volume ≤ C * eSphereLpNorm s Ω * eLpNorm f p volume`. -/
theorem exists_eLpNorm_eRoughRieszPotential_le {n : ℕ} [NeZero n] {θ s p q : ℝ}
    (hθ : 0 < θ) (hs : 1 < s) (hsp : s / (s - 1) < p) (hp : p < (n : ℝ) / θ)
    (hrel : 1 / q = 1 / p - θ / (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
      IsHomogeneousDegZero Ω → MemSphereLp s Ω →
      ∀ {F : Type*} [TopologicalSpace F] [ENorm F] (f : EuclideanSpace ℝ (Fin n) → F),
        AEMeasurable (fun y ↦ ‖f y‖ₑ) volume →
        eLpNorm (eRoughRieszPotential Ω θ f) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C * eSphereLpNorm s Ω * eLpNorm f (ENNReal.ofReal p) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs0 : 0 < s := zero_lt_one.trans hs
  set s' : ℝ := s / (s - 1)
  have hs'1 : 1 < s' := (one_lt_div (sub_pos.mpr hs)).mpr (by linarith)
  have hs'0 : 0 < s' := zero_lt_one.trans hs'1
  have hp1 : 1 < p := hs'1.trans hsp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hθn : θ < (n : ℝ) := (one_lt_div hθ).mp (hp1.trans hp)
  have hθp : p * θ < (n : ℝ) := (lt_div_iff₀ hθ).mp hp
  have hq0 : 0 < q := one_div_pos.mp (by
    rw [hrel]; exact sub_pos.mpr ((div_lt_div_iff₀ hn_pos hp0).mpr (by linarith)))
  have hpq : p < q := (one_div_lt_one_div hq0 hp0).mp (by linarith [div_pos hθ hn_pos])
  set p' : ℝ := p / (p - 1)
  have hp'_conj : p'.HolderConjugate p := (Real.holderConjugate_iff.mpr
    ⟨hp1, by dsimp only [p']; field_simp [(sub_pos.mpr hp1).ne']; ring⟩).symm
  have hp'0 : 0 < p' := hp'_conj.pos
  have hp_inv : 1 / p' + 1 / p = 1 := by simpa only [one_div] using hp'_conj.inv_add_inv_eq_one
  have hp'_lt_s : p' < s := by
    have h1 : 1 / p < 1 / s' := one_div_lt_one_div_of_lt hs'0 hsp
    have hs_inv : 1 / s + 1 / s' = 1 := by
      dsimp only [s']; field_simp [(sub_pos.mpr hs).ne', hs0.ne']; ring
    exact (one_div_lt_one_div hs0 hp'0).mp (by linarith)
  have hnt_p' : (n : ℝ) < ((n : ℝ) - θ) * p' := by
    have h1 : θ / (n : ℝ) < 1 / p := (div_lt_div_iff₀ hn_pos hp0).mpr (by linarith)
    have h2 : 1 / p' < ((n : ℝ) - θ) / (n : ℝ) := by rw [sub_div, div_self hn_pos.ne']; linarith
    linarith [(div_lt_div_iff₀ hp'0 hn_pos).mp h2]
  obtain ⟨C_in, hC_in_pos, hinner⟩ := setLIntegral_ball_roughRiesz_le (n := n) hθ hθn hs
  set σ_n : ℝ := ((volume : Measure E).toSphere Set.univ).toReal
  have hσ_pos : 0 < σ_n := ENNReal.toReal_pos
    (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (μ := (volume : Measure E))))
    (measure_lt_top _ _).ne
  set C_out : ℝ := (((((n : ℝ) - θ) * p' - (n : ℝ))⁻¹) ^ (1 / p')) * σ_n ^ (1 / p' - 1 / s)
  have hC_out_pos : 0 < C_out := mul_pos
    (Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr hnt_p')) _) (Real.rpow_pos_of_pos hσ_pos _)
  set t : ℝ := p / s'
  have ht1 : 1 < t := (one_lt_div hs'0).mpr hsp
  set C_HL : ℝ := (2 * t * (2 : ℝ) ^ (t - 1) / (t - 1)) * (4 : ℝ) ^ n
  have hC_HL_pos : 0 < C_HL := mul_pos (div_pos (mul_pos (mul_pos zero_lt_two
    (zero_lt_one.trans ht1)) (Real.rpow_pos_of_pos zero_lt_two _)) (sub_pos.mpr ht1))
    (pow_pos (by norm_num) n)
  set C : ℝ := (C_in + C_out) * C_HL ^ (1 / q)
  have hC_pos : 0 < C := mul_pos (add_pos hC_in_pos hC_out_pos) (Real.rpow_pos_of_pos hC_HL_pos _)
  refine ⟨C, hC_pos, fun Ω hΩ hMem {F} _ _ f hf ↦ ?_⟩
  rcases eq_or_ne (eSphereLpNorm s Ω) 0 with hΩ0 | hΩ_ne0
  · have hzero : eRoughRieszPotential Ω θ f = 0 := funext fun x ↦ by
      have hsub := (Measure.measurePreserving_sub_left (volume : Measure E)
        x).quasiMeasurePreserving.ae (ae_zero_of_eSphereLpNorm_eq_zero hs0 hΩ hMem.1 hΩ0)
      exact (lintegral_congr_ae (hsub.mono fun y hy ↦ by
        simp only [Pi.zero_apply] at hy; simp [hy])).trans lintegral_zero
    rw [hzero, eLpNorm_zero]; exact zero_le
  by_cases hf_meas : AEStronglyMeasurable f volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf_meas,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' hΩ_ne0)]; exact le_top
  set u : E → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ
  have hu : AEMeasurable u volume := hf
  have hTf_meas : Measurable (eRoughRieszPotential Ω θ f) :=
    measurable_eRoughRieszPotential (hMem.aestronglyMeasurable_volume hΩ).eNorm hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hTf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  set N : ℝ≥0∞ := (∫⁻ y, u y ^ p) ^ (1 / p)
  rcases eq_or_ne N 0 with hN0 | hN_ne0
  · have hu0 : ∀ᵐ y ∂volume, u y = 0 := by
      have hint0 := (ENNReal.rpow_eq_zero_iff.mp hN0).elim And.left fun h ↦ by
        linarith [one_div_pos.mpr hp0]
      exact ((lintegral_eq_zero_iff' (hu.pow_const p)).mp hint0).mono fun _ hy ↦
        (ENNReal.rpow_eq_zero_iff.mp hy).elim And.left fun h ↦ by linarith
    have hzero : eRoughRieszPotential Ω θ f = 0 := funext fun x ↦ by
      simpa [eRoughRieszPotential_zero] using eRoughRieszPotential_congr_ae (Ω := Ω) (θ := θ)
        (f := f) (g := (0 : E → ℝ≥0∞)) (hu0.mono fun y hy ↦ by simpa [u] using hy) x
    simp [hzero, ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq0)]
  rcases eq_or_ne N ⊤ with hN_top | hN_fin
  · rw [hN_top, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' hΩ_ne0)]
    exact le_top
  have hN_pos : 0 < N := pos_iff_ne_zero.mpr hN_ne0
  have houter : ∀ (x : E) {r : ℝ}, 0 < r →
      ∫⁻ y in (Metric.ball x r)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
        ENNReal.ofReal C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / q)) * eSphereLpNorm s Ω * N := by
    intro x r hr
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball x r)ᶜ)
      hp'_conj (aemeasurable_roughKernel_sub
        (hMem.aestronglyMeasurable_volume hΩ).eNorm θ x).restrict hu.restrict
    simp only [Pi.mul_apply] at hhold
    have htrans : ∫⁻ y in (Metric.ball x r)ᶜ, (‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ) ^ p' =
        ∫⁻ z in (Metric.ball (0 : E) r)ᶜ, (‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) ^ p' := by
      let g : E → ℝ≥0∞ := ((Metric.ball (0 : E) r)ᶜ).indicator
        (fun z ↦ (‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) ^ p')
      have h1 : ∫⁻ y in (Metric.ball x r)ᶜ, (‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ) ^ p' =
          ∫⁻ y, g (x - y) := by
        rw [← lintegral_indicator measurableSet_ball.compl]
        refine lintegral_congr fun y ↦ ?_
        have hmem : x - y ∈ (Metric.ball (0 : E) r)ᶜ ↔ y ∈ (Metric.ball x r)ᶜ := by
          simp [dist_comm, dist_eq_norm]
        by_cases hy : y ∈ (Metric.ball x r)ᶜ <;> simp [g, hy, hmem]
      rw [h1, lintegral_sub_left_eq_self g x, lintegral_indicator measurableSet_ball.compl]
    have hkern : (∫⁻ y in (Metric.ball x r)ᶜ,
          (‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ) ^ p') ^ (1 / p') ≤
        ENNReal.ofReal C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / q)) * eSphereLpNorm s Ω := by
      rw [htrans, setLIntegral_compl_ball_roughKernel_rpow_eq hr hp'0 hnt_p' hΩ hMem.1,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← eSphereLpNorm_eq_lintegral_rpow hp'0 hMem.1,
        ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos hr _) (sub_pos.mpr hnt_p'))]
      have hsph := eSphereLpNorm_le_of_le hp'0 hp'_lt_s.le Ω
      rw [← ENNReal.ofReal_toReal (measure_lt_top _ _).ne,
        ENNReal.ofReal_rpow_of_pos hσ_pos] at hsph
      refine (mul_le_mul_right hsph _).trans_eq ?_
      have hexp : ((θ - (n : ℝ)) * p' + (n : ℝ)) * (1 / p') = -(n : ℝ) / q := by
        have hnp : (n : ℝ) / p' = (n : ℝ) - (n : ℝ) / p := by
          calc (n : ℝ) / p' = (n : ℝ) * (1 - 1 / p) := by
                rw [show 1 - 1 / p = 1 / p' by linarith]; ring
            _ = (n : ℝ) - (n : ℝ) / p := by ring
        calc ((θ - (n : ℝ)) * p' + (n : ℝ)) * (1 / p')
          _ = θ - (n : ℝ) + (n : ℝ) / p' := by field_simp [hp'0.ne']
          _ = -(n : ℝ) * (1 / p - θ / (n : ℝ)) := by rw [hnp]; field_simp [hn_pos.ne']; ring
          _ = -(n : ℝ) / q := by rw [← hrel]; ring
      have hrpow : (r ^ ((θ - (n : ℝ)) * p' + (n : ℝ)) / (((n : ℝ) - θ) * p' - (n : ℝ))) ^
            (1 / p') = ((((n : ℝ) - θ) * p' - (n : ℝ))⁻¹) ^ (1 / p') * r ^ (-(n : ℝ) / q) := by
        rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hr.le _)
          (inv_nonneg.mpr (sub_pos.mpr hnt_p').le), ← Real.rpow_mul hr.le, hexp, mul_comm]
      rw [hrpow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hC_out_pos.le]
      congr 2; dsimp only [C_out]; ring
    exact hhold.trans (mul_le_mul' hkern (ENNReal.rpow_le_rpow
      (setLIntegral_le_lintegral _ _) (by positivity)))
  set M_fn : E → ℝ≥0∞ := fun x ↦ (TauCeti.maximalFunction volume (fun y ↦ u y ^ s') x) ^ (1 / s')
  have hhedberg : ∀ x : E, eRoughRieszPotential Ω θ f x ≤
      ENNReal.ofReal (C_in + C_out) * eSphereLpNorm s Ω * N ^ (1 - p / q) * (M_fn x) ^ (p / q) := by
    intro x
    rcases eq_or_ne (M_fn x) 0 with hM0 | hM_ne0
    · have hmax0 := (ENNReal.rpow_eq_zero_iff.mp hM0).elim And.left fun h ↦ by
        linarith [one_div_pos.mpr hs'0]
      have hu0 : ∀ᵐ y ∂volume, u y = 0 :=
        (TauCeti.ae_enorm_eq_zero_of_maximalFunction_eq_zero
          (by simpa only [eNorm_eq_self] using hu.pow_const s') hmax0).mono fun _ hy ↦
            (ENNReal.rpow_eq_zero_iff.mp (by simpa only [eNorm_eq_self] using hy)).elim And.left
              fun h ↦ by linarith
      have hx0 : eRoughRieszPotential Ω θ f x = 0 := by
        simpa [eRoughRieszPotential_zero] using eRoughRieszPotential_congr_ae (Ω := Ω) (θ := θ)
          (f := f) (g := (0 : E → ℝ≥0∞)) (hu0.mono fun y hy ↦ by simpa [u] using hy) x
      rw [hx0]; exact zero_le
    rcases eq_or_ne (M_fn x) ⊤ with hM_top | hM_fin
    · rw [hM_top, ENNReal.top_rpow_of_pos (div_pos hp0 hq0), ENNReal.mul_top (mul_ne_zero
        (mul_ne_zero (ENNReal.ofReal_pos.mpr (add_pos hC_in_pos hC_out_pos)).ne' hΩ_ne0)
        (ENNReal.rpow_pos hN_pos hN_fin).ne')]
      exact le_top
    set m : ℝ := (M_fn x).toReal; set nu : ℝ := N.toReal
    have hm_pos : 0 < m := ENNReal.toReal_pos hM_ne0 hM_fin
    have hnu_pos : 0 < nu := ENNReal.toReal_pos hN_ne0 hN_fin
    set r : ℝ := (nu / m) ^ (p / (n : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hnu_pos hm_pos) _
    have hsplit : eRoughRieszPotential Ω θ f x =
        (∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y) +
          ∫⁻ y in (Metric.ball x r)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y :=
      (lintegral_add_compl _ measurableSet_ball).symm
    have hpq_rel : p * θ / (n : ℝ) = 1 - p / q := by
      have : p / q = 1 - p * θ / (n : ℝ) := by
        calc p / q = p * (1 / p - θ / (n : ℝ)) := by rw [← hrel]; ring
          _ = 1 - p * θ / (n : ℝ) := by field_simp [hp0.ne']
      linarith
    have hterm1 : ENNReal.ofReal (r ^ θ) * M_fn x = N ^ (1 - p / q) * (M_fn x) ^ (p / q) := by
      rw [← ENNReal.ofReal_toReal hM_fin, ← ENNReal.ofReal_toReal hN_fin,
        ENNReal.ofReal_rpow_of_pos hnu_pos, ENNReal.ofReal_rpow_of_pos hm_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hnu_pos.le _)]
      congr 1; dsimp only [r, m, nu]
      rw [← Real.rpow_mul (div_pos hnu_pos hm_pos).le, div_mul_eq_mul_div, hpq_rel,
        Real.div_rpow hnu_pos.le hm_pos.le, div_eq_mul_inv, mul_assoc,
        ← Real.rpow_neg hm_pos.le, ← Real.rpow_add_one hm_pos.ne']
      congr 2; ring
    have hterm2 :
        ENNReal.ofReal (r ^ (-(n : ℝ) / q)) * N = N ^ (1 - p / q) * (M_fn x) ^ (p / q) := by
      rw [← ENNReal.ofReal_toReal hM_fin, ← ENNReal.ofReal_toReal hN_fin,
        ENNReal.ofReal_rpow_of_pos hnu_pos, ENNReal.ofReal_rpow_of_pos hm_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hnu_pos.le _)]
      congr 1; dsimp only [r, m, nu]
      rw [← Real.rpow_mul (div_pos hnu_pos hm_pos).le,
        show p / (n : ℝ) * (-(n : ℝ) / q) = -(p / q) by field_simp [hn_pos.ne', hq0.ne'],
        Real.rpow_neg (div_pos hnu_pos hm_pos).le, Real.div_rpow hnu_pos.le hm_pos.le,
        inv_div, div_eq_mul_inv, ← Real.rpow_neg hnu_pos.le]
      calc m ^ (p / q) * nu ^ (-(p / q)) * nu
        _ = (nu ^ (-(p / q)) * nu) * m ^ (p / q) := by ring
        _ = nu ^ (1 - p / q) * m ^ (p / q) := by
            rw [← Real.rpow_add_one hnu_pos.ne']; congr 2; ring
    calc eRoughRieszPotential Ω θ f x
      _ ≤ ENNReal.ofReal C_in * ENNReal.ofReal (r ^ θ) * eSphereLpNorm s Ω * M_fn x +
            ENNReal.ofReal C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / q)) * eSphereLpNorm s Ω * N :=
          hsplit ▸ add_le_add (hinner Ω hΩ hMem.1 u hu x hr_pos) (houter x hr_pos)
      _ = ENNReal.ofReal C_in * eSphereLpNorm s Ω * (ENNReal.ofReal (r ^ θ) * M_fn x) +
            ENNReal.ofReal C_out * eSphereLpNorm s Ω *
              (ENNReal.ofReal (r ^ (-(n : ℝ) / q)) * N) := by ring
      _ = ENNReal.ofReal (C_in + C_out) * eSphereLpNorm s Ω *
            N ^ (1 - p / q) * (M_fn x) ^ (p / q) := by
          rw [hterm1, hterm2, ENNReal.ofReal_add hC_in_pos.le hC_out_pos.le]; ring
  set A_c : ℝ≥0∞ := (ENNReal.ofReal (C_in + C_out) * eSphereLpNorm s Ω * N ^ (1 - p / q)) ^ q
  have hA_fin : A_c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMem.2.ne)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hpq.le hq0.le)) hN_fin))
  have hHL := TauCeti.lintegral_rpow_maximalFunction_le
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f := fun y ↦ u y ^ s') (by simpa only [eNorm_eq_self] using hu.pow_const s') ht1
  simp only [eNorm_eq_self, finrank_euclideanSpace_fin, TauCeti.maximalFunctionConst_def] at hHL
  rw [show ENNReal.ofReal (2 * t * (2 : ℝ) ^ (t - 1) / (t - 1)) * (4 : ℝ≥0∞) ^ n =
      ENNReal.ofReal C_HL by
    dsimp only [C_HL]; rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) by norm_num]] at hHL
  have hM_int : ∫⁻ x, (M_fn x) ^ p ≤ ENNReal.ofReal C_HL * N ^ p := by
    simp_rw [M_fn, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    refine hHL.trans_eq ?_
    simp_rw [← ENNReal.rpow_mul, t, mul_div_cancel₀ _ hs'0.ne']
    congr 1; dsimp only [N]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hint_q : ∫⁻ x, (eRoughRieszPotential Ω θ f x) ^ q ≤ A_c * (ENNReal.ofReal C_HL * N ^ p) :=
    calc ∫⁻ x, (eRoughRieszPotential Ω θ f x) ^ q
      _ ≤ ∫⁻ x, A_c * (M_fn x) ^ p := lintegral_mono fun x ↦
          (ENNReal.rpow_le_rpow (hhedberg x) hq0.le).trans_eq (by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul (M_fn x),
              div_mul_cancel₀ _ hq0.ne'])
      _ = A_c * ∫⁻ x, (M_fn x) ^ p := lintegral_const_mul' _ _ hA_fin
      _ ≤ A_c * (ENNReal.ofReal C_HL * N ^ p) := by gcongr
  refine (ENNReal.rpow_le_rpow hint_q (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hAq : A_c ^ (1 / q) =
      ENNReal.ofReal (C_in + C_out) * eSphereLpNorm s Ω * N ^ (1 - p / q) := by
    dsimp only [A_c]; rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hNp : (N ^ p) ^ (1 / q) = N ^ (p / q) := by rw [← ENNReal.rpow_mul, mul_one_div]
  rw [hAq, hNp, ENNReal.ofReal_rpow_of_pos hC_HL_pos]
  have hN_pow : N ^ (1 - p / q) * N ^ (p / q) = N := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr (div_le_one_of_le₀ hpq.le hq0.le))
      (by positivity), sub_add_cancel, ENNReal.rpow_one]
  calc ENNReal.ofReal (C_in + C_out) * eSphereLpNorm s Ω * N ^ (1 - p / q) *
        (ENNReal.ofReal (C_HL ^ (1 / q)) * N ^ (p / q))
    _ = (ENNReal.ofReal (C_in + C_out) * ENNReal.ofReal (C_HL ^ (1 / q))) *
          eSphereLpNorm s Ω * (N ^ (1 - p / q) * N ^ (p / q)) := by ring
    _ = ENNReal.ofReal C * eSphereLpNorm s Ω * N := by
        rw [hN_pow, ← ENNReal.ofReal_mul (add_pos hC_in_pos hC_out_pos).le]

end PolarYoungAndConstantExp

end MeasureTheory
