module

public import PaperLib.Geometry.Convex.Tomography.SphericalAverage
public import Mathlib.Analysis.Distribution.TemperedDistribution

import PaperLib.Geometry.Convex.OrthogonalGroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Homogeneous Spherical Extensions, Funk Self-Adjointness, and Radon--Fourier Identity

Theory of positive and positive-definite tempered distributions, homogeneous spherical extensions
as tempered distributions, self-adjointness of the spherical Funk transform, and the distributional
spherical Radon--Fourier identity in degree $1 - n$, proved under standard Lean axioms.

## Main declarations

* Positive and positive-definite distributions: `TemperedDistribution.IsPositive`,
  `TemperedDistribution.IsPositive.im_eq_zero`,
  `TemperedDistribution.IsPositive.abs_re_le_of_abs_le`, `TemperedDistribution.IsPositiveDefinite`,
  `TemperedDistribution.angularFourierSchwartz`, `TemperedDistribution.angularFourier`,
  `TemperedDistribution.isPositiveDefinite_iff_isPositive_angularFourier`.
* Homogeneous spherical extensions: `Convex.sphereHomogeneousExt`,
  `Convex.integrable_schwartz_mul_sphereHomogeneousExt`, `Convex.homogeneousTemperedDistribution`,
  `Convex.homogeneousTemperedDistribution_eq_integral_toSphere`,
  `Convex.isPositive_homogeneousTemperedDistribution`,
  `Convex.homogeneousTemperedDistribution_comp_smul_pos`.
* Funk self-adjointness and Radon--Fourier identity: `Convex.funkTransform_zonal_comm`,
  `Convex.continuous_funkTransform_of_continuous`, `Convex.integral_funkTransform_mul_eq`,
  `Convex.integrable_line_fourier_schwartz`,
  `Convex.integral_line_fourier_schwartz_eq_hyperplane`,
  `Convex.fourier_sphereHomogeneousExt_one_sub_finrank`,
  `Convex.angularFourier_sphereHomogeneousExt_one_sub_finrank`.
-/

public section

open MeasureTheory Metric Set Filter SchwartzMap ContinuousLinearMap FourierTransform
open scoped InnerProductSpace Topology ENNReal ContDiff

namespace TemperedDistribution

section Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complex-valued tempered distribution $T \in \mathcal{S}'(E, \mathbb{C})$ is positive if
$T(\varphi)$ is real and non-negative for every non-negative real Schwartz test function
$\varphi \in \mathcal{S}(E, \mathbb{R})$. -/
def IsPositive (T : 𝓢'(E, ℂ)) : Prop :=
  ∀ φ : 𝓢(E, ℝ), (∀ x, 0 ≤ φ x) →
    0 ≤ (T (φ.postcompCLM Complex.ofRealCLM)).re ∧
      (T (φ.postcompCLM Complex.ofRealCLM)).im = 0

/-- Unfolding characterization of `TemperedDistribution.IsPositive`. -/
theorem isPositive_def (T : 𝓢'(E, ℂ)) :
    T.IsPositive ↔ ∀ φ : 𝓢(E, ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (T (φ.postcompCLM Complex.ofRealCLM)).re ∧
        (T (φ.postcompCLM Complex.ofRealCLM)).im = 0 := Iff.rfl

@[simp, grind =]
theorem isPositive_iff {T : 𝓢'(E, ℂ)} :
    T.IsPositive ↔ ∀ φ : 𝓢(E, ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (T (φ.postcompCLM Complex.ofRealCLM)).re ∧
        (T (φ.postcompCLM Complex.ofRealCLM)).im = 0 := Iff.rfl

/-- Non-negativity of the real part of a positive tempered distribution on non-negative real
Schwartz functions. -/
theorem IsPositive.re_nonneg {T : 𝓢'(E, ℂ)} (hT : T.IsPositive) {φ : 𝓢(E, ℝ)}
    (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ (T (φ.postcompCLM Complex.ofRealCLM)).re := (hT φ hφ).1

private lemma postcomp_ofReal_add (φ ψ : 𝓢(E, ℝ)) :
    (φ + ψ).postcompCLM Complex.ofRealCLM =
      φ.postcompCLM Complex.ofRealCLM + ψ.postcompCLM Complex.ofRealCLM :=
  map_add (SchwartzMap.postcompCLM (E := E) Complex.ofRealCLM) φ ψ

private lemma postcomp_ofReal_sub (φ ψ : 𝓢(E, ℝ)) :
    (φ - ψ).postcompCLM Complex.ofRealCLM =
      φ.postcompCLM Complex.ofRealCLM - ψ.postcompCLM Complex.ofRealCLM :=
  map_sub (SchwartzMap.postcompCLM (E := E) Complex.ofRealCLM) φ ψ

/-- Two complex tempered distributions agree if they agree on all real Schwartz functions. -/
theorem ext_of_postcomp_ofReal {S T : 𝓢'(E, ℂ)}
    (h : ∀ φ : 𝓢(E, ℝ), S (φ.postcompCLM Complex.ofRealCLM) =
      T (φ.postcompCLM Complex.ofRealCLM)) : S = T := by
  ext ψ
  let ψ_re : 𝓢(E, ℝ) := ψ.postcompCLM Complex.reCLM
  let ψ_im : 𝓢(E, ℝ) := ψ.postcompCLM Complex.imCLM
  have hdecomp : ψ = ψ_re.postcompCLM Complex.ofRealCLM +
      Complex.I • ψ_im.postcompCLM Complex.ofRealCLM := by
    ext x
    change ψ x = (ψ x).re + Complex.I * (ψ x).im
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hdecomp, map_add, map_smul, map_add, map_smul, h ψ_re, h ψ_im]

/-- Monotonicity of the real part of a positive tempered distribution on real Schwartz
functions. -/
theorem IsPositive.re_mono {T : 𝓢'(E, ℂ)} (hT : T.IsPositive) {φ ψ : 𝓢(E, ℝ)}
    (hle : ∀ x, φ x ≤ ψ x) :
    (T (φ.postcompCLM Complex.ofRealCLM)).re ≤ (T (ψ.postcompCLM Complex.ofRealCLM)).re := by
  have hsub := hT.re_nonneg (φ := ψ - φ) fun x ↦ sub_nonneg.mpr (hle x)
  rw [postcomp_ofReal_sub, map_sub, Complex.sub_re] at hsub; linarith

/-- Modulus bound for a positive tempered distribution: if $|\varphi(x)| \le \psi(x)$ for all $x$,
then $|\mathrm{Re}\,T(\varphi)| \le \mathrm{Re}\,T(\psi)$. -/
theorem IsPositive.abs_re_le_of_abs_le {T : 𝓢'(E, ℂ)} (hT : T.IsPositive) {φ ψ : 𝓢(E, ℝ)}
    (hle : ∀ x, |φ x| ≤ ψ x) :
    |(T (φ.postcompCLM Complex.ofRealCLM)).re| ≤ (T (ψ.postcompCLM Complex.ofRealCLM)).re := by
  refine abs_le.mpr ⟨?_, hT.re_mono fun x ↦ (le_abs_self (φ x)).trans (hle x)⟩
  have hadd := hT.re_nonneg (φ := ψ + φ) fun x ↦ by
    change 0 ≤ ψ x + φ x; linarith [(abs_le.mp (hle x)).1]
  rw [postcomp_ofReal_add, map_add, Complex.add_re] at hadd; linarith

/-- Every positive tempered distribution on a finite-dimensional real normed space takes real
values on all real-valued Schwartz test functions. -/
theorem IsPositive.im_eq_zero [FiniteDimensional ℝ E] {T : 𝓢'(E, ℂ)} (hT : T.IsPositive)
    (φ : 𝓢(E, ℝ)) : (T (φ.postcompCLM Complex.ofRealCLM)).im = 0 := by
  let L : 𝓢(E, ℝ) → ℝ := fun ψ ↦ (T (ψ.postcompCLM Complex.ofRealCLM)).im
  have hL_cont : Continuous L := Complex.continuous_im.comp
    (T.continuous.comp (SchwartzMap.postcompCLM (E := E) Complex.ofRealCLM).continuous)
  have hcs_zero : ∀ ψ : 𝓢(E, ℝ), HasCompactSupport (ψ : E → ℝ) → L ψ = 0 := by
    intro ψ hψ
    obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : E)
    set R₁ := max R 1
    let β : ContDiffBump (0 : E) := ⟨R₁, R₁ + 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1),
      by linarith⟩
    let B : 𝓢(E, ℝ) := β.hasCompactSupport.toSchwartzMap β.contDiff
    set M := SchwartzMap.seminorm ℝ 0 0 ψ
    have hsum : ∀ x, 0 ≤ (M • B + ψ) x := by
      intro x; change 0 ≤ M * β x + ψ x
      by_cases hx : x ∈ tsupport (ψ : E → ℝ)
      · rw [β.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left R 1) (hR hx)),
          mul_one]
        linarith [(abs_le.mp (show |ψ x| ≤ M by simpa using ψ.norm_le_seminorm ℝ x)).1]
      · rw [image_eq_zero_of_notMem_tsupport hx, add_zero]
        exact mul_nonneg (apply_nonneg _ _) β.nonneg
    have h1 : L (M • B + ψ) = 0 := (hT (M • B + ψ) hsum).2
    have h2 : L (M • B) = 0 := (hT (M • B) fun _ ↦ mul_nonneg (apply_nonneg _ _) β.nonneg).2
    dsimp [L] at h1 h2 ⊢; rw [postcomp_ofReal_add, map_add, Complex.add_im] at h1; linarith
  exact closure_minimal (s := {ψ : 𝓢(E, ℝ) | HasCompactSupport (ψ : E → ℝ)})
    (fun ψ hψ ↦ hcs_zero ψ hψ) (isClosed_eq hL_cont continuous_const)
    (by rw [SchwartzMap.dense_hasCompactSupport.closure_eq]; exact mem_univ φ)

/-- On a finite-dimensional real normed space, a positive tempered distribution applied to a real
Schwartz function equals its real part coerced to $\mathbb{C}$. -/
theorem IsPositive.apply_postcomp_ofReal_eq_re [FiniteDimensional ℝ E] {T : 𝓢'(E, ℂ)}
    (hT : T.IsPositive) (φ : 𝓢(E, ℝ)) :
    T (φ.postcompCLM Complex.ofRealCLM) = ((T (φ.postcompCLM Complex.ofRealCLM)).re : ℂ) := by
  apply Complex.ext <;> simp [hT.im_eq_zero φ]

/-- The zero tempered distribution is positive. -/
theorem isPositive_zero : (0 : 𝓢'(E, ℂ)).IsPositive := fun _ _ ↦ by simp

/-- Positivity of tempered distributions is preserved under addition. -/
theorem IsPositive.add {S T : 𝓢'(E, ℂ)} (hS : S.IsPositive) (hT : T.IsPositive) :
    (S + T).IsPositive := by
  intro φ hφ
  obtain ⟨hSr, hSi⟩ := hS φ hφ; obtain ⟨hTr, hTi⟩ := hT φ hφ
  change 0 ≤ (S _ + T _).re ∧ (S _ + T _).im = 0
  simp only [Complex.add_re, Complex.add_im, hSi, hTi, add_zero, and_true]; linarith

/-- Positivity of tempered distributions is preserved under non-negative real scalar
multiplication. -/
theorem IsPositive.smul_of_nonneg {T : 𝓢'(E, ℂ)} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • T).IsPositive := by
  intro φ hφ; obtain ⟨hTr, hTi⟩ := hT φ hφ
  change 0 ≤ ((c : ℂ) * T (φ.postcompCLM Complex.ofRealCLM)).re ∧
    ((c : ℂ) * T (φ.postcompCLM Complex.ofRealCLM)).im = 0
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, hTi, mul_zero, add_zero, and_true]
  exact mul_nonneg hc hTr

/-- Positivity of tempered distributions is closed under limits in the pointwise convergence
topology on $\mathcal{S}'(E, \mathbb{C})$. -/
theorem isPositive_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → 𝓢'(E, ℂ)}
    {T : 𝓢'(E, ℂ)} (hF : ∀ᶠ i in l, (F i).IsPositive) (htend : Tendsto F l (𝓝 T)) :
    T.IsPositive := by
  intro φ hφ
  set ψ := φ.postcompCLM Complex.ofRealCLM
  have heval : Tendsto (fun i ↦ F i ψ) l (𝓝 (T ψ)) :=
    ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ : 𝓢'(E, ℂ) →L[ℂ] ℂ).continuous.tendsto
      T).comp htend
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp heval)
    (hF.mono fun i hi ↦ (hi φ hφ).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp heval)
      (tendsto_const_nhds.congr' (hF.mono fun i hi ↦ ((hi φ hφ).2).symm))⟩

/-- Precomposing a positive tempered distribution with a positive scalar dilation
$\varphi \mapsto \varphi(c \cdot -)$ preserves positivity. -/
theorem IsPositive.comp_smul_pos {T : 𝓢'(E, ℂ)} (hT : T.IsPositive) {c : ℝ} (hc : 0 < c) :
    IsPositive ((PointwiseConvergenceCLM.precomp ℂ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))) : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)) T) := by
  intro φ hφ
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  let φ_c : 𝓢(E, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e φ
  have hcomm : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (φ.postcompCLM Complex.ofRealCLM) =
      φ_c.postcompCLM Complex.ofRealCLM := by ext x; rfl
  change 0 ≤ (T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
      (φ.postcompCLM Complex.ofRealCLM))).re ∧
    (T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
      (φ.postcompCLM Complex.ofRealCLM))).im = 0
  rw [hcomm]; exact hT φ_c fun x ↦ hφ (c • x)

end Positive

section PositiveDefinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution $T \in \mathcal{S}'(E, \mathbb{C})$ is positive-definite if its
distributional Fourier transform $\mathcal{F} T$ is positive. -/
def IsPositiveDefinite (T : 𝓢'(E, ℂ)) : Prop := (𝓕 T).IsPositive

/-- Unfolding characterization of `TemperedDistribution.IsPositiveDefinite`. -/
theorem isPositiveDefinite_def (T : 𝓢'(E, ℂ)) :
    T.IsPositiveDefinite ↔ (𝓕 T).IsPositive := Iff.rfl

@[simp, grind =]
theorem isPositiveDefinite_iff {T : 𝓢'(E, ℂ)} :
    T.IsPositiveDefinite ↔ (𝓕 T).IsPositive := Iff.rfl

private noncomputable def twoPiInvEquiv : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))

private noncomputable def angularFourierSchwartzCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (twoPiInvEquiv (E := E)) ∘L
    SchwartzMap.fourierTransformCLM ℂ

/-- Koldobsky's angular Fourier transform on Schwartz space,
$(\widehat{\varphi})(\xi) = \int_E \varphi(x)\,e^{-i\langle x, \xi\rangle}\,dx =
(\mathcal{F}\varphi)((2\pi)^{-1}\xi)$. -/
noncomputable def angularFourierSchwartz (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  angularFourierSchwartzCLM φ

/-- Unapplied characterization of `TemperedDistribution.angularFourierSchwartz`. -/
theorem angularFourierSchwartz_def :
    (angularFourierSchwartz : 𝓢(E, ℂ) → 𝓢(E, ℂ)) =
      fun φ ↦ SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))) (𝓕 φ) := by
  ext φ ξ; rfl

/-- Relation between `angularFourierSchwartz` and Mathlib's Fourier transform `𝓕`. -/
theorem angularFourierSchwartz_eq_fourier (φ : 𝓢(E, ℂ)) (ξ : E) :
    angularFourierSchwartz φ ξ = 𝓕 φ ((2 * Real.pi)⁻¹ • ξ) := by rfl

@[simp]
theorem angularFourierSchwartz_apply (φ : 𝓢(E, ℂ)) (ξ : E) :
    angularFourierSchwartz φ ξ =
      ∫ x : E, φ x * Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by
  rw [angularFourierSchwartz_eq_fourier, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inner_smul_right, smul_eq_mul]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hr : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ) = -⟪x, ξ⟫_ℝ := by field_simp [hpi]
  have hexp : (((-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) := by rw [hr, Complex.ofReal_neg]; ring
  rw [hexp, mul_comm]

/-- Koldobsky's angular Fourier transform on tempered distributions, defined by duality
$(\widehat{T})(\varphi) = T(\widehat{\varphi})$. -/
noncomputable def angularFourier (T : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  (PointwiseConvergenceCLM.precomp ℂ (angularFourierSchwartzCLM (E := E)) :
    𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)) T

@[simp, grind =]
theorem angularFourier_apply (T : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    angularFourier T φ = T (angularFourierSchwartz φ) := by rfl

/-- Unapplied characterization of `TemperedDistribution.angularFourier` via duality. -/
theorem angularFourier_def (T : 𝓢'(E, ℂ)) :
    (angularFourier T : 𝓢(E, ℂ) → ℂ) = fun φ ↦ T (angularFourierSchwartz φ) := by ext φ; rfl

/-- Rescaling identity relating `angularFourierSchwartz` to `𝓕` composed with dilation by $2\pi$. -/
theorem angularFourierSchwartz_eq_smul_fourier_comp (φ : 𝓢(E, ℂ)) :
    angularFourierSchwartz φ =
      (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) •
        𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity))) φ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  ext ξ
  rw [smul_apply, SchwartzMap.fourier_coe, Real.fourier_eq', angularFourierSchwartz_apply]
  let G : E → ℂ := fun x ↦ φ x * Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))
  have heq : (fun y : E ↦ Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne')) φ) y) =
      fun y : E ↦ G ((2 * Real.pi) • y) := by
    ext y
    change Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ((2 * Real.pi) • y) =
      φ ((2 * Real.pi) • y) * Complex.exp (-Complex.I * (⟪(2 * Real.pi) • y, ξ⟫_ℝ : ℂ))
    rw [inner_smul_left, RCLike.conj_to_real]
    have hexp : (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        -Complex.I * (((2 * Real.pi) * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, mul_comm]
  have hemb : MeasurableEmbedding (fun y : E ↦ (2 * Real.pi) • y) :=
    (Homeomorph.smulOfNeZero (2 * Real.pi) h2pi.ne').measurableEmbedding
  have hnonneg : 0 ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg h2pi.le _)
  have hInt := hemb.integral_map G (μ := (volume : Measure E))
  rw [Measure.map_addHaar_smul volume h2pi.ne', abs_of_nonneg hnonneg,
    integral_smul_measure, ENNReal.toReal_ofReal hnonneg] at hInt
  rw [heq, ← hInt]
  change _ = (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) • ∫ x : E, G x)
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_ne_zero _ h2pi.ne'), Complex.ofReal_one, one_mul]

/-- A tempered distribution is positive-definite under Mathlib's Fourier transform if and only if
its angular Fourier transform is positive. -/
theorem isPositiveDefinite_iff_isPositive_angularFourier (T : 𝓢'(E, ℂ)) :
    T.IsPositiveDefinite ↔ (angularFourier T).IsPositive := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let e1 : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne')
  let e2 : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))
  constructor
  · intro hpd φ hφ
    let φ1 : 𝓢(E, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e1 φ
    have hcomm : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e1
        (φ.postcompCLM Complex.ofRealCLM) = φ1.postcompCLM Complex.ofRealCLM := by ext x; rfl
    rw [angularFourier_apply, angularFourierSchwartz_eq_smul_fourier_comp, map_smul, hcomm]
    obtain ⟨hr, hi⟩ := hpd φ1 (fun x ↦ hφ ((2 * Real.pi) • x))
    change 0 ≤ ((((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) *
        (𝓕 T) (φ1.postcompCLM Complex.ofRealCLM)).re ∧
      ((((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) *
        (𝓕 T) (φ1.postcompCLM Complex.ofRealCLM)).im = 0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, hi, mul_zero, add_zero, and_true]
    exact mul_nonneg (pow_nonneg h2pi.le _) hr
  · intro hang φ hφ
    let φ2 : 𝓢(E, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e2 φ
    have hinv : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e1
        (φ2.postcompCLM Complex.ofRealCLM) = φ.postcompCLM Complex.ofRealCLM := by
      ext x; change (φ ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • x)) : ℂ) = (φ x : ℂ)
      rw [smul_smul, inv_mul_cancel₀ h2pi.ne', one_smul]
    have hEq := congrArg T (angularFourierSchwartz_eq_smul_fourier_comp
      (φ2.postcompCLM Complex.ofRealCLM))
    rw [← angularFourier_apply, map_smul, hinv] at hEq
    obtain ⟨hr, hi⟩ := hang φ2 (fun x ↦ hφ ((2 * Real.pi)⁻¹ • x))
    have hc : 0 < (2 * Real.pi) ^ Module.finrank ℝ E := pow_pos h2pi _
    have hre := congrArg Complex.re hEq; have him := congrArg Complex.im hEq
    change _ = ((((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) * _).re at hre
    change _ = ((((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) * _).im at him
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, add_zero] at hre him
    rw [hi] at him
    exact ⟨nonneg_of_mul_nonneg_right (hre ▸ hr) hc, (mul_eq_zero.mp him.symm).resolve_left hc.ne'⟩

end PositiveDefinite

end TemperedDistribution

namespace Convex

section SphereHomogeneousExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous extension of degree $p \in \mathbb{R}$ of a function $u : S(E) \to \mathbb{R}$
from the unit sphere to $E$, taking value $0$ at the origin and $\|x\|^p u(\|x\|^{-1} x)$ for
$x \ne 0$. -/
noncomputable def sphereHomogeneousExt (p : ℝ) (u : sphere (0 : E) 1 → ℝ) (x : E) : ℝ :=
  if hx : ‖x‖ = 0 then 0 else
    ‖x‖ ^ p * u ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx]⟩

/-- Unapplied characterization of `Convex.sphereHomogeneousExt`. -/
theorem sphereHomogeneousExt_def (p : ℝ) (u : sphere (0 : E) 1 → ℝ) :
    sphereHomogeneousExt p u = fun x : E ↦
      if hx : ‖x‖ = 0 then 0 else
        ‖x‖ ^ p * u ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx]⟩ := by rfl

@[simp, grind =]
theorem sphereHomogeneousExt_zero (p : ℝ) (u : sphere (0 : E) 1 → ℝ) :
    sphereHomogeneousExt p u (0 : E) = 0 := by simp [sphereHomogeneousExt]

/-- Evaluation of `Convex.sphereHomogeneousExt` away from the origin. -/
theorem sphereHomogeneousExt_of_ne_zero (p : ℝ) (u : sphere (0 : E) 1 → ℝ) {x : E} (hx : x ≠ 0) :
    sphereHomogeneousExt p u x =
      ‖x‖ ^ p * u ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ := by
  simp [sphereHomogeneousExt, norm_ne_zero_iff.mpr hx]

@[simp, grind =]
theorem sphereHomogeneousExt_coe_sphere (p : ℝ) (u : sphere (0 : E) 1 → ℝ) (v : sphere (0 : E) 1) :
    sphereHomogeneousExt p u v.1 = u v := by
  have hv_norm : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hv_ne : (v : E) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  rw [sphereHomogeneousExt_of_ne_zero p u hv_ne]
  have hsub : (⟨‖(v : E)‖⁻¹ • (v : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]⟩ :
      sphere (0 : E) 1) = v := Subtype.ext (by simp [hv_norm])
  rw [hsub, hv_norm, Real.one_rpow, one_mul]

/-- Positive homogeneity of degree $p$: $E_p u(t x) = t^p E_p u(x)$ for $t > 0$. -/
theorem sphereHomogeneousExt_smul_pos (p : ℝ) (u : sphere (0 : E) 1 → ℝ) {t : ℝ} (ht : 0 < t)
    (x : E) : sphereHomogeneousExt p u (t • x) = t ^ p * sphereHomogeneousExt p u x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    rw [sphereHomogeneousExt_of_ne_zero p u htx, sphereHomogeneousExt_of_ne_zero p u hx]
    have hsub : (⟨‖t • x‖⁻¹ • (t • x), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr htx)]⟩ :
        sphere (0 : E) 1) =
      ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ := by
      apply Subtype.ext; change ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul, mul_assoc,
        inv_mul_cancel₀ ht.ne', mul_one]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg x),
      mul_assoc]

/-- Evenness of `Convex.sphereHomogeneousExt` when the spherical profile $u$ is even. -/
theorem sphereHomogeneousExt_neg (p : ℝ) {u : sphere (0 : E) 1 → ℝ} (hu : ∀ v, u (-v) = u v)
    (x : E) : sphereHomogeneousExt p u (-x) = sphereHomogeneousExt p u x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [sphereHomogeneousExt_of_ne_zero p u hnx, sphereHomogeneousExt_of_ne_zero p u hx]
    have hsub : (⟨‖-x‖⁻¹ • (-x), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnx)]⟩ :
        sphere (0 : E) 1) =
      -⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ := by
      apply Subtype.ext; change ‖-x‖⁻¹ • (-x) = -(‖x‖⁻¹ • x); rw [norm_neg, smul_neg]
    rw [hsub, hu, norm_neg]

end SphereHomogeneousExt

section HomogeneousTemperedDistribution

private noncomputable def puncturedToSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ({0}ᶜ : Set E)) : sphere (0 : E) 1 :=
  ⟨‖(x : E)‖⁻¹ • (x : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩

private lemma continuous_puncturedToSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (puncturedToSphere (E := E)) :=
  Continuous.subtype_mk
    ((Continuous.inv₀ continuous_subtype_val.norm fun x ↦
      norm_ne_zero_iff.mpr x.2).smul continuous_subtype_val) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every continuous function on the compact unit sphere $S(E)$ is Bochner integrable with
respect to `(volume : Measure E).toSphere`. -/
theorem integrable_toSphere_of_continuous {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) :
    Integrable u (volume : Measure E).toSphere := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma measurable_sphereHomogeneousExt_of_measurable (p : ℝ) {u₀ : sphere (0 : E) 1 → ℝ}
    (hu₀ : Measurable u₀) : Measurable (sphereHomogeneousExt p u₀) := by
  have hsub : Measurable (fun x : ({0}ᶜ : Set E) ↦ sphereHomogeneousExt p u₀ x.1) := by
    have heq : (fun x : ({0}ᶜ : Set E) ↦ sphereHomogeneousExt p u₀ x.1) =
        fun x : ({0}ᶜ : Set E) ↦ ‖(x : E)‖ ^ p * u₀ (puncturedToSphere x) :=
      funext fun x ↦ sphereHomogeneousExt_of_ne_zero p u₀ x.2
    rw [heq]
    exact ((Continuous.rpow_const continuous_subtype_val.norm
      (fun x ↦ Or.inl (norm_ne_zero_iff.mpr x.2))).measurable).mul
        (hu₀.comp continuous_puncturedToSphere.measurable)
  intro s hs
  have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  have h1 := hemb.measurableSet_image.mpr (hsub hs)
  by_cases h0s : (0 : ℝ) ∈ s
  · convert h1.union (measurableSet_singleton (0 : E)) using 1
    ext x; by_cases hx : x = 0
    · subst hx; simp [h0s]
    · simp only [mem_preimage, mem_union, mem_image, Subtype.exists, mem_compl_singleton_iff,
        mem_singleton_iff, hx, or_false]
      exact ⟨fun hxs ↦ ⟨x, hx, hxs, rfl⟩, fun ⟨_, _, hys, hyx⟩ ↦ hyx ▸ hys⟩
  · convert h1 using 1
    ext x; by_cases hx : x = 0
    · subst hx; simp [h0s]
    · simp only [mem_preimage, mem_image, Subtype.exists, mem_compl_singleton_iff]
      exact ⟨fun hxs ↦ ⟨x, hx, hxs, rfl⟩, fun ⟨_, _, hys, hyx⟩ ↦ hyx ▸ hys⟩

private lemma ae_eq_sphereHomogeneousExt_of_ae_eq {p : ℝ} (hfin : 0 < Module.finrank ℝ E)
    {u₁ u₂ : sphere (0 : E) 1 → ℝ} (h : u₁ =ᵐ[(volume : Measure E).toSphere] u₂) :
    sphereHomogeneousExt p u₁ =ᵐ[volume] sphereHomogeneousExt p u₂ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨M, hsubM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null h
  let A : Set E := Subtype.val '' (puncturedToSphere (E := E) ⁻¹' M)
  have hA_meas : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet).measurableSet_image.mpr
      (continuous_puncturedToSphere.measurable hM_meas)
  have hA_zero : (volume : Measure E) A = 0 := by
    rw [← lintegral_indicator_one hA_meas,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hA_meas)]
    have hae : ∀ᵐ v : sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          A.indicator 1 (r • v.1)) = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hM_zero] with v hv
      have hind : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * A.indicator 1 (r • v.1) = 0 := by
        intro r hr
        have hnotA : r • v.1 ∉ A := by
          rintro ⟨y, hyM, hyEq⟩; apply hv
          have hy_proj : puncturedToSphere y = v := Subtype.ext <| by
            have hnorm : ‖(y : E)‖ = r := by
              rw [hyEq, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
            change ‖(y : E)‖⁻¹ • (y : E) = v.1; rw [hnorm, hyEq, inv_smul_smul₀ hr.ne']
          rwa [← hy_proj]
        rw [indicator_of_notMem hnotA]; simp
      rw [setLIntegral_congr_fun measurableSet_Ioi hind, lintegral_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]
  filter_upwards [compl_mem_ae_iff.mpr hA_zero] with x hxA
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sphereHomogeneousExt_of_ne_zero p u₁ hx, sphereHomogeneousExt_of_ne_zero p u₂ hx]
    congr 1; by_contra hne; exact hxA ⟨⟨x, hx⟩, hsubM hne, rfl⟩

private noncomputable def radialWeightHomog (n : ℕ) (p : ℝ) (r : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun s ↦ s ^ (((n - 1 : ℕ) : ℝ) + p)) r +
    (Ici (1 : ℝ)).indicator (fun s ↦ s ^ (p - 1)) r

private lemma measurable_radialWeightHomog (n : ℕ) (p : ℝ) :
    Measurable (radialWeightHomog n p) :=
  ((measurable_id.pow_const _).indicator measurableSet_Ioo).add
    ((measurable_id.pow_const _).indicator measurableSet_Ici)

private lemma radialWeightHomog_nonneg (n : ℕ) (p : ℝ) (r : ℝ) :
    0 ≤ radialWeightHomog n p r := by
  refine add_nonneg ?_ ?_
  · by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr]; exact Real.rpow_nonneg hr.1.le _
    · rw [indicator_of_notMem hr]
  · by_cases hr : r ∈ Ici (1 : ℝ)
    · rw [indicator_of_mem hr]; exact Real.rpow_nonneg (zero_le_one.trans hr) _
    · rw [indicator_of_notMem hr]

private lemma integrableOn_radialWeightHomog {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : p ∈ Ioo (-(n : ℝ)) 0) :
    IntegrableOn (radialWeightHomog n p) (Ioi (0 : ℝ)) volume := by
  have h1 : Integrable ((Ioo (0 : ℝ) 1).indicator
      (fun s ↦ s ^ (((n - 1 : ℕ) : ℝ) + p))) volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    linarith [hp.1]
  have h2 : Integrable ((Ici (1 : ℝ)).indicator (fun s ↦ s ^ (p - 1))) volume :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith [hp.2]) zero_lt_one).integrable_indicator
      measurableSet_Ioi).congr (indicator_ae_eq_of_ae_eq_set Ioi_ae_eq_Ici)
  exact (h1.add h2).integrableOn

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma radial_schwartz_bound [NormedSpace ℝ E] {p : ℝ} (hfin : 1 ≤ Module.finrank ℝ E)
    (u₀ : sphere (0 : E) 1 → ℝ) (φ : 𝓢(E, ℂ)) (v : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    r ^ (Module.finrank ℝ E - 1) * ‖φ (r • v.1) * (sphereHomogeneousExt p u₀ (r • v.1) : ℂ)‖ ≤
      radialWeightHomog (Module.finrank ℝ E) p r * |u₀ v| *
        ({(0, 0), (Module.finrank ℝ E, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ E ℂ) φ := by
  set n := Module.finrank ℝ E
  set S : Finset (ℕ × ℕ) := {(0, 0), (n, 0)}
  set M := S.sup (schwartzSeminormFamily ℂ E ℂ) φ
  rw [sphereHomogeneousExt_smul_pos p u₀ hr v.1, sphereHomogeneousExt_coe_sphere,
    norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr p),
    Real.norm_eq_abs]
  have hM0 : φ.seminorm ℂ 0 0 ≤ M := by
    rw [← schwartzSeminormFamily_apply]
    exact Seminorm.le_def.mp (Finset.le_sup (s := S) (f := schwartzSeminormFamily ℂ E ℂ)
      (b := (0, 0)) (Finset.mem_insert_self _ _)) φ
  have hMn : φ.seminorm ℂ n 0 ≤ M := by
    rw [← schwartzSeminormFamily_apply]
    exact Seminorm.le_def.mp (Finset.le_sup (s := S) (f := schwartzSeminormFamily ℂ E ℂ)
      (b := (n, 0)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) φ
  rcases lt_or_ge r 1 with hr1 | hr1
  · have hmem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
    have hnot : r ∉ Ici (1 : ℝ) := not_le.mpr hr1
    have hw : radialWeightHomog n p r = r ^ (((n - 1 : ℕ) : ℝ) + p) := by
      dsimp only [radialWeightHomog]; rw [indicator_of_mem hmem, indicator_of_notMem hnot, add_zero]
    rw [hw, Real.rpow_add hr, Real.rpow_natCast]
    calc r ^ (n - 1) * (‖φ (r • v.1)‖ * (r ^ p * |u₀ v|))
      _ = r ^ (n - 1) * r ^ p * |u₀ v| * ‖φ (r • v.1)‖ := by ring
      _ ≤ r ^ (n - 1) * r ^ p * |u₀ v| * M :=
        mul_le_mul_of_nonneg_left ((φ.norm_le_seminorm ℂ (r • v.1)).trans hM0) (by positivity)
  · have hnot : r ∉ Ioo (0 : ℝ) 1 := fun h ↦ (not_lt_of_ge hr1) h.2
    have hmem : r ∈ Ici (1 : ℝ) := hr1
    have hw : radialWeightHomog n p r = r ^ (p - 1) := by
      dsimp only [radialWeightHomog]; rw [indicator_of_notMem hnot, indicator_of_mem hmem, zero_add]
    rw [hw]
    have hφ_sem : r ^ n * ‖φ (r • v.1)‖ ≤ M := by
      have h1 : ‖r • v.1‖ ^ n * ‖φ (r • v.1)‖ ≤ M := by
        simpa [norm_iteratedFDeriv_zero] using (φ.le_seminorm ℂ n 0 (r • v.1)).trans hMn
      rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr] at h1
    have hn_eq : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hfin]
    have hp_eq : r ^ p = r ^ (p - 1) * r := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    calc r ^ (n - 1) * (‖φ (r • v.1)‖ * (r ^ p * |u₀ v|))
      _ = r ^ (p - 1) * |u₀ v| * ((r ^ (n - 1) * r) * ‖φ (r • v.1)‖) := by rw [hp_eq]; ring
      _ = r ^ (p - 1) * |u₀ v| * (r ^ n * ‖φ (r • v.1)‖) := by rw [hn_eq]
      _ ≤ r ^ (p - 1) * |u₀ v| * M := mul_le_mul_of_nonneg_left hφ_sem (by positivity)

/-- For $p \in (-\dim_{\mathbb{R}} E, 0)$ and $u \in L^1(S(E))$, the product of any Schwartz
function $\varphi \in \mathcal{S}(E, \mathbb{C})$ with the homogeneous extension $E_p u$ is
Lebesgue integrable on $E$. -/
theorem integrable_schwartz_mul_sphereHomogeneousExt {p : ℝ}
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u : sphere (0 : E) 1 → ℝ}
    (hu : Integrable u (volume : Measure E).toSphere) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ φ x * (sphereHomogeneousExt p u x : ℂ)) volume := by
  have hfin_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (show (0 : ℝ) < (Module.finrank ℝ E : ℝ) by linarith [hp.1, hp.2])
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  set u₀ := hu.1.mk u
  have hu₀_meas : Measurable u₀ := hu.1.measurable_mk
  have hu₀_ae : u =ᵐ[(volume : Measure E).toSphere] u₀ := hu.1.ae_eq_mk
  have hu₀_int : Integrable u₀ (volume : Measure E).toSphere := hu.congr hu₀_ae
  have hg_meas : Measurable (fun x : E ↦ φ x * (sphereHomogeneousExt p u₀ x : ℂ)) :=
    φ.continuous.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_sphereHomogeneousExt_of_measurable p hu₀_meas))
  suffices h0 : Integrable (fun x : E ↦ φ x * (sphereHomogeneousExt p u₀ x : ℂ)) volume by
    refine h0.congr ?_
    filter_upwards [(ae_eq_sphereHomogeneousExt_of_ae_eq (p := p) hfin_pos hu₀_ae).symm] with x hx
    rw [hx]
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  change (∫⁻ x : E, ‖φ x * (sphereHomogeneousExt p u₀ x : ℂ)‖ₑ) < ⊤
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hg_meas.eNorm]
  set n := Module.finrank ℝ E
  set M := ({(0, 0), (n, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E ℂ) φ
  have hw_int := integrableOn_radialWeightHomog hfin_pos hp
  have hinner_le : ∀ v : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ‖φ (r • v.1) * (sphereHomogeneousExt p u₀ (r • v.1) : ℂ)‖ₑ) ≤
      ENNReal.ofReal (|u₀ v| * M) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (radialWeightHomog n p r) := by
    intro v
    rw [← lintegral_const_mul'' _ (measurable_radialWeightHomog n p).ennreal_ofReal.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hr.out.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (apply_nonneg _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r ^ (n - 1) * ‖φ (r • v.1) * (sphereHomogeneousExt p u₀ (r • v.1) : ℂ)‖
      _ ≤ radialWeightHomog n p r * |u₀ v| * M :=
        radial_schwartz_bound (p := p) hfin_pos u₀ φ v hr
      _ = |u₀ v| * M * radialWeightHomog n p r := by ring
  refine lt_of_le_of_lt (lintegral_mono hinner_le) ?_
  have hmeas_v : Measurable (fun v : sphere (0 : E) 1 ↦ ENNReal.ofReal (|u₀ v| * M)) :=
    ((continuous_abs.measurable.comp hu₀_meas).mul_const M).ennreal_ofReal
  rw [lintegral_mul_const _ hmeas_v]
  refine ENNReal.mul_lt_top ?_ ?_
  · refine lt_of_eq_of_lt ?_ (hu₀_int.norm.mul_const M).hasFiniteIntegral
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (apply_nonneg _ _)), Real.norm_eq_abs]
  · refine lt_of_eq_of_lt ?_ hw_int.hasFiniteIntegral
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (radialWeightHomog_nonneg n p r)]

private lemma norm_integral_schwartz_mul_sphereHomogeneousExt_le {p : ℝ}
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u : sphere (0 : E) 1 → ℝ}
    (hu : Integrable u (volume : Measure E).toSphere) (φ : 𝓢(E, ℂ)) :
    ‖∫ x : E, φ x * (sphereHomogeneousExt p u x : ℂ)‖ ≤
      ((∫ r in Ioi (0 : ℝ), radialWeightHomog (Module.finrank ℝ E) p r) *
        ∫ v : sphere (0 : E) 1, ‖u v‖ ∂(volume : Measure E).toSphere) *
        ({(0, 0), (Module.finrank ℝ E, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ E ℂ) φ := by
  have hfin_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (show (0 : ℝ) < (Module.finrank ℝ E : ℝ) by linarith [hp.1, hp.2])
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  set n := Module.finrank ℝ E
  set M := ({(0, 0), (n, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E ℂ) φ
  have hint := integrable_schwartz_mul_sphereHomogeneousExt hp hu φ
  have hw_int := integrableOn_radialWeightHomog hfin_pos hp
  have hprod_int : Integrable (fun v : sphere (0 : E) 1 ↦
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • ‖φ (r • v.1) * (sphereHomogeneousExt p u (r • v.1) : ℂ)‖)
      (volume : Measure E).toSphere :=
    ((TauCeti.integrable_and_integral_eq_integral_prod_toSphere _ hint.norm).1.integral_prod_left
      ).congr (Filter.Eventually.of_forall fun v ↦ TauCeti.integral_volumeIoiPow (n - 1)
        (fun r ↦ ‖φ (r • v.1) * (sphereHomogeneousExt p u (r • v.1) : ℂ)‖))
  calc ‖∫ x : E, φ x * (sphereHomogeneousExt p u x : ℂ)‖
    _ ≤ ∫ x : E, ‖φ x * (sphereHomogeneousExt p u x : ℂ)‖ := norm_integral_le_integral_norm _
    _ = ∫ v : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • ‖φ (r • v.1) * (sphereHomogeneousExt p u (r • v.1) : ℂ)‖)
        ∂(volume : Measure E).toSphere :=
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint.norm
    _ ≤ ∫ v : sphere (0 : E) 1,
        (|u v| * M * ∫ r in Ioi (0 : ℝ), radialWeightHomog n p r)
        ∂(volume : Measure E).toSphere := by
      refine integral_mono hprod_int ((hu.norm.mul_const M).mul_const _) fun v ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ (hw_int.const_mul (|u v| * M)) measurableSet_Ioi fun r hr ↦ ?_
      · refine (hw_int.const_mul (|u v| * M)).mono' ?_ ?_
        · have hcont : ContinuousOn (fun r : ℝ ↦
              r ^ (n - 1) • ‖φ (r • v.1) * ((r ^ p * u v : ℝ) : ℂ)‖) (Ioi (0 : ℝ)) :=
            (continuous_pow (n - 1)).continuousOn.smul (ContinuousOn.norm (ContinuousOn.mul
              (φ.continuous.comp (continuous_id.smul continuous_const)).continuousOn
              (Complex.continuous_ofReal.comp_continuousOn ((ContinuousOn.rpow_const continuousOn_id
                fun r hr ↦ Or.inl hr.out.ne').mul continuousOn_const))))
          refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
          dsimp only
          rw [sphereHomogeneousExt_smul_pos p u hr.out v.1, sphereHomogeneousExt_coe_sphere]
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
          dsimp only
          rw [smul_eq_mul,
            Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.out.le _) (norm_nonneg _))]
          calc r ^ (n - 1) * ‖φ (r • v.1) * (sphereHomogeneousExt p u (r • v.1) : ℂ)‖
            _ ≤ radialWeightHomog n p r * |u v| * M :=
              radial_schwartz_bound (p := p) hfin_pos u φ v hr.out
            _ = |u v| * M * radialWeightHomog n p r := by ring
      · rw [smul_eq_mul]
        calc r ^ (n - 1) * ‖φ (r • v.1) * (sphereHomogeneousExt p u (r • v.1) : ℂ)‖
          _ ≤ radialWeightHomog n p r * |u v| * M :=
            radial_schwartz_bound (p := p) hfin_pos u φ v hr.out
          _ = |u v| * M * radialWeightHomog n p r := by ring
    _ = ((∫ r in Ioi (0 : ℝ), radialWeightHomog n p r) *
        ∫ v : sphere (0 : E) 1, ‖u v‖ ∂(volume : Measure E).toSphere) * M := by
      have hcongr : (fun v : sphere (0 : E) 1 ↦
          |u v| * M * ∫ r in Ioi (0 : ℝ), radialWeightHomog n p r) =
          fun v ↦ ‖u v‖ * (M * ∫ r in Ioi (0 : ℝ), radialWeightHomog n p r) := by
        ext v; rw [Real.norm_eq_abs]; ring
      rw [hcongr, integral_mul_const]; ring

/-- Tempered distribution on $E$ induced by a homogeneous extension $E_p u$ of degree
$p \in (-\dim_{\mathbb{R}} E, 0)$ of a sphere-integrable profile $u \in L^1(S(E))$. -/
noncomputable def homogeneousTemperedDistribution (p : ℝ)
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) (u : sphere (0 : E) 1 → ℝ)
    (hu : Integrable u (volume : Measure E).toSphere) : 𝓢'(E, ℂ) :=
  toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ <|
    SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
      (fun φ : 𝓢(E, ℂ) ↦ ∫ x : E, φ x * (sphereHomogeneousExt p u x : ℂ))
      (fun φ ψ ↦ by
        rw [← integral_add (integrable_schwartz_mul_sphereHomogeneousExt hp hu φ)
          (integrable_schwartz_mul_sphereHomogeneousExt hp hu ψ)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          change (φ x + ψ x) * _ = _; ring))
      (fun a φ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          change (a * φ x) * _ = _; ring))
      ⟨{(0, 0), (Module.finrank ℝ E, 0)},
        (∫ r in Ioi (0 : ℝ), radialWeightHomog (Module.finrank ℝ E) p r) *
          ∫ v : sphere (0 : E) 1, ‖u v‖ ∂(volume : Measure E).toSphere,
        mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun r _ ↦
          radialWeightHomog_nonneg _ p r) (integral_nonneg fun _ ↦ norm_nonneg _),
        norm_integral_schwartz_mul_sphereHomogeneousExt_le hp hu⟩

@[simp]
theorem homogeneousTemperedDistribution_apply (p : ℝ)
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) (u : sphere (0 : E) 1 → ℝ)
    (hu : Integrable u (volume : Measure E).toSphere) (φ : 𝓢(E, ℂ)) :
    homogeneousTemperedDistribution p hp u hu φ =
      ∫ x : E, φ x * (sphereHomogeneousExt p u x : ℂ) := by rfl

/-- Unapplied characterization of `Convex.homogeneousTemperedDistribution`. -/
theorem homogeneousTemperedDistribution_def (p : ℝ)
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) (u : sphere (0 : E) 1 → ℝ)
    (hu : Integrable u (volume : Measure E).toSphere) :
    (homogeneousTemperedDistribution p hp u hu : 𝓢(E, ℂ) → ℂ) =
      fun φ ↦ ∫ x : E, φ x * (sphereHomogeneousExt p u x : ℂ) := by ext φ; rfl

/-- Polar coordinate formula for `Convex.homogeneousTemperedDistribution`. -/
theorem homogeneousTemperedDistribution_eq_integral_toSphere (p : ℝ)
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) (u : sphere (0 : E) 1 → ℝ)
    (hu : Integrable u (volume : Measure E).toSphere) (φ : 𝓢(E, ℂ)) :
    homogeneousTemperedDistribution p hp u hu φ =
      ∫ v : sphere (0 : E) 1, (u v : ℂ) *
        (∫ r in Ioi (0 : ℝ),
          ((r ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + p) : ℝ) : ℂ) * φ (r • v.1))
        ∂(volume : Measure E).toSphere := by
  have hfin_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (show (0 : ℝ) < (Module.finrank ℝ E : ℝ) by linarith [hp.1, hp.2])
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  rw [homogeneousTemperedDistribution_apply,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _
      (integrable_schwartz_mul_sphereHomogeneousExt hp hu φ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  change (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      (φ (r • v.1) * (sphereHomogeneousExt p u (r • v.1) : ℂ))) =
    (u v : ℂ) * ∫ r in Ioi (0 : ℝ),
      ((r ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + p) : ℝ) : ℂ) * φ (r • v.1)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [sphereHomogeneousExt_smul_pos p u hr.out v.1, sphereHomogeneousExt_coe_sphere,
    Real.rpow_add hr.out, Real.rpow_natCast, Complex.real_smul]; push_cast; ring

/-- If $u(v) \ge 0$ everywhere on $S(E)$, then `homogeneousTemperedDistribution p hp u hu` is a
positive tempered distribution. -/
theorem isPositive_homogeneousTemperedDistribution {p : ℝ}
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u : sphere (0 : E) 1 → ℝ}
    (hu : Integrable u (volume : Measure E).toSphere) (hnonneg : ∀ v, 0 ≤ u v) :
    (homogeneousTemperedDistribution p hp u hu).IsPositive := by
  intro φ hφ
  rw [homogeneousTemperedDistribution_apply]
  have hreal : (fun x : E ↦ (φ.postcompCLM Complex.ofRealCLM) x *
        (sphereHomogeneousExt p u x : ℂ)) =
      fun x : E ↦ ((φ x * sphereHomogeneousExt p u x : ℝ) : ℂ) := by ext x; simp
  rw [hreal, integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨integral_nonneg fun x ↦ mul_nonneg (hφ x) ?_, rfl⟩
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sphereHomogeneousExt_of_ne_zero p u hx]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) p) (hnonneg _)

end HomogeneousTemperedDistribution

section FunkSelfAdjointAndRadonFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Zonal kernel commutation for the spherical Funk transform:
$(F (k(\langle \theta, \cdot\rangle)))(\xi) = (F (k(\langle \xi, \cdot\rangle)))(\theta)$. -/
theorem funkTransform_zonal_comm (k : ℝ → ℝ) (θ ξ : sphere (0 : E) 1) :
    funkTransform (fun w ↦ k ⟪θ.1, w.1⟫_ℝ) ξ =
      funkTransform (fun w ↦ k ⟪ξ.1, w.1⟫_ℝ) θ := by
  let T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (θ.1 - ξ.1))ᗮ.reflection
  have hθ : T θ.1 = ξ.1 := Submodule.reflection_sub_of_inner_comm
    (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]) (real_inner_comm _ _)
  have hξ : T ξ.1 = θ.1 := by rw [← hθ]; exact (ℝ ∙ (θ.1 - ξ.1))ᗮ.reflection_reflection θ.1
  have hTξ : T.unitSphereEquiv ξ = θ := Subtype.ext (by simpa using hξ)
  have hfun : (fun w : sphere (0 : E) 1 ↦ k ⟪θ.1, w.1⟫_ℝ) =
      fun w ↦ (fun v : sphere (0 : E) 1 ↦ k ⟪ξ.1, v.1⟫_ℝ) (T.unitSphereEquiv w) := by
    ext w; dsimp only; rw [← T.inner_map_map, hθ, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  rw [hfun, funkTransform_comp_linearIsometryEquiv T (fun v ↦ k ⟪ξ.1, v.1⟫_ℝ) ξ, hTξ]

private def restrictOrthoEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂)
    (ξ : sphere (0 : E₁) 1) :
    (ℝ ∙ (ξ : E₁))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (e.unitSphereEquiv ξ : E₂))ᗮ where
  toFun x := ⟨e x.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2⟩
  invFun y := ⟨e.symm y.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [← e.inner_map_map, e.apply_symm_apply]
    simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  norm_map' x := e.norm_map x.1

private lemma integral_toSphere_linearIsometryEquiv_gen {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : sphere (0 : E₂) 1 → ℝ) :
    ∫ u : sphere (0 : E₁) 1, g (e.unitSphereEquiv u) ∂(volume : Measure E₁).toSphere =
      ∫ v : sphere (0 : E₂) 1, g v ∂(volume : Measure E₂).toSphere := by
  have hmap : (volume : Measure E₁).toSphere.map e.unitSphereEquiv =
      (volume : Measure E₂).toSphere := by
    rw [show (e.unitSphereEquiv : _ → _) = Subtype.map e (fun x hx ↦ by simpa using hx) from
      funext fun _ ↦ Subtype.ext (by simp), e.map_toSphere _, e.measurePreserving.map_eq]
  have hemb : MeasurableEmbedding e.unitSphereEquiv := by
    rw [show (e.unitSphereEquiv : _ → _) = (e.unitSphereIsometryEquiv.toHomeomorph : _ → _) from
      funext fun _ ↦ Subtype.ext (by simp)]
    exact e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  rw [← hmap, hemb.integral_map]

/-- Continuity of `Convex.funkTransform u` on any finite-dimensional real inner product space for
continuous $u : S(E) \to \mathbb{R}$. -/
theorem continuous_funkTransform_of_continuous {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) :
    Continuous (funkTransform u) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let u_fin : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 → ℝ :=
    fun v ↦ u (e.symm.unitSphereEquiv v)
  have hu_fin : Continuous u_fin := hu.comp e.symm.isometry_unitSphereEquiv.continuous
  have hEq : funkTransform u = fun ξ ↦ funkTransform u_fin (e.unitSphereEquiv ξ) := by
    ext ξ; rw [funkTransform_def, funkTransform_def]
    have hcomp : ∀ w : sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1, u (orthoSphereIncl ξ w) =
        u_fin (orthoSphereIncl (e.unitSphereEquiv ξ)
          ((restrictOrthoEquiv e ξ).unitSphereEquiv w)) := fun w ↦ by
      dsimp only [u_fin]; congr 1; apply Subtype.ext
      simp only [coe_orthoSphereIncl, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      exact (e.symm_apply_apply w.1.1).symm
    simp_rw [hcomp]
    exact integral_toSphere_linearIsometryEquiv_gen (restrictOrthoEquiv e ξ)
      (fun v ↦ u_fin (orthoSphereIncl (e.unitSphereEquiv ξ) v))
  rw [hEq]; exact (continuous_funkTransform hu_fin).comp e.isometry_unitSphereEquiv.continuous

private lemma integral_toSphere_eq_mul_averageSphereFun (e₁ : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∫ ξ : sphere (0 : E) 1, f ξ ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ *
        ∫ h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)), f (toHomeomorphSphere h.1 e₁)
          ∂isClosedOrthogonalSubgroup_top.haarMeasure := by
  rw [← isClosedOrthogonalSubgroup_top.integral_averageSphereFun_eq
    (toSphere_volume_isGroupInvariantMeasure ⊤) hf]
  have hinv := isClosedOrthogonalSubgroup_top.isGroupInvariantSphereFun_averageSphereFun f
  have hconst : ∀ u : sphere (0 : E) 1,
      isClosedOrthogonalSubgroup_top.averageSphereFun f u =
        isClosedOrthogonalSubgroup_top.averageSphereFun f e₁ := fun u ↦ by
    let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₁.1 - u.1))ᗮ.reflection
    have hRu : toHomeomorphSphere R e₁ = u := Subtype.ext <|
      Submodule.reflection_sub_of_inner_comm
        (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]) (real_inner_comm _ _)
    rw [← hRu]; exact hinv.apply_eq (Subgroup.mem_top R) e₁
  simp_rw [hconst, integral_const, smul_eq_mul]; rfl

private lemma integral_funkTransform_mul_eq_haar {e₁ e₂ : sphere (0 : E) 1}
    (horth : ⟪e₁.1, e₂.1⟫_ℝ = 0) {u v : sphere (0 : E) 1 → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    ∫ ξ : sphere (0 : E) 1, funkTransform u ξ * v ξ ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ *
        (volume : Measure (ℝ ∙ (e₁ : E))ᗮ).toSphere.real univ *
          ∫ h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)),
            u (toHomeomorphSphere h.1 e₂) * v (toHomeomorphSphere h.1 e₁)
            ∂isClosedOrthogonalSubgroup_top.haarMeasure := by
  have : IsProbabilityMeasure (isClosedOrthogonalSubgroup_top (E := E)).haarMeasure :=
    isClosedOrthogonalSubgroup_top.isProbabilityMeasure_haarMeasure
  have : Measure.IsMulRightInvariant (isClosedOrthogonalSubgroup_top (E := E)).haarMeasure :=
    isClosedOrthogonalSubgroup_top.isMulRightInvariant_haarMeasure
  rw [integral_toSphere_eq_mul_averageSphereFun e₁ (f := fun ξ ↦ funkTransform u ξ * v ξ)
    ((continuous_funkTransform_of_continuous hu).mul hv)]
  have hfunk_g : ∀ h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)),
      funkTransform u (toHomeomorphSphere h.1 e₁) * v (toHomeomorphSphere h.1 e₁) =
        ∫ w : sphere (0 : (ℝ ∙ (e₁ : E))ᗮ) 1,
          u (toHomeomorphSphere h.1 (orthoSphereIncl e₁ w)) * v (toHomeomorphSphere h.1 e₁)
          ∂(volume : Measure (ℝ ∙ (e₁ : E))ᗮ).toSphere := fun h ↦ by
    have heq_sp : ∀ q : sphere (0 : E) 1, toHomeomorphSphere h.1 q = h.1.unitSphereEquiv q :=
      fun q ↦ Subtype.ext (by simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply])
    rw [heq_sp e₁, ← funkTransform_comp_linearIsometryEquiv h.1 u e₁, funkTransform_def,
      ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [heq_sp])
  simp_rw [hfunk_g]
  have : CompactSpace (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) := isClosedOrthogonalSubgroup_top.compactSpace
  have : CompactSpace (sphere (0 : (ℝ ∙ (e₁ : E))ᗮ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcont_joint : Continuous (Function.uncurry fun (h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)))
      (w : sphere (0 : (ℝ ∙ (e₁ : E))ᗮ) 1) ↦
        u (toHomeomorphSphere h.1 (orthoSphereIncl e₁ w)) * v (toHomeomorphSphere h.1 e₁)) :=
    (hu.comp (continuous_toHomeomorphSphere_prod.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_orthoSphereIncl e₁).comp continuous_snd)))).mul
      (hv.comp (continuous_toHomeomorphSphere_prod.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)))
  rw [integral_integral_swap_of_hasCompactSupport hcont_joint (HasCompactSupport.of_compactSpace _)]
  have hinner_eq : ∀ w : sphere (0 : (ℝ ∙ (e₁ : E))ᗮ) 1,
      (∫ h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)),
        u (toHomeomorphSphere h.1 (orthoSphereIncl e₁ w)) * v (toHomeomorphSphere h.1 e₁)
        ∂isClosedOrthogonalSubgroup_top.haarMeasure) =
      ∫ h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)),
        u (toHomeomorphSphere h.1 e₂) * v (toHomeomorphSphere h.1 e₁)
        ∂isClosedOrthogonalSubgroup_top.haarMeasure := fun w ↦ by
    set u₀ := orthoSphereIncl e₁ w
    let R₀ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₂.1 - u₀.1))ᗮ.reflection
    have hR₀_e₂ : R₀ e₂.1 = u₀.1 := Submodule.reflection_sub_of_inner_comm
      (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]) (real_inner_comm _ _)
    have hR₀_e₁ : R₀ e₁.1 = e₁.1 :=
      TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero <| by
        rw [inner_sub_left]
        linarith [real_inner_comm e₁.1 e₂.1, horth, inner_orthoSphereIncl_eq_zero e₁ w]
    let r₀ : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) := ⟨R₀, Subgroup.mem_top R₀⟩
    have hswap : (fun h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) ↦
          u (toHomeomorphSphere h.1 u₀) * v (toHomeomorphSphere h.1 e₁)) =
        fun h ↦ u (toHomeomorphSphere (h * r₀).1 e₂) * v (toHomeomorphSphere (h * r₀).1 e₁) := by
      ext h; congr 2 <;> apply Subtype.ext <;> simp [r₀, Subgroup.coe_mul, hR₀_e₂, hR₀_e₁]
    rw [hswap]
    exact integral_mul_right_eq_self
      (fun h : (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) ↦
        u (toHomeomorphSphere h.1 e₂) * v (toHomeomorphSphere h.1 e₁)) r₀
  simp_rw [hinner_eq, integral_const, smul_eq_mul]; ring

/-- Self-adjointness of `Convex.funkTransform` on $L^2(S(E))$ for continuous sphere profiles when
$\dim_{\mathbb{R}} E \ge 2$:
$\int_{S(E)} (F u)(\xi)\,v(\xi)\,d\sigma(\xi) = \int_{S(E)} u(w)\,(F v)(w)\,d\sigma(w)$. -/
theorem integral_funkTransform_mul_eq (hdim : 2 ≤ Module.finrank ℝ E)
    {u v : sphere (0 : E) 1 → ℝ} (hu : Continuous u) (hv : Continuous v) :
    ∫ ξ : sphere (0 : E) 1, funkTransform u ξ * v ξ ∂(volume : Measure E).toSphere =
      ∫ w : sphere (0 : E) 1, u w * funkTransform v w ∂(volume : Measure E).toSphere := by
  let b := stdOrthonormalBasis ℝ E
  let e₁ : sphere (0 : E) 1 := ⟨b ⟨0, by omega⟩, by rw [mem_sphere_zero_iff_norm, b.norm_eq_one]⟩
  let e₂ : sphere (0 : E) 1 := ⟨b ⟨1, by omega⟩, by rw [mem_sphere_zero_iff_norm, b.norm_eq_one]⟩
  have horth12 : ⟪e₁.1, e₂.1⟫_ℝ = 0 := b.inner_eq_zero (by simp)
  have horth21 : ⟪e₂.1, e₁.1⟫_ℝ = 0 := by rw [real_inner_comm, horth12]
  rw [integral_funkTransform_mul_eq_haar horth12 hu hv,
    show (fun w : sphere (0 : E) 1 ↦ u w * funkTransform v w) = fun w ↦ funkTransform v w * u w
      from funext fun _ ↦ mul_comm _ _,
    integral_funkTransform_mul_eq_haar horth21 hv hu]
  let S : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₁.1 - e₂.1))ᗮ.reflection
  have hS1 : S e₁.1 = e₂.1 := Submodule.reflection_sub_of_inner_comm
    (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]) (real_inner_comm _ _)
  have hvol_eq : (volume : Measure (ℝ ∙ (e₁ : E))ᗮ).toSphere.real univ =
      (volume : Measure (ℝ ∙ (e₂ : E))ᗮ).toSphere.real univ := by
    have hSe1 : S.unitSphereEquiv e₁ = e₂ := Subtype.ext (by simpa using hS1)
    have h1 := integral_toSphere_linearIsometryEquiv_gen (restrictOrthoEquiv S e₁) (fun _ ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rwa [hSe1] at h1
  rw [hvol_eq]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For $\dim_{\mathbb{R}} E \ge 2$, the homogeneity degree $1 - \dim_{\mathbb{R}} E$ lies in
$(-\dim_{\mathbb{R}} E, 0)$. -/
theorem one_sub_finrank_mem_Ioo (hdim : 2 ≤ Module.finrank ℝ E) :
    1 - (Module.finrank ℝ E : ℝ) ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0 := by
  have hd : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  exact ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For $\dim_{\mathbb{R}} E \ge 2$, the homogeneity degree $-1$ lies in
$(-\dim_{\mathbb{R}} E, 0)$. -/
theorem neg_one_mem_Ioo_neg_finrank (hdim : 2 ≤ Module.finrank ℝ E) :
    (-1 : ℝ) ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0 := by
  have hd : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  exact ⟨by linarith, by norm_num⟩

private noncomputable def orthoSliceLinearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (w : sphere (0 : F) 1) :
    WithLp 2 (ℝ × (ℝ ∙ (w : F))ᗮ) ≃ₗᵢ[ℝ] F where
  toFun sy := (WithLp.ofLp sy).1 • w.1 + (WithLp.ofLp sy).2.1
  invFun x := WithLp.toLp 2 (⟪x, w.1⟫_ℝ,
    ⟨x - ⟪x, w.1⟫_ℝ • w.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, sub_self]⟩)
  map_add' a b := by
    rw [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, add_add_add_comm]
  map_smul' c a := by
    rw [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul,
      mul_smul, smul_add, RingHom.id_apply]
  left_inv sy := by
    apply WithLp.ofLp_injective 2; ext
    · change ⟪(WithLp.ofLp sy).1 • w.1 + (WithLp.ofLp sy).2.1, w.1⟫_ℝ = (WithLp.ofLp sy).1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (WithLp.ofLp sy).2.2, add_zero]
    · change ((WithLp.ofLp sy).1 • w.1 + (WithLp.ofLp sy).2.1) -
          ⟪(WithLp.ofLp sy).1 • w.1 + (WithLp.ofLp sy).2.1, w.1⟫_ℝ • w.1 = (WithLp.ofLp sy).2.1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (WithLp.ofLp sy).2.2, add_zero,
        add_sub_cancel_left]
  right_inv x := by simp
  norm_map' sy := by
    change ‖(WithLp.ofLp sy).1 • w.1 + (WithLp.ofLp sy).2.1‖ = ‖sy‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (WithLp.ofLp sy).2.2, mul_zero,
      mul_zero, add_zero, norm_smul, norm_eq_of_mem_sphere, mul_one, Submodule.norm_coe]
    simpa using (WithLp.prod_norm_sq_eq_of_L2 (x := sy)).symm

private lemma integral_orthoSlice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : sphere (0 : E) 1) {f : E → G} (hf : Integrable f volume) :
    ∫ x : E, f x = ∫ s : ℝ, ∫ y : (ℝ ∙ (w : E))ᗮ, f (s • w.1 + y.1) := by
  let mEquiv : (ℝ × (ℝ ∙ (w : E))ᗮ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × (ℝ ∙ (w : E))ᗮ)).trans
      (orthoSliceLinearIsometryEquiv w).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving mEquiv (volume.prod volume) volume :=
    (WithLp.volume_preserving_toLp ℝ ↥(ℝ ∙ (w : E))ᗮ).trans
      (orthoSliceLinearIsometryEquiv w).measurePreserving
  have hint : Integrable (fun sy : ℝ × (ℝ ∙ (w : E))ᗮ ↦ f (mEquiv sy)) (volume.prod volume) :=
    (hmp.integrable_comp_emb mEquiv.measurableEmbedding).mpr hf
  have hInt := mEquiv.measurableEmbedding.integral_map (μ := volume.prod volume) f
  rw [hmp.map_eq] at hInt
  rw [hInt, integral_prod (fun sy : ℝ × (ℝ ∙ (w : E))ᗮ ↦ f (mEquiv sy)) hint]
  rfl

private lemma integrable_orthoSlice_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : sphere (0 : E) 1) {f : E → G} (hf : Integrable f volume) :
    Integrable (fun s : ℝ ↦ ∫ y : (ℝ ∙ (w : E))ᗮ, f (s • w.1 + y.1)) volume := by
  let mEquiv : (ℝ × (ℝ ∙ (w : E))ᗮ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × (ℝ ∙ (w : E))ᗮ)).trans
      (orthoSliceLinearIsometryEquiv w).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving mEquiv (volume.prod volume) volume :=
    (WithLp.volume_preserving_toLp ℝ ↥(ℝ ∙ (w : E))ᗮ).trans
      (orthoSliceLinearIsometryEquiv w).measurePreserving
  exact ((hmp.integrable_comp_emb mEquiv.measurableEmbedding).mpr hf).integral_prod_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma schwartz_one_add_norm_bound (φ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  let m : ℕ × ℕ := (N, 0)
  let C : ℝ := 2 ^ N * (Finset.Iic m).sup (fun m' ↦ SchwartzMap.seminorm ℂ m'.1 m'.2) φ
  refine ⟨C, mul_nonneg (by positivity) (apply_nonneg _ _), fun x ↦ ?_⟩
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    Real.rpow_natCast, mul_comm]
  simpa [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := m) (k := N) (n := 0) le_rfl le_rfl φ x

/-- For any Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{C})$ and unit direction
$w \in S(E)$, the restriction $t \mapsto (\mathcal{F}\varphi)(t w)$ along the line $\mathbb{R} w$
is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_line_fourier_schwartz (φ : 𝓢(E, ℂ)) (w : sphere (0 : E) 1) :
    Integrable (fun t : ℝ ↦ 𝓕 φ (t • w.1)) volume := by
  obtain ⟨C', hC'0, hC'⟩ := schwartz_one_add_norm_bound (𝓕 φ) 2
  have h1d : Integrable (fun t : ℝ ↦ C' * (1 + ‖t‖) ^ (-(2 : ℝ))) volume :=
    (integrable_one_add_norm (E := ℝ) (r := (2 : ℝ))
      (by rw [Module.finrank_self]; norm_num)).const_mul C'
  refine h1d.mono ((𝓕 φ).continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have htnorm : ‖t • w.1‖ = ‖t‖ := by rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
  rw [Real.norm_of_nonneg (mul_nonneg hC'0 (Real.rpow_nonneg (by positivity) _))]
  simpa [htnorm] using hC' (t • w.1)

/-- One-dimensional Fourier slice identity for Schwartz functions: integrating $\mathcal{F}\varphi$
along the line $\mathbb{R} w$ equals the hyperplane integral of $\varphi$ over $w^\perp$. -/
theorem integral_line_fourier_schwartz_eq_hyperplane (φ : 𝓢(E, ℂ)) (w : sphere (0 : E) 1) :
    ∫ t : ℝ, 𝓕 φ (t • w.1) = ∫ y : (ℝ ∙ (w : E))ᗮ, φ y.1 := by
  let g : ℝ → ℂ := fun s ↦ ∫ y : (ℝ ∙ (w : E))ᗮ, φ (s • w.1 + y.1)
  have hg_int : Integrable g volume := integrable_orthoSlice_left w φ.integrable
  set N := Module.finrank ℝ (ℝ ∙ (w : E))ᗮ + 1
  obtain ⟨C, hC0, hC⟩ := schwartz_one_add_norm_bound φ N
  have hdom_int : Integrable (fun y : (ℝ ∙ (w : E))ᗮ ↦ C * (1 + ‖y‖) ^ (-(N : ℝ))) volume :=
    (integrable_one_add_norm (by exact_mod_cast Nat.lt_succ_self _)).const_mul C
  have hg_cont : Continuous g := by
    refine continuous_of_dominated
      (fun s ↦ (φ.continuous.comp
        (continuous_const.add continuous_subtype_val)).aestronglyMeasurable)
      (fun s ↦ Filter.Eventually.of_forall fun y ↦ ?_) hdom_int
      (Filter.Eventually.of_forall fun y ↦
        φ.continuous.comp ((continuous_id.smul continuous_const).add continuous_const))
    have hnorm_orth : ‖y‖ ≤ ‖s • w.1 + y.1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
        inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, mul_zero, mul_zero, add_zero,
        Submodule.norm_coe]
      linarith [sq_nonneg ‖s • w.1‖]
    exact (hC (s • w.1 + y.1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (neg_nonpos.mpr (Nat.cast_nonneg N))) hC0)
  have hFg_eq : 𝓕 g = fun t : ℝ ↦ 𝓕 φ (t • w.1) := by
    ext t
    rw [Real.fourier_real_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
      integral_orthoSlice w ((Real.fourierIntegral_convergent_iff (t • w.1)).mpr φ.integrable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [g]
    rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hinner : ⟪s • w.1 + y.1, t • w.1⟫_ℝ = s * t := by
      rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
      ring
    rw [hinner, Circle.smul_def, smul_eq_mul]
  have hFg_int : Integrable (𝓕 g) volume := hFg_eq.symm ▸ integrable_line_fourier_schwartz φ w
  have hinv := hg_int.fourierInv_fourier_eq hFg_int hg_cont.continuousAt (v := (0 : ℝ))
  have hinv0 : 𝓕⁻ (𝓕 g) 0 = ∫ t : ℝ, 𝓕 φ (t • w.1) := by
    rw [Real.fourierInv_eq, hFg_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp)
  rw [← hinv0, hinv]; simp [g]

private lemma integral_univ_eq_add_Ioi_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : ℝ → G} (hh : Integrable h volume) :
    ∫ t : ℝ, h t = (∫ r in Ioi (0 : ℝ), h r) + ∫ r in Ioi (0 : ℝ), h (-r) := by
  have hnull : (volume : Measure ℝ) ((Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ) = 0 := by
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} := by
      ext x; simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, not_or, not_lt,
        mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun hx ↦ ⟨hx.le, hx.ge⟩⟩
    rw [hcompl, Real.volume_singleton]
  have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    rw [compl_compl] at hx
    exact iff_of_true hx (mem_univ x)
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    setIntegral_union (disjoint_iff_inf_le.mpr fun x hx ↦ (lt_asymm hx.1 hx.2).elim)
      measurableSet_Iio hh.integrableOn hh.integrableOn]
  congr 1
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self volume
  calc ∫ r in Iio (0 : ℝ), h r
    _ = ∫ r, (Iio (0 : ℝ)).indicator h r ∂Measure.map Neg.neg volume := by
      rw [hmap, integral_indicator measurableSet_Iio]
    _ = ∫ r, (Iio (0 : ℝ)).indicator h (-r) := hemb.integral_map _
    _ = ∫ r in Ioi (0 : ℝ), h (-r) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only
      by_cases hr : 0 < r
      · rw [indicator_of_mem (neg_lt_zero.mpr hr : -r ∈ Iio (0 : ℝ)), indicator_of_mem hr]
      · rw [indicator_of_notMem (fun h : -r ∈ Iio 0 ↦ hr (neg_lt_zero.mp h)),
          indicator_of_notMem hr]

/-- Distributional spherical Radon--Fourier identity under Mathlib's Fourier transform `𝓕`:
for $\dim_{\mathbb{R}} E \ge 2$ and an even continuous function $u : S(E) \to \mathbb{R}$,
$\mathcal{F}(E_{1-n} u) = \tfrac{1}{2} E_{-1}(F u)$ in $\mathcal{S}'(E, \mathbb{C})$. -/
theorem fourier_sphereHomogeneousExt_one_sub_finrank (hdim : 2 ≤ Module.finrank ℝ E)
    {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) (heven : ∀ v, u (-v) = u v) :
    𝓕 (homogeneousTemperedDistribution (1 - (Module.finrank ℝ E : ℝ))
      (one_sub_finrank_mem_Ioo hdim) u (integrable_toSphere_of_continuous hu)) =
      ((1 / 2 : ℝ) : ℂ) • homogeneousTemperedDistribution (-1)
        (neg_one_mem_Ioo_neg_finrank hdim) (funkTransform u)
        (integrable_toSphere_of_continuous (continuous_funkTransform_of_continuous hu)) := by
  refine TemperedDistribution.ext_of_postcomp_ofReal fun φ_r ↦ ?_
  set φ : 𝓢(E, ℂ) := φ_r.postcompCLM Complex.ofRealCLM
  set n := Module.finrank ℝ E
  rw [TemperedDistribution.fourier_apply, smul_apply,
    homogeneousTemperedDistribution_eq_integral_toSphere,
    homogeneousTemperedDistribution_eq_integral_toSphere]
  have hexp_lhs : ((n - 1 : ℕ) : ℝ) + (1 - (n : ℝ)) = 0 := by
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1, Nat.cast_one]; ring
  have hexp_rhs : ((n - 1 : ℕ) : ℝ) + (-1 : ℝ) = ((n - 2 : ℕ) : ℝ) := by
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1, Nat.cast_sub hdim, Nat.cast_one]; norm_num; ring
  have hlhs_simp : (fun w : sphere (0 : E) 1 ↦ (u w : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (((n - 1 : ℕ) : ℝ) + (1 - (n : ℝ))) : ℝ) : ℂ) * 𝓕 φ (r • w.1)) =
      fun w ↦ (u w : ℂ) * ∫ r in Ioi (0 : ℝ), 𝓕 φ (r • w.1) := by
    ext w; rw [hexp_lhs]; simp
  have hrhs_simp : (fun ξ : sphere (0 : E) 1 ↦ (funkTransform u ξ : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r ^ (((n - 1 : ℕ) : ℝ) + (-1 : ℝ)) : ℝ) : ℂ) * φ (r • ξ.1)) =
      fun ξ ↦ ((funkTransform u ξ *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 2) * φ_r (r • ξ.1) : ℝ) : ℂ) := by
    ext ξ; rw [hexp_rhs]
    have h1 : (fun r : ℝ ↦ ((r ^ ((n - 2 : ℕ) : ℝ) : ℝ) : ℂ) * φ (r • ξ.1)) =
        fun r ↦ ((r ^ (n - 2) * φ_r (r • ξ.1) : ℝ) : ℂ) := by
      ext r; rw [Real.rpow_natCast]; simp [φ]
    simp_rw [h1]; rw [integral_complex_ofReal]; push_cast; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hlhs_simp)),
    integral_congr_ae (Filter.Eventually.of_forall (congrFun hrhs_simp))]
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hanti : (∫ w : sphere (0 : E) 1, (u w : ℂ) * (∫ r in Ioi (0 : ℝ), 𝓕 φ (r • w.1))
        ∂(volume : Measure E).toSphere) =
      ∫ w : sphere (0 : E) 1, (u w : ℂ) * (∫ r in Ioi (0 : ℝ), 𝓕 φ ((-r) • w.1))
        ∂(volume : Measure E).toSphere := by
    let g_neg : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hmap := (toSphere_volume_isGroupInvariantMeasure (E := E) ⊤).map_eq (g := g_neg)
      (Subgroup.mem_top g_neg)
    have hInt := (toHomeomorphSphere g_neg).measurableEmbedding.integral_map
      (μ := (volume : Measure E).toSphere)
      (fun w : sphere (0 : E) 1 ↦ (u w : ℂ) * ∫ r in Ioi (0 : ℝ), 𝓕 φ (r • w.1))
    rw [hmap] at hInt
    rw [hInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [toHomeomorphSphere_neg_apply, heven w]
    congr 2; ext r; change 𝓕 φ (r • -(w : E)) = 𝓕 φ ((-r) • (w : E)); rw [smul_neg, neg_smul]
  have hhalf : (∫ w : sphere (0 : E) 1, (u w : ℂ) * (∫ r in Ioi (0 : ℝ), 𝓕 φ (r • w.1))
        ∂(volume : Measure E).toSphere) =
      ((1 / 2 : ℝ) : ℂ) * ∫ w : sphere (0 : E) 1, (u w : ℂ) * (∫ t : ℝ, 𝓕 φ (t • w.1))
        ∂(volume : Measure E).toSphere := by
    let I_pos : sphere (0 : E) 1 → ℂ := fun w ↦ ∫ r in Ioi (0 : ℝ), 𝓕 φ (r • w.1)
    let I_neg : sphere (0 : E) 1 → ℂ := fun w ↦ ∫ r in Ioi (0 : ℝ), 𝓕 φ ((-r) • w.1)
    obtain ⟨C', _, hC'⟩ := schwartz_one_add_norm_bound (𝓕 φ) 2
    have hdom_r : IntegrableOn (fun r : ℝ ↦ C' * (1 + |r|) ^ (-(2 : ℝ))) (Ioi (0 : ℝ)) volume := by
      simpa [Real.norm_eq_abs] using
        ((integrable_one_add_norm (E := ℝ) (r := (2 : ℝ))
          (by rw [Module.finrank_self]; norm_num)).const_mul C').integrableOn
    have hIpos_cont : Continuous I_pos :=
      continuous_of_dominated
        (fun _ ↦ ((𝓕 φ).continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable)
        (fun w ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ by
          simpa [norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs] using hC' (r • w.1)) hdom_r
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          (𝓕 φ).continuous.comp (continuous_const.smul continuous_subtype_val))
    have hIneg_cont : Continuous I_neg := by
      have heq : I_neg = fun w ↦ I_pos (-w) := funext fun w ↦ by
        dsimp [I_neg, I_pos]; congr 1; ext r
        change 𝓕 φ ((-r) • w.1) = 𝓕 φ (r • -(w : E)); rw [neg_smul, smul_neg]
      rw [heq]; exact hIpos_cont.comp continuous_neg
    have h1 : Integrable (fun w : sphere (0 : E) 1 ↦ (u w : ℂ) * I_pos w)
        (volume : Measure E).toSphere :=
      ((Complex.continuous_ofReal.comp hu).mul hIpos_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun w : sphere (0 : E) 1 ↦ (u w : ℂ) * I_neg w)
        (volume : Measure E).toSphere :=
      ((Complex.continuous_ofReal.comp hu).mul hIneg_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hline : ∀ w : sphere (0 : E) 1, ∫ t : ℝ, 𝓕 φ (t • w.1) = I_pos w + I_neg w :=
      fun w ↦ integral_univ_eq_add_Ioi_neg (integrable_line_fourier_schwartz φ w)
    simp_rw [hline, mul_add]; rw [integral_add h1 h2, ← hanti]; push_cast; ring
  rw [hhalf]
  change ((1 / 2 : ℝ) : ℂ) * _ = ((1 / 2 : ℝ) : ℂ) * _
  congr 1
  simp_rw [integral_line_fourier_schwartz_eq_hyperplane φ]
  let ψ_rad : sphere (0 : E) 1 → ℝ := fun ξ ↦ ∫ r in Ioi (0 : ℝ), r ^ (n - 2) * φ_r (r • ξ.1)
  have hψ_cont : Continuous ψ_rad := by
    have hfin1 : 1 ≤ n := by omega
    set M := ({(0, 0), (n, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E ℂ) φ
    have hw_int := integrableOn_radialWeightHomog hfin1 (neg_one_mem_Ioo_neg_finrank hdim)
    refine continuous_of_dominated
      (fun _ ↦ ((continuous_pow (n - 2)).mul
        (φ_r.continuous.comp (continuous_id.smul continuous_const))).aestronglyMeasurable)
      (fun ξ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      (hw_int.mul_const M)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
        continuous_const.mul (φ_r.continuous.comp (continuous_const.smul continuous_subtype_val)))
    have hb := radial_schwartz_bound (p := -1) hfin1 (fun _ ↦ 1) φ ξ hr.out
    rw [sphereHomogeneousExt_smul_pos (-1) _ hr.out, sphereHomogeneousExt_coe_sphere] at hb
    have hnorm_eq : r ^ (n - 1) * ‖φ (r • ξ.1) * ((r ^ (-1 : ℝ) * 1 : ℝ) : ℂ)‖ =
        ‖r ^ (n - 2) * φ_r (r • ξ.1)‖ := by
      have hrp : r ^ (n - 1) * r ^ (-1 : ℝ) = r ^ (n - 2) := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.out, hexp_rhs, Real.rpow_natCast]
      rw [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg hr.out.le _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hr.out.le _)]
      have hφn : ‖φ (r • ξ.1)‖ = |φ_r (r • ξ.1)| := by simp [φ, Real.norm_eq_abs]
      rw [hφn, ← hrp]; ring
    rw [← hnorm_eq]
    simpa only [abs_one, mul_one] using hb
  have hpolar_orth : ∀ w : sphere (0 : E) 1,
      (∫ y : (ℝ ∙ (w : E))ᗮ, φ y.1) = (funkTransform ψ_rad w : ℂ) := fun w ↦ by
    have hfin_orth : Module.finrank ℝ (ℝ ∙ (w : E))ᗮ = n - 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (w : E))
      have hw_ne : (w : E) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere w; rw [h0, norm_zero] at this; exact zero_ne_one this
      rw [finrank_span_singleton hw_ne] at h1; omega
    have hpos_orth : 0 < Module.finrank ℝ (ℝ ∙ (w : E))ᗮ := by rw [hfin_orth]; omega
    have : Nontrivial (ℝ ∙ (w : E))ᗮ := Module.nontrivial_of_finrank_pos hpos_orth
    have hint_orth : Integrable (fun y : (ℝ ∙ (w : E))ᗮ ↦ φ_r y.1) volume := by
      obtain ⟨C, hC0, hC⟩ := schwartz_one_add_norm_bound φ n
      have hdom_y : Integrable (fun y : (ℝ ∙ (w : E))ᗮ ↦ C * (1 + ‖y‖) ^ (-(n : ℝ))) volume :=
        (integrable_one_add_norm (by rw [hfin_orth]; exact_mod_cast (by omega : n - 1 < n))
          ).const_mul C
      refine hdom_y.mono (φ_r.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _))]
      simpa [φ, Submodule.norm_coe] using hC y.1
    have hcoe : (∫ y : (ℝ ∙ (w : E))ᗮ, φ y.1) = ((∫ y : (ℝ ∙ (w : E))ᗮ, φ_r y.1 : ℝ) : ℂ) :=
      integral_complex_ofReal
    rw [hcoe, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_orth, hfin_orth,
      show n - 1 - 1 = n - 2 by omega, funkTransform_def]
    rfl
  simp_rw [hpolar_orth]
  have hcast : (fun w : sphere (0 : E) 1 ↦ (u w : ℂ) * (funkTransform ψ_rad w : ℂ)) =
      fun w ↦ ((u w * funkTransform ψ_rad w : ℝ) : ℂ) := funext fun _ ↦ by push_cast; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hcast)),
    integral_complex_ofReal, integral_complex_ofReal,
    integral_funkTransform_mul_eq hdim hu hψ_cont]

/-- Positive dilation covariance of `Convex.homogeneousTemperedDistribution`: for $c > 0$,
evaluating $E_p u$ on $x \mapsto \varphi(c x)$ scales by $c^{-\dim_{\mathbb{R}} E - p}$. -/
theorem homogeneousTemperedDistribution_comp_smul_pos {p : ℝ}
    (hp : p ∈ Ioo (-(Module.finrank ℝ E : ℝ)) 0) {u : sphere (0 : E) 1 → ℝ}
    (hu : Integrable u (volume : Measure E).toSphere) {c : ℝ} (hc : 0 < c) (φ : 𝓢(E, ℂ)) :
    homogeneousTemperedDistribution p hp u hu
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) =
      ((c ^ (-(Module.finrank ℝ E : ℝ) - p) : ℝ) : ℂ) *
        homogeneousTemperedDistribution p hp u hu φ := by
  set n := Module.finrank ℝ E
  rw [homogeneousTemperedDistribution_apply, homogeneousTemperedDistribution_apply]
  have hemb : MeasurableEmbedding (fun x : E ↦ c • x) :=
    (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
  have hnonneg : 0 ≤ (c ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hc.le n)
  let G : E → ℂ := fun y ↦ φ y * (sphereHomogeneousExt p u (c⁻¹ • y) : ℂ)
  have hInt := hemb.integral_map G (μ := (volume : Measure E))
  rw [Measure.map_addHaar_smul volume hc.ne', abs_of_nonneg hnonneg,
    integral_smul_measure, ENNReal.toReal_ofReal hnonneg] at hInt
  have hcongr : (fun x : E ↦ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) φ) x *
        (sphereHomogeneousExt p u x : ℂ)) = fun x ↦ G (c • x) := by
    ext x; dsimp only [G]
    change φ (c • x) * (sphereHomogeneousExt p u x : ℂ) =
      φ (c • x) * (sphereHomogeneousExt p u (c⁻¹ • (c • x)) : ℂ)
    rw [inv_smul_smul₀ hc.ne']
  rw [hcongr, ← hInt, Complex.real_smul]
  have hG_eq : (fun y : E ↦ G y) =
      fun y ↦ ((c ^ (-p) : ℝ) : ℂ) * (φ y * (sphereHomogeneousExt p u y : ℂ)) := by
    ext y; dsimp only [G]
    rw [sphereHomogeneousExt_smul_pos p u (inv_pos.mpr hc) y, Real.inv_rpow hc.le,
      ← Real.rpow_neg hc.le]; push_cast; ring
  rw [hG_eq, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_natCast c n, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]; ring_nf

/-- Distributional spherical Radon--Fourier identity under Koldobsky's angular Fourier transform:
for $\dim_{\mathbb{R}} E \ge 2$ and an even continuous function $u : S(E) \to \mathbb{R}$,
$\widehat{E_{1-n} u} = \pi\,E_{-1}(F u)$ in $\mathcal{S}'(E, \mathbb{C})$. -/
theorem angularFourier_sphereHomogeneousExt_one_sub_finrank (hdim : 2 ≤ Module.finrank ℝ E)
    {u : sphere (0 : E) 1 → ℝ} (hu : Continuous u) (heven : ∀ v, u (-v) = u v) :
    TemperedDistribution.angularFourier
      (homogeneousTemperedDistribution (1 - (Module.finrank ℝ E : ℝ))
        (one_sub_finrank_mem_Ioo hdim) u (integrable_toSphere_of_continuous hu)) =
      (Real.pi : ℂ) • homogeneousTemperedDistribution (-1)
        (neg_one_mem_Ioo_neg_finrank hdim) (funkTransform u)
        (integrable_toSphere_of_continuous (continuous_funkTransform_of_continuous hu)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  ext φ
  set n := Module.finrank ℝ E
  set T₂ := homogeneousTemperedDistribution (-1)
    (neg_one_mem_Ioo_neg_finrank hdim) (funkTransform u)
    (integrable_toSphere_of_continuous (continuous_funkTransform_of_continuous hu))
  rw [TemperedDistribution.angularFourier_apply,
    TemperedDistribution.angularFourierSchwartz_eq_smul_fourier_comp, map_smul,
    ← TemperedDistribution.fourier_apply,
    fourier_sphereHomogeneousExt_one_sub_finrank hdim hu heven,
    smul_apply, smul_apply,
    homogeneousTemperedDistribution_comp_smul_pos (neg_one_mem_Ioo_neg_finrank hdim)
      (integrable_toSphere_of_continuous (continuous_funkTransform_of_continuous hu)) h2pi]
  change (((2 * Real.pi) ^ n : ℝ) : ℂ) *
      (((1 / 2 : ℝ) : ℂ) * ((((2 * Real.pi) ^ (-(n : ℝ) - -1) : ℝ) : ℂ) * T₂ φ)) =
    (Real.pi : ℂ) * T₂ φ
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_natCast (2 * Real.pi) n, ← mul_rotate, ← Real.rpow_add h2pi,
    show (-(n : ℝ) - -1) + (n : ℝ) = 1 by ring, Real.rpow_one]; ring

end FunkSelfAdjointAndRadonFourier

end Convex
