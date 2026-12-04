module

public import PaperLib.Analysis.Complex.PlanarAxisSquare
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.Isoperimetric
import TauCeti.Analysis.ConstantSpeed
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.JordanCurve.Basic

/-!
# Area Formula, Square Isoperimetric Bound, and Luzin (N) for Quasiconformal Homeomorphisms

This module establishes the geometric and measure-theoretic area estimates for analytic
$K$-quasiconformal homeomorphisms `f : ℂ → ℂ` on open planar domains `Ω ⊆ ℂ`:

1. Pointwise real-determinant and dilatation bounds:
   `(fderiv ℝ f z).det = complexJacobian f z` and `‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z`
   a.e. on `Ω`, together with local integrability of `‖fderiv ℝ f‖` and `complexJacobian f`.
2. Topology of axis-parallel squares and their images under quasiconformal homeomorphisms:
   invariance of domain, Jordan-curve frontier identification, and Borel measurability of images.
3. Fubini helpers on closed planar rectangles and elementary $L^2$ Cauchy–Schwarz on finite sets.
4. One-sided change-of-variables inequality
   `∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) * φ (f z) ≤ ∫⁻ w in f '' E, φ w`.
5. Square isoperimetric area bound via `IsACLOn` and the planar Jordan isoperimetric inequality:
   `ENNReal.ofReal (s₂ - s₁) * (ENNReal.ofReal (4 * π) * volume (f '' Q(z₀, s₁))) ^ (1 / 2 : ℝ) ≤
   8 * ∫⁻ z in Q(z₀, s₂), ‖fderiv ℝ f z‖ₑ`.
6. Luzin's `(N)` property (`volume E = 0 → volume (f '' E) = 0`) via a finite uniform grid covering
   and the exact area formula `∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) = volume (f '' E)`.

## Main declarations

- `Complex.det_fderiv_eq_complexJacobian`, `Complex.norm_fderiv_sq_le_mul_complexJacobian`,
  `Complex.complexJacobian_le_norm_fderiv_sq`: pointwise differential and dilatation inequalities.
- `Complex.sq_setIntegral_le_volume_real_mul_setIntegral_sq`: elementary $L^2$ Cauchy–Schwarz on
  sets of finite measure.
- `Complex.IsQuasiconformalHomeomorphOn.lintegral_complexJacobian_mul_le`: one-sided change of
  variables for arbitrary `φ : ℂ → ℝ≥0∞`.
- `Complex.IsQuasiconformalHomeomorphOn.isoperimetric_axisSquare_lintegral`,
  `Complex.IsQuasiconformalHomeomorphOn.isoperimetric_axisSquare_real`: concentric square
  isoperimetric area bounds.
- `Complex.IsQuasiconformalHomeomorphOn.volume_image_eq_zero`,
  `Complex.IsQuasiconformalHomeomorphOn.lintegral_complexJacobian_eq_volume_image`,
  `Complex.IsQuasiconformalHomeomorphOn.integral_complexJacobian_eq_volume_real_image`:
  Luzin `(N)` property and exact area formula.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate ENNReal NNReal Topology MeasureTheory

namespace Complex

open PaperLib.Complex

/-! ### 1. Pointwise Real Determinant, Dilatation Bounds, and Local Integrability -/

section PointwiseLinearAlgebra

/-- The real Jacobian determinant `(fderiv ℝ f z).det` equals `complexJacobian f z`. -/
theorem det_fderiv_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  change (fderiv ℝ f z).toLinearMap.det = complexJacobian f z
  rw [LinearMap.det_complex]
  simp only [ContinuousLinearMap.coe_coe]
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z 1,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z I,
    complexJacobian_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [map_one, mul_one, conj_I, mul_neg, add_re, add_im, mul_re, mul_im, neg_re, neg_im,
    I_re, I_im, mul_zero]
  ring

/-- The operator norm of `fderiv ℝ f z` is bounded by `‖∂_z f(z)‖ + ‖∂_{\bar z} f(z)‖`. -/
theorem norm_fderiv_le_add_planarWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  calc
    ‖planarWirtingerDeriv f z * v + planarWirtingerDerivBar f z * conj v‖
      ≤ ‖planarWirtingerDeriv f z * v‖ + ‖planarWirtingerDerivBar f z * conj v‖ :=
        norm_add_le _ _
    _ = ‖planarWirtingerDeriv f z‖ * ‖v‖ + ‖planarWirtingerDerivBar f z‖ * ‖v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ = (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) * ‖v‖ := by ring

/-- Pointwise dilatation bound: if `1 ≤ K` and
`‖∂_{\bar z} f(z)‖ ≤ beltramiEccentricity K * ‖∂_z f(z)‖`, then
`‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z`. -/
theorem norm_fderiv_sq_le_mul_complexJacobian {K : ℝ} (hK : 1 ≤ K) {f : ℂ → ℂ} {z : ℂ}
    (hμ : ‖planarWirtingerDerivBar f z‖ ≤
      beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z := by
  set A : ℝ := ‖planarWirtingerDeriv f z‖
  set B : ℝ := ‖planarWirtingerDerivBar f z‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hK1 : 0 < K + 1 := by linarith
  have hAB : (K + 1) * B ≤ (K - 1) * A := by
    rw [beltramiEccentricity_def, div_mul_eq_mul_div, le_div_iff₀ hK1] at hμ
    linarith
  have hlin : A + B ≤ K * (A - B) := by linarith
  have hsq : (A + B) ^ 2 ≤ K * (A ^ 2 - B ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlin (add_nonneg hA hB)
    nlinarith
  have hDf : ‖fderiv ℝ f z‖ ≤ A + B := norm_fderiv_le_add_planarWirtingerDeriv f z
  have hDf_sq : ‖fderiv ℝ f z‖ ^ 2 ≤ (A + B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hDf 2
  exact hDf_sq.trans (by simpa only [complexJacobian_apply, A, B] using hsq)

/-- Pointwise bound `complexJacobian f z ≤ ‖fderiv ℝ f z‖ ^ 2`. -/
theorem complexJacobian_le_norm_fderiv_sq (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian f z ≤ ‖fderiv ℝ f z‖ ^ 2 := by
  have h1 : ‖planarWirtingerDeriv f z‖ ≤ ‖fderiv ℝ f z‖ := by
    rw [planarWirtingerDeriv_eq_fderiv, norm_mul, norm_inv, Complex.norm_ofNat]
    have htri : ‖fderiv ℝ f z 1 - I * fderiv ℝ f z I‖ ≤ 2 * ‖fderiv ℝ f z‖ := by
      calc
        ‖fderiv ℝ f z 1 - I * fderiv ℝ f z I‖
          ≤ ‖fderiv ℝ f z 1‖ + ‖I * fderiv ℝ f z I‖ := norm_sub_le _ _
        _ = ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ‖fderiv ℝ f z‖ * ‖(1 : ℂ)‖ + ‖fderiv ℝ f z‖ * ‖(I : ℂ)‖ :=
            add_le_add ((fderiv ℝ f z).le_opNorm 1) ((fderiv ℝ f z).le_opNorm I)
        _ = 2 * ‖fderiv ℝ f z‖ := by rw [norm_one, Complex.norm_I]; ring
    linarith
  have h2 : ‖planarWirtingerDeriv f z‖ ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [complexJacobian_apply]
  linarith [sq_nonneg ‖planarWirtingerDerivBar f z‖]

/-- Almost everywhere on `Ω`, a `K`-quasiconformal homeomorphism satisfies
`‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z`. -/
theorem IsQuasiconformalHomeomorphOn.ae_norm_fderiv_sq_le_mul_complexJacobian
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z := by
  filter_upwards [hf.ae_norm_planarWirtingerDerivBar_le] with z hz
  exact norm_fderiv_sq_le_mul_complexJacobian hf.one_le hz

/-- Almost everywhere on `Ω`, a `K`-quasiconformal homeomorphism satisfies
`‖fderiv ℝ f z‖ ≤ √K * √(complexJacobian f z)`. -/
theorem IsQuasiconformalHomeomorphOn.ae_norm_fderiv_le_sqrt_mul_sqrt_complexJacobian
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    ∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖fderiv ℝ f z‖ ≤ Real.sqrt K * Real.sqrt (complexJacobian f z) := by
  filter_upwards [hf.ae_norm_fderiv_sq_le_mul_complexJacobian] with z hz
  have hK0 : 0 ≤ K := zero_le_one.trans hf.one_le
  rw [← Real.sqrt_mul hK0]
  calc
    ‖fderiv ℝ f z‖ = Real.sqrt (‖fderiv ℝ f z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (K * complexJacobian f z) := Real.sqrt_le_sqrt hz

/-- On any compact subset `S ⊆ Ω`, `‖fderiv ℝ f ·‖ ^ 2` is integrable. -/
theorem IsQuasiconformalHomeomorphOn.integrableOn_norm_fderiv_sq_of_isCompact
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' S : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) S volume :=
  hf.locallyIntegrableOn.integrableOn_compact_subset hSΩ hS

/-- On any compact subset `S ⊆ Ω`, `‖fderiv ℝ f ·‖` is integrable. -/
theorem IsQuasiconformalHomeomorphOn.integrableOn_norm_fderiv_of_isCompact
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' S : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖) S volume := by
  have hsq := hf.integrableOn_norm_fderiv_sq_of_isCompact hS hSΩ
  have h1 : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) S volume :=
    integrableOn_const hS.measure_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ f z‖) (volume.restrict S) :=
    (measurable_fderiv ℝ f).norm.aestronglyMeasurable
  refine (hsq.add h1).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z‖ ^ 2 + 1
  nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - 1)]

/-- On any compact subset `S ⊆ Ω`, `complexJacobian f` is integrable. -/
theorem IsQuasiconformalHomeomorphOn.integrableOn_complexJacobian_of_isCompact
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' S : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    IntegrableOn (complexJacobian f) S volume := by
  have hsq := hf.integrableOn_norm_fderiv_sq_of_isCompact hS hSΩ
  have hpos : ∀ᵐ z : ℂ ∂volume.restrict S, 0 < complexJacobian f z :=
    ae_restrict_of_ae_restrict_of_subset hSΩ hf.ae_complexJacobian_pos
  refine hsq.mono' (measurable_complexJacobian f).aestronglyMeasurable ?_
  filter_upwards [hpos] with z hz
  rw [Real.norm_of_nonneg hz.le]
  exact complexJacobian_le_norm_fderiv_sq f z

/-- Elementary Cauchy–Schwarz inequality on a finite-measure set `S`:
`(∫ z in S, g z) ^ 2 ≤ volume.real S * ∫ z in S, g z ^ 2`. -/
theorem sq_setIntegral_le_volume_real_mul_setIntegral_sq {S : Set ℂ} (hS : volume S ≠ ∞)
    {g : ℂ → ℝ} (hg : IntegrableOn g S volume) (hg2 : IntegrableOn (fun z ↦ g z ^ 2) S volume) :
    (∫ z in S, g z) ^ 2 ≤ volume.real S * ∫ z in S, g z ^ 2 := by
  by_cases hv : volume.real S = 0
  · have hzero : volume S = 0 := by
      rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hS] at hv
    simp [hv, Measure.restrict_eq_zero.mpr hzero]
  have hv_pos : 0 < volume.real S := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
  set c : ℝ := (∫ z in S, g z) / volume.real S
  have h1 : IntegrableOn (fun _ : ℂ ↦ c ^ 2) S volume := integrableOn_const hS
  have h2 : IntegrableOn (fun z : ℂ ↦ 2 * c * g z) S volume := hg.const_mul (2 * c)
  have hnn : 0 ≤ ∫ z in S, (g z ^ 2 - 2 * c * g z + c ^ 2) :=
    integral_nonneg fun z ↦ show (0 : ℝ) ≤ g z ^ 2 - 2 * c * g z + c ^ 2 by
      nlinarith [sq_nonneg (g z - c)]
  have hsub : IntegrableOn (fun z : ℂ ↦ g z ^ 2 - 2 * c * g z) S volume := hg2.sub h2
  rw [integral_add hsub h1, integral_sub hg2 h2, integral_const_mul, setIntegral_const,
    smul_eq_mul] at hnn
  have hmul : volume.real S * (∫ z in S, g z ^ 2) - (∫ z in S, g z) ^ 2 ≥ 0 := by
    have hcalc : volume.real S * ((∫ z in S, g z ^ 2) - 2 * c * (∫ z in S, g z) +
        volume.real S * c ^ 2) =
        volume.real S * (∫ z in S, g z ^ 2) - (∫ z in S, g z) ^ 2 := by
      simp only [c]
      field_simp [hv_pos.ne']
      ring
    rw [← hcalc]
    exact mul_nonneg hv_pos.le hnn
  linarith

end PointwiseLinearAlgebra

/-! ### 2. Topology of Quasiconformal Homeomorphisms and Axis-Parallel Squares -/

section SquareTopology

/-- Continuity of an analytic `K`-quasiconformal homeomorphism on its domain `Ω`. -/
theorem IsQuasiconformalHomeomorphOn.continuousOn {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') : ContinuousOn f Ω :=
  hf.isKQuasiregularOn.2.1

/-- Injectivity of an analytic `K`-quasiconformal homeomorphism on its domain `Ω`. -/
theorem IsQuasiconformalHomeomorphOn.injOn {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') : InjOn f Ω := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  intro z hz w hw hzw
  have heq : e ⟨z, hz⟩ = e ⟨w, hw⟩ := Subtype.ext (by rw [he, he, hzw])
  exact congrArg Subtype.val (e.injective heq)

/-- Exact image identity `f '' Ω = Ω'` for an analytic `K`-quasiconformal homeomorphism. -/
theorem IsQuasiconformalHomeomorphOn.image_eq {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') : f '' Ω = Ω' := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← he ⟨z, hz⟩]
    exact (e ⟨z, hz⟩).2
  · intro hw
    refine ⟨(e.symm ⟨w, hw⟩ : ℂ), (e.symm ⟨w, hw⟩).2, ?_⟩
    rw [← he (e.symm ⟨w, hw⟩), e.apply_symm_apply]

/-- Invariance of domain: `f '' U` is open for every open `U ⊆ Ω`. -/
theorem IsQuasiconformalHomeomorphOn.isOpen_image {K : ℝ} {f : ℂ → ℂ} {Ω Ω' U : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsOpen (f '' U) :=
  hU.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
    (hf.continuousOn.mono hUΩ) (hf.injOn.mono hUΩ) rfl

/-- Borel measurability of images: `f '' E` is measurable for every measurable `E ⊆ Ω`. -/
theorem IsQuasiconformalHomeomorphOn.measurableSet_image {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') (hΩ : IsOpen Ω)
    (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) :
    MeasurableSet (f '' E) := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  have hΩ' : IsOpen Ω' := by
    rw [← hf.image_eq]
    exact hf.isOpen_image hΩ subset_rfl
  let A : Set Ω := ((↑) : Ω → ℂ) ⁻¹' E
  have hA : MeasurableSet A := measurable_subtype_coe hE
  have heA : MeasurableSet (e '' A) := e.toMeasurableEquiv.measurableSet_image.mpr hA
  have hval : MeasurableSet (((↑) : Ω' → ℂ) '' (e '' A)) :=
    (MeasurableEmbedding.subtype_coe hΩ'.measurableSet).measurableSet_image.mpr heA
  have himg : ((↑) : Ω' → ℂ) '' (e '' A) = f '' E := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.1, hz, (he z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e ⟨z, hEΩ hz⟩, ⟨⟨z, hEΩ hz⟩, hz, rfl⟩, he ⟨z, hEΩ hz⟩⟩
  rwa [← himg]

/-- Explicit `closedComplexRect` identity for `axisSquare z₀ s`. -/
theorem axisSquare_eq_closedComplexRect (z₀ : ℂ) (s : ℝ) :
    axisSquare z₀ s =
      closedComplexRect (z₀.re - s / 2) (z₀.re + s / 2) (z₀.im - s / 2) (z₀.im + s / 2) := by
  ext z
  simp only [mem_axisSquare_iff, mem_closedComplexRect_iff, mem_Icc, sub_re, sub_im, abs_le]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Interior of `axisSquare z₀ s`. -/
theorem interior_axisSquare_eq (z₀ : ℂ) (s : ℝ) :
    interior (axisSquare z₀ s) =
      Ioo (z₀.re - s / 2) (z₀.re + s / 2) ×ℂ Ioo (z₀.im - s / 2) (z₀.im + s / 2) := by
  have hsq : axisSquare z₀ s =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Icc (z₀.re - s / 2) (z₀.re + s / 2) ×ˢ Icc (z₀.im - s / 2) (z₀.im + s / 2)) := by
    rw [axisSquare_eq_closedComplexRect]
    ext z
    rfl
  rw [hsq, ← Complex.equivRealProdCLM.toHomeomorph.preimage_interior, interior_prod_eq,
    interior_Icc, interior_Icc]
  ext z
  rfl

/-- Strict concentric inclusion `axisSquare z₀ s₁ ⊆ interior (axisSquare z₀ s₂)` for `s₁ < s₂`. -/
theorem axisSquare_subset_interior_axisSquare {z₀ : ℂ} {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    axisSquare z₀ s₁ ⊆ interior (axisSquare z₀ s₂) := by
  intro z hz
  rw [interior_axisSquare_eq, mem_reProdIm, mem_Ioo, mem_Ioo]
  rw [mem_axisSquare_iff, sub_re, sub_im, abs_le, abs_le] at hz
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `axisSquare z₀ s` is convex over `ℝ`. -/
theorem convex_axisSquare (z₀ : ℂ) (s : ℝ) : Convex ℝ (axisSquare z₀ s) := by
  have hsq : axisSquare z₀ s =
      Complex.equivRealProdCLM ⁻¹'
        (Icc (z₀.re - s / 2) (z₀.re + s / 2) ×ˢ Icc (z₀.im - s / 2) (z₀.im + s / 2)) := by
    rw [axisSquare_eq_closedComplexRect]
    ext z
    rfl
  rw [hsq]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage
    Complex.equivRealProdCLM.toLinearMap

/-- For `0 < s`, `closure (interior (axisSquare z₀ s)) = axisSquare z₀ s`. -/
theorem closure_interior_axisSquare {z₀ : ℂ} {s : ℝ} (hs : 0 < s) :
    closure (interior (axisSquare z₀ s)) = axisSquare z₀ s := by
  have h1 : z₀.re - s / 2 < z₀.re + s / 2 := by linarith
  have h2 : z₀.im - s / 2 < z₀.im + s / 2 := by linarith
  have hpre : interior (axisSquare z₀ s) =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Ioo (z₀.re - s / 2) (z₀.re + s / 2) ×ˢ Ioo (z₀.im - s / 2) (z₀.im + s / 2)) := by
    rw [interior_axisSquare_eq]
    ext z
    rfl
  rw [hpre, ← Complex.equivRealProdCLM.toHomeomorph.preimage_closure, closure_prod_eq,
    closure_Ioo h1.ne, closure_Ioo h2.ne, axisSquare_eq_closedComplexRect]
  ext z
  rfl

/-- Frontier of `f '' interior (axisSquare z₀ s)` equals `f '' frontier (axisSquare z₀ s)`. -/
theorem IsQuasiconformalHomeomorphOn.frontier_image_interior_axisSquare
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ : ℂ} {s : ℝ} (hs : 0 < s) (hQ : axisSquare z₀ s ⊆ Ω) :
    frontier (f '' interior (axisSquare z₀ s)) = f '' frontier (axisSquare z₀ s) := by
  let Q := axisSquare z₀ s
  have hopen : IsOpen (f '' interior Q) :=
    hf.isOpen_image isOpen_interior (interior_subset.trans hQ)
  have hcl : closure (f '' interior Q) = f '' Q := by
    apply Subset.antisymm
    · have hclosed : IsClosed (f '' Q) :=
        ((isCompact_axisSquare z₀ s).image_of_continuousOn (hf.continuousOn.mono hQ)).isClosed
      exact closure_minimal (image_mono interior_subset) hclosed
    · rintro _ ⟨z, hzQ, rfl⟩
      have hcont : ContinuousWithinAt f Q z := hf.continuousOn.mono hQ z hzQ
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨U, hUopen, hzU, hUsub⟩ := mem_nhdsWithin.mp (hcont hV)
      have hzcl : z ∈ closure (interior Q) := by rwa [closure_interior_axisSquare hs]
      obtain ⟨y, hyU, hyint⟩ := mem_closure_iff_nhds.mp hzcl U (hUopen.mem_nhds hzU)
      exact ⟨f y, hUsub ⟨hyU, interior_subset hyint⟩, ⟨y, hyint, rfl⟩⟩
  rw [frontier, hopen.interior_eq, hcl]
  have hfr : frontier Q = Q \ interior Q := by
    rw [frontier, (isClosed_axisSquare z₀ s).closure_eq]
  rw [hfr]
  ext w
  constructor
  · rintro ⟨⟨z, hzQ, rfl⟩, hnot⟩
    exact ⟨z, ⟨hzQ, fun hi ↦ hnot ⟨z, hi, rfl⟩⟩, rfl⟩
  · rintro ⟨z, ⟨hzQ, hznot⟩, rfl⟩
    refine ⟨⟨z, hzQ, rfl⟩, ?_⟩
    rintro ⟨y, hyint, hyz⟩
    exact hznot ((hf.injOn (hQ (interior_subset hyint)) (hQ hzQ) hyz) ▸ hyint)

private lemma image_interior_axisSquare_eq_filledHull_sdiff
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ : ℂ} {s : ℝ} (hs : 0 < s) (hQ : axisSquare z₀ s ⊆ Ω) :
    f '' interior (axisSquare z₀ s) =
      TauCeti.filledHull (f '' frontier (axisSquare z₀ s)) \
        (f '' frontier (axisSquare z₀ s)) := by
  let Q := axisSquare z₀ s
  have hne : (interior Q).Nonempty := ⟨z₀, by
    rw [interior_axisSquare_eq, mem_reProdIm, mem_Ioo, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hJ : TauCeti.IsJordanCurve (frontier Q) :=
    TauCeti.isJordanCurve_frontier_of_convex (convex_axisSquare z₀ s) hne
      (isCompact_axisSquare z₀ s).isBounded
  have hfr_sub : frontier Q ⊆ Q := by
    rw [frontier, (isClosed_axisSquare z₀ s).closure_eq]
    exact sdiff_subset
  have hJf : TauCeti.IsJordanCurve (f '' frontier Q) :=
    hJ.image (hf.continuousOn.mono (hfr_sub.trans hQ)) (hf.injOn.mono (hfr_sub.trans hQ))
  have hfr_eq := hf.frontier_image_interior_axisSquare hs hQ
  have hopen : IsOpen (f '' interior Q) :=
    hf.isOpen_image isOpen_interior (interior_subset.trans hQ)
  have hbdd : Bornology.IsBounded (f '' interior Q) :=
    ((isCompact_axisSquare z₀ s).image_of_continuousOn
      (hf.continuousOn.mono hQ)).isBounded.subset (image_mono interior_subset)
  rw [← hfr_eq] at hJf ⊢
  exact hJf.eq_filledHull_sdiff_of_isOpen_of_isBounded hopen hbdd

/-- The frontier of `axisSquare z₀ s` is contained in the union of its 4 closed edges. -/
theorem frontier_axisSquare_subset_edges (z₀ : ℂ) (s : ℝ) :
    frontier (axisSquare z₀ s) ⊆
      ((fun x : ℝ ↦ (x : ℂ) + ((z₀.im - s / 2 : ℝ) : ℂ) * I) ''
          Icc (z₀.re - s / 2) (z₀.re + s / 2)) ∪
      ((fun x : ℝ ↦ (x : ℂ) + ((z₀.im + s / 2 : ℝ) : ℂ) * I) ''
          Icc (z₀.re - s / 2) (z₀.re + s / 2)) ∪
      ((fun y : ℝ ↦ ((z₀.re - s / 2 : ℝ) : ℂ) + (y : ℂ) * I) ''
          Icc (z₀.im - s / 2) (z₀.im + s / 2)) ∪
      ((fun y : ℝ ↦ ((z₀.re + s / 2 : ℝ) : ℂ) + (y : ℂ) * I) ''
          Icc (z₀.im - s / 2) (z₀.im + s / 2)) := by
  intro z hz
  rw [frontier, (isClosed_axisSquare z₀ s).closure_eq, interior_axisSquare_eq, Set.mem_sdiff,
    axisSquare_eq_closedComplexRect, mem_closedComplexRect_iff, mem_reProdIm, mem_Icc, mem_Icc,
    mem_Ioo, mem_Ioo] at hz
  obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩ := hz
  by_cases hyb : z.im = z₀.im - s / 2
  · left; left; left
    refine ⟨z.re, ⟨hx1, hx2⟩, ?_⟩
    dsimp only; rw [← hyb, re_add_im]
  · by_cases hyt : z.im = z₀.im + s / 2
    · left; left; right
      refine ⟨z.re, ⟨hx1, hx2⟩, ?_⟩
      dsimp only; rw [← hyt, re_add_im]
    · by_cases hxl : z.re = z₀.re - s / 2
      · left; right
        refine ⟨z.im, ⟨hy1, hy2⟩, ?_⟩
        dsimp only; rw [← hxl, re_add_im]
      · right
        have hxr : z.re = z₀.re + s / 2 := by
          by_contra hne
          exact hnot ⟨⟨lt_of_le_of_ne hx1 (Ne.symm hxl), lt_of_le_of_ne hx2 hne⟩,
            ⟨lt_of_le_of_ne hy1 (Ne.symm hyb), lt_of_le_of_ne hy2 hyt⟩⟩
        refine ⟨z.im, ⟨hy1, hy2⟩, ?_⟩
        dsimp only; rw [← hxr, re_add_im]

end SquareTopology

/-! ### 3. Fubini Helpers on Closed Planar Rectangles -/

section RectFubini

private lemma measurableEquivRealProd_symm_eq_add_mul_I (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
  apply Complex.ext <;> simp

private lemma preimage_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    Complex.measurableEquivRealProd.symm ⁻¹' closedComplexRect a₁ b₁ a₂ b₂ =
      Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
  ext ⟨x, y⟩
  simp only [mem_preimage, measurableEquivRealProd_symm_apply, mem_closedComplexRect_iff,
    mem_prod, mem_Icc]

private lemma measurePreserving_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict (closedComplexRect a₁ b₁ a₂ b₂)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← preimage_closedComplexRect]
  exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding _

/-- Tonelli's theorem on `closedComplexRect a₁ b₁ a₂ b₂`, integrating `x` inside `y`. -/
theorem lintegral_closedComplexRect_eq_yx (a₁ b₁ a₂ b₂ : ℝ) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z in closedComplexRect a₁ b₁ a₂ b₂, g z =
      ∫⁻ y in Icc a₂ b₂, ∫⁻ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) := by
  have hmp := measurePreserving_closedComplexRect a₁ b₁ a₂ b₂
  rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding g,
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p))
      (hg.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  simp_rw [measurableEquivRealProd_symm_eq_add_mul_I]

/-- Tonelli's theorem on `closedComplexRect a₁ b₁ a₂ b₂`, integrating `y` inside `x`. -/
theorem lintegral_closedComplexRect_eq_xy (a₁ b₁ a₂ b₂ : ℝ) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z in closedComplexRect a₁ b₁ a₂ b₂, g z =
      ∫⁻ x in Icc a₁ b₁, ∫⁻ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) := by
  have hmp := measurePreserving_closedComplexRect a₁ b₁ a₂ b₂
  rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding g,
    lintegral_prod (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p))
      (hg.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  simp_rw [measurableEquivRealProd_symm_eq_add_mul_I]

/-- Fubini's theorem for a.e. properties on `closedComplexRect a₁ b₁ a₂ b₂` (horizontal slices). -/
theorem ae_ae_horizontal_of_ae_closedComplexRect {a₁ b₁ a₂ b₂ : ℝ} {P : ℂ → Prop}
    (hP : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂), P z) :
    ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁), P ((x : ℂ) + (y : ℂ) * I) := by
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)),
      P ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    filter_upwards [(measurePreserving_closedComplexRect a₁ b₁ a₂ b₂).quasiMeasurePreserving.ae hP]
      with p hp
    rwa [measurableEquivRealProd_symm_eq_add_mul_I] at hp
  have hswap : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Icc a₂ b₂)).prod (volume.restrict (Icc a₁ b₁)),
      P ((q.2 : ℂ) + (q.1 : ℂ) * I) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
  exact Measure.ae_ae_of_ae_prod hswap

/-- Fubini's theorem for a.e. properties on `closedComplexRect a₁ b₁ a₂ b₂` (vertical slices). -/
theorem ae_ae_vertical_of_ae_closedComplexRect {a₁ b₁ a₂ b₂ : ℝ} {P : ℂ → Prop}
    (hP : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂), P z) :
    ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), P ((x : ℂ) + (y : ℂ) * I) := by
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)),
      P ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    filter_upwards [(measurePreserving_closedComplexRect a₁ b₁ a₂ b₂).quasiMeasurePreserving.ae hP]
      with p hp
    rwa [measurableEquivRealProd_symm_eq_add_mul_I] at hp
  exact Measure.ae_ae_of_ae_prod hprod

/-- Bochner Fubini on `closedComplexRect a₁ b₁ a₂ b₂`, integrating `x` inside `y`. -/
theorem setIntegral_closedComplexRect_eq_yx (a₁ b₁ a₂ b₂ : ℝ) {g : ℂ → ℝ}
    (hg : IntegrableOn g (closedComplexRect a₁ b₁ a₂ b₂) volume) :
    ∫ z in closedComplexRect a₁ b₁ a₂ b₂, g z =
      ∫ y in Icc a₂ b₂, ∫ x in Icc a₁ b₁, g ((x : ℂ) + (y : ℂ) * I) := by
  have hmp := measurePreserving_closedComplexRect a₁ b₁ a₂ b₂
  have hint := (hmp.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hg
  rw [← hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding g,
    integral_prod_symm (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p)) hint]
  simp_rw [measurableEquivRealProd_symm_eq_add_mul_I]

/-- Bochner Fubini on `closedComplexRect a₁ b₁ a₂ b₂`, integrating `y` inside `x`. -/
theorem setIntegral_closedComplexRect_eq_xy (a₁ b₁ a₂ b₂ : ℝ) {g : ℂ → ℝ}
    (hg : IntegrableOn g (closedComplexRect a₁ b₁ a₂ b₂) volume) :
    ∫ z in closedComplexRect a₁ b₁ a₂ b₂, g z =
      ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, g ((x : ℂ) + (y : ℂ) * I) := by
  have hmp := measurePreserving_closedComplexRect a₁ b₁ a₂ b₂
  have hint := (hmp.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hg
  rw [← hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding g,
    integral_prod (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p)) hint]
  simp_rw [measurableEquivRealProd_symm_eq_add_mul_I]

end RectFubini

/-! ### 4. One-Sided Change of Variables Inequality -/

section OneSidedCoV

private lemma sdiff_ae_eq_of_null {E N : Set ℂ} (hN : volume N = 0) :
    (E \ N : Set ℂ) =ᵐ[volume] E := by
  apply ae_eq_set.mpr
  refine ⟨?_, ?_⟩
  · have hemp : (E \ N) \ E = ∅ := by ext z; simp
    simp [hemp]
  · refine measure_mono_null (fun z hz ↦ ?_) hN
    by_contra hnot
    exact hz.2 ⟨hz.1, hnot⟩

/-- One-sided change-of-variables inequality for any measurable `E ⊆ Ω` and any `φ : ℂ → ℝ≥0∞`:
`∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) * φ (f z) ≤ ∫⁻ w in f '' E, φ w`. -/
theorem IsQuasiconformalHomeomorphOn.lintegral_complexJacobian_mul_le
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) (φ : ℂ → ℝ≥0∞) :
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) * φ (f z) ≤
      ∫⁻ w in f '' E, φ w := by
  have hgood : ∀ᵐ z : ℂ ∂volume.restrict E,
      DifferentiableAt ℝ f z ∧ 0 < complexJacobian f z :=
    ae_restrict_of_ae_restrict_of_subset hEΩ (hf.ae_differentiableAt.and hf.ae_complexJacobian_pos)
  rw [ae_restrict_iff' hE] at hgood
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let E' : Set ℂ := E \ N
  have hE'meas : MeasurableSet E' := hE.diff hNmeas
  have hE'sub : E' ⊆ E := sdiff_subset
  have hf' : ∀ z ∈ E', HasFDerivWithinAt f (fderiv ℝ f z) E' z := fun z hz ↦ by
    have hdiff : DifferentiableAt ℝ f z := by
      by_contra hnd
      exact hz.2 (hNsub fun h ↦ hnd (h hz.1).1)
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE'meas hf'
    (hf.injOn.mono (hE'sub.trans hEΩ)) φ
  have hdet_eq : ∀ z ∈ E',
      ENNReal.ofReal |(fderiv ℝ f z).det| * φ (f z) =
        ENNReal.ofReal (complexJacobian f z) * φ (f z) := fun z hz ↦ by
    have hpos : 0 < complexJacobian f z := by
      by_contra hnp
      exact hz.2 (hNsub fun h ↦ hnp (h hz.1).2)
    rw [det_fderiv_eq_complexJacobian, abs_of_pos hpos]
  calc
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) * φ (f z)
      = ∫⁻ z in E', ENNReal.ofReal (complexJacobian f z) * φ (f z) :=
        setLIntegral_congr (sdiff_ae_eq_of_null hNzero).symm
    _ = ∫⁻ z in E', ENNReal.ofReal |(fderiv ℝ f z).det| * φ (f z) :=
        (setLIntegral_congr_fun hE'meas hdet_eq).symm
    _ = ∫⁻ w in f '' E', φ w := hcov.symm
    _ ≤ ∫⁻ w in f '' E, φ w := lintegral_mono_set (image_mono hE'sub)

/-- One-sided area inequality for any measurable `E ⊆ Ω`:
`∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) ≤ volume (f '' E)`. -/
theorem IsQuasiconformalHomeomorphOn.lintegral_complexJacobian_le_volume_image
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) :
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) ≤ volume (f '' E) := by
  simpa using hf.lintegral_complexJacobian_mul_le hE hEΩ (fun _ ↦ 1)

end OneSidedCoV

/-! ### 5. Concentric Square Isoperimetric Area Bound -/

section SquareIsoperimetric

private lemma lintegral_comp_affine_Ioo {a b c r : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ≥0∞) :
    ENNReal.ofReal |r| * ∫⁻ s in Ioo a b, g (c + r * s) =
      ∫⁻ y in (fun s : ℝ ↦ c + r * s) '' Ioo a b, g y := by
  let φ : ℝ → ℝ := fun s ↦ c + r * s
  have hderiv : ∀ s ∈ Ioo a b,
      HasFDerivWithinAt φ (r • ContinuousLinearMap.id ℝ ℝ) (Ioo a b) s := fun s _ ↦ by
    have hd : HasDerivAt φ r s := by
      simpa only [φ, mul_one, id_eq] using ((hasDerivAt_id s).const_mul r).const_add c
    have hf := hd.hasFDerivAt
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ r = r • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [mul_comm]
    rw [hclm] at hf
    exact hf.hasFDerivWithinAt
  have hinj : InjOn φ (Ioo a b) := fun x _ y _ hxy ↦
    mul_left_cancel₀ hr (add_left_cancel hxy)
  have hdet : (r • ContinuousLinearMap.id ℝ ℝ).det = r := by
    change LinearMap.det (r • LinearMap.id (R := ℝ) (M := ℝ)) = r
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo
    hderiv hinj g]
  simp_rw [hdet]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma ae_comp_affine_Ioo {a b c r : ℝ} (hr : r ≠ 0) {P : ℝ → Prop}
    (hP : ∀ᵐ y : ℝ ∂volume.restrict ((fun s : ℝ ↦ c + r * s) '' Ioo a b), P y) :
    ∀ᵐ s : ℝ ∂volume.restrict (Ioo a b), P (c + r * s) := by
  let φ : ℝ → ℝ := fun s ↦ c + r * s
  have himg_meas : MeasurableSet (φ '' Ioo a b) := by
    let hhomeo : Homeomorph ℝ ℝ := (Homeomorph.mulLeft₀ r hr).trans (Homeomorph.addLeft c)
    have hEq : φ '' Ioo a b = hhomeo '' Ioo a b := by
      ext x; simp [φ, hhomeo]
    rw [hEq]
    exact (hhomeo.isOpenMap _ isOpen_Ioo).measurableSet
  rw [ae_restrict_iff' himg_meas] at hP
  obtain ⟨M, hMsub, hMmeas, hMzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hpre_meas : MeasurableSet (φ ⁻¹' M) :=
    (continuous_const.add (continuous_const.mul continuous_id)).measurable hMmeas
  have hmul_zero : ENNReal.ofReal |r| * volume (Ioo a b ∩ φ ⁻¹' M) = 0 := by
    have hcomp := lintegral_comp_affine_Ioo (a := a) (b := b) (c := c) hr (M.indicator 1)
    have hlhs : ∫⁻ s in Ioo a b, M.indicator 1 (φ s) = volume (Ioo a b ∩ φ ⁻¹' M) := by
      have hind : ∀ s : ℝ, M.indicator (1 : ℝ → ℝ≥0∞) (φ s) = (φ ⁻¹' M).indicator 1 s := fun s ↦ by
        by_cases hs : φ s ∈ M <;> simp [hs]
      simp_rw [hind]
      rw [lintegral_indicator_one hpre_meas, Measure.restrict_apply hpre_meas, inter_comm]
    have hrhs : ∫⁻ y in φ '' Ioo a b, M.indicator 1 y = volume (φ '' Ioo a b ∩ M) := by
      rw [lintegral_indicator_one hMmeas, Measure.restrict_apply hMmeas, inter_comm]
    rw [hlhs, hrhs] at hcomp
    rw [hcomp]
    exact measure_mono_null inter_subset_right hMzero
  have hpre_zero : volume (Ioo a b ∩ φ ⁻¹' M) = 0 :=
    (mul_eq_zero.mp hmul_zero).resolve_left (ENNReal.ofReal_pos.mpr (abs_pos.mpr hr)).ne'
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpre_zero] with s hs hsIoo
  by_contra hnot
  exact hs ⟨hsIoo, hMsub fun h ↦ hnot (h ⟨s, hsIoo, rfl⟩)⟩

private lemma eVariationOn_horiz_slice_le {f : ℂ → ℂ} {a b y : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b)
    (hdiff : ∀ᵐ x : ℝ ∂volume.restrict (Icc a b), DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I)) :
    eVariationOn (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc a b) ≤
      ∫⁻ x in Icc a b, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ := by
  have heq : eVariationOn (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc a b) =
      ∫⁻ x in Ioc a b, ‖deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x‖ₑ := by
    rw [← uIcc_of_le hab, hac.eVariationOn_eq_lintegral_enorm_deriv, uIoc_of_le hab]
  rw [heq]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdiff] with x hx
  have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))
      (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1) x :=
    hx.hasFDerivAt.comp_hasDerivAt x hγ
  rw [hcomp.deriv]
  have hnorm : ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1‖ ≤
      ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ := by
    simpa using (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)).le_opNorm (1 : ℂ)
  simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hnorm

private lemma eVariationOn_vert_slice_le {f : ℂ → ℂ} {a b x : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b)
    (hdiff : ∀ᵐ y : ℝ ∂volume.restrict (Icc a b), DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I)) :
    eVariationOn (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc a b) ≤
      ∫⁻ y in Icc a b, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ := by
  have heq : eVariationOn (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc a b) =
      ∫⁻ y in Ioc a b, ‖deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y‖ₑ := by
    rw [← uIcc_of_le hab, hac.eVariationOn_eq_lintegral_enorm_deriv, uIoc_of_le hab]
  rw [heq]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdiff] with y hy
  have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I))
      (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I) y :=
    hy.hasFDerivAt.comp_hasDerivAt y hγ
  rw [hcomp.deriv]
  have hnorm : ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I‖ ≤
      ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ := by
    simpa [Complex.norm_I] using (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)).le_opNorm I
  simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hnorm

/-- Concentric square isoperimetric area bound in `ℝ≥0∞`: for `0 < s₁ < s₂` with
`axisSquare z₀ s₂ ⊆ Ω`,
`ENNReal.ofReal (s₂ - s₁) * (ENNReal.ofReal (4 * π) * volume (f '' Q(z₀, s₁))) ^ (1 / 2) ≤
8 * ∫⁻ z in Q(z₀, s₂), ‖fderiv ℝ f z‖ₑ`. -/
theorem IsQuasiconformalHomeomorphOn.isoperimetric_axisSquare_lintegral
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ : ℂ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hQ : axisSquare z₀ s₂ ⊆ Ω) :
    ENNReal.ofReal (s₂ - s₁) *
        (ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁)) ^ (1 / 2 : ℝ) ≤
      8 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
  let a₁ : ℝ := z₀.re - s₂ / 2
  let b₁ : ℝ := z₀.re + s₂ / 2
  let a₂ : ℝ := z₀.im - s₂ / 2
  let b₂ : ℝ := z₀.im + s₂ / 2
  have hs₂ : 0 < s₂ := hs₁.trans hs
  have hab₁ : a₁ ≤ b₁ := by dsimp only [a₁, b₁]; linarith
  have hab₂ : a₂ ≤ b₂ := by dsimp only [a₂, b₂]; linarith
  have hrect_eq : closedComplexRect a₁ b₁ a₂ b₂ = axisSquare z₀ s₂ :=
    (axisSquare_eq_closedComplexRect z₀ s₂).symm
  have hrect_sub : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω := hrect_eq.symm ▸ hQ
  obtain ⟨hacl_x, hacl_y⟩ := hf.isACLOn a₁ b₁ a₂ b₂ hab₁ hab₂ hrect_sub
  have hdiff_rect : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect a₁ b₁ a₂ b₂),
      DifferentiableAt ℝ f z :=
    ae_restrict_of_ae_restrict_of_subset hrect_sub hf.ae_differentiableAt
  let H : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ x in Icc a₁ b₁, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ
  let V : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y in Icc a₂ b₂, ‖fderiv ℝ f ((x : ℂ) + (y : ℂ) * I)‖ₑ
  have hH_ae : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      eVariationOn (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc a₁ b₁) ≤ H y := by
    filter_upwards [hacl_x, ae_ae_horizontal_of_ae_closedComplexRect hdiff_rect]
      with y hy_ac hy_diff using eVariationOn_horiz_slice_le hab₁ hy_ac hy_diff
  have hV_ae : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      eVariationOn (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc a₂ b₂) ≤ V x := by
    filter_upwards [hacl_y, ae_ae_vertical_of_ae_closedComplexRect hdiff_rect]
      with x hx_ac hx_diff using eVariationOn_vert_slice_le hab₂ hx_ac hx_diff
  have hbot_img : (fun s : ℝ ↦ z₀.im + (-(1 / 2 : ℝ)) * s) '' Ioo s₁ s₂ ⊆ Icc a₂ b₂ := by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩; dsimp only [a₂, b₂]; exact ⟨by linarith, by linarith⟩
  have htop_img : (fun s : ℝ ↦ z₀.im + (1 / 2 : ℝ) * s) '' Ioo s₁ s₂ ⊆ Icc a₂ b₂ := by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩; dsimp only [a₂, b₂]; exact ⟨by linarith, by linarith⟩
  have hleft_img : (fun s : ℝ ↦ z₀.re + (-(1 / 2 : ℝ)) * s) '' Ioo s₁ s₂ ⊆ Icc a₁ b₁ := by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩; dsimp only [a₁, b₁]; exact ⟨by linarith, by linarith⟩
  have hright_img : (fun s : ℝ ↦ z₀.re + (1 / 2 : ℝ) * s) '' Ioo s₁ s₂ ⊆ Icc a₁ b₁ := by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩; dsimp only [a₁, b₁]; exact ⟨by linarith, by linarith⟩
  have hbot_ae := ae_comp_affine_Ioo (a := s₁) (b := s₂) (c := z₀.im) (r := -(1 / 2 : ℝ))
    (by norm_num) (ae_restrict_of_ae_restrict_of_subset hbot_img hH_ae)
  have htop_ae := ae_comp_affine_Ioo (a := s₁) (b := s₂) (c := z₀.im) (r := (1 / 2 : ℝ))
    (by norm_num) (ae_restrict_of_ae_restrict_of_subset htop_img hH_ae)
  have hleft_ae := ae_comp_affine_Ioo (a := s₁) (b := s₂) (c := z₀.re) (r := -(1 / 2 : ℝ))
    (by norm_num) (ae_restrict_of_ae_restrict_of_subset hleft_img hV_ae)
  have hright_ae := ae_comp_affine_Ioo (a := s₁) (b := s₂) (c := z₀.re) (r := (1 / 2 : ℝ))
    (by norm_num) (ae_restrict_of_ae_restrict_of_subset hright_img hV_ae)
  have hpt : ∀ᵐ s : ℝ ∂volume.restrict (Ioo s₁ s₂),
      (ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁)) ^ (1 / 2 : ℝ) ≤
        H (z₀.im + (-(1 / 2 : ℝ)) * s) + H (z₀.im + (1 / 2 : ℝ) * s) +
          V (z₀.re + (-(1 / 2 : ℝ)) * s) + V (z₀.re + (1 / 2 : ℝ) * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbot_ae, htop_ae, hleft_ae, hright_ae]
      with s ⟨hs1, hs2⟩ hb ht hl hr
    have hs_pos : 0 < s := hs₁.trans hs1
    have hQs_sub : axisSquare z₀ s ⊆ Ω := (axisSquare_mono hs2.le).trans hQ
    have hJ : TauCeti.IsJordanCurve (f '' frontier (axisSquare z₀ s)) := by
      have hne : (interior (axisSquare z₀ s)).Nonempty := ⟨z₀, by
        rw [interior_axisSquare_eq, mem_reProdIm, mem_Ioo, mem_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      have hfr_sub : frontier (axisSquare z₀ s) ⊆ axisSquare z₀ s := by
        rw [frontier, (isClosed_axisSquare z₀ s).closure_eq]
        exact sdiff_subset
      exact (TauCeti.isJordanCurve_frontier_of_convex (convex_axisSquare z₀ s) hne
        (isCompact_axisSquare z₀ s).isBounded).image
        (hf.continuousOn.mono (hfr_sub.trans hQs_sub))
        (hf.injOn.mono (hfr_sub.trans hQs_sub))
    have hiso : ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁) ≤
        μHE[1] (f '' frontier (axisSquare z₀ s)) ^ 2 := by
      calc
        ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁)
          ≤ ENNReal.ofReal (4 * Real.pi) * volume (f '' interior (axisSquare z₀ s)) := by
            gcongr; exact axisSquare_subset_interior_axisSquare hs1
        _ = ENNReal.ofReal (4 * Real.pi) *
              volume (TauCeti.filledHull (f '' frontier (axisSquare z₀ s)) \
                (f '' frontier (axisSquare z₀ s))) := by
            rw [image_interior_axisSquare_eq_filledHull_sdiff hf hs_pos hQs_sub]
        _ ≤ μHE[1] (f '' frontier (axisSquare z₀ s)) ^ 2 :=
            hJ.ofReal_four_pi_mul_volume_filledHull_sdiff_le
    have hiso_sqrt : (ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁)) ^ (1 / 2 : ℝ) ≤
        μHE[1] (f '' frontier (axisSquare z₀ s)) := by
      calc
        (ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁)) ^ (1 / 2 : ℝ)
          ≤ (μHE[1] (f '' frontier (axisSquare z₀ s)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hiso (by positivity)
        _ = μHE[1] (f '' frontier (axisSquare z₀ s)) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have hx_sub : Icc (z₀.re - s / 2) (z₀.re + s / 2) ⊆ Icc a₁ b₁ :=
      Icc_subset_Icc (by dsimp only [a₁]; linarith) (by dsimp only [b₁]; linarith)
    have hy_sub : Icc (z₀.im - s / 2) (z₀.im + s / 2) ⊆ Icc a₂ b₂ :=
      Icc_subset_Icc (by dsimp only [a₂]; linarith) (by dsimp only [b₂]; linarith)
    have hfr_cov : f '' frontier (axisSquare z₀ s) ⊆
        ((fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im - s / 2 : ℝ) : ℂ) * I)) '' Icc a₁ b₁) ∪
        ((fun x : ℝ ↦ f ((x : ℂ) + ((z₀.im + s / 2 : ℝ) : ℂ) * I)) '' Icc a₁ b₁) ∪
        ((fun y : ℝ ↦ f (((z₀.re - s / 2 : ℝ) : ℂ) + (y : ℂ) * I)) '' Icc a₂ b₂) ∪
        ((fun y : ℝ ↦ f (((z₀.re + s / 2 : ℝ) : ℂ) + (y : ℂ) * I)) '' Icc a₂ b₂) := by
      refine (image_mono (frontier_axisSquare_subset_edges z₀ s)).trans ?_
      simp only [image_union, image_image]
      exact union_subset_union
        (union_subset_union
          (union_subset_union (image_mono hx_sub) (image_mono hx_sub))
          (image_mono hy_sub))
        (image_mono hy_sub)
    have hlen : μHE[1] (f '' frontier (axisSquare z₀ s)) ≤
        H (z₀.im + (-(1 / 2 : ℝ)) * s) + H (z₀.im + (1 / 2 : ℝ) * s) +
          V (z₀.re + (-(1 / 2 : ℝ)) * s) + V (z₀.re + (1 / 2 : ℝ) * s) := by
      have h4 := (measure_mono hfr_cov (μ := μHE[1])).trans
        ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      rw [show z₀.im - s / 2 = z₀.im + (-(1 / 2 : ℝ)) * s by ring,
        show z₀.im + s / 2 = z₀.im + (1 / 2 : ℝ) * s by ring,
        show z₀.re - s / 2 = z₀.re + (-(1 / 2 : ℝ)) * s by ring,
        show z₀.re + s / 2 = z₀.re + (1 / 2 : ℝ) * s by ring] at h4
      exact h4.trans (add_le_add
        (add_le_add
          (add_le_add
            ((eVariationOn.euclideanHausdorffMeasure_image_le _ _).trans hb)
            ((eVariationOn.euclideanHausdorffMeasure_image_le _ _).trans ht))
          ((eVariationOn.euclideanHausdorffMeasure_image_le _ _).trans hl))
        ((eVariationOn.euclideanHausdorffMeasure_image_le _ _).trans hr))
    exact hiso_sqrt.trans hlen
  have hint_pt := lintegral_mono_ae hpt
  rw [setLIntegral_const, Real.volume_Ioo, mul_comm] at hint_pt
  have hg_meas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ₑ) := (measurable_fderiv ℝ f).eNorm
  have hH_meas : Measurable H :=
    (hg_meas.comp ((Complex.measurable_ofReal.comp measurable_snd).add
      ((Complex.measurable_ofReal.comp measurable_fst).mul measurable_const))).lintegral_prod_right'
  have hV_meas : Measurable V :=
    (hg_meas.comp ((Complex.measurable_ofReal.comp measurable_fst).add
      ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const))).lintegral_prod_right'
  have haff_meas : ∀ c r : ℝ, Measurable (fun s : ℝ ↦ c + r * s) := fun c r ↦
    measurable_const.add (measurable_const.mul measurable_id)
  have hm1 : Measurable (fun s : ℝ ↦ H (z₀.im + -(1 / 2) * s)) :=
    hH_meas.comp (haff_meas z₀.im (-(1 / 2)))
  have hm2 : Measurable (fun s : ℝ ↦ H (z₀.im + 1 / 2 * s)) :=
    hH_meas.comp (haff_meas z₀.im (1 / 2))
  have hm3 : Measurable (fun s : ℝ ↦ V (z₀.re + -(1 / 2) * s)) :=
    hV_meas.comp (haff_meas z₀.re (-(1 / 2)))
  have hm12 : Measurable (fun s : ℝ ↦ H (z₀.im + -(1 / 2) * s) + H (z₀.im + 1 / 2 * s)) :=
    hm1.add hm2
  have hm123 : Measurable (fun s : ℝ ↦
      H (z₀.im + -(1 / 2) * s) + H (z₀.im + 1 / 2 * s) + V (z₀.re + -(1 / 2) * s)) :=
    hm12.add hm3
  have hsplit : ∫⁻ s in Ioo s₁ s₂,
      (H (z₀.im + -(1 / 2) * s) + H (z₀.im + 1 / 2 * s) +
        V (z₀.re + -(1 / 2) * s) + V (z₀.re + 1 / 2 * s)) =
      (∫⁻ s in Ioo s₁ s₂, H (z₀.im + -(1 / 2) * s)) +
      (∫⁻ s in Ioo s₁ s₂, H (z₀.im + 1 / 2 * s)) +
      (∫⁻ s in Ioo s₁ s₂, V (z₀.re + -(1 / 2) * s)) +
      (∫⁻ s in Ioo s₁ s₂, V (z₀.re + 1 / 2 * s)) := by
    rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1]
  rw [hsplit] at hint_pt
  have hI_yx : ∫⁻ y in Icc a₂ b₂, H y = ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
    rw [← hrect_eq, lintegral_closedComplexRect_eq_yx a₁ b₁ a₂ b₂ hg_meas]
  have hI_xy : ∫⁻ x in Icc a₁ b₁, V x = ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
    rw [← hrect_eq, lintegral_closedComplexRect_eq_xy a₁ b₁ a₂ b₂ hg_meas]
  have hbound_aff : ∀ {c r : ℝ} (_hr : |r| = 1 / 2) {G : ℝ → ℝ≥0∞} {J : Set ℝ},
      (fun s : ℝ ↦ c + r * s) '' Ioo s₁ s₂ ⊆ J →
      ∫⁻ s in Ioo s₁ s₂, G (c + r * s) ≤ 2 * ∫⁻ y in J, G y := by
    intro c r hr G J hsub
    have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr
    have hcomp := lintegral_comp_affine_Ioo (a := s₁) (b := s₂) (c := c) hr0 G
    rw [hr] at hcomp
    have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h2] at hcomp
    calc
      ∫⁻ s in Ioo s₁ s₂, G (c + r * s)
        = 2 * ((2 : ℝ≥0∞)⁻¹ * ∫⁻ s in Ioo s₁ s₂, G (c + r * s)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ = 2 * ∫⁻ y in (fun s : ℝ ↦ c + r * s) '' Ioo s₁ s₂, G y := by rw [hcomp]
      _ ≤ 2 * ∫⁻ y in J, G y := mul_le_mul_right (lintegral_mono_set hsub) 2
  have hb1 : ∫⁻ s in Ioo s₁ s₂, H (z₀.im + (-(1 / 2 : ℝ)) * s) ≤
      2 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
    rw [← hI_yx]; exact hbound_aff (by norm_num) hbot_img
  have hb2 : ∫⁻ s in Ioo s₁ s₂, H (z₀.im + (1 / 2 : ℝ) * s) ≤
      2 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
    rw [← hI_yx]; exact hbound_aff (by norm_num) htop_img
  have hb3 : ∫⁻ s in Ioo s₁ s₂, V (z₀.re + (-(1 / 2 : ℝ)) * s) ≤
      2 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
    rw [← hI_xy]; exact hbound_aff (by norm_num) hleft_img
  have hb4 : ∫⁻ s in Ioo s₁ s₂, V (z₀.re + (1 / 2 : ℝ) * s) ≤
      2 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by
    rw [← hI_xy]; exact hbound_aff (by norm_num) hright_img
  refine hint_pt.trans ?_
  calc
    (∫⁻ s in Ioo s₁ s₂, H (z₀.im + -(1 / 2) * s)) +
        (∫⁻ s in Ioo s₁ s₂, H (z₀.im + 1 / 2 * s)) +
        (∫⁻ s in Ioo s₁ s₂, V (z₀.re + -(1 / 2) * s)) +
        (∫⁻ s in Ioo s₁ s₂, V (z₀.re + 1 / 2 * s))
      ≤ 2 * (∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ) +
          2 * (∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ) +
          2 * (∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ) +
          2 * (∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ) :=
        add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
    _ = 8 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ := by ring

/-- Real-valued concentric square isoperimetric area bound: for `0 < s₁ < s₂` with
`axisSquare z₀ s₂ ⊆ Ω`,
`(s₂ - s₁) * √(4 * π * volume.real (f '' Q(z₀, s₁))) ≤ 8 * ∫ z in Q(z₀, s₂), ‖fderiv ℝ f z‖`. -/
theorem IsQuasiconformalHomeomorphOn.isoperimetric_axisSquare_real
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ : ℂ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hQ : axisSquare z₀ s₂ ⊆ Ω) :
    (s₂ - s₁) * Real.sqrt (4 * Real.pi * volume.real (f '' axisSquare z₀ s₁)) ≤
      8 * ∫ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ := by
  have hiso := hf.isoperimetric_axisSquare_lintegral hs₁ hs hQ
  have himg_fin : volume (f '' axisSquare z₀ s₁) ≠ ∞ :=
    ((isCompact_axisSquare z₀ s₁).image_of_continuousOn
      (hf.continuousOn.mono ((axisSquare_mono hs.le).trans hQ))).measure_lt_top.ne
  have hint : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖) (axisSquare z₀ s₂) volume :=
    hf.integrableOn_norm_fderiv_of_isCompact (isCompact_axisSquare z₀ s₂) hQ
  have hlhs_fin : ENNReal.ofReal (s₂ - s₁) *
      (ENNReal.ofReal (4 * Real.pi) * volume (f '' axisSquare z₀ s₁)) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top himg_fin))
  have hrhs_fin : 8 * ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ ≠ ∞ := by
    have hlt : ∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ < ∞ := by
      simpa [HasFiniteIntegral] using hint.2
    exact ENNReal.mul_ne_top (by norm_num) hlt.ne
  have htoReal := (ENNReal.toReal_le_toReal hlhs_fin hrhs_fin).mpr hiso
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ← ENNReal.toReal_rpow,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def,
    ← Real.sqrt_eq_rpow, ENNReal.toReal_mul] at htoReal
  have hrhs_eq : (∫⁻ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ₑ).toReal =
      ∫ z in axisSquare z₀ s₂, ‖fderiv ℝ f z‖ := by
    rw [integral_norm_eq_lintegral_eNorm (measurable_fderiv ℝ f).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, hrhs_eq] using htoReal

/-- Squared concentric square area bound: for `0 < s` with `axisSquare z₀ (2 * s) ⊆ Ω`,
`volume.real (f '' Q(z₀, s)) ≤ (64 / π) * ∫ z in Q(z₀, 2 * s), ‖fderiv ℝ f z‖ ^ 2`. -/
theorem IsQuasiconformalHomeomorphOn.volume_real_image_axisSquare_le
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    {z₀ : ℂ} {s : ℝ} (hs : 0 < s) (hQ : axisSquare z₀ (2 * s) ⊆ Ω) :
    volume.real (f '' axisSquare z₀ s) ≤
      (64 / Real.pi) * ∫ z in axisSquare z₀ (2 * s), ‖fderiv ℝ f z‖ ^ 2 := by
  have hiso := hf.isoperimetric_axisSquare_real hs (by linarith : s < 2 * s) hQ
  rw [show 2 * s - s = s by ring] at hiso
  have hcs := sq_setIntegral_le_volume_real_mul_setIntegral_sq
    (isCompact_axisSquare z₀ (2 * s)).measure_lt_top.ne
    (hf.integrableOn_norm_fderiv_of_isCompact (isCompact_axisSquare z₀ (2 * s)) hQ)
    (hf.integrableOn_norm_fderiv_sq_of_isCompact (isCompact_axisSquare z₀ (2 * s)) hQ)
  rw [volume_real_axisSquare, max_eq_left (by linarith : 0 ≤ 2 * s)] at hcs
  have hsq_iso : (s * Real.sqrt (4 * Real.pi * volume.real (f '' axisSquare z₀ s))) ^ 2 ≤
      (8 * ∫ z in axisSquare z₀ (2 * s), ‖fderiv ℝ f z‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hiso 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow] at hsq_iso
  have hchain : s ^ 2 * (4 * Real.pi * volume.real (f '' axisSquare z₀ s)) ≤
      64 * ((2 * s) ^ 2 * ∫ z in axisSquare z₀ (2 * s), ‖fderiv ℝ f z‖ ^ 2) := by
    calc
      s ^ 2 * (4 * Real.pi * volume.real (f '' axisSquare z₀ s))
        ≤ 8 ^ 2 * (∫ z in axisSquare z₀ (2 * s), ‖fderiv ℝ f z‖) ^ 2 := hsq_iso
      _ ≤ 64 * ((2 * s) ^ 2 * ∫ z in axisSquare z₀ (2 * s), ‖fderiv ℝ f z‖ ^ 2) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  nlinarith [sq_pos_of_pos hs]

end SquareIsoperimetric

/-! ### 6. Luzin (N) Property and Exact Area Formula -/

section LuzinNAndArea

private lemma exists_grid_square_mem (h : ℝ) (hh : 0 < h) (z : ℂ) :
    ∃ p : ℤ × ℤ, z ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h := by
  refine ⟨(⌊z.re / h + 1 / 2⌋, ⌊z.im / h + 1 / 2⌋), ?_⟩
  rw [mem_axisSquare_iff]
  dsimp only
  simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, sub_zero, mul_one, zero_add, add_zero, abs_le]
  have h1' : (⌊z.re / h + 1 / 2⌋ : ℝ) * h ≤ z.re + h / 2 := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (z.re / h + 1 / 2)) hh.le
    rwa [show (z.re / h + 1 / 2) * h = z.re + h / 2 by field_simp [hh.ne']] at this
  have h2' : z.re + h / 2 < ((⌊z.re / h + 1 / 2⌋ : ℝ) + 1) * h := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z.re / h + 1 / 2)) hh
    rwa [show (z.re / h + 1 / 2) * h = z.re + h / 2 by field_simp [hh.ne']] at this
  have h3' : (⌊z.im / h + 1 / 2⌋ : ℝ) * h ≤ z.im + h / 2 := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (z.im / h + 1 / 2)) hh.le
    rwa [show (z.im / h + 1 / 2) * h = z.im + h / 2 by field_simp [hh.ne']] at this
  have h4' : z.im + h / 2 < ((⌊z.im / h + 1 / 2⌋ : ℝ) + 1) * h := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z.im / h + 1 / 2)) hh
    rwa [show (z.im / h + 1 / 2) * h = z.im + h / 2 by field_simp [hh.ne']] at this
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma int_mem_triple_of_abs_mul_le {h t : ℝ} {m : ℤ} (hh : 0 < h)
    (hm : |t - (m : ℝ) * h| ≤ h) :
    m ∈ ({⌊t / h⌋ - 1, ⌊t / h⌋, ⌊t / h⌋ + 1} : Finset ℤ) := by
  have h1 : (m : ℝ) * h ≤ t + h := by linarith [(abs_le.mp hm).1]
  have h2 : t - h ≤ (m : ℝ) * h := by linarith [(abs_le.mp hm).2]
  have hhi : (m : ℝ) ≤ t / h + 1 := by
    have := (le_div_iff₀ hh).mpr h1; rwa [add_div, div_self hh.ne'] at this
  have hlo : t / h - 1 ≤ (m : ℝ) := by
    have := (div_le_iff₀ hh).mpr h2; rwa [sub_div, div_self hh.ne'] at this
  have ha1 : ⌊t / h⌋ - 1 ≤ m := by
    have : ((⌊t / h⌋ - 1 : ℤ) : ℝ) ≤ (m : ℝ) := by
      push_cast; linarith [Int.floor_le (t / h)]
    exact_mod_cast this
  have ha2 : m ≤ ⌊t / h⌋ + 1 := by
    have : (m : ℝ) < ((⌊t / h⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith [Int.lt_floor_add_one (t / h)]
    have hlt : m < ⌊t / h⌋ + 2 := by exact_mod_cast this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma grid_double_overlap_le_nine (h : ℝ) (hh : 0 < h) (F : Finset (ℤ × ℤ)) (w : ℂ)
    [DecidablePred fun p : ℤ × ℤ ↦ w ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)] :
    (F.filter fun p : ℤ × ℤ ↦
      w ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)).card ≤ 9 := by
  let S : Finset ℤ := {⌊w.re / h⌋ - 1, ⌊w.re / h⌋, ⌊w.re / h⌋ + 1}
  let T : Finset ℤ := {⌊w.im / h⌋ - 1, ⌊w.im / h⌋, ⌊w.im / h⌋ + 1}
  have hsub : (F.filter fun p : ℤ × ℤ ↦
      w ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)) ⊆ S ×ˢ T := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    rw [mem_axisSquare_iff] at hmem
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, mul_one, zero_add, add_zero] at hmem
    have h1 : |w.re - (p.1 : ℝ) * h| ≤ h := by simpa using hmem.1
    have h2 : |w.im - (p.2 : ℝ) * h| ≤ h := by simpa using hmem.2
    exact Finset.mem_product.mpr ⟨int_mem_triple_of_abs_mul_le hh h1,
      int_mem_triple_of_abs_mul_le hh h2⟩
  calc
    (F.filter fun p : ℤ × ℤ ↦
        w ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)).card
      ≤ (S ×ˢ T).card := Finset.card_le_card hsub
    _ = S.card * T.card := Finset.card_product S T
    _ ≤ 3 * 3 := Nat.mul_le_mul Finset.card_le_three Finset.card_le_three
    _ = 9 := by norm_num

private lemma int_mem_Icc_of_grid_hit {h R t : ℝ} {m : ℤ} (hh : 0 < h) (ht : |t| ≤ |R|)
    (hm : |t - (m : ℝ) * h| ≤ h / 2) :
    m ∈ Finset.Icc (-(⌈(|R| + h) / h⌉ + 1)) (⌈(|R| + h) / h⌉ + 1) := by
  set N : ℤ := ⌈(|R| + h) / h⌉ + 1
  have habs : |(m : ℝ)| * h ≤ |R| + h := by
    have h1 : |(m : ℝ) * h| ≤ |t| + h / 2 := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * h) t
      rw [abs_sub_comm] at this
      linarith
    rw [abs_mul, abs_of_pos hh] at h1
    linarith
  have hlt : |(m : ℝ)| < (N : ℝ) := by
    have hdiv : |(m : ℝ)| ≤ (|R| + h) / h := (le_div_iff₀ hh).mpr habs
    have hceil := Int.le_ceil ((|R| + h) / h)
    have hN : (N : ℝ) = (⌈(|R| + h) / h⌉ : ℝ) + 1 := by simp [N]
    linarith
  have hbound := abs_lt.mp hlt
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have : -N < m := by exact_mod_cast hbound.1
    omega
  · have : m < N := by exact_mod_cast hbound.2
    omega

/-- Luzin `(N)` for compact null subsets `E ⊆ Ω`: `volume E = 0 → volume (f '' E) = 0`. -/
theorem IsQuasiconformalHomeomorphOn.volume_image_eq_zero_of_isCompact
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hΩ : IsOpen Ω) (hE : IsCompact E) (hEΩ : E ⊆ Ω) (hnull : volume E = 0) :
    volume (f '' E) = 0 := by
  classical
  have himg_fin : volume (f '' E) ≠ ∞ :=
    (hE.image_of_continuousOn (hf.continuousOn.mono hEΩ)).measure_lt_top.ne
  suffices hreal : volume.real (f '' E) = 0 by
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left himg_fin] at hreal
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨r, hr, hcthick⟩ := hE.exists_cthickening_subset_open hΩ hEΩ
  obtain ⟨R, hER⟩ := hE.isBounded.subset_ball (0 : ℂ)
  let U₀ : Set ℂ := thickening (r / 2) E
  let K₀ : Set ℂ := cthickening (r / 2) E
  have hK₀_compact : IsCompact K₀ := by
    refine (isCompact_closedBall (0 : ℂ) (|R| + r + 1)).of_isClosed_subset isClosed_cthickening ?_
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hsub : K₀ ⊆ thickening (r / 2 + 1) E :=
      cthickening_subset_thickening' (by linarith) (by linarith) E
    obtain ⟨y, hyE, hy⟩ := mem_thickening_iff.mp (hsub hz)
    have hyR : ‖y‖ < R := by simpa using hER hyE
    have hzy : ‖z - y‖ < r / 2 + 1 := by rwa [dist_eq_norm] at hy
    calc
      ‖z‖ = ‖(z - y) + y‖ := by ring_nf
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ |R| + r + 1 := by linarith [le_abs_self R]
  have hK₀_Ω : K₀ ⊆ Ω := (cthickening_mono (by linarith) E).trans hcthick
  have hsq_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) K₀ volume :=
    hf.integrableOn_norm_fderiv_sq_of_isCompact hK₀_compact hK₀_Ω
  have hlint_fin : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ∂(volume.restrict K₀) ≠ ∞ := by
    have heq : (fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) =
        (fun z : ℂ ↦ ‖‖fderiv ℝ f z‖ ^ 2‖ₑ) := by
      ext z; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]; exact hsq_int.2.ne
  set ε' : ℝ := ε * Real.pi / 576
  have hε' : 0 < ε' := by positivity
  obtain ⟨η, _, hη_int⟩ := exists_pos_setLIntegral_lt_of_measure_lt hlint_fin
    (ENNReal.ofReal_pos.mpr hε').ne'
  obtain ⟨W, hEW, hW_open, hW_lt⟩ := E.exists_isOpen_lt_of_lt η (by rwa [hnull])
  let V : Set ℂ := W ∩ U₀
  have hV_open : IsOpen V := hW_open.inter isOpen_thickening
  have hEV : E ⊆ V := subset_inter hEW (self_subset_thickening (by positivity) E)
  have hVK₀ : V ⊆ K₀ := inter_subset_right.trans (thickening_subset_cthickening _ _)
  have hV_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) V volume := hsq_int.mono_set hVK₀
  have hV_int_lt : ∫ z in V, ‖fderiv ℝ f z‖ ^ 2 < ε' := by
    have hV_meas : (volume.restrict K₀) V < η :=
      ((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left)).trans_lt hW_lt
    have hlint := hη_int V hV_meas
    rw [Measure.restrict_restrict hV_open.measurableSet, inter_eq_self_of_subset_left hVK₀] at hlint
    rw [← ofReal_integral_eq_lintegral_ofReal hV_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint
    exact (ENNReal.ofReal_lt_ofReal_iff hε').mp hlint
  obtain ⟨δ, hδ, hthickV⟩ := hE.exists_thickening_subset_open hV_open hEV
  set h : ℝ := δ / 4
  have hh : 0 < h := by positivity
  set N : ℤ := ⌈(|R| + h) / h⌉ + 1
  let F : Finset (ℤ × ℤ) := (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter fun p : ℤ × ℤ ↦
    (axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h ∩ E).Nonempty
  have hE_cov : E ⊆ ⋃ p ∈ F, axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h := by
    intro z hz
    obtain ⟨p, hp⟩ := exists_grid_square_mem h hh z
    refine mem_iUnion₂.mpr ⟨p, ?_, hp⟩
    have hzR : ‖z‖ < R := by simpa using hER hz
    have hmem := mem_axisSquare_iff.mp hp
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, mul_one, zero_add, add_zero] at hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨int_mem_Icc_of_grid_hit hh ((Complex.abs_re_le_norm z).trans (hzR.le.trans (le_abs_self R)))
          (by simpa using hmem.1),
       int_mem_Icc_of_grid_hit hh ((Complex.abs_im_le_norm z).trans (hzR.le.trans (le_abs_self R)))
          (by simpa using hmem.2)⟩,
      ⟨z, hp, hz⟩⟩
  have hdouble_sub : ∀ p ∈ F, axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h) ⊆ V := by
    intro p hp w hw
    obtain ⟨z, hzQ, hzE⟩ := (Finset.mem_filter.mp hp).2
    let c : ℂ := (p.1 : ℝ) * h + (p.2 : ℝ) * h * I
    have hd_re : |(w - z).re| ≤ 3 / 2 * h := by
      have heq : (w - z).re = (w - c).re - (z - c).re := by simp [sub_re]
      rw [heq]; linarith [abs_sub (w - c).re (z - c).re, (mem_axisSquare_iff.mp hw).1,
        (mem_axisSquare_iff.mp hzQ).1]
    have hd_im : |(w - z).im| ≤ 3 / 2 * h := by
      have heq : (w - z).im = (w - c).im - (z - c).im := by simp [sub_im]
      rw [heq]; linarith [abs_sub (w - c).im (z - c).im, (mem_axisSquare_iff.mp hw).2,
        (mem_axisSquare_iff.mp hzQ).2]
    have hnorm_lt : ‖w - z‖ < δ := by
      have hsq_lt : ‖w - z‖ ^ 2 < δ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 : (w - z).re * (w - z).re ≤ (3 / 2 * h) ^ 2 := by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_re 2
        have h2 : (w - z).im * (w - z).im ≤ (3 / 2 * h) ^ 2 := by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_im 2
        have hh_def : h = δ / 4 := rfl
        nlinarith [sq_pos_of_pos hδ]
      nlinarith [norm_nonneg (w - z)]
    exact hthickV (mem_thickening_iff.mpr ⟨z, hzE, by rwa [dist_eq_norm]⟩)
  have hsum_area : volume.real (f '' E) ≤
      ∑ p ∈ F, volume.real (f '' axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h) := by
    have hsub_img : f '' E ⊆ ⋃ p ∈ F, f '' axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h := by
      refine (image_mono hE_cov).trans ?_; rw [image_iUnion₂]
    have hfin_p : ∀ p ∈ F,
        volume (f '' axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h) ≠ ∞ := fun p hp ↦
      ((isCompact_axisSquare _ h).image_of_continuousOn
        (hf.continuousOn.mono ((axisSquare_subset_two_mul hh.le).trans
          ((hdouble_sub p hp).trans (hVK₀.trans hK₀_Ω))))).measure_lt_top.ne
    have hfin_u : volume (⋃ p ∈ F, f '' axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h) ≠ ∞ :=
      ((measure_biUnion_finset_le F _).trans_lt
        (ENNReal.sum_lt_top.mpr fun p hp ↦ (hfin_p p hp).lt_top)).ne
    exact (measureReal_mono hsub_img hfin_u).trans (measureReal_biUnion_finset_le F _)
  have hsum_grad : ∑ p ∈ F,
      ∫ z in axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h), ‖fderiv ℝ f z‖ ^ 2 ≤
      9 * ∫ z in V, ‖fderiv ℝ f z‖ ^ 2 := by
    have hrewrite : ∀ p ∈ F,
        ∫ z in axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h), ‖fderiv ℝ f z‖ ^ 2 =
        ∫ z in V, (axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)).indicator
          (fun w : ℂ ↦ ‖fderiv ℝ f w‖ ^ 2) z := fun p hp ↦ by
      rw [setIntegral_indicator (measurableSet_axisSquare _ _),
        inter_eq_self_of_subset_right (hdouble_sub p hp)]
    rw [Finset.sum_congr rfl hrewrite, ← integral_finsetSum F (fun p _ ↦
      hV_int.indicator (measurableSet_axisSquare _ _)), ← integral_const_mul]
    refine setIntegral_mono_on (integrable_finsetSum F fun p _ ↦
      hV_int.indicator (measurableSet_axisSquare _ _)) (hV_int.const_mul 9)
      hV_open.measurableSet fun w _ ↦ ?_
    calc
      ∑ p ∈ F, (axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)).indicator
          (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) w
        = ∑ p ∈ F.filter (fun p : ℤ × ℤ ↦
            w ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)),
            ‖fderiv ℝ f w‖ ^ 2 := by
          rw [Finset.sum_filter (s := F)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Set.indicator_apply]
      _ = ((F.filter fun p : ℤ × ℤ ↦
            w ∈ axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h)).card : ℝ) *
            ‖fderiv ℝ f w‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * ‖fderiv ℝ f w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast grid_double_overlap_le_nine h hh F w) (sq_nonneg _)
  calc
    volume.real (f '' E)
      ≤ ∑ p ∈ F, volume.real (f '' axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) h) := hsum_area
    _ ≤ ∑ p ∈ F, (64 / Real.pi) *
          ∫ z in axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h), ‖fderiv ℝ f z‖ ^ 2 :=
        Finset.sum_le_sum fun p hp ↦
          hf.volume_real_image_axisSquare_le hh ((hdouble_sub p hp).trans (hVK₀.trans hK₀_Ω))
    _ = (64 / Real.pi) * ∑ p ∈ F,
          ∫ z in axisSquare ((p.1 : ℝ) * h + (p.2 : ℝ) * h * I) (2 * h), ‖fderiv ℝ f z‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (64 / Real.pi) * (9 * ∫ z in V, ‖fderiv ℝ f z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_grad (by positivity)
    _ ≤ (64 / Real.pi) * (9 * ε') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_int_lt.le (by norm_num))
          (by positivity)
    _ = ε := by simp only [ε']; field_simp [Real.pi_ne_zero]; ring

/-- Luzin `(N)` property for any analytic `K`-quasiconformal homeomorphism on an open set `Ω`:
every measurable null set `E ⊆ Ω` has `volume (f '' E) = 0`. -/
theorem IsQuasiconformalHomeomorphOn.volume_image_eq_zero
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hΩ : IsOpen Ω) (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) (hnull : volume E = 0) :
    volume (f '' E) = 0 := by
  have hmeas : MeasurableSet (f '' E) := hf.measurableSet_image hΩ hE hEΩ
  rw [hmeas.measure_eq_iSup_isCompact]
  refine le_antisymm (iSup₂_le fun K' hK'E ↦ iSup_le fun hK'comp ↦ ?_) zero_le
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  have hK'Ω' : K' ⊆ Ω' := hK'E.trans ((image_mono hEΩ).trans hf.image_eq.subset)
  let A' : Set Ω' := ((↑) : Ω' → ℂ) ⁻¹' K'
  have hA'comp : IsCompact A' :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hK'Ω')).mpr hK'comp
  let K : Set ℂ := ((↑) : Ω → ℂ) '' (e.symm '' A')
  have hKcomp : IsCompact K := (hA'comp.image e.symm.continuous).image continuous_subtype_val
  have hK_img : f '' K = K' := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, ⟨w', hw', rfl⟩, rfl⟩, rfl⟩
      rw [← he (e.symm w'), e.apply_symm_apply]
      exact hw'
    · intro hw
      refine ⟨(e.symm ⟨w, hK'Ω' hw⟩ : ℂ),
        ⟨e.symm ⟨w, hK'Ω' hw⟩, ⟨⟨w, hK'Ω' hw⟩, hw, rfl⟩, rfl⟩, ?_⟩
      rw [← he (e.symm ⟨w, hK'Ω' hw⟩), e.apply_symm_apply]
  have hKE : K ⊆ E := by
    intro z hz
    have hzΩ : z ∈ Ω := by rcases hz with ⟨z', -, rfl⟩; exact z'.2
    rcases hK'E (hK_img ▸ mem_image_of_mem f hz) with ⟨y, hyE, hyz⟩
    rwa [← hf.injOn (hEΩ hyE) hzΩ hyz]
  rw [← hK_img]
  exact le_of_eq (hf.volume_image_eq_zero_of_isCompact hΩ hKcomp (hKE.trans hEΩ)
    (measure_mono_null hKE hnull))

/-- Exact area formula in `ℝ≥0∞`: for every measurable `E ⊆ Ω`,
`∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) = volume (f '' E)`. -/
theorem IsQuasiconformalHomeomorphOn.lintegral_complexJacobian_eq_volume_image
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hΩ : IsOpen Ω) (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) :
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) = volume (f '' E) := by
  have hgood : ∀ᵐ z : ℂ ∂volume.restrict E,
      DifferentiableAt ℝ f z ∧ 0 < complexJacobian f z :=
    ae_restrict_of_ae_restrict_of_subset hEΩ (hf.ae_differentiableAt.and hf.ae_complexJacobian_pos)
  rw [ae_restrict_iff' hE] at hgood
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let E' : Set ℂ := E \ N
  have hE'meas : MeasurableSet E' := hE.diff hNmeas
  have hE'sub : E' ⊆ E := sdiff_subset
  have hf' : ∀ z ∈ E', HasFDerivWithinAt f (fderiv ℝ f z) E' z := fun z hz ↦ by
    have hdiff : DifferentiableAt ℝ f z := by
      by_contra hnd
      exact hz.2 (hNsub fun h ↦ hnd (h hz.1).1)
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have harea' := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hE'meas hf'
    (hf.injOn.mono (hE'sub.trans hEΩ))
  have hdet_eq : ∀ z ∈ E',
      ENNReal.ofReal |(fderiv ℝ f z).det| = ENNReal.ofReal (complexJacobian f z) := fun z hz ↦ by
    have hpos : 0 < complexJacobian f z := by
      by_contra hnp
      exact hz.2 (hNsub fun h ↦ hnp (h hz.1).2)
    rw [det_fderiv_eq_complexJacobian, abs_of_pos hpos]
  have hsplit : f '' E = f '' E' ∪ f '' (E ∩ N) := by
    rw [← image_union, sdiff_union_inter]
  have hvol_EN : volume (f '' (E ∩ N)) = 0 :=
    hf.volume_image_eq_zero hΩ (hE.inter hNmeas) (inter_subset_left.trans hEΩ)
      (measure_mono_null inter_subset_right hNzero)
  have hvol_eq : volume (f '' E) = volume (f '' E') := by
    rw [hsplit]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hvol_EN]))
      (measure_mono subset_union_left)
  calc
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z)
      = ∫⁻ z in E', ENNReal.ofReal (complexJacobian f z) :=
        setLIntegral_congr (sdiff_ae_eq_of_null hNzero).symm
    _ = ∫⁻ z in E', ENNReal.ofReal |(fderiv ℝ f z).det| :=
        (setLIntegral_congr_fun hE'meas hdet_eq).symm
    _ = volume (f '' E') := harea'
    _ = volume (f '' E) := hvol_eq.symm

/-- Exact real-valued area formula on compact subsets `E ⊆ Ω`:
`∫ z in E, complexJacobian f z = volume.real (f '' E)`. -/
theorem IsQuasiconformalHomeomorphOn.integral_complexJacobian_eq_volume_real_image
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' E : Set ℂ} (hf : IsQuasiconformalHomeomorphOn K f Ω Ω')
    (hΩ : IsOpen Ω) (hE : IsCompact E) (hEΩ : E ⊆ Ω) :
    ∫ z in E, complexJacobian f z = volume.real (f '' E) := by
  have hint := hf.integrableOn_complexJacobian_of_isCompact hE hEΩ
  have hnn : 0 ≤ᵐ[volume.restrict E] complexJacobian f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hEΩ hf.ae_complexJacobian_pos] with z hz
    exact hz.le
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hf.lintegral_complexJacobian_eq_volume_image hΩ hE.measurableSet hEΩ] at hofReal
  have hnonneg : 0 ≤ ∫ z in E, complexJacobian f z := integral_nonneg_of_ae hnn
  rw [Measure.real_def, ← hofReal, ENNReal.toReal_ofReal hnonneg]

end LuzinNAndArea

end Complex
