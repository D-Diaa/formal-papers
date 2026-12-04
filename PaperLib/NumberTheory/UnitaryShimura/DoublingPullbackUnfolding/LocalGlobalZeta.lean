module

public import PaperLib.NumberTheory.UnitaryShimura.VolumeFactor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Open-Orbit Matrix-Coefficient Unfolding and Factorization of the Global Doubling Integral

Following Piatetski-Shapiro and Rallis (1987, Part A, §2), J.-S. Li (1992, *J. Reine Angew. Math.*
**428**, 177–217, §3), and E. Lapid and S. Rallis (2005, *Ann. of Math.* **161**, 895–947, §3),
this module formalizes the analytic core of the doubling inner product method after restricting the
degenerate Siegel Eisenstein series to the open doubling orbit:

1. **Petersson inner products, matrix coefficients, and Bochner Fubini unfolding**:
   `peterssonInner`, `matrixCoeff`, `normalizedMatrixCoeff`, `doublingConvOp`,
   `globalDoublingZeta`, `localDoublingZeta`, and `globalDoublingZeta_eq_integral_matrixCoeff`.
2. **Doubling convolution eigenforms, Piatetski-Shapiro–Rallis factorization, and Euler products**:
   `IsDoublingEigenform` with unconditional character and subspace producers, global scalar
   factorization `globalDoublingZeta_eq_eigenvalue_mul_petersson`, matrix-coefficient recovery
   `localDoublingZeta_normalizedMatrixCoeff_eq`, and finite-place tensor factorization
   `localZeta_prod_factorization`, `localZeta_fintype_pi_factorization`, and
   `localZeta_finset_pi_factorization`.
3. **Siegel–Eisenstein normalizing $L$-products via `UnitaryShimura.VolumeFactor`**:
   `siegelNormalizerLProd`, `completedSiegelNormalizer`, and `normalizedGlobalDoublingZeta`, rank
   recurrences, archimedean-times-Dirichlet splitting, strict positivity and nonvanishing at all
   nonnegative half-integers $s = m/2$ (including the critical boundary $s = 0$), positive
   rationality at $s = 0$, and the normalized Rallis inner product cancellation.
4. **Eisenstein imaginary quadratic witness ($D = 3, n = 2$) and sharpness of isotypic purity**:
   `isFundamentalDiscr_neg_three`, `witness_d3_normalizedGlobalDoublingZeta_ne_zero`, bilinear
   superposition `globalDoublingZeta_add_eigenforms`, and `exists_superposition_not_factorized`.

## Blueprint correspondence

* Subsection `\label{subsec:us-local-global-zeta}` (`LocalGlobalZeta`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped ComplexConjugate ENNReal NNReal Real

namespace UnitaryShimura.DoublingPullback.LocalGlobalZeta

/-! ### 1. Petersson Inner Products, Matrix Coefficients, and Bochner Unfolding -/

/-- The Petersson inner product `⟨f₁, f₂⟩_Pet = ∫ x, f₁ x * conj (f₂ x) ∂μX` on a measurable
space `(X, μX)` (`\label{def:us-lgz-petersson-matrix}`). -/
noncomputable def peterssonInner {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f₁ f₂ : X → ℂ) : ℂ :=
  ∫ x, f₁ x * conj (f₂ x) ∂μX

/-- The unnormalized Petersson matrix coefficient `⟨r(h) f₁, f₂⟩_Pet` attached to a right
translation action `rAct : G → X → X` (`\label{def:us-lgz-petersson-matrix}`). -/
noncomputable def matrixCoeff {X G : Type*} [MeasurableSpace X] (μX : Measure X)
    (rAct : G → X → X) (f₁ f₂ : X → ℂ) (h : G) : ℂ :=
  peterssonInner μX (fun x ↦ f₁ (rAct h x)) f₂

/-- The normalized diagonal matrix coefficient `⟨r(h) f, f⟩_Pet / ⟨f, f⟩_Pet` of an automorphic
vector `f : X → ℂ` (`\label{def:us-lgz-petersson-matrix}`). -/
noncomputable def normalizedMatrixCoeff {X G : Type*} [MeasurableSpace X] (μX : Measure X)
    (rAct : G → X → X) (f : X → ℂ) (h : G) : ℂ :=
  matrixCoeff μX rAct f f h / peterssonInner μX f f

/-- Left vanishing of `peterssonInner` at `0` (`\label{def:us-lgz-petersson-matrix}`). -/
@[scoped simp]
theorem peterssonInner_zero_left {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f₂ : X → ℂ) :
    peterssonInner μX 0 f₂ = 0 := by
  simp [peterssonInner]

/-- Right vanishing of `peterssonInner` at `0` (`\label{def:us-lgz-petersson-matrix}`). -/
@[scoped simp]
theorem peterssonInner_zero_right {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f₁ : X → ℂ) :
    peterssonInner μX f₁ 0 = 0 := by
  simp [peterssonInner]

/-- Complex linearity of `peterssonInner` in the first slot
(`\label{def:us-lgz-petersson-matrix}`). -/
@[scoped simp]
theorem peterssonInner_smul_left {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonInner μX (fun x ↦ c * f₁ x) f₂ = c * peterssonInner μX f₁ f₂ := by
  unfold peterssonInner
  simp_rw [mul_assoc]
  exact integral_const_mul c (fun x ↦ f₁ x * conj (f₂ x))

/-- Conjugate-linearity of `peterssonInner` in the second slot
(`\label{def:us-lgz-petersson-matrix}`). -/
@[scoped simp]
theorem peterssonInner_smul_right {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonInner μX f₁ (fun x ↦ c * f₂ x) = conj c * peterssonInner μX f₁ f₂ := by
  unfold peterssonInner
  have hpoint : ∀ x : X, f₁ x * conj (c * f₂ x) = conj c * (f₁ x * conj (f₂ x)) := by
    intro x
    rw [map_mul]
    ring
  simp_rw [hpoint]
  exact integral_const_mul (conj c) (fun x ↦ f₁ x * conj (f₂ x))

/-- Left vanishing of `matrixCoeff` at `0` (`\label{def:us-lgz-petersson-matrix}`). -/
@[scoped simp]
theorem matrixCoeff_zero_left {X G : Type*} [MeasurableSpace X] (μX : Measure X)
    (rAct : G → X → X) (f₂ : X → ℂ) (h : G) :
    matrixCoeff μX rAct 0 f₂ h = 0 := by
  simp [matrixCoeff, peterssonInner]

/-- Right vanishing of `matrixCoeff` at `0` (`\label{def:us-lgz-petersson-matrix}`). -/
@[scoped simp]
theorem matrixCoeff_zero_right {X G : Type*} [MeasurableSpace X] (μX : Measure X)
    (rAct : G → X → X) (f₁ : X → ℂ) (h : G) :
    matrixCoeff μX rAct f₁ 0 h = 0 := by
  simp [matrixCoeff]

/-- Left scalar homogeneity of `matrixCoeff` (`\label{def:us-lgz-petersson-matrix}`). -/
theorem matrixCoeff_smul_left {X G : Type*} [MeasurableSpace X] (μX : Measure X)
    (rAct : G → X → X) (c : ℂ) (f₁ f₂ : X → ℂ) (h : G) :
    matrixCoeff μX rAct (fun x ↦ c * f₁ x) f₂ h = c * matrixCoeff μX rAct f₁ f₂ h := by
  unfold matrixCoeff
  exact peterssonInner_smul_left μX c (fun x ↦ f₁ (rAct h x)) f₂

/-- At an identity-acting element `e ∈ G`, `normalizedMatrixCoeff` evaluates to `1` whenever
`peterssonInner μX f f ≠ 0` (`\label{def:us-lgz-petersson-matrix}`). -/
theorem normalizedMatrixCoeff_at_unit {X G : Type*} [MeasurableSpace X] (μX : Measure X)
    (rAct : G → X → X) (f : X → ℂ) {e : G} (he : ∀ x : X, rAct e x = x)
    (hne : peterssonInner μX f f ≠ 0) :
    normalizedMatrixCoeff μX rAct f e = 1 := by
  unfold normalizedMatrixCoeff matrixCoeff
  have hfun : (fun x ↦ f (rAct e x)) = f := by
    funext x
    exact congrArg f (he x)
  rw [hfun]
  exact div_self hne

/-- Conjugate symmetry `⟨f₂, f₁⟩_Pet = conj ⟨f₁, f₂⟩_Pet`
(`\label{lem:us-lgz-petersson-hermitian}`). -/
theorem peterssonInner_conj_symm {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f₁ f₂ : X → ℂ) :
    peterssonInner μX f₂ f₁ = conj (peterssonInner μX f₁ f₂) := by
  unfold peterssonInner
  rw [← integral_conj]
  refine congrArg (fun g : X → ℂ ↦ ∫ x, g x ∂μX) ?_
  funext x
  rw [map_mul, conj_conj, mul_comm]

/-- Self-pairing identity `⟨f, f⟩_Pet = ↑(∫ x, Complex.normSq (f x) ∂μX)`
(`\label{lem:us-lgz-petersson-hermitian}`). -/
theorem peterssonInner_self_eq_integral_normSq {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (f : X → ℂ) :
    peterssonInner μX f f = ((∫ x, Complex.normSq (f x) ∂μX : ℝ) : ℂ) := by
  unfold peterssonInner
  simp_rw [Complex.mul_conj]
  exact integral_ofReal

/-- Imaginary part of `⟨f, f⟩_Pet` vanishes (`\label{lem:us-lgz-petersson-hermitian}`). -/
theorem peterssonInner_self_im_eq_zero {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f : X → ℂ) :
    (peterssonInner μX f f).im = 0 := by
  rw [peterssonInner_self_eq_integral_normSq, Complex.ofReal_im]

/-- Real part of `⟨f, f⟩_Pet` is nonnegative (`\label{lem:us-lgz-petersson-hermitian}`). -/
theorem peterssonInner_self_re_nonneg {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f : X → ℂ) :
    0 ≤ (peterssonInner μX f f).re := by
  rw [peterssonInner_self_eq_integral_normSq, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ Complex.normSq_nonneg (f x)

/-- Additivity of `peterssonInner` in the first slot under Bochner integrability
(`\label{lem:us-lgz-petersson-hermitian}`). -/
theorem peterssonInner_add_left {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f₁ f₂ g : X → ℂ) (hf₁ : Integrable (fun x ↦ f₁ x * conj (g x)) μX)
    (hf₂ : Integrable (fun x ↦ f₂ x * conj (g x)) μX) :
    peterssonInner μX (f₁ + f₂) g = peterssonInner μX f₁ g + peterssonInner μX f₂ g := by
  unfold peterssonInner
  have hadd : (fun x ↦ (f₁ + f₂) x * conj (g x)) =
      (fun x ↦ f₁ x * conj (g x)) + (fun x ↦ f₂ x * conj (g x)) := by
    funext x
    simp [add_mul]
  rw [hadd]
  exact integral_add hf₁ hf₂

/-- Additivity of `peterssonInner` in the second slot under Bochner integrability
(`\label{lem:us-lgz-petersson-hermitian}`). -/
theorem peterssonInner_add_right {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (f g₁ g₂ : X → ℂ) (hg₁ : Integrable (fun x ↦ f x * conj (g₁ x)) μX)
    (hg₂ : Integrable (fun x ↦ f x * conj (g₂ x)) μX) :
    peterssonInner μX f (g₁ + g₂) = peterssonInner μX f g₁ + peterssonInner μX f g₂ := by
  unfold peterssonInner
  have hadd : (fun x ↦ f x * conj ((g₁ + g₂) x)) =
      (fun x ↦ f x * conj (g₁ x)) + (fun x ↦ f x * conj (g₂ x)) := by
    funext x
    simp [mul_add]
  rw [hadd]
  exact integral_add hg₁ hg₂

/-- The doubling convolution operator `(T_Φ f)(x) = ∫ h, Φ h * f (rAct h x) ∂μG` arising from
the open doubling orbit (`\label{def:us-lgz-doubling-conv-zeta}`). -/
noncomputable def doublingConvOp {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ h, Φ h * f (rAct h x) ∂μG

/-- The open-orbit global doubling integral `Z(Φ, f₁, f₂) = ⟨T_Φ f₁, f₂⟩_Pet`
(`\label{def:us-lgz-doubling-conv-zeta}`). -/
noncomputable def globalDoublingZeta {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X)
    (Φ : G → ℂ) (f₁ f₂ : X → ℂ) : ℂ :=
  peterssonInner μX (doublingConvOp μG rAct Φ f₁) f₂

/-- Abstract matrix-coefficient zeta integral `Z_loc(Φ, M) = ∫ h, Φ h * M h ∂μG`
(`\label{def:us-lgz-doubling-conv-zeta}`). -/
noncomputable def localDoublingZeta {G : Type*} [MeasurableSpace G] (μG : Measure G)
    (Φ M : G → ℂ) : ℂ :=
  ∫ h, Φ h * M h ∂μG

/-- Vanishing of `doublingConvOp` for the zero section (`\label{def:us-lgz-doubling-conv-zeta}`). -/
@[scoped simp]
theorem doublingConvOp_zero_section {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (f : X → ℂ) (x : X) :
    doublingConvOp μG rAct 0 f x = 0 := by
  simp [doublingConvOp]

/-- Vanishing of `doublingConvOp` on the zero form (`\label{def:us-lgz-doubling-conv-zeta}`). -/
@[scoped simp]
theorem doublingConvOp_zero_form {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (x : X) :
    doublingConvOp μG rAct Φ 0 x = 0 := by
  simp [doublingConvOp]

/-- Scalar homogeneity of `doublingConvOp` in the section `Φ`
(`\label{def:us-lgz-doubling-conv-zeta}`). -/
theorem doublingConvOp_smul_section {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (c : ℂ) (Φ : G → ℂ) (f : X → ℂ) (x : X) :
    doublingConvOp μG rAct (fun h ↦ c * Φ h) f x = c * doublingConvOp μG rAct Φ f x := by
  unfold doublingConvOp
  simp_rw [mul_assoc]
  exact integral_const_mul c (fun h ↦ Φ h * f (rAct h x))

/-- Scalar homogeneity of `doublingConvOp` in the automorphic form `f`
(`\label{def:us-lgz-doubling-conv-zeta}`). -/
theorem doublingConvOp_smul_form {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (c : ℂ) (f : X → ℂ) (x : X) :
    doublingConvOp μG rAct Φ (fun y ↦ c * f y) x = c * doublingConvOp μG rAct Φ f x := by
  unfold doublingConvOp
  have hpoint : ∀ h : G, Φ h * (c * f (rAct h x)) = c * (Φ h * f (rAct h x)) := by
    intro h
    ring
  simp_rw [hpoint]
  exact integral_const_mul c (fun h ↦ Φ h * f (rAct h x))

/-- Vanishing of `globalDoublingZeta` at `Φ = 0` (`\label{def:us-lgz-doubling-conv-zeta}`). -/
@[scoped simp]
theorem globalDoublingZeta_zero_section {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (f₁ f₂ : X → ℂ) :
    globalDoublingZeta μX μG rAct 0 f₁ f₂ = 0 := by
  unfold globalDoublingZeta
  have hzero : doublingConvOp μG rAct 0 f₁ = 0 := by
    funext x
    exact doublingConvOp_zero_section μG rAct f₁ x
  rw [hzero, peterssonInner_zero_left]

/-- Vanishing of `globalDoublingZeta` at `f₁ = 0` (`\label{def:us-lgz-doubling-conv-zeta}`). -/
@[scoped simp]
theorem globalDoublingZeta_zero_left {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ) (f₂ : X → ℂ) :
    globalDoublingZeta μX μG rAct Φ 0 f₂ = 0 := by
  unfold globalDoublingZeta
  have hzero : doublingConvOp μG rAct Φ 0 = 0 := by
    funext x
    exact doublingConvOp_zero_form μG rAct Φ x
  rw [hzero, peterssonInner_zero_left]

/-- Vanishing of `globalDoublingZeta` at `f₂ = 0` (`\label{def:us-lgz-doubling-conv-zeta}`). -/
@[scoped simp]
theorem globalDoublingZeta_zero_right {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X) (Φ : G → ℂ) (f₁ : X → ℂ) :
    globalDoublingZeta μX μG rAct Φ f₁ 0 = 0 := by
  unfold globalDoublingZeta
  exact peterssonInner_zero_right μX (doublingConvOp μG rAct Φ f₁)

/-- **Bochner Open-Orbit Matrix-Coefficient Unfolding** (`\label{thm:us-lgz-bochner-matrix-coeff}`):
under `SFinite` measures and product Bochner integrability of the doubling kernel, the open-orbit
global doubling integral unfolds to the Bochner integral of `Φ(h)` against `matrixCoeff`. -/
theorem globalDoublingZeta_eq_integral_matrixCoeff {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G] (μX : Measure X) (μG : Measure G)
    [SFinite μX] [SFinite μG] (rAct : G → X → X) (Φ : G → ℂ) (f₁ f₂ : X → ℂ)
    (hf : Integrable (fun p : X × G ↦ Φ p.2 * f₁ (rAct p.2 p.1) * conj (f₂ p.1))
      (μX.prod μG)) :
    globalDoublingZeta μX μG rAct Φ f₁ f₂ =
      ∫ h, Φ h * matrixCoeff μX rAct f₁ f₂ h ∂μG := by
  unfold globalDoublingZeta matrixCoeff doublingConvOp peterssonInner
  have hlhs : (∫ x, (∫ h, Φ h * f₁ (rAct h x) ∂μG) * conj (f₂ x) ∂μX) =
      ∫ x, ∫ h, Φ h * f₁ (rAct h x) * conj (f₂ x) ∂μG ∂μX := by
    refine congrArg (fun g : X → ℂ ↦ ∫ x, g x ∂μX) ?_
    funext x
    exact (integral_mul_const (conj (f₂ x)) (fun h ↦ Φ h * f₁ (rAct h x))).symm
  have hrhs : (∫ h, Φ h * (∫ x, f₁ (rAct h x) * conj (f₂ x) ∂μX) ∂μG) =
      ∫ h, ∫ x, Φ h * f₁ (rAct h x) * conj (f₂ x) ∂μX ∂μG := by
    refine congrArg (fun g : G → ℂ ↦ ∫ h, g h ∂μG) ?_
    funext h
    simp_rw [mul_assoc]
    exact (integral_const_mul (Φ h) (fun x ↦ f₁ (rAct h x) * conj (f₂ x))).symm
  rw [hlhs, hrhs]
  exact (integral_prod _ hf).symm.trans (integral_prod_symm _ hf)

/-! ### 2. Doubling Convolution Eigenforms, PSR Factorization, and Euler Tensorization -/

/-- `IsDoublingEigenform μG rAct Φ Zloc f` states that `f` is a pointwise eigenform of the
doubling convolution operator `T_Φ` with eigenvalue `Zloc`
(`\label{def:us-lgz-doubling-eigenform}`). -/
def IsDoublingEigenform {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (Zloc : ℂ) (f : X → ℂ) : Prop :=
  ∀ x : X, doublingConvOp μG rAct Φ f x = Zloc * f x

/-- The zero function is unconditionally a doubling eigenform for every eigenvalue `Zloc`
(`\label{prop:us-lgz-eigenform-producers}`). -/
theorem isDoublingEigenform_zero {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (Zloc : ℂ) :
    IsDoublingEigenform μG rAct Φ Zloc 0 := by
  intro x
  simp [doublingConvOp]

/-- Every function `f` is unconditionally a doubling eigenform for `Φ = 0` with eigenvalue `0`
(`\label{prop:us-lgz-eigenform-producers}`). -/
theorem isDoublingEigenform_zero_section {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (f : X → ℂ) :
    IsDoublingEigenform μG rAct 0 0 f := by
  intro x
  simp [doublingConvOp]

/-- Every constant function `x ↦ c` is unconditionally a doubling eigenform with eigenvalue
`∫ h, Φ h ∂μG` (`\label{prop:us-lgz-eigenform-producers}`). -/
theorem isDoublingEigenform_const {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (c : ℂ) :
    IsDoublingEigenform μG rAct Φ (∫ h, Φ h ∂μG) (fun _ ↦ c) := by
  intro x
  unfold doublingConvOp
  exact integral_mul_const c Φ

/-- **Character Eigenform Producer** (`\label{prop:us-lgz-eigenform-producers}`): any function `f`
transforming under `rAct` by a character `χ : G → ℂ` is unconditionally a doubling eigenform with
eigenvalue `∫ h, Φ h * χ h ∂μG`. -/
theorem isDoublingEigenform_of_character {X G : Type*} [MeasurableSpace G] (μG : Measure G)
    (rAct : G → X → X) (Φ χ : G → ℂ) (f : X → ℂ)
    (hχ : ∀ (h : G) (x : X), f (rAct h x) = χ h * f x) :
    IsDoublingEigenform μG rAct Φ (∫ h, Φ h * χ h ∂μG) f := by
  intro x
  unfold doublingConvOp
  have hpoint : ∀ h : G, Φ h * f (rAct h x) = (Φ h * χ h) * f x := by
    intro h
    rw [hχ h x, mul_assoc]
  simp_rw [hpoint]
  exact integral_mul_const (f x) (fun h ↦ Φ h * χ h)

/-- Scalar multiple of a doubling eigenform remains a doubling eigenform with the same eigenvalue
(`\label{prop:us-lgz-eigenform-producers}`). -/
theorem IsDoublingEigenform.smul {X G : Type*} [MeasurableSpace G] {μG : Measure G}
    {rAct : G → X → X} {Φ : G → ℂ} {Zloc : ℂ} {f : X → ℂ}
    (hf : IsDoublingEigenform μG rAct Φ Zloc f) (c : ℂ) :
    IsDoublingEigenform μG rAct Φ Zloc (fun x ↦ c * f x) := by
  intro x
  rw [doublingConvOp_smul_form, hf x]
  ring

/-- Sum of two doubling eigenforms with the same eigenvalue `Zloc` under pointwise
`μG`-integrability (`\label{prop:us-lgz-eigenform-producers}`). -/
theorem IsDoublingEigenform.add {X G : Type*} [MeasurableSpace G] {μG : Measure G}
    {rAct : G → X → X} {Φ : G → ℂ} {Zloc : ℂ} {f₁ f₂ : X → ℂ}
    (hf₁ : IsDoublingEigenform μG rAct Φ Zloc f₁)
    (hf₂ : IsDoublingEigenform μG rAct Φ Zloc f₂)
    (hint₁ : ∀ x : X, Integrable (fun h ↦ Φ h * f₁ (rAct h x)) μG)
    (hint₂ : ∀ x : X, Integrable (fun h ↦ Φ h * f₂ (rAct h x)) μG) :
    IsDoublingEigenform μG rAct Φ Zloc (f₁ + f₂) := by
  intro x
  unfold doublingConvOp
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (hint₁ x) (hint₂ x)]
  exact congrArg₂ Add.add (hf₁ x) (hf₂ x)

/-- Difference of two doubling eigenforms with the same eigenvalue `Zloc` under pointwise
`μG`-integrability (`\label{prop:us-lgz-eigenform-producers}`). -/
theorem IsDoublingEigenform.sub {X G : Type*} [MeasurableSpace G] {μG : Measure G}
    {rAct : G → X → X} {Φ : G → ℂ} {Zloc : ℂ} {f₁ f₂ : X → ℂ}
    (hf₁ : IsDoublingEigenform μG rAct Φ Zloc f₁)
    (hf₂ : IsDoublingEigenform μG rAct Φ Zloc f₂)
    (hint₁ : ∀ x : X, Integrable (fun h ↦ Φ h * f₁ (rAct h x)) μG)
    (hint₂ : ∀ x : X, Integrable (fun h ↦ Φ h * f₂ (rAct h x)) μG) :
    IsDoublingEigenform μG rAct Φ Zloc (f₁ - f₂) := by
  intro x
  unfold doublingConvOp
  simp_rw [Pi.sub_apply, mul_sub]
  rw [integral_sub (hint₁ x) (hint₂ x)]
  exact congrArg₂ Sub.sub (hf₁ x) (hf₂ x)

/-- **Piatetski-Shapiro–Rallis Global Eigenform Factorization**
(`\label{thm:us-lgz-psr-factorization}`): if `f₁` is a doubling convolution eigenform with
eigenvalue `Zloc`, then `globalDoublingZeta` factors unconditionally as
`Zloc * peterssonInner μX f₁ f₂`. -/
theorem globalDoublingZeta_eq_eigenvalue_mul_petersson {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G] (μX : Measure X) (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (Zloc : ℂ) (f₁ f₂ : X → ℂ)
    (heig : IsDoublingEigenform μG rAct Φ Zloc f₁) :
    globalDoublingZeta μX μG rAct Φ f₁ f₂ = Zloc * peterssonInner μX f₁ f₂ := by
  unfold globalDoublingZeta
  have hconv : doublingConvOp μG rAct Φ f₁ = fun x ↦ Zloc * f₁ x := by
    funext x
    exact heig x
  rw [hconv, peterssonInner_smul_left]

/-- **Matrix-Coefficient PSR Factorization** (`\label{thm:us-lgz-psr-factorization}`): under
`SFinite` measures and product integrability, the matrix-coefficient integral of a doubling
eigenform `f₁` against `f₂` equals `Zloc * peterssonInner μX f₁ f₂`. -/
theorem integral_matrixCoeff_eq_eigenvalue_mul_petersson {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G] (μX : Measure X) (μG : Measure G)
    [SFinite μX] [SFinite μG] (rAct : G → X → X) (Φ : G → ℂ) (Zloc : ℂ) (f₁ f₂ : X → ℂ)
    (heig : IsDoublingEigenform μG rAct Φ Zloc f₁)
    (hf : Integrable (fun p : X × G ↦ Φ p.2 * f₁ (rAct p.2 p.1) * conj (f₂ p.1))
      (μX.prod μG)) :
    ∫ h, Φ h * matrixCoeff μX rAct f₁ f₂ h ∂μG = Zloc * peterssonInner μX f₁ f₂ := by
  rw [← globalDoublingZeta_eq_integral_matrixCoeff μX μG rAct Φ f₁ f₂ hf]
  exact globalDoublingZeta_eq_eigenvalue_mul_petersson μX μG rAct Φ Zloc f₁ f₂ heig

/-- **Normalized Matrix-Coefficient Eigenvalue Formula** (`\label{thm:us-lgz-psr-factorization}`):
for a doubling eigenform `f₁` with `⟨f₁, f₁⟩_Pet ≠ 0`, integrating `Φ` against
`normalizedMatrixCoeff μX rAct f₁` recovers `Zloc`. -/
theorem localDoublingZeta_normalizedMatrixCoeff_eq {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G] (μX : Measure X) (μG : Measure G)
    [SFinite μX] [SFinite μG] (rAct : G → X → X) (Φ : G → ℂ) (Zloc : ℂ) (f₁ : X → ℂ)
    (heig : IsDoublingEigenform μG rAct Φ Zloc f₁)
    (hne : peterssonInner μX f₁ f₁ ≠ 0)
    (hf : Integrable (fun p : X × G ↦ Φ p.2 * f₁ (rAct p.2 p.1) * conj (f₁ p.1))
      (μX.prod μG)) :
    localDoublingZeta μG Φ (normalizedMatrixCoeff μX rAct f₁) = Zloc := by
  unfold localDoublingZeta normalizedMatrixCoeff
  have hdiv : ∀ h : G,
      Φ h * (matrixCoeff μX rAct f₁ f₁ h / peterssonInner μX f₁ f₁) =
        (Φ h * matrixCoeff μX rAct f₁ f₁ h) * (peterssonInner μX f₁ f₁)⁻¹ := by
    intro h
    rw [div_eq_mul_inv, mul_assoc]
  simp_rw [hdiv]
  rw [integral_mul_const,
    integral_matrixCoeff_eq_eigenvalue_mul_petersson μX μG rAct Φ Zloc f₁ f₁ heig hf,
    mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- **Binary Product Factorization of Local Doubling Zeta Integrals**
(`\label{thm:us-lgz-local-euler-factorization}`): on a product group `(G₁ × G₂, μ₁.prod μ₂)` with
`SFinite μ₁` and `SFinite μ₂`, factorized sections and factorized matrix coefficients yield the
product of the two factor zeta integrals. -/
theorem localZeta_prod_factorization {G₁ G₂ : Type*}
    [MeasurableSpace G₁] [MeasurableSpace G₂] (μ₁ : Measure G₁) (μ₂ : Measure G₂)
    [SFinite μ₁] [SFinite μ₂] (Φ : G₁ × G₂ → ℂ) (M : G₁ × G₂ → ℂ)
    (Φ₁ M₁ : G₁ → ℂ) (Φ₂ M₂ : G₂ → ℂ)
    (hΦ : ∀ p : G₁ × G₂, Φ p = Φ₁ p.1 * Φ₂ p.2)
    (hM : ∀ p : G₁ × G₂, M p = M₁ p.1 * M₂ p.2) :
    localDoublingZeta (μ₁.prod μ₂) Φ M =
      localDoublingZeta μ₁ Φ₁ M₁ * localDoublingZeta μ₂ Φ₂ M₂ := by
  unfold localDoublingZeta
  have hpoint : (fun p : G₁ × G₂ ↦ Φ p * M p) =
      fun p : G₁ × G₂ ↦ (Φ₁ p.1 * M₁ p.1) * (Φ₂ p.2 * M₂ p.2) := by
    funext p
    rw [hΦ p, hM p]
    ring
  rw [hpoint]
  exact integral_prod_mul (fun h₁ ↦ Φ₁ h₁ * M₁ h₁) (fun h₂ ↦ Φ₂ h₂ * M₂ h₂)

/-- **Finite-Type Euler Product Factorization of Local Zeta Integrals**
(`\label{thm:us-lgz-local-euler-factorization}`): over a finite index type `ι` of places with
`SigmaFinite` measures `μ v`, the product-measure zeta integral of tensor-product data equals the
product of the local zeta integrals. -/
theorem localZeta_fintype_pi_factorization {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ v, MeasurableSpace (G v)] (μ : ∀ v, Measure (G v)) [∀ v, SigmaFinite (μ v)]
    (Φ M : ∀ v, G v → ℂ) :
    localDoublingZeta (Measure.pi μ)
        (fun h ↦ ∏ v, Φ v (h v)) (fun h ↦ ∏ v, M v (h v)) =
      ∏ v, localDoublingZeta (μ v) (Φ v) (M v) := by
  unfold localDoublingZeta
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun v h_v ↦ Φ v h_v * M v h_v)

/-- **Finset-of-Places Euler Factorization of Local Zeta Integrals**
(`\label{thm:us-lgz-local-euler-factorization}`): for any `S : Finset ι` of places, integrating
the `S`-product section against the `S`-product matrix coefficient on `Measure.pi` over `↥S`
factors into `∏ v ∈ S, localDoublingZeta (μ v) (Φ v) (M v)`. -/
theorem localZeta_finset_pi_factorization {ι : Type*} {G : ι → Type*}
    [∀ v, MeasurableSpace (G v)] (S : Finset ι) (μ : ∀ v, Measure (G v))
    [∀ v, SigmaFinite (μ v)] (Φ M : ∀ v, G v → ℂ) :
    localDoublingZeta (Measure.pi (fun v : S ↦ μ v))
        (fun h ↦ ∏ v : S, Φ v (h v)) (fun h ↦ ∏ v : S, M v (h v)) =
      ∏ v ∈ S, localDoublingZeta (μ v) (Φ v) (M v) := by
  rw [localZeta_fintype_pi_factorization (fun v : S ↦ μ v)
    (fun v : S ↦ Φ v) (fun v : S ↦ M v)]
  exact Finset.prod_coe_sort S (fun v ↦ localDoublingZeta (μ v) (Φ v) (M v))

/-! ### 3. Siegel–Eisenstein Normalizing $L$-Products via `UnitaryShimura.VolumeFactor` -/

/-- The rank-`n` Siegel–Eisenstein normalizing Dirichlet $L$-product
`d_n^U(s) = ∏ j ∈ Icc 1 n, L(2s + j, ε_D^j)` (`\label{def:us-lgz-siegel-normalizer}`). -/
noncomputable def siegelNormalizerLProd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 n, UnitaryShimura.unitaryLFunc D hD j (2 * s + j)

/-- The rank-`n` completed archimedean-and-Dirichlet Siegel normalizing product
`d_n^*(s) = ∏ j ∈ Icc 1 n, volFactorA D hD j s` (`\label{def:us-lgz-siegel-normalizer}`). -/
noncomputable def completedSiegelNormalizer (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 n, UnitaryShimura.volFactorA D hD j s

/-- The normalized global doubling integral
`Z_n^*(s, Φ, f₁, f₂) = completedSiegelNormalizer D hD n s * globalDoublingZeta μX μG rAct Φ f₁ f₂`
(`\label{def:us-lgz-siegel-normalizer}`). -/
noncomputable def normalizedGlobalDoublingZeta (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) (s : ℂ)
    {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X)
    (Φ : G → ℂ) (f₁ f₂ : X → ℂ) : ℂ :=
  completedSiegelNormalizer D hD n s * globalDoublingZeta μX μG rAct Φ f₁ f₂

private lemma finset_Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Rank-`0` evaluation `siegelNormalizerLProd D hD 0 s = 1`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
@[scoped simp]
theorem siegelNormalizerLProd_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (s : ℂ) :
    siegelNormalizerLProd D hD 0 s = 1 := by
  unfold siegelNormalizerLProd
  simp

/-- Rank-step recurrence for `siegelNormalizerLProd`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
theorem siegelNormalizerLProd_succ (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) (s : ℂ) :
    siegelNormalizerLProd D hD (n + 1) s =
      siegelNormalizerLProd D hD n s *
        UnitaryShimura.unitaryLFunc D hD (n + 1) (2 * s + ((n + 1 : ℕ) : ℂ)) := by
  unfold siegelNormalizerLProd
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp
  rw [finset_Icc_one_succ, Finset.prod_insert hnotmem, mul_comm]

/-- Rank-`1` evaluation `siegelNormalizerLProd D hD 1 s = L(2s + 1, ε_D)`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
theorem siegelNormalizerLProd_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (s : ℂ) :
    have : NeZero D := UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    siegelNormalizerLProd D hD 1 s = (UnitaryShimura.quadChar D hD).LFunction (2 * s + 1) := by
  intro _
  have hstep := siegelNormalizerLProd_succ D hD 0 s
  simp only [Nat.zero_add, siegelNormalizerLProd_zero, one_mul, Nat.cast_one] at hstep
  rw [hstep, UnitaryShimura.unitaryLFunc_odd D hD odd_one]

/-- Rank-`2` evaluation `siegelNormalizerLProd D hD 2 s = L(2s + 1, ε_D) * ζ(2s + 2)`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
theorem siegelNormalizerLProd_two (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (s : ℂ) :
    have : NeZero D := UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    siegelNormalizerLProd D hD 2 s =
      (UnitaryShimura.quadChar D hD).LFunction (2 * s + 1) * riemannZeta (2 * s + 2) := by
  intro _
  have hstep := siegelNormalizerLProd_succ D hD 1 s
  rw [show 1 + 1 = 2 from rfl] at hstep
  rw [hstep, siegelNormalizerLProd_one D hD s,
    UnitaryShimura.unitaryLFunc_even D hD even_two, Nat.cast_ofNat]

/-- Rank-`0` evaluation `completedSiegelNormalizer D hD 0 s = 1`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
@[scoped simp]
theorem completedSiegelNormalizer_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (s : ℂ) :
    completedSiegelNormalizer D hD 0 s = 1 := by
  unfold completedSiegelNormalizer
  simp

/-- Rank-step recurrence for `completedSiegelNormalizer`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
theorem completedSiegelNormalizer_succ (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) (s : ℂ) :
    completedSiegelNormalizer D hD (n + 1) s =
      completedSiegelNormalizer D hD n s * UnitaryShimura.volFactorA D hD (n + 1) s := by
  unfold completedSiegelNormalizer
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp
  rw [finset_Icc_one_succ, Finset.prod_insert hnotmem, mul_comm]

/-- Archimedean-times-Dirichlet factorization of `completedSiegelNormalizer` into the discriminant
and Gamma product times `siegelNormalizerLProd` (`\label{lem:us-lgz-siegel-recurrence}`). -/
theorem completedSiegelNormalizer_eq_archProd_mul_LProd (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) (s : ℂ) :
    completedSiegelNormalizer D hD n s =
      (∏ j ∈ Finset.Icc 1 n,
        ((D : ℂ) ^ ((j : ℂ) / 2) * Complex.Gamma (s + j) /
          ((2 : ℂ) ^ j * (Real.pi : ℂ) ^ (s + j)))) *
        siegelNormalizerLProd D hD n s := by
  unfold completedSiegelNormalizer siegelNormalizerLProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [UnitaryShimura.volFactorA_def, div_mul_eq_mul_div]

/-- At rank `n = 2` and `s = 0`, `completedSiegelNormalizer D hD 2 0 = volFactorA D hD 1 0 * (D/24)`
(`\label{lem:us-lgz-siegel-recurrence}`). -/
theorem completedSiegelNormalizer_two_zero_eq (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    completedSiegelNormalizer D hD 2 0 =
      UnitaryShimura.volFactorA D hD 1 0 * ((D : ℂ) / 24) := by
  rw [completedSiegelNormalizer_succ D hD 1 0, completedSiegelNormalizer_succ D hD 0 0,
    completedSiegelNormalizer_zero, one_mul, UnitaryShimura.volFactorA_two_zero_eq D hD]

private lemma mul_re_pos_and_im_zero {z w : ℂ} (hz_re : 0 < z.re) (hz_im : z.im = 0)
    (hw_re : 0 < w.re) (hw_im : w.im = 0) :
    0 < (z * w).re ∧ (z * w).im = 0 := by
  constructor
  · rw [Complex.mul_re, hz_im, hw_im, mul_zero, sub_zero]
    exact mul_pos hz_re hw_re
  · rw [Complex.mul_im, hz_im, hw_im, mul_zero, zero_mul, add_zero]

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  rw [h, Complex.zero_re] at hz
  exact lt_irrefl 0 hz

private lemma unitaryLFunc_half_nat_pos (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    0 < (UnitaryShimura.unitaryLFunc D hD j (2 * ((m : ℂ) / 2) + j)).re ∧
      (UnitaryShimura.unitaryLFunc D hD j (2 * ((m : ℂ) / 2) + j)).im = 0 := by
  have : NeZero D := UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have harg : 2 * ((m : ℂ) / 2) + (j : ℂ) = ((m + j : ℕ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  rcases Nat.even_or_odd j with he | ho
  · rw [UnitaryShimura.unitaryLFunc_even D hD he]
    have hgt1 : 1 < m + j := by
      obtain ⟨r, rfl⟩ := he
      omega
    rw [zeta_nat_eq_tsum_of_gt_one hgt1]
    have htsum : (∑' r : ℕ, 1 / (r : ℂ) ^ (m + j)) =
        ((∑' r : ℕ, (1 : ℝ) / (r : ℝ) ^ (m + j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun r ↦ ?_
      push_cast
      rfl
    rw [htsum, Complex.ofReal_re, Complex.ofReal_im]
    have hsum : Summable (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ) ^ (m + j)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr hgt1
    exact ⟨hsum.tsum_pos (fun _ ↦ by positivity) 1 (by positivity), rfl⟩
  · rw [UnitaryShimura.unitaryLFunc_odd D hD ho]
    have hge1 : (1 : ℝ) ≤ ((m + j : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ m + j by omega)
    simpa only [Complex.ofReal_natCast] using
      UnitaryShimura.quadChar_LFunction_pos D hD hge1

private lemma volFactorA_half_nat_pos (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    0 < (UnitaryShimura.volFactorA D hD j ((m : ℂ) / 2)).re ∧
      (UnitaryShimura.volFactorA D hD j ((m : ℂ) / 2)).im = 0 := by
  have : NeZero D := UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hL := unitaryLFunc_half_nat_pos D hD m hj
  set sR : ℝ := (m : ℝ) / 2 + (j : ℝ)
  have hsR_pos : 0 < sR := by
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    positivity
  have hsC : ((m : ℂ) / 2) + (j : ℂ) = (sR : ℂ) := by
    simp only [sR]
    push_cast
    rfl
  have hD_cpow : (D : ℂ) ^ ((j : ℂ) / 2) = (((D : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast]
    have hexp : ((j : ℂ) / 2) = (((j : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hexp, ← Complex.ofReal_cpow (Nat.cast_nonneg D)]
  have hpi_cpow : (Real.pi : ℂ) ^ (sR : ℂ) = ((Real.pi ^ sR : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow Real.pi_pos.le]
  have hGamma : Complex.Gamma (sR : ℂ) = ((Real.Gamma sR : ℝ) : ℂ) :=
    Complex.Gamma_ofReal sR
  have hLeq : UnitaryShimura.unitaryLFunc D hD j (2 * ((m : ℂ) / 2) + j) =
      (((UnitaryShimura.unitaryLFunc D hD j (2 * ((m : ℂ) / 2) + j)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hL.2])
  have hval : UnitaryShimura.volFactorA D hD j ((m : ℂ) / 2) =
      (((D : ℝ) ^ ((j : ℝ) / 2) * Real.Gamma sR *
        (UnitaryShimura.unitaryLFunc D hD j (2 * ((m : ℂ) / 2) + j)).re /
        ((2 : ℝ) ^ j * Real.pi ^ sR) : ℝ) : ℂ) := by
    rw [UnitaryShimura.volFactorA_def, hsC, hD_cpow, hGamma, hpi_cpow, hLeq]
    push_cast
    rfl
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hGpos : 0 < Real.Gamma sR := Real.Gamma_pos_of_pos hsR_pos
  have hLpos : 0 < (UnitaryShimura.unitaryLFunc D hD j (2 * ((m : ℂ) / 2) + j)).re := hL.1
  have hpipos : 0 < Real.pi ^ sR := Real.rpow_pos_of_pos Real.pi_pos sR
  exact ⟨by positivity, rfl⟩

private lemma siegelNormalizerLProd_half_nat_re_pos_and_im_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    0 < (siegelNormalizerLProd D hD n ((m : ℂ) / 2)).re ∧
      (siegelNormalizerLProd D hD n ((m : ℂ) / 2)).im = 0 := by
  induction n with
  | zero =>
    rw [siegelNormalizerLProd_zero]
    exact ⟨by norm_num, by norm_num⟩
  | succ k ih =>
    rw [siegelNormalizerLProd_succ]
    have hfac := unitaryLFunc_half_nat_pos D hD m (j := k + 1) (by omega)
    exact mul_re_pos_and_im_zero ih.1 ih.2 hfac.1 hfac.2

private lemma completedSiegelNormalizer_half_nat_re_pos_and_im_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    0 < (completedSiegelNormalizer D hD n ((m : ℂ) / 2)).re ∧
      (completedSiegelNormalizer D hD n ((m : ℂ) / 2)).im = 0 := by
  induction n with
  | zero =>
    rw [completedSiegelNormalizer_zero]
    exact ⟨by norm_num, by norm_num⟩
  | succ k ih =>
    rw [completedSiegelNormalizer_succ]
    have hfac := volFactorA_half_nat_pos D hD m (j := k + 1) (by omega)
    exact mul_re_pos_and_im_zero ih.1 ih.2 hfac.1 hfac.2

/-- Imaginary part of `siegelNormalizerLProd` vanishes at every nonnegative half-integer `s = m/2`
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem siegelNormalizerLProd_half_nat_im_eq_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    (siegelNormalizerLProd D hD n ((m : ℂ) / 2)).im = 0 :=
  (siegelNormalizerLProd_half_nat_re_pos_and_im_zero D hD n m).2

/-- Real part of `siegelNormalizerLProd` is strictly positive at every nonnegative half-integer
`s = m/2` (`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem siegelNormalizerLProd_half_nat_re_pos (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    0 < (siegelNormalizerLProd D hD n ((m : ℂ) / 2)).re :=
  (siegelNormalizerLProd_half_nat_re_pos_and_im_zero D hD n m).1

/-- Nonvanishing of `siegelNormalizerLProd` at every nonnegative half-integer `s = m/2`
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem siegelNormalizerLProd_half_nat_ne_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    siegelNormalizerLProd D hD n ((m : ℂ) / 2) ≠ 0 :=
  ne_zero_of_re_pos (siegelNormalizerLProd_half_nat_re_pos D hD n m)

/-- At the critical boundary `s = 0`, `siegelNormalizerLProd D hD n 0` has zero imaginary part
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem siegelNormalizerLProd_zero_im_eq_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    (siegelNormalizerLProd D hD n 0).im = 0 := by
  simpa using siegelNormalizerLProd_half_nat_im_eq_zero D hD n 0

/-- At the critical boundary `s = 0`, `siegelNormalizerLProd D hD n 0` has strictly positive real
part (`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem siegelNormalizerLProd_zero_re_pos (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    0 < (siegelNormalizerLProd D hD n 0).re := by
  simpa using siegelNormalizerLProd_half_nat_re_pos D hD n 0

/-- Nonvanishing `siegelNormalizerLProd D hD n 0 ≠ 0` at `s = 0`
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem siegelNormalizerLProd_zero_ne_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    siegelNormalizerLProd D hD n 0 ≠ 0 :=
  ne_zero_of_re_pos (siegelNormalizerLProd_zero_re_pos D hD n)

/-- Imaginary part of `completedSiegelNormalizer` vanishes at every nonnegative half-integer
`s = m/2` (`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem completedSiegelNormalizer_half_nat_im_eq_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    (completedSiegelNormalizer D hD n ((m : ℂ) / 2)).im = 0 :=
  (completedSiegelNormalizer_half_nat_re_pos_and_im_zero D hD n m).2

/-- Real part of `completedSiegelNormalizer` is strictly positive at every nonnegative
half-integer `s = m/2` (`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem completedSiegelNormalizer_half_nat_re_pos (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    0 < (completedSiegelNormalizer D hD n ((m : ℂ) / 2)).re :=
  (completedSiegelNormalizer_half_nat_re_pos_and_im_zero D hD n m).1

/-- Nonvanishing of `completedSiegelNormalizer` at every nonnegative half-integer `s = m/2`
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem completedSiegelNormalizer_half_nat_ne_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ) :
    completedSiegelNormalizer D hD n ((m : ℂ) / 2) ≠ 0 :=
  ne_zero_of_re_pos (completedSiegelNormalizer_half_nat_re_pos D hD n m)

/-- At `s = 0`, `completedSiegelNormalizer D hD n 0` has zero imaginary part
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem completedSiegelNormalizer_zero_im_eq_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    (completedSiegelNormalizer D hD n 0).im = 0 := by
  simpa using completedSiegelNormalizer_half_nat_im_eq_zero D hD n 0

/-- At `s = 0`, `completedSiegelNormalizer D hD n 0` has strictly positive real part
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem completedSiegelNormalizer_zero_re_pos (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    0 < (completedSiegelNormalizer D hD n 0).re := by
  simpa using completedSiegelNormalizer_half_nat_re_pos D hD n 0

/-- Nonvanishing `completedSiegelNormalizer D hD n 0 ≠ 0` at `s = 0`
(`\label{thm:us-lgz-normalizer-positivity}`). -/
theorem completedSiegelNormalizer_zero_ne_zero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    completedSiegelNormalizer D hD n 0 ≠ 0 :=
  ne_zero_of_re_pos (completedSiegelNormalizer_zero_re_pos D hD n)

/-- **Positive Rationality of `completedSiegelNormalizer` at `s = 0`**
(`\label{thm:us-lgz-normalizer-positivity}`): for every rank `n : ℕ`, `d_n^*(0)` is the cast of a
strictly positive rational number. -/
theorem completedSiegelNormalizer_zero_rational (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    ∃ q : ℚ, 0 < q ∧ completedSiegelNormalizer D hD n 0 = (q : ℂ) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    simp [completedSiegelNormalizer_zero]
  | succ k ih =>
    obtain ⟨q₁, hq₁_pos, hq₁_eq⟩ := ih
    obtain ⟨q₂, hq₂_pos, hq₂_eq⟩ :=
      UnitaryShimura.volFactorA_zero_rational D hD (k := k + 1) (by omega)
    refine ⟨q₁ * q₂, mul_pos hq₁_pos hq₂_pos, ?_⟩
    rw [completedSiegelNormalizer_succ, hq₁_eq, hq₂_eq]
    push_cast
    rfl

/-- **Normalized Rallis Inner Product Factorization** (`\label{cor:us-lgz-normalized-rallis}`):
for a doubling eigenform `f₁` with eigenvalue `Zloc`, `normalizedGlobalDoublingZeta` factors as
`(completedSiegelNormalizer D hD n s * Zloc) * peterssonInner μX f₁ f₂`. -/
theorem normalizedGlobalDoublingZeta_eq_eigenvalue_mul_petersson (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) (s : ℂ)
    {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X)
    (Φ : G → ℂ) (Zloc : ℂ) (f₁ f₂ : X → ℂ)
    (heig : IsDoublingEigenform μG rAct Φ Zloc f₁) :
    normalizedGlobalDoublingZeta D hD n s μX μG rAct Φ f₁ f₂ =
      (completedSiegelNormalizer D hD n s * Zloc) * peterssonInner μX f₁ f₂ := by
  unfold normalizedGlobalDoublingZeta
  rw [globalDoublingZeta_eq_eigenvalue_mul_petersson μX μG rAct Φ Zloc f₁ f₂ heig, mul_assoc]

/-- **S-Adelic Rallis Inner Product Cancellation** (`\label{cor:us-lgz-normalized-rallis}`):
at any nonnegative half-integer `s = m/2`, when the unnormalized local-global eigenvalue equals
`(partialStdL / completedSiegelNormalizer D hD n (m/2)) * ramifiedZeta`, multiplying by
`completedSiegelNormalizer` cancels the denominator unconditionally. -/
theorem normalizedGlobalDoublingZeta_eq_partialL_mul_ramified_mul_petersson (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n m : ℕ)
    {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μX : Measure X) (μG : Measure G) (rAct : G → X → X)
    (Φ : G → ℂ) (Zloc partialStdL ramifiedZeta : ℂ) (f₁ f₂ : X → ℂ)
    (heig : IsDoublingEigenform μG rAct Φ Zloc f₁)
    (hZloc : Zloc =
      (partialStdL / completedSiegelNormalizer D hD n ((m : ℂ) / 2)) * ramifiedZeta) :
    normalizedGlobalDoublingZeta D hD n ((m : ℂ) / 2) μX μG rAct Φ f₁ f₂ =
      partialStdL * ramifiedZeta * peterssonInner μX f₁ f₂ := by
  rw [normalizedGlobalDoublingZeta_eq_eigenvalue_mul_petersson D hD n ((m : ℂ) / 2)
    μX μG rAct Φ Zloc f₁ f₂ heig, hZloc]
  have hne := completedSiegelNormalizer_half_nat_ne_zero D hD n m
  rw [← mul_assoc, mul_div_cancel₀ partialStdL hne]

/-! ### 4. Eisenstein Quadratic Witness ($D = 3, n = 2$) and Sharpness Counterexample -/

/-- `-3` is a negative fundamental discriminant, corresponding to the Eisenstein imaginary
quadratic field `ℚ(√(-3))` (`\label{ex:us-lgz-d3-witness}`). -/
theorem isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-(3 : ℕ) : ℤ) := by
  rw [Int.isFundamentalDiscr_def]
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro x hx
    omega
  · intro p hp hodd hdvd
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hmod := Nat.odd_iff.mp hodd
      omega
    have hsq : (9 : ℤ) ≤ (p : ℤ) ^ 2 := by
      have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      nlinarith
    have hdvd3 : (p : ℤ) ^ 2 ∣ 3 := dvd_neg.mp hdvd
    have hle3 : (p : ℤ) ^ 2 ≤ 3 := Int.le_of_dvd (by norm_num) hdvd3
    linarith

/-- The nontrivial sign character `χ_-(0) = 1, χ_-(1) = -1` on `Fin 2`
(`\label{ex:us-lgz-d3-witness}`). -/
def d3SignChar (a : Fin 2) : ℂ :=
  if a = 0 then 1 else -1

/-- The concrete test section `Φ₀(0) = 2, Φ₀(1) = -1` on `Fin 2`
(`\label{ex:us-lgz-d3-witness}`). -/
def d3TestSection (h : Fin 2) : ℂ :=
  if h = 0 then 2 else -1

private lemma d3SignChar_add (h x : Fin 2) :
    d3SignChar (x + h) = d3SignChar h * d3SignChar x := by
  fin_cases h
  · fin_cases x
    · simp [d3SignChar]
    · simp [d3SignChar]
  · fin_cases x
    · simp [d3SignChar]
    · simp [d3SignChar]

/-- Concrete unconditional producer showing `d3SignChar` is a doubling eigenform for
`d3TestSection` under counting measure on `Fin 2` with eigenvalue `3`
(`\label{ex:us-lgz-d3-witness}`). -/
theorem witness_d3_isDoublingEigenform :
    IsDoublingEigenform (Measure.count : Measure (Fin 2)) (fun h x : Fin 2 ↦ x + h)
      d3TestSection 3 d3SignChar := by
  have heig := isDoublingEigenform_of_character (Measure.count : Measure (Fin 2))
    (fun h x : Fin 2 ↦ x + h) d3TestSection d3SignChar d3SignChar d3SignChar_add
  have heval : (∫ h : Fin 2, d3TestSection h * d3SignChar h ∂Measure.count) = 3 := by
    rw [integral_count, Fin.sum_univ_two]
    unfold d3TestSection d3SignChar
    norm_num
  rwa [heval] at heig

/-- Second concrete unconditional producer showing the constant mode `fun _ : Fin 2 ↦ 1` is a
doubling eigenform for `d3TestSection` under counting measure on `Fin 2` with distinct eigenvalue
`1` (`\label{ex:us-lgz-d3-witness}`). -/
theorem witness_d3_const_isDoublingEigenform :
    IsDoublingEigenform (Measure.count : Measure (Fin 2)) (fun h x : Fin 2 ↦ x + h)
      d3TestSection 1 (fun _ : Fin 2 ↦ (1 : ℂ)) := by
  have heig := isDoublingEigenform_const (Measure.count : Measure (Fin 2))
    (fun h x : Fin 2 ↦ x + h) d3TestSection 1
  have heval : (∫ h : Fin 2, d3TestSection h ∂Measure.count) = 1 := by
    rw [integral_count, Fin.sum_univ_two]
    unfold d3TestSection
    norm_num
  rwa [heval] at heig

/-- Strict positivity of `(completedSiegelNormalizer 3 isFundamentalDiscr_neg_three 2 0).re`
at `D = 3, n = 2, s = 0` (`\label{ex:us-lgz-d3-witness}`). -/
theorem witness_d3_completedSiegelNormalizer_re_pos :
    0 < (completedSiegelNormalizer 3 isFundamentalDiscr_neg_three 2 0).re :=
  completedSiegelNormalizer_zero_re_pos 3 isFundamentalDiscr_neg_three 2

/-- Non-vacuity witness at `D = 3, n = 2, s = 0`: the normalized global doubling integral
evaluates to `6 * completedSiegelNormalizer 3 isFundamentalDiscr_neg_three 2 0 ≠ 0`
(`\label{ex:us-lgz-d3-witness}`). -/
theorem witness_d3_normalizedGlobalDoublingZeta_ne_zero :
    normalizedGlobalDoublingZeta 3 isFundamentalDiscr_neg_three 2 0
      (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2))
      (fun h x : Fin 2 ↦ x + h) d3TestSection d3SignChar d3SignChar ≠ 0 := by
  rw [normalizedGlobalDoublingZeta_eq_eigenvalue_mul_petersson 3 isFundamentalDiscr_neg_three
    2 0 Measure.count Measure.count (fun h x : Fin 2 ↦ x + h) d3TestSection 3
    d3SignChar d3SignChar witness_d3_isDoublingEigenform]
  have hpet : peterssonInner (Measure.count : Measure (Fin 2)) d3SignChar d3SignChar = 2 := by
    unfold peterssonInner d3SignChar
    rw [integral_count, Fin.sum_univ_two]
    norm_num
  rw [hpet]
  have hc_ne := completedSiegelNormalizer_zero_ne_zero 3 isFundamentalDiscr_neg_three 2
  refine mul_ne_zero ?_ (by norm_num)
  exact mul_ne_zero hc_ne (by norm_num)

/-- **Bilinear Multi-Eigenform Superposition Formula**
(`\label{prop:us-lgz-superposition-sharpness}`): on a sum `e₁ + e₂` of two doubling eigenforms
with eigenvalues `Z₁, Z₂`, `globalDoublingZeta` expands into the linear combination
`Z₁ * ⟨e₁, f₂⟩_Pet + Z₂ * ⟨e₂, f₂⟩_Pet`. -/
theorem globalDoublingZeta_add_eigenforms {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G] (μX : Measure X) (μG : Measure G)
    (rAct : G → X → X) (Φ : G → ℂ) (Z₁ Z₂ : ℂ) (e₁ e₂ f₂ : X → ℂ)
    (he₁ : IsDoublingEigenform μG rAct Φ Z₁ e₁)
    (he₂ : IsDoublingEigenform μG rAct Φ Z₂ e₂)
    (hG₁ : ∀ x : X, Integrable (fun h ↦ Φ h * e₁ (rAct h x)) μG)
    (hG₂ : ∀ x : X, Integrable (fun h ↦ Φ h * e₂ (rAct h x)) μG)
    (hX₁ : Integrable (fun x ↦ e₁ x * conj (f₂ x)) μX)
    (hX₂ : Integrable (fun x ↦ e₂ x * conj (f₂ x)) μX) :
    globalDoublingZeta μX μG rAct Φ (e₁ + e₂) f₂ =
      Z₁ * peterssonInner μX e₁ f₂ + Z₂ * peterssonInner μX e₂ f₂ := by
  unfold globalDoublingZeta
  have hconv : doublingConvOp μG rAct Φ (e₁ + e₂) =
      (fun x ↦ Z₁ * e₁ x) + (fun x ↦ Z₂ * e₂ x) := by
    funext x
    unfold doublingConvOp
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add (hG₁ x) (hG₂ x)]
    change doublingConvOp μG rAct Φ e₁ x + doublingConvOp μG rAct Φ e₂ x =
      Z₁ * e₁ x + Z₂ * e₂ x
    rw [he₁ x, he₂ x]
  have hint₁ : Integrable (fun x ↦ Z₁ * e₁ x * conj (f₂ x)) μX := by
    simpa only [mul_assoc] using hX₁.const_mul Z₁
  have hint₂ : Integrable (fun x ↦ Z₂ * e₂ x * conj (f₂ x)) μX := by
    simpa only [mul_assoc] using hX₂.const_mul Z₂
  rw [hconv, peterssonInner_add_left μX _ _ f₂ hint₁ hint₂,
    peterssonInner_smul_left, peterssonInner_smul_left]

/-- **Sharpness of Single-Eigenform Factorization** (`\label{prop:us-lgz-superposition-sharpness}`):
for any distinct eigenvalues `Z₁ ≠ Z₂`, there exist finite measures `μX, μG` on `Fin 2`, a
translation action `rAct`, a test section `Φ`, and orthogonal doubling eigenforms `e₁, e₂` with
eigenvalues `Z₁, Z₂` such that `e₁ + e₂` is not a doubling eigenform for any scalar `c`,
`⟨e₁ + e₂, e₁ - e₂⟩_Pet = 0`, and yet `globalDoublingZeta Φ (e₁ + e₂) (e₁ - e₂) = Z₁ - Z₂ ≠ 0`. -/
theorem exists_superposition_not_factorized (Z₁ Z₂ : ℂ) (hZ : Z₁ ≠ Z₂) :
    ∃ (μX μG : Measure (Fin 2)) (rAct : Fin 2 → Fin 2 → Fin 2)
      (Φ e₁ e₂ : Fin 2 → ℂ),
      IsDoublingEigenform μG rAct Φ Z₁ e₁ ∧
      IsDoublingEigenform μG rAct Φ Z₂ e₂ ∧
      peterssonInner μX e₁ e₂ = 0 ∧
      (∀ c : ℂ, ¬ IsDoublingEigenform μG rAct Φ c (e₁ + e₂)) ∧
      peterssonInner μX (e₁ + e₂) (e₁ - e₂) = 0 ∧
      globalDoublingZeta μX μG rAct Φ (e₁ + e₂) (e₁ - e₂) = Z₁ - Z₂ := by
  let μX : Measure (Fin 2) := (2⁻¹ : ℝ≥0) • Measure.count
  let μG : Measure (Fin 2) := Measure.count
  let rAct : Fin 2 → Fin 2 → Fin 2 := fun h x ↦ x + h
  let Φ : Fin 2 → ℂ := fun h ↦ if h = 0 then (Z₁ + Z₂) / 2 else (Z₁ - Z₂) / 2
  let e₁ : Fin 2 → ℂ := fun _ ↦ 1
  let e₂ : Fin 2 → ℂ := d3SignChar
  have he₁ : IsDoublingEigenform μG rAct Φ Z₁ e₁ := by
    intro x
    unfold doublingConvOp μG Φ e₁
    rw [integral_count, Fin.sum_univ_two]
    simp
    ring
  have he₂ : IsDoublingEigenform μG rAct Φ Z₂ e₂ := by
    have hchar := isDoublingEigenform_of_character μG rAct Φ d3SignChar d3SignChar d3SignChar_add
    have heval : (∫ h : Fin 2, Φ h * d3SignChar h ∂μG) = Z₂ := by
      unfold μG Φ d3SignChar
      rw [integral_count, Fin.sum_univ_two]
      simp
      ring
    rwa [heval] at hchar
  have horth : peterssonInner μX e₁ e₂ = 0 := by
    unfold peterssonInner μX e₁ e₂ d3SignChar
    rw [integral_smul_nnreal_measure, integral_count, Fin.sum_univ_two]
    simp
  have hlhs1 : doublingConvOp μG rAct Φ (e₁ + e₂) 1 = Z₁ - Z₂ := by
    unfold doublingConvOp μG rAct Φ e₁ e₂ d3SignChar
    rw [integral_count, Fin.sum_univ_two]
    rw [show (1 : Fin 2) + 0 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl]
    simp
    ring
  have hnot_eig : ∀ c : ℂ, ¬ IsDoublingEigenform μG rAct Φ c (e₁ + e₂) := by
    intro c hc
    have h1 := hc 1
    have hrhs : c * (e₁ + e₂) 1 = 0 := by
      unfold e₁ e₂ d3SignChar
      simp
    rw [hlhs1, hrhs] at h1
    exact sub_ne_zero.mpr hZ h1
  have hpet_zero : peterssonInner μX (e₁ + e₂) (e₁ - e₂) = 0 := by
    unfold peterssonInner μX e₁ e₂ d3SignChar
    rw [integral_smul_nnreal_measure, integral_count, Fin.sum_univ_two]
    simp
  have hzeta : globalDoublingZeta μX μG rAct Φ (e₁ + e₂) (e₁ - e₂) = Z₁ - Z₂ := by
    unfold globalDoublingZeta peterssonInner μX
    rw [integral_smul_nnreal_measure, integral_count, Fin.sum_univ_two, hlhs1]
    unfold e₁ e₂ d3SignChar
    simp [NNReal.smul_def, Complex.real_smul]
    ring
  exact ⟨μX, μG, rAct, Φ, e₁, e₂, he₁, he₂, horth, hnot_eig, hpet_zero, hzeta⟩

end UnitaryShimura.DoublingPullback.LocalGlobalZeta
