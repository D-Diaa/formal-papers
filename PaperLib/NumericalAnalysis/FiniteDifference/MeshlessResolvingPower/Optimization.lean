module

public import PaperLib.NumericalAnalysis.FiniteDifference.MeshlessResolvingPower.Symbol
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Quadratic $L^2$ Resolving Power Optimisation, Exponential Independence, and Filter Systems

Quadratic $L^2(\mu)$ multi-kernel blending optimisation, Fourier exponential linear independence
and strict convexity on Euclidean wavenumber balls, and closed-form two-wavenumber multi-kernel
filter systems for explicit collocated meshless differential operators:

1. **Quadratic $L^2$ resolving power functional (`resolvingError`, `optimalBlendCoeff`)**:
   the affine-combination squared $L^2(\mu)$ resolving error functional
   $E_{\mu}(T, S_1, S_2; c)$, its exact quadratic expansion $A c^2 - 2 B c + C$, strict global
   minimality and uniqueness at $c^* = B / A$ when $A > 0$, and comparison against single-kernel
   errors at $c = 0$ and $c = 1$.
2. **Exponential linear independence and strict convexity on wavenumber balls**:
   $\mathbb{C}$-linear independence of $\boldsymbol{k} \mapsto e^{i\langle \boldsymbol{k},
   x_j - x_0 \rangle} - 1$ on any nonempty open wavenumber ball $B(0, k_M) \subset \mathbb{R}^d$
   ($d \ge 1$) for injective stencils avoiding $x_0$, symbol separation for distinct weights
   $w_1 \ne w_2$, positivity of $A = \|S_1 - S_2\|_{L^2(\overline{B}(0, k_M))}^2 > 0$, and
   unique global minimizers of the $L^2$ resolving power error for continuous gradient and
   Laplacian targets.
3. **Two-wavenumber multi-kernel filter system (`IsMKFilterResponse`, `mkFilterKappa`,
   `mkFilterBlend`)**: closed-form Cramer solution and uniqueness for the coupled scaling and
   blending system $\kappa (c \hat{H}_r + (1 - c) \overline{H}_r) = \lambda_r$ ($r = 1, 2$).
4. **Non-vacuity and sharpness witnesses (private)**: an explicit two-node stencil in $\mathbb{R}^2$
   on $\overline{B}(0, 1)$ exhibiting $A > 0$, $c^* \in (0, 1)$, and strict error reduction over
   both single kernels, together with an explicit asymmetric two-wavenumber filter system witness.

## Main declarations

* **Quadratic $L^2$ optimization**: `PaperLib.NumericalAnalysis.resolvingError`,
  `PaperLib.NumericalAnalysis.resolvingError_def`,
  `PaperLib.NumericalAnalysis.resolvingError_nonneg`,
  `PaperLib.NumericalAnalysis.resolvingError_zero`,
  `PaperLib.NumericalAnalysis.resolvingError_one`,
  `PaperLib.NumericalAnalysis.resolvingQuadA`, `PaperLib.NumericalAnalysis.resolvingQuadB`,
  `PaperLib.NumericalAnalysis.resolvingQuadC`, `PaperLib.NumericalAnalysis.optimalBlendCoeff`,
  `PaperLib.NumericalAnalysis.resolvingError_eq_quadratic`,
  `PaperLib.NumericalAnalysis.resolvingError_optimalBlendCoeff_lt`,
  `PaperLib.NumericalAnalysis.existsUnique_isMinOn_resolvingError`,
  `PaperLib.NumericalAnalysis.resolvingError_optimalBlendCoeff_le_min`.
* **Exponential independence & strict convexity**:
  `PaperLib.NumericalAnalysis.cexp_inner_sub_one_linearIndependent`,
  `PaperLib.NumericalAnalysis.gradSymbol_ne_on_ball`,
  `PaperLib.NumericalAnalysis.lapSymbol_ne_on_ball`,
  `PaperLib.NumericalAnalysis.continuous_gradSymbol`,
  `PaperLib.NumericalAnalysis.continuous_lapSymbol`,
  `PaperLib.NumericalAnalysis.resolvingQuadA_gradSymbol_pos`,
  `PaperLib.NumericalAnalysis.resolvingQuadA_lapSymbol_pos`,
  `PaperLib.NumericalAnalysis.existsUnique_min_resolvingError_gradSymbol`,
  `PaperLib.NumericalAnalysis.existsUnique_min_resolvingError_lapSymbol`.
* **Two-wavenumber filter system**: `PaperLib.NumericalAnalysis.IsMKFilterResponse`,
  `PaperLib.NumericalAnalysis.isMKFilterResponse_def`,
  `PaperLib.NumericalAnalysis.isMKFilterResponse_iff`,
  `PaperLib.NumericalAnalysis.mkFilterDet`, `PaperLib.NumericalAnalysis.mkFilterSum`,
  `PaperLib.NumericalAnalysis.mkFilterKappa`, `PaperLib.NumericalAnalysis.mkFilterBlend`,
  `PaperLib.NumericalAnalysis.isMKFilterResponse_mkFilter`,
  `PaperLib.NumericalAnalysis.existsUnique_isMKFilterResponse`.
-/

public section

open Set Filter Function MeasureTheory
open scoped InnerProductSpace Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Quadratic $L^2$ Resolving Power Error Functional -/

section QuadraticOptimization

variable {α : Type*} [MeasurableSpace α]

/-- Affine-combination squared $L^2(\mu)$ resolving power error functional
$E_{\mu}(T, S_1, S_2; c) = \int \|T(\boldsymbol{k}) - (c S_1(\boldsymbol{k}) +
(1 - c) S_2(\boldsymbol{k}))\|^2 \,\mathrm{d}\mu(\boldsymbol{k})$. -/
noncomputable def resolvingError (μ : Measure α) (T S₁ S₂ : α → ℂ) (c : ℝ) : ℝ :=
  ∫ k, ‖T k - ((c : ℂ) * S₁ k + ((1 - c : ℝ) : ℂ) * S₂ k)‖ ^ 2 ∂μ

/-- Definitional expansion of `PaperLib.NumericalAnalysis.resolvingError`. -/
theorem resolvingError_def (μ : Measure α) (T S₁ S₂ : α → ℂ) (c : ℝ) :
    resolvingError μ T S₁ S₂ c =
      ∫ k, ‖T k - ((c : ℂ) * S₁ k + ((1 - c : ℝ) : ℂ) * S₂ k)‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of the squared $L^2(\mu)$ resolving power error functional. -/
theorem resolvingError_nonneg (μ : Measure α) (T S₁ S₂ : α → ℂ) (c : ℝ) :
    0 ≤ resolvingError μ T S₁ S₂ c :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- At $c = 0$, `resolvingError` reduces to the squared $L^2(\mu)$ error of $S_2$. -/
@[simp, grind =]
theorem resolvingError_zero (μ : Measure α) (T S₁ S₂ : α → ℂ) :
    resolvingError μ T S₁ S₂ 0 = ∫ k, ‖T k - S₂ k‖ ^ 2 ∂μ := by
  simp [resolvingError_def]

/-- At $c = 1$, `resolvingError` reduces to the squared $L^2(\mu)$ error of $S_1$. -/
@[simp, grind =]
theorem resolvingError_one (μ : Measure α) (T S₁ S₂ : α → ℂ) :
    resolvingError μ T S₁ S₂ 1 = ∫ k, ‖T k - S₁ k‖ ^ 2 ∂μ := by
  simp [resolvingError_def]

/-- Leading quadratic coefficient
$A = \int \|S_1(\boldsymbol{k}) - S_2(\boldsymbol{k})\|^2 \,\mathrm{d}\mu(\boldsymbol{k})$. -/
noncomputable def resolvingQuadA (μ : Measure α) (S₁ S₂ : α → ℂ) : ℝ :=
  ∫ k, ‖S₁ k - S₂ k‖ ^ 2 ∂μ

/-- Definitional expansion of `PaperLib.NumericalAnalysis.resolvingQuadA`. -/
theorem resolvingQuadA_def (μ : Measure α) (S₁ S₂ : α → ℂ) :
    resolvingQuadA μ S₁ S₂ = ∫ k, ‖S₁ k - S₂ k‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `PaperLib.NumericalAnalysis.resolvingQuadA`. -/
theorem resolvingQuadA_nonneg (μ : Measure α) (S₁ S₂ : α → ℂ) :
    0 ≤ resolvingQuadA μ S₁ S₂ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Cross inner-product coefficient $B = \int \langle T(\boldsymbol{k}) - S_2(\boldsymbol{k}),
S_1(\boldsymbol{k}) - S_2(\boldsymbol{k}) \rangle_{\mathbb{R}} \,\mathrm{d}\mu(\boldsymbol{k})$. -/
noncomputable def resolvingQuadB (μ : Measure α) (T S₁ S₂ : α → ℂ) : ℝ :=
  ∫ k, inner ℝ (T k - S₂ k) (S₁ k - S₂ k) ∂μ

/-- Definitional expansion of `PaperLib.NumericalAnalysis.resolvingQuadB`. -/
theorem resolvingQuadB_def (μ : Measure α) (T S₁ S₂ : α → ℂ) :
    resolvingQuadB μ T S₁ S₂ = ∫ k, inner ℝ (T k - S₂ k) (S₁ k - S₂ k) ∂μ := by rfl

/-- Constant quadratic coefficient
$C = \int \|T(\boldsymbol{k}) - S_2(\boldsymbol{k})\|^2 \,\mathrm{d}\mu(\boldsymbol{k})$. -/
noncomputable def resolvingQuadC (μ : Measure α) (T S₂ : α → ℂ) : ℝ :=
  ∫ k, ‖T k - S₂ k‖ ^ 2 ∂μ

/-- Definitional expansion of `PaperLib.NumericalAnalysis.resolvingQuadC`. -/
theorem resolvingQuadC_def (μ : Measure α) (T S₂ : α → ℂ) :
    resolvingQuadC μ T S₂ = ∫ k, ‖T k - S₂ k‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `PaperLib.NumericalAnalysis.resolvingQuadC`. -/
theorem resolvingQuadC_nonneg (μ : Measure α) (T S₂ : α → ℂ) :
    0 ≤ resolvingQuadC μ T S₂ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Optimal affine blending coefficient $c^* = B / A$ minimizing $E_{\mu}(T, S_1, S_2; c)$
when $A > 0$. -/
noncomputable def optimalBlendCoeff (μ : Measure α) (T S₁ S₂ : α → ℂ) : ℝ :=
  resolvingQuadB μ T S₁ S₂ / resolvingQuadA μ S₁ S₂

/-- Definitional expansion of `PaperLib.NumericalAnalysis.optimalBlendCoeff`. -/
theorem optimalBlendCoeff_def (μ : Measure α) (T S₁ S₂ : α → ℂ) :
    optimalBlendCoeff μ T S₁ S₂ = resolvingQuadB μ T S₁ S₂ / resolvingQuadA μ S₁ S₂ := by rfl

private lemma integrable_inner_of_integrable_norm_sq {μ : Measure α} {u v : α → ℂ}
    (hu_int : Integrable (fun k ↦ ‖u k‖ ^ 2) μ)
    (hv_int : Integrable (fun k ↦ ‖v k‖ ^ 2) μ)
    (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ) :
    Integrable (fun k ↦ inner ℝ (u k) (v k)) μ := by
  refine (hu_int.add hv_int).mono'
    (continuous_inner.comp_aestronglyMeasurable (hu_meas.prodMk hv_meas)) ?_
  refine Eventually.of_forall fun k ↦ ?_
  have hcs : |inner ℝ (u k) (v k)| ≤ ‖u k‖ * ‖v k‖ := abs_real_inner_le_norm (u k) (v k)
  have hamgm : ‖u k‖ * ‖v k‖ ≤ ‖u k‖ ^ 2 + ‖v k‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u k‖ - ‖v k‖), norm_nonneg (u k), norm_nonneg (v k)]
  simpa [Real.norm_eq_abs] using hcs.trans hamgm

/-- Exact quadratic polynomial expansion of the $L^2(\mu)$ resolving power error functional:
$E_{\mu}(T, S_1, S_2; c) = A c^2 - 2 B c + C$. -/
theorem resolvingError_eq_quadratic (μ : Measure α) (T S₁ S₂ : α → ℂ) (c : ℝ)
    (hT_int : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2) μ)
    (hS_int : Integrable (fun k ↦ ‖S₁ k - S₂ k‖ ^ 2) μ)
    (hT_meas : AEStronglyMeasurable (fun k ↦ T k - S₂ k) μ)
    (hS_meas : AEStronglyMeasurable (fun k ↦ S₁ k - S₂ k) μ) :
    resolvingError μ T S₁ S₂ c =
      resolvingQuadA μ S₁ S₂ * c ^ 2 - 2 * resolvingQuadB μ T S₁ S₂ * c +
        resolvingQuadC μ T S₂ := by
  have hB_int : Integrable (fun k ↦ inner ℝ (T k - S₂ k) (S₁ k - S₂ k)) μ :=
    integrable_inner_of_integrable_norm_sq hT_int hS_int hT_meas hS_meas
  have hpt : ∀ k : α,
      ‖T k - ((c : ℂ) * S₁ k + ((1 - c : ℝ) : ℂ) * S₂ k)‖ ^ 2 =
        ‖T k - S₂ k‖ ^ 2 - (2 * c) * inner ℝ (T k - S₂ k) (S₁ k - S₂ k) +
          c ^ 2 * ‖S₁ k - S₂ k‖ ^ 2 := fun k ↦ by
    have hdiff : T k - ((c : ℂ) * S₁ k + ((1 - c : ℝ) : ℂ) * S₂ k) =
        (T k - S₂ k) - c • (S₁ k - S₂ k) := by
      rw [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [resolvingError_def, integral_congr_ae (Eventually.of_forall hpt)]
  have h1 : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2 -
      (2 * c) * inner ℝ (T k - S₂ k) (S₁ k - S₂ k)) μ :=
    hT_int.sub (hB_int.const_mul (2 * c))
  have h2 : Integrable (fun k ↦ c ^ 2 * ‖S₁ k - S₂ k‖ ^ 2) μ := hS_int.const_mul (c ^ 2)
  rw [integral_add h1 h2, integral_sub hT_int (hB_int.const_mul (2 * c)),
    integral_const_mul (2 * c), integral_const_mul (c ^ 2),
    ← resolvingQuadA_def μ S₁ S₂, ← resolvingQuadB_def μ T S₁ S₂,
    ← resolvingQuadC_def μ T S₂]
  ring

/-- Strict global optimality of $c^* = B / A$: whenever $A > 0$, every $c \ne c^*$ satisfies
$E_{\mu}(T, S_1, S_2; c^*) < E_{\mu}(T, S_1, S_2; c)$. -/
theorem resolvingError_optimalBlendCoeff_lt (μ : Measure α) (T S₁ S₂ : α → ℂ)
    (hT_int : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2) μ)
    (hS_int : Integrable (fun k ↦ ‖S₁ k - S₂ k‖ ^ 2) μ)
    (hT_meas : AEStronglyMeasurable (fun k ↦ T k - S₂ k) μ)
    (hS_meas : AEStronglyMeasurable (fun k ↦ S₁ k - S₂ k) μ)
    (hA : 0 < resolvingQuadA μ S₁ S₂)
    {c : ℝ} (hc : c ≠ optimalBlendCoeff μ T S₁ S₂) :
    resolvingError μ T S₁ S₂ (optimalBlendCoeff μ T S₁ S₂) < resolvingError μ T S₁ S₂ c := by
  rw [resolvingError_eq_quadratic μ T S₁ S₂ _ hT_int hS_int hT_meas hS_meas,
    resolvingError_eq_quadratic μ T S₁ S₂ c hT_int hS_int hT_meas hS_meas]
  have hAne : resolvingQuadA μ S₁ S₂ ≠ 0 := hA.ne'
  have hsq : 0 < (c - optimalBlendCoeff μ T S₁ S₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
  have hmul : 0 < resolvingQuadA μ S₁ S₂ * (c - optimalBlendCoeff μ T S₁ S₂) ^ 2 :=
    mul_pos hA hsq
  have hid :
      (resolvingQuadA μ S₁ S₂ * c ^ 2 - 2 * resolvingQuadB μ T S₁ S₂ * c +
          resolvingQuadC μ T S₂) -
        (resolvingQuadA μ S₁ S₂ * (optimalBlendCoeff μ T S₁ S₂) ^ 2 -
          2 * resolvingQuadB μ T S₁ S₂ * optimalBlendCoeff μ T S₁ S₂ +
            resolvingQuadC μ T S₂) =
        resolvingQuadA μ S₁ S₂ * (c - optimalBlendCoeff μ T S₁ S₂) ^ 2 := by
    rw [optimalBlendCoeff_def]; field_simp; ring
  linarith

/-- Existence and uniqueness of the global minimizer of $c \mapsto E_{\mu}(T, S_1, S_2; c)$
over $\mathbb{R}$ when $A > 0$. -/
theorem existsUnique_isMinOn_resolvingError (μ : Measure α) (T S₁ S₂ : α → ℂ)
    (hT_int : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2) μ)
    (hS_int : Integrable (fun k ↦ ‖S₁ k - S₂ k‖ ^ 2) μ)
    (hT_meas : AEStronglyMeasurable (fun k ↦ T k - S₂ k) μ)
    (hS_meas : AEStronglyMeasurable (fun k ↦ S₁ k - S₂ k) μ)
    (hA : 0 < resolvingQuadA μ S₁ S₂) :
    ∃! cStar : ℝ, ∀ c : ℝ,
      resolvingError μ T S₁ S₂ cStar ≤ resolvingError μ T S₁ S₂ c := by
  refine ⟨optimalBlendCoeff μ T S₁ S₂, fun c ↦ ?_, fun cStar hcStar ↦ ?_⟩
  · rcases eq_or_ne c (optimalBlendCoeff μ T S₁ S₂) with rfl | hc
    · exact le_rfl
    · exact (resolvingError_optimalBlendCoeff_lt μ T S₁ S₂ hT_int hS_int hT_meas hS_meas hA hc).le
  · by_contra hne
    have hlt :=
      resolvingError_optimalBlendCoeff_lt μ T S₁ S₂ hT_int hS_int hT_meas hS_meas hA hne
    have hle := hcStar (optimalBlendCoeff μ T S₁ S₂)
    linarith

/-- The optimal blend coefficient never increases the $L^2(\mu)$ resolving power error relative to
either single kernel ($c = 0$ or $c = 1$). -/
theorem resolvingError_optimalBlendCoeff_le_min (μ : Measure α) (T S₁ S₂ : α → ℂ)
    (hT_int : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2) μ)
    (hS_int : Integrable (fun k ↦ ‖S₁ k - S₂ k‖ ^ 2) μ)
    (hT_meas : AEStronglyMeasurable (fun k ↦ T k - S₂ k) μ)
    (hS_meas : AEStronglyMeasurable (fun k ↦ S₁ k - S₂ k) μ)
    (hA : 0 < resolvingQuadA μ S₁ S₂) :
    resolvingError μ T S₁ S₂ (optimalBlendCoeff μ T S₁ S₂) ≤
      min (resolvingError μ T S₁ S₂ 0) (resolvingError μ T S₁ S₂ 1) := by
  refine le_min ?_ ?_
  · rcases eq_or_ne (0 : ℝ) (optimalBlendCoeff μ T S₁ S₂) with h0 | h0
    · rw [h0]
    · exact (resolvingError_optimalBlendCoeff_lt μ T S₁ S₂ hT_int hS_int hT_meas hS_meas hA h0).le
  · rcases eq_or_ne (1 : ℝ) (optimalBlendCoeff μ T S₁ S₂) with h1 | h1
    · rw [h1]
    · exact (resolvingError_optimalBlendCoeff_lt μ T S₁ S₂ hT_int hS_int hT_meas hS_meas hA h1).le

end QuadraticOptimization

/-! ### 2. Exponential Linear Independence and Strict Convexity on Wavenumber Balls -/

section ExponentialIndependence

private lemma exists_inner_ne_zero_of_finset {d : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : ∀ v ∈ V, v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin d), ∀ v ∈ V, inner ℝ u v ≠ 0 := by
  let p : EuclideanSpace ℝ (Fin d) → Polynomial ℝ := fun v ↦
    ∑ i : Fin d, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  have hp_ne : ∀ v ∈ V, p v ≠ 0 := fun v hv ↦ by
    have hv0 : v ≠ 0 := hV v hv
    have hcoord : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (by ext i; exact h i)
    obtain ⟨i, hi⟩ := hcoord
    intro hzero
    have hcoeff : (p v).coeff i = 0 := by rw [hzero]; simp
    have hval : (p v).coeff i = v i := by
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp only [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact False.elim (hji (Fin.ext h.symm))
        · rfl
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))
    exact hi (hval ▸ hcoeff)
  let P : Polynomial ℝ := ∏ v ∈ V, p v
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have hr_eval : P.eval r ≠ 0 := by
    intro hev
    exact hr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hev))
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ r ^ (i : ℕ)), fun v hv hinner ↦ hr_eval ?_⟩
  have hpeval : (p v).eval r = inner ℝ (WithLp.toLp 2 (fun i : Fin d ↦ r ^ (i : ℕ))) v := by
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hv (hpeval.trans hinner)

private lemma hasDerivAt_cexp_const_mul_ofReal (a : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (a * (r : ℂ)))
      (a * Complex.exp (a * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ a * (r : ℂ)) a t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul a
  simpa [mul_comm] using h1.cexp

private lemma iteratedDeriv_cexp_const_mul_ofReal (n : ℕ) (a : ℂ) :
    iteratedDeriv n (fun r : ℝ ↦ Complex.exp (a * (r : ℂ))) =
      fun r : ℝ ↦ a ^ n * Complex.exp (a * (r : ℂ)) := by
  induction n with
  | zero => ext r; simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun r : ℝ ↦ Complex.exp (a * (r : ℂ))) =
        fun r : ℝ ↦ a * Complex.exp (a * (r : ℂ)) :=
      funext fun r ↦ (hasDerivAt_cexp_const_mul_ofReal a r).deriv
    rw [hderiv]
    ext r
    rw [iteratedDeriv_const_mul_field, ih, pow_succ', mul_assoc]

/-- **Exponential linear independence on wavenumber balls**: for $d \in \mathbb{N}$, $k_M > 0$,
and an injective stencil $x : \iota \to \mathbb{R}^d$ with $x_j \ne x_0$ for all $j$, the
functions $\boldsymbol{k} \mapsto e^{i\langle \boldsymbol{k}, x_j - x_0 \rangle} - 1$ ($j \in
\iota$) are $\mathbb{C}$-linearly independent on the open ball $B(0, k_M)$. -/
theorem cexp_inner_sub_one_linearIndependent {d : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin d)} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀) :
    LinearIndependent ℂ (fun (j : ι) (k : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM) ↦
      Complex.exp (Complex.I * (inner ℝ k.1 (x j - x₀) : ℂ)) - 1) := by
  classical
  let f : ι → Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM → ℂ := fun j k ↦
    Complex.exp (Complex.I * (inner ℝ k.1 (x j - x₀) : ℂ)) - 1
  rw [linearIndependent_iff]
  intro g hg
  let s : Finset ι := g.support
  let V : Finset (EuclideanSpace ℝ (Fin d)) :=
    s.image (fun j ↦ x j - x₀) ∪ s.offDiag.image (fun jl ↦ x jl.1 - x jl.2)
  have hV : ∀ v ∈ V, v ≠ 0 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv1
      exact sub_ne_zero.mpr (hx₀ j)
    · obtain ⟨⟨j, l⟩, hjl, rfl⟩ := Finset.mem_image.mp hv2
      exact sub_ne_zero.mpr (hx.ne (Finset.mem_offDiag.mp hjl).2.2)
  obtain ⟨u, hu⟩ := exists_inner_ne_zero_of_finset V hV
  have hu_nz : ∀ j ∈ s, inner ℝ u (x j - x₀) ≠ 0 := fun j hj ↦
    hu (x j - x₀) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
  have hu_inj : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → inner ℝ u (x j - x₀) ≠ inner ℝ u (x l - x₀) :=
    fun j hj l hl hjl heq ↦ by
      have hmem : x j - x l ∈ V :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, l),
          Finset.mem_offDiag.mpr ⟨hj, hl, hjl⟩, rfl⟩)
      apply hu (x j - x l) hmem
      rw [show x j - x l = (x j - x₀) - (x l - x₀) by abel, inner_sub_right, heq, sub_self]
  let δ : ℝ := kM / (‖u‖ + 1)
  have hδ : 0 < δ := div_pos hkM (by positivity)
  have hball : ∀ t ∈ Ioo (-δ) δ, t • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖u‖ ≤ |t| * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < δ * (‖u‖ + 1) := mul_lt_mul_of_pos_right (abs_lt.mpr ht) (by positivity)
      _ = kM := div_mul_cancel₀ kM (by positivity)
  let α : ι → ℂ := fun j ↦ Complex.I * (inner ℝ u (x j - x₀) : ℂ)
  let F : ℝ → ℂ := fun t ↦ ∑ j ∈ s, g j * (Complex.exp (α j * (t : ℂ)) - 1)
  have hF_zero : ∀ t ∈ Ioo (-δ) δ, F t = 0 := fun t ht ↦ by
    have hcomb := congrFun hg ⟨t • u, hball t ht⟩
    simpa [F, f, α, Finsupp.linearCombination_apply, Finsupp.sum, s, real_inner_smul_left,
      mul_assoc, mul_left_comm, mul_comm] using hcomb
  have hF_ev : F =ᶠ[𝓝 (0 : ℝ)] 0 :=
    Eventually.mono (Ioo_mem_nhds (by linarith) hδ) hF_zero
  have hderivF : deriv F = fun t : ℝ ↦ ∑ j ∈ s, (g j * α j) * Complex.exp (α j * (t : ℂ)) := by
    ext t
    have hsum : HasDerivAt F (∑ j ∈ s, (g j * α j) * Complex.exp (α j * (t : ℂ))) t := by
      have hterm : ∀ j ∈ s, HasDerivAt (fun r : ℝ ↦ g j * (Complex.exp (α j * (r : ℂ)) - 1))
          ((g j * α j) * Complex.exp (α j * (t : ℂ))) t := fun j _ ↦ by
        simpa [mul_assoc] using ((hasDerivAt_cexp_const_mul_ofReal (α j) t).sub_const 1).const_mul
          (g j)
      convert HasDerivAt.sum hterm
      ext r
      simp [F]
    exact hsum.deriv
  have hmoment : ∀ n : ℕ, ∑ j ∈ s, (g j * α j) * (α j) ^ n = 0 := fun n ↦ by
    have h0 : iteratedDeriv (n + 1) F 0 = 0 := by
      rw [hF_ev.iteratedDeriv_eq (n + 1)]
      simp
    rw [iteratedDeriv_succ', hderivF] at h0
    have hcd : ∀ j ∈ s, ContDiffAt ℝ n
        (fun t : ℝ ↦ (g j * α j) * Complex.exp (α j * (t : ℂ))) 0 := fun j _ ↦ by
      have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ α j * (t : ℂ)) :=
        contDiff_const.mul Complex.ofRealCLM.contDiff
      exact ((contDiff_const.mul (Complex.contDiff_exp.comp hlin)).of_le le_top).contDiffAt
    rw [iteratedDeriv_fun_sum hcd] at h0
    have hterm_eq : ∀ j ∈ s,
        iteratedDeriv n (fun t : ℝ ↦ (g j * α j) * Complex.exp (α j * (t : ℂ))) 0 =
          (g j * α j) * (α j) ^ n := fun j _ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul_ofReal]
      simp
    rwa [Finset.sum_congr rfl hterm_eq] at h0
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let v : Fin s.card → ℂ := fun i ↦ g (e i) * α (e i)
  let nodes : Fin s.card → ℂ := fun i ↦ α (e i)
  have hnodes_inj : Function.Injective nodes := fun i₁ i₂ heq ↦ by
    have heq' : inner ℝ u (x (e i₁) - x₀) = inner ℝ u (x (e i₂) - x₀) := by
      have h1 : (inner ℝ u (x (e i₁) - x₀) : ℂ) = (inner ℝ u (x (e i₂) - x₀) : ℂ) :=
        mul_left_cancel₀ Complex.I_ne_zero heq
      exact Complex.ofReal_inj.mp h1
    have h_eq_sub : e i₁ = e i₂ := by
      by_contra hne
      have hne' : (e i₁ : ι) ≠ (e i₂ : ι) := fun h ↦ hne (Subtype.ext h)
      exact hu_inj (e i₁) (e i₁).2 (e i₂) (e i₂).2 hne' heq'
    exact e.injective h_eq_sub
  have hv_zero : v = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hnodes_inj fun m ↦ ?_
    have hsum_eq : ∑ j : Fin s.card, v j * nodes j ^ (m : ℕ) =
        ∑ j ∈ s, (g j * α j) * (α j) ^ (m : ℕ) := by
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    rw [hsum_eq, hmoment m]
  ext j
  by_cases hj : j ∈ s
  · have hmul0 : g j * α j = 0 := by
      have := congrFun hv_zero (e.symm ⟨j, hj⟩)
      simpa [v] using this
    have hα_ne : α j ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hu_nz j hj))
    exact (mul_eq_zero.mp hmul0).resolve_right hα_ne
  · exact Finsupp.notMem_support_iff.mp hj

/-- For distinct weight vectors $w_1 \ne w_2$ on an injective stencil avoiding $x_0$, the
gradient effective wavenumber symbols `gradSymbol x w₁ x₀` and `gradSymbol x w₂ x₀` disagree at
some wavenumber $\boldsymbol{k} \in B(0, k_M)$. -/
theorem gradSymbol_ne_on_ball {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀)
    (hw : w₁ ≠ w₂) :
    ∃ k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM,
      gradSymbol x w₁ x₀ k ≠ gradSymbol x w₂ x₀ k := by
  by_contra h_all
  push Not at h_all
  have hli := Fintype.linearIndependent_iff.mp
    (cexp_inner_sub_one_linearIndependent hkM hx hx₀) (fun j ↦ ((w₁ j - w₂ j : ℝ) : ℂ))
  have hcomb : ∑ j : ι, ((w₁ j - w₂ j : ℝ) : ℂ) •
      (fun k : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM ↦
        Complex.exp (Complex.I * (inner ℝ k.1 (x j - x₀) : ℂ)) - 1) = 0 := by
    ext k
    have hk := h_all k.1 k.2
    have hsub : gradSymbol x w₁ x₀ k.1 - gradSymbol x w₂ x₀ k.1 =
        (-Complex.I) * ∑ j : ι, ((w₁ j - w₂ j : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (inner ℝ k.1 (x j - x₀) : ℂ)) - 1) := by
      rw [← gradSymbol_sub_weights, gradSymbol_eq_cexp_sum]; rfl
    have hzero : (-Complex.I) * ∑ j : ι, ((w₁ j - w₂ j : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (inner ℝ k.1 (x j - x₀) : ℂ)) - 1) = 0 :=
      hsub ▸ sub_eq_zero.mpr hk
    have hsum0 := (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    simpa [smul_eq_mul] using hsum0
  have hcoeff := hli hcomb
  apply hw
  ext j
  exact sub_eq_zero.mp (Complex.ofReal_inj.mp (hcoeff j))

/-- For distinct weight vectors $w_1 \ne w_2$ on an injective stencil avoiding $x_0$, the
Laplacian effective squared wavenumber symbols `lapSymbol x w₁ x₀` and `lapSymbol x w₂ x₀`
disagree at some wavenumber $\boldsymbol{k} \in B(0, k_M)$. -/
theorem lapSymbol_ne_on_ball {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀)
    (hw : w₁ ≠ w₂) :
    ∃ k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM,
      lapSymbol x w₁ x₀ k ≠ lapSymbol x w₂ x₀ k := by
  obtain ⟨k, hk, hne⟩ := gradSymbol_ne_on_ball hkM hx hx₀ hw
  refine ⟨k, hk, fun heq ↦ hne ?_⟩
  rw [gradSymbol_eq_I_mul_lapSymbol, heq, ← gradSymbol_eq_I_mul_lapSymbol]

/-- Continuity of `gradSymbol x w x₀` in the wavenumber variable $\boldsymbol{k}$. -/
@[continuity, fun_prop]
theorem continuous_gradSymbol {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) (w : ι → ℝ) (x₀ : V) :
    Continuous (gradSymbol x w x₀) := by
  change Continuous (fun k ↦ gradSymbol x w x₀ k)
  simp only [gradSymbol_def]
  fun_prop

/-- Continuity of `lapSymbol x w x₀` in the wavenumber variable $\boldsymbol{k}$. -/
@[continuity, fun_prop]
theorem continuous_lapSymbol {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : ι → V) (w : ι → ℝ) (x₀ : V) :
    Continuous (lapSymbol x w x₀) := by
  change Continuous (fun k ↦ lapSymbol x w x₀ k)
  simp only [lapSymbol_def]
  fun_prop

private lemma resolvingQuadA_pos_of_continuous_ne_on_ball {d : ℕ}
    {S₁ S₂ : EuclideanSpace ℝ (Fin d) → ℂ} {kM : ℝ} (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hk₀ : ∃ k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM, S₁ k ≠ S₂ k) :
    0 < resolvingQuadA (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM))
      S₁ S₂ := by
  obtain ⟨k₀, hk₀_ball, hk₀_ne⟩ := hk₀
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ ‖S₁ k - S₂ k‖ ^ 2
  have hf_cont : Continuous f := ((hS₁.sub hS₂).norm).pow 2
  have hfi : IntegrableOn f (Metric.closedBall 0 kM) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 kM)
  have hf0 : 0 < f k₀ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk₀_ne))
  have hopen : IsOpen (Function.support f ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) kM) :=
    (isOpen_compl_singleton.preimage hf_cont).inter Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen k₀ ⟨hf0.ne', hk₀_ball⟩
  have hmeas_pos : 0 < volume (Function.support f ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      kM) :=
    (Metric.measure_ball_pos volume k₀ hr_pos).trans_le
      (measure_mono (hr_sub.trans (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)))
  exact (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hfi).mpr hmeas_pos

/-- Strict positivity of the quadratic leading coefficient
$A = \|k_{\mathrm{eff}}(w_1) - k_{\mathrm{eff}}(w_2)\|_{L^2(\overline{B}(0, k_M))}^2 > 0$
for distinct weight vectors $w_1 \ne w_2$ on an injective stencil avoiding $x_0$. -/
theorem resolvingQuadA_gradSymbol_pos {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀)
    (hw : w₁ ≠ w₂) :
    0 < resolvingQuadA (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM))
      (gradSymbol x w₁ x₀) (gradSymbol x w₂ x₀) :=
  resolvingQuadA_pos_of_continuous_ne_on_ball (continuous_gradSymbol x w₁ x₀)
    (continuous_gradSymbol x w₂ x₀) (gradSymbol_ne_on_ball hkM hx hx₀ hw)

/-- Strict positivity of the quadratic leading coefficient
$A = \|q_{\mathrm{eff}}^2(w_1) - q_{\mathrm{eff}}^2(w_2)\|_{L^2(\overline{B}(0, k_M))}^2 > 0$
for distinct weight vectors $w_1 \ne w_2$ on an injective stencil avoiding $x_0$. -/
theorem resolvingQuadA_lapSymbol_pos {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀)
    (hw : w₁ ≠ w₂) :
    0 < resolvingQuadA (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM))
      (lapSymbol x w₁ x₀) (lapSymbol x w₂ x₀) :=
  resolvingQuadA_pos_of_continuous_ne_on_ball (continuous_lapSymbol x w₁ x₀)
    (continuous_lapSymbol x w₂ x₀) (lapSymbol_ne_on_ball hkM hx hx₀ hw)

private lemma existsUnique_min_resolvingError_closedBall {d : ℕ} {kM : ℝ}
    {T S₁ S₂ : EuclideanSpace ℝ (Fin d) → ℂ} (hT : ContinuousOn T (Metric.closedBall 0 kM))
    (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hA : 0 < resolvingQuadA (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM))
      S₁ S₂) :
    ∃! cStar : ℝ, ∀ c : ℝ,
      resolvingError (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM)) T
        S₁ S₂ cStar ≤
      resolvingError (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM)) T
        S₁ S₂ c := by
  have hT_meas : AEStronglyMeasurable (fun k ↦ T k - S₂ k)
      (volume.restrict (Metric.closedBall 0 kM)) :=
    (hT.sub hS₂.continuousOn).aestronglyMeasurable measurableSet_closedBall
  have hS_meas : AEStronglyMeasurable (fun k ↦ S₁ k - S₂ k)
      (volume.restrict (Metric.closedBall 0 kM)) :=
    (hS₁.sub hS₂).aestronglyMeasurable
  have hT_int : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2)
      (volume.restrict (Metric.closedBall 0 kM)) :=
    ((hT.sub hS₂.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 kM)
  have hS_int : Integrable (fun k ↦ ‖S₁ k - S₂ k‖ ^ 2)
      (volume.restrict (Metric.closedBall 0 kM)) :=
    ((hS₁.sub hS₂).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 kM)
  exact existsUnique_isMinOn_resolvingError _ T _ _ hT_int hS_int hT_meas hS_meas hA

/-- Unique global minimizer of the $L^2(\overline{B}(0, k_M))$ gradient resolving power error
functional over $\mathbb{R}$ for any continuous target symbol $T$ and distinct stencil weights
$w_1 \ne w_2$ on an injective stencil avoiding $x_0$. -/
theorem existsUnique_min_resolvingError_gradSymbol {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀)
    (hw : w₁ ≠ w₂) {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : ContinuousOn T (Metric.closedBall 0 kM)) :
    ∃! cStar : ℝ, ∀ c : ℝ,
      resolvingError (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM)) T
        (gradSymbol x w₁ x₀) (gradSymbol x w₂ x₀) cStar ≤
      resolvingError (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM)) T
        (gradSymbol x w₁ x₀) (gradSymbol x w₂ x₀) c :=
  existsUnique_min_resolvingError_closedBall hT (continuous_gradSymbol x w₁ x₀)
    (continuous_gradSymbol x w₂ x₀) (resolvingQuadA_gradSymbol_pos hkM hx hx₀ hw)

/-- Unique global minimizer of the $L^2(\overline{B}(0, k_M))$ Laplacian resolving power error
functional over $\mathbb{R}$ for any continuous target symbol $T$ (e.g. $T(\boldsymbol{k}) =
\|\boldsymbol{k}\|^2$) and distinct stencil weights $w_1 \ne w_2$ on an injective stencil
avoiding $x_0$. -/
theorem existsUnique_min_resolvingError_lapSymbol {d : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w₁ w₂ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {kM : ℝ} (hkM : 0 < kM) (hx : Function.Injective x) (hx₀ : ∀ j : ι, x j ≠ x₀)
    (hw : w₁ ≠ w₂) {T : EuclideanSpace ℝ (Fin d) → ℂ}
    (hT : ContinuousOn T (Metric.closedBall 0 kM)) :
    ∃! cStar : ℝ, ∀ c : ℝ,
      resolvingError (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM)) T
        (lapSymbol x w₁ x₀) (lapSymbol x w₂ x₀) cStar ≤
      resolvingError (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kM)) T
        (lapSymbol x w₁ x₀) (lapSymbol x w₂ x₀) c :=
  existsUnique_min_resolvingError_closedBall hT (continuous_lapSymbol x w₁ x₀)
    (continuous_lapSymbol x w₂ x₀) (resolvingQuadA_lapSymbol_pos hkM hx hx₀ hw)

end ExponentialIndependence

/-! ### 3. Two-Wavenumber Multi-Kernel Filter System -/

section FilterSystem

/-- Coupled two-wavenumber multi-kernel filter response equations
$\kappa (c \hat{H}_r + (1 - c) \overline{H}_r) = \lambda_r$ ($r = 1, 2$). -/
def IsMKFilterResponse (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ κ c : ℝ) : Prop :=
  κ * (c * H₁hat + (1 - c) * H₁bar) = lam₁ ∧ κ * (c * H₂hat + (1 - c) * H₂bar) = lam₂

/-- Definitional expansion of `PaperLib.NumericalAnalysis.IsMKFilterResponse`. -/
theorem isMKFilterResponse_def (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ κ c : ℝ) :
    IsMKFilterResponse H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ κ c =
      (κ * (c * H₁hat + (1 - c) * H₁bar) = lam₁ ∧
        κ * (c * H₂hat + (1 - c) * H₂bar) = lam₂) := by rfl

/-- Characterization of `PaperLib.NumericalAnalysis.IsMKFilterResponse`. -/
theorem isMKFilterResponse_iff (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ κ c : ℝ) :
    IsMKFilterResponse H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ κ c ↔
      κ * (c * H₁hat + (1 - c) * H₁bar) = lam₁ ∧
        κ * (c * H₂hat + (1 - c) * H₂bar) = lam₂ := by rfl

/-- Determinant $\Delta = \hat{H}_1 \overline{H}_2 - \hat{H}_2 \overline{H}_1$ of the
two-wavenumber filter matrix. -/
def mkFilterDet (H₁hat H₂hat H₁bar H₂bar : ℝ) : ℝ :=
  H₁hat * H₂bar - H₂hat * H₁bar

/-- Definitional expansion of `PaperLib.NumericalAnalysis.mkFilterDet`. -/
theorem mkFilterDet_def (H₁hat H₂hat H₁bar H₂bar : ℝ) :
    mkFilterDet H₁hat H₂hat H₁bar H₂bar = H₁hat * H₂bar - H₂hat * H₁bar := by rfl

/-- Weighted target sum
$S = \lambda_1 (\overline{H}_2 - \hat{H}_2) + \lambda_2 (\hat{H}_1 - \overline{H}_1)$. -/
def mkFilterSum (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ) : ℝ :=
  lam₁ * (H₂bar - H₂hat) + lam₂ * (H₁hat - H₁bar)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.mkFilterSum`. -/
theorem mkFilterSum_def (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ) :
    mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ =
      lam₁ * (H₂bar - H₂hat) + lam₂ * (H₁hat - H₁bar) := by rfl

/-- Closed-form global scaling factor $\kappa = S / \Delta$ solving the two-wavenumber
multi-kernel filter system. -/
noncomputable def mkFilterKappa (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ) : ℝ :=
  mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ / mkFilterDet H₁hat H₂hat H₁bar H₂bar

/-- Definitional expansion of `PaperLib.NumericalAnalysis.mkFilterKappa`. -/
theorem mkFilterKappa_def (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ) :
    mkFilterKappa H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ =
      mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ / mkFilterDet H₁hat H₂hat H₁bar H₂bar := by rfl

/-- Closed-form blending coefficient
$c = (\lambda_1 \overline{H}_2 - \lambda_2 \overline{H}_1) / S$
solving the two-wavenumber multi-kernel filter system. -/
noncomputable def mkFilterBlend (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ) : ℝ :=
  (lam₁ * H₂bar - lam₂ * H₁bar) / mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂

/-- Definitional expansion of `PaperLib.NumericalAnalysis.mkFilterBlend`. -/
theorem mkFilterBlend_def (H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ) :
    mkFilterBlend H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ =
      (lam₁ * H₂bar - lam₂ * H₁bar) / mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ := by rfl

/-- Verification that `(mkFilterKappa ..., mkFilterBlend ...)` solves the coupled two-wavenumber
multi-kernel filter system whenever $\Delta \ne 0$ and $S \ne 0$. -/
theorem isMKFilterResponse_mkFilter {H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ}
    (hdet : mkFilterDet H₁hat H₂hat H₁bar H₂bar ≠ 0)
    (hsum : mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ ≠ 0) :
    IsMKFilterResponse H₁hat H₂hat H₁bar H₂bar lam₁ lam₂
      (mkFilterKappa H₁hat H₂hat H₁bar H₂bar lam₁ lam₂)
      (mkFilterBlend H₁hat H₂hat H₁bar H₂bar lam₁ lam₂) := by
  rw [isMKFilterResponse_iff, mkFilterKappa_def, mkFilterBlend_def]
  let S := mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂
  let Δ := mkFilterDet H₁hat H₂hat H₁bar H₂bar
  have hclear (a Hhat Hbar : ℝ) :
      (S / Δ) * (a / S * Hhat + (1 - a / S) * Hbar) = (a * Hhat + (S - a) * Hbar) / Δ := by
    calc (S / Δ) * (a / S * Hhat + (1 - a / S) * Hbar)
        = (S * (a / S * Hhat + (1 - a / S) * Hbar)) / Δ := by ring
      _ = (a * Hhat + (S - a) * Hbar) / Δ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hsum, mul_sub, mul_one,
            mul_div_cancel₀ _ hsum]
  constructor
  · change (S / Δ) * ((lam₁ * H₂bar - lam₂ * H₁bar) / S * H₁hat +
      (1 - (lam₁ * H₂bar - lam₂ * H₁bar) / S) * H₁bar) = lam₁
    rw [hclear, div_eq_iff hdet]
    simp only [S, mkFilterSum_def, mkFilterDet_def]
    ring
  · change (S / Δ) * ((lam₁ * H₂bar - lam₂ * H₁bar) / S * H₂hat +
      (1 - (lam₁ * H₂bar - lam₂ * H₁bar) / S) * H₂bar) = lam₂
    rw [hclear, div_eq_iff hdet]
    simp only [S, mkFilterSum_def, mkFilterDet_def]
    ring

/-- Exact uniqueness and existence of the solution to the coupled two-wavenumber multi-kernel
filter system whenever $\Delta \ne 0$ and $S \ne 0$. -/
theorem existsUnique_isMKFilterResponse {H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ : ℝ}
    (hdet : mkFilterDet H₁hat H₂hat H₁bar H₂bar ≠ 0)
    (hsum : mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ ≠ 0) :
    ∃! p : ℝ × ℝ, IsMKFilterResponse H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ p.1 p.2 := by
  refine ⟨(mkFilterKappa H₁hat H₂hat H₁bar H₂bar lam₁ lam₂,
    mkFilterBlend H₁hat H₂hat H₁bar H₂bar lam₁ lam₂),
    isMKFilterResponse_mkFilter hdet hsum, ?_⟩
  rintro ⟨κ, c⟩ ⟨h1, h2⟩
  have hκ_det : κ * mkFilterDet H₁hat H₂hat H₁bar H₂bar =
      mkFilterSum H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ := by
    rw [mkFilterDet_def, mkFilterSum_def]
    linear_combination H₂bar * h1 - H₂hat * h1 - H₁bar * h2 + H₁hat * h2
  have hκ : κ = mkFilterKappa H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ := by
    rw [mkFilterKappa_def, eq_div_iff hdet]; exact hκ_det
  have hκc_det : (κ * c) * mkFilterDet H₁hat H₂hat H₁bar H₂bar =
      lam₁ * H₂bar - lam₂ * H₁bar := by
    rw [mkFilterDet_def]
    linear_combination H₂bar * h1 - H₁bar * h2
  have hc : c = mkFilterBlend H₁hat H₂hat H₁bar H₂bar lam₁ lam₂ := by
    rw [mkFilterBlend_def, eq_div_iff hsum, ← hκ_det]
    have hmul : κ * c * mkFilterDet H₁hat H₂hat H₁bar H₂bar =
        κ * mkFilterDet H₁hat H₂hat H₁bar H₂bar * c := by ring
    linarith [hmul, hκc_det]
  exact Prod.ext hκ hc

end FilterSystem

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma two_sin_sub_id_pos_on_Ioc {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t < 2 * Real.sin t := by
  let g : ℝ → ℝ := fun u ↦ 2 * Real.sin u - u
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (2 * Real.cos u - 1) u := fun u _ ↦
    ((Real.hasDerivAt_sin u).const_mul 2).fun_sub (hasDerivAt_id u)
  have hg_pos : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), 0 < 2 * Real.cos u - 1 := fun u hu ↦ by
    rw [interior_Icc] at hu
    have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
    have hcos_lt : Real.cos (Real.pi / 3) < Real.cos u :=
      Real.strictAntiOn_cos
        ⟨hu.1.le, hu.2.le.trans (hpi3.le.trans (by linarith [Real.pi_gt_three]))⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        (hu.2.trans hpi3)
    rw [Real.cos_pi_div_three] at hcos_lt
    linarith
  have hg_mono : StrictMonoOn g (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (by fun_prop : ContinuousOn g (Set.Icc 0 1))
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).hasDerivWithinAt) hg_pos
  have hlt : g 0 < g t := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht1⟩ ht0
  simpa [g] using hlt

private lemma twoNodeFin2_coord0_mem_Icc {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    k 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hk
  have hsq : (k 0) ^ 2 ≤ 1 := by
    have hnorm : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
    have h0 : ‖k 0‖ ^ 2 = (k 0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h1 : ‖k 1‖ ^ 2 = (k 1) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (k 1)]
  exact Set.mem_Icc.mpr (abs_le.mp ((sq_le_one_iff_abs_le_one (k 0)).mp hsq))

private lemma real_inner_ofReal_complex (a b : ℝ) : inner ℝ (a : ℂ) (b : ℂ) = a * b := by
  have ha : (a : ℂ) = a • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
  have hb : (b : ℂ) = b • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one,
    one_pow, mul_one]

private lemma setIntegral_closedBall_one_pos {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f)
    (hf_nonneg : ∀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ f k)
    {k₀ : EuclideanSpace ℝ (Fin 2)} (hk₀_ball : k₀ ∈ Metric.ball 0 1) (hk₀_pos : 0 < f k₀) :
    0 < ∫ k in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f k := by
  have hf_int : IntegrableOn f (Metric.closedBall 0 1) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hopen : IsOpen (Function.support f ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isOpen_compl_singleton.preimage hf_cont).inter Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen k₀ ⟨hk₀_pos.ne', hk₀_ball⟩
  have hmeas : 0 < volume (Function.support f ∩ Metric.closedBall 0 1) :=
    (Metric.measure_ball_pos volume k₀ hr_pos).trans_le
      (measure_mono (hr_sub.trans (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)))
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_closedBall hf_nonneg) hf_int).mpr hmeas

/-- Concrete two-node witness in $\mathbb{R}^2$ on $\overline{B}(0, 1)$ with
$x = [(1, 0), (-1, 0)]$, $x_0 = 0$, $w_1 = (1/4, -1/4)$, $w_2 = (1, -1)$, and target
$T(\boldsymbol{k}) = k_0$: $w_1 \ne w_2$, $A > 0$, the unique optimal blend coefficient satisfies
$c^* \in (0, 1)$, and
$E_{\mu}(T, S_1, S_2; c^*) < \min(E_{\mu}(T, S_1, S_2; 0), E_{\mu}(T, S_1, S_2; 1))$. -/
private theorem twoNodeFin2_gradSymbol_resolvingError_witness :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let w₁ : Fin 2 → ℝ := ![1 / 4, -1 / 4]
    let w₂ : Fin 2 → ℝ := ![1, -1]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (Metric.closedBall 0 1)
    let T : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ (k 0 : ℂ)
    let S₁ := gradSymbol x w₁ 0
    let S₂ := gradSymbol x w₂ 0
    Function.Injective x ∧ (∀ j : Fin 2, x j ≠ 0) ∧ w₁ ≠ w₂ ∧
      0 < resolvingQuadA μ S₁ S₂ ∧
      optimalBlendCoeff μ T S₁ S₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      resolvingError μ T S₁ S₂ (optimalBlendCoeff μ T S₁ S₂) <
        min (resolvingError μ T S₁ S₂ 0) (resolvingError μ T S₁ S₂ 1) := by
  intro x w₁ w₂ μ T S₁ S₂
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
    all_goals linarith
  have hx₀ : ∀ j : Fin 2, x j ≠ 0 := fun j heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases j <;> simp [x] at h0
  have hw : w₁ ≠ w₂ := fun heq ↦ by
    have h0 := congrFun heq 0
    norm_num [w₁, w₂] at h0
  have hA : 0 < resolvingQuadA μ S₁ S₂ :=
    resolvingQuadA_gradSymbol_pos zero_lt_one hx_inj hx₀ hw
  have hi0 : ∀ k : EuclideanSpace ℝ (Fin 2), inner ℝ k (x 0) = k 0 := fun k ↦ by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hi1 : ∀ k : EuclideanSpace ℝ (Fin 2), inner ℝ k (x 1) = -(k 0) := fun k ↦ by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hS_pair (a : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
      gradSymbol x ![a, -a] 0 k = ((2 * a * Real.sin (k 0) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, gradSymbol_re, Fin.sum_univ_two]
      simp only [sub_zero, hi0 k, hi1 k, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [Complex.ofReal_im, gradSymbol_im, Fin.sum_univ_two]
      simp only [sub_zero, hi0 k, hi1 k, Real.cos_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hw1 : w₁ = ![1 / 4, -(1 / 4)] := by ext i; fin_cases i <;> norm_num [w₁]
  have hw2 : w₂ = ![1, -(1 : ℝ)] := rfl
  have hS₁_eq (k : EuclideanSpace ℝ (Fin 2)) : S₁ k = ((1 / 2 * Real.sin (k 0) : ℝ) : ℂ) := by
    rw [show S₁ k = gradSymbol x w₁ 0 k from rfl, hw1, hS_pair (1 / 4) k]
    norm_num
  have hS₂_eq (k : EuclideanSpace ℝ (Fin 2)) : S₂ k = ((2 * Real.sin (k 0) : ℝ) : ℂ) := by
    rw [show S₂ k = gradSymbol x w₂ 0 k from rfl, hw2, hS_pair 1 k]
    norm_num
  have hk0 : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ k 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hk_half : WithLp.toLp 2 ![1 / 2, 0] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [Real.norm_eq_abs]
  have hB_pos : 0 < resolvingQuadB μ T S₁ S₂ := by
    let fB : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
      (3 / 2 : ℝ) * (2 * Real.sin (k 0) - k 0) * Real.sin (k 0)
    have hfB_eq : ∀ k, inner ℝ (T k - S₂ k) (S₁ k - S₂ k) = fB k := fun k ↦ by
      dsimp only [T]
      rw [hS₁_eq, hS₂_eq, ← Complex.ofReal_sub, ← Complex.ofReal_sub, real_inner_ofReal_complex]
      dsimp only [fB]; ring
    have hfB_nonneg : ∀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ fB k :=
      fun k hk ↦ by
        have hIcc := twoNodeFin2_coord0_mem_Icc hk
        rcases lt_trichotomy (k 0) 0 with ht_neg | ht_zero | ht_pos
        · have hu0 : 0 < -(k 0) := neg_pos.mpr ht_neg
          have hu1 : -(k 0) ≤ 1 := by linarith [hIcc.1]
          have hsin_pos : 0 < Real.sin (-(k 0)) :=
            Real.sin_pos_of_pos_of_lt_pi hu0 (hu1.trans_lt (by linarith [Real.pi_gt_three]))
          have hgt := two_sin_sub_id_pos_on_Ioc hu0 hu1
          have heq : fB k = (3 / 2 : ℝ) * (2 * Real.sin (-(k 0)) - (-(k 0))) *
              Real.sin (-(k 0)) := by simp only [fB, Real.sin_neg]; ring
          rw [heq]; positivity
        · simp [fB, ht_zero]
        · have hsin_pos : 0 < Real.sin (k 0) :=
            Real.sin_pos_of_pos_of_lt_pi ht_pos (hIcc.2.trans_lt (by linarith [Real.pi_gt_three]))
          have hgt := two_sin_sub_id_pos_on_Ioc ht_pos hIcc.2
          have : 0 < 2 * Real.sin (k 0) - k 0 := by linarith
          dsimp [fB]; positivity
    have hfB_half : 0 < fB (WithLp.toLp 2 ![1 / 2, 0]) := by
      have hsin_pos : 0 < Real.sin (1 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hgt := two_sin_sub_id_pos_on_Ioc (t := 1 / 2) (by norm_num) (by norm_num)
      change 0 < (3 / 2 : ℝ) * (2 * Real.sin (1 / 2) - 1 / 2) * Real.sin (1 / 2)
      have : 0 < 2 * Real.sin (1 / 2) - 1 / 2 := by linarith
      positivity
    rw [resolvingQuadB_def]
    simpa only [hfB_eq] using
      setIntegral_closedBall_one_pos (by fun_prop) hfB_nonneg hk_half hfB_half
  have hT_cont : Continuous T := Complex.continuous_ofReal.comp hk0
  have hT_int : Integrable (fun k ↦ ‖T k - S₂ k‖ ^ 2) μ :=
    ((hT_cont.sub (continuous_gradSymbol x w₂ 0)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hS_int : Integrable (fun k ↦ ‖S₁ k - S₂ k‖ ^ 2) μ :=
    (((continuous_gradSymbol x w₁ 0).sub (continuous_gradSymbol x w₂ 0)).norm.pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hT_meas : AEStronglyMeasurable (fun k ↦ T k - S₂ k) μ :=
    (hT_cont.sub (continuous_gradSymbol x w₂ 0)).aestronglyMeasurable
  have hS_meas : AEStronglyMeasurable (fun k ↦ S₁ k - S₂ k) μ :=
    ((continuous_gradSymbol x w₁ 0).sub (continuous_gradSymbol x w₂ 0)).aestronglyMeasurable
  have hBA_lt : resolvingQuadB μ T S₁ S₂ < resolvingQuadA μ S₁ S₂ := by
    let fD : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
      (3 / 2 : ℝ) * (k 0 - 1 / 2 * Real.sin (k 0)) * Real.sin (k 0)
    have hfD_eq : ∀ k, ‖S₁ k - S₂ k‖ ^ 2 - inner ℝ (T k - S₂ k) (S₁ k - S₂ k) = fD k :=
      fun k ↦ by
        dsimp only [T]
        rw [hS₁_eq, hS₂_eq, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, real_inner_ofReal_complex]
        dsimp only [fD]; ring
    have hfD_nonneg : ∀ k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ fD k :=
      fun k hk ↦ by
        have hIcc := twoNodeFin2_coord0_mem_Icc hk
        rcases lt_trichotomy (k 0) 0 with ht_neg | ht_zero | ht_pos
        · have hu0 : 0 < -(k 0) := neg_pos.mpr ht_neg
          have hu1 : -(k 0) ≤ 1 := by linarith [hIcc.1]
          have hsin_pos : 0 < Real.sin (-(k 0)) :=
            Real.sin_pos_of_pos_of_lt_pi hu0 (hu1.trans_lt (by linarith [Real.pi_gt_three]))
          have hsin_lt : Real.sin (-(k 0)) < -(k 0) := Real.sin_lt hu0
          have heq : fD k = (3 / 2 : ℝ) * (-(k 0) - 1 / 2 * Real.sin (-(k 0))) *
              Real.sin (-(k 0)) := by simp only [fD, Real.sin_neg]; ring
          rw [heq]
          have : 0 < -(k 0) - 1 / 2 * Real.sin (-(k 0)) := by linarith
          positivity
        · simp [fD, ht_zero]
        · have hsin_pos : 0 < Real.sin (k 0) :=
            Real.sin_pos_of_pos_of_lt_pi ht_pos (hIcc.2.trans_lt (by linarith [Real.pi_gt_three]))
          have hsin_lt : Real.sin (k 0) < k 0 := Real.sin_lt ht_pos
          have : 0 < k 0 - 1 / 2 * Real.sin (k 0) := by linarith
          dsimp [fD]; positivity
    have hfD_half : 0 < fD (WithLp.toLp 2 ![1 / 2, 0]) := by
      have hsin_pos : 0 < Real.sin (1 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hsin_lt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt (by norm_num)
      change 0 < (3 / 2 : ℝ) * (1 / 2 - 1 / 2 * Real.sin (1 / 2)) * Real.sin (1 / 2)
      have : 0 < 1 / 2 - 1 / 2 * Real.sin (1 / 2) := by linarith
      positivity
    have hpos := setIntegral_closedBall_one_pos (by fun_prop) hfD_nonneg hk_half hfD_half
    have hB_int : Integrable (fun k ↦ inner ℝ (T k - S₂ k) (S₁ k - S₂ k)) μ :=
      integrable_inner_of_integrable_norm_sq hT_int hS_int hT_meas hS_meas
    rw [← sub_pos, resolvingQuadA_def, resolvingQuadB_def, ← integral_sub hS_int hB_int]
    simp_rw [hfD_eq]
    exact hpos
  have hc_Ioo : optimalBlendCoeff μ T S₁ S₂ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [optimalBlendCoeff_def]
    exact ⟨div_pos hB_pos hA, (div_lt_one hA).mpr hBA_lt⟩
  refine ⟨hx_inj, hx₀, hw, hA, hc_Ioo, lt_min ?_ ?_⟩
  · exact resolvingError_optimalBlendCoeff_lt μ T S₁ S₂ hT_int hS_int hT_meas hS_meas hA
      hc_Ioo.1.ne
  · exact resolvingError_optimalBlendCoeff_lt μ T S₁ S₂ hT_int hS_int hT_meas hS_meas hA
      hc_Ioo.2.ne'

/-- Explicit asymmetric two-wavenumber multi-kernel filter system witness verifying non-degeneracy
($\Delta = 5 \ne 0$, $S = 14 \ne 0$), closed-form parameters $\kappa = 14/5$ and $c = 11/14$,
satisfaction of `IsMKFilterResponse`, and uniqueness. -/
private theorem twoWavenumber_mkFilter_witness :
    mkFilterDet 2 1 1 3 = 5 ∧
      mkFilterSum 2 1 1 3 5 4 = 14 ∧
      mkFilterKappa 2 1 1 3 5 4 = 14 / 5 ∧
      mkFilterBlend 2 1 1 3 5 4 = 11 / 14 ∧
      IsMKFilterResponse 2 1 1 3 5 4 (14 / 5) (11 / 14) ∧
      (∀ κ c : ℝ, IsMKFilterResponse 2 1 1 3 5 4 κ c → κ = 14 / 5 ∧ c = 11 / 14) := by
  have hdet : mkFilterDet 2 1 1 3 = 5 := by norm_num [mkFilterDet_def]
  have hsum : mkFilterSum 2 1 1 3 5 4 = 14 := by norm_num [mkFilterSum_def]
  have hkap : mkFilterKappa 2 1 1 3 5 4 = 14 / 5 := by norm_num [mkFilterKappa_def, hdet, hsum]
  have hbl : mkFilterBlend 2 1 1 3 5 4 = 11 / 14 := by norm_num [mkFilterBlend_def, hsum]
  have hdet_ne : mkFilterDet 2 1 1 3 ≠ 0 := by linarith
  have hsum_ne : mkFilterSum 2 1 1 3 5 4 ≠ 0 := by linarith
  have hsol : IsMKFilterResponse 2 1 1 3 5 4 (14 / 5) (11 / 14) := by
    rw [← hkap, ← hbl]
    exact isMKFilterResponse_mkFilter hdet_ne hsum_ne
  refine ⟨hdet, hsum, hkap, hbl, hsol, fun κ c hresp ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isMKFilterResponse hdet_ne hsum_ne
  have heq := huniq (κ, c) hresp
  have heq' := huniq (14 / 5, 11 / 14) hsol
  have hpair := heq.trans heq'.symm
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

end Witnesses

end PaperLib.NumericalAnalysis
