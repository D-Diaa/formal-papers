module

public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.Probability.Distributions.ComplexWishart.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Divergences and Salicrú Stochastic Distances for Complex Wishart Distributions

Layer 3 closed-form information-theoretic divergences, affinities, and Salicrú stochastic
distances between $2 \times 2$ complex Wishart and scaled complex Wishart densities
(Frery–Nascimento–Cintra 2013):
- `InformationTheory.IsProbDensity` bridges for `complexWishart2PDFReal` and
  `scaledComplexWishart2PDFReal`;
- positive-definite convex-combination and midpoint-inverse determinant identities;
- expected log-determinant $\int \log(\mathrm{Re}\det Z)\,f_{\mathcal{W}_2(L, S)}(Z)\,dZ =
  \log(\mathrm{Re}\det S) + \psi(L) + \psi(L - 1)$ via parametric differentiation of the
  normalization identity;
- general two-look ($L_1, L_2 > 1$) and equal-look ($L_1 = L_2 = L > 1$) closed-form relative
  entropy (KL divergence), power affinity, and Hellinger affinity;
- general two-look and equal-look closed-form Salicrú stochastic distances (`densitySymKL`,
  `densitySymRenyi`, `densityBhattacharyya`, `densityHellingerContrast`);
- active non-vacuity witness at $L = 2$, $S_1 = I_2$, $S_2 = 2 I_2$ with strictly positive KL,
  order-$1/2$ Rényi, Bhattacharyya, and Hellinger distances.

## Main declarations

- Positive-definite helpers: `posDef_convex_comb_inv`, `posDef_half_add_inv`, `posDef_half_add`,
  `re_det_half_add_inv`.
- Probability density bridges: `isProbDensity_complexWishart2PDFReal`,
  `isProbDensity_scaledComplexWishart2PDFReal`.
- Moments & log-determinant: `integral_trace_mul_complexWishart2PDFReal`,
  `integrable_log_det_complexWishart2PDFReal`, `integral_log_det_complexWishart2PDFReal`.
- Divergences & affinities: `complexWishart2KLDiv_eq`, `complexWishart2PowerAffinity_eq`,
  `complexWishart2HellingerAffinity_eq`, `scaledComplexWishart2KLDiv_eq`,
  `scaledComplexWishart2KLDiv_same_looks_eq`, `scaledComplexWishart2PowerAffinity_eq`,
  `scaledComplexWishart2PowerAffinity_same_looks_eq`, `scaledComplexWishart2HellingerAffinity_eq`,
  `scaledComplexWishart2HellingerAffinity_same_looks_eq`.
- Salicrú stochastic distances: `densitySymKL_scaledComplexWishart2_eq`,
  `densitySymRenyi_scaledComplexWishart2_eq`, `densityBhattacharyya_scaledComplexWishart2_eq`,
  `densityHellingerContrast_scaledComplexWishart2_eq` and their `_same_looks_eq` specializations.
- Witness: `scaledComplexWishart2_two_one_two_salicru_distances_pos`.
-/

@[expose] public section

namespace ProbabilityTheory

open Matrix MeasureTheory Real InformationTheory
open scoped BigOperators ComplexOrder ENNReal

/-! ### Section 1: Positive-Definite Matrix Helpers and Determinant Identities -/

private lemma re_det_pos_of_posDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [show A.det = ((∏ i : Fin p, hA.isHermitian.eigenvalues i : ℝ) : ℂ) by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

private lemma det_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : A.det = (A.det.re : ℂ) := by
  have hconj : star A.det = A.det := by rw [← Matrix.det_conjTranspose, hA.eq]
  have him : A.det.im = 0 := by
    have h := congr_arg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext rfl (by simp [him])

private lemma re_det_real_smul {p : ℕ} (c : ℝ) (S : Matrix (Fin p) (Fin p) ℂ) :
    (c • S).det.re = c ^ p * S.det.re := by
  rw [show c • S = ((c : ℝ) : ℂ) • S by ext i j; simp [Complex.real_smul],
    Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma inv_real_smul_of_posDef {p : ℕ} {c : ℝ} (hc : 0 < c)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosDef) : (c • S)⁻¹ = c⁻¹ • S⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]

private lemma re_det_inv_of_posDef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosDef) :
    S⁻¹.det.re = S.det.re⁻¹ := by
  conv_lhs =>
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      det_eq_ofReal_re_of_isHermitian hS.isHermitian, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Any convex combination $\beta S_1^{-1} + (1 - \beta) S_2^{-1}$ ($\beta \in [0, 1]$) of
inverses of positive-definite matrices is positive definite. -/
theorem posDef_convex_comb_inv {n : Type*} [Fintype n] [DecidableEq n] {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {S₁ S₂ : Matrix n n ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (β • S₁⁻¹ + (1 - β) • S₂⁻¹).PosDef := by
  rcases hβ₀.eq_or_lt with rfl | hβpos
  · simpa using hS₂.inv
  · rcases hβ₁.eq_or_lt with rfl | hβlt
    · simpa using hS₁.inv
    · exact (hS₁.inv.smul hβpos).add (hS₂.inv.smul (sub_pos.mpr hβlt))

/-- The midpoint $\frac{1}{2}(S_1^{-1} + S_2^{-1})$ of inverses of positive-definite matrices is
positive definite. -/
theorem posDef_half_add_inv {n : Type*} [Fintype n] [DecidableEq n]
    {S₁ S₂ : Matrix n n ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ((1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹)).PosDef := (hS₁.inv.add hS₂.inv).smul (by norm_num)

/-- The midpoint $\frac{1}{2}(S_1 + S_2)$ of positive-definite matrices is positive definite. -/
theorem posDef_half_add {n : Type*} {S₁ S₂ : Matrix n n ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : ((1 / 2 : ℝ) • (S₁ + S₂)).PosDef :=
  (hS₁.add hS₂).smul (by norm_num)

/-- Determinant identity for the midpoint of inverses of positive-definite Hermitian matrices:
$\mathrm{Re}\det(\tfrac{1}{2}(S_1^{-1} + S_2^{-1})) =
\mathrm{Re}\det(\tfrac{1}{2}(S_1 + S_2)) / (\mathrm{Re}\det S_1 \cdot \mathrm{Re}\det S_2)$. -/
theorem re_det_half_add_inv {n : Type*} [Fintype n] [DecidableEq n]
    {S₁ S₂ : Matrix n n ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ((1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹)).det.re =
      ((1 / 2 : ℝ) • (S₁ + S₂)).det.re / (S₁.det.re * S₂.det.re) := by
  have hu₁ := (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁.isUnit
  have hu₂ := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂.isUnit
  have hfac : (1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹) = S₁⁻¹ * ((1 / 2 : ℝ) • (S₁ + S₂)) * S₂⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.nonsing_inv_mul S₁ hu₁, Matrix.one_mul,
      Matrix.mul_assoc S₁⁻¹ S₂, Matrix.mul_nonsing_inv S₂ hu₂, Matrix.mul_one, add_comm]
  have hdet : ((1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹)).det =
      ((((1 / 2 : ℝ) • (S₁ + S₂)).det.re / (S₁.det.re * S₂.det.re) : ℝ) : ℂ) := by
    conv_lhs =>
      rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv', det_eq_ofReal_re_of_isHermitian hS₁.isHermitian,
        det_eq_ofReal_re_of_isHermitian hS₂.isHermitian,
        det_eq_ofReal_re_of_isHermitian (posDef_half_add hS₁ hS₂).isHermitian]
    push_cast; ring
  rw [hdet, Complex.ofReal_re]

/-! ### Section 2: `IsProbDensity` Bridges and Positivity on the Cone -/

/-- Strict positivity of `complexWishart2PDFReal L S` on `IsComplexPosDef2` when $L > 1$ and
$S \succ 0$. -/
theorem complexWishart2PDFReal_pos {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x) :
    0 < complexWishart2PDFReal L S x := by
  rw [complexWishart2PDFReal_of_posDef hL hS hx]
  have h1 := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr hx)
  have h2 := re_det_pos_of_posDef hS
  have h3 := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL); positivity

/-- Strict positivity of `scaledComplexWishart2PDFReal L S` on `IsComplexPosDef2` when $L > 1$
and $S \succ 0$. -/
theorem scaledComplexWishart2PDFReal_pos {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x) :
    0 < scaledComplexWishart2PDFReal L S x := by
  rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL hS]
  exact complexWishart2PDFReal_pos hL (hS.smul (inv_pos.mpr (by linarith))) hx

/-- Vanishing of `complexWishart2PDFReal L S` outside `IsComplexPosDef2`. -/
theorem complexWishart2PDFReal_of_not_isComplexPosDef2 (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    {x : (ℝ × ℝ) × ℂ} (hx : ¬ IsComplexPosDef2 x) : complexWishart2PDFReal L S x = 0 := by
  rw [complexWishart2PDFReal_def]; apply Set.indicator_of_notMem; exact fun h ↦ hx h.2.2

/-- Vanishing of `scaledComplexWishart2PDFReal L S` outside `IsComplexPosDef2`. -/
theorem scaledComplexWishart2PDFReal_of_not_isComplexPosDef2 (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    {x : (ℝ × ℝ) × ℂ} (hx : ¬ IsComplexPosDef2 x) : scaledComplexWishart2PDFReal L S x = 0 := by
  rw [scaledComplexWishart2PDFReal_def, scaledComplexWishartPDFReal_def]
  apply Set.indicator_of_notMem; exact fun h ↦ hx ((posDef_hermitianFin2_iff x).mp h.2.2)

/-- Bochner integrability of `complexWishart2PDFReal L S` for $L > 1$ and $S \succ 0$. -/
theorem integrable_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (complexWishart2PDFReal L S) := by
  refine ⟨(measurable_complexWishart2PDFReal L S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (complexWishart2PDFReal_nonneg L S))]
  have h1 : complexWishart2Measure L S Set.univ = 1 :=
    (isProbabilityMeasure_complexWishart2Measure hL hS).measure_univ
  rw [complexWishart2Measure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  rw [h1]; exact ENNReal.one_lt_top

/-- Bochner integrability of `scaledComplexWishart2PDFReal L S` for $L > 1$ and $S \succ 0$. -/
theorem integrable_scaledComplexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (scaledComplexWishart2PDFReal L S) := by
  rw [show scaledComplexWishart2PDFReal L S = complexWishart2PDFReal L (L⁻¹ • S) from
    funext (scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL hS)]
  exact integrable_complexWishart2PDFReal hL (hS.smul (inv_pos.mpr (by linarith)))

/-- `complexWishart2PDFReal L S` is a Lebesgue probability density for $L > 1$ and $S \succ 0$. -/
theorem isProbDensity_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    IsProbDensity volume (complexWishart2PDFReal L S) :=
  isProbDensity_iff.mpr
    ⟨(measurable_complexWishart2PDFReal L S).aemeasurable,
     Filter.Eventually.of_forall (complexWishart2PDFReal_nonneg L S),
     integrable_complexWishart2PDFReal hL hS,
     integral_complexWishart2PDFReal_eq_one hL hS⟩

/-- `scaledComplexWishart2PDFReal L S` is a Lebesgue probability density for $L > 1$ and
$S \succ 0$. -/
theorem isProbDensity_scaledComplexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    IsProbDensity volume (scaledComplexWishart2PDFReal L S) :=
  isProbDensity_iff.mpr
    ⟨(measurable_scaledComplexWishart2PDFReal L S).aemeasurable,
     Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L S),
     integrable_scaledComplexWishart2PDFReal hL hS,
     integral_scaledComplexWishart2PDFReal_eq_one hL hS⟩

/-! ### Section 3: Linear Trace Moments and Expected Log-Determinant -/

section TraceAndLogDet

open scoped Matrix.Norms.Elementwise

private noncomputable def traceReCLM (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun Z ↦ (A * Z).trace.re
       map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
       map_smul' := fun _ _ ↦ by
         rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
           Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl } :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ)
    (4 * ‖A‖) (fun Z ↦ by
      rw [Real.norm_eq_abs]; change |(A * Z).trace.re| ≤ 4 * ‖A‖ * ‖Z‖
      calc |(A * Z).trace.re| ≤ ‖(A * Z).trace‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ * ‖Z j i‖ := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
            exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
              (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le
        _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ‖A‖ * ‖Z‖ :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
              mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm Z)
                (norm_nonneg _) (norm_nonneg _)
        _ = 4 * ‖A‖ * ‖Z‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; ring)

/-- Bochner integrability of $\mathrm{Re}\,\mathrm{tr}(A Z) \, f_{\mathcal{W}_2(L, S)}(Z)$. -/
theorem integrable_trace_mul_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦
      (A * hermitianFin2 x).trace.re * complexWishart2PDFReal L S x) :=
  ((traceReCLM A).integrable_comp
    (integrable_hermitianFin2_complexWishart2PDFReal hL hS)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        change (A * (complexWishart2PDFReal L S x • hermitianFin2 x)).trace.re = _
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm])

/-- Exact linear trace expectation
$\int \mathrm{Re}\,\mathrm{tr}(A Z) \, f_{\mathcal{W}_2(L, S)}(Z)\,dZ =
L \, \mathrm{Re}\,\mathrm{tr}(A S)$. -/
theorem integral_trace_mul_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ x : (ℝ × ℝ) × ℂ, (A * hermitianFin2 x).trace.re * complexWishart2PDFReal L S x =
      L * (A * S).trace.re := by
  have hcomm := (traceReCLM A).integral_comp_comm
    (integrable_hermitianFin2_complexWishart2PDFReal hL hS)
  rw [integral_hermitianFin2_complexWishart2PDFReal hL hS] at hcomm
  have hfun : (fun x : (ℝ × ℝ) × ℂ ↦
      (A * hermitianFin2 x).trace.re * complexWishart2PDFReal L S x) =
      fun x ↦ traceReCLM A (complexWishart2PDFReal L S x • hermitianFin2 x) :=
    funext fun x ↦ by
      change _ = (A * (complexWishart2PDFReal L S x • hermitianFin2 x)).trace.re
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  calc ∫ x : (ℝ × ℝ) × ℂ, (A * hermitianFin2 x).trace.re * complexWishart2PDFReal L S x
      = ∫ x : (ℝ × ℝ) × ℂ, traceReCLM A (complexWishart2PDFReal L S x • hermitianFin2 x) := by
          rw [hfun]
    _ = traceReCLM A (L • S) := hcomm
    _ = L * (A * S).trace.re := by
          change (A * (L • S)).trace.re = _
          rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private noncomputable def wishart2Unnorm (S : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (x : (ℝ × ℝ) × ℂ) : ℝ :=
  Set.indicator complexPosDefCone2
    (fun y ↦ (hermitianFin2 y).det.re ^ (t - 2) * exp (-(S⁻¹ * hermitianFin2 y).trace.re)) x

private lemma wishart2Unnorm_eq_mul_pdf {t : ℝ} (ht : 1 < t) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) (x : (ℝ × ℝ) × ℂ) :
    wishart2Unnorm S t x =
      (S.det.re ^ t * complexMultivariateGamma 2 t) * complexWishart2PDFReal t S x := by
  have hdS := re_det_pos_of_posDef hS
  have hG := complexMultivariateGamma_pos (p := 2) (by norm_num; exact ht)
  by_cases hx : IsComplexPosDef2 x
  · rw [wishart2Unnorm, Set.indicator_of_mem hx, complexWishart2PDFReal_of_posDef ht hS hx]
    field_simp [(rpow_pos_of_pos hdS t).ne', hG.ne']
  · rw [wishart2Unnorm, Set.indicator_of_notMem hx,
      complexWishart2PDFReal_of_not_isComplexPosDef2 t S hx, mul_zero]

private lemma integrable_wishart2Unnorm {t : ℝ} (ht : 1 < t) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) : Integrable (wishart2Unnorm S t) := by
  rw [show wishart2Unnorm S t = fun x ↦
      (S.det.re ^ t * complexMultivariateGamma 2 t) * complexWishart2PDFReal t S x from
    funext (wishart2Unnorm_eq_mul_pdf ht hS)]
  exact (integrable_complexWishart2PDFReal ht hS).const_mul _

private lemma integral_wishart2Unnorm {t : ℝ} (ht : 1 < t) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) : ∫ x, wishart2Unnorm S t x = S.det.re ^ t * complexMultivariateGamma 2 t := by
  rw [show wishart2Unnorm S t = fun x ↦
      (S.det.re ^ t * complexMultivariateGamma 2 t) * complexWishart2PDFReal t S x from
    funext (wishart2Unnorm_eq_mul_pdf ht hS), integral_const_mul,
    integral_complexWishart2PDFReal_eq_one ht hS, mul_one]

private lemma abs_log_mul_rpow_le {d t L ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (ht₁ : L - ε < t) (ht₂ : t < L + ε) :
    |Real.log d| * d ^ (t - 2) ≤ ε⁻¹ * (d ^ (L - 2 * ε - 2) + d ^ (L + 2 * ε - 2)) := by
  have hpos₁ : 0 ≤ d ^ (L - 2 * ε - 2) := rpow_nonneg hd.le _
  have hpos₂ : 0 ≤ d ^ (L + 2 * ε - 2) := rpow_nonneg hd.le _
  have hlog_pow : ∀ s : ℝ, s * Real.log d ≤ d ^ s := fun s ↦ by
    have h1 := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hd s)
    rw [Real.log_rpow hd] at h1; linarith
  rcases le_or_gt 1 d with hd1 | hd1
  · have hle : Real.log d ≤ ε⁻¹ * d ^ ε := by
      calc Real.log d = ε⁻¹ * (ε * Real.log d) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * d ^ ε := mul_le_mul_of_nonneg_left (hlog_pow ε) (inv_nonneg.mpr hε.le)
    calc |Real.log d| * d ^ (t - 2) = Real.log d * d ^ (t - 2) := by
          rw [abs_of_nonneg (log_nonneg hd1)]
      _ ≤ (ε⁻¹ * d ^ ε) * d ^ (L + ε - 2) := mul_le_mul hle
          (rpow_le_rpow_of_exponent_le hd1 (by linarith)) (rpow_nonneg hd.le _) (by positivity)
      _ = ε⁻¹ * d ^ (L + 2 * ε - 2) := by rw [mul_assoc, ← rpow_add hd]; congr 2; ring
      _ ≤ ε⁻¹ * (d ^ (L - 2 * ε - 2) + d ^ (L + 2 * ε - 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le)
  · have hle : -Real.log d ≤ ε⁻¹ * d ^ (-ε) := by
      have h1 := hlog_pow (-ε)
      calc -Real.log d = ε⁻¹ * (ε * (-Real.log d)) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * d ^ (-ε) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le)
    calc |Real.log d| * d ^ (t - 2) = (-Real.log d) * d ^ (t - 2) := by
          rw [abs_of_nonpos (log_nonpos hd.le hd1.le)]
      _ ≤ (ε⁻¹ * d ^ (-ε)) * d ^ (L - ε - 2) := mul_le_mul hle
          (rpow_le_rpow_of_exponent_ge hd hd1.le (by linarith))
          (rpow_nonneg hd.le _) (by positivity)
      _ = ε⁻¹ * d ^ (L - 2 * ε - 2) := by rw [mul_assoc, ← rpow_add hd]; congr 2; ring
      _ ≤ ε⁻¹ * (d ^ (L - 2 * ε - 2) + d ^ (L + 2 * ε - 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le)

private lemma hasDerivAt_wishart2Norm {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) :
    HasDerivAt (fun t : ℝ ↦ S.det.re ^ t * complexMultivariateGamma 2 t)
      ((S.det.re ^ L * complexMultivariateGamma 2 L) *
        (Real.log S.det.re + Real.digamma L + Real.digamma (L - 1))) L := by
  have hdS := re_det_pos_of_posDef hS
  have hreg₁ : ∀ m : ℕ, L ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hreg₂ : ∀ m : ℕ, L - 1 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  let g : ℝ → ℝ := fun t ↦
    t * Real.log S.det.re + Real.log π + Real.log (Gamma t) + Real.log (Gamma (t - 1))
  have hg : HasDerivAt g (Real.log S.det.re + Real.digamma L + Real.digamma (L - 1)) L := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log S.det.re + Real.log π)
        (Real.log S.det.re) L := by
      simpa using ((hasDerivAt_id L).mul_const (Real.log S.det.re)).add_const (Real.log π)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (Gamma (t - 1))) (Real.digamma (L - 1)) L := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasDerivAt_log_Gamma hreg₂).comp L ((hasDerivAt_id L).sub_const (1 : ℝ))
    exact (h1.add (Real.hasDerivAt_log_Gamma hreg₁)).add h3
  have hexp := hg.exp
  have heq : ∀ᶠ t in nhds L, exp (g t) = S.det.re ^ t * complexMultivariateGamma 2 t := by
    filter_upwards [Ioi_mem_nhds hL] with t (ht : 1 < t)
    dsimp only [g]
    rw [exp_add, exp_add, exp_add, mul_comm t (Real.log S.det.re), exp_log pi_pos,
      exp_log (Gamma_pos_of_pos (by linarith)), exp_log (Gamma_pos_of_pos (by linarith)),
      ← rpow_def_of_pos hdS, complexMultivariateGamma_two]; ring
  rw [heq.self_of_nhds] at hexp
  exact hexp.congr_of_eventuallyEq (heq.mono fun _ h ↦ h.symm)

private lemma integrable_and_hasDerivAt_wishart2Unnorm {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ Real.log (hermitianFin2 x).det.re * wishart2Unnorm S L x) ∧
      HasDerivAt (fun t : ℝ ↦ ∫ x, wishart2Unnorm S t x)
        (∫ x, Real.log (hermitianFin2 x).det.re * wishart2Unnorm S L x) L := by
  let ε : ℝ := (L - 1) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hLminus : 1 < L - 2 * ε := by dsimp only [ε]; linarith
  have hLplus : 1 < L + 2 * ε := by dsimp only [ε]; linarith
  let F' : ℝ → (ℝ × ℝ) × ℂ → ℝ := fun t x ↦
    Real.log (hermitianFin2 x).det.re * wishart2Unnorm S t x
  have hmeas_unnorm : ∀ t : ℝ, Measurable (wishart2Unnorm S t) := fun t ↦ by
    refine Measurable.indicator ?_ measurableSet_complexPosDefCone2
    rw [eq_hermitianFin2_of_isHermitian hS.isHermitian]
    simp_rw [re_det_hermitianFin2, re_trace_inv_mul_hermitianFin2]; fun_prop
  have hmeas_F' : Measurable (F' L) := by
    have hlog : Measurable (fun x : (ℝ × ℝ) × ℂ ↦ Real.log (hermitianFin2 x).det.re) := by
      simp_rw [re_det_hermitianFin2]; fun_prop
    exact hlog.mul (hmeas_unnorm L)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (L - ε) (L + ε)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun t ↦ (hmeas_unnorm t).aestronglyMeasurable)
    (integrable_wishart2Unnorm hL hS) hmeas_F'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht ↦ ?_)
    (((integrable_wishart2Unnorm hLminus hS).add (integrable_wishart2Unnorm hLplus hS)).const_mul
      ε⁻¹)
    (Filter.Eventually.of_forall fun x t _ ↦ ?_)
  · dsimp only [F', Pi.add_apply]
    by_cases hx : IsComplexPosDef2 x
    · have hd := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr hx)
      rw [wishart2Unnorm, wishart2Unnorm, wishart2Unnorm, Set.indicator_of_mem hx,
        Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (rpow_pos_of_pos hd _), abs_of_pos (exp_pos _), ← mul_assoc]
      have hmul := mul_le_mul_of_nonneg_right (abs_log_mul_rpow_le hd hε ht.1 ht.2)
        (exp_nonneg (-(S⁻¹ * hermitianFin2 x).trace.re))
      linarith
    · rw [wishart2Unnorm, wishart2Unnorm, wishart2Unnorm, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  · dsimp only [F']
    by_cases hx : IsComplexPosDef2 x
    · have hd := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr hx)
      have h1 : HasDerivAt (fun u : ℝ ↦ (hermitianFin2 x).det.re ^ (u - 2))
          (Real.log (hermitianFin2 x).det.re * (hermitianFin2 x).det.re ^ (t - 2)) t := by
        simpa using ((hasDerivAt_id t).sub_const 2).const_rpow hd
      have hfun : (fun u : ℝ ↦ wishart2Unnorm S u x) = fun u ↦
          (hermitianFin2 x).det.re ^ (u - 2) * exp (-(S⁻¹ * hermitianFin2 x).trace.re) :=
        funext fun u ↦ by rw [wishart2Unnorm, Set.indicator_of_mem hx]
      rw [hfun, wishart2Unnorm, Set.indicator_of_mem hx]
      convert h1.mul_const (exp (-(S⁻¹ * hermitianFin2 x).trace.re)) using 1; ring
    · have hfun : (fun u : ℝ ↦ wishart2Unnorm S u x) = fun _ ↦ 0 :=
        funext fun u ↦ by rw [wishart2Unnorm, Set.indicator_of_notMem hx]
      rw [hfun, wishart2Unnorm, Set.indicator_of_notMem hx, mul_zero]; exact hasDerivAt_const t 0

/-- Bochner integrability of $\log(\mathrm{Re}\det Z) \, f_{\mathcal{W}_2(L, S)}(Z)$ for $L > 1$
and $S \succ 0$. -/
theorem integrable_log_det_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦
      Real.log (hermitianFin2 x).det.re * complexWishart2PDFReal L S x) := by
  have hdS := re_det_pos_of_posDef hS
  have hG := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  have hC : S.det.re ^ L * complexMultivariateGamma 2 L ≠ 0 := by positivity
  refine ((integrable_and_hasDerivAt_wishart2Unnorm hL hS).1.const_mul
    (S.det.re ^ L * complexMultivariateGamma 2 L)⁻¹).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [wishart2Unnorm_eq_mul_pdf hL hS x]; field_simp [hC]

/-- Exact expected log-determinant under the unscaled $2 \times 2$ complex Wishart density:
$\int \log(\mathrm{Re}\det Z) \, f_{\mathcal{W}_2(L, S)}(Z)\,dZ =
\log(\mathrm{Re}\det S) + \psi(L) + \psi(L - 1)$. -/
theorem integral_log_det_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, Real.log (hermitianFin2 x).det.re * complexWishart2PDFReal L S x =
      Real.log S.det.re + Real.digamma L + Real.digamma (L - 1) := by
  have hdS := re_det_pos_of_posDef hS
  have hG := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  have hC : S.det.re ^ L * complexMultivariateGamma 2 L ≠ 0 := by positivity
  have hD1 := (integrable_and_hasDerivAt_wishart2Unnorm hL hS).2
  have hD2 := (hasDerivAt_wishart2Norm hL hS).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hL] with t (ht : 1 < t); exact integral_wishart2Unnorm ht hS)
  have heq := hD1.unique hD2
  have hscale : ∫ x : (ℝ × ℝ) × ℂ, Real.log (hermitianFin2 x).det.re * wishart2Unnorm S L x =
      (S.det.re ^ L * complexMultivariateGamma 2 L) *
        ∫ x : (ℝ × ℝ) × ℂ, Real.log (hermitianFin2 x).det.re * complexWishart2PDFReal L S x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [wishart2Unnorm_eq_mul_pdf hL hS x]; ring)
  rw [hscale] at heq; exact mul_left_cancel₀ hC heq

end TraceAndLogDet

/-! ### Section 4: Complex Wishart KL Divergence, Power Affinity, and Hellinger Affinity -/

private lemma relEntropy_complexWishart2_pointwise {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (x : (ℝ × ℝ) × ℂ) :
    complexWishart2PDFReal L₁ S₁ x *
        Real.log (complexWishart2PDFReal L₁ S₁ x / complexWishart2PDFReal L₂ S₂ x) =
      (L₁ - L₂) * (Real.log (hermitianFin2 x).det.re * complexWishart2PDFReal L₁ S₁ x) +
      (L₂ * Real.log S₂.det.re - L₁ * Real.log S₁.det.re +
        Real.log (complexMultivariateGamma 2 L₂ / complexMultivariateGamma 2 L₁)) *
        complexWishart2PDFReal L₁ S₁ x +
      (S₂⁻¹ * hermitianFin2 x).trace.re * complexWishart2PDFReal L₁ S₁ x -
      (S₁⁻¹ * hermitianFin2 x).trace.re * complexWishart2PDFReal L₁ S₁ x := by
  by_cases hx : IsComplexPosDef2 x
  · have hd := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr hx)
    have hd₁ := re_det_pos_of_posDef hS₁; have hd₂ := re_det_pos_of_posDef hS₂
    have hG₁ := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL₁)
    have hG₂ := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL₂)
    have hf₁ := complexWishart2PDFReal_pos hL₁ hS₁ hx
    have hf₂ := complexWishart2PDFReal_pos hL₂ hS₂ hx
    have hlog : Real.log (complexWishart2PDFReal L₁ S₁ x / complexWishart2PDFReal L₂ S₂ x) =
        (L₁ - L₂) * Real.log (hermitianFin2 x).det.re +
        (L₂ * Real.log S₂.det.re - L₁ * Real.log S₁.det.re +
          Real.log (complexMultivariateGamma 2 L₂ / complexMultivariateGamma 2 L₁)) +
        (S₂⁻¹ * hermitianFin2 x).trace.re - (S₁⁻¹ * hermitianFin2 x).trace.re := by
      rw [Real.log_div hf₁.ne' hf₂.ne', complexWishart2PDFReal_of_posDef hL₁ hS₁ hx,
        complexWishart2PDFReal_of_posDef hL₂ hS₂ hx,
        Real.log_mul (by positivity) (exp_pos _).ne',
        Real.log_mul (by positivity) (exp_pos _).ne',
        Real.log_div (rpow_pos_of_pos hd _).ne' (by positivity),
        Real.log_div (rpow_pos_of_pos hd _).ne' (by positivity),
        Real.log_mul (rpow_pos_of_pos hd₁ _).ne' hG₁.ne',
        Real.log_mul (rpow_pos_of_pos hd₂ _).ne' hG₂.ne',
        Real.log_rpow hd, Real.log_rpow hd, Real.log_rpow hd₁, Real.log_rpow hd₂,
        Real.log_exp, Real.log_exp, Real.log_div hG₂.ne' hG₁.ne']; ring
    rw [hlog]; ring
  · rw [complexWishart2PDFReal_of_not_isComplexPosDef2 L₁ S₁ hx]; ring

/-- Bochner integrability of the relative-entropy integrand between two unscaled $2 \times 2$
complex Wishart densities. -/
theorem integrable_relEntropy_complexWishart2PDFReal {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦
      complexWishart2PDFReal L₁ S₁ x *
        Real.log (complexWishart2PDFReal L₁ S₁ x / complexWishart2PDFReal L₂ S₂ x)) := by
  rw [show (fun x ↦ complexWishart2PDFReal L₁ S₁ x *
      Real.log (complexWishart2PDFReal L₁ S₁ x / complexWishart2PDFReal L₂ S₂ x)) = _ from
    funext (relEntropy_complexWishart2_pointwise hL₁ hL₂ hS₁ hS₂)]
  exact ((((integrable_log_det_complexWishart2PDFReal hL₁ hS₁).const_mul _).add
      ((integrable_complexWishart2PDFReal hL₁ hS₁).const_mul _)).add
    (integrable_trace_mul_complexWishart2PDFReal hL₁ hS₁ S₂⁻¹)).sub
    (integrable_trace_mul_complexWishart2PDFReal hL₁ hS₁ S₁⁻¹)

/-- **Closed-form KL divergence between unscaled $2 \times 2$ complex Wishart densities** for
general look parameters $L_1, L_2 > 1$ and $S_1, S_2 \succ 0$. -/
theorem complexWishart2KLDiv_eq {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityRelEntropy volume (complexWishart2PDFReal L₁ S₁) (complexWishart2PDFReal L₂ S₂) =
      Real.log (complexMultivariateGamma 2 L₂ / complexMultivariateGamma 2 L₁) +
        (L₁ - L₂) * (Real.digamma L₁ + Real.digamma (L₁ - 1)) +
        L₂ * Real.log (S₂.det.re / S₁.det.re) +
        L₁ * ((S₂⁻¹ * S₁).trace.re - 2) := by
  have hd₁ := re_det_pos_of_posDef hS₁; have hd₂ := re_det_pos_of_posDef hS₂
  let c : ℝ := L₂ * Real.log S₂.det.re - L₁ * Real.log S₁.det.re +
    Real.log (complexMultivariateGamma 2 L₂ / complexMultivariateGamma 2 L₁)
  let g₁ := fun x ↦ (L₁ - L₂) * (Real.log (hermitianFin2 x).det.re * complexWishart2PDFReal L₁ S₁ x)
  let g₂ := fun x ↦ c * complexWishart2PDFReal L₁ S₁ x
  let g₃ := fun x ↦ (S₂⁻¹ * hermitianFin2 x).trace.re * complexWishart2PDFReal L₁ S₁ x
  let g₄ := fun x ↦ (S₁⁻¹ * hermitianFin2 x).trace.re * complexWishart2PDFReal L₁ S₁ x
  have h1 : Integrable g₁ := (integrable_log_det_complexWishart2PDFReal hL₁ hS₁).const_mul _
  have h2 : Integrable g₂ := (integrable_complexWishart2PDFReal hL₁ hS₁).const_mul _
  have h3 : Integrable g₃ := integrable_trace_mul_complexWishart2PDFReal hL₁ hS₁ S₂⁻¹
  have h4 : Integrable g₄ := integrable_trace_mul_complexWishart2PDFReal hL₁ hS₁ S₁⁻¹
  have h12 : Integrable (fun x ↦ g₁ x + g₂ x) volume := h1.add h2
  have h123 : Integrable (fun x ↦ g₁ x + g₂ x + g₃ x) volume := h12.add h3
  have htr1 : (S₁⁻¹ * S₁).trace.re = 2 := by
    rw [Matrix.nonsing_inv_mul S₁ ((Matrix.isUnit_iff_isUnit_det S₁).mp hS₁.isUnit),
      Matrix.trace_one, Fintype.card_fin]; norm_num
  have hfun : (fun x ↦ complexWishart2PDFReal L₁ S₁ x *
      Real.log (complexWishart2PDFReal L₁ S₁ x / complexWishart2PDFReal L₂ S₂ x)) =
      fun x ↦ g₁ x + g₂ x + g₃ x - g₄ x :=
    funext (relEntropy_complexWishart2_pointwise hL₁ hL₂ hS₁ hS₂)
  rw [densityRelEntropy_def, hfun, integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2]
  dsimp only [g₁, g₂, g₃, g₄, c]
  rw [integral_const_mul, integral_const_mul, integral_log_det_complexWishart2PDFReal hL₁ hS₁,
    integral_complexWishart2PDFReal_eq_one hL₁ hS₁,
    integral_trace_mul_complexWishart2PDFReal hL₁ hS₁ S₂⁻¹,
    integral_trace_mul_complexWishart2PDFReal hL₁ hS₁ S₁⁻¹,
    htr1, Real.log_div hd₂.ne' hd₁.ne']; ring

/-- **Closed-form power affinity between unscaled $2 \times 2$ complex Wishart densities** for
general $\beta \in \mathbb{R}$ satisfying $\beta L_1 + (1 - \beta) L_2 > 1$ and
$\beta S_1^{-1} + (1 - \beta) S_2^{-1} \succ 0$. -/
theorem complexWishart2PowerAffinity_eq {β L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    (hν : 1 < β * L₁ + (1 - β) * L₂) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hΩ : (β • S₁⁻¹ + (1 - β) • S₂⁻¹).PosDef) :
    densityPowerAffinity volume β (complexWishart2PDFReal L₁ S₁) (complexWishart2PDFReal L₂ S₂) =
      (complexMultivariateGamma 2 (β * L₁ + (1 - β) * L₂) /
          (complexMultivariateGamma 2 L₁ ^ β * complexMultivariateGamma 2 L₂ ^ (1 - β))) /
        (S₁.det.re ^ (β * L₁) * S₂.det.re ^ ((1 - β) * L₂) *
          (β • S₁⁻¹ + (1 - β) • S₂⁻¹).det.re ^ (β * L₁ + (1 - β) * L₂)) := by
  set ν : ℝ := β * L₁ + (1 - β) * L₂
  set Ω : Matrix (Fin 2) (Fin 2) ℂ := β • S₁⁻¹ + (1 - β) • S₂⁻¹
  set C : ℝ := (complexMultivariateGamma 2 ν /
      (complexMultivariateGamma 2 L₁ ^ β * complexMultivariateGamma 2 L₂ ^ (1 - β))) /
    (S₁.det.re ^ (β * L₁) * S₂.det.re ^ ((1 - β) * L₂) * Ω.det.re ^ ν)
  have hΩinv : Ω⁻¹.PosDef := hΩ.inv
  have hΩinv_inv : (Ω⁻¹)⁻¹ = Ω :=
    Matrix.nonsing_inv_nonsing_inv Ω ((Matrix.isUnit_iff_isUnit_det Ω).mp hΩ.isUnit)
  have hd₁ := re_det_pos_of_posDef hS₁; have hd₂ := re_det_pos_of_posDef hS₂
  have hdΩ := re_det_pos_of_posDef hΩ
  have hG₁ := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL₁)
  have hG₂ := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL₂)
  have hGν := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hν)
  have hpt : ∀ x : (ℝ × ℝ) × ℂ,
      complexWishart2PDFReal L₁ S₁ x ^ β * complexWishart2PDFReal L₂ S₂ x ^ (1 - β) =
        C * complexWishart2PDFReal ν Ω⁻¹ x := fun x ↦ by
    by_cases hx : IsComplexPosDef2 x
    · have hd := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr hx)
      rw [complexWishart2PDFReal_of_posDef hL₁ hS₁ hx, complexWishart2PDFReal_of_posDef hL₂ hS₂ hx,
        complexWishart2PDFReal_of_posDef hν hΩinv hx, hΩinv_inv, re_det_inv_of_posDef hΩ,
        inv_rpow hdΩ.le, mul_rpow (by positivity) (exp_nonneg _),
        mul_rpow (by positivity) (exp_nonneg _), div_rpow (rpow_nonneg hd.le _) (by positivity),
        div_rpow (rpow_nonneg hd.le _) (by positivity), mul_rpow (rpow_nonneg hd₁.le _) hG₁.le,
        mul_rpow (rpow_nonneg hd₂.le _) hG₂.le, ← rpow_mul hd.le, ← rpow_mul hd.le,
        ← rpow_mul hd₁.le, ← rpow_mul hd₂.le, ← exp_mul, ← exp_mul]
      have hexp : exp (-(S₁⁻¹ * hermitianFin2 x).trace.re * β) *
          exp (-(S₂⁻¹ * hermitianFin2 x).trace.re * (1 - β)) =
          exp (-(Ω * hermitianFin2 x).trace.re) := by
        rw [← exp_add]; congr 1; dsimp only [Ω]
        simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul,
          Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      have hdet_pow : (hermitianFin2 x).det.re ^ ((L₁ - 2) * β) *
          (hermitianFin2 x).det.re ^ ((L₂ - 2) * (1 - β)) = (hermitianFin2 x).det.re ^ (ν - 2) := by
        rw [← rpow_add hd]; congr 1; dsimp only [ν]; ring
      dsimp only [C]
      rw [show L₁ * β = β * L₁ by ring, show L₂ * (1 - β) = (1 - β) * L₂ by ring]
      calc _ = ((hermitianFin2 x).det.re ^ ((L₁ - 2) * β) *
              (hermitianFin2 x).det.re ^ ((L₂ - 2) * (1 - β))) *
            (exp (-(S₁⁻¹ * hermitianFin2 x).trace.re * β) *
              exp (-(S₂⁻¹ * hermitianFin2 x).trace.re * (1 - β))) /
            (S₁.det.re ^ (β * L₁) * S₂.det.re ^ ((1 - β) * L₂) *
              (complexMultivariateGamma 2 L₁ ^ β * complexMultivariateGamma 2 L₂ ^ (1 - β))) := by
              ring
        _ = (hermitianFin2 x).det.re ^ (ν - 2) * exp (-(Ω * hermitianFin2 x).trace.re) /
            (S₁.det.re ^ (β * L₁) * S₂.det.re ^ ((1 - β) * L₂) *
              (complexMultivariateGamma 2 L₁ ^ β * complexMultivariateGamma 2 L₂ ^ (1 - β))) := by
              rw [hdet_pow, hexp]
        _ = _ := by
              field_simp [(rpow_pos_of_pos hd₁ _).ne', (rpow_pos_of_pos hd₂ _).ne',
                (rpow_pos_of_pos hdΩ _).ne', (rpow_pos_of_pos hG₁ _).ne',
                (rpow_pos_of_pos hG₂ _).ne', hGν.ne']
    · rw [complexWishart2PDFReal_of_not_isComplexPosDef2 L₁ S₁ hx,
        complexWishart2PDFReal_of_not_isComplexPosDef2 L₂ S₂ hx,
        complexWishart2PDFReal_of_not_isComplexPosDef2 ν Ω⁻¹ hx, mul_zero]
      by_cases hβ : β = 0
      · subst hβ; simp
      · rw [zero_rpow hβ, zero_mul]
  rw [densityPowerAffinity_def, show (fun x ↦
      complexWishart2PDFReal L₁ S₁ x ^ β * complexWishart2PDFReal L₂ S₂ x ^ (1 - β)) =
      fun x ↦ C * complexWishart2PDFReal ν Ω⁻¹ x from funext hpt,
    integral_const_mul, integral_complexWishart2PDFReal_eq_one hν hΩinv, mul_one]

/-- **Closed-form Hellinger affinity between unscaled $2 \times 2$ complex Wishart densities** for
general look parameters $L_1, L_2 > 1$ and $S_1, S_2 \succ 0$. -/
theorem complexWishart2HellingerAffinity_eq {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ x, √(complexWishart2PDFReal L₁ S₁ x * complexWishart2PDFReal L₂ S₂ x) =
      (complexMultivariateGamma 2 ((L₁ + L₂) / 2) /
          √(complexMultivariateGamma 2 L₁ * complexMultivariateGamma 2 L₂)) /
        (S₁.det.re ^ (L₁ / 2) * S₂.det.re ^ (L₂ / 2) *
          ((1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹)).det.re ^ ((L₁ + L₂) / 2)) := by
  have hG₁ := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL₁)
  rw [← densityPowerAffinity_half_eq_integral_sqrt
    (Filter.Eventually.of_forall (complexWishart2PDFReal_nonneg L₁ S₁))
    (Filter.Eventually.of_forall (complexWishart2PDFReal_nonneg L₂ S₂)),
    complexWishart2PowerAffinity_eq hL₁ hL₂ (by linarith) hS₁ hS₂
      (posDef_convex_comb_inv (by norm_num) (by norm_num) hS₁ hS₂)]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hΩ : (1 / 2 : ℝ) • S₁⁻¹ + (1 - 1 / 2 : ℝ) • S₂⁻¹ = (1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹) := by
    rw [h12, smul_add]
  rw [show (1 / 2 : ℝ) * L₁ + (1 - 1 / 2) * L₂ = (L₁ + L₂) / 2 by ring, hΩ, h12,
    show (1 / 2 : ℝ) * L₁ = L₁ / 2 by ring, show (1 / 2 : ℝ) * L₂ = L₂ / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hG₁.le]

/-- **General two-look KL divergence between scaled $2 \times 2$ complex Wishart densities** for
$L_1, L_2 > 1$ and $S_1, S_2 \succ 0$. -/
theorem scaledComplexWishart2KLDiv_eq {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityRelEntropy volume
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      Real.log (complexMultivariateGamma 2 L₂ / complexMultivariateGamma 2 L₁) +
        (L₁ - L₂) * (Real.digamma L₁ + Real.digamma (L₁ - 1)) +
        L₂ * Real.log ((L₂⁻¹ • S₂).det.re / (L₁⁻¹ • S₁).det.re) +
        L₁ * (((L₂⁻¹ • S₂)⁻¹ * (L₁⁻¹ • S₁)).trace.re - 2) := by
  rw [show scaledComplexWishart2PDFReal L₁ S₁ = complexWishart2PDFReal L₁ (L₁⁻¹ • S₁) from
      funext (scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₁ hS₁),
    show scaledComplexWishart2PDFReal L₂ S₂ = complexWishart2PDFReal L₂ (L₂⁻¹ • S₂) from
      funext (scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₂ hS₂)]
  exact complexWishart2KLDiv_eq hL₁ hL₂
    (hS₁.smul (inv_pos.mpr (by linarith))) (hS₂.smul (inv_pos.mpr (by linarith)))

/-- **Equal-look KL divergence between scaled $2 \times 2$ complex Wishart densities**: for
$L > 1$ and $S_1, S_2 \succ 0$,
$D_{\mathrm{KL}}(\mathcal{W}_2(L, S_1) \| \mathcal{W}_2(L, S_2)) =
L (\log(\mathrm{Re}\det S_2 / \mathrm{Re}\det S_1) +
\mathrm{Re}\,\mathrm{tr}(S_2^{-1} S_1) - 2)$. -/
theorem scaledComplexWishart2KLDiv_same_looks_eq {L : ℝ} (hL : 1 < L)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityRelEntropy volume
        (scaledComplexWishart2PDFReal L S₁) (scaledComplexWishart2PDFReal L S₂) =
      L * (Real.log (S₂.det.re / S₁.det.re) + (S₂⁻¹ * S₁).trace.re - 2) := by
  have hLpos : 0 < L := by linarith
  have hG := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  rw [scaledComplexWishart2KLDiv_eq hL hL hS₁ hS₂, div_self hG.ne', Real.log_one, sub_self,
    zero_mul, zero_add, zero_add, re_det_real_smul, re_det_real_smul,
    mul_div_mul_left _ _ (by positivity), inv_real_smul_of_posDef (inv_pos.mpr hLpos) hS₂,
    inv_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
  ring

/-- **General two-look power affinity between scaled $2 \times 2$ complex Wishart densities** for
$\beta \in [0, 1]$, $L_1, L_2 > 1$, and $S_1, S_2 \succ 0$. -/
theorem scaledComplexWishart2PowerAffinity_eq {β L₁ L₂ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityPowerAffinity volume β
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      (complexMultivariateGamma 2 (β * L₁ + (1 - β) * L₂) /
          (complexMultivariateGamma 2 L₁ ^ β * complexMultivariateGamma 2 L₂ ^ (1 - β))) /
        ((L₁⁻¹ • S₁).det.re ^ (β * L₁) * (L₂⁻¹ • S₂).det.re ^ ((1 - β) * L₂) *
          (β • (L₁⁻¹ • S₁)⁻¹ + (1 - β) • (L₂⁻¹ • S₂)⁻¹).det.re ^ (β * L₁ + (1 - β) * L₂)) := by
  have hLS₁ : (L₁⁻¹ • S₁).PosDef := hS₁.smul (inv_pos.mpr (by linarith))
  have hLS₂ : (L₂⁻¹ • S₂).PosDef := hS₂.smul (inv_pos.mpr (by linarith))
  have hν : 1 < β * L₁ + (1 - β) * L₂ := by
    rcases hβ₀.eq_or_lt with rfl | hpos
    · linarith
    · nlinarith
  rw [show scaledComplexWishart2PDFReal L₁ S₁ = complexWishart2PDFReal L₁ (L₁⁻¹ • S₁) from
      funext (scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₁ hS₁),
    show scaledComplexWishart2PDFReal L₂ S₂ = complexWishart2PDFReal L₂ (L₂⁻¹ • S₂) from
      funext (scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₂ hS₂)]
  exact complexWishart2PowerAffinity_eq hL₁ hL₂ hν hLS₁ hLS₂
    (posDef_convex_comb_inv hβ₀ hβ₁ hLS₁ hLS₂)

/-- **Equal-look power affinity between scaled $2 \times 2$ complex Wishart densities** for
$\beta \in [0, 1]$, $L > 1$, and $S_1, S_2 \succ 0$. -/
theorem scaledComplexWishart2PowerAffinity_same_looks_eq {β L : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hL : 1 < L) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityPowerAffinity volume β
        (scaledComplexWishart2PDFReal L S₁) (scaledComplexWishart2PDFReal L S₂) =
      1 / (S₁.det.re ^ (β * L) * S₂.det.re ^ ((1 - β) * L) *
        (β • S₁⁻¹ + (1 - β) • S₂⁻¹).det.re ^ L) := by
  have hLpos : 0 < L := by linarith
  have hd₁ := re_det_pos_of_posDef hS₁; have hd₂ := re_det_pos_of_posDef hS₂
  have hdΩ := re_det_pos_of_posDef (posDef_convex_comb_inv hβ₀ hβ₁ hS₁ hS₂)
  have hG := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  rw [scaledComplexWishart2PowerAffinity_eq hβ₀ hβ₁ hL hL hS₁ hS₂,
    show β * L + (1 - β) * L = L by ring, ← rpow_add hG, add_sub_cancel, rpow_one,
    div_self hG.ne', inv_real_smul_of_posDef (inv_pos.mpr hLpos) hS₁,
    inv_real_smul_of_posDef (inv_pos.mpr hLpos) hS₂, inv_inv,
    show β • (L • S₁⁻¹) + (1 - β) • (L • S₂⁻¹) = L • (β • S₁⁻¹ + (1 - β) • S₂⁻¹) by
      rw [smul_add, smul_comm β L S₁⁻¹, smul_comm (1 - β) L S₂⁻¹],
    re_det_real_smul, re_det_real_smul, re_det_real_smul,
    mul_rpow (by positivity) hd₁.le, mul_rpow (by positivity) hd₂.le,
    mul_rpow (by positivity) hdΩ.le]
  have hLcancel : (L⁻¹ ^ 2) ^ (β * L) * (L⁻¹ ^ 2) ^ ((1 - β) * L) * (L ^ 2) ^ L = 1 := by
    rw [← rpow_add (by positivity), show β * L + (1 - β) * L = L by ring,
      ← mul_rpow (by positivity) (by positivity), inv_pow, inv_mul_cancel₀ (by positivity),
      one_rpow]
  congr 1
  calc _ = ((L⁻¹ ^ 2) ^ (β * L) * (L⁻¹ ^ 2) ^ ((1 - β) * L) * (L ^ 2) ^ L) *
        (S₁.det.re ^ (β * L) * S₂.det.re ^ ((1 - β) * L) *
          (β • S₁⁻¹ + (1 - β) • S₂⁻¹).det.re ^ L) := by ring
    _ = _ := by rw [hLcancel, one_mul]

/-- **General two-look Hellinger affinity between scaled $2 \times 2$ complex Wishart densities**
for $L_1, L_2 > 1$ and $S_1, S_2 \succ 0$. -/
theorem scaledComplexWishart2HellingerAffinity_eq {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ x, √(scaledComplexWishart2PDFReal L₁ S₁ x * scaledComplexWishart2PDFReal L₂ S₂ x) =
      (complexMultivariateGamma 2 ((L₁ + L₂) / 2) /
          √(complexMultivariateGamma 2 L₁ * complexMultivariateGamma 2 L₂)) /
        ((L₁⁻¹ • S₁).det.re ^ (L₁ / 2) * (L₂⁻¹ • S₂).det.re ^ (L₂ / 2) *
          ((1 / 2 : ℝ) • ((L₁⁻¹ • S₁)⁻¹ + (L₂⁻¹ • S₂)⁻¹)).det.re ^ ((L₁ + L₂) / 2)) := by
  simp_rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₁ hS₁,
    scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₂ hS₂]
  exact complexWishart2HellingerAffinity_eq hL₁ hL₂
    (hS₁.smul (inv_pos.mpr (by linarith))) (hS₂.smul (inv_pos.mpr (by linarith)))

/-- **Equal-look Hellinger affinity between scaled $2 \times 2$ complex Wishart densities**: for
$L > 1$ and $S_1, S_2 \succ 0$,
$\int \sqrt{f_1 f_2} = \bigl(\sqrt{\mathrm{Re}\det S_1 \cdot \mathrm{Re}\det S_2} /
\mathrm{Re}\det(\tfrac{1}{2}(S_1 + S_2))\bigr)^L$. -/
theorem scaledComplexWishart2HellingerAffinity_same_looks_eq {L : ℝ} (hL : 1 < L)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ x, √(scaledComplexWishart2PDFReal L S₁ x * scaledComplexWishart2PDFReal L S₂ x) =
      (√(S₁.det.re * S₂.det.re) / ((1 / 2 : ℝ) • (S₁ + S₂)).det.re) ^ L := by
  have hd₁ := re_det_pos_of_posDef hS₁; have hd₂ := re_det_pos_of_posDef hS₂
  have hdavg := re_det_pos_of_posDef (posDef_half_add hS₁ hS₂)
  rw [← densityPowerAffinity_half_eq_integral_sqrt
    (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L S₁))
    (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg L S₂)),
    scaledComplexWishart2PowerAffinity_same_looks_eq (by norm_num) (by norm_num) hL hS₁ hS₂,
    show (1 / 2 : ℝ) • S₁⁻¹ + (1 - 1 / 2 : ℝ) • S₂⁻¹ = (1 / 2 : ℝ) • (S₁⁻¹ + S₂⁻¹) by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_add],
    re_det_half_add_inv hS₁ hS₂, div_rpow hdavg.le (mul_pos hd₁ hd₂).le,
    mul_rpow hd₁.le hd₂.le, div_rpow (sqrt_nonneg _) hdavg.le,
    Real.sqrt_eq_rpow, ← rpow_mul (mul_pos hd₁ hd₂).le, mul_rpow hd₁.le hd₂.le,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) * L = L / 2 by ring]
  have h1 : (S₁.det.re ^ (L / 2)) ^ 2 = S₁.det.re ^ L := by
    rw [sq, ← rpow_add hd₁]; congr 1; ring
  have h2 : (S₂.det.re ^ (L / 2)) ^ 2 = S₂.det.re ^ L := by
    rw [sq, ← rpow_add hd₂]; congr 1; ring
  field_simp [(rpow_pos_of_pos hd₁ _).ne', (rpow_pos_of_pos hd₂ _).ne',
    (rpow_pos_of_pos hdavg _).ne']
  rw [h1, h2]

/-! ### Section 5: Closed-Form Salicrú Stochastic Distances -/

private lemma densitySymKL_scaledComplexWishart2_eq_half_add_relEntropy {L₁ L₂ : ℝ}
    (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densitySymKL volume
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      (1 / 2 : ℝ) *
        (densityRelEntropy volume
            (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) +
          densityRelEntropy volume
            (scaledComplexWishart2PDFReal L₂ S₂) (scaledComplexWishart2PDFReal L₁ S₁)) := by
  let f₁ := scaledComplexWishart2PDFReal L₁ S₁; let f₂ := scaledComplexWishart2PDFReal L₂ S₂
  have hint₁₂ : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) := by
    dsimp only [f₁, f₂]
    simp_rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₁ hS₁,
      scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₂ hS₂]
    exact integrable_relEntropy_complexWishart2PDFReal hL₁ hL₂
      (hS₁.smul (inv_pos.mpr (by linarith))) (hS₂.smul (inv_pos.mpr (by linarith)))
  have hint₂₁ : Integrable (fun x ↦ f₂ x * Real.log (f₂ x / f₁ x)) := by
    dsimp only [f₁, f₂]
    simp_rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₁ hS₁,
      scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL₂ hS₂]
    exact integrable_relEntropy_complexWishart2PDFReal hL₂ hL₁
      (hS₂.smul (inv_pos.mpr (by linarith))) (hS₁.smul (inv_pos.mpr (by linarith)))
  have hpt : (fun x ↦ (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x)) =
      fun x ↦ f₁ x * Real.log (f₁ x / f₂ x) + f₂ x * Real.log (f₂ x / f₁ x) :=
    funext fun x ↦ by
      dsimp only [f₁, f₂]
      by_cases hx : IsComplexPosDef2 x
      · rw [Real.log_div (scaledComplexWishart2PDFReal_pos hL₁ hS₁ hx).ne'
            (scaledComplexWishart2PDFReal_pos hL₂ hS₂ hx).ne',
          Real.log_div (scaledComplexWishart2PDFReal_pos hL₂ hS₂ hx).ne'
            (scaledComplexWishart2PDFReal_pos hL₁ hS₁ hx).ne']; ring
      · rw [scaledComplexWishart2PDFReal_of_not_isComplexPosDef2 L₁ S₁ hx,
          scaledComplexWishart2PDFReal_of_not_isComplexPosDef2 L₂ S₂ hx]; simp
  rw [densitySymKL_def, hpt, integral_add hint₁₂ hint₂₁,
    densityRelEntropy_def, densityRelEntropy_def]

/-- **General two-look symmetrized KL distance** between $2 \times 2$ scaled complex Wishart
densities ($L_1, L_2 > 1$, $S_1, S_2 \succ 0$). -/
theorem densitySymKL_scaledComplexWishart2_eq {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densitySymKL volume
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      (1 / 2 : ℝ) *
        ((Real.log (complexMultivariateGamma 2 L₂ / complexMultivariateGamma 2 L₁) +
            (L₁ - L₂) * (Real.digamma L₁ + Real.digamma (L₁ - 1)) +
            L₂ * Real.log ((L₂⁻¹ • S₂).det.re / (L₁⁻¹ • S₁).det.re) +
            L₁ * (((L₂⁻¹ • S₂)⁻¹ * (L₁⁻¹ • S₁)).trace.re - 2)) +
          (Real.log (complexMultivariateGamma 2 L₁ / complexMultivariateGamma 2 L₂) +
            (L₂ - L₁) * (Real.digamma L₂ + Real.digamma (L₂ - 1)) +
            L₁ * Real.log ((L₁⁻¹ • S₁).det.re / (L₂⁻¹ • S₂).det.re) +
            L₂ * (((L₁⁻¹ • S₁)⁻¹ * (L₂⁻¹ • S₂)).trace.re - 2))) := by
  rw [densitySymKL_scaledComplexWishart2_eq_half_add_relEntropy hL₁ hL₂ hS₁ hS₂,
    scaledComplexWishart2KLDiv_eq hL₁ hL₂ hS₁ hS₂, scaledComplexWishart2KLDiv_eq hL₂ hL₁ hS₂ hS₁]

/-- **General two-look symmetrized Rényi distance** of order $\beta \in [0, 1]$ between
$2 \times 2$ scaled complex Wishart densities ($L_1, L_2 > 1$, $S_1, S_2 \succ 0$). -/
theorem densitySymRenyi_scaledComplexWishart2_eq {β L₁ L₂ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densitySymRenyi volume β
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      (1 / (β - 1)) * Real.log ((1 / 2 : ℝ) *
        ((complexMultivariateGamma 2 (β * L₁ + (1 - β) * L₂) /
            (complexMultivariateGamma 2 L₁ ^ β * complexMultivariateGamma 2 L₂ ^ (1 - β))) /
          ((L₁⁻¹ • S₁).det.re ^ (β * L₁) * (L₂⁻¹ • S₂).det.re ^ ((1 - β) * L₂) *
            (β • (L₁⁻¹ • S₁)⁻¹ + (1 - β) • (L₂⁻¹ • S₂)⁻¹).det.re ^
              (β * L₁ + (1 - β) * L₂)) +
          (complexMultivariateGamma 2 (β * L₂ + (1 - β) * L₁) /
            (complexMultivariateGamma 2 L₂ ^ β * complexMultivariateGamma 2 L₁ ^ (1 - β))) /
          ((L₂⁻¹ • S₂).det.re ^ (β * L₂) * (L₁⁻¹ • S₁).det.re ^ ((1 - β) * L₁) *
            (β • (L₂⁻¹ • S₂)⁻¹ + (1 - β) • (L₁⁻¹ • S₁)⁻¹).det.re ^
              (β * L₂ + (1 - β) * L₁)))) := by
  rw [densitySymRenyi_def, scaledComplexWishart2PowerAffinity_eq hβ₀ hβ₁ hL₁ hL₂ hS₁ hS₂,
    scaledComplexWishart2PowerAffinity_eq hβ₀ hβ₁ hL₂ hL₁ hS₂ hS₁]

/-- **General two-look Bhattacharyya distance** between $2 \times 2$ scaled complex Wishart
densities ($L_1, L_2 > 1$, $S_1, S_2 \succ 0$). -/
theorem densityBhattacharyya_scaledComplexWishart2_eq {L₁ L₂ : ℝ} (hL₁ : 1 < L₁) (hL₂ : 1 < L₂)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityBhattacharyya volume
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      -Real.log ((complexMultivariateGamma 2 ((L₁ + L₂) / 2) /
          √(complexMultivariateGamma 2 L₁ * complexMultivariateGamma 2 L₂)) /
        ((L₁⁻¹ • S₁).det.re ^ (L₁ / 2) * (L₂⁻¹ • S₂).det.re ^ (L₂ / 2) *
          ((1 / 2 : ℝ) • ((L₁⁻¹ • S₁)⁻¹ + (L₂⁻¹ • S₂)⁻¹)).det.re ^ ((L₁ + L₂) / 2))) := by
  rw [densityBhattacharyya_def, scaledComplexWishart2HellingerAffinity_eq hL₁ hL₂ hS₁ hS₂]

/-- **General two-look Hellinger contrast distance** between $2 \times 2$ scaled complex Wishart
densities ($L_1, L_2 > 1$, $S_1, S_2 \succ 0$). -/
theorem densityHellingerContrast_scaledComplexWishart2_eq {L₁ L₂ : ℝ}
    (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityHellingerContrast volume
        (scaledComplexWishart2PDFReal L₁ S₁) (scaledComplexWishart2PDFReal L₂ S₂) =
      1 - (complexMultivariateGamma 2 ((L₁ + L₂) / 2) /
          √(complexMultivariateGamma 2 L₁ * complexMultivariateGamma 2 L₂)) /
        ((L₁⁻¹ • S₁).det.re ^ (L₁ / 2) * (L₂⁻¹ • S₂).det.re ^ (L₂ / 2) *
          ((1 / 2 : ℝ) • ((L₁⁻¹ • S₁)⁻¹ + (L₂⁻¹ • S₂)⁻¹)).det.re ^ ((L₁ + L₂) / 2)) := by
  rw [densityHellingerContrast_def, scaledComplexWishart2HellingerAffinity_eq hL₁ hL₂ hS₁ hS₂]

/-- **Equal-look symmetrized KL distance** between $2 \times 2$ scaled complex Wishart densities:
$d_{\mathrm{KL}} = \frac{L}{2}(\mathrm{Re}\,\mathrm{tr}(S_2^{-1} S_1) +
\mathrm{Re}\,\mathrm{tr}(S_1^{-1} S_2) - 4)$. -/
theorem densitySymKL_scaledComplexWishart2_same_looks_eq {L : ℝ} (hL : 1 < L)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densitySymKL volume
        (scaledComplexWishart2PDFReal L S₁) (scaledComplexWishart2PDFReal L S₂) =
      (L / 2) * ((S₂⁻¹ * S₁).trace.re + (S₁⁻¹ * S₂).trace.re - 4) := by
  have hd₁ := re_det_pos_of_posDef hS₁; have hd₂ := re_det_pos_of_posDef hS₂
  rw [densitySymKL_scaledComplexWishart2_eq_half_add_relEntropy hL hL hS₁ hS₂,
    scaledComplexWishart2KLDiv_same_looks_eq hL hS₁ hS₂,
    scaledComplexWishart2KLDiv_same_looks_eq hL hS₂ hS₁,
    Real.log_div hd₂.ne' hd₁.ne', Real.log_div hd₁.ne' hd₂.ne']; ring

/-- **Equal-look symmetrized Rényi distance** of order $\beta \in [0, 1]$ between $2 \times 2$
scaled complex Wishart densities ($L > 1$, $S_1, S_2 \succ 0$). -/
theorem densitySymRenyi_scaledComplexWishart2_same_looks_eq {β L : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hL : 1 < L) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densitySymRenyi volume β
        (scaledComplexWishart2PDFReal L S₁) (scaledComplexWishart2PDFReal L S₂) =
      (1 / (β - 1)) * Real.log ((1 / 2 : ℝ) *
        (1 / (S₁.det.re ^ (β * L) * S₂.det.re ^ ((1 - β) * L) *
            (β • S₁⁻¹ + (1 - β) • S₂⁻¹).det.re ^ L) +
          1 / (S₂.det.re ^ (β * L) * S₁.det.re ^ ((1 - β) * L) *
            (β • S₂⁻¹ + (1 - β) • S₁⁻¹).det.re ^ L))) := by
  rw [densitySymRenyi_def, scaledComplexWishart2PowerAffinity_same_looks_eq hβ₀ hβ₁ hL hS₁ hS₂,
    scaledComplexWishart2PowerAffinity_same_looks_eq hβ₀ hβ₁ hL hS₂ hS₁]

/-- **Equal-look Bhattacharyya distance** between $2 \times 2$ scaled complex Wishart densities:
$d_{\mathrm{BA}} = -\log\bigl((\sqrt{\mathrm{Re}\det S_1 \cdot \mathrm{Re}\det S_2} /
\mathrm{Re}\det(\tfrac{1}{2}(S_1 + S_2)))^L\bigr)$. -/
theorem densityBhattacharyya_scaledComplexWishart2_same_looks_eq {L : ℝ} (hL : 1 < L)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityBhattacharyya volume
        (scaledComplexWishart2PDFReal L S₁) (scaledComplexWishart2PDFReal L S₂) =
      -Real.log ((√(S₁.det.re * S₂.det.re) / ((1 / 2 : ℝ) • (S₁ + S₂)).det.re) ^ L) := by
  rw [densityBhattacharyya_def, scaledComplexWishart2HellingerAffinity_same_looks_eq hL hS₁ hS₂]

/-- **Equal-look Hellinger contrast distance** between $2 \times 2$ scaled complex Wishart
densities:
$d_{\mathrm{H}} = 1 - (\sqrt{\mathrm{Re}\det S_1 \cdot \mathrm{Re}\det S_2} /
\mathrm{Re}\det(\tfrac{1}{2}(S_1 + S_2)))^L$. -/
theorem densityHellingerContrast_scaledComplexWishart2_same_looks_eq {L : ℝ} (hL : 1 < L)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    densityHellingerContrast volume
        (scaledComplexWishart2PDFReal L S₁) (scaledComplexWishart2PDFReal L S₂) =
      1 - (√(S₁.det.re * S₂.det.re) / ((1 / 2 : ℝ) • (S₁ + S₂)).det.re) ^ L := by
  rw [densityHellingerContrast_def, scaledComplexWishart2HellingerAffinity_same_looks_eq hL hS₁ hS₂]

/-! ### Section 6: Active Non-Vacuity Witness -/

/-- **Active non-vacuity witness**: at $L = 2$, $S_1 = I_2$, and $S_2 = 2 I_2$, both scaled
complex Wishart densities are probability densities with strictly positive symmetrized KL,
order-$1/2$ symmetrized Rényi, Bhattacharyya, and Hellinger contrast distances
(explicitly $1$, $-2\log(64/81)$, $-\log(64/81)$, and $17/81$). -/
theorem scaledComplexWishart2_two_one_two_salicru_distances_pos :
    let S₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let f₁ := scaledComplexWishart2PDFReal 2 S₁
    let f₂ := scaledComplexWishart2PDFReal 2 S₂
    IsProbDensity volume f₁ ∧ IsProbDensity volume f₂ ∧
      0 < densitySymKL volume f₁ f₂ ∧
      0 < densitySymRenyi volume (1 / 2) f₁ f₂ ∧
      0 < densityBhattacharyya volume f₁ f₂ ∧
      0 < densityHellingerContrast volume f₁ f₂ := by
  intro S₁ S₂ f₁ f₂
  have hL : (1 : ℝ) < 2 := by norm_num
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hS₂ : S₂.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hd₁ : S₁.det.re = 1 := by simp [S₁]
  have hd₂ : S₂.det.re = 4 := by dsimp only [S₂]; rw [re_det_real_smul]; norm_num
  have hsum : (1 / 2 : ℝ) • (S₁ + S₂) = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, S₂, Complex.real_smul] <;> norm_num
  have hdavg : ((1 / 2 : ℝ) • (S₁ + S₂)).det.re = 9 / 4 := by
    rw [hsum, re_det_real_smul]; norm_num
  have hsqrt4 : √(1 * 4 : ℝ) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have haff : (√(S₁.det.re * S₂.det.re) / ((1 / 2 : ℝ) • (S₁ + S₂)).det.re) ^ (2 : ℝ) =
      64 / 81 := by rw [hd₁, hd₂, hdavg, hsqrt4, rpow_two]; norm_num
  have htr₁₂ : (S₂⁻¹ * S₁).trace.re = 1 := by
    dsimp only [S₁, S₂]
    rw [inv_real_smul_of_posDef (by norm_num) Matrix.PosDef.one, inv_one, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul]; norm_num
  have htr₂₁ : (S₁⁻¹ * S₂).trace.re = 4 := by
    dsimp only [S₁, S₂]
    rw [inv_one, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Complex.real_smul]; norm_num
  have hBA_pos : 0 < densityBhattacharyya volume f₁ f₂ := by
    dsimp only [f₁, f₂]
    rw [densityBhattacharyya_scaledComplexWishart2_same_looks_eq hL hS₁ hS₂, haff, neg_pos]
    exact Real.log_neg (by norm_num) (by norm_num)
  refine ⟨isProbDensity_scaledComplexWishart2PDFReal hL hS₁,
    isProbDensity_scaledComplexWishart2PDFReal hL hS₂, ?_, ?_, hBA_pos, ?_⟩
  · dsimp only [f₁, f₂]
    rw [densitySymKL_scaledComplexWishart2_same_looks_eq hL hS₁ hS₂, htr₁₂, htr₂₁]; norm_num
  · rw [← two_mul_densityBhattacharyya_eq_densitySymRenyi_half
      (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg 2 S₁))
      (Filter.Eventually.of_forall (scaledComplexWishart2PDFReal_nonneg 2 S₂))]
    linarith
  · dsimp only [f₁, f₂]
    rw [densityHellingerContrast_scaledComplexWishart2_same_looks_eq hL hS₁ hS₂, haff]; norm_num

end ProbabilityTheory
