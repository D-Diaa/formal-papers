module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Potential-to-Gradient Interpolation with Bounded Variation Weights

For convex $L$-Lipschitz potentials $u, v \colon E \to \mathbb{R}$ on a finite-dimensional real
inner product space $E$ and a nonnegative weight $f \in \mathrm{BV}(E)$ with total variation
$B_f = |Df|(E)$, this module establishes the BV integration-by-parts Laplacian bound, the
first-order convex Taylor remainder bound, and the $L^q$-to-$L^2$ potential-to-gradient
interpolation inequalities ($1 \le q \le \infty$).

## Main declarations

* `TauCeti.convexTaylorRemainder`, `TauCeti.convexTaylorRemainder_def`,
  `TauCeti.convexTaylorRemainder_nonneg`: first-order convex Taylor remainder
  $R_u(x, h) = u(x + h) - u(x) - \langle \nabla u(x), h \rangle$ and its nonnegativity.
* `TauCeti.integrable_mul_trace_fderiv_gradient_of_memBV`,
  `TauCeti.integral_mul_trace_fderiv_gradient_eq_neg_integral_inner_polarDensity`,
  `TauCeti.integral_mul_trace_fderiv_gradient_le_of_memBV`: smooth Laplacian integration-by-parts
  identity and upper bound $\int f(x) \Delta u(x + z) \, dx \le L B_f$.
* `TauCeti.integral_convexTaylorRemainder_mul_le_of_memBV`,
  `TauCeti.integral_convexTaylorRemainder_mul_le_of_memBV_of_norm_eq_one`: nonsmooth convex
  remainder bound $\int R_u(x, t e) f(x) \, dx \le \frac{1}{2} L B_f t^2$ for $\|e\| \le 1$.
* `TauCeti.integral_norm_gradient_sub_sq_mul_le_of_memBV`,
  `TauCeti.integral_norm_gradient_sub_sq_withDensity_le_of_memBV`: potential-to-gradient
  interpolation for $1 \le q < \infty$ and its $q = 2$ `Measure.withDensity` specialization.
* `TauCeti.integral_norm_gradient_sub_sq_mul_le_eLpNorm_top_of_memBV`,
  `TauCeti.integral_norm_gradient_sub_sq_mul_le_iInf_eLpNorm_top_of_memBV`: $q = \infty$
  interpolation against single-shift and infimal $L^\infty(\rho)$ norms.
* `TauCeti.integral_norm_gradient_sub_sq_mul_eq_zero_of_lipschitz_zero`,
  `TauCeti.integral_norm_gradient_sub_sq_mul_eq_zero_of_ae_zero`: degenerate vanishing cases.
* `TauCeti.memBV_exp_neg_sq_div_two_real`,
  `TauCeti.exists_memBV_convex_lipschitz_interpolation_witness`,
  `TauCeti.exists_lipschitz_seq_not_interpolation_without_convexity`: active Gaussian BV witness
  and oscillatory counterexample demonstrating sharpness of the convexity hypothesis.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Metric Set ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace Convolution

namespace TauCeti

section Remainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The first-order Taylor remainder of `u : E → ℝ` at `x` in the displacement `h`:
`R_u(x, h) = u(x + h) - u(x) - ⟪∇ u x, h⟫`. -/
def convexTaylorRemainder (u : E → ℝ) (x h : E) : ℝ := u (x + h) - u x - ⟪gradient u x, h⟫

/-- Definitional formula for `TauCeti.convexTaylorRemainder`. -/
theorem convexTaylorRemainder_def (u : E → ℝ) (x h : E) :
    convexTaylorRemainder u x h = u (x + h) - u x - ⟪gradient u x, h⟫ := (rfl)

/-- At displacement `0`, the first-order convex Taylor remainder vanishes. -/
@[simp]
theorem convexTaylorRemainder_zero (u : E → ℝ) (x : E) : convexTaylorRemainder u x 0 = 0 := by
  simp [convexTaylorRemainder_def]

/-- For a convex function on `E`, the first-order Taylor remainder is nonnegative at every point
of differentiability. -/
theorem convexTaylorRemainder_nonneg {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u) {x : E}
    (hd : DifferentiableAt ℝ u x) (h : E) : 0 ≤ convexTaylorRemainder u x h := by
  have hle := hu.inner_gradient_sub_le hd (x + h)
  rw [add_sub_cancel_left] at hle; rw [convexTaylorRemainder_def]; linarith

end Remainder

section SmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma norm_grad_le {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ}
    (hLip : LipschitzWith (Real.toNNReal L) u) (x : E) : ‖gradient u x‖ ≤ L := by
  rw [norm_gradient_eq_norm_fderiv]
  simpa [Real.coe_toNNReal L hL] using norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := x)

private lemma cd1_grad {u : E → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (gradient u) :=
  hu.gradient_right (m := 1) (by norm_num)

private lemma isPos_hess {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hc : ConvexOn ℝ Set.univ u) (x : E) :
    (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E).IsPositive :=
  hc.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Eventually.of_forall fun y ↦ hu.differentiable (by decide) y)
    ((cd1_grad hu).differentiable (by decide) x).hasFDerivAt

private lemma trace_hess_nonneg {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hc : ConvexOn ℝ Set.univ u)
    (x : E) : 0 ≤ LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg fun i _ ↦ (isPos_hess hu hc x).inner_nonneg_right _

private lemma inner_hess_le_trace {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hc : ConvexOn ℝ Set.univ u)
    (x e : E) (he : ‖e‖ ≤ 1) :
    ⟪e, fderiv ℝ (gradient u) x e⟫ ≤ LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) := by
  have hpos := isPos_hess hu hc x
  by_cases he0 : e = 0
  · subst he0; simpa using trace_hess_nonneg hu hc x
  · have hne : 0 < ‖e‖ := norm_pos_iff.mpr he0
    set v : Fin 1 → E := fun _ ↦ ‖e‖⁻¹ • e
    have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
      have hij : i = j := Subsingleton.elim i j; subst hij
      simp only [↓reduceIte, v, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm]
      field_simp [hne.ne']
    have hsum := hpos.sum_re_inner_le_re_trace hv
    simp only [Fin.sum_univ_one, RCLike.re_to_real, v, ContinuousLinearMap.coe_coe,
      map_smul, real_inner_smul_left, real_inner_smul_right] at hsum
    have hnn : 0 ≤ ⟪e, fderiv ℝ (gradient u) x e⟫ := hpos.inner_nonneg_right e
    calc ⟪e, fderiv ℝ (gradient u) x e⟫
        = ‖e‖ ^ 2 * (‖e‖⁻¹ * (‖e‖⁻¹ * ⟪e, fderiv ℝ (gradient u) x e⟫)) := by field_simp [hne.ne']
      _ ≤ 1 * (‖e‖⁻¹ * (‖e‖⁻¹ * ⟪e, fderiv ℝ (gradient u) x e⟫)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg e]) (by positivity)
      _ ≤ LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) := by simpa using hsum

private lemma continuous_trace_fderiv {V : E → E} (hV : ContDiff ℝ 1 V) :
    Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) :=
  ((TauCeti.traceCLM ℝ E).continuous.comp (hV.continuous_fderiv (by decide))).congr fun x ↦
    TauCeti.traceCLM_apply (fderiv ℝ V x)

private lemma exists_cutoff_seq :
    ∃ (C : ℝ) (χ : ℕ → E → ℝ), 0 ≤ C ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n x, χ n x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, ∀ x, ‖x‖ < (n : ℝ) + 1 → χ n x = 1) ∧
      (∀ n : ℕ, ∀ x, ‖fderiv ℝ (χ n) x‖ ≤ C / ((n : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  choose χ hχ using fun n : ℕ ↦ hC ((n : ℝ) + 1) (hpos n)
  exact ⟨max C 0, χ, le_max_right _ _, fun n ↦ (hχ n).1, fun n ↦ (hχ n).2.1,
    fun n ↦ (hχ n).2.2.2.2.2.2, fun n x hx ↦ ((hχ n).2.2.1 x hx).self_of_nhds,
    fun n x ↦ ((hχ n).2.2.2.2.1 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (hpos n).le)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_cutoff_one {χ : ℕ → E → ℝ}
    (hχ1 : ∀ n : ℕ, ∀ x, ‖x‖ < (n : ℝ) + 1 → χ n x = 1) (x : E) :
    Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil ‖x‖)] with n hn
  have : (Nat.ceil ‖x‖ : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (hχ1 n x (by linarith [Nat.le_ceil ‖x‖])).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end SmoothHelpers

section BVHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma bv_loc {f : E → ℝ} (hf : MemBV volume ⊤ f) :
    LocallyIntegrableOn f (⊤ : Opens E) volume := hf.integrableOn.locallyIntegrableOn

private lemma bv_int {f : E → ℝ} (hf : MemBV volume ⊤ f) : Integrable f volume := by
  simpa using hf.integrableOn

private lemma bv_hfin {f : E → ℝ} (hf : MemBV volume ⊤ f) :
    ∀ K, IsCompact K → K ⊆ (⊤ : Opens E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U f ≠ ⊤ :=
  fun _ _ _ ↦ ⟨⊤, subset_univ _, hf.totalVariationOn_lt_top.ne⟩

private lemma var_fin {f : E → ℝ} (hf : MemBV volume ⊤ f) :
    IsFiniteMeasure (variationMeasure volume ⊤ f) :=
  ⟨by rw [variationMeasure_univ (bv_loc hf) (bv_hfin hf)]; exact hf.totalVariationOn_lt_top⟩

private lemma norm_integral_polar_le {f : E → ℝ} (hf : MemBV volume ⊤ f) {g : E → E} {M : ℝ}
    (hgb : ∀ x, ‖g x‖ ≤ M) :
    ‖∫ x : (⊤ : Opens E), ⟪g x, polarDensity volume ⊤ f x⟫ ∂variationMeasure volume ⊤ f‖ ≤
      M * (totalVariationOn volume ⊤ f).toReal := by
  have : IsFiniteMeasure (variationMeasure volume ⊤ f) := var_fin hf
  have hσ := ae_norm_polarDensity_eq_one (bv_loc hf) (bv_hfin hf)
  refine (norm_integral_le_of_norm_le_const (hσ.mono fun x hx ↦
    (norm_inner_le_norm _ _).trans (by simpa [hx] using hgb x))).trans_eq ?_
  rw [Measure.real, variationMeasure_univ (bv_loc hf) (bv_hfin hf)]

private lemma ibp_cutoff {f : E → ℝ} (hf : MemBV volume ⊤ f) {V : E → E} (hV : ContDiff ℝ 1 V)
    {M C : ℝ} (hC : 0 ≤ C) (hVb : ∀ x, ‖V x‖ ≤ M) {χ : E → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) :
    ∫ x, χ x * (f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) ∂volume +
        ∫ x, fderiv ℝ χ x (V x) * f x ∂volume =
      -∫ x : (⊤ : Opens E),
        χ x * ⟪V x, polarDensity volume ⊤ f x⟫ ∂variationMeasure volume ⊤ f := by
  have hfint := bv_int hf; have htr := continuous_trace_fderiv hV
  have heq := integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity
    (bv_loc hf) (bv_hfin hf) (φ := fun y ↦ χ y • V y)
    ((hχs.of_le (by simp)).smul hV) hχc.smul_right (subset_univ _)
  have h1 : Integrable (fun x ↦ χ x * (f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)))
      volume := by
    obtain ⟨K, hK⟩ := (hχs.continuous.mul htr).bounded_above_of_compact_support hχc.mul_right
    refine (hfint.norm.const_mul K).mono' (hχs.continuous.aestronglyMeasurable.mul
      (hfint.aestronglyMeasurable.mul htr.aestronglyMeasurable)) (Eventually.of_forall fun x ↦ ?_)
    rw [show χ x * (f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) =
        (χ x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) * f x by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  have h2 : Integrable (fun x ↦ fderiv ℝ χ x (V x) * f x) volume :=
    (hfint.norm.const_mul (C * M)).mono'
      (((hχs.continuous_fderiv (by simp)).clm_apply hV.continuous).aestronglyMeasurable.mul
        hfint.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((le_opNorm _ _).trans (mul_le_mul (hχd x) (hVb x) (norm_nonneg _) hC)) (norm_nonneg _))
  have hcongr :
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ χ y • V y) x : E →ₗ[ℝ] E) * f x ∂volume =
        ∫ x, χ x * (f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) ∂volume +
          ∫ x, fderiv ℝ χ x (V x) * f x ∂volume := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [trace_fderiv_smul (hχs.differentiable (by simp) x) (hV.differentiable (by decide) x)]; ring
  rw [← hcongr, heq]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_smul_left _ _ _)

private lemma integral_mul_trace_eq_neg_polar {f : E → ℝ} (hf : MemBV volume ⊤ f) {V : E → E}
    (hV : ContDiff ℝ 1 V) {M : ℝ} (hVb : ∀ x, ‖V x‖ ≤ M)
    (hint : Integrable (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) volume) :
    ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂volume =
      -∫ x : (⊤ : Opens E), ⟪V x, polarDensity volume ⊤ f x⟫ ∂variationMeasure volume ⊤ f := by
  obtain ⟨C, χ, hC, hχs, hχc, hχ01, hχ1, hχd⟩ := exists_cutoff_seq (E := E)
  have hfint := bv_int hf
  have hlim1 : Tendsto
      (fun n ↦ ∫ x, χ n x * (f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) ∂volume)
      atTop (𝓝 (∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂volume)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (hχs n).continuous.aestronglyMeasurable.mul hint.aestronglyMeasurable) hint.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hχ01 n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 n x).2)
      (Eventually.of_forall fun x ↦ by simpa using (tendsto_cutoff_one hχ1 x).mul_const _)
  have hlim2 : Tendsto (fun n ↦ ∫ x, fderiv ℝ (χ n) x (V x) * f x ∂volume) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n : ℕ ↦ C / ((n : ℝ) + 1) * M * ∫ x, ‖f x‖ ∂volume) (fun n ↦
      (norm_integral_le_of_norm_le (hfint.norm.const_mul _) (Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((le_opNorm _ _).trans (mul_le_mul (hχd n x) (hVb x) (norm_nonneg _) (by positivity)))
          (norm_nonneg _))).trans_eq (integral_const_mul _ _)) <| by
      have hinv : Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (hinv.mul_const M).mul_const (∫ x, ‖f x‖ ∂volume)
  have hlim3 : Tendsto (fun n ↦ -∫ x : (⊤ : Opens E),
        χ n x * ⟪V x, polarDensity volume ⊤ f x⟫ ∂variationMeasure volume ⊤ f) atTop
      (𝓝 (-∫ x : (⊤ : Opens E), ⟪V x, polarDensity volume ⊤ f x⟫
        ∂variationMeasure volume ⊤ f)) := by
    have : IsFiniteMeasure (variationMeasure volume ⊤ f) := var_fin hf
    have hσ := ae_norm_polarDensity_eq_one (bv_loc hf) (bv_hfin hf)
    have hintσ : Integrable (fun x : (⊤ : Opens E) ↦ ⟪V x, polarDensity volume ⊤ f x⟫)
        (variationMeasure volume ⊤ f) :=
      Integrable.of_bound (continuous_inner.measurable.comp
        ((hV.continuous.comp continuous_subtype_val).measurable.prodMk
          measurable_polarDensity)).aestronglyMeasurable M
        (hσ.mono fun x hx ↦ (norm_inner_le_norm _ _).trans (by simpa [hx] using hVb x))
    exact Tendsto.neg (tendsto_integral_of_dominated_convergence _
      (fun n ↦ ((hχs n).continuous.comp continuous_subtype_val).aestronglyMeasurable.mul
        hintσ.aestronglyMeasurable) hintσ.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hχ01 n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 n x).2)
      (Eventually.of_forall fun x ↦ by simpa using (tendsto_cutoff_one hχ1 x).mul_const _))
  exact tendsto_nhds_unique (by simpa using hlim1.add hlim2)
    (hlim3.congr fun n ↦ (ibp_cutoff hf hV (by positivity) hVb (hχs n) (hχc n) (hχd n)).symm)

end BVHelpers

section SmoothLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integrability of `f(x) Δu(x + z)` for smooth convex Lipschitz `u` and nonnegative BV `f`.**
For a nonnegative `f ∈ BV(E)` and a `C²` convex `L`-Lipschitz function `u : E → ℝ`, the product
`f(x) Δu(x + z)` is Lebesgue integrable for every shift `z : E`. -/
theorem integrable_mul_trace_fderiv_gradient_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hconv : ConvexOn ℝ Set.univ u) (hLip : LipschitzWith (Real.toNNReal L) u) (z : E) :
    Integrable (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E))
      volume := by
  obtain ⟨C, χ, hC, hχs, hχc, hχ01, hχ1, hχd⟩ := exists_cutoff_seq (E := E)
  have hfint := bv_int hf; set V : E → E := fun x ↦ gradient u (x + z)
  have hV : ContDiff ℝ 1 V := (cd1_grad hu).comp (contDiff_id.add contDiff_const)
  have hVd (x : E) : fderiv ℝ V x = fderiv ℝ (gradient u) (x + z) := fderiv_comp_add_right z
  have hVb (x : E) : ‖V x‖ ≤ L := norm_grad_le hL hLip (x + z)
  have htr : Continuous
      (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)) :=
    (continuous_trace_fderiv hV).congr fun x ↦ by rw [hVd x]
  have hnn : ∀ᵐ x ∂volume,
      0 ≤ f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E) :=
    hf0.mono fun x hx ↦ mul_nonneg hx (trace_hess_nonneg hu hconv (x + z))
  have hm : AEStronglyMeasurable
      (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)) volume :=
    hfint.aestronglyMeasurable.mul htr.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_congr_ae (hnn.mono fun _ hx ↦ Real.eNorm_of_nonneg hx)]
  have hfatou :
      ∫⁻ x, ENNReal.ofReal
          (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)) ∂volume ≤
        liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal
          (χ n x * (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)))
          ∂volume) atTop :=
    (lintegral_mono_ae (Eventually.of_forall fun x ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (by simpa using (tendsto_cutoff_one hχ1 x).mul_const _)).liminf_eq.symm.le)).trans
      (lintegral_liminf_le' fun n ↦
        ((hχs n).continuous.aestronglyMeasurable.mul hm).aemeasurable.ennreal_ofReal)
  have hstep (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal
          (χ n x * (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)))
          ∂volume ≤
        ENNReal.ofReal (L * (totalVariationOn volume ⊤ f).toReal + C * L * ∫ x, ‖f x‖ ∂volume) := by
    have hibp := ibp_cutoff hf hV (by positivity) hVb (hχs n) (hχc n) (hχd n)
    simp_rw [hVd] at hibp
    obtain ⟨K, hK⟩ := ((hχs n).continuous.mul htr).bounded_above_of_compact_support
      (hχc n).mul_right
    have h1int : Integrable (fun x ↦
        χ n x * (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)))
        volume := (hfint.norm.const_mul K).mono' ((hχs n).continuous.aestronglyMeasurable.mul hm)
      (Eventually.of_forall fun x ↦ by
        rw [show χ n x * (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)) =
            (χ n x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E)) * f x
          by ring, norm_mul]
        exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal h1int
      (hnn.mono fun x hx ↦ mul_nonneg (hχ01 n x).1 hx)]
    apply ENNReal.ofReal_le_ofReal
    have hb1 : -∫ x : (⊤ : Opens E),
        χ n x * ⟪V x, polarDensity volume ⊤ f x⟫ ∂variationMeasure volume ⊤ f ≤
          L * (totalVariationOn volume ⊤ f).toReal :=
      (neg_le_abs _).trans (by
        rw [← Real.norm_eq_abs, integral_congr_ae
          (Eventually.of_forall fun x ↦ (real_inner_smul_left _ _ _).symm)]
        refine norm_integral_polar_le hf (g := fun y ↦ χ n y • V y) fun x ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hχ01 n x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 n x).2).trans (hVb x))
    have hb2 : -∫ x, fderiv ℝ (χ n) x (V x) * f x ∂volume ≤ C * L * ∫ x, ‖f x‖ ∂volume := by
      refine (neg_le_abs _).trans ?_; rw [← Real.norm_eq_abs]
      have hdiv : C / ((n : ℝ) + 1) ≤ C := div_le_self hC (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (norm_integral_le_of_norm_le (hfint.norm.const_mul _) (Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          ((le_opNorm _ _).trans (mul_le_mul ((hχd n x).trans hdiv) (hVb x) (norm_nonneg _) hC))
          (norm_nonneg _))).trans_eq (integral_const_mul _ _)
    linarith
  exact (hfatou.trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hstep).frequently)).trans_lt
    ENNReal.ofReal_lt_top

/-- **Smooth Laplacian integration-by-parts identity.** For a nonnegative `f ∈ BV(E)` and a `C²`
convex `L`-Lipschitz function `u : E → ℝ`,
`∫ f(x) Δu(x + z) dx = -∫ ⟪∇u(x + z), σ_f(x)⟫ d|Df|(x)` for every shift `z : E`. -/
theorem integral_mul_trace_fderiv_gradient_eq_neg_integral_inner_polarDensity
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hconv : ConvexOn ℝ Set.univ u) (hLip : LipschitzWith (Real.toNNReal L) u) (z : E) :
    ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E) ∂volume =
      -∫ x : (⊤ : Opens E), ⟪gradient u (x + z), polarDensity volume ⊤ f x⟫
        ∂variationMeasure volume ⊤ f := by
  have hV : ContDiff ℝ 1 (fun x ↦ gradient u (x + z)) :=
    (cd1_grad hu).comp (contDiff_id.add contDiff_const)
  have hVd (x : E) : fderiv ℝ (fun y ↦ gradient u (y + z)) x = fderiv ℝ (gradient u) (x + z) :=
    fderiv_comp_add_right z
  have hint := integrable_mul_trace_fderiv_gradient_of_memBV hf0 hf hL hu hconv hLip z
  simpa only [hVd] using integral_mul_trace_eq_neg_polar hf hV
    (fun x ↦ norm_grad_le hL hLip (x + z)) (by simpa only [hVd] using hint)

/-- **Smooth Laplacian BV upper bound.** For a nonnegative `f ∈ BV(E)` and a `C²` convex
`L`-Lipschitz function `u : E → ℝ`,
`∫ f(x) Δu(x + z) dx ≤ L |Df|(E)` for every shift `z : E`. -/
theorem integral_mul_trace_fderiv_gradient_le_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hconv : ConvexOn ℝ Set.univ u) (hLip : LipschitzWith (Real.toNNReal L) u) (z : E) :
    ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) (x + z) : E →ₗ[ℝ] E) ∂volume ≤
      L * (totalVariationOn volume ⊤ f).toReal := by
  rw [integral_mul_trace_fderiv_gradient_eq_neg_integral_inner_polarDensity
    hf0 hf hL hu hconv hLip z]
  exact (neg_le_abs _).trans (by
    rw [← Real.norm_eq_abs]; exact norm_integral_polar_le hf (fun x ↦ norm_grad_le hL hLip (x + z)))

end SmoothLaplacian

section Mollification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def mollify (u : E → ℝ) (n : ℕ) : E → ℝ :=
  (ContDiffBump.shrinking (c := (0 : E)) one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] u

private lemma cd_mollify {L : ℝ} {u : E → ℝ} (hLip : LipschitzWith (Real.toNNReal L) u) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify u n) :=
  (ContDiffBump.shrinking (c := (0 : E)) one_pos n).hasCompactSupport_normed
    |>.contDiff_convolution_left _ (ContDiffBump.shrinking (c := (0 : E)) one_pos n).contDiff_normed
    hLip.continuous.locallyIntegrable

private lemma lip_mollify {L : ℝ} {u : E → ℝ} (hLip : LipschitzWith (Real.toNNReal L) u) (n : ℕ) :
    LipschitzWith (Real.toNNReal L) (mollify u n) := hLip.normed_convolution _

private lemma conv_mollify {L : ℝ} {u : E → ℝ} (hconv : ConvexOn ℝ Set.univ u)
    (hLip : LipschitzWith (Real.toNNReal L) u) (n : ℕ) : ConvexOn ℝ Set.univ (mollify u n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set ρ := ContDiffBump.shrinking (c := (0 : E)) one_pos n
  have hex := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (μ := volume) ρ.integrable_normed.locallyIntegrable hLip.continuous
  have hix (z : E) : Integrable (fun t ↦ ρ.normed volume t * u (z - t)) volume := by
    simpa [lsmul_apply, smul_eq_mul] using (hex z).integrable
  simp only [mollify, convolution_def, lsmul_apply, smul_eq_mul]
  calc ∫ t, ρ.normed volume t * u (a • x + b • y - t) ∂volume
      ≤ ∫ t, (a * (ρ.normed volume t * u (x - t)) + b * (ρ.normed volume t * u (y - t))) ∂volume :=
        integral_mono (hix _) (((hix x).const_mul a).add ((hix y).const_mul b)) fun t ↦ by
          rw [show a • x + b • y - t = a • (x - t) + b • (y - t) by
            rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]]
          have hcu := hconv.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
          simp only [smul_eq_mul] at hcu; nlinarith [ρ.nonneg_normed (μ := volume) t]
    _ = a * ∫ t, ρ.normed volume t * u (x - t) ∂volume +
          b * ∫ t, ρ.normed volume t * u (y - t) ∂volume := by
        rw [integral_add ((hix x).const_mul a) ((hix y).const_mul b),
          integral_const_mul, integral_const_mul]

private lemma abs_mollify_sub_le {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ}
    (hLip : LipschitzWith (Real.toNNReal L) u) (n : ℕ) (x : E) :
    |mollify u n x - u x| ≤ L / ((n : ℝ) + 1) := by
  set ρ := ContDiffBump.shrinking (c := (0 : E)) one_pos n
  have hdist : dist (mollify u n x) (u x) ≤ L / ((n : ℝ) + 1) :=
    ρ.dist_normed_convolution_le (μ := volume) hLip.continuous.aestronglyMeasurable fun y hy ↦ by
      have h1 := hLip.dist_le_mul y x; rw [Real.coe_toNNReal L hL] at h1
      rw [Metric.mem_ball, ContDiffBump.rOut_shrinking] at hy
      calc dist (u y) (u x) ≤ L * dist y x := h1
        _ ≤ L * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hy.le hL
        _ = L / ((n : ℝ) + 1) := by ring
  simpa [Real.dist_eq] using hdist

private lemma abs_mollify_diff_le {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    (n : ℕ) (c : ℝ) (x : E) :
    |mollify u n x - mollify v n x - c| ≤ |u x - v x - c| + 2 * (L / ((n : ℝ) + 1)) := by
  rw [show mollify u n x - mollify v n x - c =
    (u x - v x - c) + ((mollify u n x - u x) - (mollify v n x - v x)) by ring]
  linarith [abs_add_le (u x - v x - c) ((mollify u n x - u x) - (mollify v n x - v x)),
    abs_sub (mollify u n x - u x) (mollify v n x - v x),
    abs_mollify_sub_le hL hLu n x, abs_mollify_sub_le hL hLv n x]

private lemma tendsto_mollify {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ}
    (hLip : LipschitzWith (Real.toNNReal L) u) (x : E) :
    Tendsto (fun n ↦ mollify u n x) atTop (𝓝 (u x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using abs_mollify_sub_le hL hLip n x)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma ae_tendsto_grad_mollify {L : ℝ} {u : E → ℝ}
    (hLip : LipschitzWith (Real.toNNReal L) u) :
    ∀ᵐ x ∂volume, Tendsto (fun n ↦ gradient (mollify u n) x) atTop (𝓝 (gradient u x)) := by
  set b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ᵐ x ∂volume, ∀ i,
      Tendsto (fun n ↦ fderiv ℝ (mollify u n) x (b i)) atTop (𝓝 (lineDeriv ℝ u x (b i))) :=
    ae_all_iff.mpr fun i ↦ hLip.ae_tendsto_fderiv_normed_convolution_apply (C := 2)
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le) (b i)
  filter_upwards [hcoord, hLip.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem
    (s := Set.univ) isOpen_univ] with x hcx hdx
  have hdx' := hdx (mem_univ x)
  have hsum : Tendsto (fun n ↦ ∑ i, ⟪b i, gradient (mollify u n) x⟫ • b i) atTop
      (𝓝 (∑ i, ⟪b i, gradient u x⟫ • b i)) :=
    tendsto_finset_sum_seq Finset.univ fun i _ ↦ by
      have hi : Tendsto (fun n ↦ ⟪b i, gradient (mollify u n) x⟫) atTop
          (𝓝 ⟪b i, gradient u x⟫) := by
        have h1 := hcx i
        rw [hdx'.lineDeriv_eq_fderiv, ← toDual_gradient (𝕜 := ℝ) (f := u) (x := x),
          InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1
        refine h1.congr fun n ↦ ?_
        rw [← toDual_gradient (𝕜 := ℝ) (f := mollify u n) (x := x),
          InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact hi.smul_const (b i)
  refine (hsum.congr' (Eventually.of_forall fun n ↦
    b.sum_repr' (gradient (mollify u n) x))).trans ?_
  rw [b.sum_repr' (gradient u x)]

private lemma tendsto_int_grad_mollify_sq {f : E → ℝ} (hf : MemBV volume ⊤ f) {L : ℝ} (hL : 0 ≤ L)
    {u v : E → ℝ} (hLu : LipschitzWith (Real.toNNReal L) u)
    (hLv : LipschitzWith (Real.toNNReal L) v) :
    Tendsto
      (fun n ↦ ∫ x, ‖gradient (mollify u n) x - gradient (mollify v n) x‖ ^ 2 * f x ∂volume)
      atTop (𝓝 (∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume)) := by
  have hfint := bv_int hf
  refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * L ^ 2 * ‖f x‖)
    (fun n ↦ ((((cd_mollify hLu n).continuous_gradient (by simp)).sub
      ((cd_mollify hLv n).continuous_gradient (by simp))).norm.pow 2).aestronglyMeasurable.mul
      hfint.aestronglyMeasurable) (hfint.norm.const_mul _)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖gradient (mollify u n) x - gradient (mollify v n) x‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by
        linarith [norm_grad_le hL (lip_mollify hLu n) x, norm_grad_le hL (lip_mollify hLv n) x])
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg (gradient (mollify u n) x - gradient (mollify v n) x)])
      (norm_nonneg _)
  · filter_upwards [ae_tendsto_grad_mollify hLu, ae_tendsto_grad_mollify hLv] with x hxu hxv
    exact ((hxu.sub hxv).norm.pow 2).mul_const (f x)

end Mollification

section ConvexRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_remainder_mul_le_smooth {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hf : MemBV volume ⊤ f) {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hconv : ConvexOn ℝ Set.univ u) (hLip : LipschitzWith (Real.toNNReal L) u)
    {e : E} (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, convexTaylorRemainder u x (t • e) * f x ∂volume ≤
      (1 / 2) * L * (totalVariationOn volume ⊤ f).toReal * t ^ 2 := by
  have hfint := bv_int hf; have hgu1 := cd1_grad hu
  have htaylor (x : E) :
      convexTaylorRemainder u x (t • e) =
        ∫ s in Ioc 0 t, (t - s) * ⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫ ∂volume := by
    have hline (s : ℝ) : HasDerivAt (fun r : ℝ ↦ x + r • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    have hg1 (s : ℝ) : HasDerivAt (fun r ↦ u (x + r • e)) ⟪gradient u (x + s • e), e⟫ s := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        ((hu.differentiable (by decide) (x + s • e)).hasGradientAt.hasFDerivAt).comp_hasDerivAt
          s (hline s)
    have hg2 (s : ℝ) : HasDerivAt (fun r ↦ ⟪gradient u (x + r • e), e⟫)
        ⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫ s := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s
          ((hgu1.differentiable (by decide) (x + s • e)).hasFDerivAt.comp_hasDerivAt s (hline s))
    have hcg'' : Continuous (fun s : ℝ ↦ ⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫) :=
      continuous_const.inner (((hgu1.continuous_fderiv (by decide)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const)
    have hF (s : ℝ) : HasDerivAt (fun r ↦ u (x + r • e) + (t - r) * ⟪gradient u (x + r • e), e⟫)
        ((t - s) * ⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (0 - 1) s :=
        (hasDerivAt_const s t).sub (hasDerivAt_id s)
      convert (hg1 s).add (hsub.mul (hg2 s)) using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (((continuous_const.sub continuous_id).mul hcg'').intervalIntegrable 0 t)
    rw [intervalIntegral.integral_of_le ht] at hftc
    rw [hftc, convexTaylorRemainder_def]
    simp only [sub_self, zero_mul, add_zero, zero_smul, sub_zero, real_inner_smul_right]; ring
  let H : ℝ × E → ℝ := fun p ↦ (t - p.1) * ⟪e, fderiv ℝ (gradient u) (p.2 + p.1 • e) e⟫ * f p.2
  have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioc 0 t)).prod volume) :=
    ((continuous_const.sub continuous_fst).mul (continuous_const.inner
      (((hgu1.continuous_fderiv (by decide)).comp
        (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const))).aestronglyMeasurable.mul
      (hfint.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hslice_int (s : ℝ) :
      Integrable (fun x ↦ ⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫ * f x) volume := by
    have htr_int := integrable_mul_trace_fderiv_gradient_of_memBV hf0 hf hL hu hconv hLip (s • e)
    refine htr_int.norm.mono' ((continuous_const.inner (((hgu1.continuous_fderiv (by decide)).comp
      (continuous_id.add continuous_const)).clm_apply continuous_const)).aestronglyMeasurable.mul
      hfint.aestronglyMeasurable) (hf0.mono fun x (hx : 0 ≤ f x) ↦ ?_)
    have hnn : 0 ≤ ⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫ :=
      (isPos_hess hu hconv (x + s • e)).inner_nonneg_right e
    rw [Real.norm_of_nonneg (mul_nonneg hnn hx),
      Real.norm_of_nonneg (mul_nonneg hx (trace_hess_nonneg hu hconv (x + s • e))), mul_comm (f x)]
    exact mul_le_mul_of_nonneg_right (inner_hess_le_trace hu hconv (x + s • e) e he) hx
  have hslice_le (s : ℝ) (hs : s ∈ Ioc 0 t) :
      ∫ x, H (s, x) ∂volume ≤ (t - s) * (L * (totalVariationOn volume ⊤ f).toReal) := by
    rw [show (fun x ↦ H (s, x)) = fun x ↦ (t - s) * (⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫ * f x)
      by ext x; simp [H, mul_assoc], integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_mono_ae (hslice_int s)
      (integrable_mul_trace_fderiv_gradient_of_memBV hf0 hf hL hu hconv hLip (s • e))
      (hf0.mono fun x (hx : 0 ≤ f x) ↦ by
        dsimp only; rw [mul_comm (f x)]
        exact mul_le_mul_of_nonneg_right (inner_hess_le_trace hu hconv (x + s • e) e he) hx)).trans
      (integral_mul_trace_fderiv_gradient_le_of_memBV hf0 hf hL hu hconv hLip (s • e)))
      (sub_nonneg.mpr hs.2)
  have hdom_lin : IntegrableOn (fun s : ℝ ↦ (t - s) * (L * (totalVariationOn volume ⊤ f).toReal))
      (Ioc 0 t) volume :=
    ((continuous_const.sub continuous_id).mul continuous_const).integrableOn_Ioc
  have hH_int : Integrable H ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨Eventually.of_forall fun s ↦ by
      rw [show (fun x ↦ H (s, x)) =
        fun x ↦ (t - s) * (⟪e, fderiv ℝ (gradient u) (x + s • e) e⟫ * f x) by
        ext x; simp [H, mul_assoc]]
      exact (hslice_int s).const_mul _, hdom_lin.mono' hH_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn : ∀ᵐ x ∂volume, 0 ≤ H (s, x) := hf0.mono fun x hx ↦ mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2) ((isPos_hess hu hconv (x + s • e)).inner_nonneg_right e)) hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (hnn.mono fun _ hx ↦ Real.norm_of_nonneg hx)]
    exact hslice_le s hs
  calc ∫ x, convexTaylorRemainder u x (t • e) * f x ∂volume
      = ∫ x, (∫ s in Ioc 0 t, H (s, x) ∂volume) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [htaylor x, ← integral_mul_const])
    _ = ∫ s in Ioc 0 t, (∫ x, H (s, x) ∂volume) ∂volume := by
        rw [← integral_prod_symm H hH_int, integral_prod H hH_int]
    _ ≤ ∫ s in Ioc 0 t, (t - s) * (L * (totalVariationOn volume ⊤ f).toReal) ∂volume :=
        setIntegral_mono_on hH_int.integral_prod_left hdom_lin measurableSet_Ioc hslice_le
    _ = (1 / 2) * L * (totalVariationOn volume ⊤ f).toReal * t ^ 2 := by
        have htri : ∫ s in (0 : ℝ)..t, (t - s) = t ^ 2 / 2 := by
          rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ t) (g := fun s : ℝ ↦ s)
            intervalIntegrable_const ((continuous_id (X := ℝ)).intervalIntegrable 0 t),
            intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_mul_const, htri]; ring

/-- **Convex Taylor remainder bound under BV weights.** For a nonnegative `f ∈ BV(E)`, a convex
`L`-Lipschitz function `u : E → ℝ`, a direction `e : E` with `‖e‖ ≤ 1`, and `t ≥ 0`,
`∫ (u(x + t e) - u(x) - t ⟪∇u(x), e⟫) f(x) dx ≤ (1 / 2) L |Df|(E) t²`. -/
theorem integral_convexTaylorRemainder_mul_le_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ} (hconv : ConvexOn ℝ Set.univ u)
    (hLip : LipschitzWith (Real.toNNReal L) u) {e : E} (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, convexTaylorRemainder u x (t • e) * f x ∂volume ≤
      (1 / 2) * L * (totalVariationOn volume ⊤ f).toReal * t ^ 2 := by
  have hfint := bv_int hf
  have hlim : Tendsto (fun n ↦ ∫ x, convexTaylorRemainder (mollify u n) x (t • e) * f x ∂volume)
      atTop (𝓝 (∫ x, convexTaylorRemainder u x (t • e) * f x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * L * t) * ‖f x‖)
      (fun n ↦ ((((cd_mollify hLip n).continuous.comp (continuous_id.add continuous_const)).sub
        (cd_mollify hLip n).continuous).sub
        (((cd_mollify hLip n).continuous_gradient (by simp)).inner
          continuous_const)).aestronglyMeasurable.mul hfint.aestronglyMeasurable)
      (hfint.norm.const_mul _) (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hLipn := lip_mollify hLip n
      have h1 : |mollify u n (x + t • e) - mollify u n x| ≤ L * t := by
        have hd := hLipn.dist_le_mul (x + t • e) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht,
          Real.coe_toNNReal L hL] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht he) hL)
      have h2 : |⟪gradient (mollify u n) x, t • e⟫| ≤ L * t := by
        rw [← Real.norm_eq_abs]; refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht]
        exact (mul_le_mul (norm_grad_le hL hLipn x) (mul_le_mul_of_nonneg_left he ht)
          (by positivity) hL).trans_eq (by ring)
      rw [convexTaylorRemainder_def, Real.norm_eq_abs]
      linarith [abs_sub (mollify u n (x + t • e) - mollify u n x) ⟪gradient (mollify u n) x, t • e⟫]
    · filter_upwards [ae_tendsto_grad_mollify hLip] with x hx
      exact (((tendsto_mollify hL hLip (x + t • e)).sub (tendsto_mollify hL hLip x)).sub
        (Filter.Tendsto.inner (𝕜 := ℝ) hx tendsto_const_nhds)).mul_const (f x)
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
    integral_remainder_mul_le_smooth hf0 hf hL ((cd_mollify hLip n).of_le (by simp))
      (conv_mollify hconv hLip n) (lip_mollify hLip n) he ht)

/-- Unit-vector specialization of `TauCeti.integral_convexTaylorRemainder_mul_le_of_memBV`. -/
theorem integral_convexTaylorRemainder_mul_le_of_memBV_of_norm_eq_one
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u : E → ℝ} (hconv : ConvexOn ℝ Set.univ u)
    (hLip : LipschitzWith (Real.toNNReal L) u) {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (u (x + t • e) - u x - t * ⟪gradient u x, e⟫) * f x ∂volume ≤
      (1 / 2) * L * (totalVariationOn volume ⊤ f).toReal * t ^ 2 := by
  simpa only [convexTaylorRemainder_def, real_inner_smul_right] using
    integral_convexTaylorRemainder_mul_le_of_memBV hf0 hf hL hconv hLip he.le ht

end ConvexRemainder

section Truncation

private def trunc (t s : ℝ) : ℝ := max (-t) (min s t)

private lemma abs_trunc_le {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : |trunc t s| ≤ t := by
  rw [abs_le, trunc]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma lip_trunc (t : ℝ) : LipschitzWith 1 (trunc t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, trunc, trunc]
  have h1 : |min x t - min y t| ≤ |x - y| := by
    simpa [sub_self] using abs_min_sub_min_le_max x t y t
  have h2 : |max (-t) (min x t) - max (-t) (min y t)| ≤ |min x t - min y t| := by
    simpa [sub_self] using abs_max_sub_max_le_max (-t) (min x t) (-t) (min y t)
  exact h2.trans h1

private def smoothTrunc (t : ℝ) (n : ℕ) : ℝ → ℝ :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] trunc t

private lemma cd_smoothTrunc (t : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (smoothTrunc t n) :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).hasCompactSupport_normed
    |>.contDiff_convolution_left _ (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).contDiff_normed
    (lip_trunc t).continuous.locallyIntegrable

private lemma abs_smoothTrunc_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (s : ℝ) :
    |smoothTrunc t n s| ≤ t := by
  simpa [smoothTrunc, Real.norm_eq_abs] using
    (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).norm_normed_convolution_le
      (μ := volume) (g := trunc t) (fun r ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le ht r) s

private lemma deriv_smoothTrunc_bounds {t : ℝ} (n : ℕ) (s : ℝ) :
    0 ≤ deriv (smoothTrunc t n) s ∧ deriv (smoothTrunc t n) s ≤ 1 := by
  have hLip : LipschitzWith 1 (smoothTrunc t n) := (lip_trunc t).normed_convolution _
  have hmono : Monotone (smoothTrunc t n) := fun a b hab ↦ by
    set ρ := ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n
    have hex := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) (μ := volume) ρ.integrable_normed.locallyIntegrable (lip_trunc t).continuous
    simp only [smoothTrunc, convolution_def, lsmul_apply, smul_eq_mul]
    exact integral_mono (hex a).integrable (hex b).integrable fun r ↦
      mul_le_mul_of_nonneg_left (max_le_max_left _ (min_le_min_right _ (sub_le_sub_right hab r)))
        (ρ.nonneg_normed r)
  have h1 := norm_deriv_le_of_lipschitz hLip (x₀ := s); rw [NNReal.coe_one, Real.norm_eq_abs] at h1
  exact ⟨hmono.deriv_nonneg, (le_abs_self _).trans h1⟩

private lemma tendsto_deriv_smoothTrunc_of_abs_ne {t s : ℝ} (ht : 0 < t) (hs : |s| ≠ t) :
    Tendsto (fun n ↦ deriv (smoothTrunc t n) s) atTop
      (𝓝 ((Set.Ioo (-t) t).indicator (1 : ℝ → ℝ) s)) := by
  set ρ := ContDiffBump.shrinking (c := (0 : ℝ)) one_pos
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [indicator_of_mem (abs_lt.mp hlt), Pi.one_apply]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp (ContDiffBump.tendsto_rOut_shrinking one_pos)).2
      (t - |s|) (sub_pos.mpr hlt)] with n hn
    symm
    have hloc : smoothTrunc t n =ᶠ[𝓝 s] fun r ↦ r := by
      filter_upwards [Metric.ball_mem_nhds s (sub_pos.mpr hn)] with r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hcongr : ∫ y, (ρ n).normed volume y * trunc t (r - y) ∂volume =
          ∫ y, ((ρ n).normed volume y * r - (ρ n).normed volume y * y) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; by_cases hy : y ∈ Function.support ((ρ n).normed volume)
          · rw [(ρ n).support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hy
            have htri : |r - y| ≤ |r - s| + |s - y| := by
              simpa [sub_add_sub_cancel] using abs_add_le (r - s) (s - y)
            have hab : |r - y| ≤ t := by linarith [abs_sub s y]
            rw [trunc, min_eq_left (abs_le.mp hab).2, max_eq_right (abs_le.mp hab).1, mul_sub]
          · rw [Function.notMem_support.mp hy]; ring)
      have hsymm : ∫ y, (ρ n).normed volume y * y ∂volume = 0 := by
        have h1 := integral_neg_eq_self (fun y : ℝ ↦ (ρ n).normed volume y * y) volume
        rw [show (fun y : ℝ ↦ (ρ n).normed volume (-y) * (-y)) =
          fun y ↦ -((ρ n).normed volume y * y) by ext y; rw [(ρ n).normed_neg]; ring,
          integral_neg] at h1; linarith
      have hint2 : Integrable (fun y : ℝ ↦ (ρ n).normed volume y * y) volume :=
        ((ρ n).continuous_normed.mul continuous_id).integrable_of_hasCompactSupport
          (ρ n).hasCompactSupport_normed.mul_right
      simp only [smoothTrunc, convolution_def, lsmul_apply, smul_eq_mul]
      rw [hcongr, integral_sub ((ρ n).integrable_normed.mul_const r) hint2, integral_mul_const,
        (ρ n).integral_normed, one_mul, hsymm, sub_zero]
    rw [hloc.deriv_eq, deriv_id'']
  · rw [indicator_of_notMem (fun hmem ↦ (abs_lt.mpr hmem).not_ge hgt.le)]
    refine tendsto_const_nhds.congr' ?_
    have hrOut := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) one_pos
    filter_upwards [(tendsto_order.mp hrOut).2 (|s| - t) (sub_pos.mpr hgt)] with n hn
    symm; set c₀ : ℝ := if 0 ≤ s then t else -t
    have hloc : smoothTrunc t n =ᶠ[𝓝 s] fun _ ↦ c₀ := by
      filter_upwards [Metric.ball_mem_nhds s (sub_pos.mpr hn)] with r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hcongr : ∫ y, (ρ n).normed volume y * trunc t (r - y) ∂volume =
          ∫ y, (ρ n).normed volume y * c₀ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; by_cases hy : y ∈ Function.support ((ρ n).normed volume)
          · rw [(ρ n).support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hy
            rcases le_or_gt 0 s with hs0 | hs0
            · rw [abs_of_nonneg hs0] at hr
              simp only [c₀, ite_eq_left_iff.mpr (fun h ↦ (h hs0).elim), trunc,
                min_eq_right (by linarith [(abs_lt.mp hr).1, (abs_lt.mp hy).2] : t ≤ r - y),
                max_eq_right (by linarith : -t ≤ t)]
            · rw [abs_of_neg hs0] at hr
              simp only [c₀, ite_eq_right_iff.mpr (fun h ↦ (hs0.not_ge h).elim), trunc,
                min_eq_left (by linarith [(abs_lt.mp hr).2, (abs_lt.mp hy).1] : r - y ≤ t),
                max_eq_left (by linarith [(abs_lt.mp hr).2, (abs_lt.mp hy).1] : r - y ≤ -t)]
          · rw [Function.notMem_support.mp hy, zero_mul, zero_mul])
      simp only [smoothTrunc, convolution_def, lsmul_apply, smul_eq_mul]
      rw [hcongr, integral_mul_const, (ρ n).integral_normed, one_mul]
    rw [hloc.deriv_eq, deriv_const]

end Truncation

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma countable_level_set_ne_zero {w : E → ℝ} (hw : Continuous w) :
    {s : ℝ | volume {x : E | |w x| = s} ≠ 0}.Countable := by
  have hsub : {s : ℝ | volume {x : E | |w x| = s} ≠ 0} ⊆
      ⋃ k : ℕ, {s : ℝ | (volume.restrict (closedBall (0 : E) k)) {x : E | s ≤ |w x|} ≠
        (volume.restrict (closedBall (0 : E) k)) {x : E | s < |w x|}} := by
    intro s hs; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot; apply hs
    rw [show {x : E | |w x| = s} = ⋃ k : ℕ, ({x : E | |w x| = s} ∩ closedBall (0 : E) k) by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
      exact ⟨fun hx ↦ ⟨Nat.ceil ‖x‖, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩]
    refine measure_iUnion_null fun k ↦ ?_
    have hdecomp : {x : E | s ≤ |w x|} = {x : E | s < |w x|} ∪ {x : E | |w x| = s} := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint {x : E | s < |w x|} {x : E | |w x| = s} :=
      Set.disjoint_left.mpr fun x (h1 : s < |w x|) (h2 : |w x| = s) ↦ h1.ne' h2
    have hadd := measure_union (μ := volume.restrict (closedBall (0 : E) k)) hdisj
      (isClosed_eq hw.abs continuous_const).measurableSet
    rw [← hdecomp, hnot k] at hadd
    have hfin : (volume.restrict (closedBall (0 : E) k)) {x : E | s < |w x|} ≠ ⊤ := by
      rw [Measure.restrict_apply' measurableSet_closedBall]
      exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
    have hzero : (volume.restrict (closedBall (0 : E) k)) {x : E | |w x| = s} = 0 :=
      (ENNReal.add_right_inj hfin).mp (by simpa using hadd.symm)
    rwa [Measure.restrict_apply' measurableSet_closedBall] at hzero
  exact (Set.countable_iUnion (ι := ℕ) fun k ↦
    MeasureTheory.countable_meas_le_ne_meas_lt (volume.restrict (closedBall (0 : E) k))
      (fun x ↦ |w x|)).mono hsub

private lemma setInt_grad_sub_sq_smooth_le {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hf : MemBV volume ⊤ f) {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hcu : ConvexOn ℝ Set.univ u) (hcv : ConvexOn ℝ Set.univ v)
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    (c : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in {x : E | |u x - v x - c| < t}, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
      4 * L * (totalVariationOn volume ⊤ f).toReal * t := by
  have hfint := bv_int hf; set w : E → ℝ := fun x ↦ u x - v x - c
  have hw : ContDiff ℝ 2 w := (hu.sub hv).sub contDiff_const; have hgw1 := cd1_grad hw
  have hgrad_w (x : E) : gradient w x = gradient u x - gradient v x := by
    have hdu := hu.differentiable (by decide) x; have hdv := hv.differentiable (by decide) x
    have h1 : gradient (fun y ↦ u y - v y - c) x =
        gradient (fun y ↦ u y - v y) x - gradient (Function.const E c) x :=
      gradient_sub (hdu.sub hdv) (differentiableAt_const c)
    rw [show w = fun y ↦ u y - v y - c from rfl, h1, gradient_const, sub_zero]
    exact gradient_sub hdu hdv
  have hgw_bd (x : E) : ‖gradient w x‖ ≤ 2 * L := by
    rw [hgrad_w x]
    exact (norm_sub_le _ _).trans (by linarith [norm_grad_le hL hLu x, norm_grad_le hL hLv x])
  have htr_w (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E) =
        LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) -
          LinearMap.trace ℝ E (fderiv ℝ (gradient v) x : E →ₗ[ℝ] E) := by
    rw [show gradient w = gradient u - gradient v from funext hgrad_w,
      fderiv_sub ((cd1_grad hu).differentiable (by decide) x)
        ((cd1_grad hv).differentiable (by decide) x),
      ContinuousLinearMap.toLinearMap_sub, map_sub]
  have hint_u := integrable_mul_trace_fderiv_gradient_of_memBV hf0 hf hL hu hcu hLu 0
  have hint_v := integrable_mul_trace_fderiv_gradient_of_memBV hf0 hf hL hv hcv hLv 0
  have hle_u := integral_mul_trace_fderiv_gradient_le_of_memBV hf0 hf hL hu hcu hLu 0
  have hle_v := integral_mul_trace_fderiv_gradient_le_of_memBV hf0 hf hL hv hcv hLv 0
  simp only [add_zero] at hint_u hint_v hle_u hle_v
  have hint_w : Integrable
      (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E)) volume := by
    rw [show (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E)) =
        fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) -
          f x * LinearMap.trace ℝ E (fderiv ℝ (gradient v) x : E →ₗ[ℝ] E) by
        ext x; rw [htr_w x, mul_sub]]
    exact hint_u.sub hint_v
  have hgood (s : ℝ) (hs : 0 < s) (hnull : volume {x : E | |w x| = s} = 0) :
      ∫ x in {x : E | |w x| < s}, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
        4 * L * (totalVariationOn volume ⊤ f).toReal * s := by
    have hnorm2 (n : ℕ) (x : E) :
        ‖deriv (smoothTrunc s n) (w x) * ‖gradient w x‖ ^ 2 * f x‖ ≤ (2 * L) ^ 2 * ‖f x‖ := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (deriv_smoothTrunc_bounds n (w x)).1,
        Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (deriv_smoothTrunc_bounds n (w x)).2
        (pow_le_pow_left₀ (norm_nonneg _) (hgw_bd x) 2) (sq_nonneg _) zero_le_one).trans_eq
        (one_mul _)) (norm_nonneg _)
    have hstep (n : ℕ) :
        ∫ x, deriv (smoothTrunc s n) (w x) * ‖gradient w x‖ ^ 2 * f x ∂volume ≤
          4 * L * (totalVariationOn volume ⊤ f).toReal * s := by
      set τ := smoothTrunc s n; set V : E → E := fun x ↦ τ (w x) • gradient w x
      have hτ := cd_smoothTrunc s n
      have hV : ContDiff ℝ 1 V := ((hτ.of_le (by simp)).comp (hw.of_le (by norm_num))).smul hgw1
      have hVb (x : E) : ‖V x‖ ≤ 2 * L * s := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_smoothTrunc_le hs.le n (w x)) (hgw_bd x)
          (norm_nonneg _) hs.le).trans_eq (by ring)
      have hdiv (x : E) :
          LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
            τ (w x) * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E) +
              deriv τ (w x) * ‖gradient w x‖ ^ 2 := by
        have hcomp : DifferentiableAt ℝ (fun y ↦ τ (w y)) x :=
          (hτ.differentiable (by simp) (w x)).comp x (hw.differentiable (by decide) x)
        have hchain : HasFDerivAt (τ ∘ w) (deriv τ (w x) • fderiv ℝ w x) x := by
          simpa using ((hτ.differentiable (by simp) (w x)).hasDerivAt).comp_hasFDerivAt x
            (hw.differentiable (by decide) x).hasFDerivAt
        have hfd : fderiv ℝ (fun y ↦ τ (w y)) x = deriv τ (w x) • fderiv ℝ w x := hchain.fderiv
        change LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ τ (w y) • gradient w y) x : E →ₗ[ℝ] E) = _
        rw [trace_fderiv_smul hcomp (hgw1.differentiable (by decide) x), hfd,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← toDual_gradient (𝕜 := ℝ) (f := w) (x := x), InnerProductSpace.toDual_apply_apply,
          real_inner_self_eq_norm_sq]
      have hint1 : Integrable (fun x ↦
          f x * (τ (w x) * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E))) volume :=
        (hint_w.norm.const_mul s).mono' (hfint.aestronglyMeasurable.mul
          ((hτ.continuous.comp hw.continuous).aestronglyMeasurable.mul
            (continuous_trace_fderiv hgw1).aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ by
            rw [show f x * (τ (w x) * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E)) =
                τ (w x) * (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E)) by ring,
              norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_smoothTrunc_le hs.le n (w x)) (norm_nonneg _))
      have hint2 : Integrable (fun x ↦ deriv τ (w x) * ‖gradient w x‖ ^ 2 * f x) volume :=
        (hfint.norm.const_mul ((2 * L) ^ 2)).mono'
          ((((hτ.continuous_deriv (by simp)).comp hw.continuous).mul
            ((hw.continuous_gradient (by decide)).norm.pow 2)).aestronglyMeasurable.mul
              hfint.aestronglyMeasurable) (Eventually.of_forall (hnorm2 n))
      have hcongrV : (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) =
          fun x ↦ f x * (τ (w x) * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E)) +
            deriv τ (w x) * ‖gradient w x‖ ^ 2 * f x := by ext x; rw [hdiv x]; ring
      have hibp := integral_mul_trace_eq_neg_polar hf hV hVb (hcongrV ▸ hint1.add hint2)
      rw [hcongrV, integral_add hint1 hint2] at hibp
      have hb_lap :
          -∫ x, f x * (τ (w x) * LinearMap.trace ℝ E (fderiv ℝ (gradient w) x : E →ₗ[ℝ] E)) ∂volume
            ≤ 2 * L * (totalVariationOn volume ⊤ f).toReal * s := by
        have hdom : ∫ x, s * (f x * LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) +
            f x * LinearMap.trace ℝ E (fderiv ℝ (gradient v) x : E →ₗ[ℝ] E)) ∂volume ≤
            2 * L * (totalVariationOn volume ⊤ f).toReal * s := by
          rw [integral_const_mul, integral_add hint_u hint_v]; nlinarith
        refine le_trans ?_ hdom; rw [← integral_neg]
        refine integral_mono_ae hint1.neg ((hint_u.add hint_v).const_mul s)
          (hf0.mono fun x (hfx : 0 ≤ f x) ↦ ?_)
        dsimp only; have htu := trace_hess_nonneg hu hcu x; have htv := trace_hess_nonneg hv hcv x
        have hdl : -(τ (w x) * (LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) -
              LinearMap.trace ℝ E (fderiv ℝ (gradient v) x : E →ₗ[ℝ] E))) ≤
            s * (LinearMap.trace ℝ E (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E) +
              LinearMap.trace ℝ E (fderiv ℝ (gradient v) x : E →ₗ[ℝ] E)) :=
          (neg_le_abs _).trans (by
            rw [abs_mul]; exact mul_le_mul (abs_smoothTrunc_le hs.le n (w x))
              (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hs.le)
        rw [htr_w x]; linarith [mul_le_mul_of_nonneg_left hdl hfx]
      have hb_bv :
          -∫ x : (⊤ : Opens E), ⟪V x, polarDensity volume ⊤ f x⟫ ∂variationMeasure volume ⊤ f ≤
            2 * L * (totalVariationOn volume ⊤ f).toReal * s :=
        (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; linarith [norm_integral_polar_le hf hVb])
      linarith
    have hae_ne : ∀ᵐ x ∂volume, |w x| ≠ s := by rw [ae_iff]; simpa only [not_not] using hnull
    have hlim : Tendsto
        (fun n ↦ ∫ x, deriv (smoothTrunc s n) (w x) * ‖gradient w x‖ ^ 2 * f x ∂volume) atTop
        (𝓝 (∫ x, (Set.Ioo (-s) s).indicator (1 : ℝ → ℝ) (w x) *
          ‖gradient w x‖ ^ 2 * f x ∂volume)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ (2 * L) ^ 2 * ‖f x‖)
        (fun n ↦ ((((cd_smoothTrunc s n).continuous_deriv (by simp)).comp hw.continuous).mul
          ((hw.continuous_gradient (by decide)).norm.pow 2)).aestronglyMeasurable.mul
            hfint.aestronglyMeasurable) (hfint.norm.const_mul _)
        (fun n ↦ Eventually.of_forall (hnorm2 n))
        (hae_ne.mono fun x hx ↦
          ((tendsto_deriv_smoothTrunc_of_abs_ne hs hx).mul_const _).mul_const _)
    have hset : ∫ x in {x : E | |w x| < s}, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume =
        ∫ x, (Set.Ioo (-s) s).indicator (1 : ℝ → ℝ) (w x) * ‖gradient w x‖ ^ 2 * f x ∂volume := by
      rw [← integral_indicator (isOpen_lt hw.continuous.abs continuous_const).measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; rw [hgrad_w x]
      by_cases hx : |w x| < s
      · rw [indicator_of_mem hx, indicator_of_mem (abs_lt.mp hx), Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun hmem ↦ hx (abs_lt.mpr hmem)),
          zero_mul, zero_mul]
    rw [hset]; exact le_of_tendsto hlim (Eventually.of_forall hstep)
  have hex (n : ℕ) : ∃ s ∈ Ioo t (t + 1 / ((n : ℝ) + 1)), volume {x : E | |w x| = s} = 0 := by
    have hdense : Dense ({s : ℝ | volume {x : E | |w x| = s} ≠ 0}ᶜ) :=
      @Set.Countable.dense_compl ℝ ℝ _ _ _ _ _ _ _ _ _ (countable_level_set_ne_zero hw.continuous)
    have hne : (Ioo t (t + 1 / ((n : ℝ) + 1))).Nonempty := by
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hlt : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨t + 1 / (2 * ((n : ℝ) + 1)), by linarith, by linarith⟩
    obtain ⟨s, hs1, hs2⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hne
    exact ⟨s, hs1, by simpa using hs2⟩
  choose s hsIoo hsnull using hex
  have hstend : Tendsto s atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hsIoo n).1)]
        exact (sub_le_iff_le_add'.mpr (hsIoo n).2.le))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hint_full : Integrable (fun x ↦ ‖gradient u x - gradient v x‖ ^ 2 * f x) volume :=
    (hfint.norm.const_mul ((2 * L) ^ 2)).mono'
      ((((hu.continuous_gradient (by decide)).sub
        (hv.continuous_gradient (by decide))).norm.pow 2).aestronglyMeasurable.mul
        hfint.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), ← hgrad_w x]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hgw_bd x) 2)
        (norm_nonneg _))
  exact ge_of_tendsto (hstend.const_mul _) (Eventually.of_forall fun n ↦
    (setIntegral_mono_set hint_full.integrableOn
      (ae_restrict_of_ae (hf0.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx))
      (Eventually.of_forall fun _ hx ↦ LT.lt.trans hx (hsIoo n).1)).trans
      (hgood (s n) (ht.trans (hsIoo n).1) (hsnull n)))

private lemma integral_grad_sub_sq_threshold {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hf : MemBV volume ⊤ f) {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hcu : ConvexOn ℝ Set.univ u) (hcv : ConvexOn ℝ Set.univ v)
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    {q : ℝ} (hq : 1 ≤ q) (c : ℝ)
    (hAq : Integrable (fun x ↦ |u x - v x - c| ^ q * f x) volume) {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
      4 * L * (totalVariationOn volume ⊤ f).toReal * t +
        4 * L ^ 2 * t ^ (-q) * ∫ x, |u x - v x - c| ^ q * f x ∂volume := by
  have hfint := bv_int hf; have hq0 : 0 < q := by linarith
  have hdom : Integrable (fun x ↦ (2 : ℝ) ^ q * (|u x - v x - c| ^ q * ‖f x‖) +
      (2 : ℝ) ^ q * (2 * L) ^ q * ‖f x‖) volume :=
    ((hAq.norm.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])).const_mul
      _).add (hfint.norm.const_mul _)
  have hpow_dom (n : ℕ) (x : E) :
      ‖|mollify u n x - mollify v n x - c| ^ q * f x‖ ≤
        (2 : ℝ) ^ q * (|u x - v x - c| ^ q * ‖f x‖) + (2 : ℝ) ^ q * (2 * L) ^ q * ‖f x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hdiv : L / ((n : ℝ) + 1) ≤ L := div_le_self hL (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdiff : |mollify u n x - mollify v n x - c| ≤ 2 * max |u x - v x - c| (2 * L) := by
      linarith [abs_mollify_diff_le hL hLu hLv n c x,
        le_max_left |u x - v x - c| (2 * L), le_max_right |u x - v x - c| (2 * L)]
    have hpow : |mollify u n x - mollify v n x - c| ^ q ≤
        2 ^ q * (|u x - v x - c| ^ q + (2 * L) ^ q) :=
      (Real.rpow_le_rpow (abs_nonneg _) hdiff hq0.le).trans <| by
        rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rcases le_total |u x - v x - c| (2 * L) with hab | hab
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg (abs_nonneg (u x - v x - c)) q]
        · rw [max_eq_left hab]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * L) q]
    linarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (f x))]
  have hsmooth (n : ℕ) :
      ∫ x, ‖gradient (mollify u n) x - gradient (mollify v n) x‖ ^ 2 * f x ∂volume ≤
        4 * L * (totalVariationOn volume ⊤ f).toReal * t +
          4 * L ^ 2 * t ^ (-q) * ∫ x, |mollify u n x - mollify v n x - c| ^ q * f x ∂volume := by
    set un := mollify u n; set vn := mollify v n
    have hun : ContDiff ℝ 2 un := (cd_mollify hLu n).of_le (by simp)
    have hvn : ContDiff ℝ 2 vn := (cd_mollify hLv n).of_le (by simp)
    have hLun := lip_mollify hLu n; have hLvn := lip_mollify hLv n
    set S : Set E := {x : E | |un x - vn x - c| < t}
    have hSm : MeasurableSet S :=
      (isOpen_lt ((hun.continuous.sub hvn.continuous).sub continuous_const).abs
        continuous_const).measurableSet
    have hgb (x : E) : ‖gradient un x - gradient vn x‖ ^ 2 ≤ 4 * L ^ 2 := by
      have h1 : ‖gradient un x - gradient vn x‖ ≤ 2 * L := (norm_sub_le _ _).trans (by
        linarith [norm_grad_le hL hLun x, norm_grad_le hL hLvn x])
      nlinarith [norm_nonneg (gradient un x - gradient vn x)]
    have hint_E : Integrable (fun x ↦ ‖gradient un x - gradient vn x‖ ^ 2 * f x) volume :=
      (hfint.norm.const_mul (4 * L ^ 2)).mono'
        ((((hun.continuous_gradient (by decide)).sub
          (hvn.continuous_gradient (by decide))).norm.pow 2).aestronglyMeasurable.mul
          hfint.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _))
    have hAqn : Integrable (fun x ↦ |un x - vn x - c| ^ q * f x) volume :=
      hdom.mono' (((((hun.continuous.sub hvn.continuous).sub continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr hq0.le)).aestronglyMeasurable).mul hfint.aestronglyMeasurable)
        (Eventually.of_forall (hpow_dom n))
    have hsplit := (integral_add_compl hSm hint_E).symm
    have hlow := setInt_grad_sub_sq_smooth_le hf0 hf hL hun hvn
      (conv_mollify hcu hLu n) (conv_mollify hcv hLv n) hLun hLvn c ht
    have hhigh : ∫ x in Sᶜ, ‖gradient un x - gradient vn x‖ ^ 2 * f x ∂volume ≤
        4 * L ^ 2 * t ^ (-q) * ∫ x, |un x - vn x - c| ^ q * f x ∂volume := by
      have h1 : ∫ x in Sᶜ, ‖gradient un x - gradient vn x‖ ^ 2 * f x ∂volume ≤
          ∫ x in Sᶜ, 4 * L ^ 2 * t ^ (-q) * (|un x - vn x - c| ^ q * f x) ∂volume := by
        refine setIntegral_mono_ae_restrict hint_E.integrableOn (hAqn.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem hSm.compl, ae_restrict_of_ae hf0] with x hxS hfx
        have hpow_ge : 1 ≤ t ^ (-q) * |un x - vn x - c| ^ q :=
          (by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero] : (1 : ℝ) = t ^ (-q) * t ^ q)
            ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le (not_lt.mp hxS) hq0.le)
              (Real.rpow_nonneg ht.le _)
        calc ‖gradient un x - gradient vn x‖ ^ 2 * f x
            ≤ 4 * L ^ 2 * (t ^ (-q) * |un x - vn x - c| ^ q) * f x :=
              mul_le_mul_of_nonneg_right
                ((hgb x).trans (le_mul_of_one_le_right (by positivity) hpow_ge)) hfx
          _ = 4 * L ^ 2 * t ^ (-q) * (|un x - vn x - c| ^ q * f x) := by ring
      exact (h1.trans (setIntegral_le_integral (s := Sᶜ) (hAqn.const_mul (4 * L ^ 2 * t ^ (-q)))
        (hf0.mono fun x hfx ↦ mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hfx)))).trans_eq (integral_const_mul _ _)
    linarith
  have hlimA : Tendsto (fun n ↦ ∫ x, |mollify u n x - mollify v n x - c| ^ q * f x ∂volume)
      atTop (𝓝 (∫ x, |u x - v x - c| ^ q * f x ∂volume)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (((((cd_mollify hLu n).continuous.sub
        (cd_mollify hLv n).continuous).sub continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr hq0.le)).aestronglyMeasurable).mul hfint.aestronglyMeasurable)
      hdom (fun n ↦ Eventually.of_forall (hpow_dom n))
      (Eventually.of_forall fun x ↦
        ((((tendsto_mollify hL hLu x).sub (tendsto_mollify hL hLv x)).sub
          (tendsto_const_nhds (x := c))).abs.rpow_const (Or.inr hq0.le)).mul_const (f x))
  exact le_of_tendsto_of_tendsto (tendsto_int_grad_mollify_sq hf hL hLu hLv)
    (tendsto_const_nhds.add (hlimA.const_mul _)) (Eventually.of_forall hsmooth)

/-- **Potential-to-gradient interpolation (`1 ≤ q < ∞`).** For a nonnegative `f ∈ BV(E)`,
convex `L`-Lipschitz potentials `u, v : E → ℝ`, exponent `q ≥ 1`, and constant `c : ℝ` such that
`|u - v - c|^q f` is integrable,
`∫ ‖∇u - ∇v‖² f ≤ 8 L^((q+2)/(q+1)) |Df|(E)^(q/(q+1)) (∫ |u - v - c|^q f)^(1/(q+1))`. -/
theorem integral_norm_gradient_sub_sq_mul_le_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hcu : ConvexOn ℝ Set.univ u) (hcv : ConvexOn ℝ Set.univ v)
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    {q : ℝ} (hq : 1 ≤ q) (c : ℝ)
    (hAq : Integrable (fun x ↦ |u x - v x - c| ^ q * f x) volume) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
      8 * L ^ ((q + 2) / (q + 1)) * (totalVariationOn volume ⊤ f).toReal ^ (q / (q + 1)) *
        (∫ x, |u x - v x - c| ^ q * f x ∂volume) ^ (1 / (q + 1)) := by
  set B := (totalVariationOn volume ⊤ f).toReal; set A := ∫ x, |u x - v x - c| ^ q * f x ∂volume
  set Ef := ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ A := integral_nonneg_of_ae (hf0.mono fun _ hx ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx)
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hthresh (t : ℝ) (ht : 0 < t) : Ef ≤ 4 * L * B * t + 4 * L ^ 2 * t ^ (-q) * A :=
    integral_grad_sub_sq_threshold hf0 hf hL hcu hcv hLu hLv hq c hAq ht
  have hrhs0 : 0 ≤ 8 * L ^ ((q + 2) / (q + 1)) * B ^ (q / (q + 1)) * A ^ (1 / (q + 1)) := by
    positivity
  by_cases hL0 : L = 0
  · exact (by simpa [hL0] using hthresh 1 one_pos : Ef ≤ 0).trans hrhs0
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  by_cases hBzero : B = 0
  · exact (ge_of_tendsto (by simpa using (tendsto_rpow_neg_atTop hq0).const_mul (4 * L ^ 2 * A))
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have h1 := hthresh t ht; rw [hBzero] at h1; linarith) : Ef ≤ 0).trans hrhs0
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
  by_cases hAzero : A = 0
  · have hlim : Tendsto (fun t : ℝ ↦ 4 * L * B * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
        (4 * L * B)
    exact (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      have h1 := hthresh t ht; rw [hAzero] at h1; linarith) : Ef ≤ 0).trans hrhs0
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
  set t : ℝ := (L * A / B) ^ (1 / (q + 1))
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hterm1 : 4 * L * B * t =
      4 * L ^ ((q + 2) / (q + 1)) * B ^ (q / (q + 1)) * A ^ (1 / (q + 1)) := by
    have h1 : t = L ^ (1 / (q + 1)) * A ^ (1 / (q + 1)) * B ^ (-(1 / (q + 1))) := by
      rw [show t = (L * A / B) ^ (1 / (q + 1)) from rfl,
        Real.div_rpow (by positivity) hBpos.le, Real.mul_rpow hLpos.le hApos.le,
        div_eq_mul_inv, Real.rpow_neg hBpos.le]
    have hLexp : L * L ^ (1 / (q + 1)) = L ^ ((q + 2) / (q + 1)) := by
      rw [← Real.rpow_one_add' hLpos.le (by positivity : (1 : ℝ) + 1 / (q + 1) ≠ 0)]
      congr 1; field_simp; ring
    have hBexp : B * B ^ (-(1 / (q + 1))) = B ^ (q / (q + 1)) := by
      have hB1 : B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      calc B * B ^ (-(1 / (q + 1))) = B ^ (1 : ℝ) * B ^ (-(1 / (q + 1))) := by rw [← hB1]
        _ = B ^ (q / (q + 1)) := by rw [← Real.rpow_add hBpos]; congr 1; field_simp; ring
    rw [h1]; linear_combination 4 * A ^ (1 / (q + 1)) * B ^ (q / (q + 1)) * hLexp +
      4 * (L * L ^ (1 / (q + 1))) * A ^ (1 / (q + 1)) * hBexp
  have hterm2 : 4 * L ^ 2 * t ^ (-q) * A =
      4 * L ^ ((q + 2) / (q + 1)) * B ^ (q / (q + 1)) * A ^ (1 / (q + 1)) := by
    have h1 : t ^ (-q) = L ^ (-(q / (q + 1))) * A ^ (-(q / (q + 1))) * B ^ (q / (q + 1)) := by
      rw [show t = (L * A / B) ^ (1 / (q + 1)) from rfl, ← Real.rpow_mul (by positivity),
        show 1 / (q + 1) * (-q) = -(q / (q + 1)) by ring, Real.div_rpow (by positivity) hBpos.le,
        Real.mul_rpow hLpos.le hApos.le, div_eq_mul_inv, Real.rpow_neg hBpos.le, inv_inv]
    have hLexp : L ^ 2 * L ^ (-(q / (q + 1))) = L ^ ((q + 2) / (q + 1)) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; congr 1; push_cast; field_simp; ring
    have hAexp : A ^ (-(q / (q + 1))) * A = A ^ (1 / (q + 1)) := by
      have hA1 : A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
      calc A ^ (-(q / (q + 1))) * A = A ^ (-(q / (q + 1))) * A ^ (1 : ℝ) := by rw [← hA1]
        _ = A ^ (1 / (q + 1)) := by rw [← Real.rpow_add hApos]; congr 1; field_simp; ring
    rw [h1]; linear_combination 4 * B ^ (q / (q + 1)) * A ^ (1 / (q + 1)) * hLexp +
      4 * (L ^ 2 * L ^ (-(q / (q + 1)))) * B ^ (q / (q + 1)) * hAexp
  have hmain := hthresh t ht; rw [hterm1, hterm2] at hmain; linarith

/-- **`Measure.withDensity` specialization at `q = 2`.** For
`ρ = volume.withDensity (ENNReal.ofReal ∘ f)` with nonnegative `f ∈ BV(E)` and convex `L`-Lipschitz
potentials `u, v : E → ℝ`,
`∫ ‖∇u - ∇v‖² dρ ≤ 8 L^(4/3) |Df|(E)^(2/3) (∫ (u - v - c)² dρ)^(1/3)`. -/
theorem integral_norm_gradient_sub_sq_withDensity_le_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hcu : ConvexOn ℝ Set.univ u) (hcv : ConvexOn ℝ Set.univ v)
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    (c : ℝ)
    (hA2 : Integrable (fun x ↦ (u x - v x - c) ^ 2)
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≤
      8 * L ^ ((4 : ℝ) / 3) * (totalVariationOn volume ⊤ f).toReal ^ ((2 : ℝ) / 3) *
        (∫ x, (u x - v x - c) ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ^ ((1 : ℝ) / 3) := by
  have hfm := (bv_int hf).aemeasurable.ennreal_ofReal
  have hft : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmul_eq (g : E → ℝ) :
      ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x, g x * f x ∂volume := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hfm hft]
    exact integral_congr_ae (hf0.mono fun _ hx ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal hx, mul_comm])
  have hAq : Integrable (fun x ↦ |u x - v x - c| ^ (2 : ℝ) * f x) volume := by
    rw [integrable_withDensity_iff_integrable_smul₀' hfm hft] at hA2
    exact hA2.congr (hf0.mono fun _ hx ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal hx, Real.rpow_two, sq_abs, mul_comm])
  have hmain := integral_norm_gradient_sub_sq_mul_le_of_memBV hf0 hf hL hcu hcv hLu hLv
    (q := 2) (by norm_num) c hAq
  rw [hmul_eq (fun x ↦ ‖gradient u x - gradient v x‖ ^ 2), hmul_eq (fun x ↦ (u x - v x - c) ^ 2)]
  rw [show ∫ x, |u x - v x - c| ^ (2 : ℝ) * f x ∂volume = ∫ x, (u x - v x - c) ^ 2 * f x ∂volume
    from integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq_abs])] at hmain
  norm_num at hmain ⊢; exact hmain

/-- **`q = ∞` potential-to-gradient interpolation (fixed shift).** For nonnegative `f ∈ BV(E)`,
`ρ = volume.withDensity (ENNReal.ofReal ∘ f)`, convex `L`-Lipschitz `u, v : E → ℝ`, and `c : ℝ`
with `eLpNorm (u - v - c) ⊤ ρ < ⊤`,
`∫ ‖∇u - ∇v‖² f ≤ 4 L |Df|(E) ‖u - v - c‖_{L^∞(ρ)}`. -/
theorem integral_norm_gradient_sub_sq_mul_le_eLpNorm_top_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hcu : ConvexOn ℝ Set.univ u) (hcv : ConvexOn ℝ Set.univ v)
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    (c : ℝ)
    (hfin : eLpNorm (fun x ↦ u x - v x - c) ⊤
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) < ⊤) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
      4 * L * (totalVariationOn volume ⊤ f).toReal *
        (eLpNorm (fun x ↦ u x - v x - c) ⊤
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal := by
  set ρ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  set A : ℝ := (eLpNorm (fun x ↦ u x - v x - c) ⊤ ρ).toReal
  have hfm := (bv_int hf).aemeasurable.ennreal_ofReal
  have hw_cont : Continuous (fun x ↦ u x - v x - c) :=
    (hLu.continuous.sub hLv.continuous).sub continuous_const
  have hae_rho : ∀ᵐ x ∂ρ, |u x - v x - c| ≤ A := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ u x - v x - c) (μ := ρ)] with x hx
    have h2 : ENNReal.ofReal |u x - v x - c| ≤ eLpNorm (fun x ↦ u x - v x - c) ⊤ ρ := by
      rw [eLpNorm_exponent_top hw_cont.aestronglyMeasurable, ← Real.eNorm_eq_ofReal_abs]; exact hx
    rw [← ENNReal.ofReal_toReal hfin.ne] at h2
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2
  have hae_vol : ∀ᵐ x ∂volume, f x ≠ 0 → |u x - v x - c| ≤ A := by
    filter_upwards [(ae_withDensity_iff' hfm).mp hae_rho, hf0] with x hx hfx hne
    exact hx (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hfx (Ne.symm hne))).ne'
  have hbound_eta (η : ℝ) (hη : 0 < η) :
      ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
        4 * L * (totalVariationOn volume ⊤ f).toReal * (A + η) := by
    have hev : ∀ᶠ n : ℕ in atTop, 2 * (L / ((n : ℝ) + 1)) < η :=
      (tendsto_order.mp (by
        simpa using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
            Tendsto (fun n : ℕ ↦ L / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul 2)).2 η hη
    refine le_of_tendsto (tendsto_int_grad_mollify_sq hf hL hLu hLv) ?_
    filter_upwards [hev] with n hn
    have hsub : ∫ x, ‖gradient (mollify u n) x - gradient (mollify v n) x‖ ^ 2 * f x ∂volume =
        ∫ x in {x : E | |mollify u n x - mollify v n x - c| < A + η},
          ‖gradient (mollify u n) x - gradient (mollify v n) x‖ ^ 2 * f x ∂volume := by
      have hm : MeasurableSet {x : E | |mollify u n x - mollify v n x - c| < A + η} :=
        (isOpen_lt (((cd_mollify hLu n).continuous.sub
          (cd_mollify hLv n).continuous).sub continuous_const).abs
          continuous_const).measurableSet
      rw [← integral_indicator hm]
      refine integral_congr_ae (hae_vol.mono fun x hx ↦ ?_); dsimp only
      by_cases hfx0 : f x = 0
      · by_cases hmem : x ∈ {x : E | |mollify u n x - mollify v n x - c| < A + η}
        · rw [indicator_of_mem hmem, hfx0, mul_zero]
        · rw [indicator_of_notMem hmem, hfx0, mul_zero]
      · have hmem : x ∈ {x : E | |mollify u n x - mollify v n x - c| < A + η} :=
          Set.mem_ofPred_eq.mpr (by linarith [abs_mollify_diff_le hL hLu hLv n c x, hx hfx0])
        rw [indicator_of_mem hmem]
    rw [hsub]
    exact setInt_grad_sub_sq_smooth_le hf0 hf hL
      ((cd_mollify hLu n).of_le (by simp)) ((cd_mollify hLv n).of_le (by simp))
      (conv_mollify hcu hLu n) (conv_mollify hcv hLv n)
      (lip_mollify hLu n) (lip_mollify hLv n) c
      (by linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ u x - v x - c) ⊤ ρ)])
  have hlim : Tendsto (fun η : ℝ ↦ 4 * L * (totalVariationOn volume ⊤ f).toReal * (A + η))
      (𝓝[>] 0) (𝓝 (4 * L * (totalVariationOn volume ⊤ f).toReal * A)) := by
    simpa using (((continuous_const.add continuous_id).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds).const_mul (4 * L * (totalVariationOn volume ⊤ f).toReal)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound_eta)

/-- **`q = ∞` potential-to-gradient interpolation (infimum over shifts).** Whenever
`∃ c : ℝ, eLpNorm (u - v - c) ⊤ ρ < ⊤` with `ρ = volume.withDensity (ENNReal.ofReal ∘ f)`,
`∫ ‖∇u - ∇v‖² f ≤ 4 L |Df|(E) (⨅ c : ℝ, eLpNorm (u - v - c) ⊤ ρ).toReal`. -/
theorem integral_norm_gradient_sub_sq_mul_le_iInf_eLpNorm_top_of_memBV
    {f : E → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf : MemBV volume ⊤ f)
    {L : ℝ} (hL : 0 ≤ L) {u v : E → ℝ}
    (hcu : ConvexOn ℝ Set.univ u) (hcv : ConvexOn ℝ Set.univ v)
    (hLu : LipschitzWith (Real.toNNReal L) u) (hLv : LipschitzWith (Real.toNNReal L) v)
    (hfin : ∃ c : ℝ, eLpNorm (fun x ↦ u x - v x - c) ⊤
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) < ⊤) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume ≤
      4 * L * (totalVariationOn volume ⊤ f).toReal *
        (⨅ c : ℝ, eLpNorm (fun x ↦ u x - v x - c) ⊤
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal := by
  set ρ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  set I : ℝ≥0∞ := ⨅ c : ℝ, eLpNorm (fun x ↦ u x - v x - c) ⊤ ρ
  obtain ⟨c₀, hc₀⟩ := hfin
  have hI_lt : I < ⊤ :=
    (iInf_le (fun c : ℝ ↦ eLpNorm (fun x ↦ u x - v x - c) ⊤ ρ) c₀).trans_lt hc₀
  by_cases hLB : 4 * L * (totalVariationOn volume ⊤ f).toReal = 0
  · have h := integral_norm_gradient_sub_sq_mul_le_eLpNorm_top_of_memBV hf0 hf hL hcu hcv hLu hLv
      c₀ hc₀
    rw [hLB, zero_mul] at h ⊢; exact h
  have hLBpos : 0 < 4 * L * (totalVariationOn volume ⊤ f).toReal :=
    lt_of_le_of_ne (by positivity) (Ne.symm hLB)
  have hle_enn : ENNReal.ofReal ((∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume) /
      (4 * L * (totalVariationOn volume ⊤ f).toReal)) ≤ I := by
    refine le_iInf fun c ↦ ?_
    by_cases hc : eLpNorm (fun x ↦ u x - v x - c) ⊤ ρ = ⊤
    · rw [hc]; exact le_top
    · rw [← ENNReal.ofReal_toReal hc]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' hLBpos).mpr
        (integral_norm_gradient_sub_sq_mul_le_eLpNorm_top_of_memBV hf0 hf hL hcu hcv hLu hLv c
          (lt_top_iff_ne_top.mpr hc)))
  rw [← ENNReal.ofReal_toReal hI_lt.ne] at hle_enn
  exact (div_le_iff₀' hLBpos).mp ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn)

/-- Degenerate case `L = 0`: the gradients of two `0`-Lipschitz functions coincide identically,
so `∫ ‖∇u - ∇v‖² f = 0`. -/
theorem integral_norm_gradient_sub_sq_mul_eq_zero_of_lipschitz_zero
    {f : E → ℝ} {u v : E → ℝ}
    (hLu : LipschitzWith (Real.toNNReal 0) u) (hLv : LipschitzWith (Real.toNNReal 0) v) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume = 0 := by
  have h0 (x : E) : ‖gradient u x - gradient v x‖ ^ 2 * f x = 0 := by
    simp [norm_le_zero_iff.mp (norm_grad_le le_rfl hLu x),
      norm_le_zero_iff.mp (norm_grad_le le_rfl hLv x)]
  simp [h0]

/-- Degenerate case `f =ᵐ 0`: when the weight vanishes almost everywhere,
`∫ ‖∇u - ∇v‖² f = 0`. -/
theorem integral_norm_gradient_sub_sq_mul_eq_zero_of_ae_zero
    {f : E → ℝ} (hf0 : f =ᵐ[volume] 0) (u v : E → ℝ) :
    ∫ x, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume = 0 := by
  have h0 : (fun x ↦ ‖gradient u x - gradient v x‖ ^ 2 * f x) =ᵐ[volume] fun _ ↦ 0 :=
    hf0.mono fun _ hx ↦ by simp [hx]
  rw [integral_congr_ae h0, integral_zero]

end Interpolation

section Witnesses

private lemma hasDerivAt_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
  simpa only [mul_comm] using h1.exp

private lemma lipschitzWith_max_zero_id : LipschitzWith (Real.toNNReal 1) (fun x : ℝ ↦ max 0 x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal 1 zero_le_one, one_mul, Real.dist_eq, Real.dist_eq]
    simpa [sub_self] using abs_max_sub_max_le_max (0 : ℝ) x 0 y

/-- The standard unnormalized Gaussian density `x ↦ exp (- x ^ 2 / 2)` on `ℝ` belongs to
`TauCeti.MemBV volume ⊤`. -/
theorem memBV_exp_neg_sq_div_two_real :
    MemBV volume (⊤ : Opens ℝ) (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) := by
  set f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  have hf_eq : f = fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; dsimp only [f]; congr 1; ring
  have hint : Integrable f volume := by rw [hf_eq]; exact integrable_exp_neg_mul_sq (by positivity)
  have hcf : ContDiff ℝ 1 f := Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)
  have hfd (x : ℝ) : ‖fderiv ℝ f x‖ = |x| * f x := by
    rw [← norm_deriv_eq_norm_fderiv, (hasDerivAt_exp_neg_sq_div_two x).deriv, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hint_deriv : Integrable (fun x : ℝ ↦ |x| * f x) volume :=
    (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by positivity)).norm.congr
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        congr 1; exact (congrFun hf_eq x).symm)
  rw [memBV_iff]; refine ⟨by simpa using hint, ?_⟩
  rw [hcf.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv
    (μ := volume) (Ω := (⊤ : Opens ℝ)), Opens.coe_top, Measure.restrict_univ]
  have heq_enorm (x : ℝ) : ‖fderiv ℝ f x‖ₑ = ‖|x| * f x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, hfd x,
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)]
  simpa only [heq_enorm] using hasFiniteIntegral_iff_eNorm.mp hint_deriv.2

/-- **Active non-vacuity witness on `ℝ`.** With Gaussian weight `f(x) = exp (-x² / 2)`, convex
`1`-Lipschitz potentials `u(x) = max 0 x` and `v(x) = 0`, all hypotheses of the BV interpolation
theorem hold with strictly positive gradient discrepancy and strictly positive total variation. -/
theorem exists_memBV_convex_lipschitz_interpolation_witness :
    ∃ (f u v : ℝ → ℝ),
      (0 ≤ᵐ[volume] f) ∧ MemBV volume (⊤ : Opens ℝ) f ∧
      0 < (totalVariationOn volume (⊤ : Opens ℝ) f).toReal ∧
      ConvexOn ℝ Set.univ u ∧ ConvexOn ℝ Set.univ v ∧
      LipschitzWith (Real.toNNReal 1) u ∧ LipschitzWith (Real.toNNReal 1) v ∧
      0 < ∫ x : ℝ, ‖gradient u x - gradient v x‖ ^ 2 * f x ∂volume := by
  set f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  refine ⟨f, fun x ↦ max 0 x, 0, Eventually.of_forall fun _ ↦ (Real.exp_pos _).le,
    memBV_exp_neg_sq_div_two_real, ?_, (convexOn_const 0 convex_univ).sup (convexOn_id convex_univ),
    convexOn_const 0 convex_univ, lipschitzWith_max_zero_id,
    (LipschitzWith.const 0).weaken (NNReal.zero_le_coe), ?_⟩
  · have hcf : ContDiff ℝ 1 f := Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)
    refine ENNReal.toReal_pos ?_ memBV_exp_neg_sq_div_two_real.totalVariationOn_lt_top.ne
    rw [hcf.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv
      (μ := volume) (Ω := (⊤ : Opens ℝ)), Opens.coe_top, Measure.restrict_univ]
    intro h0
    have hae := (lintegral_eq_zero_iff (measurable_fderiv ℝ f).eNorm).mp h0
    have h1 (x : ℝ) (hx : x ≠ 0) : ‖fderiv ℝ f x‖ₑ ≠ 0 := by
      rw [ne_eq, eNorm_eq_zero, ← norm_eq_zero, ← norm_deriv_eq_norm_fderiv,
        (hasDerivAt_exp_neg_sq_div_two x).deriv, norm_eq_zero]
      exact mul_ne_zero (neg_ne_zero.mpr hx) (Real.exp_pos _).ne'
    exact (by simp : volume (Set.Ioi (0 : ℝ)) ≠ 0)
      (measure_mono_null (fun x hx ↦ h1 x (Set.mem_Ioi.mp hx).ne') (ae_iff.mp hae))
  · have hfint := bv_int memBV_exp_neg_sq_div_two_real
    have hgrad_u (x : ℝ) (hx : 0 < x) : gradient (fun y : ℝ ↦ max 0 y) x = 1 := by
      have hloc : (fun y : ℝ ↦ max 0 y) =ᶠ[𝓝 x] fun y ↦ y := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with y hy
        exact max_eq_right (Set.mem_Ioi.mp hy).le
      rw [hloc.gradient_eq]; exact (hasDerivAt_id x).hasGradientAt.gradient
    have hint_E : Integrable
        (fun x : ℝ ↦ ‖gradient (fun y : ℝ ↦ max 0 y) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 * f x)
        volume := hfint.norm.mono'
      ((((measurable_gradient _).sub (measurable_gradient _)).norm.pow_const
        2).aestronglyMeasurable.mul hfint.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), show gradient (0 : ℝ → ℝ) x = 0 by simp,
        sub_zero]
      have hle := norm_grad_le zero_le_one lipschitzWith_max_zero_id x
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by nlinarith [norm_nonneg (gradient (fun y : ℝ ↦ max 0 y) x)]))
    have hpos_Icc : 0 < ∫ x in Set.Icc (1 : ℝ) 2, f x ∂volume := by
      have hle : ∫ x in Set.Icc (1 : ℝ) 2, Real.exp (-2 : ℝ) ∂volume ≤
          ∫ x in Set.Icc (1 : ℝ) 2, f x ∂volume :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hfint.integrableOn
          measurableSet_Icc fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc] at hle
      norm_num at hle; linarith [Real.exp_pos (-2 : ℝ)]
    refine hpos_Icc.trans_le ((setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_).trans_le
      (setIntegral_le_integral hint_E
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)))
    simp [hgrad_u x (by linarith [hx.1])]

/-- **Sharpness of convexity (oscillatory counterexample).** Without convexity of the potentials,
no $L^q$-to-$L^2$ ($1 \le q \le \infty$) potential-to-gradient interpolation holds for a BV weight:
with Gaussian weight `f(x) = exp (-x² / 2)` on `ℝ`, the sequence
`u_k(x) = sin ((k + 1) x) / (k + 1)` is uniformly `1`-Lipschitz and satisfies
`|u_k(x)| ≤ 1 / (k + 1)` everywhere, yet `∫ ‖∇ u_k‖² f` stays uniformly bounded below by a
strictly positive constant `c₀ > 0` for all `k : ℕ`. -/
theorem exists_lipschitz_seq_not_interpolation_without_convexity :
    ∃ (f : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (c₀ : ℝ),
      (0 ≤ᵐ[volume] f) ∧ MemBV volume (⊤ : Opens ℝ) f ∧
      (∀ k, LipschitzWith (Real.toNNReal 1) (u k)) ∧
      (∀ k x, |u k x| ≤ 1 / ((k : ℝ) + 1)) ∧
      0 < c₀ ∧
      ∀ k, c₀ ≤ ∫ x : ℝ, ‖gradient (u k) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 * f x ∂volume := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  let u : ℕ → ℝ → ℝ := fun k x ↦ Real.sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1)
  have hfint := bv_int memBV_exp_neg_sq_div_two_real
  have hderiv (k : ℕ) (x : ℝ) : HasDerivAt (u k) (Real.cos (((k : ℝ) + 1) * x)) x := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 := ((Real.hasDerivAt_sin _).comp x
      (by simpa using (hasDerivAt_id x).const_mul ((k : ℝ) + 1))).div_const ((k : ℝ) + 1)
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ hk.ne'] using h2
  refine ⟨f, u, Real.pi * Real.exp (-(2 * Real.pi) ^ 2 / 2),
    Eventually.of_forall fun _ ↦ (Real.exp_pos _).le,
    memBV_exp_neg_sq_div_two_real, fun k ↦ lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (hderiv k x).differentiableAt) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal 1 zero_le_one, (hderiv k x).deriv,
          Real.norm_eq_abs]; exact Real.abs_cos_le_one _,
    fun k x ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hk]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk.le,
    by positivity, fun k ↦ ?_⟩
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcos_int : ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi),
      Real.cos (((k : ℝ) + 1) * x) ^ 2 ∂volume = Real.pi := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ ↦ Real.cos y ^ 2) (a := (0 : ℝ)) (b := 2 * Real.pi) hk.ne'
    simp only [mul_zero] at hsub; rw [hsub, integral_cos_sq]
    rw [show Real.sin (((k : ℝ) + 1) * (2 * Real.pi)) = 0 by
      rw [show ((k : ℝ) + 1) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]; exact Real.sin_nat_mul_pi (2 * (k + 1)),
      Real.sin_zero, smul_eq_mul]; field_simp [hk.ne']; ring
  have hgrad_sq (x : ℝ) :
      ‖gradient (u k) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 = Real.cos (((k : ℝ) + 1) * x) ^ 2 := by
    have hg : gradient (u k) x = Real.cos (((k : ℝ) + 1) * x) :=
      (hderiv k x).hasGradientAt.gradient
    rw [hg, show gradient (0 : ℝ → ℝ) x = 0 by simp, sub_zero, Real.norm_eq_abs, sq_abs]
  have hint_k : Integrable
      (fun x : ℝ ↦ ‖gradient (u k) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 * f x) volume := by
    rw [show (fun x : ℝ ↦ ‖gradient (u k) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 * f x) =
        fun x ↦ Real.cos (((k : ℝ) + 1) * x) ^ 2 * f x by ext x; rw [hgrad_sq x]]
    refine hfint.norm.mono'
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow
        2).aestronglyMeasurable.mul hfint.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [← sq_abs]; nlinarith [Real.abs_cos_le_one (((k : ℝ) + 1) * x),
          abs_nonneg (Real.cos (((k : ℝ) + 1) * x))]))
  calc Real.pi * Real.exp (-(2 * Real.pi) ^ 2 / 2)
      = ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi),
          Real.cos (((k : ℝ) + 1) * x) ^ 2 * Real.exp (-(2 * Real.pi) ^ 2 / 2) ∂volume := by
        rw [integral_mul_const, hcos_int]
    _ ≤ ∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖gradient (u k) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 * f x ∂volume :=
        setIntegral_mono_on
          (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).mul
            continuous_const).integrableOn_Ioc hint_k.integrableOn measurableSet_Ioc
          fun x hx ↦ by
            rw [hgrad_sq x]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, Real.pi_pos])) (sq_nonneg _)
    _ ≤ ∫ x : ℝ, ‖gradient (u k) x - gradient (0 : ℝ → ℝ) x‖ ^ 2 * f x ∂volume :=
        setIntegral_le_integral hint_k
          (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

end Witnesses

end TauCeti
