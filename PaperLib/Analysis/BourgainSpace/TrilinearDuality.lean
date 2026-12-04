module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trilinear Convolution-Multiplier Slicing and `L²` Self-Duality

Measure-theoretic Cauchy–Schwarz slicing inequalities and Hilbert-space self-duality lifting
weighted $L^2$ kernel slice bounds to continuous bilinear convolution-multiplier operators on
$L^2(G, \mu)$ for an additive group $(G, \mu)$ with a translation- and negation-invariant measure.

## Main declarations

* `MeasureTheory.lintegral_trilinear_neg_eq`, `MeasureTheory.lintegral_trilinear_swap_eq`:
  reflection $(z, w) \mapsto (-z, -w)$ and convolution-swap $(z, w) \mapsto (z, z - w)$
  symmetries for `ENNReal` trilinear convolution-multiplier integrals.
* `MeasureTheory.lintegral_trilinear_output_slice_le`,
  `MeasureTheory.lintegral_trilinear_input1_slice_le`,
  `MeasureTheory.lintegral_trilinear_input2_slice_le`,
  `MeasureTheory.lintegral_trilinear_add_le`, `MeasureTheory.lintegral_trilinear_finset_sum_le`:
  output-, first-input-, and second-input-slice Cauchy–Schwarz bounds and finite-sum kernel
  decomposition bounds.
* `MeasureTheory.Lp.integrable_convMultiplier_prod`,
  `MeasureTheory.Lp.norm_integral_convMultiplier_le`,
  `MeasureTheory.Lp.convMultiplierBilinCLM`,
  `MeasureTheory.Lp.norm_convMultiplierBilinCLM_apply_le`,
  `MeasureTheory.Lp.norm_convMultiplierBilinCLM_le`,
  `MeasureTheory.Lp.inner_convMultiplierBilinCLM`,
  `MeasureTheory.Lp.convMultiplierBilinCLM_eq_iff`,
  `MeasureTheory.Lp.ae_integrable_convMultiplier`,
  `MeasureTheory.Lp.coeFn_convMultiplierBilinCLM`: $L^2(G, \mu)$ product integrability, Bochner
  norm estimate, continuous bilinear operator via Riesz representation, and a.e. integral formula.
* `MeasureTheory.Lp.unitStripConvKernel`,
  `MeasureTheory.Lp.exists_convMultiplierBilinCLM_unitStripConvKernel_ne_zero`,
  `MeasureTheory.not_exists_trilinear_bound_const_one`: concrete bounded-slice and
  unbounded-slice kernel examples on $(\mathbb{R}, \mathrm{volume})$.
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory

section TrilinearSymmetry

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] {μ : Measure G}

/-- Reflection symmetry $(z, w) \mapsto (-z, -w)$ for an extended-nonnegative trilinear
convolution-multiplier integral with respect to a negation-invariant measure. -/
theorem lintegral_trilinear_neg_eq [MeasurableNeg G] [Measure.IsNegInvariant μ]
    (K : G × G → ℝ≥0∞) (f g h : G → ℝ≥0∞) :
    ∫⁻ z, ∫⁻ w, K (-z, -w) * f (z - w) * g w * h z ∂μ ∂μ =
      ∫⁻ z, ∫⁻ w, K (z, w) * f (-(z - w)) * g (-w) * h (-z) ∂μ ∂μ := by
  rw [← lintegral_neg_eq_self (μ := μ)
    (fun z ↦ ∫⁻ w, K (z, w) * f (-(z - w)) * g (-w) * h (-z) ∂μ)]
  refine lintegral_congr fun z ↦ ?_
  rw [← lintegral_neg_eq_self (μ := μ)
    (fun w ↦ K (-z, w) * f (-(-z - w)) * g (-w) * h (-(-z)))]
  refine lintegral_congr fun w ↦ ?_
  have hsub : -(-z - -w) = z - w := by abel
  rw [neg_neg, neg_neg, hsub]

/-- Convolution-swap symmetry $(z, w) \mapsto (z, z - w)$ for an extended-nonnegative trilinear
convolution-multiplier integral with respect to a left-translation- and negation-invariant
measure. -/
theorem lintegral_trilinear_swap_eq [MeasurableAdd G] [MeasurableNeg G]
    [Measure.IsAddLeftInvariant μ] [Measure.IsNegInvariant μ]
    (K : G × G → ℝ≥0∞) (f g h : G → ℝ≥0∞) :
    ∫⁻ z, ∫⁻ w, K (z, z - w) * f (z - w) * g w * h z ∂μ ∂μ =
      ∫⁻ z, ∫⁻ w, K (z, w) * g (z - w) * f w * h z ∂μ ∂μ := by
  refine lintegral_congr fun z ↦ ?_
  rw [← lintegral_sub_left_eq_self (μ := μ)
    (fun w ↦ K (z, w) * g (z - w) * f w * h z) z]
  refine lintegral_congr fun w ↦ ?_
  rw [sub_sub_cancel]
  ring

end TrilinearSymmetry

section TrilinearSlices

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] {μ : Measure G}

private lemma ennreal_sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

private lemma lintegral_trilinear_of_factor_bounds [SFinite μ]
    {K : G × G → ℝ≥0∞} {f g h : G → ℝ≥0∞} {F H : G × G → ℝ≥0∞}
    (hF : Measurable F) (hH : Measurable H)
    (hfac : ∀ z w, K (z, w) * f (z - w) * g w * h z = F (z, w) * H (z, w))
    {M A B C : ℝ≥0∞}
    (hF2 : ∫⁻ p, F p ^ 2 ∂(μ.prod μ) ≤ M ^ 2 * A)
    (hH2 : ∫⁻ p, H p ^ 2 ∂(μ.prod μ) = B * C) :
    ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      M * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) := by
  have hprod :
      ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ = ∫⁻ p, F p * H p ∂(μ.prod μ) := by
    rw [lintegral_prod (fun p ↦ F p * H p) (hF.mul hH).aemeasurable]
    exact lintegral_congr fun z ↦ lintegral_congr fun w ↦ hfac z w
  rw [hprod]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) Real.HolderConjugate.two_two
    hF.aemeasurable hH.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at hcs
  refine hcs.trans ?_
  rw [hH2]
  calc
    (∫⁻ p, F p ^ 2 ∂μ.prod μ) ^ (1 / 2 : ℝ) * (B * C) ^ (1 / 2 : ℝ)
        ≤ (M ^ 2 * A) ^ (1 / 2 : ℝ) * (B * C) ^ (1 / 2 : ℝ) := by gcongr
    _ = M * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennreal_sq_rpow_half]
          ring

/-- Output-slice Cauchy–Schwarz trilinear bound: if every output slice $w \mapsto K(z, w)$
satisfies $\int K(z, w)^2\,d\mu(w) \le M^2$, then the trilinear convolution-multiplier
integral is bounded by $M \|f\|_{L^2} \|g\|_{L^2} \|h\|_{L^2}$. -/
theorem lintegral_trilinear_output_slice_le
    [MeasurableAdd₂ G] [MeasurableNeg G] [Measure.IsAddLeftInvariant μ] [SFinite μ]
    {K : G × G → ℝ≥0∞} (hK : Measurable K)
    {M : ℝ≥0∞} (hslice : ∀ z, ∫⁻ w, K (z, w) ^ 2 ∂μ ≤ M ^ 2)
    {f g h : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let F : G × G → ℝ≥0∞ := fun p ↦ K p * h p.1
  let H : G × G → ℝ≥0∞ := fun p ↦ f (p.1 - p.2) * g p.2
  have hF : Measurable F := hK.mul (hh.comp measurable_fst)
  have hH : Measurable H :=
    (hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  have hF2 : ∫⁻ p, F p ^ 2 ∂(μ.prod μ) ≤ M ^ 2 * ∫⁻ x, h x ^ 2 ∂μ := by
    rw [lintegral_prod (fun p ↦ F p ^ 2) (hF.pow_const 2).aemeasurable]
    refine (lintegral_mono fun z ↦ ?_).trans_eq (lintegral_const_mul _ (hh.pow_const 2))
    simp_rw [F, mul_pow]
    rw [lintegral_mul_const (h z ^ 2) (show Measurable (fun w ↦ K (z, w) ^ 2) by fun_prop)]
    exact mul_le_mul_of_nonneg_right (hslice z) zero_le
  have hH2 : ∫⁻ p, H p ^ 2 ∂(μ.prod μ) = (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
    rw [lintegral_prod_symm (fun p ↦ H p ^ 2) (hH.pow_const 2).aemeasurable]
    have hstep : ∀ w, ∫⁻ z, (f (z - w) * g w) ^ 2 ∂μ = (∫⁻ x, f x ^ 2 ∂μ) * g w ^ 2 := fun w ↦ by
      simp_rw [mul_pow]
      rw [lintegral_mul_const (g w ^ 2) (show Measurable (fun z ↦ f (z - w) ^ 2) by fun_prop),
        lintegral_sub_right_eq_self (fun x ↦ f x ^ 2) w]
    simp_rw [H, hstep]
    exact lintegral_const_mul _ (hg.pow_const 2)
  exact (lintegral_trilinear_of_factor_bounds hF hH (fun _ _ ↦ by dsimp only [F, H]; ring)
    hF2 hH2).trans_eq (by ring)

/-- First-input-slice Cauchy–Schwarz trilinear bound: if every slice $z \mapsto K(z, w)$
satisfies $\int K(z, w)^2\,d\mu(z) \le M^2$, then the trilinear convolution-multiplier
integral is bounded by $M \|f\|_{L^2} \|g\|_{L^2} \|h\|_{L^2}$. -/
theorem lintegral_trilinear_input1_slice_le
    [MeasurableAdd₂ G] [MeasurableNeg G]
    [Measure.IsAddLeftInvariant μ] [Measure.IsNegInvariant μ] [SFinite μ]
    {K : G × G → ℝ≥0∞} (hK : Measurable K)
    {M : ℝ≥0∞} (hslice : ∀ w, ∫⁻ z, K (z, w) ^ 2 ∂μ ≤ M ^ 2)
    {f g h : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let F : G × G → ℝ≥0∞ := fun p ↦ K p * g p.2
  let H : G × G → ℝ≥0∞ := fun p ↦ f (p.1 - p.2) * h p.1
  have hF : Measurable F := hK.mul (hg.comp measurable_snd)
  have hH : Measurable H :=
    (hf.comp (measurable_fst.sub measurable_snd)).mul (hh.comp measurable_fst)
  have hF2 : ∫⁻ p, F p ^ 2 ∂(μ.prod μ) ≤ M ^ 2 * ∫⁻ x, g x ^ 2 ∂μ := by
    rw [lintegral_prod_symm (fun p ↦ F p ^ 2) (hF.pow_const 2).aemeasurable]
    refine (lintegral_mono fun w ↦ ?_).trans_eq (lintegral_const_mul _ (hg.pow_const 2))
    simp_rw [F, mul_pow]
    rw [lintegral_mul_const (g w ^ 2) (show Measurable (fun z ↦ K (z, w) ^ 2) by fun_prop)]
    exact mul_le_mul_of_nonneg_right (hslice w) zero_le
  have hH2 : ∫⁻ p, H p ^ 2 ∂(μ.prod μ) = (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, h x ^ 2 ∂μ := by
    rw [lintegral_prod (fun p ↦ H p ^ 2) (hH.pow_const 2).aemeasurable]
    have hstep : ∀ z, ∫⁻ w, (f (z - w) * h z) ^ 2 ∂μ = (∫⁻ x, f x ^ 2 ∂μ) * h z ^ 2 := fun z ↦ by
      simp_rw [mul_pow]
      rw [lintegral_mul_const (h z ^ 2) (show Measurable (fun w ↦ f (z - w) ^ 2) by fun_prop),
        lintegral_sub_left_eq_self (fun x ↦ f x ^ 2) z]
    simp_rw [H, hstep]
    exact lintegral_const_mul _ (hh.pow_const 2)
  exact (lintegral_trilinear_of_factor_bounds hF hH (fun _ _ ↦ by dsimp only [F, H]; ring)
    hF2 hH2).trans_eq (by ring)

/-- Second-input-slice Cauchy–Schwarz trilinear bound: if every diagonal slice
$w \mapsto K(u + w, w)$ satisfies $\int K(u + w, w)^2\,d\mu(w) \le M^2$, then the trilinear
convolution-multiplier integral is bounded by $M \|f\|_{L^2} \|g\|_{L^2} \|h\|_{L^2}$. -/
theorem lintegral_trilinear_input2_slice_le
    [MeasurableAdd₂ G] [MeasurableNeg G] [Measure.IsAddLeftInvariant μ] [SFinite μ]
    {K : G × G → ℝ≥0∞} (hK : Measurable K)
    {M : ℝ≥0∞} (hslice : ∀ u, ∫⁻ w, K (u + w, w) ^ 2 ∂μ ≤ M ^ 2)
    {f g h : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let F : G × G → ℝ≥0∞ := fun p ↦ K p * f (p.1 - p.2)
  let H : G × G → ℝ≥0∞ := fun p ↦ g p.2 * h p.1
  have hF : Measurable F := hK.mul (hf.comp (measurable_fst.sub measurable_snd))
  have hH : Measurable H := (hg.comp measurable_snd).mul (hh.comp measurable_fst)
  have hF2 : ∫⁻ p, F p ^ 2 ∂(μ.prod μ) ≤ M ^ 2 * ∫⁻ x, f x ^ 2 ∂μ := by
    rw [lintegral_prod_symm (fun p ↦ F p ^ 2) (hF.pow_const 2).aemeasurable]
    have hshift : ∀ w,
        ∫⁻ z, (K (z, w) * f (z - w)) ^ 2 ∂μ = ∫⁻ u, K (u + w, w) ^ 2 * f u ^ 2 ∂μ := fun w ↦ by
      rw [← lintegral_add_right_eq_self (μ := μ) (fun z ↦ (K (z, w) * f (z - w)) ^ 2) w]
      exact lintegral_congr fun u ↦ by rw [add_sub_cancel_right, mul_pow]
    simp_rw [F, hshift]
    have hsh_meas : Measurable (fun p : G × G ↦ K (p.2 + p.1, p.1) ^ 2 * f p.2 ^ 2) := by
      fun_prop
    rw [← lintegral_prod (fun p : G × G ↦ K (p.2 + p.1, p.1) ^ 2 * f p.2 ^ 2)
        hsh_meas.aemeasurable,
      lintegral_prod_symm (fun p : G × G ↦ K (p.2 + p.1, p.1) ^ 2 * f p.2 ^ 2)
        hsh_meas.aemeasurable]
    refine (lintegral_mono fun u ↦ ?_).trans_eq (lintegral_const_mul _ (hf.pow_const 2))
    dsimp only
    rw [lintegral_mul_const (f u ^ 2) (show Measurable (fun w ↦ K (u + w, w) ^ 2) by fun_prop)]
    exact mul_le_mul_of_nonneg_right (hslice u) zero_le
  have hH2 : ∫⁻ p, H p ^ 2 ∂(μ.prod μ) = (∫⁻ x, g x ^ 2 ∂μ) * ∫⁻ x, h x ^ 2 ∂μ := by
    rw [lintegral_prod_symm (fun p ↦ H p ^ 2) (hH.pow_const 2).aemeasurable]
    have hstep : ∀ w, ∫⁻ z, (g w * h z) ^ 2 ∂μ = g w ^ 2 * ∫⁻ z, h z ^ 2 ∂μ := fun w ↦ by
      simp_rw [mul_pow]; exact lintegral_const_mul _ (hh.pow_const 2)
    simp_rw [H, hstep]
    exact lintegral_mul_const _ (hg.pow_const 2)
  exact (lintegral_trilinear_of_factor_bounds hF hH (fun _ _ ↦ by dsimp only [F, H]; ring)
    hF2 hH2).trans_eq (by ring)

/-- Binary kernel decomposition bound for trilinear convolution-multiplier integrals: if
$K \le K_1 + K_2$ pointwise and $K_1, K_2$ satisfy trilinear bounds with constants $M_1, M_2$,
then $K$ satisfies the trilinear bound with constant $M_1 + M_2$. -/
theorem lintegral_trilinear_add_le
    [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ]
    {K K₁ K₂ : G × G → ℝ≥0∞} (hK₁ : Measurable K₁)
    (hK : ∀ z w, K (z, w) ≤ K₁ (z, w) + K₂ (z, w))
    {f g h : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {M₁ M₂ : ℝ≥0∞}
    (h₁ : ∫⁻ z, ∫⁻ w, K₁ (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      M₁ * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    (h₂ : ∫⁻ z, ∫⁻ w, K₂ (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      M₂ * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) :
    ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      (M₁ + M₂) * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hm₁ : Measurable (fun p : G × G ↦ K₁ p * f (p.1 - p.2) * g p.2 * h p.1) := by fun_prop
  have hmono :
      ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
        ∫⁻ z, ((∫⁻ w, K₁ (z, w) * f (z - w) * g w * h z ∂μ) +
          ∫⁻ w, K₂ (z, w) * f (z - w) * g w * h z ∂μ) ∂μ := by
    refine lintegral_mono fun z ↦ ?_
    rw [← lintegral_add_left (show Measurable (fun w ↦ K₁ (z, w) * f (z - w) * g w * h z) by
      fun_prop)]
    refine lintegral_mono fun w ↦ ?_
    have hpt :
        (K₁ (z, w) + K₂ (z, w)) * f (z - w) * g w * h z =
          K₁ (z, w) * f (z - w) * g w * h z + K₂ (z, w) * f (z - w) * g w * h z := by ring
    rw [← hpt]
    gcongr
    exact hK z w
  refine hmono.trans ?_
  rw [lintegral_add_left hm₁.lintegral_prod_right']
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Finite-sum kernel decomposition bound for trilinear convolution-multiplier integrals: if
$K \le \sum_{i \in s} K_i$ pointwise and each $K_i$ satisfies a trilinear bound with constant
$M_i$, then $K$ satisfies the trilinear bound with constant $\sum_{i \in s} M_i$. -/
theorem lintegral_trilinear_finset_sum_le {ι : Type*}
    [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ]
    (s : Finset ι) {K : G × G → ℝ≥0∞} {Kᵢ : ι → G × G → ℝ≥0∞}
    (hKᵢ : ∀ i ∈ s, Measurable (Kᵢ i))
    (hK : ∀ z w, K (z, w) ≤ ∑ i ∈ s, Kᵢ i (z, w))
    {f g h : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {Mᵢ : ι → ℝ≥0∞}
    (hb : ∀ i ∈ s, ∫⁻ z, ∫⁻ w, Kᵢ i (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      Mᵢ i * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) :
    ∫⁻ z, ∫⁻ w, K (z, w) * f (z - w) * g w * h z ∂μ ∂μ ≤
      (∑ i ∈ s, Mᵢ i) * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction generalizing K with
  | empty =>
    have hK0 : ∀ z w, K (z, w) = 0 := fun z w ↦ le_antisymm (by simpa using hK z w) zero_le
    simp [hK0]
  | insert a s ha ih =>
    have hsplit : ∀ z w, K (z, w) ≤ Kᵢ a (z, w) + ∑ i ∈ s, Kᵢ i (z, w) := fun z w ↦ by
      simpa [Finset.sum_insert ha] using hK z w
    have hrest := ih (K := fun p ↦ ∑ i ∈ s, Kᵢ i p)
      (fun i hi ↦ hKᵢ i (Finset.mem_insert_of_mem hi)) (fun _ _ ↦ le_rfl)
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using
      lintegral_trilinear_add_le (K₂ := fun p ↦ ∑ i ∈ s, Kᵢ i p)
        (hKᵢ a (Finset.mem_insert_self a s)) hsplit hf hg hh
        (hb a (Finset.mem_insert_self a s)) hrest

end TrilinearSlices

namespace Lp

section ConvMultiplierHelpers

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

private lemma lintegral_enorm_sq_rpow_half_eq_eLpNorm (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) = eLpNorm f 2 μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    eLpNorm']
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

private lemma ae_sub_prod [Measure.IsAddLeftInvariant μ] [SFinite μ]
    {α : Type*} {f f' : G → α} (h : f =ᵐ[μ] f') :
    (fun p : G × G ↦ f (p.1 - p.2)) =ᵐ[μ.prod μ] fun p : G × G ↦ f' (p.1 - p.2) := by
  obtain ⟨t, ht_sub, ht_meas, ht_zero⟩ := exists_measurable_superset_of_null h
  have hT_meas : MeasurableSet {p : G × G | p.1 - p.2 ∈ t} :=
    ht_meas.preimage (measurable_fst.sub measurable_snd)
  have hT_zero : (μ.prod μ) {p : G × G | p.1 - p.2 ∈ t} = 0 := by
    rw [Measure.prod_apply_symm hT_meas]
    have hslice : ∀ w, μ {z | z - w ∈ t} = 0 := fun w ↦ by
      have hset : MeasurableSet {z | z - w ∈ t} :=
        ht_meas.preimage (measurable_id.sub measurable_const)
      have hind : {z | z - w ∈ t}.indicator (1 : G → ℝ≥0∞) =
          fun z ↦ t.indicator (1 : G → ℝ≥0∞) (z - w) := by
        ext z; by_cases hz : z - w ∈ t <;> simp [hz]
      rw [← lintegral_indicator_one hset, hind,
        lintegral_sub_right_eq_self (t.indicator (1 : G → ℝ≥0∞)) w,
        lintegral_indicator_one ht_meas, ht_zero]
    simp [hslice]
  exact measure_mono_null (fun _ hp ↦ ht_sub hp) hT_zero

private lemma ae_convMultiplier_rep [Measure.IsAddLeftInvariant μ] [SFinite μ]
    (k : G × G → ℂ) (f g h : Lp ℂ 2 μ) :
    ∃ (f' g' h' : G → ℂ),
      Measurable f' ∧ Measurable g' ∧ Measurable h' ∧
      f =ᵐ[μ] f' ∧ g =ᵐ[μ] g' ∧ h =ᵐ[μ] h' ∧
      (fun p : G × G ↦ starRingEnd ℂ (h p.1) * (k p * f (p.1 - p.2) * g p.2)) =ᵐ[μ.prod μ]
        fun p : G × G ↦ starRingEnd ℂ (h' p.1) * (k p * f' (p.1 - p.2) * g' p.2) := by
  refine ⟨(Lp.aestronglyMeasurable f).mk f, (Lp.aestronglyMeasurable g).mk g,
    (Lp.aestronglyMeasurable h).mk h,
    (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk,
    (Lp.aestronglyMeasurable g).ae_eq_mk,
    (Lp.aestronglyMeasurable h).ae_eq_mk, ?_⟩
  filter_upwards [ae_sub_prod (Lp.aestronglyMeasurable f).ae_eq_mk,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (Lp.aestronglyMeasurable g).ae_eq_mk,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (Lp.aestronglyMeasurable h).ae_eq_mk]
    with p hp1 hp2 hp3
  simp only [hp1, hp2, hp3]

end ConvMultiplierHelpers

section ConvMultiplierIntegrable

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G}
  [Measure.IsAddLeftInvariant μ] [SFinite μ]
  (k : G × G → ℂ) (hk : Measurable k) (M : ℝ)
  (hbound : ∀ f g h : G → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    ∫⁻ z, ∫⁻ w, ‖k (z, w)‖ₑ * f (z - w) * g w * h z ∂μ ∂μ ≤
      ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ))

include hk hbound

private lemma lintegral_enorm_convMultiplier_prod_le (f g h : Lp ℂ 2 μ) :
    ∫⁻ p : G × G, ‖starRingEnd ℂ (h p.1) * (k p * f (p.1 - p.2) * g p.2)‖ₑ ∂(μ.prod μ) ≤
      ENNReal.ofReal M * eLpNorm f 2 μ * eLpNorm g 2 μ * eLpNorm h 2 μ := by
  obtain ⟨f', g', h', hf'_m, hg'_m, hh'_m, hf'_ae, hg'_ae, hh'_ae, hprod_ae⟩ :=
    ae_convMultiplier_rep k f g h
  have hen_eq :
      ∫⁻ p : G × G, ‖starRingEnd ℂ (h p.1) * (k p * f (p.1 - p.2) * g p.2)‖ₑ ∂(μ.prod μ) =
        ∫⁻ z, ∫⁻ w, ‖k (z, w)‖ₑ * ‖f' (z - w)‖ₑ * ‖g' w‖ₑ * ‖h' z‖ₑ ∂μ ∂μ := by
    rw [lintegral_congr_ae (hprod_ae.mono fun p hp ↦ congrArg eNorm hp)]
    have hm : Measurable (fun p : G × G ↦
        ‖starRingEnd ℂ (h' p.1) * (k p * f' (p.1 - p.2) * g' p.2)‖ₑ) :=
      ((Complex.continuous_conj.measurable.comp (hh'_m.comp measurable_fst)).mul
        (show Measurable (fun p : G × G ↦ k p * f' (p.1 - p.2) * g' p.2) by fun_prop)).eNorm
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun z ↦ lintegral_congr fun w ↦ ?_
    simp only [eNorm_mul, RCLike.eNorm_conj]; ring
  rw [hen_eq]
  have hnorm_eq : ∀ {u : Lp ℂ 2 μ} {u' : G → ℂ}, u =ᵐ[μ] u' →
      (∫⁻ x, ‖u' x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) = eLpNorm u 2 μ := fun {u u'} hu ↦ by
    rw [← lintegral_enorm_sq_rpow_half_eq_eLpNorm u]
    exact congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr_ae (hu.symm.mono fun x hx ↦ by
      dsimp only; rw [hx]))
  simpa only [hnorm_eq hf'_ae, hnorm_eq hg'_ae, hnorm_eq hh'_ae] using
    hbound (fun x ↦ ‖f' x‖ₑ) (fun x ↦ ‖g' x‖ₑ) (fun x ↦ ‖h' x‖ₑ)
      hf'_m.eNorm hg'_m.eNorm hh'_m.eNorm

/-- Product integrability of the trilinear convolution-multiplier integrand on `(μ.prod μ)`
for any `f g h : Lp ℂ 2 μ`, lifted from an `ENNReal` trilinear convolution-multiplier bound. -/
theorem integrable_convMultiplier_prod (f g h : Lp ℂ 2 μ) :
    Integrable
      (fun p : G × G ↦ starRingEnd ℂ (h p.1) * (k p * f (p.1 - p.2) * g p.2))
      (μ.prod μ) := by
  obtain ⟨f', g', h', hf'_m, hg'_m, hh'_m, _, _, _, hprod_ae⟩ :=
    ae_convMultiplier_rep k f g h
  have hm' : Measurable (fun p : G × G ↦
      starRingEnd ℂ (h' p.1) * (k p * f' (p.1 - p.2) * g' p.2)) :=
    (Complex.continuous_conj.measurable.comp (hh'_m.comp measurable_fst)).mul
      (show Measurable (fun p : G × G ↦ k p * f' (p.1 - p.2) * g' p.2) by fun_prop)
  refine ⟨hm'.aestronglyMeasurable.congr hprod_ae.symm, ?_⟩
  rw [HasFiniteIntegral]
  exact (lintegral_enorm_convMultiplier_prod_le k hk M hbound f g h).trans_lt (by finiteness)

end ConvMultiplierIntegrable

section ConvMultiplierDuality

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G}
  [Measure.IsAddLeftInvariant μ] [SFinite μ]
  (k : G × G → ℂ) (hk : Measurable k) (M : ℝ) (hM : 0 ≤ M)
  (hbound : ∀ f g h : G → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    ∫⁻ z, ∫⁻ w, ‖k (z, w)‖ₑ * f (z - w) * g w * h z ∂μ ∂μ ≤
      ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ))

include hk hM hbound

/-- Bochner trilinear norm bound on `L²(G, μ)` lifted from an `ENNReal` trilinear
convolution-multiplier bound. -/
theorem norm_integral_convMultiplier_le (f g h : Lp ℂ 2 μ) :
    ‖∫ z, ∫ w, starRingEnd ℂ (h z) * (k (z, w) * f (z - w) * g w) ∂μ ∂μ‖ ≤
      M * ‖f‖ * ‖g‖ * ‖h‖ := by
  have hint := integrable_convMultiplier_prod k hk M hbound f g h
  rw [← integral_prod _ hint]
  refine ((norm_integral_le_integral_norm _).trans_eq
    (integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable)).trans ?_
  refine (ENNReal.toReal_mono (by finiteness)
    (lintegral_enorm_convMultiplier_prod_le k hk M hbound f g h)).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← Lp.norm_def]

private noncomputable def convMultiplierDualCLM (f g : Lp ℂ 2 μ) : StrongDual ℂ (Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        starRingEnd ℂ (∫ z, ∫ w, starRingEnd ℂ (h z) * (k (z, w) * f (z - w) * g w) ∂μ ∂μ)
      map_add' := fun h₁ h₂ ↦ by
        rw [← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g (h₁ + h₂)),
          ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g h₁),
          ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g h₂), ← map_add,
          ← integral_add (integrable_convMultiplier_prod k hk M hbound f g h₁)
            (integrable_convMultiplier_prod k hk M hbound f g h₂)]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
          (Lp.coeFn_add h₁ h₂)] with p hp
        simp only [Pi.add_apply, hp, map_add, add_mul]
      map_smul' := fun c h ↦ by
        rw [← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g (c • h)),
          ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g h),
          RingHom.id_apply, smul_eq_mul]
        conv_rhs => rw [← starRingEnd_self_apply c, ← map_mul, ← integral_const_mul]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
          (Lp.coeFn_smul c h)] with p hp
        simp only [Pi.smul_apply, smul_eq_mul, hp, map_mul, mul_assoc] }
    (M * ‖f‖ * ‖g‖)
    (fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
      exact norm_integral_convMultiplier_le k hk M hM hbound f g h)

private noncomputable def convMultiplierBilinRaw (f g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (convMultiplierDualCLM k hk M hM hbound f g)

private lemma inner_convMultiplierBilinRaw (f g h : Lp ℂ 2 μ) :
    ⟪h, convMultiplierBilinRaw k hk M hM hbound f g⟫_ℂ =
      ∫ z, ∫ w, starRingEnd ℂ (h z) * (k (z, w) * f (z - w) * g w) ∂μ ∂μ := by
  rw [← inner_conj_symm, convMultiplierBilinRaw, InnerProductSpace.toDual_symm_apply]
  change starRingEnd ℂ (starRingEnd ℂ _) = _
  rw [starRingEnd_self_apply]

private lemma norm_convMultiplierBilinRaw_le (f g : Lp ℂ 2 μ) :
    ‖convMultiplierBilinRaw k hk M hM hbound f g‖ ≤ M * ‖f‖ * ‖g‖ := by
  rw [convMultiplierBilinRaw, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma convMultiplierBilinRaw_add_of_ae {f g f₁ g₁ f₂ g₂ : Lp ℂ 2 μ}
    (hae : ∀ h : Lp ℂ 2 μ,
      (fun p : G × G ↦ starRingEnd ℂ (h p.1) * (k p * f (p.1 - p.2) * g p.2)) =ᵐ[μ.prod μ]
        fun p : G × G ↦ starRingEnd ℂ (h p.1) * (k p * f₁ (p.1 - p.2) * g₁ p.2) +
          starRingEnd ℂ (h p.1) * (k p * f₂ (p.1 - p.2) * g₂ p.2)) :
    convMultiplierBilinRaw k hk M hM hbound f g =
      convMultiplierBilinRaw k hk M hM hbound f₁ g₁ +
        convMultiplierBilinRaw k hk M hM hbound f₂ g₂ :=
  ext_inner_left ℂ fun h ↦ by
    rw [inner_add_right, inner_convMultiplierBilinRaw, inner_convMultiplierBilinRaw,
      inner_convMultiplierBilinRaw,
      ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g h),
      ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f₁ g₁ h),
      ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f₂ g₂ h),
      ← integral_add (integrable_convMultiplier_prod k hk M hbound f₁ g₁ h)
        (integrable_convMultiplier_prod k hk M hbound f₂ g₂ h)]
    exact integral_congr_ae (hae h)

private lemma convMultiplierBilinRaw_smul_of_ae {c : ℂ} {f g f₁ g₁ : Lp ℂ 2 μ}
    (hae : ∀ h : Lp ℂ 2 μ,
      (fun p : G × G ↦ starRingEnd ℂ (h p.1) * (k p * f (p.1 - p.2) * g p.2)) =ᵐ[μ.prod μ]
        fun p : G × G ↦ c * (starRingEnd ℂ (h p.1) * (k p * f₁ (p.1 - p.2) * g₁ p.2))) :
    convMultiplierBilinRaw k hk M hM hbound f g =
      c • convMultiplierBilinRaw k hk M hM hbound f₁ g₁ :=
  ext_inner_left ℂ fun h ↦ by
    rw [inner_smul_right, inner_convMultiplierBilinRaw, inner_convMultiplierBilinRaw,
      ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f g h),
      ← integral_prod _ (integrable_convMultiplier_prod k hk M hbound f₁ g₁ h),
      ← integral_const_mul]
    exact integral_congr_ae (hae h)

/-- Continuous bilinear convolution-multiplier operator on $L^2(G, \mu)$ obtained by Hilbert
space self-duality from an `ENNReal` trilinear convolution-multiplier bound with constant $M$. -/
noncomputable def convMultiplierBilinCLM : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (convMultiplierBilinRaw k hk M hM hbound)
      (fun f₁ f₂ g ↦ convMultiplierBilinRaw_add_of_ae k hk M hM hbound fun _ ↦
        (ae_sub_prod (Lp.coeFn_add f₁ f₂)).mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp, Pi.add_apply]; ring)
      (fun c f g ↦ convMultiplierBilinRaw_smul_of_ae k hk M hM hbound fun _ ↦
        (ae_sub_prod (Lp.coeFn_smul c f)).mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp, Pi.smul_apply, smul_eq_mul]; ring)
      (fun f g₁ g₂ ↦ convMultiplierBilinRaw_add_of_ae k hk M hM hbound fun _ ↦
        ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (Lp.coeFn_add g₁ g₂)).mono
          fun _ hp ↦ by dsimp only at hp ⊢; rw [hp, Pi.add_apply]; ring)
      (fun c f g ↦ convMultiplierBilinRaw_smul_of_ae k hk M hM hbound fun _ ↦
        ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (Lp.coeFn_smul c g)).mono
          fun _ hp ↦ by dsimp only at hp ⊢; rw [hp, Pi.smul_apply, smul_eq_mul]; ring))
    M
    (norm_convMultiplierBilinRaw_le k hk M hM hbound)

/-- Inner-product characterization of `convMultiplierBilinCLM`. -/
theorem inner_convMultiplierBilinCLM (f g h : Lp ℂ 2 μ) :
    ⟪h, convMultiplierBilinCLM k hk M hM hbound f g⟫_ℂ =
      ∫ z, ∫ w, starRingEnd ℂ (h z) * (k (z, w) * f (z - w) * g w) ∂μ ∂μ :=
  inner_convMultiplierBilinRaw k hk M hM hbound f g h

/-- Uniqueness characterization of `convMultiplierBilinCLM` by its $L^2$ inner products. -/
theorem convMultiplierBilinCLM_eq_iff (f g u : Lp ℂ 2 μ) :
    u = convMultiplierBilinCLM k hk M hM hbound f g ↔
      ∀ h : Lp ℂ 2 μ, ⟪h, u⟫_ℂ =
        ∫ z, ∫ w, starRingEnd ℂ (h z) * (k (z, w) * f (z - w) * g w) ∂μ ∂μ := by
  constructor
  · rintro rfl h
    exact inner_convMultiplierBilinCLM k hk M hM hbound f g h
  · intro hu
    refine ext_inner_left ℂ fun h ↦ ?_
    rw [hu h, inner_convMultiplierBilinCLM]

/-- Pointwise bilinear norm bound for `convMultiplierBilinCLM`. -/
theorem norm_convMultiplierBilinCLM_apply_le (f g : Lp ℂ 2 μ) :
    ‖convMultiplierBilinCLM k hk M hM hbound f g‖ ≤ M * ‖f‖ * ‖g‖ :=
  norm_convMultiplierBilinRaw_le k hk M hM hbound f g

/-- Operator norm bound for `convMultiplierBilinCLM`. -/
theorem norm_convMultiplierBilinCLM_le :
    ‖convMultiplierBilinCLM k hk M hM hbound‖ ≤ M :=
  LinearMap.mkContinuous₂_norm_le _ hM _

end ConvMultiplierDuality

section ConvMultiplierSigmaFinite

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G}
  [Measure.IsAddLeftInvariant μ] [SigmaFinite μ]
  (k : G × G → ℂ) (hk : Measurable k) (M : ℝ)

include hk in
/-- For a $\sigma$-finite left-invariant measure $\mu$ and any $f, g \in L^2(G, \mu)$, the
convolution-multiplier slice $w \mapsto k(z, w) f(z - w) g(w)$ is integrable for $\mu$-almost
every $z \in G$. -/
theorem ae_integrable_convMultiplier
    (hbound : ∀ f g h : G → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
      ∫⁻ z, ∫⁻ w, ‖k (z, w)‖ₑ * f (z - w) * g w * h z ∂μ ∂μ ≤
        ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    (f g : Lp ℂ 2 μ) :
    ∀ᵐ z ∂μ, Integrable (fun w ↦ k (z, w) * f (z - w) * g w) μ := by
  have hn : ∀ n : ℕ, ∀ᵐ z ∂μ,
      z ∈ spanningSets μ n → Integrable (fun w ↦ k (z, w) * f (z - w) * g w) μ := fun n ↦ by
    let hs := measurableSet_spanningSets μ n
    let hμs := (measure_spanningSets_lt_top μ n).ne
    let h := indicatorConstLp (2 : ℝ≥0∞) hs hμs (1 : ℂ)
    filter_upwards [(integrable_convMultiplier_prod k hk M hbound f g h).prod_right_ae,
      indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hμs) (c := (1 : ℂ))]
      with z hz hcz hzn
    have hval : starRingEnd ℂ (h z) = 1 := by rw [hcz, Set.indicator_of_mem hzn, map_one]
    simpa only [hval, one_mul] using hz
  filter_upwards [ae_all_iff.mpr hn] with z hz
  obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; exact Set.mem_univ z)
  exact hz n hn'

/-- Almost-everywhere integral representation of `convMultiplierBilinCLM` on a $\sigma$-finite
left-invariant measure space:
`convMultiplierBilinCLM k hk M hM hbound f g` agrees $\mu$-almost everywhere with
`fun z ↦ ∫ w, k (z, w) * f (z - w) * g w ∂μ`. -/
theorem coeFn_convMultiplierBilinCLM (hM : 0 ≤ M)
    (hbound : ∀ f g h : G → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
      ∫⁻ z, ∫⁻ w, ‖k (z, w)‖ₑ * f (z - w) * g w * h z ∂μ ∂μ ≤
        ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, h x ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    (f g : Lp ℂ 2 μ) :
    (convMultiplierBilinCLM k hk M hM hbound f g : G → ℂ) =ᵐ[μ]
      fun z ↦ ∫ w, k (z, w) * f (z - w) * g w ∂μ := by
  let u := convMultiplierBilinCLM k hk M hM hbound f g
  let F : G → ℂ := fun z ↦ ∫ w, k (z, w) * f (z - w) * g w ∂μ
  have hae_ind : ∀ (s : Set G) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤),
      (fun z ↦ ∫ w, starRingEnd ℂ (indicatorConstLp (2 : ℝ≥0∞) hs hμs (1 : ℂ) z) *
        (k (z, w) * f (z - w) * g w) ∂μ) =ᵐ[μ] s.indicator F := fun s hs hμs ↦ by
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hμs)
      (c := (1 : ℂ))] with z hz
    rw [integral_const_mul, hz]
    by_cases hzs : z ∈ s <;> simp [hzs, F]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ hμs ↦ integrableOn_Lp_of_measure_ne_top u fact_one_le_two_ennreal.elim hμs.ne)
    (fun s hs hμs ↦ (integrable_indicator_iff hs).mp
      ((integrable_convMultiplier_prod k hk M hbound f g
        (indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne (1 : ℂ))).integral_prod_left.congr
        (hae_ind s hs hμs.ne)))
    fun s hs hμs ↦ ?_
  rw [(L2.inner_indicatorConstLp_one hs hμs.ne u).symm, inner_convMultiplierBilinCLM,
    ← integral_indicator hs]
  exact integral_congr_ae (hae_ind s hs hμs.ne)

end ConvMultiplierSigmaFinite

section Examples

/-- Concrete bounded-slice convolution-multiplier kernel on $\mathbb{R}$ given by the indicator
of the strip $w \in [0, 1]$. -/
@[expose] noncomputable def unitStripConvKernel (p : ℝ × ℝ) : ℂ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) p.2

@[simp, grind =]
theorem unitStripConvKernel_apply (z w : ℝ) :
    unitStripConvKernel (z, w) = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) w := rfl

/-- Measurability of `unitStripConvKernel`. -/
theorem measurable_unitStripConvKernel : Measurable unitStripConvKernel :=
  (measurable_const.indicator measurableSet_Icc).comp measurable_snd

/-- Trilinear convolution-multiplier bound with constant $M = 1$ for `unitStripConvKernel` on
$(\mathbb{R}, \mathrm{volume})$. -/
theorem lintegral_trilinear_unitStripConvKernel_le
    (f g h : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ z, ∫⁻ w, ‖unitStripConvKernel (z, w)‖ₑ * f (z - w) * g w * h z ∂volume ∂volume ≤
      ENNReal.ofReal 1 * (∫⁻ x, f x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
        (∫⁻ x, h x ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  have hslice : ∀ z : ℝ, ∫⁻ w, ‖unitStripConvKernel (z, w)‖ₑ ^ 2 ∂volume ≤ 1 ^ 2 := fun z ↦ by
    have hfun : (fun w ↦ ‖unitStripConvKernel (z, w)‖ₑ ^ 2) =
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
      ext w; by_cases hw : w ∈ Set.Icc (0 : ℝ) 1 <;> simp [unitStripConvKernel, hw]
    rw [hfun, lintegral_indicator measurableSet_Icc]
    simp [Real.volume_Icc]
  simpa only [ENNReal.ofReal_one] using
    lintegral_trilinear_output_slice_le measurable_unitStripConvKernel.eNorm hslice hf hg hh

/-- Nonvanishing example on $(\mathbb{R}, \mathrm{volume})$: the continuous bilinear operator
`convMultiplierBilinCLM` associated with `unitStripConvKernel` is nonzero, taking inner product
$1$ on concrete $L^2(\mathbb{R})$ indicator functions. -/
theorem exists_convMultiplierBilinCLM_unitStripConvKernel_ne_zero :
    ∃ (f g h : Lp ℂ 2 (volume : Measure ℝ)),
      ⟪h, convMultiplierBilinCLM unitStripConvKernel measurable_unitStripConvKernel 1 zero_le_one
        lintegral_trilinear_unitStripConvKernel_le f g⟫_ℂ = 1 ∧
      convMultiplierBilinCLM unitStripConvKernel measurable_unitStripConvKernel 1 zero_le_one
        lintegral_trilinear_unitStripConvKernel_le f g ≠ 0 := by
  have hμ01 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hμf : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμf (1 : ℂ)
  let g : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ01 (1 : ℂ)
  have h1 :
      ⟪g, convMultiplierBilinCLM unitStripConvKernel measurable_unitStripConvKernel 1 zero_le_one
        lintegral_trilinear_unitStripConvKernel_le f g⟫_ℂ = 1 := by
    rw [inner_convMultiplierBilinCLM,
      ← integral_prod _ (integrable_convMultiplier_prod unitStripConvKernel
        measurable_unitStripConvKernel 1 lintegral_trilinear_unitStripConvKernel_le f g g)]
    have hf_ae := ae_sub_prod (μ := (volume : Measure ℝ))
      (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Icc) (hμs := hμf)
        (c := (1 : ℂ)))
    have hg_ae := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Icc) (hμs := hμ01)
      (c := (1 : ℂ))
    have hcongr :
        (fun p : ℝ × ℝ ↦ starRingEnd ℂ (g p.1) *
          (unitStripConvKernel p * f (p.1 - p.2) * g p.2)) =ᵐ[volume.prod volume]
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hf_ae,
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).ae hg_ae,
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).ae hg_ae] with p hpf hpg2 hpg1
      rw [hpg1, hpg2, hpf]
      by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hp]
        have hsub : p.1 - p.2 ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
        simp [unitStripConvKernel, Set.indicator_of_mem, hp.1, hp.2, hsub]
      · rw [Set.indicator_of_notMem hp]
        by_cases hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1
        · have hp2 : p.2 ∉ Set.Icc (0 : ℝ) 1 := fun h2 ↦ hp ⟨hp1, h2⟩
          simp [Set.indicator_of_notMem hp2]
        · simp [Set.indicator_of_notMem hp1]
    rw [integral_congr_ae hcongr,
      integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
      setIntegral_const, Complex.real_smul, mul_one, Measure.real_def, Measure.prod_prod]
    simp [Real.volume_Icc]
  refine ⟨f, g, g, h1, fun hzero ↦ ?_⟩
  rw [hzero, inner_zero_right] at h1
  exact zero_ne_one h1

end Examples

end Lp

/-- Counterexample on $(\mathbb{R}, \mathrm{volume})$: the constant kernel $k \equiv 1$ has
infinite $L^2$ slices and admits no finite constant $M \in \mathbb{R}$ satisfying the trilinear
convolution-multiplier bound. -/
theorem not_exists_trilinear_bound_const_one :
    (∀ z : ℝ, ∫⁻ w : ℝ, ‖(fun _ : ℝ × ℝ ↦ (1 : ℂ)) (z, w)‖ₑ ^ 2 ∂volume = ⊤) ∧
      ¬ ∃ M : ℝ, ∀ f g h : ℝ → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
        ∫⁻ z, ∫⁻ w, ‖(1 : ℂ)‖ₑ * f (z - w) * g w * h z ∂volume ∂volume ≤
          ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ x, g x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ x, h x ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  rintro ⟨M, hM⟩
  let S : ℝ := 2 * max M 0 + 1
  have hS_pos : 0 < S := by positivity
  let R : ℝ := S ^ 2
  let f : ℝ → ℝ≥0∞ := (Set.Icc (-R) R).indicator 1
  let g : ℝ → ℝ≥0∞ := (Set.Icc 0 R).indicator 1
  have hIcc : ∀ a b : ℝ,
      ∫⁻ x, ((Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) x) ^ 2 ∂volume = ENNReal.ofReal (b - a) := by
    intro a b
    have hsq : (fun x ↦ ((Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) x) ^ 2) =
        (Set.Icc a b).indicator 1 := by
      ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
    rw [hsq, lintegral_indicator measurableSet_Icc]
    simp [Real.volume_Icc]
  have hle := hM f g g
    (measurable_const.indicator measurableSet_Icc)
    (measurable_const.indicator measurableSet_Icc)
    (measurable_const.indicator measurableSet_Icc)
  have hLHS : ENNReal.ofReal (S ^ 4) ≤
      ∫⁻ z, ∫⁻ w, ‖(1 : ℂ)‖ₑ * f (z - w) * g w * g z ∂volume ∂volume := by
    have hinner : ∀ z, (Set.Icc 0 R).indicator (fun _ ↦ ENNReal.ofReal R) z ≤
        ∫⁻ w, ‖(1 : ℂ)‖ₑ * f (z - w) * g w * g z ∂volume := fun z ↦ by
      by_cases hz : z ∈ Set.Icc 0 R
      · rw [Set.indicator_of_mem hz]
        have hvol : ENNReal.ofReal R = ∫⁻ w, (Set.Icc 0 R).indicator (1 : ℝ → ℝ≥0∞) w ∂volume := by
          rw [lintegral_indicator measurableSet_Icc]; simp [Real.volume_Icc]
        rw [hvol]
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ Set.Icc 0 R
        · have hsub : z - w ∈ Set.Icc (-R) R :=
            ⟨by linarith [hz.1, hw.2], by linarith [hz.2, hw.1]⟩
          simp [f, g, Set.indicator_of_mem, hz, hw, hsub]
        · simp [Set.indicator_of_notMem hw]
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    refine (lintegral_mono hinner).trans_eq' ?_
    rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg S)]
    congr 1; dsimp only [R]; ring
  have hf_int : (∫⁻ x, f x ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * S) := by
    rw [hIcc (-R) R, sub_neg_eq_add]
    have h2R : R + R ≤ (2 * S) ^ 2 := by dsimp only [R]; nlinarith
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2R) (by positivity)).trans_eq
      (by rw [ENNReal.ofReal_pow (by positivity), ennreal_sq_rpow_half])
  have hg_int : (∫⁻ x, g x ^ 2 ∂volume) ^ (1 / 2 : ℝ) = ENNReal.ofReal S := by
    rw [hIcc 0 R, sub_zero, show R = S ^ 2 from rfl, ENNReal.ofReal_pow hS_pos.le,
      ennreal_sq_rpow_half]
  have hRHS :
      ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
          (∫⁻ x, g x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
          (∫⁻ x, g x ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * max M 0 * S ^ 3) := by
    rw [hg_int]
    have hM_le : ENNReal.ofReal M ≤ ENNReal.ofReal (max M 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left M 0)
    calc
      ENNReal.ofReal M * (∫⁻ x, f x ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal S * ENNReal.ofReal S
          ≤ ENNReal.ofReal (max M 0) * ENNReal.ofReal (2 * S) *
              ENNReal.ofReal S * ENNReal.ofReal S := by gcongr
      _ = ENNReal.ofReal (2 * max M 0 * S ^ 3) := by
            rw [← ENNReal.ofReal_mul (le_max_right M 0), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  have hreal : S ^ 4 ≤ 2 * max M 0 * S ^ 3 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hLHS.trans (hle.trans hRHS))
  have hlt : 2 * max M 0 < S := by dsimp only [S]; linarith
  have hS3 : 0 < S ^ 3 := by positivity
  exact not_lt_of_ge hreal (by nlinarith)

end MeasureTheory
