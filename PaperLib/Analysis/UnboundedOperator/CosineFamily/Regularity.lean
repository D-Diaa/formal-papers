/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Duhamel
public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Goldstein
public import PaperLib.Analysis.UnboundedOperator.StrongResolvent

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Strong Resolvent Convergence of Cosine/Sine Families and Infinite-Dimensional Witnesses

This module completes `PaperLib.Analysis.UnboundedOperator.CosineFamily` (re-exporting
`CosineFamily.Duhamel` and `CosineFamily.Goldstein`) with:

1. **Strong resolvent convergence of Laplace-transformed waves and propagators**:
   * `LinearPMap.tendsto_integral_exp_neg_sqrt_mul_sinPropagator_of_tendsto_resolvent`:
     under a uniform upper bound `μ < λ` (`0 < λ`), strong resolvent convergence at any nonreal
     `z` implies `∫₀^∞ e^{-√λ t} Sin_{T i}(t) g dt → ∫₀^∞ e^{-√λ t} Sin_{T₀}(t) g dt`.
   * `LinearPMap.tendsto_cosPropagator_of_tendsto_resolvent` and
     `LinearPMap.tendsto_sinPropagator_of_tendsto_resolvent`: strong convergence of `Cos_{T i}(t) g`
     and `Sin_{T i}(t) g` at every fixed `t ∈ ℝ`.
2. **Infinite-dimensional witnesses on `ℓ²(ℕ, ℂ)` under standard Lean axioms**:
   * `LinearPMap.neg_natShiftDiag_witness`: the unbounded negative diagonal operator `-natShiftDiag`
     is self-adjoint, bounded above by `-1` (hence nonpositive), has `spectralUpperBound = -1`,
     acts on standard basis vectors via `cos(t √(n + 1))` and `t sinc(t √(n + 1))`, and places
     basis vectors in the Goldstein form domain.
   * `LinearPMap.sharpness_counterexample_no_uniform_upperBound`: sharpness witness
     `A_n = (1 - (n + 2)⁻¹) P_{e_n} → 0` showing that Laplace-wave convergence at `λ = 1` fails
     when the uniform upper bound `μ < 1` is dropped, even though `λ > λ_{A_n}` for every `n`.

## Main declarations

* `LinearPMap.tendsto_integral_exp_neg_sqrt_mul_sinPropagator_of_tendsto_resolvent`,
  `LinearPMap.tendsto_cosPropagator_of_tendsto_resolvent`,
  `LinearPMap.tendsto_sinPropagator_of_tendsto_resolvent`.
* `LinearPMap.neg_natShiftDiag_witness`,
  `LinearPMap.sharpness_counterexample_no_uniform_upperBound`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Interval

namespace LinearPMap

section StrongResolventConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_resolvent_ofReal_of_uniform_upperBound {α : Type*} {l : Filter α}
    {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {μ : ℝ} (hμ : ∀ᶠ i in l, (T i).HasUpperBound μ) (hμ₀ : T₀.HasUpperBound μ)
    {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z x) l (𝓝 (T₀.resolvent z x)))
    {lam : ℝ} (hlam : μ < lam) (g : H) :
    Tendsto (fun i ↦ (T i).resolvent (lam : ℂ) g) l (𝓝 (T₀.resolvent (lam : ℂ) g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set w : H := (1 + (z - (lam : ℂ)) • T₀.resolvent (lam : ℂ)) g
  set K : ℝ := 1 + ‖z - (lam : ℂ)‖ * (lam - μ)⁻¹
  have hlim : Tendsto (fun i ↦ K * ‖(T i).resolvent z w - T₀.resolvent z w‖) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp (hres w)).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hμ] with i hi_μ
  have hfac := congrArg (fun M : H →L[ℂ] H ↦ M g)
    (resolvent_sub_resolvent_factor (hi_μ.ofReal_mem_resolventSet (hT i) hlam)
      ((hT i).mem_resolventSet_of_im_ne_zero hz)
      (hμ₀.ofReal_mem_resolventSet hT₀ hlam)
      (hT₀.mem_resolventSet_of_im_ne_zero hz))
  have hfac_w : (T i).resolvent (lam : ℂ) g - T₀.resolvent (lam : ℂ) g =
      (1 + (z - (lam : ℂ)) • (T i).resolvent (lam : ℂ))
        ((T i).resolvent z w - T₀.resolvent z w) := by
    have hw_eq : w = (1 + (z - (lam : ℂ)) • T₀.resolvent (lam : ℂ)) g := rfl
    rw [hw_eq, ← _root_.sub_apply, ← _root_.sub_apply, ← mul_apply_eq_comp]
    exact hfac
  calc ‖(T i).resolvent (lam : ℂ) g - T₀.resolvent (lam : ℂ) g‖
      = ‖(1 + (z - (lam : ℂ)) • (T i).resolvent (lam : ℂ))
          ((T i).resolvent z w - T₀.resolvent z w)‖ := congrArg norm hfac_w
    _ ≤ ‖(1 : H →L[ℂ] H) + (z - (lam : ℂ)) • (T i).resolvent (lam : ℂ)‖ *
          ‖(T i).resolvent z w - T₀.resolvent z w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * ‖(T i).resolvent z w - T₀.resolvent z w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖(1 : H →L[ℂ] H) + (z - (lam : ℂ)) • (T i).resolvent (lam : ℂ)‖
            ≤ ‖(1 : H →L[ℂ] H)‖ + ‖(z - (lam : ℂ)) • (T i).resolvent (lam : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ 1 + ‖z - (lam : ℂ)‖ * (lam - μ)⁻¹ := by
              rw [norm_smul]
              exact add_le_add ContinuousLinearMap.norm_id_le
                (mul_le_mul_of_nonneg_left (hi_μ.norm_resolvent_ofReal_le (hT i) hlam)
                  (norm_nonneg _))

/-- **Strong resolvent convergence of Laplace-transformed waves**: if self-adjoint operators `T i`
and `T₀` share a uniform upper bound `μ < λ` (`0 < λ`) and `(T i).resolvent z x → T₀.resolvent z x`
at some nonreal `z`, then `∫₀^∞ e^{-√λ t} • Sin_{T i}(t) g → ∫₀^∞ e^{-√λ t} • Sin_{T₀}(t) g`. -/
theorem tendsto_integral_exp_neg_sqrt_mul_sinPropagator_of_tendsto_resolvent
    {α : Type*} {l : Filter α} {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {μ : ℝ} (hμ : ∀ i, (T i).HasUpperBound μ) (hμ₀ : T₀.HasUpperBound μ)
    {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z x) l (𝓝 (T₀.resolvent z x)))
    {lam : ℝ} (hlam : max μ 0 < lam) (g : H) :
    Tendsto (fun i ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
        sinPropagator (T i) (hT i) (hμ i) t g) l
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) •
        sinPropagator T₀ hT₀ hμ₀ t g)) := by
  simp_rw [fun i ↦ integral_exp_neg_sqrt_mul_sinPropagator (hμ i) hlam g,
    integral_exp_neg_sqrt_mul_sinPropagator hμ₀ hlam g]
  exact tendsto_resolvent_ofReal_of_uniform_upperBound hT hT₀ (Eventually.of_forall hμ) hμ₀ hz
    hres ((le_max_left μ 0).trans_lt hlam) g

private def clampedCosSymbol (μ t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.compStarAlgHom' (fun r : ℝ ↦ min r μ)
    (continuous_id.min continuous_const).measurable (cosSymbol μ t)

private def clampedSinSymbol (μ t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.compStarAlgHom' (fun r : ℝ ↦ min r μ)
    (continuous_id.min continuous_const).measurable (sinSymbol μ t)

private lemma continuous_clampedCosSymbol (μ t : ℝ) : Continuous ⇑(clampedCosSymbol μ t) := by
  have hfun : ⇑(clampedCosSymbol μ t) = fun r : ℝ ↦
      ((if min r μ ≤ 0 then Real.cos (t * Real.sqrt (-min r μ))
        else Real.cosh (t * Real.sqrt (min r μ)) : ℝ) : ℂ) := by
    ext r
    simp only [clampedCosSymbol, BoundedBorelFunction.compStarAlgHom'_apply]
    rcases le_or_gt (min r μ) 0 with hr0 | hr0
    · rw [cosSymbol_apply_nonpos hr0 (min_le_right r μ)]; simp [hr0]
    · rw [cosSymbol_apply_pos_le hr0 (min_le_right r μ)]; simp [not_le.mpr hr0]
  rw [hfun]
  refine Complex.continuous_ofReal.comp
    (Continuous.if_le ?_ ?_ (continuous_id.min continuous_const) continuous_const fun a ha ↦ ?_)
  · exact Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.min continuous_const).neg.sqrt)
  · exact Real.continuous_cosh.comp
      (continuous_const.mul (continuous_id.min continuous_const).sqrt)
  · simp [ha]

private lemma continuous_clampedSinSymbol (μ t : ℝ) : Continuous ⇑(clampedSinSymbol μ t) := by
  have hfun : ⇑(clampedSinSymbol μ t) = fun r : ℝ ↦
      ((if min r μ ≤ 0 then t * Real.sinc (t * Real.sqrt (-min r μ))
        else t * dslope Real.sinh 0 (t * Real.sqrt (min r μ)) : ℝ) : ℂ) := by
    ext r
    simp only [clampedSinSymbol, BoundedBorelFunction.compStarAlgHom'_apply]
    rcases le_or_gt (min r μ) 0 with hr0 | hr0
    · rw [sinSymbol_apply_nonpos hr0 (min_le_right r μ)]; simp [hr0]
    · rw [sinSymbol_apply_pos_le hr0 (min_le_right r μ)]; simp only [not_le.mpr hr0, ↓reduceIte]
      congr 1
      have hsq : Real.sqrt (min r μ) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
      by_cases ht : t = 0
      · simp [ht]
      · rw [dslope_of_ne Real.sinh (mul_ne_zero ht hsq), slope_def_field, sub_zero,
          Real.sinh_zero, sub_zero]
        field_simp [ht, hsq]
  rw [hfun]
  have hf1 : Continuous (fun r : ℝ ↦ t * Real.sinc (t * Real.sqrt (-min r μ))) :=
    continuous_const.mul (Real.continuous_sinc.comp
      (continuous_const.mul (continuous_id.min continuous_const).neg.sqrt))
  have hdslope_cont : Continuous (dslope Real.sinh 0) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact continuousAt_dslope_same.mpr Real.differentiable_sinh.differentiableAt
      · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_sinh.continuousAt
  have hf2 : Continuous (fun r : ℝ ↦ t * dslope Real.sinh 0 (t * Real.sqrt (min r μ))) :=
    continuous_const.mul (hdslope_cont.comp
      (continuous_const.mul (continuous_id.min continuous_const).sqrt))
  refine Complex.continuous_ofReal.comp
    (Continuous.if_le hf1 hf2 (continuous_id.min continuous_const) continuous_const fun a ha ↦ ?_)
  simp [ha, dslope_same, Real.deriv_sinh]

/-- **Strong convergence of `Cos_{T i}(t) g`** under a uniform upper bound `μ` and strong
resolvent convergence at any nonreal `z`. -/
theorem tendsto_cosPropagator_of_tendsto_resolvent
    {α : Type*} {l : Filter α} {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {μ : ℝ} (hμ : ∀ i, (T i).HasUpperBound μ) (hμ₀ : T₀.HasUpperBound μ)
    {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z x) l (𝓝 (T₀.resolvent z x)))
    (t : ℝ) (g : H) :
    Tendsto (fun i ↦ cosPropagator (T i) (hT i) (hμ i) t g) l
      (𝓝 (cosPropagator T₀ hT₀ hμ₀ t g)) := by
  have hres_negI : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)) := fun x ↦
    tendsto_resolvent_of_tendsto_resolvent_at (Eventually.of_forall hT) hT₀
      (Eventually.of_forall fun i ↦ (hT i).mem_resolventSet_of_im_ne_zero hz)
      (hT₀.mem_resolventSet_of_im_ne_zero hz) hres (by simp : (-Complex.I).im ≠ 0) x
  have heq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hAμ : A.HasUpperBound μ) :
      cosPropagator A hA hAμ t g =
        (A.realSpectralPVM hA).integral (clampedCosSymbol μ t) g := by
    rw [cosPropagator_def]
    congr 1; refine (A.realSpectralPVM hA).integral_congr_ae ?_
    filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hAμ] with r hr
    simp [clampedCosSymbol, min_eq_left hr]
  simp_rw [heq]
  exact tendsto_integral_realSpectralPVM_of_tendsto_resolvent hT hT₀ hres_negI
    (clampedCosSymbol μ t) (continuous_clampedCosSymbol μ t) g

/-- **Strong convergence of `Sin_{T i}(t) g`** under a uniform upper bound `μ` and strong
resolvent convergence at any nonreal `z`. -/
theorem tendsto_sinPropagator_of_tendsto_resolvent
    {α : Type*} {l : Filter α} {T : α → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hT₀ : IsSelfAdjoint T₀)
    {μ : ℝ} (hμ : ∀ i, (T i).HasUpperBound μ) (hμ₀ : T₀.HasUpperBound μ)
    {z : ℂ} (hz : z.im ≠ 0)
    (hres : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent z x) l (𝓝 (T₀.resolvent z x)))
    (t : ℝ) (g : H) :
    Tendsto (fun i ↦ sinPropagator (T i) (hT i) (hμ i) t g) l
      (𝓝 (sinPropagator T₀ hT₀ hμ₀ t g)) := by
  have hres_negI : ∀ x : H, Tendsto (fun i ↦ (T i).resolvent (-Complex.I) x) l
      (𝓝 (T₀.resolvent (-Complex.I) x)) := fun x ↦
    tendsto_resolvent_of_tendsto_resolvent_at (Eventually.of_forall hT) hT₀
      (Eventually.of_forall fun i ↦ (hT i).mem_resolventSet_of_im_ne_zero hz)
      (hT₀.mem_resolventSet_of_im_ne_zero hz) hres (by simp : (-Complex.I).im ≠ 0) x
  have heq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hAμ : A.HasUpperBound μ) :
      sinPropagator A hA hAμ t g =
        (A.realSpectralPVM hA).integral (clampedSinSymbol μ t) g := by
    rw [sinPropagator_def]
    congr 1; refine (A.realSpectralPVM hA).integral_congr_ae ?_
    filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hAμ] with r hr
    simp [clampedSinSymbol, min_eq_left hr]
  simp_rw [heq]
  exact tendsto_integral_realSpectralPVM_of_tendsto_resolvent hT hT₀ hres_negI
    (clampedSinSymbol μ t) (continuous_clampedSinSymbol μ t) g

end StrongResolventConvergence

/-! ### 2. Infinite-Dimensional Operator and Uniform-Bound Sharpness Witnesses -/

section Witnesses

private lemma integral_realSpectralPVM_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {r₀ : ℝ} {v : A.domain} (hv : A v = (r₀ : ℂ) • (v : H)) (f : BoundedBorelFunction ℝ) :
    (A.realSpectralPVM hA).integral f (v : H) = f r₀ • (v : H) := by
  let P := A.realSpectralPVM hA
  have hint2 := (mem_domain_iff_integrable_sq_realSpectralPVM hA (v : H)).mp v.2
  have hint1 : Integrable (fun r : ℝ ↦ r) (P.diag (v : H)) :=
    ((integrable_const (1 : ℝ)).add hint2).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
  have hsq : ∫ r : ℝ, (r - r₀) ^ 2 ∂(P.diag (v : H)) = 0 := by
    have h2 : ∫ r : ℝ, r ^ 2 ∂(P.diag (v : H)) = r₀ ^ 2 * ‖(v : H)‖ ^ 2 := by
      rw [← norm_sq_apply_eq_integral_realSpectralPVM hA v, hv, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : ∫ r : ℝ, r ∂(P.diag (v : H)) = r₀ * ‖(v : H)‖ ^ 2 := by
      have h := congrArg Complex.re (inner_self_apply_eq_integral_realSpectralPVM hA v)
      rw [hv, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← RCLike.re_to_complex, inner_self_eq_norm_sq, integral_complex_ofReal,
        Complex.ofReal_re] at h
      exact h.symm
    have h0 : ∫ _ : ℝ, r₀ ^ 2 ∂(P.diag (v : H)) = r₀ ^ 2 * ‖(v : H)‖ ^ 2 := by
      rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
    have h_int_lin : Integrable (fun r : ℝ ↦ (2 * r₀) * r) (P.diag (v : H)) :=
      hint1.const_mul (2 * r₀)
    have h_int_sub : Integrable (fun r : ℝ ↦ r ^ 2 - (2 * r₀) * r) (P.diag (v : H)) :=
      hint2.sub h_int_lin
    have heq : (fun r : ℝ ↦ (r - r₀) ^ 2) = fun r : ℝ ↦ (r ^ 2 - (2 * r₀) * r) + r₀ ^ 2 := by
      ext r; ring
    rw [heq, integral_add h_int_sub (integrable_const (r₀ ^ 2)),
      integral_sub hint2 h_int_lin, integral_const_mul, h2, h1, h0]
    ring
  have hint_sq : Integrable (fun r : ℝ ↦ (r - r₀) ^ 2) (P.diag (v : H)) :=
    ((hint2.sub (hint1.const_mul (2 * r₀))).add (integrable_const (r₀ ^ 2))).congr
      (Eventually.of_forall fun r ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hae : ∀ᵐ r ∂(P.diag (v : H)), r = r₀ := by
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq
    filter_upwards [hz] with r hr; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
  have hnorm : ‖P.integral f (v : H) - f r₀ • (v : H)‖ ^ 2 = 0 := by
    rw [show P.integral f (v : H) - f r₀ • (v : H) = P.integral (f - f r₀ • 1) (v : H) by
      rw [_root_.map_sub, _root_.map_smul, map_one]; rfl, P.norm_sq_integral_apply]
    have h0_ae : (fun r : ℝ ↦ ‖(f - f r₀ • 1) r‖ ^ 2) =ᵐ[P.diag (v : H)] fun _ ↦ (0 : ℝ) :=
      hae.mono fun r hr ↦ by simp [BoundedBorelFunction.sub_apply, hr]
    rw [integral_congr_ae h0_ae, integral_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- **Infinite-dimensional unbounded negative operator witness**: on `ℓ²(ℕ, ℂ)`, the operator
`A = -natShiftDiag` is unbounded and self-adjoint, has upper bound `-1` (so it is nonpositive),
has `spectralUpperBound A = -1`, acts on the basis vectors `e_n` via
`Cos_A(t) e_n = cos(t √(n + 1)) • e_n` and `Sin_A(t) e_n = (t * sinc(t √(n + 1))) • e_n`, and
places every `e_n` in the form domain of `-A + 1`. -/
theorem neg_natShiftDiag_witness :
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hA : IsSelfAdjoint A) (hμ : A.HasUpperBound (-1)),
      A.IsNonpositive ∧ A.spectralUpperBound = -1 ∧ (∃ x, x ∉ A.domain) ∧
      (∀ (n : ℕ) (t : ℝ),
        cosPropagator A hA hμ t (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) =
          (Real.cos (t * Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℂ) •
            lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∧
        sinPropagator A hA hμ t (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) =
          ((t * Real.sinc (t * Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
            lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) ∧
      (∀ (hB : IsSelfAdjoint ((-A).addBounded ((1 : ℂ) • 1)))
        (hB_nn : ((-A).addBounded ((1 : ℂ) • 1)).IsNonnegative) (n : ℕ),
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈
          (((-A).addBounded ((1 : ℂ) • 1)).rpow hB hB_nn (1 / 2)).domain) := by
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := -natShiftDiag
  have hA : IsSelfAdjoint A := isSelfAdjoint_neg isSelfAdjoint_natShiftDiag
  have hlb1 : natShiftDiag.HasLowerBound 1 := by
    rw [hasLowerBound_def]; intro x
    have h_tsum : RCLike.re ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), natShiftDiag x⟫_ℂ =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2 := by
      rw [lp.inner_eq_tsum, RCLike.re_to_complex, ← Complex.reCLM_apply,
        ContinuousLinearMap.map_tsum Complex.reCLM
          (lp.summable_inner (x : lp (fun _ : ℕ ↦ ℂ) 2) (natShiftDiag x))]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.reCLM_apply, natShiftDiag_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h_norm : ‖(x : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 =
        ∑' n : ℕ, ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (x : lp (fun _ : ℕ ↦ ℂ) 2)
      simpa using h
    have hs1 : Summable (fun n : ℕ ↦ ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2) := by
      simpa using (lp.memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2)).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hs2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2) := by
      have hx_dom : (x : lp (fun _ : ℕ ↦ ℂ) 2) ∈ natShiftDiag.domain := x.2
      have hx_mem : Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n) 2 :=
        (mem_natShiftDiagDomain_iff _).mp (natShiftDiag_domain ▸ hx_dom)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx_mem
      refine (hs1.add hx_mem).of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        fun n ↦ ?_
      have hmul : ‖((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ (2 : ℝ≥0∞).toReal =
          ((n + 1 : ℕ) : ℝ) ^ 2 * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2 := by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow, Complex.norm_natCast]
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      rw [hmul]; nlinarith [sq_nonneg ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖]
    rw [one_mul, h_tsum, h_norm]
    refine hs1.tsum_le_tsum (fun n ↦ ?_) hs2
    have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact le_mul_of_one_le_left (sq_nonneg _) h1n
  have hμ : A.HasUpperBound (-1) := (hasUpperBound_iff_neg_hasLowerBound A (-1)).mpr (by
    simpa [A, neg_neg] using hlb1)
  have heig (n : ℕ) : ∃ hn : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈ A.domain,
      A ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, hn⟩ =
        ((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
    refine ⟨single_mem_natShiftDiag_domain n, ?_⟩
    change -natShiftDiag
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_natShiftDiag_domain n⟩ = _
    rw [natShiftDiag_single n, Complex.ofReal_neg, Complex.ofReal_natCast, neg_smul]
  have hspec_m1 : ((-1 : ℝ) : ℂ) ∈ A.spectrum := by
    rw [A.mem_spectrum_iff]
    intro hres
    obtain ⟨h0, heq0⟩ := heig 0
    have hz := eq_zero_of_apply_eq_smul hres ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1, h0⟩
      (by simpa using heq0)
    have hnorm1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have h0' : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) = 0 := congrArg Subtype.val hz
    rw [h0', norm_zero] at hnorm1; exact zero_ne_one hnorm1
  have hsub_eq : A.spectralUpperBound = -1 := by
    have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
        have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
          rw [lp.norm_single (by norm_num), norm_one]
        rw [h, norm_zero] at h1; exact zero_ne_one h1⟩⟩
    exact le_antisymm (hμ.spectralUpperBound_le hA) (hA.le_spectralUpperBound hμ hspec_m1)
  obtain ⟨x_unb, hx_unb⟩ := not_mem_natShiftDiag_domain_witness
  refine ⟨A, hA, hμ, hμ.isNonpositive (by norm_num), hsub_eq, ⟨x_unb, hx_unb⟩,
    fun n t ↦ ?_, fun hB hB_nn n ↦ ?_⟩
  · obtain ⟨hn, heqn⟩ := heig n
    have hle : -((n + 1 : ℕ) : ℝ) ≤ -1 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    have hle0 : -((n + 1 : ℕ) : ℝ) ≤ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [cosPropagator_def, integral_realSpectralPVM_eigenvector hA heqn (cosSymbol (-1) t),
        cosSymbol_apply_nonpos hle0 hle, neg_neg]
    · rw [sinPropagator_def, integral_realSpectralPVM_eigenvector hA heqn (sinSymbol (-1) t),
        sinSymbol_apply_nonpos hle0 hle, neg_neg]
  · refine rpow_domain_le_of_le hB hB_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num) ?_
    rw [rpow_one, addBounded_domain]; exact (heig n).1

private noncomputable def rankOneProjCLM (n : ℕ) (c : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (ContinuousLinearMap.toSpanSingleton ℂ
    ((c : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1)).comp
    (innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1))

private lemma rankOneProjCLM_apply (n : ℕ) (c : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rankOneProjCLM n c x = ((c : ℂ) * x n) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
  dsimp only [rankOneProjCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, smul_smul,
    mul_comm (x n) (c : ℂ)]

private lemma isSelfAdjoint_rankOneProjCLM (n : ℕ) (c : ℝ) :
    _root_.IsSelfAdjoint (rankOneProjCLM n c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.eq_of_diagonal
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneProjCLM_apply, inner_smul_left,
    inner_smul_right, lp.inner_single_left, lp.inner_single_right]
  simp only [RCLike.inner_apply, map_one, one_mul, mul_one, map_mul, Complex.conj_ofReal]
  ring

/-- **Remark-WD sharpness counterexample**: on `H = ℓ²(ℕ, ℂ)`, the operators
`A_n = (1 - (n + 2)⁻¹) P_{e_n}` and `A₀ = 0` are self-adjoint with
`A_n.resolvent z x → A₀.resolvent z x` strongly at every `z` with `z.im ≠ 0`, and
`λ = 1 > spectralUpperBound A_n` for every `n`, yet there is no uniform upper bound `μ < 1`, and
for `g n = ((n + 1 : ℕ) : ℂ)⁻¹ ∈ ℓ²(ℕ, ℂ)` the Laplace-transformed sine wave difference has norm
`1` for every `n`, failing to converge. -/
theorem sharpness_counterexample_no_uniform_upperBound :
    ∃ (T : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (T₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hT : ∀ n, IsSelfAdjoint (T n)) (hT₀ : IsSelfAdjoint T₀)
      (μ_n : ℕ → ℝ) (hμ_n : ∀ n, (T n).HasUpperBound (μ_n n)) (hμ₀ : T₀.HasUpperBound 0)
      (g : lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ n, μ_n n < 1) ∧ (∀ n, (T n).spectralUpperBound < 1) ∧
      (∀ (z : ℂ), z.im ≠ 0 → ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
        Tendsto (fun n ↦ (T n).resolvent z x) atTop (𝓝 (T₀.resolvent z x))) ∧
      (∀ n, ‖(∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
          sinPropagator (T n) (hT n) (hμ_n n) t g) -
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
          sinPropagator T₀ hT₀ hμ₀ t g)‖ = 1) ∧
      ¬ Tendsto (fun n ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
          sinPropagator (T n) (hT n) (hμ_n n) t g)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
          sinPropagator T₀ hT₀ hμ₀ t g)) := by
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  let c_seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hc_pos (n : ℕ) : 0 < c_seq n := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
    dsimp only [c_seq]; linarith
  have hc_lt (n : ℕ) : c_seq n < 1 := by
    have hpos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [c_seq]; linarith
  let T : ℕ → H₂ →ₗ.[ℂ] H₂ := fun n ↦ ((rankOneProjCLM n (c_seq n)) : H₂ →ₗ[ℂ] H₂).toPMap ⊤
  let T₀ : H₂ →ₗ.[ℂ] H₂ := 0
  have hT (n : ℕ) : IsSelfAdjoint (T n) :=
    isSelfAdjoint_toPMap_top (isSelfAdjoint_rankOneProjCLM n (c_seq n))
  have hT₀ : IsSelfAdjoint T₀ := isSelfAdjoint_toPMap_top (_root_.IsSelfAdjoint.zero (H₂ →L[ℂ] H₂))
  have hnt : Nontrivial H₂ :=
    ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
      have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
        rw [lp.norm_single (by norm_num), norm_one]
      rw [h, norm_zero] at h1; exact zero_ne_one h1⟩⟩
  have hμ_n (n : ℕ) : (T n).HasUpperBound (c_seq n) := by
    rw [hasUpperBound_def]; intro x
    have hval : T n x = rankOneProjCLM n (c_seq n) (x : H₂) := rfl
    rw [hval, rankOneProjCLM_apply, inner_smul_right, lp.inner_single_right,
      RCLike.inner_apply, one_mul, mul_assoc ((c_seq n : ℂ)) ((x : H₂) n),
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
    have hcoord : ‖(x : H₂) n‖ ^ 2 ≤ ‖(x : H₂)‖ ^ 2 := by
      have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x : H₂) n
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_left hcoord (hc_pos n).le
  have hμ₀ : T₀.HasUpperBound 0 := by
    rw [hasUpperBound_def]; intro x
    have hval : T₀ x = 0 := rfl
    rw [hval, inner_zero_right, _root_.map_zero, zero_mul]
  have h_spec_ub (n : ℕ) : (T n).spectralUpperBound < 1 :=
    ((hμ_n n).spectralUpperBound_le (hT n)).trans_lt (hc_lt n)
  have hres_eq (n : ℕ) (z : ℂ) (hz_res : z ∈ (T n).resolventSet) (hz0 : z ≠ 0) (x : H₂) :
      (T n).resolvent z x = z⁻¹ • x + (((z - c_seq n)⁻¹ - z⁻¹) * x n) •
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
    let e : H₂ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
    let y : H₂ := z⁻¹ • x + (((z - c_seq n)⁻¹ - z⁻¹) * x n) • e
    have hy_mem : y ∈ (T n).domain := Submodule.mem_top
    have hTy : T n ⟨y, hy_mem⟩ = rankOneProjCLM n (c_seq n) y := rfl
    have hsub_ne : z - (c_seq n : ℂ) ≠ 0 := by
      intro h0
      have heig : T n ⟨e, Submodule.mem_top⟩ = z • e := by
        have hTe : T n ⟨e, Submodule.mem_top⟩ = rankOneProjCLM n (c_seq n) e := rfl
        rw [hTe, rankOneProjCLM_apply]
        have hen : e n = 1 := by simp [e, lp.single_apply]
        rw [hen, mul_one, sub_eq_zero.mp h0]
      have hzero := eq_zero_of_apply_eq_smul hz_res ⟨e, Submodule.mem_top⟩ heig
      have hnorm1 : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
      have he0 : e = 0 := congrArg Subtype.val hzero
      rw [he0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
    have hyn : y n = (z - c_seq n)⁻¹ * x n := by
      dsimp only [y]
      rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hen : e n = 1 := by simp [e, lp.single_apply]
      rw [hen, mul_one]
      field_simp [hz0, hsub_ne]; ring
    have hsol : z • y - T n ⟨y, hy_mem⟩ = x := by
      rw [hTy, rankOneProjCLM_apply, hyn]
      dsimp only [y]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hz0, one_smul, smul_smul, add_sub_assoc]
      have hsub_s : (z * (((z - (c_seq n : ℂ))⁻¹ - z⁻¹) * x n)) • e -
          ((c_seq n : ℂ) * ((z - (c_seq n : ℂ))⁻¹ * x n)) •
            lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 = 0 := by
        dsimp only [e]
        rw [← sub_smul, show z * (((z - (c_seq n : ℂ))⁻¹ - z⁻¹) * x n) -
            (c_seq n : ℂ) * ((z - (c_seq n : ℂ))⁻¹ * x n) = 0 by
              field_simp [hz0, hsub_ne]; ring,
          zero_smul]
      rw [hsub_s, add_zero]
    calc (T n).resolvent z x = (T n).resolvent z (z • y - T n ⟨y, hy_mem⟩) := by rw [hsol]
      _ = y := (T n).resolvent_smul_sub_apply hz_res ⟨y, hy_mem⟩
  have hres0 (z : ℂ) (hz0 : z ≠ 0) (hz_res : z ∈ T₀.resolventSet) (x : H₂) :
      T₀.resolvent z x = z⁻¹ • x := by
    have hsol : z • (z⁻¹ • x) - T₀ ⟨z⁻¹ • x, Submodule.mem_top⟩ = x := by
      have h0 : T₀ ⟨z⁻¹ • x, Submodule.mem_top⟩ = 0 := rfl
      rw [h0, sub_zero, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    calc T₀.resolvent z x = T₀.resolvent z (z • (z⁻¹ • x) - T₀ ⟨z⁻¹ • x, Submodule.mem_top⟩) := by
          rw [hsol]
      _ = z⁻¹ • x := T₀.resolvent_smul_sub_apply hz_res ⟨z⁻¹ • x, Submodule.mem_top⟩
  have h_inv_sq_mem : Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hsum : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) :=
      (hsum0.comp_injective Nat.succ_injective).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_succ]
    refine hsum.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, norm_inv, Complex.norm_natCast, Real.rpow_two, inv_pow]
    push_cast; rfl
  let g : H₂ := ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹, h_inv_sq_mem⟩
  have hnorm_diff (n : ℕ) :
      ‖(∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
          sinPropagator (T n) (hT n) (hμ_n n) t g) -
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
          sinPropagator T₀ hT₀ hμ₀ t g)‖ = 1 := by
    have hL1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
        sinPropagator (T n) (hT n) (hμ_n n) t g = (T n).resolvent (1 : ℂ) g :=
      integral_exp_neg_sqrt_mul_sinPropagator (hμ_n n) (by simp [hc_lt n]) g
    have hL0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt 1 * t) •
        sinPropagator T₀ hT₀ hμ₀ t g = T₀.resolvent (1 : ℂ) g :=
      integral_exp_neg_sqrt_mul_sinPropagator hμ₀ (by norm_num) g
    rw [hL1, hL0, hres_eq n 1 ((hμ_n n).ofReal_mem_resolventSet (hT n) (hc_lt n)) one_ne_zero g,
      hres0 1 one_ne_zero (hμ₀.ofReal_mem_resolventSet hT₀ zero_lt_one) g,
      add_sub_cancel_left]
    have hcoef : ((1 - (c_seq n : ℂ))⁻¹ - 1⁻¹) * g n = 1 := by
      have hg_n : g n = ((n + 1 : ℕ) : ℂ)⁻¹ := rfl
      have hc_diff : (1 : ℂ) - (c_seq n : ℂ) = ((n + 2 : ℝ) : ℂ)⁻¹ := by
        dsimp only [c_seq]; push_cast; ring
      rw [hg_n, hc_diff, inv_inv, inv_one]
      have hcast : ((n + 2 : ℝ) : ℂ) - 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    rw [hcoef, one_smul, lp.norm_single (by norm_num), norm_one]
  refine ⟨T, T₀, hT, hT₀, c_seq, hμ_n, hμ₀, g, hc_lt, h_spec_ub, ?_, hnorm_diff, ?_⟩
  · intro z hz x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
    have h_bd (n : ℕ) : ‖(T n).resolvent z x - T₀.resolvent z x‖ ≤
        (2 * |z.im|⁻¹) * ‖x n‖ := by
      rw [hres_eq n z ((hT n).mem_resolventSet_of_im_ne_zero hz) hz0 x,
        hres0 z hz0 (hT₀.mem_resolventSet_of_im_ne_zero hz) x,
        add_sub_cancel_left, norm_smul, norm_mul, lp.norm_single (by norm_num), norm_one, mul_one]
      have h1 : ‖(z - (c_seq n : ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
        rw [norm_inv]
        refine inv_anti₀ (abs_pos.mpr hz) ?_
        have him : (z - (c_seq n : ℂ)).im = z.im := by simp
        rw [← him]; exact Complex.abs_im_le_norm _
      have h2 : ‖z⁻¹‖ ≤ |z.im|⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hz) (Complex.abs_im_le_norm z)
      have htri : ‖(z - (c_seq n : ℂ))⁻¹ - z⁻¹‖ ≤ 2 * |z.im|⁻¹ :=
        (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hx_lim : Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
      have hsq := hsum_x.tendsto_atTop_zero
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h_bd
      (by simpa using hx_lim.const_mul (2 * |z.im|⁻¹))
  · intro hlim
    have hlim' := tendsto_iff_norm_sub_tendsto_zero.mp hlim
    simp_rw [hnorm_diff] at hlim'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim')

end Witnesses

end LinearPMap

end
