module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution
public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Dirichlet Sine Hilbert Basis, Fourier Embedding, and Spectral Heat Semigroup

One-dimensional Dirichlet sine Hilbert basis of $L^2([0, 1]; \mathbb{R})$, the continuous-to-
$\ell^2$ sine Fourier embedding and liminf partial-sum supremum bound, elementary Gaussian
heat-kernel trace and pointwise $r^{-1/2}$ bounds, and the $r$-component Hilbert basis, spectral
embedding, and spectral semigroup identification on $L^2([0, 1]; \mathbb{R}^r)$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `dirichletSineL2`, `dirichletSineHilbertBasis1D`, `sineFourierMode`, `sineFourierMap`,
  `rdIndexEquiv`, `rdSineLiftedBasis`, `rdSineEigenvalue`, `rdSineBasis`
  (all in `PaperLib.ProbabilityTheory`).

## Main results

- `orthonormal_dirichletSineL2`, `dirichletSineHilbertBasis1D_apply`, `sineFourierMap_apply`,
  `sineFourierMap_sineFourierMode`, `norm_sineFourierMap_sq_eq`, `norm_sineFourierMap_apply_le`,
  `injective_sineFourierMap`, `isSpectralEmbedding_sineFourier`,
  `ofReal_norm_le_liminf_sinePartialSum`, `summable_exp_neg_two_dirichletEigenvalue`,
  `two_mul_tsum_exp_neg_two_dirichletEigenvalue_le`, `dirichletHeatKernel_le_rpow`,
  `rdSineBasis_apply`, `inner_rdEmbedL2_rdSineBasis`, `hasSpectralSummabilityGap_rdSineEigenvalue`,
  `isSpectralEmbedding_rdSine`, `rdEmbedL2_rdHeatSemigroupMap_eq`.

## References

- S. Cerrai, *Stochastic Reaction–Diffusion Systems in Infinite Dimensions*, Probab. Theory Relat.
  Fields, 2003, https://doi.org/10.1007/s00440-002-0230-6.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, https://doi.org/10.1017/cbo9781107295513.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
  https://doi.org/10.1090/gsm/019.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp
open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. 1D Dirichlet Sine Hilbert Basis of `Lp ℝ 2 (volume.restrict (Icc 0 1))` -/

section Basis1D

private noncomputable def proj01 (ξ : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ξ

private lemma continuous_proj01 : Continuous proj01 := continuous_projIcc (h := zero_le_one)

private noncomputable def dirichletSineFun (k : ℕ) (ξ : ℝ) : ℝ := dirichletSineMode k (proj01 ξ)

private lemma continuous_dirichletSineFun (k : ℕ) : Continuous (dirichletSineFun k) :=
  (continuous_dirichletSineMode k).comp continuous_proj01

private lemma memLp_dirichletSineFun (k : ℕ) :
    MemLp (dirichletSineFun k) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (continuous_dirichletSineFun k).aestronglyMeasurable (Real.sqrt 2)
    (ae_of_all _ fun ξ ↦ by
      simp only [dirichletSineFun, Real.norm_eq_abs]; exact abs_dirichletSineMode_le k _)

/-- The `k`-th 1D Dirichlet sine eigenfunction in `Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))`. -/
noncomputable def dirichletSineL2 (k : ℕ) : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_dirichletSineFun k).toLp (dirichletSineFun k)

/-- Almost-everywhere evaluation formula for `dirichletSineL2 k` on `[0, 1]`. -/
theorem dirichletSineL2_ae_eq (k : ℕ) :
    (dirichletSineL2 k : ℝ → ℝ) =ᶠ[ae (volume.restrict (Icc (0 : ℝ) 1))]
      fun ξ ↦ dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) :=
  (memLp_dirichletSineFun k).coeFn_toLp

/-- Orthonormality of `(dirichletSineL2 k)_{k ∈ ℕ}` in
`Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))`. -/
theorem orthonormal_dirichletSineL2 : Orthonormal ℝ dirichletSineL2 := by
  rw [orthonormal_iff_ite]; intro j k; rw [L2.inner_def, integral_congr_ae (show (fun ξ ↦
      ⟪(dirichletSineL2 j : ℝ → ℝ) ξ, (dirichletSineL2 k : ℝ → ℝ) ξ⟫_ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun ξ ↦ dirichletSineFun j ξ * dirichletSineFun k ξ by
    filter_upwards [dirichletSineL2_ae_eq j, dirichletSineL2_ae_eq k] with ξ hj hk
    rw [hj, hk, RCLike.inner_apply, conj_trivial, mul_comm]; rfl),
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  exact integral_dirichletSineMode_mul j k

private lemma cos_pi_mul_dirichletSineMode_zero (ξ : unitInterval) :
    Real.cos (Real.pi * (ξ : ℝ)) * dirichletSineMode 0 ξ = (1 / 2) * dirichletSineMode 1 ξ := by
  simp only [dirichletSineMode_apply, Nat.cast_zero, Nat.cast_one, zero_add, one_mul]
  rw [show (1 + 1) * Real.pi * (ξ : ℝ) = 2 * (Real.pi * (ξ : ℝ)) by ring, Real.sin_two_mul]; ring

private lemma cos_pi_mul_dirichletSineMode_succ (k : ℕ) (ξ : unitInterval) :
    Real.cos (Real.pi * (ξ : ℝ)) * dirichletSineMode (k + 1) ξ =
      (1 / 2) * (dirichletSineMode (k + 2) ξ + dirichletSineMode k ξ) := by
  simp only [dirichletSineMode_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (((k : ℝ) + 2 + 1) * Real.pi * (ξ : ℝ)) =
        (((k : ℝ) + 1 + 1) * Real.pi * (ξ : ℝ)) + (Real.pi * (ξ : ℝ)) by ring,
      show (((k : ℝ) + 1) * Real.pi * (ξ : ℝ)) =
        (((k : ℝ) + 1 + 1) * Real.pi * (ξ : ℝ)) - (Real.pi * (ξ : ℝ)) by ring,
      Real.sin_add, Real.sin_sub]; ring

private lemma integrable_comp_proj01_mul_lp (f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    {φ : unitInterval → ℝ} (hφc : Continuous φ) :
    Integrable (fun ξ ↦ φ (proj01 ξ) * (f : ℝ → ℝ) ξ) (volume.restrict (Icc (0 : ℝ) 1)) := by
  let g : C(unitInterval, ℝ) := ⟨φ, hφc⟩
  exact ((Lp.memLp f).integrable one_le_two).bdd_mul
    (g.continuous.comp continuous_proj01).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ g.norm_coe_le_norm (proj01 ξ))

private lemma integral_cos_pow_mul_dirichletSineFun_eq_zero
    {f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hf : ∀ k : ℕ, ⟪dirichletSineL2 k, f⟫_ℝ = 0) :
    ∀ n k : ℕ, ∫ ξ in Icc (0 : ℝ) 1,
      (Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ n * dirichletSineFun k ξ * (f : ℝ → ℝ) ξ = 0 := by
  intro n; induction n with
  | zero =>
    intro k; have hk := hf k; rw [L2.inner_def] at hk
    rw [integral_congr_ae (show (fun ξ ↦ (Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ 0 *
        dirichletSineFun k ξ * (f : ℝ → ℝ) ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun ξ ↦ ⟪(dirichletSineL2 k : ℝ → ℝ) ξ, (f : ℝ → ℝ) ξ⟫_ℝ by
      filter_upwards [dirichletSineL2_ae_eq k] with ξ hξ
      simp only [pow_zero, one_mul, hξ, dirichletSineFun, proj01, RCLike.inner_apply, conj_trivial]
      ring), hk]
  | succ n ih =>
    intro k; cases k with
    | zero =>
      rw [show (fun ξ ↦ (Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ (n + 1) * dirichletSineFun 0 ξ *
            (f : ℝ → ℝ) ξ) = fun ξ ↦ (1 / 2 : ℝ) * ((Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ n *
              dirichletSineFun 1 ξ * (f : ℝ → ℝ) ξ) by
          ext ξ; simp only [dirichletSineFun, pow_succ]
          have h := cos_pi_mul_dirichletSineMode_zero (proj01 ξ); linear_combination
            Real.cos (Real.pi * (proj01 ξ : ℝ)) ^ n * (f : ℝ → ℝ) ξ * h,
        integral_const_mul, ih 1, mul_zero]
    | succ k =>
      have hint (m : ℕ) : Integrable (fun ξ ↦ (Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ n *
          dirichletSineFun m ξ * (f : ℝ → ℝ) ξ) (volume.restrict (Icc (0 : ℝ) 1)) :=
        integrable_comp_proj01_mul_lp f
          (((Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).pow n).mul
            (continuous_dirichletSineMode m))
      rw [show (fun ξ ↦ (Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ (n + 1) *
            dirichletSineFun (k + 1) ξ * (f : ℝ → ℝ) ξ) = fun ξ ↦ (1 / 2 : ℝ) *
            ((Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ n * dirichletSineFun (k + 2) ξ *
              (f : ℝ → ℝ) ξ +
             (Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ n * dirichletSineFun k ξ * (f : ℝ → ℝ) ξ) by
          ext ξ; simp only [dirichletSineFun, pow_succ]
          have h := cos_pi_mul_dirichletSineMode_succ k (proj01 ξ); linear_combination
            Real.cos (Real.pi * (proj01 ξ : ℝ)) ^ n * (f : ℝ → ℝ) ξ * h,
        integral_const_mul, integral_add (hint (k + 2)) (hint k), ih (k + 2), ih k]; ring

private lemma integral_poly_cos_mul_dirichletSineFun_eq_zero
    {f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hf : ∀ k : ℕ, ⟪dirichletSineL2 k, f⟫_ℝ = 0) (p : Polynomial ℝ) :
    ∫ ξ in Icc (0 : ℝ) 1,
      p.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hint (r : Polynomial ℝ) : Integrable (fun ξ ↦
        r.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      integrable_comp_proj01_mul_lp f ((r.continuous.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_subtype_val))).mul (continuous_dirichletSineMode 0))
    rw [show (fun ξ ↦ (p + q).eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ *
          (f : ℝ → ℝ) ξ) = fun ξ ↦
          p.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ +
          q.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ by
        ext ξ; simp only [Polynomial.eval_add]; ring,
      integral_add (hint p) (hint q), hp, hq, add_zero]
  | monomial n a =>
    rw [show (fun ξ ↦ (Polynomial.monomial n a).eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) *
          dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ) = fun ξ ↦ a *
          ((Real.cos (Real.pi * (proj01 ξ : ℝ))) ^ n * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ) by
        ext ξ; simp only [Polynomial.eval_monomial]; ring,
      integral_const_mul, integral_cos_pow_mul_dirichletSineFun_eq_zero hf n 0, mul_zero]

private lemma integral_continuous_mul_dirichletSineFun_eq_zero
    {f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hf : ∀ k : ℕ, ⟪dirichletSineL2 k, f⟫_ℝ = 0) (g : C(unitInterval, ℝ)) :
    ∫ ξ in Icc (0 : ℝ) 1, g (proj01 ξ) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ = 0 := by
  let h : C(Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun y ↦ g ⟨Real.arccos (y : ℝ) / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩,
      g.continuous.comp (Continuous.subtype_mk
        ((Real.continuous_arccos.comp continuous_subtype_val).div_const Real.pi) _)⟩
  have hcomp (ξ : unitInterval) :
      h ⟨Real.cos (Real.pi * (ξ : ℝ)), Real.neg_one_le_cos _, Real.cos_le_one _⟩ = g ξ := by
    change g ⟨Real.arccos (Real.cos (Real.pi * (ξ : ℝ))) / Real.pi, _⟩ = g ξ
    congr 1; apply Subtype.ext; dsimp only
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le ξ.2.1) (by nlinarith [ξ.2.2, Real.pi_pos])]
    exact mul_div_cancel_left₀ (ξ : ℝ) Real.pi_ne_zero
  set I : ℝ := ∫ ξ in Icc (0 : ℝ) 1, g (proj01 ξ) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ
  have hle : ∀ ε > 0, |I| ≤ ε * Real.sqrt 2 * ∫ ξ in Icc (0 : ℝ) 1, |(f : ℝ → ℝ) ξ| := by
    intro ε hε; obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 h ε hε
    have h0 : (∫ ξ in Icc (0 : ℝ) 1, (g (proj01 ξ) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ -
        p.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ)) =
        I - ∫ ξ in Icc (0 : ℝ) 1,
          p.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ :=
      integral_sub
        (integrable_comp_proj01_mul_lp f (g.continuous.mul (continuous_dirichletSineMode 0)))
        (integrable_comp_proj01_mul_lp f ((p.continuous.comp (Real.continuous_cos.comp
          (continuous_const.mul continuous_subtype_val))).mul (continuous_dirichletSineMode 0)))
    rw [integral_poly_cos_mul_dirichletSineFun_eq_zero hf p, sub_zero] at h0
    rw [show I = ∫ ξ in Icc (0 : ℝ) 1, (g (proj01 ξ) - p.eval (Real.cos (Real.pi * (proj01 ξ : ℝ))))
      * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ from h0.symm.trans (congrArg _ (by ext ξ; ring))]
    calc _ ≤ ∫ ξ in Icc (0 : ℝ) 1, |(g (proj01 ξ) - p.eval (Real.cos (Real.pi * (proj01 ξ : ℝ)))) *
              dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ| := abs_integral_le_integral_abs
      _ ≤ ∫ ξ in Icc (0 : ℝ) 1, (ε * Real.sqrt 2) * |(f : ℝ → ℝ) ξ| := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (((Lp.memLp f).integrable one_le_two).abs.const_mul _) (ae_of_all _ fun ξ ↦ ?_)
          dsimp only; rw [abs_mul, abs_mul]
          let y : Icc (-1 : ℝ) 1 :=
            ⟨Real.cos (Real.pi * (proj01 ξ : ℝ)), Real.neg_one_le_cos _, Real.cos_le_one _⟩
          have hpy : |g (proj01 ξ) - p.eval (y : ℝ)| ≤ ε := by
            rw [← hcomp (proj01 ξ), abs_sub_comm]
            simpa [Real.norm_eq_abs] using le_of_lt ((ContinuousMap.norm_lt_iff _ hε).mp hp y)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hpy (abs_dirichletSineMode_le 0 _) (abs_nonneg _) hε.le) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  by_contra hne; have hpos : 0 < |I| := abs_pos.mpr hne
  set C : ℝ := Real.sqrt 2 * ∫ ξ in Icc (0 : ℝ) 1, |(f : ℝ → ℝ) ξ|
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg 2) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hε := hle (|I| / (2 * (C + 1))) (by positivity)
  have hbound : |I| / (2 * (C + 1)) * C < |I| :=
    calc _ < |I| / (2 * (C + 1)) * (C + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = |I| / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
      _ < |I| := half_lt_self hpos
  linarith [show |I| / (2 * (C + 1)) * Real.sqrt 2 * ∫ ξ in Icc (0 : ℝ) 1, |(f : ℝ → ℝ) ξ| =
    |I| / (2 * (C + 1)) * C by simp only [C]; ring]

private lemma orthogonal_span_dirichletSineL2_eq_bot :
    (Submodule.span ℝ (Set.range dirichletSineL2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hfk (k : ℕ) : ⟪dirichletSineL2 k, f⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨k, rfl⟩)
  have hf₀_mem : MemLp (fun ξ ↦ dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ) 2
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Lp.memLp f).of_le_mul (c := Real.sqrt 2)
      ((continuous_dirichletSineFun 0).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_dirichletSineMode_le 0 _) (abs_nonneg _))
  set f₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := hf₀_mem.toLp _
  have hf₀_zero : f₀ = 0 := by
    by_contra hne; have hnorm_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hne
    obtain ⟨g, _, hgnorm, hgc, hglp⟩ :=
      MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (Lp.memLp f₀) (ENNReal.ofReal_pos.mpr (half_pos hnorm_pos)).ne'
    let gL2 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := hglp.toLp g
    have hdist : ‖f₀ - gL2‖ ≤ ‖f₀‖ / 2 := by
      rw [Lp.norm_def (f₀ - gL2), eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub f₀ gL2, hglp.coeFn_toLp] with ξ hsub hg
        rw [hsub, Pi.sub_apply, hg])]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgnorm).trans_eq
        (ENNReal.toReal_ofReal (half_pos hnorm_pos).le)
    have hinner_zero : ⟪gL2, f₀⟫_ℝ = 0 := by
      rw [L2.inner_def]
      let gU : C(unitInterval, ℝ) := ⟨fun ξ ↦ g (ξ : ℝ), hgc.comp continuous_subtype_val⟩
      rw [integral_congr_ae (show (fun ξ ↦ ⟪(gL2 : ℝ → ℝ) ξ, (f₀ : ℝ → ℝ) ξ⟫_ℝ) =ᵐ[
          volume.restrict (Icc (0 : ℝ) 1)]
          fun ξ ↦ gU (proj01 ξ) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ by
        filter_upwards [hglp.coeFn_toLp, hf₀_mem.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with ξ hg hf₀ hξ
        rw [hg, hf₀, RCLike.inner_apply, conj_trivial]
        have hproj : (proj01 ξ : ℝ) = ξ := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hξ)
        change dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ * g ξ =
          g (proj01 ξ : ℝ) * dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ
        rw [hproj]; ring)]
      exact integral_continuous_mul_dirichletSineFun_eq_zero hfk gU
    have hsq : ‖f₀‖ ^ 2 ≤ (‖f₀‖ / 2) * ‖f₀‖ :=
      calc ‖f₀‖ ^ 2 = ⟪f₀ - gL2, f₀⟫_ℝ := by
            rw [inner_sub_left, hinner_zero, sub_zero, real_inner_self_eq_norm_sq]
        _ ≤ ‖f₀ - gL2‖ * ‖f₀‖ := real_inner_le_norm (f₀ - gL2) f₀
        _ ≤ (‖f₀‖ / 2) * ‖f₀‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg f₀)
    nlinarith
  rw [Lp.ext_iff]
  have hzero_ae : ∀ᵐ ξ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ = 0 := by
    filter_upwards [hf₀_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))]
      with ξ h1 h0
    have h1' : (f₀ : ℝ → ℝ) ξ = dirichletSineFun 0 ξ * (f : ℝ → ℝ) ξ := h1
    rw [← h1', hf₀_zero, h0, Pi.zero_apply]
  have hzero_Ioo : ∀ᵐ ξ ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) ξ = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hzero_ae,
      ae_restrict_mem measurableSet_Ioo] with ξ hprod hξ
    have hproj : (proj01 ξ : ℝ) = ξ :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hξ))
    have hsin_pos : 0 < dirichletSineFun 0 ξ := by
      simp only [dirichletSineFun, dirichletSineMode_apply, Nat.cast_zero, zero_add, one_mul, hproj]
      exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hξ.1) (by nlinarith [hξ.2, Real.pi_pos]))
    exact (mul_eq_zero.mp hprod).resolve_left hsin_pos.ne'
  filter_upwards [hzero_Ioo.filter_mono
      (le_of_eq (congrArg ae (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm)),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))] with ξ hf0 h0
  rw [hf0, h0, Pi.zero_apply]

/-- 1D Dirichlet sine Hilbert basis of `Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))`. -/
noncomputable def dirichletSineHilbertBasis1D :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineL2
    orthogonal_span_dirichletSineL2_eq_bot

/-- Evaluation of `dirichletSineHilbertBasis1D` at mode `k : ℕ`. -/
@[simp]
theorem dirichletSineHilbertBasis1D_apply (k : ℕ) :
    dirichletSineHilbertBasis1D k = dirichletSineL2 k := by simp [dirichletSineHilbertBasis1D]

end Basis1D

/-! ### 2. Continuous-to-`ℓ²` Sine Fourier Embedding and Liminf Partial-Sum Bound -/

section SineFourierEmbedding

/-- The `k`-th 1D Dirichlet sine eigenfunction as a continuous function on `unitInterval`. -/
noncomputable def sineFourierMode (k : ℕ) : C(unitInterval, ℝ) :=
  ⟨dirichletSineMode k, continuous_dirichletSineMode k⟩

private lemma memLp_continuousUnitInterval (u : C(unitInterval, ℝ)) :
    MemLp (fun ξ : ℝ ↦ u (proj01 ξ)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (u.continuous.comp continuous_proj01).aestronglyMeasurable ‖u‖
    (ae_of_all _ fun _ ↦ u.norm_coe_le_norm _)

private lemma norm_toLp_continuousUnitInterval_le (u : C(unitInterval, ℝ)) :
    ‖(memLp_continuousUnitInterval u).toLp (fun ξ : ℝ ↦ u (proj01 ξ))‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg u)
    ((eLpNorm_le_of_ae_bound (u.continuous.comp continuous_proj01).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ u.norm_coe_le_norm _)).trans_eq ?_)
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp

private noncomputable def unitEmbedL2 :
    C(unitInterval, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_continuousUnitInterval u).toLp (fun ξ : ℝ ↦ u (proj01 ξ))
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_continuousUnitInterval (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_continuousUnitInterval u).toLp _)
            ((memLp_continuousUnitInterval v).toLp _),
          (memLp_continuousUnitInterval u).coeFn_toLp,
          (memLp_continuousUnitInterval v).coeFn_toLp] with ξ huv hadd hu hv
        rw [huv, hadd, Pi.add_apply, hu, hv, ContinuousMap.add_apply]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_continuousUnitInterval (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_continuousUnitInterval u).toLp _),
          (memLp_continuousUnitInterval u).coeFn_toLp] with ξ hcu hsmul hu
        rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, hu, ContinuousMap.smul_apply] }
    1 (fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_toLp_continuousUnitInterval_le u)

private lemma unitEmbedL2_ae_eq (u : C(unitInterval, ℝ)) :
    (unitEmbedL2 u : ℝ → ℝ) =ᶠ[ae (volume.restrict (Icc (0 : ℝ) 1))] fun ξ ↦ u (proj01 ξ) :=
  (memLp_continuousUnitInterval u).coeFn_toLp

/-- Continuous linear sine Fourier embedding `C(unitInterval, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def sineFourierMap : C(unitInterval, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  dirichletSineHilbertBasis1D.repr.toLinearIsometry.toContinuousLinearMap.comp unitEmbedL2

/-- Coordinate evaluation formula for `sineFourierMap`. -/
theorem sineFourierMap_apply (u : C(unitInterval, ℝ)) (k : ℕ) :
    (sineFourierMap u : ℕ → ℝ) k =
      ∫ ξ in Ioo (0 : ℝ) 1,
        u (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  change dirichletSineHilbertBasis1D.repr (unitEmbedL2 u) k = _
  rw [dirichletSineHilbertBasis1D.repr_apply_apply, dirichletSineHilbertBasis1D_apply, L2.inner_def,
    integral_congr_ae (show (fun ξ ↦ ⟪(dirichletSineL2 k : ℝ → ℝ) ξ, (unitEmbedL2 u : ℝ → ℝ) ξ⟫_ℝ)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun ξ ↦ u (proj01 ξ) * dirichletSineMode k (proj01 ξ) by
        filter_upwards [dirichletSineL2_ae_eq k, unitEmbedL2_ae_eq u] with ξ hk hu
        rw [hk, hu, RCLike.inner_apply, conj_trivial]; rfl),
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]; rfl

/-- Action of `sineFourierMap` on `sineFourierMode k`: the `k`-th standard `ℓ²` unit vector. -/
theorem sineFourierMap_sineFourierMode (k : ℕ) :
    sineFourierMap (sineFourierMode k) = lp.single 2 k 1 := by
  have hEq : unitEmbedL2 (sineFourierMode k) = dirichletSineHilbertBasis1D k := by
    rw [dirichletSineHilbertBasis1D_apply, Lp.ext_iff]
    filter_upwards [unitEmbedL2_ae_eq (sineFourierMode k), dirichletSineL2_ae_eq k] with ξ h1 h2
    rw [h1, h2]; rfl
  exact (congrArg dirichletSineHilbertBasis1D.repr hEq).trans
    (dirichletSineHilbertBasis1D.repr_self k)

/-- Parseval identity for `sineFourierMap`: `‖sineFourierMap u‖ ^ 2 = ∫_{(0, 1)} u(ξ)^2 dξ`. -/
theorem norm_sineFourierMap_sq_eq (u : C(unitInterval, ℝ)) :
    ‖sineFourierMap u‖ ^ 2 =
      ∫ ξ in Ioo (0 : ℝ) 1, (u (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) ^ 2 := by
  rw [show ‖sineFourierMap u‖ = ‖unitEmbedL2 u‖ from
      dirichletSineHilbertBasis1D.repr.norm_map (unitEmbedL2 u),
    ← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae (show (fun ξ ↦
      ⟪(unitEmbedL2 u : ℝ → ℝ) ξ, (unitEmbedL2 u : ℝ → ℝ) ξ⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun ξ ↦ (u (proj01 ξ)) ^ 2 by
        filter_upwards [unitEmbedL2_ae_eq u] with ξ hu
        rw [hu, RCLike.inner_apply, conj_trivial, sq]),
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]; rfl

/-- Contractive norm bound `‖sineFourierMap u‖ ≤ ‖u‖`. -/
theorem norm_sineFourierMap_apply_le (u : C(unitInterval, ℝ)) : ‖sineFourierMap u‖ ≤ ‖u‖ := by
  rw [show ‖sineFourierMap u‖ = ‖unitEmbedL2 u‖ from
    dirichletSineHilbertBasis1D.repr.norm_map (unitEmbedL2 u)]
  exact norm_toLp_continuousUnitInterval_le u

/-- Injectivity of `sineFourierMap : C(unitInterval, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem injective_sineFourierMap : Function.Injective sineFourierMap := by
  intro u v huv
  have hcoe : (unitEmbedL2 u : ℝ → ℝ) = unitEmbedL2 v :=
    congrArg (fun z : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) ↦ (z : ℝ → ℝ))
      (dirichletSineHilbertBasis1D.repr.injective huv)
  have heq_open : Set.EqOn (fun ξ : ℝ ↦ u (proj01 ξ)) (fun ξ : ℝ ↦ v (proj01 ξ)) (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      ((unitEmbedL2_ae_eq u).symm.trans (hcoe ▸ unitEmbedL2_ae_eq v)))
      isOpen_Ioo (u.continuous.comp continuous_proj01).continuousOn
      (v.continuous.comp continuous_proj01).continuousOn
  have heq_closed :
      Set.EqOn (fun ξ : ℝ ↦ u (proj01 ξ)) (fun ξ : ℝ ↦ v (proj01 ξ)) (Icc (0 : ℝ) 1) := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact heq_open.closure (u.continuous.comp continuous_proj01)
      (v.continuous.comp continuous_proj01)
  ext ξ; simpa [proj01, Set.projIcc_of_mem zero_le_one ξ.2] using heq_closed ξ.2

/-- `sineFourierMap` realizes a spectral embedding of `C(unitInterval, ℝ)` into `ℓ²(ℕ, ℝ)`. -/
theorem isSpectralEmbedding_sineFourier :
    IsSpectralEmbedding
      (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
      dirichletEigenvalue (Real.pi ^ 2) (1 / 2)
      sineFourierMap sineFourierMode (Real.sqrt 2) := by
  rw [isSpectralEmbedding_iff]
  refine ⟨by rw [dirichletEigenvalue_def]; exact hasSpectralSummabilityGap_dirichletLaplacian,
    injective_sineFourierMap, Real.sqrt_pos.mpr zero_lt_two, fun k ↦ ?_, fun k ↦ ?_⟩
  · apply (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).repr.injective
    rw [HilbertBasis.repr_self, sineFourierMap_sineFourierMode]; rfl
  · exact (ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)).mpr (abs_dirichletSineMode_le k)

private lemma setIntegral_const_Icc_symm {ξ₀ δ c : ℝ} (hδ : 0 < δ) :
    ∫ _ in Icc (ξ₀ - δ) (ξ₀ + δ), c = (2 * δ) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]; ring

private lemma abs_inv_mul_setIntegral_le {ξ₀ δ c : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : ∀ᵐ ξ ∂(volume.restrict (Icc (ξ₀ - δ) (ξ₀ + δ))), |f ξ| ≤ c) :
    |(2 * δ)⁻¹ * ∫ ξ in Icc (ξ₀ - δ) (ξ₀ + δ), f ξ| ≤ c := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * δ))]
  have hint : |∫ ξ in Icc (ξ₀ - δ) (ξ₀ + δ), f ξ| ≤ (2 * δ) * c :=
    calc _ ≤ ∫ ξ in Icc (ξ₀ - δ) (ξ₀ + δ), |f ξ| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Icc (ξ₀ - δ) (ξ₀ + δ), c :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf
      _ = (2 * δ) * c := setIntegral_const_Icc_symm hδ
  calc _ ≤ (2 * δ)⁻¹ * ((2 * δ) * c) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = c := by field_simp [hδ.ne']

private lemma abs_eval_le_of_liminf_sinePartialSum (u : C(unitInterval, ℝ)) (B : ℕ → ℝ≥0∞)
    (hB : ∀ N : ℕ, ∀ ξ : unitInterval,
      ENNReal.ofReal |∑ k ∈ Finset.range N, (sineFourierMap u : ℕ → ℝ) k *
        dirichletSineMode k ξ| ≤ B N)
    (htop : Filter.liminf B Filter.atTop ≠ ⊤) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℝ) 1) :
    |u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩| ≤ (Filter.liminf B Filter.atTop).toReal := by
  set L : ℝ≥0∞ := Filter.liminf B Filter.atTop
  have hL_eq : ENNReal.ofReal L.toReal = L := ENNReal.ofReal_toReal htop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩ := u.continuous.continuousAt
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ : ℝ := min (δ₁ / 2) (min (ξ₀ / 2) ((1 - ξ₀) / 2))
  have hδ_pos : 0 < δ := by
    have := hξ₀.1; have : 0 < 1 - ξ₀ := sub_pos.mpr hξ₀.2; positivity
  have hδ_lt_δ₁ : δ < δ₁ := by linarith [min_le_left (δ₁ / 2) (min (ξ₀ / 2) ((1 - ξ₀) / 2))]
  let J : Set ℝ := Icc (ξ₀ - δ) (ξ₀ + δ)
  have hJ_sub : J ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1, ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ ξ₀ / 2)],
     by linarith [hx.2, ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ (1 - ξ₀) / 2)]⟩
  have h1J_mem : MemLp (J.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound ((continuous_const.aestronglyMeasurable).indicator measurableSet_Icc) 1
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ J <;> simp [hx])
  let indJ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := h1J_mem.toLp _
  let S : ℕ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := fun N ↦
    ∑ k ∈ Finset.range N,
      (dirichletSineHilbertBasis1D.repr (unitEmbedL2 u) k) • dirichletSineHilbertBasis1D k
  have hS_both : ∀ N : ℕ, IntegrableOn (fun ξ ↦ ∑ k ∈ Finset.range N,
      (sineFourierMap u : ℕ → ℝ) k * dirichletSineMode k (proj01 ξ)) J ∧
      ⟪indJ, S N⟫_ℝ = ∫ ξ in J, ∑ k ∈ Finset.range N,
        (sineFourierMap u : ℕ → ℝ) k * dirichletSineMode k (proj01 ξ) := by
    intro N; induction N with
    | zero => simp [S]
    | succ N ih =>
      have hlast : IntegrableOn
          (fun ξ ↦ (sineFourierMap u : ℕ → ℝ) N * dirichletSineMode N (proj01 ξ)) J :=
        (continuous_const.mul (continuous_dirichletSineFun N)).integrableOn_Icc
      have hterm : ⟪indJ, (dirichletSineHilbertBasis1D.repr (unitEmbedL2 u) N) •
          dirichletSineHilbertBasis1D N⟫_ℝ =
          ∫ ξ in J, (sineFourierMap u : ℕ → ℝ) N * dirichletSineMode N (proj01 ξ) := by
        rw [inner_smul_right, dirichletSineHilbertBasis1D_apply, L2.inner_def,
          integral_congr_ae (show (fun ξ ↦ ⟪(indJ : ℝ → ℝ) ξ, (dirichletSineL2 N : ℝ → ℝ) ξ⟫_ℝ)
            =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] J.indicator (fun ξ ↦ dirichletSineMode N (proj01 ξ))
            by filter_upwards [h1J_mem.coeFn_toLp, dirichletSineL2_ae_eq N] with ξ hind hk
               rw [hind, hk, RCLike.inner_apply, conj_trivial]; by_cases hξ : ξ ∈ J <;>
                 simp [hξ, proj01]),
          integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hJ_sub,
          integral_const_mul]; rfl
      refine ⟨by simp_rw [Finset.sum_range_succ]; exact ih.1.add hlast, ?_⟩
      rw [show S (N + 1) = S N + (dirichletSineHilbertBasis1D.repr (unitEmbedL2 u) N) •
            dirichletSineHilbertBasis1D N from Finset.sum_range_succ _ N,
        inner_add_right, ih.2, hterm, ← integral_add ih.1 hlast]
      congr 1; ext ξ; exact (Finset.sum_range_succ _ N).symm
  have hu_inner : ⟪indJ, unitEmbedL2 u⟫_ℝ = ∫ ξ in J, u (proj01 ξ) := by
    rw [L2.inner_def, integral_congr_ae (show (fun ξ ↦
        ⟪(indJ : ℝ → ℝ) ξ, (unitEmbedL2 u : ℝ → ℝ) ξ⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        J.indicator (fun ξ ↦ u (proj01 ξ)) by
      filter_upwards [h1J_mem.coeFn_toLp, unitEmbedL2_ae_eq u] with ξ hind hu
      rw [hind, hu, RCLike.inner_apply, conj_trivial]; by_cases hξ : ξ ∈ J <;> simp [hξ]),
      integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hJ_sub]
  have hA_tendsto : Tendsto (fun N ↦ ENNReal.ofReal |(2 * δ)⁻¹ * ⟪indJ, S N⟫_ℝ|) atTop
      (𝓝 (ENNReal.ofReal |(2 * δ)⁻¹ * ⟪indJ, unitEmbedL2 u⟫_ℝ|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_abs.comp (continuous_const.mul continuous_id)).tendsto _).comp
        (((continuous_const.inner continuous_id).tendsto _).comp
          (dirichletSineHilbertBasis1D.hasSum_repr (unitEmbedL2 u)).tendsto_sum_nat))
  have hAlim_le_M : |(2 * δ)⁻¹ * ∫ ξ in J, u (proj01 ξ)| ≤ L.toReal := by
    rw [← hu_inner, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hL_eq,
      ← hA_tendsto.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
    by_cases hBN : B N = ⊤
    · rw [hBN]; exact le_top
    rw [← ENNReal.ofReal_toReal hBN, (hS_both N).2]
    refine ENNReal.ofReal_le_ofReal (abs_inv_mul_setIntegral_le hδ_pos (ae_of_all _ fun ξ ↦ ?_))
    have hpt := hB N (proj01 ξ); rw [← ENNReal.ofReal_toReal hBN] at hpt
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hpt
  have havg_close : |(2 * δ)⁻¹ * (∫ ξ in J, u (proj01 ξ)) -
      u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩| ≤ ε := by
    have hint_u : IntegrableOn (fun ξ : ℝ ↦ u (proj01 ξ)) J :=
      (u.continuous.comp continuous_proj01).integrableOn_Icc
    rw [show (2 * δ)⁻¹ * (∫ ξ in J, u (proj01 ξ)) - u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩ =
        (2 * δ)⁻¹ * ∫ ξ in J, (u (proj01 ξ) - u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩) by
      rw [integral_sub hint_u (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        setIntegral_const_Icc_symm hδ_pos]; field_simp [hδ_pos.ne']]
    refine abs_inv_mul_setIntegral_le hδ_pos ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξJ
    rw [show proj01 ξ = ⟨ξ, hJ_sub hξJ⟩ from Set.projIcc_of_mem zero_le_one (hJ_sub hξJ)]
    have hd : dist (⟨ξ, hJ_sub hξJ⟩ : unitInterval) ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩ < δ₁ := by
      change |ξ - ξ₀| < δ₁; rw [abs_sub_lt_iff]; constructor <;> linarith [hξJ.1, hξJ.2, hδ_lt_δ₁]
    exact le_of_lt (by simpa [Real.dist_eq] using hclose hd)
  have hsub_tri : |u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩| ≤ |(2 * δ)⁻¹ * ∫ ξ in J, u (proj01 ξ)| +
      |(2 * δ)⁻¹ * (∫ ξ in J, u (proj01 ξ)) - u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩| :=
    (by rw [sub_sub_cancel] : |u ⟨ξ₀, Ioo_subset_Icc_self hξ₀⟩| = _).trans_le (abs_sub _ _)
  linarith

/-- Supremum norm bound for `u : C(unitInterval, ℝ)` from uniform pointwise `ℝ≥0∞` bounds on
its Dirichlet sine partial sums via `Filter.liminf`. -/
theorem ofReal_norm_le_liminf_sinePartialSum (u : C(unitInterval, ℝ)) (B : ℕ → ℝ≥0∞)
    (hB : ∀ N : ℕ, ∀ ξ : unitInterval,
      ENNReal.ofReal |∑ k ∈ Finset.range N, (sineFourierMap u : ℕ → ℝ) k *
        dirichletSineMode k ξ| ≤ B N) :
    ENNReal.ofReal ‖u‖ ≤ Filter.liminf B Filter.atTop := by
  by_cases htop : Filter.liminf B Filter.atTop = ⊤
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr fun ξ ↦ ?_)
  have hclosed : IsClosed {x : ℝ | |u (proj01 x)| ≤ (Filter.liminf B Filter.atTop).toReal} :=
    isClosed_le (continuous_abs.comp (u.continuous.comp continuous_proj01)) continuous_const
  have hmem := hclosed.closure_subset_iff.mpr (fun x hx ↦ by
    change |u (proj01 x)| ≤ _
    rw [show proj01 x = ⟨x, Ioo_subset_Icc_self hx⟩ from
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
    exact abs_eval_le_of_liminf_sinePartialSum u B hB htop hx)
    (by rw [closure_Ioo zero_ne_one]; exact ξ.2)
  simpa [proj01, Set.projIcc_of_mem zero_le_one ξ.2] using hmem

end SineFourierEmbedding

/-! ### 3. Elementary Gaussian Heat-Kernel Trace and Pointwise Bounds -/

section HeatKernelBounds

/-- Summability of `k ↦ exp (-2 * dirichletEigenvalue k * r)` for `r > 0`. -/
theorem summable_exp_neg_two_dirichletEigenvalue {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ ↦ Real.exp (-2 * dirichletEigenvalue k * r)) := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hq : Real.exp (-(2 * Real.pi ^ 2 * r)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq)
  rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; rw [dirichletEigenvalue_apply]
  have h1 := mul_le_mul_of_nonneg_right (by nlinarith : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2)
    (by positivity : 0 ≤ 2 * Real.pi ^ 2 * r)
  linarith

/-- Gaussian integral heat-trace upper bound:
`2 * ∑' k, exp (-2 * dirichletEigenvalue k * r) ≤ r ^ (-1 / 2)` for `r > 0`. -/
theorem two_mul_tsum_exp_neg_two_dirichletEigenvalue_le {r : ℝ} (hr : 0 < r) :
    2 * ∑' k : ℕ, Real.exp (-2 * dirichletEigenvalue k * r) ≤ r ^ (-1 / 2 : ℝ) := by
  let c : ℝ := 2 * Real.pi ^ 2 * r
  have hc : 0 < c := by positivity
  have hcont_exp : Continuous (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) := by fun_prop
  have hterm (k : ℕ) : Real.exp (-2 * dirichletEigenvalue k * r) ≤
      ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * x ^ 2) := by
    rw [show Real.exp (-2 * dirichletEigenvalue k * r) =
        ∫ _ in (k : ℝ)..((k : ℝ) + 1), Real.exp (-2 * dirichletEigenvalue k * r) by
      simp [intervalIntegral.integral_const]]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont_exp.intervalIntegrable _ _) fun x hx ↦ Real.exp_le_exp.mpr ?_
    rw [dirichletEigenvalue_apply,
      show -2 * (((k : ℝ) + 1) * Real.pi) ^ 2 * r = -c * ((k : ℝ) + 1) ^ 2 by simp only [c]; ring]
    nlinarith [pow_le_pow_left₀ (le_trans (Nat.cast_nonneg k) hx.1) hx.2 2]
  have htsum : ∑' k : ℕ, Real.exp (-2 * dirichletEigenvalue k * r) ≤
      Real.sqrt (Real.pi / c) / 2 :=
    (summable_exp_neg_two_dirichletEigenvalue hr).tsum_le_of_sum_range_le fun N ↦
      calc _ ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-c * x ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ∫ x in Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * x ^ 2) := by
            rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
            simpa using intervalIntegral.sum_integral_adjacent_intervals
              (f := fun x : ℝ ↦ Real.exp (-c * x ^ 2)) (a := fun k : ℕ ↦ (k : ℝ))
              (n := N) (fun k _ ↦ hcont_exp.intervalIntegrable _ _)
        _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) :=
            setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall fun _ hx ↦ hx.1)
        _ = Real.sqrt (Real.pi / c) / 2 := integral_gaussian_Ioi c
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  calc 2 * ∑' k : ℕ, Real.exp (-2 * dirichletEigenvalue k * r)
      ≤ Real.sqrt (1 / (2 * Real.pi * r)) := by
        rw [show Real.sqrt (1 / (2 * Real.pi * r)) = 2 * (Real.sqrt (Real.pi / c) / 2) by
          rw [mul_div_cancel₀ _ two_ne_zero]; congr 1; simp only [c]
          field_simp [Real.pi_ne_zero, hr.ne']]
        linarith
    _ ≤ Real.sqrt (1 / r) := Real.sqrt_le_sqrt (one_div_le_one_div_of_le hr (by nlinarith))
    _ = r ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, Real.sqrt_eq_rpow,
          ← Real.rpow_neg hr.le]; congr 1; norm_num

/-- Pointwise `r ^ (-1 / 2)` upper bound for the 1D Dirichlet heat kernel:
`dirichletHeatKernel r ξ η ≤ √2 * r ^ (-1 / 2)` for `r > 0`. -/
theorem dirichletHeatKernel_le_rpow {r : ℝ} (hr : 0 < r) (ξ η : unitInterval) :
    dirichletHeatKernel r ξ η ≤ Real.sqrt 2 * r ^ (-1 / 2 : ℝ) := by
  have hhalf : 0 < r / 2 := half_pos hr
  have hle : dirichletHeatKernel r ξ η ≤
      2 * ∑' k : ℕ, Real.exp (-2 * dirichletEigenvalue k * (r / 2)) := by
    rw [dirichletHeatKernel_def, ← tsum_mul_left]
    refine (summable_dirichletHeatKernel_series hr ξ η).tsum_le_tsum (fun k ↦ ?_)
      ((summable_exp_neg_two_dirichletEigenvalue hhalf).mul_left 2)
    have hprod : dirichletSineMode k ξ * dirichletSineMode k η ≤ 2 :=
      calc _ ≤ |dirichletSineMode k ξ| * |dirichletSineMode k η| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (abs_dirichletSineMode_le k ξ)
            (abs_dirichletSineMode_le k η) (abs_nonneg _) (Real.sqrt_nonneg 2)
        _ = 2 := Real.mul_self_sqrt zero_le_two
    rw [show -dirichletEigenvalue k * r = -2 * dirichletEigenvalue k * (r / 2) by ring,
      mul_assoc, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
  calc dirichletHeatKernel r ξ η ≤ (r / 2) ^ (-1 / 2 : ℝ) :=
        hle.trans (two_mul_tsum_exp_neg_two_dirichletEigenvalue_le hhalf)
    _ = Real.sqrt 2 * r ^ (-1 / 2 : ℝ) := by
        rw [show (r / 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (r / 2))⁻¹ by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hhalf.le]; congr 1; norm_num,
            show r ^ (-1 / 2 : ℝ) = (Real.sqrt r)⁻¹ by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]; congr 1; norm_num,
            Real.sqrt_div hr.le, inv_div, div_eq_mul_inv]

end HeatKernelBounds

/-! ### 4. `r`-Component `RDL2Space r` Hilbert Basis, Spectral Embedding, and Semigroup Identity -/

section ProductRDBasis

/-- Explicit bijection `Fin r × ℕ ≃ ℕ` encoding `(i, k) ↦ k * r + i`. -/
def rdIndexEquiv (r : ℕ) (hr : 0 < r) : Fin r × ℕ ≃ ℕ where
  toFun p := p.2 * r + p.1.val
  invFun n := (⟨n % r, Nat.mod_lt n hr⟩, n / r)
  left_inv := fun ⟨i, k⟩ ↦ Prod.ext (Fin.ext (by
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]))
    (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, add_zero])
  right_inv n := by simpa [Nat.mul_comm] using Nat.div_add_mod' n r

/-- Lifted continuous Dirichlet sine basis vector in `RDStateSpace r` at index `n : ℕ`. -/
noncomputable def rdSineLiftedBasis (r : ℕ) (hr : 0 < r) (n : ℕ) : RDStateSpace r :=
  let p := (rdIndexEquiv r hr).symm n
  WithLp.toLp 2 fun j : Fin r ↦ if j = p.1 then sineFourierMode p.2 else 0

/-- Eigenvalue `dirichletEigenvalue ((rdIndexEquiv r hr).symm n).2` of the `n`-th componentwise
Dirichlet sine mode. -/
noncomputable def rdSineEigenvalue (r : ℕ) (hr : 0 < r) (n : ℕ) : ℝ :=
  dirichletEigenvalue ((rdIndexEquiv r hr).symm n).2

private lemma norm_rdSineLiftedBasis_le (r : ℕ) (hr : 0 < r) (n : ℕ) :
    ‖rdSineLiftedBasis r hr n‖ ≤ Real.sqrt 2 := by
  let p := (rdIndexEquiv r hr).symm n
  have hsq : ‖rdSineLiftedBasis r hr n‖ ^ 2 = ‖sineFourierMode p.2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ j : Fin r, ‖if j = p.1 then sineFourierMode p.2 else 0‖ ^ 2 = _
    rw [Finset.sum_eq_single p.1 (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ p.1) h)]; simp
  have hnorm : ‖rdSineLiftedBasis r hr n‖ = ‖sineFourierMode p.2‖ := by
    nlinarith [norm_nonneg (rdSineLiftedBasis r hr n), norm_nonneg (sineFourierMode p.2)]
  rw [hnorm]
  exact (ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)).mpr (abs_dirichletSineMode_le p.2)

private lemma inner_rdEmbedL2_rdSineLiftedBasis_aux {r : ℕ} (hr : 0 < r)
    (f : RDL2Space r) (i : Fin r) (k : ℕ) :
    ⟪f, rdEmbedL2 r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k)))⟫_ℝ =
      ∫ ξ in Ioo (0 : ℝ) 1,
        ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i * dirichletSineMode k (proj01 ξ) := by
  rw [L2.inner_def, integral_congr_ae (show (fun ξ ↦
      ⟪(f : ℝ → EuclideanSpace ℝ (Fin r)) ξ,
        (rdEmbedL2 r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k))) :
          ℝ → EuclideanSpace ℝ (Fin r)) ξ⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun ξ ↦ ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i * dirichletSineMode k (proj01 ξ) by
    filter_upwards [rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k)))]
      with ξ hξ
    rw [hξ, PiLp.inner_apply]; simp only [rdSineLiftedBasis, Equiv.symm_apply_apply,
      WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [sineFourierMode, proj01, mul_comm]), setIntegral_congr_set Ioo_ae_eq_Icc.symm]

private lemma orthonormal_rdSineLiftedL2 (r : ℕ) (hr : 0 < r) :
    Orthonormal ℝ (fun n : ℕ ↦ rdEmbedL2 r (rdSineLiftedBasis r hr n)) := by
  rw [orthonormal_iff_ite]; intro m n
  obtain ⟨⟨i, j⟩, rfl⟩ := (rdIndexEquiv r hr).surjective m
  obtain ⟨⟨i', k⟩, rfl⟩ := (rdIndexEquiv r hr).surjective n
  rw [inner_rdEmbedL2_rdSineLiftedBasis_aux hr, integral_congr_ae (show (fun ξ ↦
      ((rdEmbedL2 r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, j))) :
        ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i' * dirichletSineMode k (proj01 ξ)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      fun ξ ↦ if i' = i then dirichletSineMode j (proj01 ξ) * dirichletSineMode k (proj01 ξ)
      else 0 by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, j))))] with ξ hξ
    rw [hξ]; simp only [rdSineLiftedBasis, Equiv.symm_apply_apply, WithLp.ofLp_toLp]
    by_cases hi : i' = i <;> simp [hi, sineFourierMode, proj01])]
  by_cases hi : i' = i
  · subst hi; simp only [↓reduceIte, proj01, integral_dirichletSineMode_mul j k]
    by_cases hjk : j = k <;> simp [hjk]
  · simp only [hi, ↓reduceIte, integral_zero]
    have hne : rdIndexEquiv r hr (i, j) ≠ rdIndexEquiv r hr (i', k) := fun h ↦
      hi (congrArg Prod.fst ((rdIndexEquiv r hr).injective h)).symm
    simp [hne]

private lemma orthogonal_span_rdSineLiftedL2_eq_bot (r : ℕ) (hr : 0 < r) :
    (Submodule.span ℝ (Set.range fun n : ℕ ↦ rdEmbedL2 r (rdSineLiftedBasis r hr n)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hcoord_zero (i : Fin r) : ∀ᵐ ξ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i = 0 := by
    have hmem : MemLp (fun ξ ↦ ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i) 2
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).comp_memLp f
    let fi : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := hmem.toLp _
    have hfi_zero : fi = 0 := by
      apply dirichletSineHilbertBasis1D.repr.injective; ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, dirichletSineHilbertBasis1D.repr_apply_apply,
        dirichletSineHilbertBasis1D_apply, L2.inner_def, integral_congr_ae (show (fun ξ ↦
          ⟪(dirichletSineL2 k : ℝ → ℝ) ξ, (fi : ℝ → ℝ) ξ⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun ξ ↦ ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i *
            dirichletSineMode k (proj01 ξ) by
        filter_upwards [dirichletSineL2_ae_eq k, hmem.coeFn_toLp] with ξ hk hfi
        rw [hk, hfi, RCLike.inner_apply, conj_trivial]; rfl),
        setIntegral_congr_set Ioo_ae_eq_Icc.symm, ← inner_rdEmbedL2_rdSineLiftedBasis_aux hr f i k,
        real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hf _
        (Submodule.subset_span ⟨rdIndexEquiv r hr (i, k), rfl⟩)
    filter_upwards [hmem.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))] with ξ h1 h0
    have h1' : (fi : ℝ → ℝ) ξ = ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i := h1
    rw [← h1', hfi_zero, h0, Pi.zero_apply]
  rw [Lp.ext_iff]
  filter_upwards [ae_all_iff.mpr hcoord_zero,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin r)) 2 (volume.restrict (Icc (0 : ℝ) 1))] with ξ hξ h0
  rw [h0, Pi.zero_apply]; ext i; exact hξ i

/-- `r`-component Dirichlet sine Hilbert basis of `RDL2Space r`. -/
noncomputable def rdSineBasis (r : ℕ) (hr : 0 < r) : HilbertBasis ℕ ℝ (RDL2Space r) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_rdSineLiftedL2 r hr)
    (orthogonal_span_rdSineLiftedL2_eq_bot r hr)

/-- Evaluation of `rdSineBasis r hr` at index `n : ℕ`. -/
@[simp]
theorem rdSineBasis_apply (r : ℕ) (hr : 0 < r) (n : ℕ) :
    rdSineBasis r hr n = rdEmbedL2 r (rdSineLiftedBasis r hr n) := by simp [rdSineBasis]

/-- Explicit integral formula for the inner product of `rdEmbedL2 r x` with
`rdSineBasis r hr (rdIndexEquiv r hr (i, k))`. -/
theorem inner_rdEmbedL2_rdSineBasis {r : ℕ} (hr : 0 < r) (x : RDStateSpace r)
    (i : Fin r) (k : ℕ) :
    ⟪rdEmbedL2 r x, rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ =
      ∫ ξ in Ioo (0 : ℝ) 1,
        x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  rw [rdSineBasis_apply, inner_rdEmbedL2_rdSineLiftedBasis_aux hr]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (rdEmbedL2_ae_eq r x)] with ξ hξ
  rw [hξ, WithLp.ofLp_toLp]; rfl

/-- The `r`-component Dirichlet sine eigenvalues satisfy `HasSpectralSummabilityGap` with
parameters `(π^2, 1/2)`. -/
theorem hasSpectralSummabilityGap_rdSineEigenvalue (r : ℕ) (hr : 0 < r) :
    HasSpectralSummabilityGap (rdSineEigenvalue r hr) (Real.pi ^ 2) (1 / 2) := by
  have h1d : HasSpectralSummabilityGap dirichletEigenvalue (Real.pi ^ 2) (1 / 2) := by
    rw [dirichletEigenvalue_def]; exact hasSpectralSummabilityGap_dirichletLaplacian
  rw [hasSpectralSummabilityGap_iff] at h1d ⊢
  refine ⟨h1d.1, h1d.2.1, h1d.2.2.1, fun n ↦ h1d.2.2.2.1 _, fun η hη ↦ ?_⟩
  rw [← (rdIndexEquiv r hr).summable_iff]
  simpa [Function.comp_def, rdSineEigenvalue] using
    (Summable.of_finite (f := fun _ : Fin r ↦ (1 : ℝ))).mul_of_nonneg (h1d.2.2.2.2 η hη)
      (fun _ ↦ zero_le_one) (fun _ ↦ Real.rpow_nonneg (dirichletEigenvalue_pos _).le _)

/-- `rdEmbedL2 r` realizes a spectral embedding of `RDStateSpace r` into `RDL2Space r`. -/
theorem isSpectralEmbedding_rdSine (r : ℕ) (hr : 0 < r) :
    IsSpectralEmbedding (rdSineBasis r hr) (rdSineEigenvalue r hr) (Real.pi ^ 2) (1 / 2)
      (rdEmbedL2 r) (rdSineLiftedBasis r hr) (Real.sqrt 2) :=
  isSpectralEmbedding_iff.mpr
    ⟨hasSpectralSummabilityGap_rdSineEigenvalue r hr, injective_rdEmbedL2,
      Real.sqrt_pos.mpr zero_lt_two, fun n ↦ (rdSineBasis_apply r hr n).symm,
      norm_rdSineLiftedBasis_le r hr⟩

/-- Spectral identification of the componentwise 1D Dirichlet heat semigroup
`rdHeatSemigroupMap`. -/
theorem rdEmbedL2_rdHeatSemigroupMap_eq {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (x : RDStateSpace r) :
    rdEmbedL2 r (rdHeatSemigroupMap r t x) =
      (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr)
        (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at t (rdEmbedL2 r x) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  apply (rdSineBasis r hr).repr.injective; ext n
  obtain ⟨⟨i, k⟩, rfl⟩ := (rdIndexEquiv r hr).surjective n
  rw [(rdSineBasis r hr).repr_spectralSemigroupOp, max_eq_left ht_pos.le,
    (rdSineBasis r hr).repr_apply_apply, (rdSineBasis r hr).repr_apply_apply,
    real_inner_comm _ (rdSineBasis r hr _), real_inner_comm _ (rdSineBasis r hr _),
    inner_rdEmbedL2_rdSineBasis hr, inner_rdEmbedL2_rdSineBasis hr]
  simp only [rdSineEigenvalue, Equiv.symm_apply_apply, rdHeatSemigroupMap_apply,
    rdHeatSemigroup_def, ht_pos, ↓reduceIte]
  change ∫ ξ in Ioo (0 : ℝ) 1,
    (∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel t (proj01 ξ) (proj01 η) * x.ofLp i (proj01 η)) *
      dirichletSineMode k (proj01 ξ) = _
  simp_rw [← integral_mul_const]
  have hprod_int : Integrable (Function.uncurry fun ξ η : ℝ ↦
      dirichletHeatKernel t (proj01 ξ) (proj01 η) * x.ofLp i (proj01 η) *
      dirichletSineMode k (proj01 ξ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hcont : Continuous (Function.uncurry fun ξ η : ℝ ↦
        dirichletHeatKernel t (proj01 ξ) (proj01 η) * x.ofLp i (proj01 η) *
        dirichletSineMode k (proj01 ξ)) :=
      (((continuous_dirichletHeatKernel_of_pos ht_pos).comp
        ((continuous_proj01.comp continuous_fst).prodMk
          (continuous_proj01.comp continuous_snd))).mul
        (((x.ofLp i).continuous.comp continuous_proj01).comp continuous_snd)).mul
        ((continuous_dirichletSineFun k).comp continuous_fst)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) * ‖x.ofLp i‖ * Real.sqrt 2) (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    have hk_le : |dirichletHeatKernel t (proj01 p.1) (proj01 p.2)| ≤
        Real.sqrt 2 * t ^ (-1 / 2 : ℝ) := by
      rw [abs_of_nonneg (dirichletHeatKernel_nonneg ht_pos _ _)]
      exact dirichletHeatKernel_le_rpow ht_pos _ _
    have hx_le : |x.ofLp i (proj01 p.2)| ≤ ‖x.ofLp i‖ := by
      simpa only [Real.norm_eq_abs] using (x.ofLp i).norm_coe_le_norm (proj01 p.2)
    exact mul_le_mul (mul_le_mul hk_le hx_le (abs_nonneg _) (by positivity))
      (abs_dirichletSineMode_le k _) (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  rw [integral_integral_swap hprod_int]
  have hinner (η : ℝ) : ∫ ξ in Ioo (0 : ℝ) 1, dirichletHeatKernel t (proj01 ξ) (proj01 η) *
      x.ofLp i (proj01 η) * dirichletSineMode k (proj01 ξ) = Real.exp (-dirichletEigenvalue k * t) *
      (x.ofLp i (proj01 η) * dirichletSineMode k (proj01 η)) := by
    have h1 := integral_dirichletSineMode_mul_heatKernel k ht_pos (proj01 η)
    change (∫ ζ in Ioo (0 : ℝ) 1,
        dirichletSineMode k (proj01 ζ) * dirichletHeatKernel t (proj01 ζ) (proj01 η)) = _ at h1
    rw [show (fun ξ : ℝ ↦ dirichletHeatKernel t (proj01 ξ) (proj01 η) * x.ofLp i (proj01 η) *
          dirichletSineMode k (proj01 ξ)) = fun ξ : ℝ ↦
          (dirichletSineMode k (proj01 ξ) * dirichletHeatKernel t (proj01 ξ) (proj01 η)) *
          x.ofLp i (proj01 η) by ext ξ; ring, integral_mul_const, h1]; ring
  simp_rw [hinner]; rw [integral_const_mul]; rfl

end ProductRDBasis

/-! ### 5. Non-Degenerate Witness -/

section Witness

private theorem witness_dirichletSineBasis :
    ∃ (u : C(unitInterval, ℝ)) (x : RDStateSpace 2), u ≠ 0 ∧ x ≠ 0 ∧
      sineFourierMap u = lp.single 2 0 1 ∧
      IsSpectralEmbedding (rdSineBasis 2 (by norm_num)) (rdSineEigenvalue 2 (by norm_num))
        (Real.pi ^ 2) (1 / 2) (rdEmbedL2 2) (rdSineLiftedBasis 2 (by norm_num)) (Real.sqrt 2) ∧
      dirichletHeatKernel 1 ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ ≤
        Real.sqrt 2 * (1 : ℝ) ^ (-1 / 2 : ℝ) := by
  refine ⟨sineFourierMode 0, rdSineLiftedBasis 2 (by norm_num) 0, ?_, ?_,
    sineFourierMap_sineFourierMode 0, isSpectralEmbedding_rdSine 2 (by norm_num),
    dirichletHeatKernel_le_rpow zero_lt_one _ _⟩
  · intro h; have h1 := congrArg (fun f : C(unitInterval, ℝ) ↦ f ⟨1 / 2, by norm_num⟩) h
    have hv : sineFourierMode 0 ⟨1 / 2, by norm_num⟩ = Real.sqrt 2 := by
      simp [sineFourierMode, dirichletSineMode_apply, ← div_eq_mul_inv, Real.sin_pi_div_two]
    rw [hv, ContinuousMap.zero_apply] at h1; exact (Real.sqrt_pos.mpr zero_lt_two).ne' h1
  · intro h; have h1 := congrArg (fun z : RDStateSpace 2 ↦ z.ofLp 0 ⟨1 / 2, by norm_num⟩) h
    have hv : (rdSineLiftedBasis 2 (by norm_num) 0).ofLp 0 ⟨1 / 2, by norm_num⟩ = Real.sqrt 2 := by
      have hp : (rdIndexEquiv 2 (by norm_num)).symm 0 = (0, 0) := rfl
      simp [rdSineLiftedBasis, hp, sineFourierMode, dirichletSineMode_apply, ← div_eq_mul_inv,
        Real.sin_pi_div_two]
    rw [hv] at h1; simp at h1

end Witness

end PaperLib.ProbabilityTheory
