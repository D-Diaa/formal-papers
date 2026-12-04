module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Probability.SpinGlassConformalKPZ.GaussianComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Comparison and Concentration for Log-Sum-Exp Fields

Monotone Slepian–Kahane Gaussian comparison and Maurey–Pisier sub-Gaussian concentration for
finite log-partition functions driven by independent standard Gaussian fields:

1. **Monotone Gaussian comparison**
   (`ProbabilityTheory.integral_logSumExp_le_of_cov_le_of_diag_eq`):
   if centered Gaussian fields $X$ and $Y$ on a finite nonempty set $S$ have equal diagonal
   variances $\mathrm{Cov}(X_s, X_s) = \mathrm{Cov}(Y_s, Y_s)$ and ordered covariances
   $\mathrm{Cov}(X_s, X_t) \le \mathrm{Cov}(Y_s, Y_t)$ for all $s, t \in S$, then
   $\mathbb{E}[\log \sum_s \exp(b_s + Y_s)] \le \mathbb{E}[\log \sum_s \exp(b_s + X_s)]$.
2. **Sub-Gaussian concentration for linear-Gaussian log-partition functions**
   (`ProbabilityTheory.hasSubgaussianMGF_logSumExp_linear`,
   `ProbabilityTheory.measureReal_abs_logSumExp_linear_sub_ge_le`): if
   $\Phi(g) = \log \sum_{\sigma \in s} \exp(b_\sigma + \sum_p g_p w_{\sigma, p})$ with
   $\sum_p w_{\sigma, p}^2 \le V$ for all $\sigma \in s$, then $\Phi - \mathbb{E}[\Phi]$ is
   sub-Gaussian with variance proxy $\frac{\pi^2}{4} V$ under $\mathcal{N}(0, 1)^{\otimes \alpha}$,
   with two-sided tail bound $2 \exp(-2 \varepsilon^2 / (\pi^2 V))$.

## Main declarations (`namespace ProbabilityTheory`)

- `integral_logSumExp_le_of_cov_le_of_diag_eq`
- `hasSubgaussianMGF_logSumExp_linear`
- `measureReal_abs_logSumExp_linear_sub_ge_le`

Classical Gaussian interpolation and concentration for spin-glass log-partition functions following
J.-P. Kahane, *Une inégalité du type de Slepian et Gordon sur les processus gaussiens*, Israel J.
Math. 55 (1986), 109–110; M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic
Examples* (Springer, 2011, §1.3); and D. Panchenko, *The Sherrington–Kirkpatrick Model* (Springer,
2013, Ch. 1), with companion exposition:
- `\label{potts-gauss-comp:sec-overview}`: section overview.
- `\label{potts-gauss-comp:thm-comparison}`: `integral_logSumExp_le_of_cov_le_of_diag_eq`.
- `\label{potts-gauss-comp:thm-concentration}`: `hasSubgaussianMGF_logSumExp_linear`,
  `measureReal_abs_logSumExp_linear_sub_ge_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Monotone Gaussian Comparison for Log-Sum-Exp -/

section GaussianComparisonOrder

private lemma hasGaussianLaw_matMul {α S : Type*} [Fintype α] [Finite S] (M : S → α → ℝ) :
    HasGaussianLaw (fun g : α → ℝ ↦ fun s : S ↦ ∑ k : α, M s k * g k)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  classical
  let _ := Fintype.ofFinite S
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (k : α) (g : α → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord (k : α) : HasGaussianLaw (fun g : α → ℝ ↦ g k) μ₀ := by
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    have hmp := (measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k).map_eq
    change IsGaussian (μ₀.map (Function.eval k))
    rw [hmp]; infer_instance
  let L : (α → ℝ) →L[ℝ] (S → ℝ) :=
    { toFun g s := ∑ k : α, M s k * g k
      map_add' g₁ g₂ := by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c g := by ext s; simp [Finset.mul_sum, mul_left_comm]
      cont := continuous_pi fun s ↦ continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_apply k) }
  exact (hind.hasGaussianLaw hcoord).map_fun L

private lemma integral_matMul {α S : Type*} [Fintype α] (M : S → α → ℝ) (s : S) :
    ∫ g : α → ℝ, (∑ k : α, M s k * g k) ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1) = 0 := by
  classical
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hint (k : α) : Integrable (fun g : α → ℝ ↦ M s k * g k) μ₀ :=
    ((measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
      (memLp_id_gaussianReal' 2 (by simp) |>.integrable one_le_two)).const_mul (M s k)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul]
  have hev : (∫ g : α → ℝ, g k ∂μ₀) = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
    have hm := (measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k).map_eq
    have hi := integral_map (μ := μ₀) (measurable_pi_apply k).aemeasurable
      (continuous_id.aestronglyMeasurable : AEStronglyMeasurable id _)
    change (∫ x : ℝ, id x ∂μ₀.map (Function.eval k)) = ∫ g : α → ℝ, g k ∂μ₀ at hi
    rw [hm] at hi; exact hi.symm
  rw [hev, integral_id_gaussianReal, mul_zero]

private lemma cov_matMul {α S : Type*} [Fintype α] (M : S → α → ℝ) (s t : S) :
    cov[fun g : α → ℝ ↦ ∑ k : α, M s k * g k, fun g : α → ℝ ↦ ∑ k : α, M t k * g k;
      Measure.pi fun _ : α ↦ gaussianReal 0 1] = ∑ k : α, M s k * M t k := by
  classical
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hmem (k : α) : MemLp (fun g : α → ℝ ↦ g k) 2 μ₀ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k)
  have hind : iIndepFun (fun (k : α) (g : α → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcov (k l : α) : cov[fun g : α → ℝ ↦ g k, fun g : α → ℝ ↦ g l; μ₀] =
      if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, covariance_self (hmem k).aemeasurable]
      have hmp := measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) k
      have hv : Var[id; μ₀.map (Function.eval k)] = Var[fun g : α → ℝ ↦ g k; μ₀] :=
        variance_map aemeasurable_id hmp.measurable.aemeasurable
      rw [← hv, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hkl, ↓reduceIte]
      exact (hind.indepFun hkl).covariance_eq_zero (hmem k) (hmem l)
  rw [covariance_fun_sum_left (fun k ↦ (hmem k).const_mul (M s k))
    (memLp_finsetSum _ fun l _ ↦ (hmem l).const_mul (M t l))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_fun_sum_right (fun l ↦ (hmem l).const_mul (M t l)) ((hmem k).const_mul (M s k))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov k]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
    (fun hm ↦ absurd (Finset.mem_univ k) hm)]
  simp

private lemma integrable_abs_matMul_pi {S : Type*} [Fintype S] (A : Matrix S S ℝ) (s : S) :
    Integrable (fun g : S → ℝ ↦ |∑ k : S, A s k * g k|)
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  have hint (k : S) : Integrable (fun g : S → ℝ ↦ |A s k| * |g k|) μ₀ :=
    ((measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul |A s k|
  refine (integrable_finsetSum Finset.univ fun k _ ↦ hint k).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)

private lemma posSemidef_cov {Ω S : Type*} [MeasurableSpace Ω] [Finite S]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S → ℝ} (hX : HasGaussianLaw X P) :
    (Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P]).PosSemidef := by
  classical
  let _ := Fintype.ofFinite S
  let C : Matrix S S ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P]
  have hmem (s : S) : MemLp (fun ω ↦ X ω s) 2 P := (hX.eval s).memLp_two
  have hherm : C.IsHermitian := by ext s t; simp [C, Matrix.conjTranspose_apply, covariance_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  have hsum_mem : MemLp (fun ω ↦ ∑ s : S, c s * X ω s) 2 P := by
    simpa only [Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun s _ ↦ (hmem s).const_mul (c s)
  have hdot : star c ⬝ᵥ (C *ᵥ c) = Var[fun ω ↦ ∑ s : S, c s * X ω s; P] := by
    rw [(covariance_self hsum_mem.aemeasurable).symm,
      covariance_fun_sum_left (fun s ↦ (hmem s).const_mul (c s)) hsum_mem]
    change ∑ s : S, c s * (∑ t : S, C s t * c t) = _
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [covariance_fun_sum_right (fun t ↦ (hmem t).const_mul (c t))
      ((hmem s).const_mul (c s)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    change c s * (cov[fun ω ↦ X ω s, fun ω ↦ X ω t; P] * c t) = _
    ring
  rw [hdot]; exact variance_nonneg _ P

private lemma softmax_pi_nonneg {α S : Type*} [Fintype S] (f : α → S → ℝ) (a : α) (s : S) :
    0 ≤ Real.exp (f a s) / ∑ τ : S, Real.exp (f a τ) :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma softmax_pi_le_one {α S : Type*} [Fintype S] (f : α → S → ℝ) (a : α) (s : S) :
    Real.exp (f a s) / ∑ τ : S, Real.exp (f a τ) ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s))
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma continuous_softmax_pi {α S : Type*} [TopologicalSpace α] [Fintype S] [Nonempty S]
    {f : α → S → ℝ} (hf : ∀ s, Continuous (fun a ↦ f a s)) (s : S) :
    Continuous (fun a ↦ Real.exp (f a s) / ∑ τ : S, Real.exp (f a τ)) :=
  Continuous.div (Real.continuous_exp.comp (hf s))
    (continuous_finsetSum Finset.univ fun τ _ ↦ Real.continuous_exp.comp (hf τ))
    (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')

private lemma integrable_softmax_diff_pi {α S : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] [Fintype S] [Nonempty S] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → S → ℝ} (hf : ∀ s, Continuous (fun a ↦ f a s)) (c : S → ℝ) (s : S) :
    Integrable (fun a ↦
      (Real.exp (f a s) / ∑ τ : S, Real.exp (f a τ)) *
        (c s - ∑ τ : S, (Real.exp (f a τ) / ∑ υ : S, Real.exp (f a υ)) * c τ)) μ := by
  let w (a : α) (τ : S) := Real.exp (f a τ) / ∑ υ : S, Real.exp (f a υ)
  have hcont : Continuous (fun a ↦ w a s * (c s - ∑ τ : S, w a τ * c τ)) :=
    (continuous_softmax_pi hf s).mul (continuous_const.sub (continuous_finsetSum Finset.univ
      fun τ _ ↦ (continuous_softmax_pi hf τ).mul continuous_const))
  refine Integrable.of_bound hcont.aestronglyMeasurable (|c s| + ∑ τ : S, |c τ|)
    (.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_pi_nonneg f a s)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (softmax_pi_le_one f a s)).trans
    ((abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun τ _ ↦ ?_))))
  rw [abs_mul, abs_of_nonneg (softmax_pi_nonneg f a τ)]
  exact mul_le_of_le_one_left (abs_nonneg _) (softmax_pi_le_one f a τ)

private lemma abs_logSumExp_add_le {S : Type*} [Fintype S] [Nonempty S] (u : S → ℝ) :
    |Real.log (∑ s : S, Real.exp (u s))| ≤ Real.log (Fintype.card S : ℝ) + ∑ s : S, |u s| := by
  let M : ℝ := ∑ s : S, |u s|
  have hH (s : S) : |u s| ≤ M :=
    Finset.single_le_sum (f := fun τ ↦ |u τ|) (fun τ _ ↦ abs_nonneg (u τ)) (Finset.mem_univ s)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hlo : Real.exp (-M) ≤ ∑ s : S, Real.exp (u s) :=
    (Real.exp_le_exp.mpr (neg_le_of_abs_le (hH s₀))).trans (Finset.single_le_sum
      (f := fun τ ↦ Real.exp (u τ)) (fun τ _ ↦ (Real.exp_pos (u τ)).le) (Finset.mem_univ s₀))
  have hhi : ∑ s : S, Real.exp (u s) ≤ (Fintype.card S : ℝ) * Real.exp M :=
    (Finset.sum_le_sum fun s _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hH s))).trans_eq
      (by simp)
  have h1 := Real.log_le_log (Real.exp_pos (-M)) hlo
  have h2 := Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) hhi
  rw [Real.log_exp] at h1
  rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
    Real.log_exp] at h2
  have hcard : 0 ≤ Real.log (Fintype.card S : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrable_logSumExp_matMul_pi {S : Type*} [Fintype S] [Nonempty S]
    (b : S → ℝ) (A : Matrix S S ℝ) :
    Integrable (fun g : S → ℝ ↦ Real.log (∑ s : S, Real.exp (b s + ∑ k : S, A s k * g k)))
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let GX (g : S → ℝ) (s : S) : ℝ := ∑ k : S, A s k * g k
  have hcont : Continuous (fun g : S → ℝ ↦ Real.log (∑ s : S, Real.exp (b s + GX g s))) :=
    Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦ Real.continuous_exp.comp
      (continuous_const.add (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (continuous_apply k))))
      (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  have hdom : Integrable (fun g : S → ℝ ↦
      Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + |GX g s|)) μ₀ :=
    (integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦
      (integrable_const |b s|).add (integrable_abs_matMul_pi A s))
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_logSumExp_add_le fun s ↦ b s + GX g s).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ abs_add_le (b s) (GX g s)))

private lemma integrable_softmax_cov_diff {α S : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] [Fintype S] [Nonempty S] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → S → ℝ} (hf : ∀ s, Continuous (fun a ↦ f a s)) (C : S → S → ℝ) (s : S) :
    Integrable (fun a ↦
      (Real.exp (f a s) / ∑ τ : S, Real.exp (f a τ)) * C s s -
        ∑ τ : S, (Real.exp (f a s) / ∑ υ : S, Real.exp (f a υ)) *
          (Real.exp (f a τ) / ∑ υ : S, Real.exp (f a υ)) * C s τ) μ := by
  let w (a : α) (τ : S) := Real.exp (f a τ) / ∑ υ : S, Real.exp (f a υ)
  have hcont : Continuous (fun a ↦ w a s * C s s - ∑ τ : S, w a s * w a τ * C s τ) :=
    ((continuous_softmax_pi hf s).mul continuous_const).sub
      (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_softmax_pi hf s).mul (continuous_softmax_pi hf τ)).mul continuous_const)
  refine Integrable.of_bound hcont.aestronglyMeasurable (|C s s| + ∑ τ : S, |C s τ|)
    (.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun τ _ ↦ ?_)))
  · rw [abs_mul, abs_of_nonneg (softmax_pi_nonneg f a s)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmax_pi_le_one f a s)
  · rw [abs_mul, abs_mul, abs_of_nonneg (softmax_pi_nonneg f a s),
      abs_of_nonneg (softmax_pi_nonneg f a τ)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (softmax_pi_nonneg f a τ) (softmax_pi_le_one f a s)).trans
        (softmax_pi_le_one f a τ))

private lemma ibp_coord_softmax_pi {S : Type*} [Fintype S] [Nonempty S]
    (c : S → ℝ) (A : S → S → ℝ) (s k : S) :
    ∫ g : S → ℝ, g k * (Real.exp (c s + ∑ j : S, A s j * g j) /
        ∑ τ : S, Real.exp (c τ + ∑ j : S, A τ j * g j))
      ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) =
      ∫ g : S → ℝ,
        (Real.exp (c s + ∑ j : S, A s j * g j) /
            ∑ τ : S, Real.exp (c τ + ∑ j : S, A τ j * g j)) *
          (A s k - ∑ τ : S,
            (Real.exp (c τ + ∑ j : S, A τ j * g j) /
              ∑ υ : S, Real.exp (c υ + ∑ j : S, A υ j * g j)) * A τ k)
        ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let f (g : S → ℝ) (τ : S) : ℝ := c τ + ∑ j : S, A τ j * g j
  let w (g : S → ℝ) (τ : S) : ℝ := Real.exp (f g τ) / ∑ υ : S, Real.exp (f g υ)
  have hf_cont (τ : S) : Continuous (fun g : S → ℝ ↦ f g τ) :=
    continuous_const.add (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j))
  have hf_upd (g : S → ℝ) (τ : S) : Continuous (fun y : ℝ ↦ f (Function.update g k y) τ) :=
    (hf_cont τ).comp (continuous_pi fun j ↦ by
      by_cases hj : j = k
      · rw [show (fun y : ℝ ↦ Function.update g k y j) = id by ext y; simp [hj]]
        exact continuous_id
      · rw [show (fun y : ℝ ↦ Function.update g k y j) = fun _ ↦ g j by ext y; simp [hj]]
        exact continuous_const)
  have hLHS_int : Integrable (fun g : S → ℝ ↦ g k * w g s) μ₀ := by
    have hgk : Integrable (fun g : S → ℝ ↦ |g k|) μ₀ :=
      (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hcont_s : Continuous (fun g : S → ℝ ↦ g k * w g s) :=
      (continuous_apply k).mul (continuous_softmax_pi hf_cont s)
    refine hgk.mono' hcont_s.aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_pi_nonneg f g s)]
    exact mul_le_of_le_one_right (abs_nonneg _) (softmax_pi_le_one f g s)
  have hslice_deriv (g : S → ℝ) (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ w (Function.update g k y) s)
        (w (Function.update g k x) s *
          (A s k - ∑ τ : S, w (Function.update g k x) τ * A τ k)) x := by
    have hupd (τ : S) (y : ℝ) :
        f (Function.update g k y) τ =
          (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j) + A τ k * y := by
      dsimp only [f]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      have hc : ∑ j ∈ Finset.univ.erase k, A τ j * Function.update g k y j =
          ∑ j ∈ Finset.univ.erase k, A τ j * g j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hc]; ring
    have heq : (fun y : ℝ ↦ w (Function.update g k y) s) =
        fun y ↦ Finset.univ.softmax (fun τ ↦
          (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j) + A τ k * y) s := by
      ext y; simp only [w, Finset.softmax_apply, hupd]
    rw [heq]
    refine (hasDerivAt_softmax_comp (S := (Finset.univ : Finset S)) (Finset.mem_univ s)
      (f := fun τ y ↦ (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j) + A τ k * y)
      (f' := fun τ ↦ A τ k) (z := x) fun τ _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (A τ k)).const_add
          (c τ + ∑ j ∈ Finset.univ.erase k, A τ j * g j)).congr_deriv ?_
    simp only [Finset.softmax_apply, ← hupd]; rfl
  have h1d (g : S → ℝ) :
      ∫ y : ℝ, y * w (Function.update g k y) s ∂gaussianReal 0 1 =
        ∫ y : ℝ, w (Function.update g k y) s *
          (A s k - ∑ τ : S, w (Function.update g k y) τ * A τ k) ∂gaussianReal 0 1 := by
    have hdiff : Differentiable ℝ (fun y : ℝ ↦ w (Function.update g k y) s) :=
      fun y ↦ (hslice_deriv g y).differentiableAt
    have hderiv_eq : deriv (fun y : ℝ ↦ w (Function.update g k y) s) =
        fun y ↦ w (Function.update g k y) s *
          (A s k - ∑ τ : S, w (Function.update g k y) τ * A τ k) :=
      funext fun y ↦ (hslice_deriv g y).deriv
    have hyw : Integrable (fun y : ℝ ↦ y * w (Function.update g k y) s) (gaussianReal 0 1) := by
      refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        (continuous_id.mul (continuous_softmax_pi (hf_upd g) s)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (softmax_pi_nonneg (fun y τ ↦ f (Function.update g k y) τ) y s)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (softmax_pi_le_one (fun y τ ↦ f (Function.update g k y) τ) y s)
    have hdw :
        Integrable (deriv (fun y : ℝ ↦ w (Function.update g k y) s)) (gaussianReal 0 1) := by
      rw [hderiv_eq]
      exact integrable_softmax_diff_pi (gaussianReal 0 1) (hf_upd g) (fun τ ↦ A τ k) s
    rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _ hdiff hyw hdw, hderiv_eq]
  calc ∫ g : S → ℝ, g k * w g s ∂μ₀
      = ∫ g : S → ℝ, ∫ y : ℝ, Function.update g k y k * w (Function.update g k y) s
          ∂gaussianReal 0 1 ∂μ₀ := (TauCeti.integral_integral_update_pi _ k hLHS_int).symm
    _ = ∫ g : S → ℝ, ∫ y : ℝ, w (Function.update g k y) s *
          (A s k - ∑ τ : S, w (Function.update g k y) τ * A τ k) ∂gaussianReal 0 1 ∂μ₀ :=
        integral_congr_ae (.of_forall fun g ↦ by simp only [Function.update_self]; exact h1d g)
    _ = ∫ g : S → ℝ, w g s * (A s k - ∑ τ : S, w g τ * A τ k) ∂μ₀ :=
        TauCeti.integral_integral_update_pi _ k
          (integrable_softmax_diff_pi μ₀ hf_cont (fun τ ↦ A τ k) s)

private lemma ibp_half_pi {S : Type*} [Fintype S] [Nonempty S] (b : S → ℝ)
    (A C B : S → S → ℝ) (hAA : ∀ u v, ∑ k, A u k * A v k = C u v)
    (α₁ α₂ : ℝ) (hα₁ : α₁ ≠ 0) (s : S) :
    let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
    let μ : Measure ((S → ℝ) × (S → ℝ)) := μ₀.prod μ₀
    let H (p : (S → ℝ) × (S → ℝ)) (u : S) : ℝ :=
      b u + α₁ * (∑ k : S, A u k * p.1 k) + α₂ * (∑ k : S, B u k * p.2 k)
    let w (p : (S → ℝ) × (S → ℝ)) (u : S) : ℝ :=
      Real.exp (H p u) / ∑ τ : S, Real.exp (H p τ)
    α₁⁻¹ * ∫ p, w p s * (∑ k : S, A s k * p.1 k) ∂μ =
      ∫ p, (w p s * C s s - ∑ τ : S, w p s * w p τ * C s τ) ∂μ := by
  classical
  intro μ₀ μ H w
  have hcont_H (u : S) : Continuous (fun p : (S → ℝ) × (S → ℝ) ↦ H p u) :=
    (continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul ((continuous_apply k).comp continuous_fst)))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp continuous_snd)))
  have hint_prod (k : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ p.1 k * w p s) μ := by
    have hk : Integrable (fun g : S → ℝ ↦ |g k|) μ₀ :=
      (measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine (hk.comp_fst μ₀).mono'
      (((continuous_apply k).comp continuous_fst).mul
        (continuous_softmax_pi hcont_H s)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_pi_nonneg H p s)]
    exact mul_le_of_le_one_right (abs_nonneg _) (softmax_pi_le_one H p s)
  have hterm_ibp (k : S) :
      ∫ p, p.1 k * w p s ∂μ = α₁ * ∫ p, w p s * (A s k - ∑ τ : S, w p τ * A τ k) ∂μ := by
    rw [integral_prod_symm _ (hint_prod k)]
    have hslice (g' : S → ℝ) :
        ∫ g : S → ℝ, g k * w (g, g') s ∂μ₀ =
          α₁ * ∫ g : S → ℝ, w (g, g') s * (A s k - ∑ τ : S, w (g, g') τ * A τ k) ∂μ₀ := by
      have hibp := ibp_coord_softmax_pi
        (fun τ ↦ b τ + α₂ * ∑ j : S, B τ j * g' j) (fun τ j ↦ α₁ * A τ j) s k
      have hτ (g : S → ℝ) (τ : S) :
          (b τ + α₂ * ∑ j : S, B τ j * g' j) + ∑ j : S, α₁ * A τ j * g j = H (g, g') τ := by
        simp only [H, Finset.mul_sum]; ring_nf
      simp only [hτ] at hibp
      have hsub : (fun g : S → ℝ ↦ w (g, g') s *
          (α₁ * A s k - ∑ τ : S, w (g, g') τ * (α₁ * A τ k))) =
          fun g ↦ α₁ * (w (g, g') s * (A s k - ∑ τ : S, w (g, g') τ * A τ k)) := by
        ext g
        have hsum_τ : ∑ τ : S, w (g, g') τ * (α₁ * A τ k) = α₁ * ∑ τ : S, w (g, g') τ * A τ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
        rw [hsum_τ]; ring
      change (∫ g : S → ℝ, g k * w (g, g') s ∂μ₀) =
          ∫ g : S → ℝ, w (g, g') s *
            (α₁ * A s k - ∑ τ : S, w (g, g') τ * (α₁ * A τ k)) ∂μ₀ at hibp
      rw [hibp, hsub, integral_const_mul]
    simp_rw [hslice]; rw [integral_const_mul]; congr 1
    exact (integral_prod_symm _ (integrable_softmax_diff_pi μ hcont_H (fun τ ↦ A τ k) s)).symm
  have hwGA_eq : ∫ p, w p s * (∑ k : S, A s k * p.1 k) ∂μ =
      ∑ k : S, A s k * ∫ p, p.1 k * w p s ∂μ := by
    have hsum : (fun p : (S → ℝ) × (S → ℝ) ↦ w p s * (∑ k : S, A s k * p.1 k)) =
        fun p ↦ ∑ k : S, A s k * (p.1 k * w p s) := by
      ext p; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, integral_finsetSum Finset.univ fun k _ ↦ (hint_prod k).const_mul (A s k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hint_ibp (k : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
      A s k * (w p s * (A s k - ∑ τ : S, w p τ * A τ k))) μ :=
    (integrable_softmax_diff_pi μ hcont_H (fun τ ↦ A τ k) s).const_mul (A s k)
  rw [hwGA_eq]; simp_rw [hterm_ibp]
  have hpull_term (k : S) :
      A s k * (α₁ * ∫ p, w p s * (A s k - ∑ τ : S, w p τ * A τ k) ∂μ) =
        α₁ * ∫ p, A s k * (w p s * (A s k - ∑ τ : S, w p τ * A τ k)) ∂μ := by
    let φ : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦ w p s * (A s k - ∑ τ : S, w p τ * A τ k)
    change A s k * (α₁ * ∫ p, φ p ∂μ) = α₁ * ∫ p, A s k * φ p ∂μ
    rw [← integral_const_mul (μ := μ) α₁ φ,
      ← integral_const_mul (μ := μ) (A s k) (fun p ↦ α₁ * φ p),
      ← integral_const_mul (μ := μ) α₁ (fun p ↦ A s k * φ p)]
    exact integral_congr_ae (.of_forall fun p ↦ by ring)
  simp_rw [hpull_term]
  have hsum_pull :
      (∑ k : S, α₁ * ∫ p, A s k * (w p s * (A s k - ∑ τ : S, w p τ * A τ k)) ∂μ) =
        α₁ * ∑ k : S, ∫ p, A s k * (w p s * (A s k - ∑ τ : S, w p τ * A τ k)) ∂μ :=
    (Finset.mul_sum _ _ _).symm
  rw [hsum_pull, ← integral_finsetSum Finset.univ fun k _ ↦ hint_ibp k,
    ← mul_assoc, inv_mul_cancel₀ hα₁, one_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have h2 (k : S) :
      A s k * (w p s * (A s k - ∑ τ : S, w p τ * A τ k)) =
        w p s * (A s k * A s k) - ∑ τ : S, w p s * w p τ * (A s k * A τ k) := by
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun τ _ ↦ by ring
  simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h3 : (∑ τ : S, ∑ k : S, w p s * w p τ * (A s k * A τ k)) =
      ∑ τ : S, w p s * w p τ * ∑ k : S, A s k * A τ k :=
    Finset.sum_congr rfl fun τ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h3, hAA s s]
  congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by rw [hAA s τ]

private lemma ibp_half_pi_snd {S : Type*} [Fintype S] [Nonempty S] (b : S → ℝ)
    (A C B : S → S → ℝ) (hBB : ∀ u v, ∑ k, B u k * B v k = C u v)
    (α₁ α₂ : ℝ) (hα₂ : α₂ ≠ 0) (s : S) :
    let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
    let μ : Measure ((S → ℝ) × (S → ℝ)) := μ₀.prod μ₀
    let H (p : (S → ℝ) × (S → ℝ)) (u : S) : ℝ :=
      b u + α₁ * (∑ k : S, A u k * p.1 k) + α₂ * (∑ k : S, B u k * p.2 k)
    let w (p : (S → ℝ) × (S → ℝ)) (u : S) : ℝ :=
      Real.exp (H p u) / ∑ τ : S, Real.exp (H p τ)
    α₂⁻¹ * ∫ p, w p s * (∑ k : S, B s k * p.2 k) ∂μ =
      ∫ p, (w p s * C s s - ∑ τ : S, w p s * w p τ * C s τ) ∂μ := by
  classical
  intro μ₀ μ H w
  have hst := ibp_half_pi b B C A hBB α₂ α₁ hα₂ s
  let eSwap := MeasurableEquiv.prodComm (α := S → ℝ) (β := S → ℝ)
  have hmp : MeasurePreserving eSwap (μ₀.prod μ₀) (μ₀.prod μ₀) := Measure.measurePreserving_swap
  have hswap (u : S) (g g' : S → ℝ) :
      b u + α₂ * (∑ k : S, B u k * g k) + α₁ * (∑ k : S, A u k * g' k) = H (g', g) u := by
    dsimp only [H]; ring
  have h1 : (∫ p : (S → ℝ) × (S → ℝ),
      (Real.exp (b s + α₂ * (∑ k : S, B s k * p.1 k) + α₁ * (∑ k : S, A s k * p.2 k)) /
        ∑ τ : S, Real.exp (b τ + α₂ * (∑ k : S, B τ k * p.1 k) +
          α₁ * (∑ k : S, A τ k * p.2 k))) * (∑ k : S, B s k * p.1 k) ∂(μ₀.prod μ₀)) =
      ∫ p : (S → ℝ) × (S → ℝ), w p s * (∑ k : S, B s k * p.2 k) ∂(μ₀.prod μ₀) := by
    rw [← hmp.integral_comp' (fun p : (S → ℝ) × (S → ℝ) ↦ w p s * (∑ k : S, B s k * p.2 k))]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    rcases p with ⟨g, g'⟩; dsimp only
    have hp : eSwap (g, g') = (g', g) := rfl
    rw [hp]; dsimp only [w]; simp_rw [hswap]
  have h2 : (∫ p : (S → ℝ) × (S → ℝ),
      (Real.exp (b s + α₂ * (∑ k : S, B s k * p.1 k) + α₁ * (∑ k : S, A s k * p.2 k)) /
        ∑ τ : S, Real.exp (b τ + α₂ * (∑ k : S, B τ k * p.1 k) +
          α₁ * (∑ k : S, A τ k * p.2 k))) * C s s -
      ∑ τ : S,
        (Real.exp (b s + α₂ * (∑ k : S, B s k * p.1 k) + α₁ * (∑ k : S, A s k * p.2 k)) /
          ∑ υ : S, Real.exp (b υ + α₂ * (∑ k : S, B υ k * p.1 k) +
            α₁ * (∑ k : S, A υ k * p.2 k))) *
        (Real.exp (b τ + α₂ * (∑ k : S, B τ k * p.1 k) + α₁ * (∑ k : S, A τ k * p.2 k)) /
          ∑ υ : S, Real.exp (b υ + α₂ * (∑ k : S, B υ k * p.1 k) +
            α₁ * (∑ k : S, A υ k * p.2 k))) * C s τ ∂(μ₀.prod μ₀)) =
      ∫ p : (S → ℝ) × (S → ℝ), w p s * C s s - ∑ τ : S, w p s * w p τ * C s τ ∂(μ₀.prod μ₀) := by
    rw [← hmp.integral_comp' (fun p : (S → ℝ) × (S → ℝ) ↦
      w p s * C s s - ∑ τ : S, w p s * w p τ * C s τ)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    rcases p with ⟨g, g'⟩; dsimp only
    have hp : eSwap (g, g') = (g', g) := rfl
    rw [hp]; dsimp only [w]; simp_rw [hswap]
  change α₂⁻¹ * (∫ p, _ ∂(μ₀.prod μ₀)) = ∫ p, _ ∂(μ₀.prod μ₀) at hst
  rwa [h1, h2] at hst

private lemma integral_logSumExp_eq_matMul {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] {P : Measure Ω} (b : S → ℝ)
    {X : Ω → S → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ s, ∫ ω, X ω s ∂P = 0)
    {A : Matrix S S ℝ} (hAsa : IsSelfAdjoint A)
    (hAA : A * A = Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P]) :
    ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P =
      ∫ g : S → ℝ, Real.log (∑ s : S, Real.exp (b s + ∑ k : S, A s k * g k))
        ∂(Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let GX : (S → ℝ) → S → ℝ := fun g s ↦ ∑ k : S, A s k * g k
  have hGX : HasGaussianLaw GX μ₀ := hasGaussianLaw_matMul fun s k ↦ A s k
  have hEGX (s : S) : ∫ g, GX g s ∂μ₀ = 0 := integral_matMul (fun s k ↦ A s k) s
  have hmap : P.map X = μ₀.map GX :=
    measure_map_eq_of_hasGaussianLaw_of_cov_eq hX hGX hEX hEGX fun s t ↦ by
      rw [cov_matMul (fun u k ↦ A u k) s t]
      have hsym (k : S) : A t k = A k t := (congr_fun (congr_fun hAsa.star_eq t) k).symm
      have hmul : ∑ k : S, A s k * A k t = (A * A) s t :=
        (Matrix.mul_apply (M := A) (N := A) (i := s) (k := t)).symm
      rw [Finset.sum_congr rfl (fun k _ ↦ by rw [hsym k]), hmul, hAA]; rfl
  have hcont : Continuous (fun v : S → ℝ ↦ Real.log (∑ s : S, Real.exp (b s + v s))) :=
    Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
      Real.continuous_exp.comp (continuous_const.add (continuous_apply s)))
      (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  calc ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P
      = ∫ v : S → ℝ, Real.log (∑ s : S, Real.exp (b s + v s)) ∂(P.map X) :=
        (integral_map hX.aemeasurable hcont.aestronglyMeasurable).symm
    _ = ∫ v : S → ℝ, Real.log (∑ s : S, Real.exp (b s + v s)) ∂(μ₀.map GX) := by rw [hmap]
    _ = ∫ g : S → ℝ, Real.log (∑ s : S, Real.exp (b s + GX g s)) ∂μ₀ :=
        integral_map hGX.aemeasurable hcont.aestronglyMeasurable

/-- **Monotone Gaussian comparison for log-sum-exp**: if `X` and `Y` are centered Gaussian
fields on a nonempty finite set `S` with equal diagonal variances `Cov(X_s, X_s) = Cov(Y_s, Y_s)`
and ordered covariances `Cov(X_s, X_t) ≤ Cov(Y_s, Y_t)` for all `s, t`, then
`E[log ∑_s exp(b_s + Y_s)] ≤ E[log ∑_s exp(b_s + X_s)]`. -/
theorem integral_logSumExp_le_of_cov_le_of_diag_eq {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype S] [Nonempty S]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (b : S → ℝ)
    {X : Ω₁ → S → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ s, ∫ ω, X ω s ∂P₁ = 0)
    {Y : Ω₂ → S → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ s, ∫ ω, Y ω s ∂P₂ = 0)
    (hdiag : ∀ s : S,
      cov[fun ω ↦ X ω s, fun ω ↦ X ω s; P₁] =
        cov[fun ω ↦ Y ω s, fun ω ↦ Y ω s; P₂])
    (hcov : ∀ s t : S,
      cov[fun ω ↦ X ω s, fun ω ↦ X ω t; P₁] ≤
        cov[fun ω ↦ Y ω s, fun ω ↦ Y ω t; P₂]) :
    (∫ ω, Real.log (∑ s : S, Real.exp (b s + Y ω s)) ∂P₂) ≤
      ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P₁ := by
  classical
  let CX : Matrix S S ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P₁]
  let CY : Matrix S S ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ Y ω u, fun ω ↦ Y ω v; P₂]
  have hCX : CX.PosSemidef := posSemidef_cov hX
  have hCY : CY.PosSemidef := posSemidef_cov hY
  let AX := CFC.sqrt CX
  let AY := CFC.sqrt CY
  have hAX_sa : IsSelfAdjoint AX := (CFC.sqrt_nonneg CX).isSelfAdjoint
  have hAY_sa : IsSelfAdjoint AY := (CFC.sqrt_nonneg CY).isSelfAdjoint
  have hAX_sq : AX * AX = CX := CFC.sqrt_mul_sqrt_self CX hCX.nonneg
  have hAY_sq : AY * AY = CY := CFC.sqrt_mul_sqrt_self CY hCY.nonneg
  have hAX_sym (u v : S) : AX u v = AX v u := by
    simpa [Matrix.star_apply] using congr_fun (congr_fun hAX_sa.star_eq v) u
  have hAY_sym (u v : S) : AY u v = AY v u := by
    simpa [Matrix.star_apply] using congr_fun (congr_fun hAY_sa.star_eq v) u
  have hAX_mul (u v : S) : ∑ k : S, AX u k * AX v k = CX u v := by
    have h := congr_fun (congr_fun hAX_sq u) v
    rw [Matrix.mul_apply] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [hAX_sym v k]).trans h
  have hAY_mul (u v : S) : ∑ k : S, AY u k * AY v k = CY u v := by
    have h := congr_fun (congr_fun hAY_sq u) v
    rw [Matrix.mul_apply] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [hAY_sym v k]).trans h
  let μ₀ : Measure (S → ℝ) := Measure.pi fun _ : S ↦ gaussianReal 0 1
  let μ : Measure ((S → ℝ) × (S → ℝ)) := μ₀.prod μ₀
  let GX (g : S → ℝ) (s : S) : ℝ := ∑ k : S, AX s k * g k
  let GY (g' : S → ℝ) (s : S) : ℝ := ∑ k : S, AY s k * g' k
  let H (t : ℝ) (p : (S → ℝ) × (S → ℝ)) (s : S) : ℝ :=
    b s + Real.sqrt t * GX p.1 s + Real.sqrt (1 - t) * GY p.2 s
  let w (t : ℝ) (p : (S → ℝ) × (S → ℝ)) (s : S) : ℝ :=
    Real.exp (H t p s) / ∑ τ : S, Real.exp (H t p τ)
  let Φ (t : ℝ) : ℝ := ∫ p, Real.log (∑ s : S, Real.exp (H t p s)) ∂μ
  let Φ' (t : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ p,
    (∑ s : S, w t p s * (CX s s - CY s s) -
      ∑ s : S, ∑ τ : S, w t p s * w t p τ * (CX s τ - CY s τ)) ∂μ
  have hcont_H (t : ℝ) (s : S) : Continuous (fun p : (S → ℝ) × (S → ℝ) ↦ H t p s) :=
    (continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul ((continuous_apply k).comp continuous_fst)))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp continuous_snd)))
  have hcont_t (p : (S → ℝ) × (S → ℝ)) :
      Continuous (fun t : ℝ ↦ Real.log (∑ s : S, Real.exp (H t p s))) :=
    Continuous.log (continuous_finsetSum Finset.univ fun s _ ↦
      Real.continuous_exp.comp ((continuous_const.add (continuous_id.sqrt.mul continuous_const)).add
        (((continuous_const.sub continuous_id).sqrt).mul continuous_const)))
      (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  have hcont_p (t : ℝ) :
      Continuous (fun p : (S → ℝ) × (S → ℝ) ↦ Real.log (∑ s : S, Real.exp (H t p s))) :=
    Continuous.log
      (continuous_finsetSum Finset.univ fun s _ ↦ Real.continuous_exp.comp (hcont_H t s))
      (fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
  have hlog_bnd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : (S → ℝ) × (S → ℝ)) :
      |Real.log (∑ s : S, Real.exp (H t p s))| ≤
        Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + |GX p.1 s| + |GY p.2 s|) := by
    have hsqrt_t : |Real.sqrt t| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr ht.2
    have hsqrt_1t : |Real.sqrt (1 - t)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (by linarith [ht.1])
    refine (abs_logSumExp_add_le (H t p)).trans (add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ ?_))
    calc |H t p s|
        ≤ |b s + Real.sqrt t * GX p.1 s| + |Real.sqrt (1 - t) * GY p.2 s| :=
          abs_add_le (b s + Real.sqrt t * GX p.1 s) (Real.sqrt (1 - t) * GY p.2 s)
      _ ≤ (|b s| + |Real.sqrt t| * |GX p.1 s|) + |Real.sqrt (1 - t)| * |GY p.2 s| := by
          rw [← abs_mul, ← abs_mul]
          exact add_le_add (abs_add_le (b s) (Real.sqrt t * GX p.1 s)) le_rfl
      _ ≤ |b s| + 1 * |GX p.1 s| + 1 * |GY p.2 s| := by gcongr
      _ = |b s| + |GX p.1 s| + |GY p.2 s| := by ring
  let dom : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
    Real.log (Fintype.card S : ℝ) + ∑ s : S, (|b s| + |GX p.1 s| + |GY p.2 s|)
  have hdom_int : Integrable dom μ :=
    (integrable_const _).add (integrable_finsetSum Finset.univ fun s _ ↦
      ((integrable_const |b s|).add ((integrable_abs_matMul_pi AX s).comp_fst μ₀)).add
        ((integrable_abs_matMul_pi AY s).comp_snd μ₀))
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    continuousOn_of_dominated (fun t _ ↦ (hcont_p t).aestronglyMeasurable)
      (fun t ht ↦ ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hlog_bnd t ht p)
      hdom_int (ae_of_all _ fun p ↦ (hcont_t p).continuousOn)
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t₀ ht₀
    have ht₀_pos : 0 < t₀ := ht₀.1
    have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    let η : ℝ := min t₀ (1 - t₀) / 2
    have hη_pos : 0 < η := by positivity
    let F' (t : ℝ) (p : (S → ℝ) × (S → ℝ)) : ℝ :=
      ∑ s : S, w t p s * ((2 * Real.sqrt t)⁻¹ * GX p.1 s - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s)
    let B₀ : (S → ℝ) × (S → ℝ) → ℝ := fun p ↦
      (2 * Real.sqrt (t₀ / 2))⁻¹ * ∑ s : S, |GX p.1 s| +
        (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ * ∑ s : S, |GY p.2 s|
    have hF_int : Integrable (fun p ↦ Real.log (∑ s : S, Real.exp (H t₀ p s))) μ :=
      hdom_int.mono' (hcont_p t₀).aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact hlog_bnd t₀ ⟨ht₀.1.le, ht₀.2.le⟩ p)
    have hF'_meas : AEStronglyMeasurable (F' t₀) μ :=
      (continuous_finsetSum Finset.univ fun s _ ↦ (continuous_softmax_pi (hcont_H t₀) s).mul
        ((continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_fst))).sub
          (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
            continuous_const.mul ((continuous_apply k).comp continuous_snd))))).aestronglyMeasurable
    have hB_int : Integrable B₀ μ :=
      ((integrable_finsetSum Finset.univ fun s _ ↦
        (integrable_abs_matMul_pi AX s).comp_fst μ₀).const_mul _).add
      ((integrable_finsetSum Finset.univ fun s _ ↦
        (integrable_abs_matMul_pi AY s).comp_snd μ₀).const_mul _)
    have hη_t : η ≤ t₀ / 2 := by dsimp only [η]; linarith [min_le_left t₀ (1 - t₀)]
    have hη_1t : η ≤ (1 - t₀) / 2 := by dsimp only [η]; linarith [min_le_right t₀ (1 - t₀)]
    have h_bound : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball t₀ η, ‖F' t p‖ ≤ B₀ p := by
      refine ae_of_all _ fun p t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht_lo : t₀ / 2 < t := by linarith
      have h1t_lo : (1 - t₀) / 2 < 1 - t := by linarith
      have hsq_t : (2 * Real.sqrt t)⁻¹ ≤ (2 * Real.sqrt (t₀ / 2))⁻¹ := by gcongr
      have hsq_1t : (2 * Real.sqrt (1 - t))⁻¹ ≤ (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ := by gcongr
      have hinv1 : 0 ≤ (2 * Real.sqrt t)⁻¹ := by positivity
      have hinv2 : 0 ≤ (2 * Real.sqrt (1 - t))⁻¹ := by positivity
      rw [Real.norm_eq_abs]
      calc |F' t p| ≤ ∑ s : S, |w t p s *
              ((2 * Real.sqrt t)⁻¹ * GX p.1 s - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : S, ((2 * Real.sqrt (t₀ / 2))⁻¹ * |GX p.1 s| +
              (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ * |GY p.2 s|) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (softmax_pi_nonneg (H t) p s)]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
              (softmax_pi_le_one (H t) p s)) ((abs_sub _ _).trans ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg hinv1, abs_of_nonneg hinv2]
            exact add_le_add (mul_le_mul_of_nonneg_right hsq_t (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hsq_1t (abs_nonneg _))
        _ = B₀ p := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h_diff : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball t₀ η,
        HasDerivAt (fun u ↦ Real.log (∑ s : S, Real.exp (H u p s))) (F' t p) t := by
      refine ae_of_all _ fun p t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht_pos : 0 < t := by linarith
      have h1t_pos : 0 < 1 - t := by linarith
      rw [show (fun u ↦ Real.log (∑ s : S, Real.exp (H u p s))) =
          fun u ↦ Finset.univ.logSumExp (fun s ↦ H u p s) by ext u; rw [Finset.logSumExp_def]]
      have hHs (s : S) : HasDerivAt (fun u ↦ H u p s)
          ((2 * Real.sqrt t)⁻¹ * GX p.1 s - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s) t := by
        have h1 : HasDerivAt (fun u ↦ b s + Real.sqrt u * GX p.1 s)
            ((2 * Real.sqrt t)⁻¹ * GX p.1 s) t :=
          (((Real.hasDerivAt_sqrt ht_pos.ne').mul_const (GX p.1 s)).const_add (b s)).congr_deriv
            (by simp [one_div])
        have h2 : HasDerivAt (fun u ↦ Real.sqrt (1 - u) * GY p.2 s)
            (-((2 * Real.sqrt (1 - t))⁻¹ * GY p.2 s)) t :=
          (((Real.hasDerivAt_sqrt h1t_pos.ne').comp t (by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).mul_const
            (GY p.2 s)).congr_deriv (by ring)
        exact (h1.fun_add h2).congr_deriv (by ring)
      exact (hasDerivAt_logSumExp_comp Finset.univ_nonempty (fun s _ ↦ hHs s)).congr_deriv
        (by simp only [Finset.softmax_apply]; rfl)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
      (.of_forall fun t ↦ (hcont_p t).aestronglyMeasurable)
      hF_int hF'_meas h_bound hB_int h_diff).2.congr_deriv ?_
    have hwGX_int (s : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ w t₀ p s * GX p.1 s) μ := by
      refine ((integrable_abs_matMul_pi AX s).comp_fst μ₀).mono'
        ((continuous_softmax_pi (hcont_H t₀) s).mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_fst))).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_pi_nonneg (H t₀) p s)]
      exact mul_le_of_le_one_left (abs_nonneg _) (softmax_pi_le_one (H t₀) p s)
    have hwGY_int (s : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦ w t₀ p s * GY p.2 s) μ := by
      refine ((integrable_abs_matMul_pi AY s).comp_snd μ₀).mono'
        ((continuous_softmax_pi (hcont_H t₀) s).mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_snd))).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_pi_nonneg (H t₀) p s)]
      exact mul_le_of_le_one_left (abs_nonneg _) (softmax_pi_le_one (H t₀) p s)
    have hsplit : ∫ p, F' t₀ p ∂μ =
        (2 * Real.sqrt t₀)⁻¹ * (∑ s : S, ∫ p, w t₀ p s * GX p.1 s ∂μ) -
        (2 * Real.sqrt (1 - t₀))⁻¹ * (∑ s : S, ∫ p, w t₀ p s * GY p.2 s ∂μ) := by
      have hF_eq : (fun p : (S → ℝ) × (S → ℝ) ↦ F' t₀ p) = fun p ↦ ∑ s : S,
          ((2 * Real.sqrt t₀)⁻¹ * (w t₀ p s * GX p.1 s) -
            (2 * Real.sqrt (1 - t₀))⁻¹ * (w t₀ p s * GY p.2 s)) := by
        ext p; exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hF_eq, integral_finsetSum Finset.univ (f := fun s p ↦
        (2 * Real.sqrt t₀)⁻¹ * (w t₀ p s * GX p.1 s) -
          (2 * Real.sqrt (1 - t₀))⁻¹ * (w t₀ p s * GY p.2 s)) fun s _ ↦
        ((hwGX_int s).const_mul _).sub ((hwGY_int s).const_mul _)]
      have hterm (s : S) : (∫ p, ((2 * Real.sqrt t₀)⁻¹ * (w t₀ p s * GX p.1 s) -
          (2 * Real.sqrt (1 - t₀))⁻¹ * (w t₀ p s * GY p.2 s)) ∂μ) =
          (2 * Real.sqrt t₀)⁻¹ * (∫ p, w t₀ p s * GX p.1 s ∂μ) -
            (2 * Real.sqrt (1 - t₀))⁻¹ * (∫ p, w t₀ p s * GY p.2 s ∂μ) := by
        rw [integral_sub ((hwGX_int s).const_mul _) ((hwGY_int s).const_mul _),
          integral_const_mul, integral_const_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hX_ibp (s : S) : (2 * Real.sqrt t₀)⁻¹ * ∫ p, w t₀ p s * GX p.1 s ∂μ =
        (1 / 2 : ℝ) * ∫ p, w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ ∂μ := by
      have hst := ibp_half_pi b (fun u v ↦ AX u v) (fun u v ↦ CX u v) (fun u v ↦ AY u v)
        hAX_mul (Real.sqrt t₀) (Real.sqrt (1 - t₀)) (Real.sqrt_pos.mpr ht₀_pos).ne' s
      rw [show (2 * Real.sqrt t₀)⁻¹ = (1 / 2 : ℝ) * (Real.sqrt t₀)⁻¹ by ring, mul_assoc]
      exact congr_arg _ hst
    have hY_ibp (s : S) : (2 * Real.sqrt (1 - t₀))⁻¹ * ∫ p, w t₀ p s * GY p.2 s ∂μ =
        (1 / 2 : ℝ) * ∫ p, w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ ∂μ := by
      have hst := ibp_half_pi_snd b (fun u v ↦ AX u v) (fun u v ↦ CY u v) (fun u v ↦ AY u v)
        hAY_mul (Real.sqrt t₀) (Real.sqrt (1 - t₀)) (Real.sqrt_pos.mpr h1t₀_pos).ne' s
      rw [show (2 * Real.sqrt (1 - t₀))⁻¹ = (1 / 2 : ℝ) * (Real.sqrt (1 - t₀))⁻¹ by ring, mul_assoc]
      exact congr_arg _ hst
    have hint_C (C : S → S → ℝ) (s : S) : Integrable (fun p : (S → ℝ) × (S → ℝ) ↦
        w t₀ p s * C s s - ∑ τ : S, w t₀ p s * w t₀ p τ * C s τ) μ :=
      integrable_softmax_cov_diff μ (hcont_H t₀) C s
    have hX_sum : (2 * Real.sqrt t₀)⁻¹ * ∑ s : S, ∫ p, w t₀ p s * GX p.1 s ∂μ = (1 / 2 : ℝ) *
        ∑ s : S, ∫ p, w t₀ p s * CX s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CX s τ ∂μ := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ hX_ibp s
    have hY_sum : (2 * Real.sqrt (1 - t₀))⁻¹ * ∑ s : S, ∫ p, w t₀ p s * GY p.2 s ∂μ = (1 / 2 : ℝ) *
        ∑ s : S, ∫ p, w t₀ p s * CY s s - ∑ τ : S, w t₀ p s * w t₀ p τ * CY s τ ∂μ := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ hY_ibp s
    rw [hsplit, hX_sum, hY_sum, ← mul_sub]
    dsimp only [Φ']; congr 1
    rw [← integral_finsetSum Finset.univ fun s _ ↦ hint_C (fun u v ↦ CX u v) s,
      ← integral_finsetSum Finset.univ fun s _ ↦ hint_C (fun u v ↦ CY u v) s,
      ← integral_sub (integrable_finsetSum Finset.univ fun s _ ↦ hint_C (fun u v ↦ CX u v) s)
        (integrable_finsetSum Finset.univ fun s _ ↦ hint_C (fun u v ↦ CY u v) s)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Finset.sum_sub_distrib, mul_sub]; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hΦ_cont hΦ_deriv
  have hΦ'_nonneg : 0 ≤ Φ' c := by
    dsimp only [Φ']
    refine mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (integral_nonneg fun p ↦ ?_)
    have h1 : ∑ s : S, w c p s * (CX s s - CY s s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [CX, CY, hdiag s]
    have h2 : -∑ s : S, ∑ τ : S, w c p s * w c p τ * (CX s τ - CY s τ) =
        ∑ s : S, ∑ τ : S, w c p s * w c p τ * (CY s τ - CX s τ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [h1, zero_sub, h2]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun τ _ ↦
      mul_nonneg (mul_nonneg (softmax_pi_nonneg (H c) p s) (softmax_pi_nonneg (H c) p τ))
        (sub_nonneg.mpr (hcov s τ))
  have hΦ1 : Φ 1 = ∫ ω, Real.log (∑ s : S, Real.exp (b s + X ω s)) ∂P₁ := by
    rw [integral_logSumExp_eq_matMul b hX hEX hAX_sa hAX_sq]
    have h1 : Φ 1 = ∫ p : (S → ℝ) × (S → ℝ), Real.log (∑ s : S, Real.exp (b s + GX p.1 s)) ∂μ :=
      integral_congr_ae (.of_forall fun p ↦ by simp [H, GX])
    rw [h1, integral_prod_symm _ ((integrable_logSumExp_matMul_pi b AX).comp_fst μ₀)]
    simp only [integral_const, probReal_univ, one_smul]
  have hΦ0 : Φ 0 = ∫ ω, Real.log (∑ s : S, Real.exp (b s + Y ω s)) ∂P₂ := by
    rw [integral_logSumExp_eq_matMul b hY hEY hAY_sa hAY_sq]
    have h0 : Φ 0 = ∫ p : (S → ℝ) × (S → ℝ), Real.log (∑ s : S, Real.exp (b s + GY p.2 s)) ∂μ :=
      integral_congr_ae (.of_forall fun p ↦ by simp [H, GY])
    rw [h0, integral_prod _ ((integrable_logSumExp_matMul_pi b AY).comp_snd μ₀)]
    simp only [integral_const, probReal_univ, one_smul]
  rw [← hΦ1, ← hΦ0]
  have hdiff : Φ 1 - Φ 0 = Φ' c := by rw [hc_eq, sub_zero, div_one]
  linarith

end GaussianComparisonOrder

/-! ### Sub-Gaussian Concentration for Linear-Gaussian Log-Partition Functions -/

section LogPartitionConcentration

private lemma contDiff_logSumExp_euclidean {α S : Type*} [Fintype α]
    (s : Finset S) (hs : s.Nonempty) (b : S → ℝ) (w : S → α → ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ α ↦
      Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, x p * w σ p))) := by
  have hcoord (p : α) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ α ↦ x p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff
  have hsum : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ α ↦
      ∑ σ ∈ s, Real.exp (b σ + ∑ p : α, x p * w σ p)) :=
    ContDiff.sum fun σ _ ↦ ContDiff.exp (contDiff_const.add
      (ContDiff.sum fun p _ ↦ (hcoord p).mul contDiff_const))
  exact hsum.log fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs).ne'

private lemma norm_fderiv_logSumExp_euclidean_le {α S : Type*} [Fintype α]
    (s : Finset S) (hs : s.Nonempty) (b : S → ℝ) (w : S → α → ℝ)
    {V : ℝ} (hV : ∀ σ ∈ s, ∑ p : α, w σ p ^ 2 ≤ V)
    (x : EuclideanSpace ℝ α) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ α ↦
      Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, y p * w σ p))) x‖ ≤ Real.sqrt V := by
  let f : EuclideanSpace ℝ α → ℝ := fun y ↦
    Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, y p * w σ p))
  have hf_diff : DifferentiableAt ℝ f x :=
    (contDiff_logSumExp_euclidean s hs b w).differentiable one_ne_zero x
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg V) fun v ↦ ?_
  have hL : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hf_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ
  have hR : HasDerivAt (fun t : ℝ ↦ f (x + t • v))
      (∑ σ ∈ s, s.softmax (fun τ ↦ b τ + ∑ p : α, x p * w τ p) σ *
        ∑ p : α, v p * w σ p) 0 := by
    have heq : (fun t : ℝ ↦ f (x + t • v)) = fun t ↦ s.logSumExp
        (fun σ ↦ (b σ + ∑ p : α, x p * w σ p) + t * (∑ p : α, v p * w σ p)) := by
      ext t
      dsimp only [f]
      rw [Finset.logSumExp_def]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      rw [← add_assoc]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ mul_assoc t (v p) (w σ p)
    rw [heq]
    refine (hasDerivAt_logSumExp_comp hs
      (f := fun σ t ↦ (b σ + ∑ p : α, x p * w σ p) + t * (∑ p : α, v p * w σ p))
      (f' := fun σ ↦ ∑ p : α, v p * w σ p) (z := 0) fun σ _ ↦ by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ p : α, v p * w σ p)).const_add
          (b σ + ∑ p : α, x p * w σ p)).congr_deriv ?_
    simp only [zero_mul, add_zero]
  have hderiv : fderiv ℝ f x v =
      ∑ σ ∈ s, s.softmax (fun τ ↦ b τ + ∑ p : α, x p * w τ p) σ * ∑ p : α, v p * w σ p :=
    hL.unique hR
  let u : S → ℝ := s.softmax (fun τ ↦ b τ + ∑ p : α, x p * w τ p)
  let c : α → ℝ := fun p ↦ ∑ σ ∈ s, u σ * w σ p
  have hrew : fderiv ℝ f x v = ∑ p : α, v p * c p := by
    rw [hderiv]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hcs : |fderiv ℝ f x v| ≤
      Real.sqrt (∑ p : α, |v p| ^ 2) * Real.sqrt (∑ p : α, |c p| ^ 2) := by
    rw [hrew]
    calc |∑ p : α, v p * c p| ≤ ∑ p : α, |v p * c p| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : α, |v p| * |c p| := Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
      _ ≤ Real.sqrt (∑ p : α, |v p| ^ 2) * Real.sqrt (∑ p : α, |c p| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p ↦ |v p|) (fun p ↦ |c p|)
  have hv_norm : Real.sqrt (∑ p : α, |v p| ^ 2) = ‖v‖ := by
    rw [EuclideanSpace.norm_eq v]; simp [Real.norm_eq_abs]
  have hc_sq : ∑ p : α, |c p| ^ 2 ≤ V := by
    have hu0 : ∀ σ, 0 ≤ u σ := Finset.softmax_nonneg s _
    have hu1 : ∑ σ ∈ s, u σ = 1 := Finset.sum_softmax hs _
    have hpt (p : α) : |c p| ^ 2 ≤ ∑ σ ∈ s, u σ * w σ p ^ 2 := by
      rw [sq_abs]
      have hsq : c p ^ 2 = (∑ σ ∈ s, Real.sqrt (u σ) * (Real.sqrt (u σ) * w σ p)) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hu0 σ)]
      rw [hsq]
      have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun σ ↦ Real.sqrt (u σ)) (fun σ ↦ Real.sqrt (u σ) * w σ p)
      have h1 : ∑ σ ∈ s, Real.sqrt (u σ) ^ 2 = 1 := by
        simpa [Real.sq_sqrt (hu0 _)] using hu1
      have h2 : ∑ σ ∈ s, (Real.sqrt (u σ) * w σ p) ^ 2 = ∑ σ ∈ s, u σ * w σ p ^ 2 :=
        Finset.sum_congr rfl fun σ _ ↦ by rw [mul_pow, Real.sq_sqrt (hu0 _)]
      rw [h1, h2, one_mul] at hcauchy
      exact hcauchy
    calc ∑ p : α, |c p| ^ 2
        ≤ ∑ p : α, ∑ σ ∈ s, u σ * w σ p ^ 2 := Finset.sum_le_sum fun p _ ↦ hpt p
      _ = ∑ σ ∈ s, u σ * ∑ p : α, w σ p ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ σ ∈ s, u σ * V :=
          Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left (hV σ hσ) (hu0 σ)
      _ = V := by rw [← Finset.sum_mul, hu1, one_mul]
  have hc_norm : Real.sqrt (∑ p : α, |c p| ^ 2) ≤ Real.sqrt V := Real.sqrt_le_sqrt hc_sq
  rw [hv_norm] at hcs
  change |(fderiv ℝ f x) v| ≤ Real.sqrt V * ‖v‖
  rw [mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left hc_norm (norm_nonneg v))

/-- **Sub-Gaussian concentration for linear-Gaussian log-partition functions**: if
`Φ g = Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p, g p * w σ p))` on a nonempty finite set `s`
with `∀ σ ∈ s, ∑ p, w σ p ^ 2 ≤ V` (`0 ≤ V`), then `Φ - 𝔼[Φ]` is sub-Gaussian with variance
proxy `π ^ 2 / 4 * V` under `Measure.pi (fun _ ↦ gaussianReal 0 1)`. -/
theorem hasSubgaussianMGF_logSumExp_linear {α S : Type*} [Fintype α]
    (s : Finset S) (hs : s.Nonempty) (b : S → ℝ) (w : S → α → ℝ)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ σ ∈ s, ∑ p : α, w σ p ^ 2 ≤ V) :
    HasSubgaussianMGF
      (fun g : α → ℝ ↦ Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, g p * w σ p)) -
        ∫ g' : α → ℝ, Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, g' p * w σ p))
          ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1))
      (NNReal.pi ^ 2 / 4 * ⟨V, hV0⟩)
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let toE : (α → ℝ) → EuclideanSpace ℝ α := WithLp.toLp 2
  let Φ : (α → ℝ) → ℝ := fun g ↦ Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, g p * w σ p))
  let f : EuclideanSpace ℝ α → ℝ := fun x ↦
    Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, x p * w σ p))
  let K : ℝ≥0 := ⟨Real.sqrt V, Real.sqrt_nonneg V⟩
  have hf_cd : ContDiff ℝ 1 f := contDiff_logSumExp_euclidean s hs b w
  have hK : ∀ x : EuclideanSpace ℝ α, ‖fderiv ℝ f x‖ ≤ K :=
    norm_fderiv_logSumExp_euclidean_le s hs b w hV
  have hSG := TauCeti.Probability.hasSubgaussianMGF_stdGaussian_sub_integral hf_cd hK
  have hmap : μ₀.map toE = stdGaussian (EuclideanSpace ℝ α) := map_pi_eq_stdGaussian
  have htoE_cont : Continuous toE := by fun_prop
  have hint_eq : (∫ y : EuclideanSpace ℝ α, f y ∂stdGaussian (EuclideanSpace ℝ α)) =
      ∫ g : α → ℝ, Φ g ∂μ₀ := by
    rw [← hmap, integral_map htoE_cont.aemeasurable hf_cd.continuous.aestronglyMeasurable]
  rw [hint_eq, ← hmap] at hSG
  have hKsq : K ^ 2 = ⟨V, hV0⟩ := Subtype.ext (Real.sq_sqrt hV0)
  rw [← hKsq]
  exact hSG.of_map htoE_cont.aemeasurable

/-- **Two-sided Gaussian concentration tail bound for linear-Gaussian log-partition functions**:
under the hypotheses of `hasSubgaussianMGF_logSumExp_linear`, for every `ε ≥ 0`,
`ℙ(|Φ - 𝔼[Φ]| ≥ ε) ≤ 2 * exp (-2 * ε ^ 2 / (π ^ 2 * V))`. -/
theorem measureReal_abs_logSumExp_linear_sub_ge_le {α S : Type*} [Fintype α]
    (s : Finset S) (hs : s.Nonempty) (b : S → ℝ) (w : S → α → ℝ)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ σ ∈ s, ∑ p : α, w σ p ^ 2 ≤ V) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : α ↦ gaussianReal 0 1).real
        {g : α → ℝ | ε ≤ |Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, g p * w σ p)) -
          ∫ g' : α → ℝ, Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, g' p * w σ p))
            ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (Real.pi ^ 2 * V)) := by
  let μ₀ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let toE : (α → ℝ) → EuclideanSpace ℝ α := WithLp.toLp 2
  let Φ : (α → ℝ) → ℝ := fun g ↦ Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, g p * w σ p))
  let f : EuclideanSpace ℝ α → ℝ := fun x ↦
    Real.log (∑ σ ∈ s, Real.exp (b σ + ∑ p : α, x p * w σ p))
  let K : ℝ≥0 := ⟨Real.sqrt V, Real.sqrt_nonneg V⟩
  have hf_cd : ContDiff ℝ 1 f := contDiff_logSumExp_euclidean s hs b w
  have hK : ∀ x : EuclideanSpace ℝ α, ‖fderiv ℝ f x‖ ≤ K :=
    norm_fderiv_logSumExp_euclidean_le s hs b w hV
  have hTail := TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le hf_cd hK hε
  have hmap : μ₀.map toE = stdGaussian (EuclideanSpace ℝ α) := map_pi_eq_stdGaussian
  have htoE_cont : Continuous toE := by fun_prop
  have hf_eq : ∀ g : α → ℝ, f (toE g) = Φ g := fun _ ↦ rfl
  have hint_eq : (∫ y : EuclideanSpace ℝ α, f y ∂stdGaussian (EuclideanSpace ℝ α)) =
      ∫ g : α → ℝ, Φ g ∂μ₀ := by
    rw [← hmap, integral_map htoE_cont.aemeasurable hf_cd.continuous.aestronglyMeasurable]
  let m : ℝ := ∫ g : α → ℝ, Φ g ∂μ₀
  have hset_meas : MeasurableSet {x : EuclideanSpace ℝ α | ε ≤ |f x - m|} :=
    measurableSet_le measurable_const (hf_cd.continuous.sub continuous_const).abs.measurable
  have hpre : toE ⁻¹' {x : EuclideanSpace ℝ α | ε ≤ |f x - m|} = {g : α → ℝ | ε ≤ |Φ g - m|} := by
    ext g; simp [hf_eq]
  have hmeas_eq : μ₀.real {g : α → ℝ | ε ≤ |Φ g - m|} =
      (stdGaussian (EuclideanSpace ℝ α)).real {x : EuclideanSpace ℝ α | ε ≤ |f x - m|} := by
    rw [← hmap, Measure.real_def, Measure.real_def,
      Measure.map_apply htoE_cont.measurable hset_meas, hpre]
  have hKsq : ((K : ℝ) ^ 2) = V := Real.sq_sqrt hV0
  rw [hint_eq] at hTail
  change (stdGaussian (EuclideanSpace ℝ α)).real {x : EuclideanSpace ℝ α | ε ≤ |f x - m|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (Real.pi ^ 2 * (K : ℝ) ^ 2)) at hTail
  rwa [← hmeas_eq, hKsq] at hTail

end LogPartitionConcentration

end ProbabilityTheory
