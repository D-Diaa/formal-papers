module

public import PaperLib.Probability.CentralLimitTheorem.FiniteDimConvergence
public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Topology.Bases
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Finite-Index and Compact-Metric-Space Sudakov–Fernique Comparison with Drift

This module extends the finite-index Sudakov–Fernique Gaussian comparison inequality to processes
with deterministic drift, provides a finite linear Gaussian process constructor for
`ProbabilityTheory.IsCenteredGaussianProcess`, proves finite-marginal Sudakov–Fernique comparison
for abstract centered Gaussian processes, and establishes pathwise integrability and
Sudakov–Fernique comparison for almost-surely continuous centered Gaussian processes indexed by
compact metric spaces with deterministic continuous drift.

## Main declarations

* `ProbabilityTheory.integral_sup'_add_le_of_sq_sub_le_pi_gaussianReal`: finite-index
  Sudakov–Fernique comparison with deterministic drift on i.i.d. standard Gaussian coordinates.
* `ProbabilityTheory.IsCenteredGaussianProcess.of_linear_pi_gaussianReal`: finite linear
  Gaussian constructor for `ProbabilityTheory.IsCenteredGaussianProcess`.
* `ProbabilityTheory.integral_sup'_add_le_of_integral_sq_sub_le`: finite-marginal
  Sudakov–Fernique comparison with deterministic drift for abstract centered Gaussian processes.
* `ProbabilityTheory.integrable_iSup_add_of_continuous`: pathwise integrability of
  `⨆ t : T, a t + X t ω` for an a.s.-continuous centered Gaussian process on a compact metric
  space `T` with continuous drift `a`.
* `ProbabilityTheory.integral_iSup_add_le_of_integral_sq_sub_le`: compact-metric-space
  Sudakov–Fernique comparison with deterministic continuous drift.
* `ProbabilityTheory.exists_compact_sudakov_fernique_drift_witness`,
  `ProbabilityTheory.exists_compact_sudakov_fernique_sharpness_witness`: non-vacuity witness on
  `Set.Icc (0 : ℝ) 1` with non-zero drift and sharpness witness showing increment domination is
  necessary.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Finite-index Sudakov–Fernique comparison with deterministic drift -/

section FiniteDrift

private lemma continuous_sum_univ_csf {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private def softmaxCSF {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ i : I, Real.exp (β * z i))

private def softmaxWeightCSF {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  Real.exp (β * z i) / ∑ j : I, Real.exp (β * z j)

private lemma sum_exp_pos_csf {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    0 < ∑ i : I, Real.exp (β * z i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softmaxWeightCSF_nonneg {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i : I) : 0 ≤ softmaxWeightCSF β z i :=
  div_nonneg (Real.exp_pos _).le (sum_exp_pos_csf β z).le

private lemma softmaxWeightCSF_le_one {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i : I) : softmaxWeightCSF β z i ≤ 1 :=
  (div_le_one (sum_exp_pos_csf β z)).mpr (Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))

private lemma softmaxWeightCSF_mul_le_one {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i k : I) : softmaxWeightCSF β z i * softmaxWeightCSF β z k ≤ 1 :=
  (mul_le_of_le_one_left (softmaxWeightCSF_nonneg β z k) (softmaxWeightCSF_le_one β z i)).trans
    (softmaxWeightCSF_le_one β z k)

private lemma sum_softmaxWeightCSF {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    ∑ i : I, softmaxWeightCSF β z i = 1 := by
  simp only [softmaxWeightCSF, ← Finset.sum_div]; exact div_self (sum_exp_pos_csf β z).ne'

private lemma sup'_le_softmaxCSF {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (z : I → ℝ) : Finset.univ.sup' Finset.univ_nonempty z ≤ softmaxCSF β z := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hlog : β * z i₀ ≤ Real.log (∑ i : I, Real.exp (β * z i)) := by
    rw [← Real.log_exp (β * z i₀)]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
  rw [hi₀, softmaxCSF, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

private lemma softmaxCSF_le_sup'_add {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (z : I → ℝ) :
    softmaxCSF β z ≤ Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * Real.log (Fintype.card I) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hsum : ∑ i : I, Real.exp (β * z i) ≤ (Fintype.card I : ℝ) * Real.exp (β * M) := by
    calc ∑ i : I, Real.exp (β * z i) ≤ ∑ _ : I, Real.exp (β * M) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' z (Finset.mem_univ i)) hβ.le)
      _ = (Fintype.card I : ℝ) * Real.exp (β * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ i : I, Real.exp (β * z i)) ≤ Real.log (Fintype.card I) + β * M :=
    (Real.log_le_log (sum_exp_pos_csf β z) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [softmaxCSF]
  calc β⁻¹ * Real.log (∑ i : I, Real.exp (β * z i)) ≤ β⁻¹ * (Real.log (Fintype.card I) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card I) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

private lemma hasDerivAt_softmaxCSF {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ softmaxCSF β fun i ↦ f i s)
      (∑ i : I, softmaxWeightCSF β (fun j ↦ f j t) i * f' i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : I, Real.exp (β * f i s))
      (∑ i : I, Real.exp (β * f i t) * (β * f' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (Real.hasDerivAt_exp _).comp t ((hf i).const_mul β)
  have hlog := (hsum.log (sum_exp_pos_csf β (fun j ↦ f j t)).ne').const_mul β⁻¹
  have hval : β⁻¹ * ((∑ i : I, Real.exp (β * f i t) * (β * f' i)) /
        ∑ i : I, Real.exp (β * f i t)) =
      ∑ i : I, softmaxWeightCSF β (fun j ↦ f j t) i * f' i := by
    simp only [softmaxWeightCSF, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hβne : β ≠ 0 := hβ.ne'; field_simp
  exact hval ▸ hlog

private lemma hasDerivAt_softmaxWeightCSF {I : Type*} [Fintype I] [Nonempty I] (β : ℝ)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ j, HasDerivAt (f j) (f' j) t) (i : I) :
    HasDerivAt (fun s ↦ softmaxWeightCSF β (fun j ↦ f j s) i)
      (β * softmaxWeightCSF β (fun j ↦ f j t) i *
        (f' i - ∑ k : I, softmaxWeightCSF β (fun j ↦ f j t) k * f' k)) t := by
  have hnum : HasDerivAt (fun s ↦ Real.exp (β * f i s)) (Real.exp (β * f i t) * (β * f' i)) t :=
    (Real.hasDerivAt_exp _).comp t ((hf i).const_mul β)
  have hden : HasDerivAt (fun s ↦ ∑ k : I, Real.exp (β * f k s))
      (∑ k : I, Real.exp (β * f k t) * (β * f' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (Real.hasDerivAt_exp _).comp t ((hf k).const_mul β)
  have hS : ∑ k : I, Real.exp (β * f k t) ≠ 0 := (sum_exp_pos_csf β (fun j ↦ f j t)).ne'
  have hval : (Real.exp (β * f i t) * (β * f' i) * ∑ k : I, Real.exp (β * f k t) -
        Real.exp (β * f i t) * ∑ k : I, Real.exp (β * f k t) * (β * f' k)) /
        (∑ k : I, Real.exp (β * f k t)) ^ 2 =
      β * softmaxWeightCSF β (fun j ↦ f j t) i *
        (f' i - ∑ k : I, softmaxWeightCSF β (fun j ↦ f j t) k * f' k) := by
    rw [show ∑ k : I, Real.exp (β * f k t) * (β * f' k) =
        β * ∑ k : I, Real.exp (β * f k t) * f' k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, sub_div]
    simp only [softmaxWeightCSF, mul_sub]; congr 1
    · field_simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  exact hval ▸ hnum.fun_div hden hS

private lemma sum_weighted_sq_sub_identity_csf {I ι : Type*} [Fintype I] [Fintype ι]
    (w : I → ℝ) (hw : ∑ k : I, w k = 1) (C : I → ι → ℝ) :
    ∑ i : I, ∑ a : ι, C i a * (w i * C i a - ∑ k : I, w i * w k * C k a) =
      (1 / 2) * ∑ i : I, ∑ k : I, w i * w k * ∑ a : ι, (C i a - C k a) ^ 2 := by
  have hswap : ∑ i : I, ∑ k : I, w i * w k * ∑ a : ι, (C i a - C k a) ^ 2 =
      ∑ a : ι, ∑ i : I, ∑ k : I, w i * w k * (C i a - C k a) ^ 2 := by
    trans ∑ i : I, ∑ a : ι, ∑ k : I, w i * w k * (C i a - C k a) ^ 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp (i k : I) : w i * w k * (C i a - C k a) ^ 2 =
      (w i * w k * C i a ^ 2 + w i * w k * C k a ^ 2) - 2 * (w i * w k * C i a * C k a) := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : I, ∑ k : I, w i * w k * C i a ^ 2 = ∑ i : I, w i * C i a ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show ∑ k : I, w i * w k * C i a ^ 2 = w i * C i a ^ 2 * ∑ k : I, w k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hw, mul_one]
  have h2 : ∑ i : I, ∑ k : I, w i * w k * C k a ^ 2 = ∑ k : I, w k * C k a ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ∑ i : I, w i * w k * C k a ^ 2 = w k * C k a ^ 2 * ∑ i : I, w i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hw, mul_one]
  rw [h1, h2, show (1 / 2 : ℝ) * (∑ i : I, w i * C i a ^ 2 + ∑ k : I, w k * C k a ^ 2 -
      2 * ∑ i : I, ∑ k : I, w i * w k * C i a * C k a) =
      ∑ i : I, w i * C i a ^ 2 - ∑ i : I, ∑ k : I, w i * w k * C i a * C k a by ring,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)

private lemma integrable_abs_eval_pi_gaussianReal_csf {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal_csf {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal_csf a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma abs_softmaxWeightCSF_sub_sum_le {I : Type*} [Fintype I] [Nonempty I]
    (β : ℝ) (z : I → ℝ) (i : I) (c : I → ℝ) :
    |softmaxWeightCSF β z i * c i -
        ∑ k : I, softmaxWeightCSF β z i * softmaxWeightCSF β z k * c k| ≤
      |c i| + ∑ k : I, |c k| := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg β z i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeightCSF_le_one β z i)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg β z i),
      abs_of_nonneg (softmaxWeightCSF_nonneg β z k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeightCSF_mul_le_one β z i k)

private lemma abs_unit_comb_le_csf {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma integral_softmaxCSF_ibp_factor {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (y : I → ℝ) (s β : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : I, ∑ a : ι, C i a * (g a * softmaxWeightCSF β (Z g) i)) ∂μ =
      ∫ g, (1 / 2) * s * β * ∑ i : I, ∑ k : I,
        softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k *
          ∑ a : ι, (C i a - C k a) ^ 2 ∂μ := by
  classical
  intro μ Z
  have hw_cont (i : I) : Continuous (fun g : ι → ℝ ↦ softmaxWeightCSF β (Z g) i) :=
    (by dsimp [Z]; fun_prop : Continuous fun g ↦ Real.exp (β * Z g i)).div
      (by dsimp [Z]; fun_prop) fun g ↦ (sum_exp_pos_csf _ _).ne'
  have hfib (i : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * (g a * softmaxWeightCSF β (Z g) i)) μ :=
    ((integrable_abs_eval_pi_gaussianReal_csf a).mono'
      ((continuous_apply a).mul (hw_cont i)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeightCSF_le_one _ _ _))).const_mul _
  have haux_cont (a : ι) (i : I) (c : ℝ) :
      Continuous (fun g : ι → ℝ ↦ c * (softmaxWeightCSF β (Z g) i * C i a -
        ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a)) :=
    continuous_const.mul (((hw_cont i).mul continuous_const).sub
      (continuous_sum_univ_csf fun k ↦ ((hw_cont i).mul (hw_cont k)).mul continuous_const))
  have haux_int (a : ι) (i : I) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦ c * (softmaxWeightCSF β (Z g) i * C i a -
        ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a)) μ :=
    (integrable_const (|c| * (|C i a| + ∑ k : I, |C k a|))).mono'
      (haux_cont a i c).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_softmaxWeightCSF_sub_sum_le β (Z g) i (fun k ↦ C k a)) (abs_nonneg _))
  have hIBP (i : I) (a : ι) : ∫ g, g a * softmaxWeightCSF β (Z g) i ∂μ =
      ∫ g, (s * β) * (softmaxWeightCSF β (Z g) i * C i a -
        ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a) ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 1) (B := |s * β| * (|C i a| + ∑ k : I, |C k a|))
      (hw_cont i) (haux_cont a i (s * β))
      (fun g ↦ by
        rw [abs_of_nonneg (softmaxWeightCSF_nonneg _ _ _)]
        exact softmaxWeightCSF_le_one _ _ _)
      (fun g ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_softmaxWeightCSF_sub_sum_le β (Z g) i (fun k ↦ C k a)) (abs_nonneg _))
      (fun g t ↦ ?_)
    have hZ_der (j : I) :
        HasDerivAt (fun u ↦ Z (Function.update g a u) j) (s * C j a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
          C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
      exact (hsum.const_mul s).add_const (y j)
    convert hasDerivAt_softmaxWeightCSF β hZ_der i using 1; simp only [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦ hfib i a]
  calc ∑ i : I, ∫ g, ∑ a : ι, C i a * (g a * softmaxWeightCSF β (Z g) i) ∂μ
      = ∑ i : I, ∑ a : ι, ∫ g, (s * β * C i a) * (softmaxWeightCSF β (Z g) i * C i a -
          ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i a, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    _ = ∫ g, ∑ i : I, ∑ a : ι, (s * β * C i a) * (softmaxWeightCSF β (Z g) i * C i a -
          ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i (s * β * C i a)]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ haux_int a i (s * β * C i a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only
        rw [show ∑ i : I, ∑ a : ι, (s * β * C i a) * (softmaxWeightCSF β (Z g) i * C i a -
              ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a) =
            (s * β) * ∑ i : I, ∑ a : ι, C i a * (softmaxWeightCSF β (Z g) i * C i a -
              ∑ k : I, softmaxWeightCSF β (Z g) i * softmaxWeightCSF β (Z g) k * C k a) by
            simp only [Finset.mul_sum, mul_assoc],
          sum_weighted_sq_sub_identity_csf
            (softmaxWeightCSF β (Z g)) (sum_softmaxWeightCSF _ _) C]; ring)

private lemma integral_softmaxCSF_add_le_of_sq_sub_le
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ) (d : I → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2)
    {β : ℝ} (hβ : 0 < β) :
    ∫ g, softmaxCSF β (fun i ↦ d i + ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, softmaxCSF β (fun i ↦ d i + ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2 + d i
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, softmaxCSF β (Z θ p) ∂(μ₁.prod μ₂)
  have hsoft_cont (θ : ℝ) : Continuous (fun p ↦ softmaxCSF β (Z θ p)) :=
    continuous_const.mul (Continuous.log (by dsimp [Z, X, Y]; fun_prop)
      fun p ↦ (sum_exp_pos_csf _ _).ne')
  have hw_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ softmaxWeightCSF β (Z θ p) i) :=
    (by dsimp [Z, X, Y]; fun_prop : Continuous fun p ↦ Real.exp (β * Z θ p i)).div
      (by dsimp [Z, X, Y]; fun_prop) fun p ↦ (sum_exp_pos_csf _ _).ne'
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, (|X i p.1| + |Y i p.2| + |d i|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (((integrable_abs_linear_pi_gaussianReal_csf (A i)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal_csf (B i)).comp_snd (μ := μ₁))).add
        (integrable_const |d i|)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ softmaxCSF β (Z θ p)) (μ₁.prod μ₂) := by
    have hC : 0 ≤ β⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    refine (hbound_int.add (integrable_const (β⁻¹ * Real.log (Fintype.card I)))).mono'
      (hsoft_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p)
    have hM : |Finset.univ.sup' Finset.univ_nonempty (Z θ p)| ≤
        ∑ i : I, (|X i p.1| + |Y i p.2| + |d i|) := by
      rw [hi₀]
      have habs : |Real.cos θ * X i₀ p.1 + Real.sin θ * Y i₀ p.2 + d i₀| ≤
          |X i₀ p.1| + |Y i₀ p.2| + |d i₀| :=
        (abs_add_le _ _).trans
          (add_le_add
            (abs_unit_comb_le_csf (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)) le_rfl)
      exact habs.trans (Finset.single_le_sum (f := fun i ↦ |X i p.1| + |Y i p.2| + |d i|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i₀))
    constructor <;> linarith [sup'_le_softmaxCSF hβ (Z θ p), softmaxCSF_le_sup'_add hβ (Z θ p),
      (abs_le.mp hM).1, (abs_le.mp hM).2]
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, softmaxWeightCSF β (Z θ p) i * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_sum_univ_csf fun i ↦ (hw_cont θ i).mul (by dsimp [X, Y]; fun_prop)
    have hdom_der : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, (|X i p.1| + |Y i p.2|)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        ((integrable_abs_linear_pi_gaussianReal_csf (A i)).comp_fst (ν := μ₂)).add
          ((integrable_abs_linear_pi_gaussianReal_csf (B i)).comp_snd (μ := μ₁))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsoft_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hdom_der
      (ae_of_all _ fun p t _ ↦ hasDerivAt_softmaxCSF hβ fun i ↦
        (((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i p.2))).add_const (d i))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg β (Z t p) i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (softmaxWeightCSF_le_one β (Z t p) i)).trans
      (abs_unit_comb_le_csf (by rw [abs_neg]; exact Real.abs_sin_le_one t)
        (Real.abs_cos_le_one t))
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    have hquad_int (c : I → I → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeightCSF β (Z θ p) i * softmaxWeightCSF β (Z θ p) k * c i k) (μ₁.prod μ₂) := by
      refine (integrable_const (|(1 / 2) * Real.sin θ * Real.cos θ * β| *
        ∑ i : I, ∑ k : I, |c i k|)).mono'
        (continuous_const.mul (continuous_sum_univ_csf fun i ↦ continuous_sum_univ_csf fun k ↦
          ((hw_cont θ i).mul (hw_cont θ k)).mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun k _ ↦ ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg _ _ _),
        abs_of_nonneg (softmaxWeightCSF_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeightCSF_mul_le_one _ _ _ _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * softmaxWeightCSF β (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (((integrable_abs_eval_pi_gaussianReal_csf b).comp_snd (μ := μ₁)).mono'
          (((continuous_apply b).comp continuous_snd).mul (hw_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg _ _ _)]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (softmaxWeightCSF_le_one _ _ _))).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * softmaxWeightCSF β (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        (((integrable_abs_eval_pi_gaussianReal_csf a).comp_fst (ν := μ₂)).mono'
          (((continuous_apply a).comp continuous_fst).mul (hw_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeightCSF_nonneg _ _ _)]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (softmaxWeightCSF_le_one _ _ _))).const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * softmaxWeightCSF β (Z θ p) i)) -
        Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * softmaxWeightCSF β (Z θ p) i) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂,
          B i b * (p.2 b * softmaxWeightCSF β (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeightCSF β (Z θ p) i * softmaxWeightCSF β (Z θ p) k *
            ∑ b : ι₂, (B i b - B k b) ^ 2 ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hquad_int fun i k ↦ ∑ b : ι₂, (B i b - B k b) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_softmaxCSF_ibp_factor
        B (fun j ↦ Real.cos θ * X j g + d j) (Real.sin θ) β
      have hZeq (h : ι₂ → ℝ) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) + (Real.cos θ * X j g + d j)) =
            Z θ (g, h) := by
        funext j; simp only [Z, Y]; ring
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁,
          A i a * (p.1 a * softmaxWeightCSF β (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeightCSF β (Z θ p) i * softmaxWeightCSF β (Z θ p) k *
            ∑ a : ι₁, (A i a - A k a) ^ 2 ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int fun i k ↦ ∑ a : ι₁, (A i a - A k a) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_softmaxCSF_ibp_factor
        A (fun j ↦ Real.sin θ * Y j h + d j) (Real.cos θ) β
      have hZeq (g : ι₁ → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) + (Real.sin θ * Y j h + d j)) =
            Z θ (g, h) := by
        funext j; simp only [Z, X]; ring
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int fun i k ↦ ∑ b : ι₂, (B i b - B k b) ^ 2)
        (hquad_int fun i k ↦ ∑ a : ι₁, (A i a - A k a) ^ 2)]
    refine integral_nonneg fun p ↦ ?_; change 0 ≤ _ - _; rw [sub_nonneg]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hcomp i k)
        (mul_nonneg (softmaxWeightCSF_nonneg _ _ _) (softmaxWeightCSF_nonneg _ _ _)))
      (by positivity)
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, softmaxCSF β (fun i ↦ d i + X i g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z, add_comm] using hF_int 0)]; simp [integral_const, add_comm]
  have hφpi : φ (Real.pi / 2) = ∫ h, softmaxCSF β (fun i ↦ d i + Y i h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z, add_comm] using hF_int (Real.pi / 2))]
    simp [integral_const, add_comm]
  rwa [hφ0, hφpi] at h0le

private lemma integrable_sup'_add_linear_pi_gaussianReal
    {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι] (C : I → ι → ℝ) (d : I → ℝ) :
    Integrable
      (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ a : ι, C i a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_const |d i|).add (integrable_abs_linear_pi_gaussianReal_csf (C i))).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ d i + ∑ a : ι, C i a * x a)
  rw [hi₀]
  exact (abs_add_le _ _).trans (Finset.single_le_sum (f := fun i ↦ |d i| + |∑ a : ι, C i a * x a|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀))

private lemma integrable_softmaxCSF_add_linear_pi_gaussianReal
    {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (d : I → ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ softmaxCSF β fun i ↦ d i + ∑ a : ι, C i a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hc : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  refine (((integrable_sup'_add_linear_pi_gaussianReal C d).abs).add
      (integrable_const (β⁻¹ * Real.log (Fintype.card I)))).mono'
    (continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦
      (sum_exp_pos_csf _ _).ne')).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> linarith [sup'_le_softmaxCSF hβ (fun i ↦ d i + ∑ a : ι, C i a * x a),
    softmaxCSF_le_sup'_add hβ (fun i ↦ d i + ∑ a : ι, C i a * x a),
    neg_abs_le (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ a : ι, C i a * x a),
    le_abs_self (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ a : ι, C i a * x a),
    mul_nonneg (inv_nonneg.mpr hβ.le) hc]

/-- **Sudakov–Fernique Gaussian comparison theorem with deterministic drift (finite index set).**
If every pair `(i, j)` satisfies `∑ a, (A i a - A j a) ^ 2 ≤ ∑ b, (B i b - B j b) ^ 2`, then for
any deterministic drift `d : I → ℝ`,
`𝔼[sup_i (d i + ∑_a A i a g_a)] ≤ 𝔼[sup_i (d i + ∑_b B i b h_b)]`. -/
theorem integral_sup'_add_le_of_sq_sub_le_pi_gaussianReal
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ) (d : I → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hsupX_int := integrable_sup'_add_linear_pi_gaussianReal A d
  have hsupY_int := integrable_sup'_add_linear_pi_gaussianReal B d
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := Real.log (Fintype.card I)
  have hc : 0 ≤ c := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  set β : ℝ := (c + 1) / ε; have hβ : 0 < β := div_pos (by linarith) hε
  have h1 := integral_mono hsupX_int (integrable_softmaxCSF_add_linear_pi_gaussianReal A d hβ)
    fun _ ↦ sup'_le_softmaxCSF hβ _
  have h2 : ∫ h, softmaxCSF β (fun i ↦ d i + ∑ b : ι₂, B i b * h b) ∂μ₂ ≤
      (∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ b : ι₂, B i b * h b) ∂μ₂) +
        β⁻¹ * c := by
    calc ∫ h, softmaxCSF β (fun i ↦ d i + ∑ b : ι₂, B i b * h b) ∂μ₂
        ≤ ∫ h, ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ b : ι₂, B i b * h b) +
            β⁻¹ * c) ∂μ₂ := integral_mono (integrable_softmaxCSF_add_linear_pi_gaussianReal B d hβ)
          (hsupY_int.add (integrable_const _)) fun _ ↦ softmaxCSF_le_sup'_add hβ _
      _ = _ := by
          rw [integral_add hsupY_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hβc : β⁻¹ * c ≤ ε := by
    rw [show β⁻¹ * c = ε * (c / (c + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_softmaxCSF_add_le_of_sq_sub_le A B d hcomp hβ]

end FiniteDrift

/-! ### 2. Linear centered Gaussian processes and finite-marginal representation -/

section CenteredGaussianProcess

namespace IsCenteredGaussianProcess

/-- **Finite-dimensional linear Gaussian process constructor.** Any process of the form
`X t ω = ∑ a : ι, φ t a * ω a` on `(ι → ℝ, Measure.pi fun _ : ι ↦ gaussianReal 0 1)` with
finite `ι` is a centered Gaussian process. -/
theorem of_linear_pi_gaussianReal {T ι : Type*} [Fintype ι] (φ : T → ι → ℝ) :
    IsCenteredGaussianProcess
      (fun (t : T) (ω : ι → ℝ) ↦ ∑ a : ι, φ t a * ω a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  rw [isCenteredGaussianProcess_iff]
  refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_⟩
  · have hLp : HasGaussianLaw (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) γ :=
      ⟨(WithLp.measurable_toLp 2 _).aemeasurable, by rw [map_pi_eq_stdGaussian]; infer_instance⟩
    let L : EuclideanSpace ℝ ι →L[ℝ] (I → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x i ↦ ∑ a : ι, φ i a * x.ofLp a
          map_add' := fun x y ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            ext i
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring }
    exact hLp.map L
  · have hint (a : ι) : Integrable (fun ω : ι → ℝ ↦ φ t a * ω a) γ :=
      ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
        (IsGaussian.integrable_id (μ := gaussianReal 0 1)).aestronglyMeasurable).mpr
        IsGaussian.integrable_id |>.const_mul (φ t a)
    have heval (a : ι) : ∫ ω : ι → ℝ, ω a ∂γ = 0 := by
      have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a
      have h := integral_map (μ := γ) hmp.measurable.aemeasurable
        (f := (id : ℝ → ℝ)) continuous_id.aestronglyMeasurable
      rw [hmp.map_eq] at h
      simpa [integral_id_gaussianReal] using h.symm
    refine ⟨integrable_finsetSum Finset.univ fun a _ ↦ hint a, ?_⟩
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint a]
    simp_rw [integral_const_mul, heval, mul_zero, Finset.sum_const_zero]

end IsCenteredGaussianProcess

private lemma hasGaussianLaw_fintype_csf
    {T Ω : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ} {μ : Measure Ω}
    (hX : IsCenteredGaussianProcess X μ) {I : Type*} [Finite I] (t : I → T) :
    HasGaussianLaw (fun ω (i : I) ↦ X (t i) ω) μ := by
  classical
  have := Fintype.ofFinite I
  let J : Finset T := Finset.univ.image t
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f i ↦ f ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomp : L ∘ (fun ω (s : J) ↦ X s.1 ω) = fun ω (i : I) ↦ X (t i) ω := by
    ext ω i; rfl
  rw [← hcomp]
  exact (hX.isGaussianProcess.hasGaussianLaw J).map L

private lemma exists_matrix_map_eq_pi_gaussianReal
    {T Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsCenteredGaussianProcess X μ) {I : Type*} [Fintype I] (t : I → T) :
    ∃ A : Matrix I I ℝ,
      (∀ i j : I, ∑ a : I, (A i a - A j a) ^ 2 = ∫ ω, (X (t i) ω - X (t j) ω) ^ 2 ∂μ) ∧
      (∀ i : I, ∑ a : I, A i a ^ 2 = ∫ ω, X (t i) ω ^ 2 ∂μ) ∧
      μ.map (fun ω ↦ WithLp.toLp 2 fun i : I ↦ X (t i) ω) =
        (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
          (fun g ↦ WithLp.toLp 2 fun i : I ↦ ∑ a : I, A i a * g a) := by
  classical
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hX_mem (i : I) : MemLp (X (t i)) 2 μ := hX.memLp_two (t i)
  have hX_int_mul (i j : I) : Integrable (fun ω ↦ X (t i) ω * X (t j) ω) μ :=
    (hX_mem i).integrable_mul (hX_mem j)
  let C : Matrix I I ℝ := Matrix.of fun i j ↦ ∫ ω, X (t i) ω * X (t j) ω ∂μ
  have hC_herm : C.IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by simp only [star_trivial, Matrix.of_apply, C, mul_comm]
  have hC_nonneg (c : I → ℝ) : 0 ≤ star c ⬝ᵥ (C *ᵥ c) := by
    have hint (i j : I) : Integrable (fun ω ↦ c i * c j * (X (t i) ω * X (t j) ω)) μ :=
      (hX_int_mul i j).const_mul _
    have hpt (ω : Ω) : (∑ i : I, c i * X (t i) ω) ^ 2 =
        ∑ i : I, ∑ j : I, c i * c j * (X (t i) ω * X (t j) ω) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_eq : star c ⬝ᵥ (C *ᵥ c) = ∫ ω, (∑ i : I, c i * X (t i) ω) ^ 2 ∂μ := by
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, C]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; ring
    rw [hsum_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hC : C.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hC_herm hC_nonneg
  let A : Matrix I I ℝ := CFC.sqrt C
  have hsym : A.conjTranspose = A :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
  have hAA : A * Aᵀ = C := by
    dsimp only [A]; rw [hsym, CFC.sqrt_mul_sqrt_self C hC.nonneg]
  have hdot (i j : I) : ∑ a : I, A i a * A j a = ∫ ω, X (t i) ω * X (t j) ω ∂μ := by
    have h1 : ∑ a : I, A i a * A j a = (A * Aᵀ) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hAA]; rfl
  refine ⟨A, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hexp (a : I) : (A i a - A j a) ^ 2 =
        A i a * A i a - 2 * (A i a * A j a) + A j a * A j a := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdot]
    have hint_eq : ∫ ω, (X (t i) ω - X (t j) ω) ^ 2 ∂μ =
        ∫ ω, X (t i) ω * X (t i) ω ∂μ - 2 * ∫ ω, X (t i) ω * X (t j) ω ∂μ +
          ∫ ω, X (t j) ω * X (t j) ω ∂μ := by
      calc ∫ ω, (X (t i) ω - X (t j) ω) ^ 2 ∂μ
          = ∫ ω, (X (t i) ω * X (t i) ω - 2 * (X (t i) ω * X (t j) ω)) +
              X (t j) ω * X (t j) ω ∂μ :=
            integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
        _ = ∫ ω, (X (t i) ω * X (t i) ω - 2 * (X (t i) ω * X (t j) ω)) ∂μ +
              ∫ ω, X (t j) ω * X (t j) ω ∂μ :=
            integral_add ((hX_int_mul i i).sub ((hX_int_mul i j).const_mul 2)) (hX_int_mul j j)
        _ = _ := by
            rw [integral_sub (hX_int_mul i i) ((hX_int_mul i j).const_mul 2), integral_const_mul]
    rw [hint_eq]
  · simpa [sq] using hdot i i
  · set γ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
    let φX : Ω → EuclideanSpace ℝ I := fun ω ↦ WithLp.toLp 2 fun i : I ↦ X (t i) ω
    let φG : (I → ℝ) → EuclideanSpace ℝ I := fun g ↦ WithLp.toLp 2 fun i : I ↦ ∑ a : I, A i a * g a
    have hGaussX : HasGaussianLaw φX μ := (hasGaussianLaw_fintype_csf hX t).toLp_pi 2
    have : IsGaussian (μ.map φX) := hGaussX.isGaussian_map
    have hmapG : γ.map φG = multivariateGaussian 0 C := by
      have hcomp : φG = (fun x : EuclideanSpace ℝ I ↦ 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ∘
          WithLp.toLp 2 := by
        ext g i; simp [φG, Matrix.mulVec, dotProduct]
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
      rfl
    rw [hmapG]
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      change ∫ x : EuclideanSpace ℝ I, id x ∂(μ.map φX) = 0
      rw [integral_map hGaussX.aemeasurable continuous_id.aestronglyMeasurable]
      ext i
      simp only [id_eq, PiLp.zero_apply]
      rw [eval_integral_piLp (q := 2) (fun j ↦ hX.integrable (t j)) i]
      exact hX.integral_eq_zero (t i)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j ↦ ?_
      set b := (EuclideanSpace.basisFun I ℝ).toBasis
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hC,
        covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)) hGaussX.aemeasurable]
      have hproj (k : I) :
          (fun u : EuclideanSpace ℝ I ↦ ⟪b k, u⟫) ∘ φX = X (t k) := by
        ext ω; simp [b, φX, PiLp.inner_apply]
      have hbi : (b i).ofLp ⬝ᵥ C *ᵥ (b j).ofLp = C i j := by
        simp [b, EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]
      rw [hproj i, hproj j, hbi, covariance_eq_sub (hX_mem i) (hX_mem j),
        hX.integral_eq_zero (t i), hX.integral_eq_zero (t j)]
      simp [C]

end CenteredGaussianProcess

/-! ### 3. Finite-marginal Sudakov–Fernique for abstract centered Gaussian processes -/

section AbstractFiniteComparison

/-- **Sudakov–Fernique Gaussian comparison theorem with drift for abstract centered Gaussian
processes (finite marginals).** If `X` and `Y` are centered Gaussian processes satisfying
`𝔼[(X (t i) - X (t j))²] ≤ 𝔼[(Y (t i) - Y (t j))²]` for all `i, j : I`, then for any
deterministic drift `d : I → ℝ`,
`𝔼[sup_{i ∈ I} (d i + X (t i))] ≤ 𝔼[sup_{i ∈ I} (d i + Y (t i))]`. -/
theorem integral_sup'_add_le_of_integral_sq_sub_le
    {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : T → Ω₁ → ℝ} {Y : T → Ω₂ → ℝ}
    (hX : IsCenteredGaussianProcess X μ₁) (hY : IsCenteredGaussianProcess Y μ₂)
    {I : Type*} [Fintype I] [Nonempty I] (t : I → T) (d : I → ℝ)
    (hcomp : ∀ i j : I,
      ∫ ω, (X (t i) ω - X (t j) ω) ^ 2 ∂μ₁ ≤ ∫ ω, (Y (t i) ω - Y (t j) ω) ^ 2 ∂μ₂) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + X (t i) ω) ∂μ₁ ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + Y (t i) ω) ∂μ₂ := by
  obtain ⟨A, hA_sq, _, hA_map⟩ := exists_matrix_map_eq_pi_gaussianReal hX t
  obtain ⟨B, hB_sq, _, hB_map⟩ := exists_matrix_map_eq_pi_gaussianReal hY t
  set γ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  let F : EuclideanSpace ℝ I → ℝ :=
    fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + u.ofLp i
  have hF_cont : Continuous F :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
  have hX_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : I ↦ X (t i) ω) μ₁ :=
    (hasGaussianLaw_fintype_csf hX t).toLp_pi 2 |>.aemeasurable
  have hY_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : I ↦ Y (t i) ω) μ₂ :=
    (hasGaussianLaw_fintype_csf hY t).toLp_pi 2 |>.aemeasurable
  have hG_meas : AEMeasurable (fun g : I → ℝ ↦ WithLp.toLp 2 fun i : I ↦ ∑ a : I, A i a * g a) γ :=
    (by fun_prop : Continuous _).aemeasurable
  have hH_meas : AEMeasurable (fun h : I → ℝ ↦ WithLp.toLp 2 fun i : I ↦ ∑ b : I, B i b * h b) γ :=
    (by fun_prop : Continuous _).aemeasurable
  have hEX : ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + X (t i) ω) ∂μ₁ =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ a : I, A i a * g a) ∂γ := by
    calc ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + X (t i) ω) ∂μ₁
        = ∫ u, F u ∂(μ₁.map fun ω ↦ WithLp.toLp 2 fun i : I ↦ X (t i) ω) :=
          (integral_map hX_meas hF_cont.aestronglyMeasurable).symm
      _ = ∫ u, F u ∂(γ.map fun g ↦ WithLp.toLp 2 fun i : I ↦ ∑ a : I, A i a * g a) := by
          rw [hA_map]
      _ = ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ a : I, A i a * g a) ∂γ :=
          integral_map hG_meas hF_cont.aestronglyMeasurable
  have hEY : ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + Y (t i) ω) ∂μ₂ =
      ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ b : I, B i b * h b) ∂γ := by
    calc ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + Y (t i) ω) ∂μ₂
        = ∫ u, F u ∂(μ₂.map fun ω ↦ WithLp.toLp 2 fun i : I ↦ Y (t i) ω) :=
          (integral_map hY_meas hF_cont.aestronglyMeasurable).symm
      _ = ∫ u, F u ∂(γ.map fun h ↦ WithLp.toLp 2 fun i : I ↦ ∑ b : I, B i b * h b) := by
          rw [hB_map]
      _ = ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ d i + ∑ b : I, B i b * h b) ∂γ :=
          integral_map hH_meas hF_cont.aestronglyMeasurable
  rw [hEX, hEY]
  exact integral_sup'_add_le_of_sq_sub_le_pi_gaussianReal (fun i a ↦ A i a) (fun i b ↦ B i b) d
    fun i j ↦ (hA_sq i j).trans_le ((hcomp i j).trans_eq (hB_sq i j).symm)

end AbstractFiniteComparison

/-! ### 4. Compact-metric-space a.s.-continuous Sudakov–Fernique comparison -/

section CompactMetricComparison

private lemma measureReal_gaussianReal_zero_one_Ioi_one_pos :
    0 < (gaussianReal 0 1).real (Set.Ioi (1 : ℝ)) := by
  rw [Measure.real_def]
  have h2 : (2 : ℝ) ∈ (gaussianReal 0 1).support := by
    simp [TauCeti.Probability.support_gaussianReal]
  exact ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall 2).mp h2 (Set.Ioi 1) (isOpen_Ioi.mem_nhds one_lt_two)).ne'
    (measure_ne_top _ _)

private lemma exists_bdd_integral_sq_denseSeq
    {T Ω : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsCenteredGaussianProcess X μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, ∫ ω, X (TopologicalSpace.denseSeq T k) ω ^ 2 ∂μ ≤ M := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  set t : ℕ → T := TopologicalSpace.denseSeq T
  set p₀ : ℝ := (gaussianReal 0 1).real (Set.Ioi (1 : ℝ))
  have hp₀ : 0 < p₀ := measureReal_gaussianReal_zero_one_Ioi_one_pos
  let Z : ℕ → Ω → ℝ := fun k ↦ (hX.hasGaussianLaw_eval (t k)).aemeasurable.mk (X (t k))
  have hZ_meas (k : ℕ) : Measurable (Z k) :=
    (hX.hasGaussianLaw_eval (t k)).aemeasurable.measurable_mk
  have hZ_ae (k : ℕ) : X (t k) =ᵐ[μ] Z k :=
    (hX.hasGaussianLaw_eval (t k)).aemeasurable.ae_eq_mk
  let E : ℕ → Set Ω := fun n ↦ {ω | ∀ k : ℕ, |Z k ω| ≤ n}
  have hE_meas (n : ℕ) : MeasurableSet (E n) := by
    convert MeasurableSet.iInter fun k ↦
      measurableSet_le (f := fun ω ↦ |Z k ω|) (g := fun _ ↦ (n : ℝ))
        (continuous_abs.measurable.comp (hZ_meas k)) measurable_const
    ext ω; simp [E]
  have hE_mono : Monotone E := fun m n hmn ω hω k ↦ (hω k).trans (Nat.cast_le.mpr hmn)
  have hE_univ : ∀ᵐ ω ∂μ, ω ∈ ⋃ n : ℕ, E n := by
    filter_upwards [hcont, ae_all_iff.2 hZ_ae] with ω hω_cont hω_eq
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hω_cont.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    refine Set.mem_iUnion.mpr ⟨n, fun k ↦ ?_⟩
    rw [← hω_eq k, ← Real.norm_eq_abs]
    exact (hC (t k) (Set.mem_univ _)).trans hn
  have hE_lim : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 1) := by
    have hμ_union : μ (⋃ n : ℕ, E n) = 1 :=
      (measure_congr (Filter.eventuallyEqSet_univ.mpr hE_univ)).trans measure_univ
    have hlim := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (hμ_union ▸ tendsto_measure_iUnion_atTop (μ := μ) hE_mono)
    rw [ENNReal.toReal_one] at hlim
    simpa only [Function.comp_def, Measure.real_def] using hlim
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.1 hE_lim).1 (1 - p₀ / 2) (by linarith)).exists
  refine ⟨(n₀ : ℝ) ^ 2, sq_nonneg _, fun k ↦ ?_⟩
  set σ : ℝ := √(∫ ω, X (t k) ω ^ 2 ∂μ)
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = ∫ ω, X (t k) ω ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  suffices hσ_le : σ ≤ n₀ by
    rw [← hσ_sq]; exact pow_le_pow_left₀ hσ_nonneg hσ_le 2
  by_contra! hn₀_lt
  have hσ_pos : 0 < σ := lt_of_le_of_lt (Nat.cast_nonneg n₀) hn₀_lt
  have hsub_E : {ω | (n₀ : ℝ) < |Z k ω|} ⊆ (E n₀)ᶜ := fun ω hω hE ↦
    not_le_of_gt hω (hE k)
  have hle_half : μ.real {ω | (n₀ : ℝ) < |Z k ω|} ≤ p₀ / 2 := by
    calc μ.real {ω | (n₀ : ℝ) < |Z k ω|}
        ≤ μ.real (E n₀)ᶜ := measureReal_mono hsub_E (measure_ne_top μ _)
      _ = 1 - μ.real (E n₀) := by rw [measureReal_compl (hE_meas n₀), probReal_univ]
      _ ≤ p₀ / 2 := by linarith
  have hlaw : μ.map (X (t k)) = (gaussianReal 0 1).map (fun x : ℝ ↦ σ * x) := by
    have hvar : Var[X (t k); μ] = σ ^ 2 := by
      rw [variance_eq_sub (hX.memLp_two (t k)), hX.integral_eq_zero (t k), zero_pow two_ne_zero,
        sub_zero, hσ_sq]
      simp only [Pi.pow_apply]
    rw [(hX.hasGaussianLaw_eval (t k)).map_eq_gaussianReal, hX.integral_eq_zero (t k), hvar,
      gaussianReal_map_const_mul]
    congr 1; · simp
    · apply NNReal.eq; simp [Real.coe_toNNReal _ (sq_nonneg σ), mul_comm]
  have hp₀_le : p₀ ≤ μ.real {ω | (n₀ : ℝ) < |Z k ω|} := by
    have hset_meas : MeasurableSet {y : ℝ | (n₀ : ℝ) < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hIoi_sub : Set.Ioi (1 : ℝ) ⊆ {x : ℝ | (n₀ : ℝ) < |σ * x|} := fun x hx ↦ by
      rw [Set.mem_Ioi] at hx
      have hx_pos : 0 < x := zero_lt_one.trans hx
      rw [Set.mem_ofPred_eq, abs_mul, abs_of_pos hσ_pos, abs_of_pos hx_pos]
      calc (n₀ : ℝ) < σ := hn₀_lt
        _ = σ * 1 := (mul_one σ).symm
        _ < σ * x := mul_lt_mul_of_pos_left hx hσ_pos
    have hmap_eq : μ {ω | (n₀ : ℝ) < |Z k ω|} = (gaussianReal 0 1) {x | (n₀ : ℝ) < |σ * x|} := by
      calc μ {ω | (n₀ : ℝ) < |Z k ω|}
          = μ {ω | (n₀ : ℝ) < |X (t k) ω|} :=
            measure_congr ((hZ_ae k).symm.mono fun ω hω ↦ by simp [hω])
        _ = (μ.map (X (t k))) {y | (n₀ : ℝ) < |y|} :=
            (Measure.map_apply_of_aemeasurable
              (hX.hasGaussianLaw_eval (t k)).aemeasurable hset_meas).symm
        _ = ((gaussianReal 0 1).map (fun x : ℝ ↦ σ * x)) {y | (n₀ : ℝ) < |y|} := by
            rw [hlaw]
        _ = (gaussianReal 0 1) {x | (n₀ : ℝ) < |σ * x|} :=
            Measure.map_apply (continuous_const.mul continuous_id).measurable hset_meas
    calc p₀ = (gaussianReal 0 1).real (Set.Ioi 1) := rfl
      _ ≤ (gaussianReal 0 1).real {x | (n₀ : ℝ) < |σ * x|} := measureReal_mono hIoi_sub
      _ = μ.real {ω | (n₀ : ℝ) < |Z k ω|} := by simp only [Measure.real_def, hmap_eq]
  linarith

private lemma tendsto_finset_sup'_denseSeq_of_continuous
    {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    {f : T → ℝ} (hf : Continuous f) :
    Tendsto
      (fun N : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (N + 1) ↦ f (TopologicalSpace.denseSeq T k))
      atTop (𝓝 (⨆ s : T, f s)) := by
  set t : ℕ → T := TopologicalSpace.denseSeq T
  have hbdd : BddAbove (Set.range f) := Set.image_univ ▸ (isCompact_univ.image hf).bddAbove
  obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hsup_eq : (⨆ s : T, f s) = f s₀ :=
    le_antisymm (ciSup_le fun s ↦ hs₀ (Set.mem_univ s)) (le_ciSup hbdd s₀)
  rw [hsup_eq, Metric.tendsto_atTop]
  intro ε hε
  have hopen : IsOpen {s : T | f s₀ - ε < f s} := isOpen_lt continuous_const hf
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_mem_open hopen
    ⟨s₀, by simp [hε]⟩
  refine ⟨k, fun N hNk ↦ ?_⟩
  set S_N := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) ↦ f (t j)
  have hle : S_N ≤ f s₀ := Finset.sup'_le _ _ fun j _ ↦ hs₀ (Set.mem_univ _)
  have hlt : f s₀ - ε < S_N :=
    lt_of_lt_of_le hk (Finset.le_sup' (fun j : Fin (N + 1) ↦ f (t j))
      (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hNk⟩))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma finset_sup'_sub_abs_le
    {I : Type*} [Fintype I] [Nonempty I] {u v : I → ℝ} {C : ℝ}
    (h : ∀ i : I, |u i - v i| ≤ C) :
    |Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.sup' Finset.univ_nonempty v| ≤ C := by
  have h1 : Finset.univ.sup' Finset.univ_nonempty u ≤ Finset.univ.sup' Finset.univ_nonempty v + C :=
    Finset.sup'_le _ _ fun i _ ↦ by
      linarith [(abs_le.mp (h i)).2, Finset.le_sup' v (Finset.mem_univ i)]
  have h2 : Finset.univ.sup' Finset.univ_nonempty v ≤ Finset.univ.sup' Finset.univ_nonempty u + C :=
    Finset.sup'_le _ _ fun i _ ↦ by
      linarith [(abs_le.mp (h i)).1, Finset.le_sup' u (Finset.mem_univ i)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Pathwise supremum integrability for a.s.-continuous centered Gaussian processes on compact
metric spaces.** If `T` is a nonempty compact metric space, `X : T → Ω → ℝ` is a centered Gaussian
process on `(Ω, μ)` with a.s. continuous sample paths, and `a : T → ℝ` is continuous, then
`ω ↦ ⨆ t : T, a t + X t ω` is `μ`-integrable. -/
theorem integrable_iSup_add_of_continuous
    {T Ω : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsCenteredGaussianProcess X μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω)
    {a : T → ℝ} (ha : Continuous a) :
    Integrable (fun ω ↦ ⨆ t : T, a t + X t ω) μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  set t : ℕ → T := TopologicalSpace.denseSeq T
  let S : ℕ → Ω → ℝ := fun N ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ a (t k) + X (t k) ω
  let S_lim : Ω → ℝ := fun ω ↦ ⨆ s : T, a s + X s ω
  have hS_aemeas (N : ℕ) : AEMeasurable (S N) μ := by
    let F : (Fin (N + 1) → ℝ) → ℝ :=
      fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ a (t k) + z k
    have hF_cont : Continuous F :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
        continuous_const.add (continuous_apply k)
    exact hF_cont.measurable.comp_aemeasurable
      (hasGaussianLaw_fintype_csf hX (fun k : Fin (N + 1) ↦ t k.1)).aemeasurable
  have hS_int (N : ℕ) : Integrable (S N) μ := by
    refine (integrable_finsetSum Finset.univ fun k : Fin (N + 1) ↦ fun _ ↦
        (integrable_const |a (t k)|).add (hX.integrable (t k)).abs).mono'
      (hS_aemeas N).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) ↦ a (t k) + X (t k) ω)
    change |Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ a (t k) + X (t k) ω)| ≤ _
    rw [hk₀]
    exact (abs_add_le _ _).trans
      (Finset.single_le_sum (f := fun k : Fin (N + 1) ↦ |a (t k)| + |X (t k) ω|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k₀))
  have hS_mono : Monotone S := fun m n hmn ω ↦
    Finset.sup'_le _ _ fun k _ ↦
      Finset.le_sup' (fun j : Fin (n + 1) ↦ a (t j) + X (t j) ω)
        (Finset.mem_univ ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩)
  have hS_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ S N ω) atTop (𝓝 (S_lim ω)) :=
    hcont.mono fun ω hω ↦ tendsto_finset_sup'_denseSeq_of_continuous (ha.add hω)
  obtain ⟨M, hM_nonneg, hM_bdd⟩ := exists_bdd_integral_sq_denseSeq hX hcont
  let K : ℝ≥0 := ⟨√(M + 1), Real.sqrt_nonneg _⟩
  have hK_pos : (0 : ℝ) < K := Real.sqrt_pos.mpr (by linarith)
  have hE_bdd : ∃ C : ℝ, ∀ N : ℕ, ∫ ω, S N ω ∂μ ≤ C := by
    let S_meas : ℕ → Ω → ℝ := fun N ↦ (hS_aemeas N).mk (S N)
    have hS_meas_m (N : ℕ) : Measurable (S_meas N) := (hS_aemeas N).measurable_mk
    have hS_meas_ae (N : ℕ) : S N =ᵐ[μ] S_meas N := (hS_aemeas N).ae_eq_mk
    let F_set : ℕ → Set Ω := fun n ↦ {ω | ∀ N : ℕ, S_meas N ω ≤ n}
    have hF_meas (n : ℕ) : MeasurableSet (F_set n) := by
      convert MeasurableSet.iInter fun N ↦
        measurableSet_le (f := S_meas N) (g := fun _ ↦ (n : ℝ)) (hS_meas_m N) measurable_const
      ext ω; simp [F_set]
    have hF_mono : Monotone F_set := fun m n hmn ω hω N ↦ (hω N).trans (Nat.cast_le.mpr hmn)
    have hF_univ : ∀ᵐ ω ∂μ, ω ∈ ⋃ n : ℕ, F_set n := by
      filter_upwards [hcont, ae_all_iff.2 hS_meas_ae] with ω hω_cont hω_eq
      have hbdd : BddAbove (Set.range fun s : T ↦ a s + X s ω) :=
        Set.image_univ ▸ (isCompact_univ.image (ha.add hω_cont)).bddAbove
      obtain ⟨n, hn⟩ := exists_nat_ge (⨆ s : T, a s + X s ω)
      refine Set.mem_iUnion.mpr ⟨n, fun N ↦ ?_⟩
      rw [← hω_eq N]
      change Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (N + 1) ↦ a (t k.1) + X (t k.1) ω) ≤ n
      exact (Finset.sup'_le _ _ fun k _ ↦ le_ciSup hbdd (t k.1)).trans hn
    have hF_lim : Tendsto (fun n ↦ μ.real (F_set n)) atTop (𝓝 1) := by
      have hμ_union : μ (⋃ n : ℕ, F_set n) = 1 :=
        (measure_congr (Filter.eventuallyEqSet_univ.mpr hF_univ)).trans measure_univ
      have hlim := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (hμ_union ▸ tendsto_measure_iUnion_atTop (μ := μ) hF_mono)
      rw [ENNReal.toReal_one] at hlim
      simpa only [Function.comp_def, Measure.real_def] using hlim
    obtain ⟨n₀, hn₀⟩ := ((tendsto_order.1 hF_lim).1 (3 / 4 : ℝ) (by norm_num)).exists
    set u₀ : ℝ := (K : ℝ) * √(2 * Real.log 4)
    have hu₀_nonneg : 0 ≤ u₀ := mul_nonneg K.2 (Real.sqrt_nonneg _)
    refine ⟨(n₀ : ℝ) + u₀, fun N ↦ ?_⟩
    obtain ⟨A, _, hA_sq, hA_map⟩ :=
      exists_matrix_map_eq_pi_gaussianReal hX (fun k : Fin (N + 1) ↦ t k.1)
    set γ : Measure (Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin (N + 1) ↦ gaussianReal 0 1
    let F_euc : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
      fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ a (t k) + u.ofLp k
    let fN : (Fin (N + 1) → ℝ) → ℝ :=
      fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ a (t k) + ∑ j, A k j * g j
    let φX : Ω → EuclideanSpace ℝ (Fin (N + 1)) :=
      fun ω ↦ WithLp.toLp 2 fun k : Fin (N + 1) ↦ X (t k) ω
    let φG : (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin (N + 1)) :=
      fun g ↦ WithLp.toLp 2 fun k : Fin (N + 1) ↦ ∑ j : Fin (N + 1), A k j * g j
    have hφX_meas : AEMeasurable φX μ :=
      (hasGaussianLaw_fintype_csf hX (fun k : Fin (N + 1) ↦ t k.1)).toLp_pi 2 |>.aemeasurable
    have hφG_meas : Measurable φG :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _)
    have hF_euc_cont : Continuous F_euc :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
        continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hfN_lip : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ fN x.ofLp) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      refine finset_sup'_sub_abs_le fun k ↦ ?_
      have hsub_eq : (a (t k) + ∑ j, A k j * x.ofLp j) - (a (t k) + ∑ j, A k j * y.ofLp j) =
          ⟪WithLp.toLp 2 (A k), x - y⟫ := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_eq]
      refine (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg (x - y)))
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Real.norm_eq_abs, sq_abs, hA_sq k]
      exact (hM_bdd k).trans (by linarith)
    have hF_φX (ω : Ω) : F_euc (φX ω) = S N ω := rfl
    have hF_φG (g : Fin (N + 1) → ℝ) : F_euc (φG g) = fN g := rfl
    have hEN_eq : ∫ ω, S N ω ∂μ = ∫ g, fN g ∂γ := by
      calc ∫ ω, S N ω ∂μ
          = ∫ ω, F_euc (φX ω) ∂μ := rfl
        _ = ∫ u, F_euc u ∂(μ.map φX) :=
            (integral_map hφX_meas hF_euc_cont.aestronglyMeasurable).symm
        _ = ∫ u, F_euc u ∂(γ.map φG) := by rw [hA_map]
        _ = ∫ g, F_euc (φG g) ∂γ :=
            integral_map hφG_meas.aemeasurable hF_euc_cont.aestronglyMeasurable
        _ = ∫ g, fN g ∂γ := rfl
    have htail : μ.real {ω | u₀ ≤ (∫ ω', S N ω' ∂μ) - S N ω} ≤ 1 / 4 := by
      set E_N := ∫ ω', S N ω' ∂μ
      have hset_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin (N + 1)) | u₀ ≤ E_N - F_euc u} :=
        measurableSet_le measurable_const (continuous_const.sub hF_euc_cont).measurable
      have hmap_tail : μ {ω | u₀ ≤ E_N - S N ω} = γ {g | u₀ ≤ E_N - fN g} := by
        calc μ {ω | u₀ ≤ E_N - S N ω}
            = μ {ω | u₀ ≤ E_N - F_euc (φX ω)} := rfl
          _ = (μ.map φX) {u : EuclideanSpace ℝ (Fin (N + 1)) | u₀ ≤ E_N - F_euc u} :=
              (Measure.map_apply_of_aemeasurable hφX_meas hset_meas).symm
          _ = (γ.map φG) {u : EuclideanSpace ℝ (Fin (N + 1)) | u₀ ≤ E_N - F_euc u} := by
              rw [hA_map]
          _ = γ {g | u₀ ≤ E_N - F_euc (φG g)} :=
              Measure.map_apply hφG_meas hset_meas
          _ = γ {g | u₀ ≤ E_N - fN g} := rfl
      have hγ_tail : γ.real {g | u₀ ≤ E_N - fN g} ≤
          Real.exp (-u₀ ^ 2 / (2 * (K : ℝ) ^ 2)) := by
        have hneg := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
          (f := -fN) hfN_lip.neg hu₀_nonneg
        have hset_eq : {x : Fin (N + 1) → ℝ | u₀ ≤ (-fN) x - ∫ y, (-fN) y ∂γ} =
            {g : Fin (N + 1) → ℝ | u₀ ≤ E_N - fN g} := by
          ext g; simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg, hEN_eq]
          constructor <;> intro h <;> linarith
        change γ.real {x : Fin (N + 1) → ℝ | u₀ ≤ (-fN) x - ∫ y, (-fN) y ∂γ} ≤ _ at hneg
        rwa [hset_eq] at hneg
      have hexp_eq : Real.exp (-u₀ ^ 2 / (2 * (K : ℝ) ^ 2)) = 1 / 4 := by
        have hsq : u₀ ^ 2 = (K : ℝ) ^ 2 * (2 * Real.log 4) := by
          dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
        rw [show -u₀ ^ 2 / (2 * (K : ℝ) ^ 2) = -Real.log 4 by rw [hsq]; field_simp,
          Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      calc μ.real {ω | u₀ ≤ E_N - S N ω}
          = γ.real {g | u₀ ≤ E_N - fN g} := by simp only [Measure.real_def, hmap_tail]
        _ ≤ Real.exp (-u₀ ^ 2 / (2 * (K : ℝ) ^ 2)) := hγ_tail
        _ = 1 / 4 := hexp_eq
    have hA_ge : (3 / 4 : ℝ) ≤ μ.real {ω | S N ω ≤ n₀} := by
      have hF_sub : F_set n₀ ⊆ {ω | S_meas N ω ≤ n₀} := fun ω hω ↦ hω N
      have hcongr : μ {ω | S_meas N ω ≤ n₀} = μ {ω | S N ω ≤ n₀} :=
        measure_congr ((hS_meas_ae N).symm.mono fun ω hω ↦ by simp [hω])
      calc (3 / 4 : ℝ) ≤ μ.real (F_set n₀) := hn₀.le
        _ ≤ μ.real {ω | S_meas N ω ≤ n₀} := measureReal_mono hF_sub
        _ = μ.real {ω | S N ω ≤ n₀} := by simp only [Measure.real_def, hcongr]
    by_contra! hEN_gt
    have hsub_tail : {ω | S N ω ≤ n₀} ⊆ {ω | u₀ ≤ (∫ ω', S N ω' ∂μ) - S N ω} :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hle_tail : μ.real {ω | S N ω ≤ n₀} ≤ μ.real {ω | u₀ ≤ (∫ ω', S N ω' ∂μ) - S N ω} :=
      measureReal_mono hsub_tail (measure_ne_top μ _)
    linarith
  obtain ⟨C, hC⟩ := hE_bdd
  let Z : ℕ → Ω → ℝ := fun N ω ↦ S N ω - S 0 ω
  let Z_lim : Ω → ℝ := fun ω ↦ S_lim ω - S 0 ω
  have hZ_nonneg (N : ℕ) (ω : Ω) : 0 ≤ Z N ω := sub_nonneg.mpr (hS_mono (Nat.zero_le N) ω)
  have hZ_mono (ω : Ω) : Monotone (fun N ↦ Z N ω) :=
    fun m n hmn ↦ sub_le_sub_right (hS_mono hmn ω) (S 0 ω)
  have hZ_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ Z N ω) atTop (𝓝 (Z_lim ω)) :=
    hS_tendsto.mono fun ω hω ↦ hω.sub tendsto_const_nhds
  have hZ_lim_aemeas : AEStronglyMeasurable Z_lim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ ((hS_aemeas N).sub (hS_aemeas 0)).aestronglyMeasurable) hZ_tendsto
  have hZ_lim_nonneg : 0 ≤ᵐ[μ] Z_lim := by
    filter_upwards [hZ_tendsto] with ω hω
    change (0 : ℝ) ≤ Z_lim ω
    exact ge_of_tendsto hω (Eventually.of_forall fun N ↦ hZ_nonneg N ω)
  have hlint_tendsto :
      Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (Z N ω) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Z_lim ω) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ ((hS_aemeas N).sub (hS_aemeas 0)).ennreal_ofReal)
      (ae_of_all _ fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal (hZ_mono ω hmn))
      (hZ_tendsto.mono fun ω hω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)
  have hlint_bdd (N : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Z N ω) ∂μ ≤ ENNReal.ofReal (C - ∫ ω, S 0 ω ∂μ) := by
    change ∫⁻ ω, ENNReal.ofReal ((S N - S 0) ω) ∂μ ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((hS_int N).sub (hS_int 0))
      (ae_of_all _ (hZ_nonneg N))]
    change ENNReal.ofReal (∫ ω, S N ω - S 0 ω ∂μ) ≤ _
    rw [integral_sub (hS_int N) (hS_int 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC N) _)
  have hlint_lt_top : ∫⁻ ω, ENNReal.ofReal (Z_lim ω) ∂μ < ⊤ :=
    (le_of_tendsto' hlint_tendsto hlint_bdd).trans_lt ENNReal.ofReal_lt_top
  have hZ_lim_int : Integrable Z_lim μ :=
    (integrable_toReal_of_lintegral_ne_top hZ_lim_aemeas.aemeasurable.ennreal_ofReal
      hlint_lt_top.ne).congr (hZ_lim_nonneg.mono fun ω hω ↦ ENNReal.toReal_ofReal hω)
  have hS_lim_eq : S_lim = fun ω ↦ Z_lim ω + S 0 ω := funext fun ω ↦ by simp [Z_lim]
  rw [show (fun ω ↦ ⨆ t : T, a t + X t ω) = S_lim from rfl, hS_lim_eq]
  exact hZ_lim_int.add (hS_int 0)

private lemma tendsto_integral_finset_sup'_denseSeq
    {T Ω : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : T → Ω → ℝ}
    (hZ : IsCenteredGaussianProcess Z μ) (hcontZ : ∀ᵐ ω ∂μ, Continuous fun s ↦ Z s ω)
    {a : T → ℝ} (ha : Continuous a) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (N + 1) ↦ a (TopologicalSpace.denseSeq T k) +
          Z (TopologicalSpace.denseSeq T k) ω) ∂μ)
      atTop (𝓝 (∫ ω, (⨆ s : T, a s + Z s ω) ∂μ)) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  set t : ℕ → T := TopologicalSpace.denseSeq T
  let SN : ℕ → Ω → ℝ := fun N ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ a (t k) + Z (t k) ω
  let Ssup : Ω → ℝ := fun ω ↦ ⨆ s : T, a s + Z s ω
  have hSN_aemeas (N : ℕ) : AEMeasurable (SN N) μ := by
    let F : (Fin (N + 1) → ℝ) → ℝ :=
      fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ a (t k) + z k
    have hF_cont : Continuous F :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
        continuous_const.add (continuous_apply k)
    exact hF_cont.measurable.comp_aemeasurable
      (hasGaussianLaw_fintype_csf hZ (fun k : Fin (N + 1) ↦ t k.1)).aemeasurable
  have hS0_int : Integrable (SN 0) μ :=
    (integrable_const (a (t 0))).add (hZ.integrable (t 0)) |>.congr
      (ae_of_all _ fun ω ↦ by simp [SN])
  have hSsup_int : Integrable Ssup μ := integrable_iSup_add_of_continuous hZ hcontZ ha
  have hbound_int : Integrable (fun ω ↦ max |SN 0 ω| |Ssup ω|) μ :=
    hS0_int.abs.sup hSsup_int.abs
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ max |SN 0 ω| |Ssup ω|)
    (fun N ↦ (hSN_aemeas N).aestronglyMeasurable) hbound_int (fun N ↦ ?_)
    (hcontZ.mono fun ω hω ↦ tendsto_finset_sup'_denseSeq_of_continuous (ha.add hω))
  filter_upwards [hcontZ] with ω hω
  have hbdd : BddAbove (Set.range fun s : T ↦ a s + Z s ω) :=
    Set.image_univ ▸ (isCompact_univ.image (ha.add hω)).bddAbove
  have hlow : SN 0 ω ≤ SN N ω :=
    Finset.sup'_le _ _ fun k _ ↦
      Finset.le_sup' (fun j : Fin (N + 1) ↦ a (t j) + Z (t j) ω)
        (Finset.mem_univ ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ (Nat.zero_le N))⟩)
  have hhigh : SN N ω ≤ Ssup ω :=
    Finset.sup'_le _ _ fun k _ ↦ le_ciSup hbdd (t k)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (SN 0 ω), le_max_left |SN 0 ω| |Ssup ω|]
  · linarith [le_abs_self (Ssup ω), le_max_right |SN 0 ω| |Ssup ω|]

/-- **Sudakov–Fernique Gaussian comparison theorem on compact metric spaces with continuous
drift.** Let `T` be a nonempty compact metric space, let `X` and `Y` be centered Gaussian processes
with almost-surely continuous sample paths, and let `a : T → ℝ` be continuous. If
`𝔼[(X s - X t)²] ≤ 𝔼[(Y s - Y t)²]` for all `s, t : T`, then
`𝔼[sup_{t ∈ T} (a t + X t)] ≤ 𝔼[sup_{t ∈ T} (a t + Y t)]`. -/
theorem integral_iSup_add_le_of_integral_sq_sub_le
    {T Ω₁ Ω₂ : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X : T → Ω₁ → ℝ} {Y : T → Ω₂ → ℝ}
    (hX : IsCenteredGaussianProcess X μ₁) (hY : IsCenteredGaussianProcess Y μ₂)
    (hcontX : ∀ᵐ ω ∂μ₁, Continuous fun t ↦ X t ω)
    (hcontY : ∀ᵐ ω ∂μ₂, Continuous fun t ↦ Y t ω)
    (hcomp : ∀ s t : T,
      ∫ ω, (X s ω - X t ω) ^ 2 ∂μ₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂μ₂)
    {a : T → ℝ} (ha : Continuous a) :
    ∫ ω, (⨆ t : T, a t + X t ω) ∂μ₁ ≤ ∫ ω, (⨆ t : T, a t + Y t ω) ∂μ₂ := by
  set t : ℕ → T := TopologicalSpace.denseSeq T
  have hfin (N : ℕ) :
      (∫ ω, (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (N + 1) ↦ a (t k) + X (t k) ω) ∂μ₁) ≤
      (∫ ω, (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (N + 1) ↦ a (t k) + Y (t k) ω) ∂μ₂) :=
    integral_sup'_add_le_of_integral_sq_sub_le hX hY (fun k : Fin (N + 1) ↦ t k.1)
      (fun k : Fin (N + 1) ↦ a (t k.1)) fun i j ↦ hcomp (t i) (t j)
  exact le_of_tendsto_of_tendsto'
    (tendsto_integral_finset_sup'_denseSeq hX hcontX ha)
    (tendsto_integral_finset_sup'_denseSeq hY hcontY ha) hfin

end CompactMetricComparison

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma integral_sq_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    ∫ ω : ι → ℝ, ω a ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a
  have h := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    hmp.measurable.aemeasurable (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
  rw [hmp.map_eq] at h
  simpa using h.symm.trans (by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1)

/-- **Non-vacuity witness on `Set.Icc (0 : ℝ) 1` with non-zero continuous drift.** Two-factor
continuous centered Gaussian processes `X, Y` on `Set.Icc (0 : ℝ) 1` with `Y = 2 • X` and
continuous drift `a t = (t : ℝ)` satisfy all hypotheses of
`integral_iSup_add_le_of_integral_sq_sub_le` with strictly positive expected supremum `≥ 1`. -/
theorem exists_compact_sudakov_fernique_drift_witness :
    let T := Set.Icc (0 : ℝ) 1
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let X : T → (Fin 2 → ℝ) → ℝ := fun t ω ↦ (t : ℝ) * ω 0 + (1 - (t : ℝ)) * ω 1
    let Y : T → (Fin 2 → ℝ) → ℝ := fun t ω ↦ (2 * (t : ℝ)) * ω 0 + (2 * (1 - (t : ℝ))) * ω 1
    let a : T → ℝ := fun t ↦ (t : ℝ)
    IsCenteredGaussianProcess X μ ∧ IsCenteredGaussianProcess Y μ ∧
      (∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) ∧ (∀ᵐ ω ∂μ, Continuous fun t ↦ Y t ω) ∧
      (∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂μ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂μ) ∧
      Continuous a ∧ a ⟨1, zero_le_one, le_rfl⟩ = 1 ∧
      1 ≤ ∫ ω, (⨆ t : T, a t + X t ω) ∂μ ∧
      ∫ ω, (⨆ t : T, a t + X t ω) ∂μ ≤ ∫ ω, (⨆ t : T, a t + Y t ω) ∂μ := by
  intro T μ X Y a
  let φX : T → Fin 2 → ℝ := fun t ↦ ![((t : ℝ)), 1 - (t : ℝ)]
  let φY : T → Fin 2 → ℝ := fun t ↦ ![2 * (t : ℝ), 2 * (1 - (t : ℝ))]
  have hX_eq : X = fun t ω ↦ ∑ i : Fin 2, φX t i * ω i := by
    ext t ω; simp [X, φX, Fin.sum_univ_two]
  have hY_eq : Y = fun t ω ↦ ∑ i : Fin 2, φY t i * ω i := by
    ext t ω; simp [Y, φY, Fin.sum_univ_two]
  have hX : IsCenteredGaussianProcess X μ := by
    rw [hX_eq]; exact IsCenteredGaussianProcess.of_linear_pi_gaussianReal φX
  have hY : IsCenteredGaussianProcess Y μ := by
    rw [hY_eq]; exact IsCenteredGaussianProcess.of_linear_pi_gaussianReal φY
  have hcontX : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω := ae_of_all _ fun ω ↦
    (continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  have hcontY : ∀ᵐ ω ∂μ, Continuous fun t ↦ Y t ω := ae_of_all _ fun ω ↦
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).add
      ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).mul continuous_const)
  have hcomp : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂μ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂μ := by
    intro s t
    refine integral_mono ?_ ?_ fun ω ↦ ?_
    · exact ((hX.memLp_two s).sub (hX.memLp_two t)).integrable_sq
    · exact ((hY.memLp_two s).sub (hY.memLp_two t)).integrable_sq
    · have hYsub : Y s ω - Y t ω = 2 * (X s ω - X t ω) := by dsimp [X, Y]; ring
      rw [hYsub, mul_pow]
      nlinarith [sq_nonneg (X s ω - X t ω)]
  have ha : Continuous a := continuous_subtype_val
  have hcmp := integral_iSup_add_le_of_integral_sq_sub_le hX hY hcontX hcontY hcomp ha
  have h1_le : 1 ≤ ∫ ω, (⨆ t : T, a t + X t ω) ∂μ := by
    let t₁ : T := ⟨1, zero_le_one, le_rfl⟩
    have hpt (ω : Fin 2 → ℝ) : 1 + ω 0 ≤ ⨆ t : T, a t + X t ω := by
      have hbdd : BddAbove (Set.range fun t : T ↦ a t + X t ω) :=
        Set.image_univ ▸ (isCompact_univ.image (ha.add
          ((continuous_subtype_val.mul continuous_const).add
            ((continuous_const.sub continuous_subtype_val).mul continuous_const)))).bddAbove
      have hval : 1 + ω 0 = a t₁ + X t₁ ω := by simp [a, X, t₁]
      rw [hval]
      exact le_ciSup hbdd t₁
    have hint_low : Integrable (fun ω : Fin 2 → ℝ ↦ 1 + ω 0) μ :=
      (integrable_const 1).add (by simpa [X, t₁] using hX.integrable t₁)
    have hint_sup := integrable_iSup_add_of_continuous hX hcontX ha
    have heval0 : ∫ ω : Fin 2 → ℝ, ω 0 ∂μ = 0 := by simpa [X, t₁] using hX.integral_eq_zero t₁
    calc (1 : ℝ) = ∫ ω : Fin 2 → ℝ, (1 + ω 0) ∂μ := by
          rw [integral_add (integrable_const 1) (by simpa [X, t₁] using hX.integrable t₁),
            integral_const, probReal_univ, one_smul, heval0, add_zero]
      _ ≤ ∫ ω, (⨆ t : T, a t + X t ω) ∂μ := integral_mono hint_low hint_sup hpt
  exact ⟨hX, hY, hcontX, hcontY, hcomp, ha, rfl, h1_le, hcmp⟩

/-- **Sharpness witness for increment domination on `Set.Icc (0 : ℝ) 1`.** Taking
`X t ω = (t : ℝ) * ω 0`, `Y t ω = 0`, and `a t = 0` on `T = Set.Icc (0 : ℝ) 1` satisfies every
hypothesis of `integral_iSup_add_le_of_integral_sq_sub_le` except increment domination, and
strictly reverses the expected-supremum inequality (`0 < √(2 / π) / 2`). -/
theorem exists_compact_sudakov_fernique_sharpness_witness :
    let T := Set.Icc (0 : ℝ) 1
    let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let X : T → (Fin 1 → ℝ) → ℝ := fun t ω ↦ (t : ℝ) * ω 0
    let Y : T → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let a : T → ℝ := fun _ ↦ 0
    IsCenteredGaussianProcess X μ ∧ IsCenteredGaussianProcess Y μ ∧
      (∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) ∧ (∀ᵐ ω ∂μ, Continuous fun t ↦ Y t ω) ∧
      Continuous a ∧
      ¬ (∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂μ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂μ) ∧
      ∫ ω, (⨆ t : T, a t + Y t ω) ∂μ = 0 ∧
      ∫ ω, (⨆ t : T, a t + X t ω) ∂μ = √(2 / Real.pi) / 2 ∧
      ¬ (∫ ω, (⨆ t : T, a t + X t ω) ∂μ ≤ ∫ ω, (⨆ t : T, a t + Y t ω) ∂μ) := by
  intro T μ X Y a
  have hX : IsCenteredGaussianProcess X μ := by
    have hEq : X = fun t ω ↦ ∑ i : Fin 1, (fun (_ : Fin 1) ↦ (t.1 : ℝ)) i * ω i := by
      ext t ω; simp [X]
    rw [hEq]; exact IsCenteredGaussianProcess.of_linear_pi_gaussianReal _
  have hY : IsCenteredGaussianProcess Y μ := by
    have hEq : Y = fun _ ω ↦ ∑ i : Fin 1, (fun (_ : Fin 1) ↦ (0 : ℝ)) i * ω i := by
      ext t ω; simp [Y]
    rw [hEq]; exact IsCenteredGaussianProcess.of_linear_pi_gaussianReal _
  have hcontX : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω :=
    ae_of_all _ fun ω ↦ continuous_subtype_val.mul continuous_const
  have hcontY : ∀ᵐ ω ∂μ, Continuous fun t ↦ Y t ω :=
    ae_of_all _ fun _ ↦ continuous_const
  have ha : Continuous a := continuous_const
  let t₀ : T := ⟨0, le_rfl, zero_le_one⟩
  let t₁ : T := ⟨1, zero_le_one, le_rfl⟩
  have hnot_comp : ¬ (∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂μ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂μ) := by
    intro hcomp
    have h10 := hcomp t₁ t₀
    have hX10 : ∫ ω, (X t₁ ω - X t₀ ω) ^ 2 ∂μ = 1 := by
      simpa [X, t₀, t₁] using integral_sq_eval_pi_gaussianReal (0 : Fin 1)
    have hY10 : ∫ ω, (Y t₁ ω - Y t₀ ω) ^ 2 ∂μ = 0 := by simp [Y]
    linarith
  have hEY : ∫ ω, (⨆ t : T, a t + Y t ω) ∂μ = 0 := by
    have hsup0 : (fun ω ↦ ⨆ t : T, a t + Y t ω) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [a, Y]
    rw [hsup0, integral_zero]
  have hEX : ∫ ω, (⨆ t : T, a t + X t ω) ∂μ = √(2 / Real.pi) / 2 := by
    have hsup_eq (ω : Fin 1 → ℝ) : (⨆ t : T, a t + X t ω) = (ω 0 + |ω 0|) / 2 := by
      have hmax : (⨆ t : T, a t + X t ω) = max (ω 0) 0 := by
        refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
        · simp only [a, X, zero_add]
          rcases le_total (ω 0) 0 with hω | hω
          · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos t.2.1 hω)
          · exact le_max_of_le_left (mul_le_of_le_one_left hω t.2.2)
        · have hbdd : BddAbove (Set.range fun t : T ↦ a t + X t ω) :=
            Set.image_univ ▸ (isCompact_univ.image
              (ha.add (continuous_subtype_val.mul continuous_const))).bddAbove
          exact max_le
            (by simpa [a, X, t₁] using le_ciSup hbdd t₁)
            (by simpa [a, X, t₀] using le_ciSup hbdd t₀)
      rw [hmax, max_def]; split_ifs with h
      · rw [abs_of_nonpos h]; ring
      · rw [abs_of_pos (lt_of_not_ge h)]; ring
    simp_rw [hsup_eq]
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
    have hint_eval : Integrable (fun ω : Fin 1 → ℝ ↦ ω 0) μ := by
      simpa [X, t₁] using hX.integrable t₁
    have hint_abs : Integrable (fun ω : Fin 1 → ℝ ↦ |ω 0|) μ := hint_eval.abs
    have heval : ∫ ω : Fin 1 → ℝ, ω 0 ∂μ = 0 := by
      simpa [X, t₁] using hX.integral_eq_zero t₁
    have habs : ∫ ω : Fin 1 → ℝ, |ω 0| ∂μ = √(2 / Real.pi) := by
      have h := integral_map (μ := μ) hmp.measurable.aemeasurable
        (f := fun x : ℝ ↦ |x|) continuous_abs.aestronglyMeasurable
      rw [hmp.map_eq] at h
      simpa using h.symm.trans (by simpa using TauCeti.Probability.integral_abs_gaussianReal 1)
    rw [integral_div, integral_add hint_eval hint_abs, heval, habs, zero_add]
  have hpos : 0 < √(2 / Real.pi) / 2 := by positivity
  exact ⟨hX, hY, hcontX, hcontY, ha, hnot_comp, hEY, hEX, by linarith⟩

end Witnesses

end ProbabilityTheory
