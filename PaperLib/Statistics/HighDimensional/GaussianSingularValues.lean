/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.Distributions.BetaMarchalArbel
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GordonMinimax
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Minimum Singular Value of a Gaussian Matrix via Gordon Minimax and Lipschitz Concentration

Non-asymptotic expectation and lower-tail bounds for the Euclidean norm of a standard Gaussian
vector and the smallest singular value (as well as top-$r$ singular-value sums) of an $N \times n$
i.i.d. Gaussian random matrix (Vershynin, *Introduction to the Non-Asymptotic Analysis of Random
Matrices*, Corollary 5.35), proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.gaussianNormMean`: expected Euclidean norm of a standard Gaussian vector in
  `ℝ^k`, with `ProbabilityTheory.gaussianNormMean_le_sqrt`,
  `ProbabilityTheory.variance_norm_pi_gaussianReal_le_one`,
  `ProbabilityTheory.sqrt_sub_one_le_gaussianNormMean`,
  `ProbabilityTheory.measureReal_pi_gaussianReal_norm_le_sqrt_sub_one_sub`,
  `ProbabilityTheory.measureReal_pi_gaussianReal_norm_le_half_sqrt`, and
  `ProbabilityTheory.measureReal_pi_gaussianReal_norm_lt_half_sqrt`.
* `ProbabilityTheory.gaussianMatrix`: reshaping `Fin N × Fin n → ℝ` into a
  `Matrix (Fin N) (Fin n) ℝ`, with `ProbabilityTheory.lipschitzWith_singularValue_gaussianMatrix`,
  `ProbabilityTheory.lipschitzWith_sum_singularValue_gaussianMatrix`, and top-`r` singular-value
  sum concentration
  `ProbabilityTheory.measureReal_pi_gaussianReal_sum_singularValue_sub_integral_ge_le` and
  `ProbabilityTheory.measureReal_pi_gaussianReal_abs_sum_singularValue_sub_integral_ge_le`.
* `ProbabilityTheory.gaussianNormMean_sub_le_integral_minSingularValue_gaussianMatrix` and
  `ProbabilityTheory.sqrt_sub_one_sub_sqrt_le_integral_minSingularValue_gaussianMatrix`: Gordon's
  minimax lower bound `√(N - 1) - √n ≤ 𝔼[σ_{n - 1}(G)]`.
* `ProbabilityTheory.measureReal_pi_gaussianReal_minSingularValue_le`,
  `ProbabilityTheory.measureReal_minSingularValue_le_of_hasLaw_pi_gaussianReal`,
  `ProbabilityTheory.measureReal_minSingularValue_le_of_hasLaw_pi_gaussianReal_var`, and
  `ProbabilityTheory.measureReal_minSingularValue_le_sub_of_hasLaw_pi_gaussianReal_var`:
  sub-Gaussian lower-tail concentration for `σ_{n - 1}(G)` under standard and variance-`v` i.i.d.
  Gaussian laws.
* `ProbabilityTheory.gaussianMatrix_two_one_minSingularValue_witness` and
  `ProbabilityTheory.gaussianMatrix_five_one_minSingularValue_witness`: concrete non-degenerate
  witnesses for `2 × 1` and `5 × 1` standard Gaussian matrices.

## References

* Y. Gordon, *Some inequalities for Gaussian processes and applications*, Israel Journal of
  Mathematics 50 (1985), 265–289.
* R. Vershynin, *Introduction to the non-asymptotic analysis of random matrices*, in *Compressed
  Sensing: Theory and Applications*, Cambridge University Press, 2012, Corollary 5.35.
-/

public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Product-Measure Projection Helpers and Chi-Norm Expectation Bounds -/

section ChiNormBounds

private lemma measurePreserving_comp_inl {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (ω : ι₁ ⊕ ι₂ → α) (a : ι₁) ↦ ω (Sum.inl a))
      (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ ν) (Measure.pi fun _ : ι₁ ↦ ν) := by
  have hmeas : Measurable (fun (ω : ι₁ ⊕ ι₂ → α) (a : ι₁) ↦ ω (Sum.inl a)) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ι₁ ⊕ ι₂ → α) (a : ι₁) ↦ ω (Sum.inl a)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : ι₁ ⊕ ι₂ ↦ Sum.elim s (fun _ ↦ Set.univ) x) := by
    ext ω
    simp [Set.mem_pi, Sum.forall]
  rw [hpre, Measure.pi_pi, Fintype.prod_sum_type]
  simp

private lemma measurePreserving_comp_inr {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (ω : ι₁ ⊕ ι₂ → α) (b : ι₂) ↦ ω (Sum.inr b))
      (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ ν) (Measure.pi fun _ : ι₂ ↦ ν) := by
  have hmeas : Measurable (fun (ω : ι₁ ⊕ ι₂ → α) (b : ι₂) ↦ ω (Sum.inr b)) :=
    Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ι₁ ⊕ ι₂ → α) (b : ι₂) ↦ ω (Sum.inr b)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : ι₁ ⊕ ι₂ ↦ Sum.elim (fun _ ↦ Set.univ) s x) := by
    ext ω
    simp [Set.mem_pi, Sum.forall]
  rw [hpre, Measure.pi_pi, Fintype.prod_sum_type]
  simp

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → G} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h1 := MeasureTheory.integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at h1
  exact h1.symm

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_norm_toLp_pi_gaussianReal {ι : Type*} [Fintype ι] :
    MemLp (fun g : ι → ℝ ↦ ‖WithLp.toLp 2 g‖) 2
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcont : Continuous (fun g : ι → ℝ ↦ ‖WithLp.toLp 2 g‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  have hcoord : ∀ i : ι, Integrable (fun g : ι → ℝ ↦ (g i) ^ 2) μ := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hid : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    simpa only [Function.comp_def, Function.eval] using hmp.integrable_comp_of_integrable hid
  have hsq_int : Integrable (fun g : ι → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ 2) μ := by
    have heq : (fun g : ι → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ 2) =
        fun g ↦ ∑ i : ι, (g i) ^ 2 := by
      ext g
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact integrable_sum_finset Finset.univ fun i _ ↦ hcoord i
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hsq_int

private lemma integrable_norm_toLp_pi_gaussianReal {ι : Type*} [Fintype ι] :
    Integrable (fun g : ι → ℝ ↦ ‖WithLp.toLp 2 g‖)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (memLp_norm_toLp_pi_gaussianReal (ι := ι)).integrable one_le_two

/-- Expected Euclidean norm of a `k`-dimensional standard Gaussian vector under
`Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)`. -/
def gaussianNormMean (k : ℕ) : ℝ :=
  ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)

/-- Definitional expansion of `ProbabilityTheory.gaussianNormMean`. -/
theorem gaussianNormMean_def (k : ℕ) :
    gaussianNormMean k =
      ∫ g, ‖WithLp.toLp 2 g‖ ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by rfl

@[simp]
theorem gaussianNormMean_zero : gaussianNormMean 0 = 0 := by
  rw [gaussianNormMean_def]
  have h0 : (fun g : Fin 0 → ℝ ↦ ‖WithLp.toLp 2 g‖) = fun _ ↦ 0 := by
    ext g
    rw [show WithLp.toLp 2 g = 0 from Subsingleton.elim _ _, norm_zero]
  rw [h0, integral_zero]

/-- `ProbabilityTheory.gaussianNormMean k` is nonnegative. -/
theorem gaussianNormMean_nonneg (k : ℕ) : 0 ≤ gaussianNormMean k := by
  rw [gaussianNormMean_def]
  exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Second moment of the Euclidean norm of a `k`-dimensional standard Gaussian vector:
`∫ ‖g‖^2 = k`. -/
theorem integral_norm_sq_pi_gaussianReal (k : ℕ) :
    ∫ g, ‖WithLp.toLp 2 g‖ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) = k := by
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have heq : (fun g : Fin k → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ 2) = fun g ↦ ∑ i : Fin k, (g i) ^ 2 := by
    ext g
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin k, Integrable (fun g : Fin k → ℝ ↦ (g i) ^ 2) μ := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i
    have hid : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    simpa only [Function.comp_def, Function.eval] using hmp.integrable_comp_of_integrable hid
  rw [heq, integral_sum_finset Finset.univ fun i _ ↦ hcoord i]
  have hterm : ∀ i : Fin k, ∫ g, (g i) ^ 2 ∂μ = 1 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i
    have h1 := integral_comp_measurePreserving hmp
      (g := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    simpa only [TauCeti.Probability.integral_sq_gaussianReal,
      NNReal.coe_one, zero_pow two_ne_zero, add_zero] using h1
  simp [hterm]

/-- **Upper bound on the chi-norm mean**: `𝔼[‖g‖] ≤ √k` for a `k`-dimensional standard Gaussian
vector. -/
theorem gaussianNormMean_le_sqrt (k : ℕ) : gaussianNormMean k ≤ Real.sqrt k := by
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hvar := variance_eq_sub (memLp_norm_toLp_pi_gaussianReal (ι := Fin k))
  simp only [Pi.pow_apply] at hvar
  have hvar_nonneg : 0 ≤ Var[fun g : Fin k → ℝ ↦ ‖WithLp.toLp 2 g‖; μ] := variance_nonneg _ _
  have hsq : gaussianNormMean k ^ 2 ≤ k := by
    have h2 : ∫ g, ‖WithLp.toLp 2 g‖ ^ 2 ∂μ = k := integral_norm_sq_pi_gaussianReal k
    rw [gaussianNormMean_def]
    linarith [hvar, hvar_nonneg, h2]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Gaussian Poincaré variance bound for the Euclidean norm**: `Var(‖g‖) ≤ 1` for a
`k`-dimensional standard Gaussian vector. -/
theorem variance_norm_pi_gaussianReal_le_one (k : ℕ) :
    Var[fun g : Fin k → ℝ ↦ ‖WithLp.toLp 2 g‖;
      Measure.pi fun _ : Fin k ↦ gaussianReal 0 1] ≤ 1 := by
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖WithLp.toLp 2 x.ofLp‖) := by
    simpa only [WithLp.toLp_ofLp] using
      (lipschitzWith_one_norm (E := EuclideanSpace ℝ (Fin k)))
  have hsub := hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
    (f := fun g : Fin k → ℝ ↦ ‖WithLp.toLp 2 g‖) hlip
  have hvar := variance_le_of_hasSubgaussianMGF hsub
  have hcont : Continuous (fun g : Fin k → ℝ ↦ ‖WithLp.toLp 2 g‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ))
  rw [variance_sub_const hcont.aestronglyMeasurable] at hvar
  simpa using hvar

/-- **Lower bound on the chi-norm mean**: `√(k - 1) ≤ 𝔼[‖g‖]` for `1 ≤ k`. -/
theorem sqrt_sub_one_le_gaussianNormMean (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) - 1) ≤ gaussianNormMean k := by
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hvar := variance_eq_sub (memLp_norm_toLp_pi_gaussianReal (ι := Fin k))
  simp only [Pi.pow_apply] at hvar
  have hle := variance_norm_pi_gaussianReal_le_one k
  have h2 := integral_norm_sq_pi_gaussianReal k
  have hsq : (k : ℝ) - 1 ≤ gaussianNormMean k ^ 2 := by
    rw [gaussianNormMean_def]
    linarith [hvar, hle, h2]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [← Real.sq_sqrt hk_nonneg] at hsq
  exact (sq_le_sq₀ (Real.sqrt_nonneg ((k : ℝ) - 1)) (gaussianNormMean_nonneg k)).mp hsq

/-- **Lower-tail Gaussian Lipschitz concentration for the Euclidean norm**: for `1 ≤ k` and
`t ≥ 0`, `ℙ(‖g‖ ≤ √(k - 1) - t) ≤ exp(-t² / 2)`. -/
theorem measureReal_pi_gaussianReal_norm_le_sqrt_sub_one_sub (k : ℕ) (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).real
        {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ ≤ Real.sqrt ((k : ℝ) - 1) - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin k) ↦ -‖WithLp.toLp 2 x.ofLp‖) := by
    have h0 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin k) ↦ -‖x‖) :=
      (lipschitzWith_one_norm (E := EuclideanSpace ℝ (Fin k))).neg
    simpa only [WithLp.toLp_ofLp] using h0
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := fun g : Fin k → ℝ ↦ -‖WithLp.toLp 2 g‖) hlip ht
  have hmean : ∫ y, -‖WithLp.toLp 2 y‖ ∂μ = -gaussianNormMean k := by
    rw [integral_neg, gaussianNormMean_def]
  have hlow := sqrt_sub_one_le_gaussianNormMean k hk
  have hsub : {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ ≤ Real.sqrt ((k : ℝ) - 1) - t} ⊆
      {g : Fin k → ℝ | t ≤ -‖WithLp.toLp 2 g‖ - ∫ y, -‖WithLp.toLp 2 y‖ ∂μ} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [hmean]
    linarith
  calc μ.real {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ ≤ Real.sqrt ((k : ℝ) - 1) - t}
      ≤ μ.real {g : Fin k → ℝ | t ≤ -‖WithLp.toLp 2 g‖ - ∫ y, -‖WithLp.toLp 2 y‖ ∂μ} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) := htail
    _ = Real.exp (-t ^ 2 / 2) := by norm_num

/-- **Explicit half-norm lower tail for `k ≥ 3`**: `ℙ(‖g‖ ≤ √k / 2) ≤ exp(-k / 32)`. -/
theorem measureReal_pi_gaussianReal_norm_le_half_sqrt {k : ℕ} (hk : 3 ≤ k) :
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).real
        {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ ≤ Real.sqrt k / 2} ≤
      Real.exp (-(k : ℝ) / 32) := by
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  set t : ℝ := Real.sqrt k / 4
  have ht : 0 ≤ t := by positivity
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_ge : (3 / 4 : ℝ) * Real.sqrt k ≤ Real.sqrt ((k : ℝ) - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hsub : {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ ≤ Real.sqrt k / 2} ⊆
      {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ ≤ Real.sqrt ((k : ℝ) - 1) - t} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    dsimp only [t]
    linarith
  have htail := measureReal_pi_gaussianReal_norm_le_sqrt_sub_one_sub k (by omega) ht
  have hexp : -t ^ 2 / 2 = -(k : ℝ) / 32 := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hexp] at htail
  exact (measureReal_mono hsub).trans htail

/-- Strict-inequality half-norm lower tail for `k ≥ 3`: `ℙ(‖g‖ < √k / 2) ≤ exp(-k / 32)`. -/
theorem measureReal_pi_gaussianReal_norm_lt_half_sqrt {k : ℕ} (hk : 3 ≤ k) :
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).real
        {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ < Real.sqrt k / 2} ≤
      Real.exp (-(k : ℝ) / 32) :=
  (measureReal_mono (s₁ := {g : Fin k → ℝ | ‖WithLp.toLp 2 g‖ < Real.sqrt k / 2})
      fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)).trans
    (measureReal_pi_gaussianReal_norm_le_half_sqrt hk)

end ChiNormBounds

/-! ### 2. Gaussian Matrix Reshaping and Singular-Value Lipschitz Concentration -/

section GaussianMatrixLipschitz

/-- Reshape a flat Gaussian coordinate vector `ω : Fin N × Fin n → ℝ` into an `N × n` real
matrix. -/
def gaussianMatrix (N n : ℕ) (ω : Fin N × Fin n → ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ω (i, j)

/-- Definitional expansion of `ProbabilityTheory.gaussianMatrix`. -/
theorem gaussianMatrix_def (N n : ℕ) (ω : Fin N × Fin n → ℝ) :
    gaussianMatrix N n ω = Matrix.of fun i j ↦ ω (i, j) := by rfl

@[simp, grind =]
theorem gaussianMatrix_apply (N n : ℕ) (ω : Fin N × Fin n → ℝ) (i : Fin N) (j : Fin n) :
    gaussianMatrix N n ω i j = ω (i, j) := by rfl

private lemma norm_toEuclideanLin_gaussianMatrix_le {N n : ℕ} (ω : Fin N × Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖(gaussianMatrix N n ω).toEuclideanLin w‖ ≤ ‖WithLp.toLp 2 ω‖ * ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin N,
      ‖((gaussianMatrix N n ω).toEuclideanLin w) i‖ ^ 2 ≤
        (∑ j : Fin n, (ω (i, j)) ^ 2) * ∑ j : Fin n, ‖w j‖ ^ 2 := fun i ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gaussianMatrix_apply,
      Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ω (i, j)) (fun j ↦ w j)
  calc ∑ i : Fin N, ‖((gaussianMatrix N n ω).toEuclideanLin w) i‖ ^ 2
      ≤ ∑ i : Fin N, (∑ j : Fin n, (ω (i, j)) ^ 2) * ∑ j : Fin n, ‖w j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin N, ∑ j : Fin n, (ω (i, j)) ^ 2) * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        rw [Finset.sum_mul]
    _ = (∑ p : Fin N × Fin n, ‖ω p‖ ^ 2) * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp [Real.norm_eq_abs, sq_abs]

private lemma sum_sq_singularValue_gaussianMatrix_eq {N n : ℕ} (ω : Fin N × Fin n → ℝ) :
    ∑ i : Fin n, (gaussianMatrix N n ω).singularValue i ^ 2 = ‖WithLp.toLp 2 ω‖ ^ 2 := by
  set A := gaussianMatrix N n ω
  set e := A.toEuclideanLin.rightSingularBasis
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcast : ∑ i : Fin n, A.singularValue i ^ 2 =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        ‖A.toEuclideanLin (e i)‖ ^ 2 := by
    refine Fintype.sum_equiv (finCongr hdim.symm) _ _ fun i ↦ ?_
    rw [A.toEuclideanLin.norm_apply_rightSingularBasis, Matrix.singularValue_def]
    simp
  rw [hcast]
  have hcoord : ∀ i, ‖A.toEuclideanLin (e i)‖ ^ 2 =
      ∑ a : Fin N, ⟪WithLp.toLp 2 (fun b : Fin n ↦ ω (a, b)), e i⟫_ℝ ^ 2 := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gaussianMatrix_apply,
      Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  have hparseval : ∀ a : Fin N,
      ∑ i, ⟪WithLp.toLp 2 (fun b : Fin n ↦ ω (a, b)), e i⟫_ℝ ^ 2 =
        ∑ b : Fin n, (ω (a, b)) ^ 2 := fun a ↦ by
    have hp := e.sum_sq_norm_inner_right (WithLp.toLp 2 (fun b : Fin n ↦ ω (a, b)))
    rw [EuclideanSpace.norm_sq_eq] at hp
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hp
  simp_rw [hparseval]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs]

/-- **1-Lipschitzness of every singular value in Frobenius/Euclidean coordinates**:
`|σ_k(G(x)) - σ_k(G(y))| ≤ ‖x - y‖₂`. -/
theorem lipschitzWith_singularValue_gaussianMatrix (N n k : ℕ) :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin N × Fin n) ↦ (gaussianMatrix N n x.ofLp).singularValue k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hweyl := Matrix.abs_singularValue_sub_le (gaussianMatrix N n x.ofLp)
    (gaussianMatrix N n y.ofLp) k
  have hsub : gaussianMatrix N n x.ofLp - gaussianMatrix N n y.ofLp =
      gaussianMatrix N n (x - y).ofLp := by
    ext i j
    simp [gaussianMatrix_apply]
  rw [hsub] at hweyl
  have hspec : Matrix.spectralNorm (gaussianMatrix N n (x - y).ofLp) ≤ ‖x - y‖ :=
    (Matrix.spectralNorm_le_iff (norm_nonneg _)).mpr fun w ↦ by
      simpa only [WithLp.toLp_ofLp] using norm_toEuclideanLin_gaussianMatrix_le (x - y).ofLp w
  exact hweyl.trans hspec

/-- **`√r`-Lipschitzness of the top-`r` singular-value sum (Ky Fan `r`-norm)** in Frobenius /
Euclidean coordinates: `|∑_{i < r} σ_i(G(x)) - ∑_{i < r} σ_i(G(y))| ≤ √r · ‖x - y‖₂`. -/
theorem lipschitzWith_sum_singularValue_gaussianMatrix (N n r : ℕ) :
    LipschitzWith ⟨Real.sqrt r, Real.sqrt_nonneg r⟩
      (fun x : EuclideanSpace ℝ (Fin N × Fin n) ↦
        ∑ i : Fin r, (gaussianMatrix N n x.ofLp).singularValue i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  set A := (gaussianMatrix N n x.ofLp).toEuclideanLin
  set B := (gaussianMatrix N n y.ofLp).toEuclideanLin
  have hkf : ∀ M : Matrix (Fin N) (Fin n) ℝ,
      ∑ i : Fin r, M.singularValue i = M.toEuclideanLin.kyFanSum r := fun M ↦ by
    rw [LinearMap.kyFanSum_def, Fin.sum_univ_eq_sum_range]
    rfl
  rw [hkf, hkf]
  have htri : |A.kyFanSum r - B.kyFanSum r| ≤
      ∑ i : Fin r, (gaussianMatrix N n (x - y).ofLp).singularValue i := by
    have htri0 : |A.kyFanSum r - B.kyFanSum r| ≤ (A - B).kyFanSum r := by
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · have h1 := LinearMap.kyFanSum_add_le B (A - B) r
        rw [add_sub_cancel] at h1
        linarith
      · have h2 := LinearMap.kyFanSum_add_le A (B - A) r
        rw [add_sub_cancel, show B - A = -(A - B) by abel, LinearMap.kyFanSum_neg] at h2
        linarith
    have hsub : A - B = (gaussianMatrix N n (x - y).ofLp).toEuclideanLin := by
      rw [← map_sub]
      refine congrArg Matrix.toEuclideanLin ?_
      ext i j
      simp [gaussianMatrix_apply]
    rwa [hsub, ← hkf (gaussianMatrix N n (x - y).ofLp)] at htri0
  refine htri.trans ?_
  have hcs : (∑ i : Fin r, (gaussianMatrix N n (x - y).ofLp).singularValue i) ^ 2 ≤
      (r : ℝ) * ∑ i : Fin r, (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ : Fin r ↦ (1 : ℝ))
      (fun i : Fin r ↦ (gaussianMatrix N n (x - y).ofLp).singularValue i)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using h
  have hsum_le : ∑ i : Fin r, (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2 ≤
      ∑ i : Fin n, (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range
          (fun i ↦ (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2) r,
        Fin.sum_univ_eq_sum_range
          (fun i ↦ (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2) n]
    rcases le_or_gt r n with hrn | hnr
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrn)
        fun _ _ _ ↦ sq_nonneg _
    · have heq : ∑ i ∈ Finset.range r, (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2 =
          ∑ i ∈ Finset.range n, (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2 := by
        refine (Finset.sum_subset (Finset.range_mono hnr.le) fun i _ hi ↦ ?_).symm
        have hin : n ≤ i := by simpa [Finset.mem_range] using hi
        have h0 : (gaussianMatrix N n (x - y).ofLp).singularValue i = 0 := by
          rw [Matrix.singularValue_def]
          exact (gaussianMatrix N n (x - y).ofLp).toEuclideanLin.singularValues_of_finrank_le
            (by simpa [finrank_euclideanSpace_fin] using hin)
        rw [h0, zero_pow two_ne_zero]
      exact heq.le
  have hnorm : ∑ i : Fin n, (gaussianMatrix N n (x - y).ofLp).singularValue i ^ 2 =
      ‖x - y‖ ^ 2 := by
    simpa only [WithLp.toLp_ofLp] using sum_sq_singularValue_gaussianMatrix_eq (x - y).ofLp
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Matrix.singularValue_nonneg _ _)
    (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow]
  change (∑ i : Fin r, (gaussianMatrix N n (x - y).ofLp).singularValue i) ^ 2 ≤
    Real.sqrt r ^ 2 * ‖x - y‖ ^ 2
  rw [Real.sq_sqrt (Nat.cast_nonneg r)]
  exact hcs.trans (mul_le_mul_of_nonneg_left (hsum_le.trans_eq hnorm) (Nat.cast_nonneg r))

/-- **One-sided Gaussian Lipschitz concentration for the top-`r` singular-value sum**:
for `1 ≤ r` and `0 ≤ ε`, the upper deviation above the mean has probability at most
`exp(-ε² / (2 r))`. -/
theorem measureReal_pi_gaussianReal_sum_singularValue_sub_integral_ge_le
    (N n r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real
        {ω | ε ≤ (∑ i : Fin r, (gaussianMatrix N n ω).singularValue i) -
          ∫ y, (∑ i : Fin r, (gaussianMatrix N n y).singularValue i)
            ∂(Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1)} ≤
      Real.exp (-ε ^ 2 / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := fun ω : Fin N × Fin n → ℝ ↦ ∑ i : Fin r, (gaussianMatrix N n ω).singularValue i)
    (lipschitzWith_sum_singularValue_gaussianMatrix N n r) hε
  change (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real _ ≤
    Real.exp (-ε ^ 2 / (2 * Real.sqrt r ^ 2)) at htail
  rwa [Real.sq_sqrt hr_pos.le] at htail

/-- **Two-sided Gaussian Lipschitz concentration for the top-`r` singular-value sum**:
for `1 ≤ r` and `0 ≤ ε`, the two-sided deviation from the mean has probability at most
`2 exp(-ε² / (2 r))`. -/
theorem measureReal_pi_gaussianReal_abs_sum_singularValue_sub_integral_ge_le
    (N n r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real
        {ω | ε ≤ |(∑ i : Fin r, (gaussianMatrix N n ω).singularValue i) -
          ∫ y, (∑ i : Fin r, (gaussianMatrix N n y).singularValue i)
            ∂(Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have htail := measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
    (f := fun ω : Fin N × Fin n → ℝ ↦ ∑ i : Fin r, (gaussianMatrix N n ω).singularValue i)
    (lipschitzWith_sum_singularValue_gaussianMatrix N n r) hε
  change (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real _ ≤
    2 * Real.exp (-ε ^ 2 / (2 * Real.sqrt r ^ 2)) at htail
  rwa [Real.sq_sqrt hr_pos.le] at htail

end GaussianMatrixLipschitz

/-! ### 3. Gordon Minimax Expectation Lower Bound for the Smallest Singular Value -/

section GordonMinSingularValue

private lemma integrable_singularValue_gaussianMatrix (N n k : ℕ) :
    Integrable (fun ω : Fin N × Fin n → ℝ ↦ (gaussianMatrix N n ω).singularValue k)
      (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1) := by
  set μ : Measure (Fin N × Fin n → ℝ) := Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1
  have hlip := lipschitzWith_singularValue_gaussianMatrix N n k
  have hcont : Continuous (fun ω : Fin N × Fin n → ℝ ↦ (gaussianMatrix N n ω).singularValue k) := by
    have h1 := hlip.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ))
    simpa only [Function.comp_def, WithLp.ofLp_toLp] using h1
  refine (integrable_norm_toLp_pi_gaussianReal (ι := Fin N × Fin n)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h0 : (gaussianMatrix N n (0 : Fin N × Fin n → ℝ)).singularValue k = 0 := by
    have hz : gaussianMatrix N n (0 : Fin N × Fin n → ℝ) = 0 := by ext i j; simp
    rw [hz, Matrix.singularValue_zero]
  have hdist := hlip.dist_le_mul (WithLp.toLp 2 ω) (0 : EuclideanSpace ℝ (Fin N × Fin n))
  simp only [Real.dist_eq, dist_zero_right, NNReal.coe_one, one_mul] at hdist
  change |(gaussianMatrix N n ω).singularValue k -
      (gaussianMatrix N n (0 : Fin N × Fin n → ℝ)).singularValue k| ≤ ‖WithLp.toLp 2 ω‖ at hdist
  rw [h0, sub_zero] at hdist
  simpa only [Real.norm_eq_abs] using hdist

private lemma sphere_nonempty_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
  simp

private lemma gordon_net_lower_bound {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {η : ℝ≥0} (hη0 : η ≠ 0) :
    (1 - (η : ℝ)) * gaussianNormMean N - gaussianNormMean n ≤
      (∫ ω, (gaussianMatrix N n ω).singularValue (n - 1)
        ∂(Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1)) +
      (η : ℝ) * ∫ ω, ‖WithLp.toLp 2 ω‖
        ∂(Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1) := by
  obtain ⟨I, hIsub, hIcov, _⟩ := exists_finset_isCover_sphere_euclideanSpace n hη0
  obtain ⟨J, hJsub, hJcov, _⟩ := exists_finset_isCover_sphere_euclideanSpace N hη0
  have hI_nonempty : I.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := sphere_nonempty_euclideanSpace hn
    obtain ⟨u, huI, _⟩ := hIcov hu₀
    exact ⟨u, huI⟩
  have hJ_nonempty : J.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := sphere_nonempty_euclideanSpace hN
    obtain ⟨v, hvJ, _⟩ := hJcov hv₀
    exact ⟨v, hvJ⟩
  let _ : Nonempty {u // u ∈ I} := ⟨⟨hI_nonempty.choose, hI_nonempty.choose_spec⟩⟩
  let _ : Nonempty {v // v ∈ J} := ⟨⟨hJ_nonempty.choose, hJ_nonempty.choose_spec⟩⟩
  let A : {u // u ∈ I} → {v // v ∈ J} → (Fin N × Fin n) ⊕ Unit → ℝ :=
    fun u v ↦ Sum.elim (fun p ↦ v.1 p.1 * u.1 p.2) (fun _ ↦ 1)
  let B : {u // u ∈ I} → {v // v ∈ J} → Fin N ⊕ Fin n → ℝ :=
    fun u v ↦ Sum.elim (fun a ↦ v.1 a) (fun b ↦ u.1 b)
  let c : {u // u ∈ I} → {v // v ∈ J} → ℝ := fun _ _ ↦ 0
  have hu_norm : ∀ u : {u // u ∈ I}, ‖u.1‖ = 1 := fun u ↦
    mem_sphere_zero_iff_norm.mp (hIsub u.2)
  have hv_norm : ∀ v : {v // v ∈ J}, ‖v.1‖ = 1 := fun v ↦
    mem_sphere_zero_iff_norm.mp (hJsub v.2)
  have hu_sq : ∀ u : {u // u ∈ I}, ∑ b : Fin n, u.1 b ^ 2 = 1 := fun u ↦ by
    have h := congrArg (· ^ 2) (hu_norm u)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hv_sq : ∀ v : {v // v ∈ J}, ∑ a : Fin N, v.1 a ^ 2 = 1 := fun v ↦ by
    have h := congrArg (· ^ 2) (hv_norm v)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hu_inner_le : ∀ u₁ u₂ : {u // u ∈ I}, ∑ b : Fin n, u₁.1 b * u₂.1 b ≤ 1 := fun u₁ u₂ ↦ by
    have hcs := real_inner_le_norm u₁.1 u₂.1
    rw [hu_norm u₁, hu_norm u₂, mul_one, PiLp.inner_apply] at hcs
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hcs
  have hv_inner_le : ∀ v₁ v₂ : {v // v ∈ J}, ∑ a : Fin N, v₁.1 a * v₂.1 a ≤ 1 := fun v₁ v₂ ↦ by
    have hcs := real_inner_le_norm v₁.1 v₂.1
    rw [hv_norm v₁, hv_norm v₂, mul_one, PiLp.inner_apply] at hcs
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hcs
  have hcov_A : ∀ u₁ u₂ : {u // u ∈ I}, ∀ v₁ v₂ : {v // v ∈ J},
      ∑ x : (Fin N × Fin n) ⊕ Unit, A u₁ v₁ x * A u₂ v₂ x =
        (∑ a : Fin N, v₁.1 a * v₂.1 a) * (∑ b : Fin n, u₁.1 b * u₂.1 b) + 1 := fun u₁ u₂ v₁ v₂ ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [A, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, mul_one]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hcov_B : ∀ u₁ u₂ : {u // u ∈ I}, ∀ v₁ v₂ : {v // v ∈ J},
      ∑ y : Fin N ⊕ Fin n, B u₁ v₁ y * B u₂ v₂ y =
        (∑ a : Fin N, v₁.1 a * v₂.1 a) + (∑ b : Fin n, u₁.1 b * u₂.1 b) := fun u₁ u₂ v₁ v₂ ↦ by
    rw [Fintype.sum_sum_type]
    simp [B]
  have hvar : ∀ u v, ∑ x : (Fin N × Fin n) ⊕ Unit, A u v x ^ 2 =
      ∑ y : Fin N ⊕ Fin n, B u v y ^ 2 := fun u v ↦ by
    simp_rw [sq]
    rw [hcov_A, hcov_B]
    have h1 : ∑ a : Fin N, v.1 a * v.1 a = 1 := by simpa [sq] using hv_sq v
    have h2 : ∑ b : Fin n, u.1 b * u.1 b = 1 := by simpa [sq] using hu_sq u
    rw [h1, h2]
    ring
  have hrow : ∀ u v₁ v₂, ∑ x : (Fin N × Fin n) ⊕ Unit, A u v₁ x * A u v₂ x ≤
      ∑ y : Fin N ⊕ Fin n, B u v₁ y * B u v₂ y := fun u v₁ v₂ ↦ by
    rw [hcov_A, hcov_B]
    have h2 : ∑ b : Fin n, u.1 b * u.1 b = 1 := by simpa [sq] using hu_sq u
    rw [h2, mul_one]
  have hcross : ∀ u₁ v₁ u₂ v₂, u₁ ≠ u₂ →
      ∑ y : Fin N ⊕ Fin n, B u₁ v₁ y * B u₂ v₂ y ≤
      ∑ x : (Fin N × Fin n) ⊕ Unit, A u₁ v₁ x * A u₂ v₂ x := fun u₁ v₁ u₂ v₂ _ ↦ by
    rw [hcov_A, hcov_B]
    have hv := hv_inner_le v₁ v₂
    have hu := hu_inner_le u₁ u₂
    nlinarith
  have hgordon := gordon_minimax_integral_le A B c hvar hrow hcross
  -- Bound the RHS above by `∫ σ_{n-1}(G) + η ∫ ‖G‖_F`.
  set μ : Measure (Fin N × Fin n → ℝ) := Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1
  set μ₁ : Measure ((Fin N × Fin n) ⊕ Unit → ℝ) :=
    Measure.pi fun _ : (Fin N × Fin n) ⊕ Unit ↦ gaussianReal 0 1
  set μ₂ : Measure (Fin N ⊕ Fin n → ℝ) :=
    Measure.pi fun _ : Fin N ⊕ Fin n ↦ gaussianReal 0 1
  set μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  set μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hA_ptwise : ∀ ω : (Fin N × Fin n) ⊕ Unit → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x + c u v) ≤
        (gaussianMatrix N n (fun p ↦ ω (Sum.inl p))).singularValue (n - 1) +
        (η : ℝ) * ‖WithLp.toLp 2 (fun p : Fin N × Fin n ↦ ω (Sum.inl p))‖ +
        ω (Sum.inr ()) := by
    intro ω
    set g : Fin N × Fin n → ℝ := fun p ↦ ω (Sum.inl p)
    set M := gaussianMatrix N n g
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    let u₀ : EuclideanSpace ℝ (Fin n) :=
      M.toEuclideanLin.rightSingularBasis ⟨n - 1, by rw [hdim]; omega⟩
    have hu₀_norm : ‖u₀‖ = 1 := M.toEuclideanLin.rightSingularBasis.orthonormal.1 _
    have hu₀_val : ‖M.toEuclideanLin u₀‖ = M.singularValue (n - 1) := by
      rw [M.toEuclideanLin.norm_apply_rightSingularBasis, Matrix.singularValue_def]
    obtain ⟨u, huI, hu_dist⟩ := hIcov (mem_sphere_zero_iff_norm.mpr hu₀_norm)
    let u' : {u // u ∈ I} := ⟨u, huI⟩
    have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x + c u v) ≤
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ x : (Fin N × Fin n) ⊕ Unit, A u' v x * ω x + c u' v :=
      Finset.inf'_le _ (Finset.mem_univ u')
    refine hinf_le.trans (Finset.sup'_le _ _ fun v _ ↦ ?_)
    have hsum : ∑ x : (Fin N × Fin n) ⊕ Unit, A u' v x * ω x + c u' v =
        ⟪v.1, M.toEuclideanLin u'.1⟫_ℝ + ω (Sum.inr ()) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [A, c, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_mul, add_zero,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, M, gaussianMatrix_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum]
    have hinner : ⟪v.1, M.toEuclideanLin u'.1⟫_ℝ ≤ ‖M.toEuclideanLin u'.1‖ := by
      have hcs := real_inner_le_norm v.1 (M.toEuclideanLin u'.1)
      rwa [hv_norm v, one_mul] at hcs
    have htri : ‖M.toEuclideanLin u'.1‖ ≤
        ‖M.toEuclideanLin u₀‖ + ‖M.toEuclideanLin (u'.1 - u₀)‖ := by
      calc ‖M.toEuclideanLin u'.1‖
          = ‖M.toEuclideanLin u₀ + M.toEuclideanLin (u'.1 - u₀)‖ := by
            rw [← map_add, add_sub_cancel]
        _ ≤ ‖M.toEuclideanLin u₀‖ + ‖M.toEuclideanLin (u'.1 - u₀)‖ := norm_add_le _ _
    have hop : ‖M.toEuclideanLin (u'.1 - u₀)‖ ≤ ‖WithLp.toLp 2 g‖ * (η : ℝ) := by
      have h1 := norm_toEuclideanLin_gaussianMatrix_le g (u'.1 - u₀)
      have h2 : ‖u'.1 - u₀‖ ≤ (η : ℝ) := by
        rw [← dist_eq_norm, dist_comm]
        exact NNReal.coe_le_coe.mpr (edist_le_coe.mp hu_dist)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    linarith [hu₀_val]
  -- Bound the LHS below by `(1 - η) ‖g_N‖ - ‖h_n‖`.
  have hB_ptwise : ∀ h : Fin N ⊕ Fin n → ℝ,
      (1 - (η : ℝ)) * ‖WithLp.toLp 2 (fun a : Fin N ↦ h (Sum.inl a))‖ -
        ‖WithLp.toLp 2 (fun b : Fin n ↦ h (Sum.inr b))‖ ≤
      (Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v) := by
    intro h
    set gN : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun a : Fin N ↦ h (Sum.inl a))
    set hn_vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun b : Fin n ↦ h (Sum.inr b))
    refine Finset.le_inf' _ _ fun u _ ↦ ?_
    have hv_exists : ∃ v : {v // v ∈ J}, (1 - (η : ℝ)) * ‖gN‖ ≤ ⟪v.1, gN⟫_ℝ := by
      by_cases hg0 : gN = 0
      · refine ⟨⟨hJ_nonempty.choose, hJ_nonempty.choose_spec⟩, ?_⟩
        simp [hg0]
      · have hgnorm : 0 < ‖gN‖ := norm_pos_iff.mpr hg0
        let w : EuclideanSpace ℝ (Fin N) := ‖gN‖⁻¹ • gN
        have hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hgnorm, inv_mul_cancel₀ hgnorm.ne']
        obtain ⟨v, hvJ, hv_dist⟩ := hJcov hw
        refine ⟨⟨v, hvJ⟩, ?_⟩
        have hdiff : ‖w - v‖ ≤ (η : ℝ) := by
          rw [← dist_eq_norm]
          exact NNReal.coe_le_coe.mpr (edist_le_coe.mp hv_dist)
        have hwg : ⟪w, gN⟫_ℝ = ‖gN‖ := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
          field_simp [hgnorm.ne']
        have hcs : ⟪w - v, gN⟫_ℝ ≤ (η : ℝ) * ‖gN‖ :=
          (real_inner_le_norm (w - v) gN).trans
            (mul_le_mul_of_nonneg_right hdiff (norm_nonneg gN))
        rw [inner_sub_left, hwg] at hcs
        linarith
    obtain ⟨v, hv⟩ := hv_exists
    refine le_trans ?_ (Finset.le_sup' (f := fun v : {v // v ∈ J} ↦
        ∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v) (Finset.mem_univ v))
    have hsum : ∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v =
        ⟪v.1, gN⟫_ℝ + ⟪u.1, hn_vec⟫_ℝ := by
      rw [Fintype.sum_sum_type]
      simp only [B, c, Sum.elim_inl, Sum.elim_inr, add_zero, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, gN, hn_vec]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]
    have hu_low : -‖hn_vec‖ ≤ ⟪u.1, hn_vec⟫_ℝ := by
      have hcs := real_inner_le_norm (-u.1) hn_vec
      rw [norm_neg, hu_norm u, one_mul, inner_neg_left] at hcs
      linarith
    linarith
  -- Integrate both pointwise inequalities and combine with Gordon's minimax inequality.
  have hmp_inl₁ := measurePreserving_comp_inl (ι₁ := Fin N × Fin n) (ι₂ := Unit)
    (gaussianReal 0 1)
  have hmp_inl₂ := measurePreserving_comp_inl (ι₁ := Fin N) (ι₂ := Fin n) (gaussianReal 0 1)
  have hmp_inr₂ := measurePreserving_comp_inr (ι₁ := Fin N) (ι₂ := Fin n) (gaussianReal 0 1)
  have hmp_unit := MeasureTheory.measurePreserving_eval
    (fun _ : (Fin N × Fin n) ⊕ Unit ↦ gaussianReal 0 1) (Sum.inr ())
  have hA_int : Integrable (fun ω : (Fin N × Fin n) ⊕ Unit → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x + c u v) μ₁ := by
    have hcont : Continuous (fun ω : (Fin N × Fin n) ⊕ Unit → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
          Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
            ∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x + c u v) := by
      refine Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_
      fun_prop
    let Mbound : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
        ‖WithLp.toLp 2 (A u v)‖
    refine ((integrable_norm_toLp_pi_gaussianReal (ι := (Fin N × Fin n) ⊕ Unit)).const_mul
      Mbound).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hpt : ∀ u : {u // u ∈ I}, ∀ v : {v // v ∈ J},
        |∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x + c u v| ≤
          Mbound * ‖WithLp.toLp 2 ω‖ := fun u v ↦ by
      have hcs : |∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x| ≤
          ‖WithLp.toLp 2 (A u v)‖ * ‖WithLp.toLp 2 ω‖ := by
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
          abs_real_inner_le_norm (WithLp.toLp 2 (A u v)) (WithLp.toLp 2 ω)
      have hM : ‖WithLp.toLp 2 (A u v)‖ ≤ Mbound :=
        le_trans (Finset.le_sup' (f := fun v ↦ ‖WithLp.toLp 2 (A u v)‖) (Finset.mem_univ v))
          (Finset.le_sup' (f := fun u ↦ Finset.univ.sup' Finset.univ_nonempty
            fun v ↦ ‖WithLp.toLp 2 (A u v)‖) (Finset.mem_univ u))
      simpa only [c, add_zero] using hcs.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · refine Finset.le_inf' _ _ fun u _ ↦ le_trans ?_
        (Finset.le_sup' (f := fun v ↦ ∑ x, A u v x * ω x + c u v)
          (Finset.mem_univ ⟨hJ_nonempty.choose, hJ_nonempty.choose_spec⟩))
      exact (abs_le.mp (hpt u ⟨hJ_nonempty.choose, hJ_nonempty.choose_spec⟩)).1
    · refine (Finset.inf'_le _ (Finset.mem_univ
        ⟨hI_nonempty.choose, hI_nonempty.choose_spec⟩)).trans ?_
      exact Finset.sup'_le _ _ fun v _ ↦ (abs_le.mp (hpt _ v)).2
  have hB_int : Integrable (fun h : Fin N ⊕ Fin n → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v) μ₂ := by
    have hcont : Continuous (fun h : Fin N ⊕ Fin n → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
          Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
            ∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v) := by
      refine Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_
      fun_prop
    let Mbound : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
        ‖WithLp.toLp 2 (B u v)‖
    refine ((integrable_norm_toLp_pi_gaussianReal (ι := Fin N ⊕ Fin n)).const_mul
      Mbound).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun h ↦ ?_)
    have hpt : ∀ u : {u // u ∈ I}, ∀ v : {v // v ∈ J},
        |∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v| ≤
          Mbound * ‖WithLp.toLp 2 h‖ := fun u v ↦ by
      have hcs : |∑ y : Fin N ⊕ Fin n, B u v y * h y| ≤
          ‖WithLp.toLp 2 (B u v)‖ * ‖WithLp.toLp 2 h‖ := by
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
          abs_real_inner_le_norm (WithLp.toLp 2 (B u v)) (WithLp.toLp 2 h)
      have hM : ‖WithLp.toLp 2 (B u v)‖ ≤ Mbound :=
        le_trans (Finset.le_sup' (f := fun v ↦ ‖WithLp.toLp 2 (B u v)‖) (Finset.mem_univ v))
          (Finset.le_sup' (f := fun u ↦ Finset.univ.sup' Finset.univ_nonempty
            fun v ↦ ‖WithLp.toLp 2 (B u v)‖) (Finset.mem_univ u))
      simpa only [c, add_zero] using hcs.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · refine Finset.le_inf' _ _ fun u _ ↦ le_trans ?_
        (Finset.le_sup' (f := fun v ↦ ∑ y, B u v y * h y + c u v)
          (Finset.mem_univ ⟨hJ_nonempty.choose, hJ_nonempty.choose_spec⟩))
      exact (abs_le.mp (hpt u ⟨hJ_nonempty.choose, hJ_nonempty.choose_spec⟩)).1
    · refine (Finset.inf'_le _ (Finset.mem_univ
        ⟨hI_nonempty.choose, hI_nonempty.choose_spec⟩)).trans ?_
      exact Finset.sup'_le _ _ fun v _ ↦ (abs_le.mp (hpt _ v)).2
  have h1_int : Integrable (fun ω : (Fin N × Fin n) ⊕ Unit → ℝ ↦
      (gaussianMatrix N n (fun p ↦ ω (Sum.inl p))).singularValue (n - 1)) μ₁ :=
    hmp_inl₁.integrable_comp_of_integrable (integrable_singularValue_gaussianMatrix N n (n - 1))
  have h2_int : Integrable (fun ω : (Fin N × Fin n) ⊕ Unit → ℝ ↦
      (η : ℝ) * ‖WithLp.toLp 2 (fun p : Fin N × Fin n ↦ ω (Sum.inl p))‖) μ₁ :=
    (hmp_inl₁.integrable_comp_of_integrable
      (integrable_norm_toLp_pi_gaussianReal (ι := Fin N × Fin n))).const_mul (η : ℝ)
  have h3_int : Integrable (fun ω : (Fin N × Fin n) ⊕ Unit → ℝ ↦ ω (Sum.inr ())) μ₁ :=
    hmp_unit.integrable_comp_of_integrable
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
  have hRHS : ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ x : (Fin N × Fin n) ⊕ Unit, A u v x * ω x + c u v) ∂μ₁ ≤
      (∫ ω, (gaussianMatrix N n ω).singularValue (n - 1) ∂μ) +
        (η : ℝ) * ∫ ω, ‖WithLp.toLp 2 ω‖ ∂μ := by
    have h12 : Integrable (fun ω : (Fin N × Fin n) ⊕ Unit → ℝ ↦
        (gaussianMatrix N n (fun p ↦ ω (Sum.inl p))).singularValue (n - 1) +
        (η : ℝ) * ‖WithLp.toLp 2 (fun p : Fin N × Fin n ↦ ω (Sum.inl p))‖) μ₁ :=
      h1_int.add h2_int
    have hmono := integral_mono hA_int (h12.add h3_int) hA_ptwise
    simp only [Pi.add_apply] at hmono
    rw [integral_add h12 h3_int, integral_add h1_int h2_int, integral_const_mul] at hmono
    have hi1 : ∫ ω, (gaussianMatrix N n (fun p ↦ ω (Sum.inl p))).singularValue (n - 1) ∂μ₁ =
        ∫ ω, (gaussianMatrix N n ω).singularValue (n - 1) ∂μ :=
      integral_comp_measurePreserving hmp_inl₁
        ((lipschitzWith_singularValue_gaussianMatrix N n (n - 1)).continuous.comp
          (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ))).aestronglyMeasurable
    have hi2 : ∫ ω, ‖WithLp.toLp 2 (fun p : Fin N × Fin n ↦ ω (Sum.inl p))‖ ∂μ₁ =
        ∫ ω, ‖WithLp.toLp 2 ω‖ ∂μ :=
      integral_comp_measurePreserving hmp_inl₁
        (continuous_norm.comp
          (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ))).aestronglyMeasurable
    have hi3 : ∫ ω, ω (Sum.inr ()) ∂μ₁ = 0 := by
      have h0 := integral_comp_measurePreserving hmp_unit continuous_id.aestronglyMeasurable
      simpa only [id_eq, integral_id_gaussianReal] using h0
    rw [hi1, hi2, hi3, add_zero] at hmono
    exact hmono
  have hB1_int : Integrable (fun h : Fin N ⊕ Fin n → ℝ ↦
      (1 - (η : ℝ)) * ‖WithLp.toLp 2 (fun a : Fin N ↦ h (Sum.inl a))‖) μ₂ :=
    (hmp_inl₂.integrable_comp_of_integrable
      (integrable_norm_toLp_pi_gaussianReal (ι := Fin N))).const_mul (1 - (η : ℝ))
  have hB2_int : Integrable (fun h : Fin N ⊕ Fin n → ℝ ↦
      ‖WithLp.toLp 2 (fun b : Fin n ↦ h (Sum.inr b))‖) μ₂ :=
    hmp_inr₂.integrable_comp_of_integrable
      (integrable_norm_toLp_pi_gaussianReal (ι := Fin n))
  have hLHS : (1 - (η : ℝ)) * gaussianNormMean N - gaussianNormMean n ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun u : {u // u ∈ I} ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : {v // v ∈ J} ↦
          ∑ y : Fin N ⊕ Fin n, B u v y * h y + c u v) ∂μ₂ := by
    have hmono := integral_mono (hB1_int.sub hB2_int) hB_int hB_ptwise
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hB1_int hB2_int, integral_const_mul] at hmono
    have hiN : ∫ h, ‖WithLp.toLp 2 (fun a : Fin N ↦ h (Sum.inl a))‖ ∂μ₂ =
        gaussianNormMean N := by
      rw [gaussianNormMean_def]
      exact integral_comp_measurePreserving hmp_inl₂
        (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ))).aestronglyMeasurable
    have hin : ∫ h, ‖WithLp.toLp 2 (fun b : Fin n ↦ h (Sum.inr b))‖ ∂μ₂ =
        gaussianNormMean n := by
      rw [gaussianNormMean_def]
      exact integral_comp_measurePreserving hmp_inr₂
        (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).aestronglyMeasurable
    rw [hiN, hin] at hmono
    exact hmono
  exact hLHS.trans (hgordon.trans hRHS)

/-- **Gordon's minimax expectation lower bound (exact chi-norm form)**:
for `1 ≤ N` and `1 ≤ n`, the expected smallest singular value of an `N × n` i.i.d. standard
Gaussian matrix satisfies `𝔼[‖g_N‖] - 𝔼[‖g_n‖] ≤ 𝔼[σ_{n - 1}(G)]`. -/
theorem gaussianNormMean_sub_le_integral_minSingularValue_gaussianMatrix
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    gaussianNormMean N - gaussianNormMean n ≤
      ∫ ω, (gaussianMatrix N n ω).singularValue (n - 1)
        ∂(Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1) := by
  set μ : Measure (Fin N × Fin n → ℝ) := Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1
  set C : ℝ := gaussianNormMean N + ∫ ω, ‖WithLp.toLp 2 ω‖ ∂μ
  have hC : 0 ≤ C := add_nonneg (gaussianNormMean_nonneg N) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ηr : ℝ := ε / (C + 1)
  have hηpos : 0 < ηr := div_pos hε (by linarith)
  let η : ℝ≥0 := ⟨ηr, hηpos.le⟩
  have hη0 : η ≠ 0 := by
    intro h0
    have : ηr = 0 := congrArg NNReal.toReal h0
    linarith
  have hnet := gordon_net_lower_bound hN hn hη0
  have hηC : (η : ℝ) * C ≤ ε := by
    change ηr * C ≤ ε
    rw [show ηr * C = ε * (C / (C + 1)) by dsimp only [ηr]; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith

/-- **Gordon's minimax expectation lower bound (explicit square-root form)**:
for `1 ≤ N` and `1 ≤ n`, `√(N - 1) - √n ≤ 𝔼[σ_{n - 1}(G)]`. -/
theorem sqrt_sub_one_sub_sqrt_le_integral_minSingularValue_gaussianMatrix
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Real.sqrt ((N : ℝ) - 1) - Real.sqrt n ≤
      ∫ ω, (gaussianMatrix N n ω).singularValue (n - 1)
        ∂(Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1) := by
  have h1 := sqrt_sub_one_le_gaussianNormMean N hN
  have h2 := gaussianNormMean_le_sqrt n
  have h3 := gaussianNormMean_sub_le_integral_minSingularValue_gaussianMatrix hN hn
  linarith

end GordonMinSingularValue

/-! ### 4. Vershynin Corollary 5.35 Lower-Tail Concentration and `HasLaw` Pushforwards -/

section MinSingularValueTail

/-- **Gaussian minimum singular value lower-tail inequality (Vershynin Corollary 5.35)**:
for an `N × n` i.i.d. standard Gaussian matrix (`1 ≤ N`, `1 ≤ n`) and every `t ≥ 0`,
`ℙ(σ_{n - 1}(G) ≤ √(N - 1) - √n - t) ≤ exp(-t² / 2)`. -/
theorem measureReal_pi_gaussianReal_minSingularValue_le {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real
        {ω | (gaussianMatrix N n ω).singularValue (n - 1) ≤
          Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  set μ : Measure (Fin N × Fin n → ℝ) := Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1
  have hlip : LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin N × Fin n) ↦
        -(gaussianMatrix N n x.ofLp).singularValue (n - 1)) :=
    (lipschitzWith_singularValue_gaussianMatrix N n (n - 1)).neg
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := fun ω : Fin N × Fin n → ℝ ↦ -(gaussianMatrix N n ω).singularValue (n - 1)) hlip ht
  have hmean : ∫ y, -(gaussianMatrix N n y).singularValue (n - 1) ∂μ =
      -(∫ y, (gaussianMatrix N n y).singularValue (n - 1) ∂μ) :=
    integral_neg _
  have hgordon := sqrt_sub_one_sub_sqrt_le_integral_minSingularValue_gaussianMatrix hN hn
  have hsub : {ω : Fin N × Fin n → ℝ |
      (gaussianMatrix N n ω).singularValue (n - 1) ≤
        Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t} ⊆
      {ω : Fin N × Fin n → ℝ |
        t ≤ -(gaussianMatrix N n ω).singularValue (n - 1) -
          ∫ y, -(gaussianMatrix N n y).singularValue (n - 1) ∂μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmean]
    linarith
  calc μ.real {ω | (gaussianMatrix N n ω).singularValue (n - 1) ≤
          Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t}
      ≤ μ.real {ω | t ≤ -(gaussianMatrix N n ω).singularValue (n - 1) -
          ∫ y, -(gaussianMatrix N n y).singularValue (n - 1) ∂μ} := measureReal_mono hsub
    _ ≤ Real.exp (-t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) := htail
    _ = Real.exp (-t ^ 2 / 2) := by norm_num

private lemma measurableSet_minSingularValue_le (N n : ℕ) (c : ℝ) :
    MeasurableSet {ω : Fin N × Fin n → ℝ |
      (gaussianMatrix N n ω).singularValue (n - 1) ≤ c} := by
  have hcont : Continuous (fun ω : Fin N × Fin n → ℝ ↦
      (gaussianMatrix N n ω).singularValue (n - 1)) := by
    have h1 := (lipschitzWith_singularValue_gaussianMatrix N n (n - 1)).continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ))
    simpa only [Function.comp_def, WithLp.ofLp_toLp] using h1
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma map_smul_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun (x : ι → ℝ) i ↦ Real.sqrt (v : ℝ) * x i) =
      Measure.pi fun _ : ι ↦ gaussianReal 0 v := by
  have hmeas : Measurable (fun (x : ι → ℝ) i ↦ Real.sqrt (v : ℝ) * x i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ι → ℝ) i ↦ Real.sqrt (v : ℝ) * x i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ (Real.sqrt (v : ℝ) * ·) ⁻¹' s i) := by
    ext x
    simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : (gaussianReal 0 1).map (Real.sqrt (v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← h1]
  exact (Measure.map_apply (measurable_const.mul measurable_id) (hs i)).symm

/-- **`HasLaw` pushforward for standard i.i.d. Gaussian matrices**: if
`G : Ω → Matrix (Fin N) (Fin n) ℝ` has i.i.d. `N(0, 1)` entries under `P`, then for `1 ≤ N`,
`1 ≤ n`, and `0 ≤ t`,
`P.real {ω | (G ω).singularValue (n - 1) ≤ √(N - 1) - √n - t} ≤ exp(-t² / 2)`. -/
theorem measureReal_minSingularValue_le_of_hasLaw_pi_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {G : Ω → Matrix (Fin N) (Fin n) ℝ}
    (hG : HasLaw (fun ω (p : Fin N × Fin n) ↦ G ω p.1 p.2)
      (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (G ω).singularValue (n - 1) ≤ Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  let φ : Ω → Fin N × Fin n → ℝ := fun ω p ↦ G ω p.1 p.2
  let S : Set (Fin N × Fin n → ℝ) :=
    {x | (gaussianMatrix N n x).singularValue (n - 1) ≤
      Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t}
  have hS : MeasurableSet S := measurableSet_minSingularValue_le N n _
  have hpre : {ω | (G ω).singularValue (n - 1) ≤
      Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t} = φ ⁻¹' S := by
    ext ω
    have hmat : gaussianMatrix N n (φ ω) = G ω := by
      ext i j
      rfl
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hmat]
  rw [hpre]
  have hmap : (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real S = P.real (φ ⁻¹' S) := by
    rw [← hG.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hG.aemeasurable hS]
  rw [← hmap]
  exact measureReal_pi_gaussianReal_minSingularValue_le hN hn ht

/-- **`HasLaw` pushforward for variance-`v` i.i.d. Gaussian matrices** (`0 < v`, e.g. `v = 1/2` for
off-diagonal GOE blocks): if `G` has i.i.d. `N(0, v)` entries under `P`, then for `1 ≤ N`, `1 ≤ n`,
and `0 ≤ t`,
`P.real {ω | (G ω).singularValue (n - 1) ≤ √v · (√(N - 1) - √n - t)} ≤ exp(-t² / 2)`. -/
theorem measureReal_minSingularValue_le_of_hasLaw_pi_gaussianReal_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {v : ℝ≥0} (hv : 0 < v) {G : Ω → Matrix (Fin N) (Fin n) ℝ}
    (hG : HasLaw (fun ω (p : Fin N × Fin n) ↦ G ω p.1 p.2)
      (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 v) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (G ω).singularValue (n - 1) ≤
        Real.sqrt (v : ℝ) * (Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t)} ≤
      Real.exp (-t ^ 2 / 2) := by
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc : 0 < c := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  let φ : Ω → Fin N × Fin n → ℝ := fun ω p ↦ G ω p.1 p.2
  let S : Set (Fin N × Fin n → ℝ) :=
    {x | (gaussianMatrix N n x).singularValue (n - 1) ≤
      c * (Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t)}
  have hS : MeasurableSet S := measurableSet_minSingularValue_le N n _
  have hpre : {ω | (G ω).singularValue (n - 1) ≤
      c * (Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t)} = φ ⁻¹' S := by
    ext ω
    have hmat : gaussianMatrix N n (φ ω) = G ω := by ext i j; rfl
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hmat]
  rw [hpre]
  have hmap1 : P.real (φ ⁻¹' S) = (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 v).real S := by
    rw [← hG.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hG.aemeasurable hS]
  have hmeas_scale : Measurable (fun (x : Fin N × Fin n → ℝ) p ↦ c * x p) :=
    Measurable.of_eval fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have hmap2 : (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 v).real S =
      (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1).real
        ((fun (x : Fin N × Fin n → ℝ) p ↦ c * x p) ⁻¹' S) := by
    rw [← map_smul_pi_gaussianReal (ι := Fin N × Fin n) v, Measure.real_def, Measure.real_def,
      Measure.map_apply hmeas_scale hS]
  have hscale_set : (fun (x : Fin N × Fin n → ℝ) p ↦ c * x p) ⁻¹' S =
      {x : Fin N × Fin n → ℝ |
        (gaussianMatrix N n x).singularValue (n - 1) ≤
          Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t} := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq]
    have hsmul : gaussianMatrix N n (fun p ↦ c * x p) = c • gaussianMatrix N n x := by
      ext i j
      simp [gaussianMatrix_apply]
    have hsv : (c • gaussianMatrix N n x).singularValue (n - 1) =
        c * (gaussianMatrix N n x).singularValue (n - 1) := by
      rw [Matrix.singularValue_def, Matrix.singularValue_def, map_smul,
        LinearMap.singularValues_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_of_pos hc]
    rw [hsmul, hsv]
    exact mul_le_mul_iff_right₀ hc
  rw [hmap1, hmap2, hscale_set]
  exact measureReal_pi_gaussianReal_minSingularValue_le hN hn ht

/-- **Additive-margin `HasLaw` form for variance-`v` i.i.d. Gaussian matrices** (`0 < v`):
for `1 ≤ N`, `1 ≤ n`, and `0 ≤ s`,
`P.real {ω | (G ω).singularValue (n - 1) ≤ √v · (√(N - 1) - √n) - s} ≤ exp(-s² / (2 v))`. -/
theorem measureReal_minSingularValue_le_sub_of_hasLaw_pi_gaussianReal_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {v : ℝ≥0} (hv : 0 < v) {G : Ω → Matrix (Fin N) (Fin n) ℝ}
    (hG : HasLaw (fun ω (p : Fin N × Fin n) ↦ G ω p.1 p.2)
      (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 v) P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | (G ω).singularValue (n - 1) ≤
        Real.sqrt (v : ℝ) * (Real.sqrt ((N : ℝ) - 1) - Real.sqrt n) - s} ≤
      Real.exp (-s ^ 2 / (2 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hvpos
  set t : ℝ := s / Real.sqrt (v : ℝ)
  have ht : 0 ≤ t := div_nonneg hs hsqrt_pos.le
  have h1 := measureReal_minSingularValue_le_of_hasLaw_pi_gaussianReal_var hN hn hv hG ht
  have hmul : Real.sqrt (v : ℝ) * (Real.sqrt ((N : ℝ) - 1) - Real.sqrt n - t) =
      Real.sqrt (v : ℝ) * (Real.sqrt ((N : ℝ) - 1) - Real.sqrt n) - s := by
    dsimp only [t]
    rw [mul_sub, mul_div_cancel₀ _ hsqrt_pos.ne']
  have hexp : -t ^ 2 / 2 = -s ^ 2 / (2 * (v : ℝ)) := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt hvpos.le]
    ring
  rwa [hmul, hexp] at h1

end MinSingularValueTail

/-! ### 5. Non-Degenerate Concrete Witnesses -/

section Witnesses

private lemma singularValue_zero_fin_col_one {N : ℕ} (ω : Fin N × Fin 1 → ℝ) :
    (gaussianMatrix N 1 ω).singularValue 0 = ‖WithLp.toLp 2 (fun i : Fin N ↦ ω (i, 0))‖ := by
  rw [Matrix.singularValue_def]
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  rw [(gaussianMatrix N 1 ω).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one h1 hu,
    Finsupp.single_eq_same]
  congr 1
  ext i
  simp [Matrix.toLpLin_apply, gaussianMatrix_apply]

/-- **Concrete `2 × 1` standard Gaussian matrix witness**: the sole singular value equals the
Euclidean norm of the column, its expectation equals `gaussianNormMean 2 ≥ 1` (strictly exceeding
the Gordon lower bound `√(2 - 1) - √1 = 0`), and the lower-tail bound holds at every `t ≥ 0`. -/
theorem gaussianMatrix_two_one_minSingularValue_witness :
    (∀ ω : Fin 2 × Fin 1 → ℝ,
      (gaussianMatrix 2 1 ω).singularValue 0 = ‖WithLp.toLp 2 (fun i : Fin 2 ↦ ω (i, 0))‖) ∧
      (1 : ℝ) ≤ ∫ ω, (gaussianMatrix 2 1 ω).singularValue 0
        ∂(Measure.pi fun _ : Fin 2 × Fin 1 ↦ gaussianReal 0 1) ∧
      Real.sqrt ((2 : ℝ) - 1) - Real.sqrt (1 : ℕ) = 0 := by
  refine ⟨fun ω ↦ singularValue_zero_fin_col_one ω, ?_, by norm_num⟩
  have hmp : MeasurePreserving (fun (ω : Fin 2 × Fin 1 → ℝ) (i : Fin 2) ↦ ω (i, 0))
      (Measure.pi fun _ : Fin 2 × Fin 1 ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    have hmeas : Measurable (fun (ω : Fin 2 × Fin 1 → ℝ) (i : Fin 2) ↦ ω (i, 0)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i, 0)
    refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun (ω : Fin 2 × Fin 1 → ℝ) (i : Fin 2) ↦ ω (i, 0)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun p : Fin 2 × Fin 1 ↦ s p.1) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Prod.forall,
        Fin.forall_fin_one]
    rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
    simp
  have hint : ∫ ω, (gaussianMatrix 2 1 ω).singularValue 0
      ∂(Measure.pi fun _ : Fin 2 × Fin 1 ↦ gaussianReal 0 1) = gaussianNormMean 2 := by
    simp_rw [singularValue_zero_fin_col_one]
    rw [gaussianNormMean_def]
    exact integral_comp_measurePreserving hmp
      (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))).aestronglyMeasurable
  rw [hint]
  have h1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) - 1) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
  exact h1.trans (sqrt_sub_one_le_gaussianNormMean 2 (by omega))

/-- **Concrete `5 × 1` positive-threshold witness**: `√(5 - 1) - √1 = 1 > 0`, giving the strictly
nontrivial lower-tail bound `ℙ(σ_0(G) ≤ 1 / 2) ≤ exp(-1 / 8) < 1`. -/
theorem gaussianMatrix_five_one_minSingularValue_witness :
    Real.sqrt ((5 : ℝ) - 1) - Real.sqrt (1 : ℕ) = 1 ∧
      (Measure.pi fun _ : Fin 5 × Fin 1 ↦ gaussianReal 0 1).real
        {ω | (gaussianMatrix 5 1 ω).singularValue 0 ≤ (1 / 2 : ℝ)} ≤
        Real.exp (-1 / 8) ∧
      Real.exp (-1 / 8) < 1 := by
  have hthresh : Real.sqrt (((5 : ℕ) : ℝ) - 1) - Real.sqrt ((1 : ℕ) : ℝ) = 1 := by
    rw [show (((5 : ℕ) : ℝ) - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    norm_num
  have htail := measureReal_pi_gaussianReal_minSingularValue_le (N := 5) (n := 1)
    (by omega) (by omega) (t := 1 / 2) (by norm_num)
  rw [hthresh] at htail
  have hlt : Real.exp (-1 / 8) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  rw [Nat.cast_ofNat] at hthresh
  rw [Nat.sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show -((1 / 2 : ℝ) ^ 2) / 2 = -1 / 8 by norm_num] at htail
  exact ⟨hthresh, htail, hlt⟩

end Witnesses

end ProbabilityTheory
