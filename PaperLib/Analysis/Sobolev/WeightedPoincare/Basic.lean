module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Asymmetric Weighted Poincaré Constants and Tensorization on Euclidean Space

This module develops asymmetric weighted Poincaré inequalities on Euclidean spaces
`EuclideanSpace ℝ (Fin d)` with respect to pairs of weights `(v, w)` and establishes their
asymmetric tensorization across `EuclideanSpace ℝ (Fin (d₁ + d₂))`.

## Main declarations

* `PaperLib.MeasureTheory.IsBoundedSmooth`: smooth maps `u : EuclideanSpace ℝ (Fin d) → F` whose
  iterated Fréchet derivatives of every order are uniformly bounded.
* `PaperLib.MeasureTheory.euclidGradNormSq`: squared Euclidean gradient norm
  `∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2`.
* `PaperLib.MeasureTheory.SupportsWeightedPoincare`,
  `PaperLib.MeasureTheory.weightedPoincareConstant`: asymmetric weighted Poincaré predicate and
  optimal constant `C_P(v, w) : ℝ≥0∞`.
* `PaperLib.MeasureTheory.supportsWeightedPoincare_iff_real`: equivalence between complex-valued and
  real-valued `IsBoundedSmooth` test functions.
* `PaperLib.MeasureTheory.supportsWeightedPoincare_mono_weights`,
  `PaperLib.MeasureTheory.weightedPoincareConstant_mono_weights`,
  `PaperLib.MeasureTheory.weightedPoincareConstant_const_mul`: comparison and scaling laws for
  weights.
* `PaperLib.MeasureTheory.supportsWeightedPoincare_indicator_ball`: finite weighted Poincaré
  constant for the indicator of an open ball `Metric.ball 0 R` (`R > 0`).
* `PaperLib.MeasureTheory.euclideanSplitEquiv`, `PaperLib.MeasureTheory.tensorWeight`,
  `PaperLib.MeasureTheory.measurePreserving_euclideanSplitEquiv`: canonical coordinate-splitting
  linear isometry equivalence and tensor-product weight on `EuclideanSpace ℝ (Fin (d₁ + d₂))`.
* `PaperLib.MeasureTheory.weightedPoincareConstant_tensorWeight_le`: asymmetric tensorization
  `C_P(v₁ ⊗ v₂, w₁ ⊗ w₂) ≤ max (C_P(v₁, w₁)) (C_P(v₂, w₂))` for probability densities `v₁ ≤ w₁`
  and `v₂ ≤ w₂`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Smooth Functions with Uniformly Bounded Derivatives -/

section BoundedSmooth

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth maps `u : EuclideanSpace ℝ (Fin d) → F` whose iterated Fréchet derivatives of all orders
are uniformly bounded on `EuclideanSpace ℝ (Fin d)`. -/
def IsBoundedSmooth (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ n : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ M

theorem isBoundedSmooth_def (u : EuclideanSpace ℝ (Fin d) → F) :
    IsBoundedSmooth u =
      (ContDiff ℝ ∞ u ∧ ∀ n : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ M) := by
  rfl

@[grind =]
theorem isBoundedSmooth_iff {u : EuclideanSpace ℝ (Fin d) → F} :
    IsBoundedSmooth u ↔
      ContDiff ℝ ∞ u ∧ ∀ n : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ M :=
  Iff.rfl

/-- An `IsBoundedSmooth` map is `C^∞`. -/
theorem IsBoundedSmooth.contDiff {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoundedSmooth u) :
    ContDiff ℝ ∞ u :=
  hu.1

/-- Every iterated Fréchet derivative of an `IsBoundedSmooth` map is uniformly bounded. -/
theorem IsBoundedSmooth.bounded_iteratedFDeriv {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoundedSmooth u) (n : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ M :=
  hu.2 n

/-- An `IsBoundedSmooth` map is uniformly bounded in norm. -/
theorem IsBoundedSmooth.bounded {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoundedSmooth u) :
    ∃ M : ℝ, ∀ x, ‖u x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hu.2 0
  exact ⟨M, fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hM x⟩

/-- The first Fréchet derivative of an `IsBoundedSmooth` map is uniformly bounded in operator
norm. -/
theorem IsBoundedSmooth.bounded_fderiv {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoundedSmooth u) :
    ∃ M : ℝ, ∀ x, ‖fderiv ℝ u x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hu.2 1
  exact ⟨M, fun x ↦ by simpa only [norm_iteratedFDeriv_one] using hM x⟩

/-- Post-composing an `IsBoundedSmooth` map with a continuous `ℝ`-linear map preserves
`IsBoundedSmooth`. -/
private theorem IsBoundedSmooth.continuousLinearMap_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoundedSmooth u) :
    IsBoundedSmooth (fun x ↦ L (u x)) := by
  refine ⟨L.contDiff.comp hu.contDiff, fun n ↦ ?_⟩
  obtain ⟨M, hM⟩ := hu.bounded_iteratedFDeriv n
  refine ⟨‖L‖ * max M 0, fun x ↦ ?_⟩
  have hcomp : iteratedFDeriv ℝ n (L ∘ u) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ n u x) :=
    L.iteratedFDeriv_comp_left hu.contDiff.contDiffAt (by simp)
  calc
    ‖iteratedFDeriv ℝ n (fun y ↦ L (u y)) x‖
      = ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ n u x)‖ :=
        congr_arg norm hcomp
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n u x‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (norm_nonneg L)

/-- `IsBoundedSmooth` is closed under pointwise addition. -/
theorem IsBoundedSmooth.add {u₁ u₂ : EuclideanSpace ℝ (Fin d) → F}
    (hu₁ : IsBoundedSmooth u₁) (hu₂ : IsBoundedSmooth u₂) :
    IsBoundedSmooth (fun x ↦ u₁ x + u₂ x) := by
  refine ⟨hu₁.contDiff.add hu₂.contDiff, fun n ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := hu₁.bounded_iteratedFDeriv n
  obtain ⟨M₂, hM₂⟩ := hu₂.bounded_iteratedFDeriv n
  refine ⟨M₁ + M₂, fun x ↦ ?_⟩
  have hadd : iteratedFDeriv ℝ n (u₁ + u₂) x =
      iteratedFDeriv ℝ n u₁ x + iteratedFDeriv ℝ n u₂ x :=
    iteratedFDeriv_add_apply (hu₁.contDiff.contDiffAt.of_le (by simp))
      (hu₂.contDiff.contDiffAt.of_le (by simp))
  exact (congr_arg norm hadd).le.trans ((norm_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x)))

/-- `IsBoundedSmooth` is closed under scalar multiplication by a constant in a normed `ℝ`-algebra
acting on `F`. -/
theorem IsBoundedSmooth.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    (c : 𝕜) {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsBoundedSmooth u) :
    IsBoundedSmooth (fun x ↦ c • u x) :=
  hu.continuousLinearMap_comp (ContinuousLinearMap.lsmul ℝ 𝕜 c)

/-- `IsBoundedSmooth` is closed under pointwise subtraction. -/
theorem IsBoundedSmooth.sub {u₁ u₂ : EuclideanSpace ℝ (Fin d) → F}
    (hu₁ : IsBoundedSmooth u₁) (hu₂ : IsBoundedSmooth u₂) :
    IsBoundedSmooth (fun x ↦ u₁ x - u₂ x) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hu₁.add (hu₂.smul (-1 : ℝ))

/-- Constant maps are `IsBoundedSmooth`. -/
theorem IsBoundedSmooth.const (c : F) :
    IsBoundedSmooth (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨contDiff_const, fun n ↦ ⟨‖c‖, fun x ↦ ?_⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [iteratedFDeriv_const_of_ne hn]

/-- Every compactly supported `C^∞` map on `EuclideanSpace ℝ (Fin d)` is `IsBoundedSmooth`. -/
theorem IsBoundedSmooth.of_hasCompactSupport {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    IsBoundedSmooth u :=
  ⟨hu, fun n ↦ (hc.iteratedFDeriv n).exists_bound_of_continuous
    (hu.continuous_iteratedFDeriv (by simp))⟩

end BoundedSmooth

section BoundedSmoothComplex

variable {d : ℕ}

/-- Taking the real part preserves `IsBoundedSmooth`. -/
theorem IsBoundedSmooth.re {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : IsBoundedSmooth u) :
    IsBoundedSmooth (fun x ↦ (u x).re) :=
  hu.continuousLinearMap_comp Complex.reCLM

/-- Taking the imaginary part preserves `IsBoundedSmooth`. -/
theorem IsBoundedSmooth.im {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : IsBoundedSmooth u) :
    IsBoundedSmooth (fun x ↦ (u x).im) :=
  hu.continuousLinearMap_comp Complex.imCLM

/-- Embedding a real-valued `IsBoundedSmooth` map into `ℂ` preserves `IsBoundedSmooth`. -/
theorem IsBoundedSmooth.ofReal_comp {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedSmooth u) :
    IsBoundedSmooth (fun x ↦ (u x : ℂ)) :=
  hu.continuousLinearMap_comp Complex.ofRealCLM

end BoundedSmoothComplex

/-! ### 2. Squared Euclidean Gradient Norm -/

section EuclidGradNormSq

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Squared Euclidean gradient norm of `u : EuclideanSpace ℝ (Fin d) → F` at `x`, defined as the
sum of squared norms of the directional derivatives along the standard orthonormal basis. -/
def euclidGradNormSq (u : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2

theorem euclidGradNormSq_def (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGradNormSq u x =
      ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem euclidGradNormSq_apply (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGradNormSq u x =
      ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  rfl

/-- `euclidGradNormSq u x` is always nonnegative. -/
theorem euclidGradNormSq_nonneg (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclidGradNormSq u x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Euclidean gradient norm of a constant map vanishes identically. -/
theorem euclidGradNormSq_const (c : F) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGradNormSq (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  simp

/-- Scaling `u` by a scalar `c` scales `euclidGradNormSq` by `‖c‖ ^ 2`. -/
theorem euclidGradNormSq_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGradNormSq (fun y ↦ c • u y) x = ‖c‖ ^ 2 * euclidGradNormSq u x := by
  have hfderiv : fderiv ℝ (fun y ↦ c • u y) x = c • fderiv ℝ u x :=
    congr_fun (fderiv_const_smul_field (f := u) c) x
  rw [euclidGradNormSq_def, euclidGradNormSq_def, hfderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, norm_smul, mul_pow]

/-- Pointwise operator-norm bound `euclidGradNormSq u x ≤ d * ‖fderiv ℝ u x‖ ^ 2`. -/
private lemma euclidGradNormSq_le_dim_mul_norm_fderiv_sq (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGradNormSq u x ≤ (d : ℝ) * ‖fderiv ℝ u x‖ ^ 2 := by
  rw [euclidGradNormSq_def]
  calc
    ∑ i : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2
      ≤ ∑ _i : Fin d, ‖fderiv ℝ u x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ‖fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖fderiv ℝ u x‖ := by
          calc
            ‖fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))‖
              ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                (fderiv ℝ u x).le_opNorm _
            _ = ‖fderiv ℝ u x‖ := by simp
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (d : ℝ) * ‖fderiv ℝ u x‖ ^ 2 := by simp

/-- If `u` is `IsBoundedSmooth`, then `euclidGradNormSq u` is continuous. -/
theorem IsBoundedSmooth.continuous_euclidGradNormSq {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoundedSmooth u) :
    Continuous (euclidGradNormSq u) := by
  unfold euclidGradNormSq
  have hf : Continuous (fderiv ℝ u) := hu.contDiff.continuous_fderiv (by simp)
  fun_prop

/-- If `u` is `IsBoundedSmooth`, then `euclidGradNormSq u` is uniformly bounded. -/
theorem IsBoundedSmooth.bounded_euclidGradNormSq {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsBoundedSmooth u) :
    ∃ M : ℝ, ∀ x, euclidGradNormSq u x ≤ M := by
  obtain ⟨M, hM⟩ := hu.bounded_fderiv
  refine ⟨(d : ℝ) * max M 0 ^ 2, fun x ↦ ?_⟩
  refine (euclidGradNormSq_le_dim_mul_norm_fderiv_sq u x).trans ?_
  gcongr
  exact (hM x).trans (le_max_left M 0)

end EuclidGradNormSq

section EuclidGradNormSqRealComplex

variable {d : ℕ}

/-- For any real-valued function `u : EuclideanSpace ℝ (Fin d) → ℝ` (whether differentiable at `x`
or not), `euclidGradNormSq u x` equals the squared operator norm `‖fderiv ℝ u x‖ ^ 2`. -/
theorem euclidGradNormSq_real_eq_norm_fderiv_sq (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGradNormSq u x = ‖fderiv ℝ u x‖ ^ 2 := by
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, PiLp.norm_sq_eq_of_L2, euclidGradNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x)
      (EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hinner
  rw [hinner]

/-- For a complex-valued function `u : EuclideanSpace ℝ (Fin d) → ℂ` differentiable at `x`,
`euclidGradNormSq u x` splits into the sum of the squared gradient norms of `Re u` and `Im u`. -/
theorem euclidGradNormSq_complex_eq_add {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    euclidGradNormSq u x =
      euclidGradNormSq (fun y ↦ (u y).re) x + euclidGradNormSq (fun y ↦ (u y).im) x := by
  rw [euclidGradNormSq_def, euclidGradNormSq_def, euclidGradNormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : fderiv ℝ (fun y ↦ (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.reCLM.fderiv] using
      fderiv_comp x Complex.reCLM.differentiableAt hu
  have him : fderiv ℝ (fun y ↦ (u y).im) x = Complex.imCLM.comp (fderiv ℝ u x) := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.imCLM.fderiv] using
      fderiv_comp x Complex.imCLM.differentiableAt hu
  rw [hre, him, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

end EuclidGradNormSqRealComplex

/-! ### 3. Asymmetric Weighted Poincaré Predicate and Optimal Constant -/

section WeightedPoincare

variable {d : ℕ}

/-- A pair of weights `(v, w)` on `EuclideanSpace ℝ (Fin d)` supports an asymmetric weighted
Poincaré inequality with constant `C` if `0 ≤ C` and for every `u` satisfying `IsBoundedSmooth u`,
`⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ≤ C * ∫⁻ x, ENNReal.ofReal (|∇u x|² * w x)`.
-/
def SupportsWeightedPoincare (v w : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℂ, IsBoundedSmooth u →
    (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume

theorem supportsWeightedPoincare_def (v w : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) :
    SupportsWeightedPoincare v w C =
      (0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℂ, IsBoundedSmooth u →
        (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume) := by
  rfl

@[grind =]
theorem supportsWeightedPoincare_iff {v w : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} :
    SupportsWeightedPoincare v w C ↔
      0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℂ, IsBoundedSmooth u →
        (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume :=
  Iff.rfl

/-- The optimal asymmetric weighted Poincaré constant `C_P(v, w) : ℝ≥0∞`, defined as the infimum
over all `C : ℝ≥0` such that `SupportsWeightedPoincare v w C`. If no finite constant exists, the
infimum over the empty subtype evaluates to `⊤`. -/
def weightedPoincareConstant (v w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // SupportsWeightedPoincare v w C}, (C.1 : ℝ≥0∞)

theorem weightedPoincareConstant_def (v w : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedPoincareConstant v w =
      ⨅ C : {C : ℝ≥0 // SupportsWeightedPoincare v w C}, (C.1 : ℝ≥0∞) := by
  rfl

/-- Monotonicity of `SupportsWeightedPoincare` in the constant `C`. -/
theorem SupportsWeightedPoincare.mono {v w : EuclideanSpace ℝ (Fin d) → ℝ} {C C' : ℝ}
    (h : SupportsWeightedPoincare v w C) (hle : C ≤ C') :
    SupportsWeightedPoincare v w C' := by
  refine ⟨h.1.trans hle, fun u hu ↦ (h.2 u hu).trans ?_⟩
  gcongr

/-- Any admissible constant `C` bounds `weightedPoincareConstant v w` from above. -/
theorem SupportsWeightedPoincare.weightedPoincareConstant_le {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ} (h : SupportsWeightedPoincare v w C) :
    weightedPoincareConstant v w ≤ ENNReal.ofReal C := by
  rw [weightedPoincareConstant_def, ENNReal.ofReal_eq_coe_nnreal h.1]
  exact iInf_le (fun p : {C : ℝ≥0 // SupportsWeightedPoincare v w C} ↦ (p.1 : ℝ≥0∞))
    ⟨⟨C, h.1⟩, h⟩

/-- Characterization of `weightedPoincareConstant v w < r`. -/
theorem weightedPoincareConstant_lt_iff {v w : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ≥0∞} :
    weightedPoincareConstant v w < r ↔
      ∃ C : ℝ≥0, SupportsWeightedPoincare v w C ∧ (C : ℝ≥0∞) < r := by
  rw [weightedPoincareConstant_def, iInf_lt_iff, Subtype.exists]
  exact ⟨fun ⟨C, hC, hlt⟩ ↦ ⟨C, hC, hlt⟩, fun ⟨C, hC, hlt⟩ ↦ ⟨C, hC, hlt⟩⟩

/-- `weightedPoincareConstant v w` is finite if and only if `(v, w)` supports a weighted Poincaré
inequality with some nonnegative real constant `C`. -/
theorem weightedPoincareConstant_ne_top_iff {v w : EuclideanSpace ℝ (Fin d) → ℝ} :
    weightedPoincareConstant v w ≠ ⊤ ↔ ∃ C : ℝ, SupportsWeightedPoincare v w C := by
  rw [← lt_top_iff_ne_top, weightedPoincareConstant_lt_iff]
  constructor
  · rintro ⟨C, hC, -⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨⟨C, hC.1⟩, hC, ENNReal.coe_lt_top⟩

/-- Equivalence between complex-valued and real-valued `IsBoundedSmooth` test functions in
`SupportsWeightedPoincare` for measurable weights `v`. -/
theorem supportsWeightedPoincare_iff_real {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Measurable v) {C : ℝ} :
    SupportsWeightedPoincare v w C ↔
      0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, IsBoundedSmooth u →
        (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume := by
  constructor
  · rintro ⟨hC, hall⟩
    refine ⟨hC, fun u hu ↦ ?_⟩
    have hcomplex := hall (fun x ↦ (u x : ℂ)) hu.ofReal_comp
    have hgrad : ∀ x, euclidGradNormSq (fun y ↦ (u y : ℂ)) x = euclidGradNormSq u x := by
      intro x
      have hdiff : DifferentiableAt ℝ (fun y ↦ (u y : ℂ)) x :=
        hu.ofReal_comp.contDiff.differentiable (by simp) x
      rw [euclidGradNormSq_complex_eq_add hdiff]
      simp only [Complex.ofReal_re, Complex.ofReal_im, euclidGradNormSq_const, add_zero]
    simp_rw [hgrad] at hcomplex
    refine le_trans ?_ hcomplex
    refine le_iInf fun c : ℂ ↦ (iInf_le _ c.re).trans (lintegral_mono fun x ↦ ?_)
    rcases le_or_gt 0 (v x) with hvx | hvx
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hvx)
      have hsub_re : ((u x : ℂ) - c).re = u x - c.re := by simp
      have hle : |u x - c.re| ≤ ‖(u x : ℂ) - c‖ := by
        rw [← hsub_re]
        exact Complex.abs_re_le_norm _
      simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    · have h1 : ‖u x - c.re‖ ^ 2 * v x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hvx.le
      rw [ENNReal.ofReal_of_nonpos h1]
      exact bot_le
  · rintro ⟨hC, hreal⟩
    refine ⟨hC, fun u hu ↦ ?_⟩
    have hre := hreal (fun x ↦ (u x).re) hu.re
    have him := hreal (fun x ↦ (u x).im) hu.im
    have hlhs : (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
        (⨅ a : ℝ, ∫⁻ x, ENNReal.ofReal (‖(u x).re - a‖ ^ 2 * v x) ∂volume) +
          (⨅ b : ℝ, ∫⁻ x, ENNReal.ofReal (‖(u x).im - b‖ ^ 2 * v x) ∂volume) := by
      rw [ENNReal.iInf_add]
      refine le_iInf fun a : ℝ ↦ ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun b : ℝ ↦ ?_
      refine (iInf_le _ (⟨a, b⟩ : ℂ)).trans ?_
      have hmeas_a : Measurable (fun x ↦ ENNReal.ofReal (‖(u x).re - a‖ ^ 2 * v x)) :=
        ENNReal.measurable_ofReal.comp
          ((((hu.re.contDiff.continuous.sub continuous_const).norm.pow 2).measurable).mul hv)
      rw [← lintegral_add_left hmeas_a]
      refine lintegral_mono fun x ↦ ?_
      rcases le_or_gt 0 (v x) with hvx | hvx
      · have hnorm : ‖u x - (⟨a, b⟩ : ℂ)‖ ^ 2 =
            ‖(u x).re - a‖ ^ 2 + ‖(u x).im - b‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Real.norm_eq_abs, sq_abs]
          ring
        rw [hnorm, add_mul,
          ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hvx) (mul_nonneg (sq_nonneg _) hvx)]
      · have h0 : ‖u x - (⟨a, b⟩ : ℂ)‖ ^ 2 * v x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hvx.le
        rw [ENNReal.ofReal_of_nonpos h0]
        exact bot_le
    have hrhs :
        (∫⁻ x, ENNReal.ofReal (euclidGradNormSq (fun y ↦ (u y).re) x * w x) ∂volume) +
          (∫⁻ x, ENNReal.ofReal (euclidGradNormSq (fun y ↦ (u y).im) x * w x) ∂volume) ≤
          ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume := by
      refine (le_lintegral_add _ _).trans (lintegral_mono fun x ↦ ?_)
      have hdiff : DifferentiableAt ℝ u x := hu.contDiff.differentiable (by simp) x
      rcases le_or_gt 0 (w x) with hwx | hwx
      · rw [euclidGradNormSq_complex_eq_add hdiff, add_mul, ENNReal.ofReal_add
          (mul_nonneg (euclidGradNormSq_nonneg _ _) hwx)
          (mul_nonneg (euclidGradNormSq_nonneg _ _) hwx)]
      · have h1 : euclidGradNormSq (fun y ↦ (u y).re) x * w x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (euclidGradNormSq_nonneg _ _) hwx.le
        have h2 : euclidGradNormSq (fun y ↦ (u y).im) x * w x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (euclidGradNormSq_nonneg _ _) hwx.le
        rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, add_zero]
        exact bot_le
    calc
      (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume)
        ≤ (⨅ a : ℝ, ∫⁻ x, ENNReal.ofReal (‖(u x).re - a‖ ^ 2 * v x) ∂volume) +
            (⨅ b : ℝ, ∫⁻ x, ENNReal.ofReal (‖(u x).im - b‖ ^ 2 * v x) ∂volume) := hlhs
      _ ≤ ENNReal.ofReal C *
            ∫⁻ x, ENNReal.ofReal (euclidGradNormSq (fun y ↦ (u y).re) x * w x) ∂volume +
          ENNReal.ofReal C *
            ∫⁻ x, ENNReal.ofReal (euclidGradNormSq (fun y ↦ (u y).im) x * w x) ∂volume :=
          add_le_add hre him
      _ = ENNReal.ofReal C *
            ((∫⁻ x, ENNReal.ofReal (euclidGradNormSq (fun y ↦ (u y).re) x * w x) ∂volume) +
              ∫⁻ x, ENNReal.ofReal (euclidGradNormSq (fun y ↦ (u y).im) x * w x) ∂volume) := by
          rw [mul_add]
      _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume := by
          gcongr

/-- Weight-comparison principle for `SupportsWeightedPoincare`: if `v' ≤ a * v` and `b * w ≤ w'`
with `0 ≤ a` and `0 < b`, then `SupportsWeightedPoincare v w C` implies
`SupportsWeightedPoincare v' w' ((a / b) * C)`. -/
theorem supportsWeightedPoincare_mono_weights {v w v' w' : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b C : ℝ} (hv' : ∀ x, v' x ≤ a * v x) (hw' : ∀ x, b * w x ≤ w' x)
    (ha : 0 ≤ a) (hb : 0 < b) (h : SupportsWeightedPoincare v w C) :
    SupportsWeightedPoincare v' w' ((a / b) * C) := by
  have hC : 0 ≤ C := h.1
  refine ⟨mul_nonneg (div_nonneg ha hb.le) hC, fun u hu ↦ ?_⟩
  have hlhs : (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v' x) ∂volume) ≤
      ENNReal.ofReal a * ⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume := by
    rw [ENNReal.mul_iInf (by simp)]
    refine le_iInf fun c : ℂ ↦ (iInf_le _ c).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul ha]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖u x - c‖ ^ 2 * v' x ≤ ‖u x - c‖ ^ 2 * (a * v x) :=
        mul_le_mul_of_nonneg_left (hv' x) (sq_nonneg _)
      _ = a * (‖u x - c‖ ^ 2 * v x) := by ring
  have hrhs : ENNReal.ofReal b *
      (∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume) ≤
      ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w' x) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul hb.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      b * (euclidGradNormSq u x * w x) = euclidGradNormSq u x * (b * w x) := by ring
      _ ≤ euclidGradNormSq u x * w' x :=
        mul_le_mul_of_nonneg_left (hw' x) (euclidGradNormSq_nonneg u x)
  have hab : ENNReal.ofReal a * ENNReal.ofReal C =
      ENNReal.ofReal ((a / b) * C) * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg ha hb.le) hC)]
    congr 1
    field_simp [hb.ne']
  refine hlhs.trans ?_
  calc
    ENNReal.ofReal a * (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume)
      ≤ ENNReal.ofReal a *
          (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume) := by
        gcongr
        exact h.2 u hu
    _ = ENNReal.ofReal ((a / b) * C) *
          (ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume) := by
        rw [← mul_assoc, hab, mul_assoc]
    _ ≤ ENNReal.ofReal ((a / b) * C) *
          ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w' x) ∂volume := by
        gcongr

/-- Weight-comparison inequality for `weightedPoincareConstant`. -/
theorem weightedPoincareConstant_mono_weights {v w v' w' : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : ℝ} (hv' : ∀ x, v' x ≤ a * v x) (hw' : ∀ x, b * w x ≤ w' x)
    (ha : 0 ≤ a) (hb : 0 < b) :
    weightedPoincareConstant v' w' ≤
      ENNReal.ofReal (a / b) * weightedPoincareConstant v w := by
  rcases eq_or_lt_of_le (div_nonneg ha hb.le) with hab0 | hab_pos
  · rw [← hab0, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero]
    have ha0 : a = 0 := (div_eq_zero_iff.mp hab0.symm).resolve_right hb.ne'
    have h0 : SupportsWeightedPoincare v' w' 0 := by
      refine ⟨le_rfl, fun u _ ↦ ?_⟩
      rw [ENNReal.ofReal_zero, zero_mul]
      refine (iInf_le _ 0).trans ?_
      have hzero : ∀ x, ENNReal.ofReal (‖u x - 0‖ ^ 2 * v' x) = 0 := fun x ↦ by
        have hv'0 : v' x ≤ 0 := (hv' x).trans_eq (by rw [ha0, zero_mul])
        exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv'0)
      simp only [hzero, lintegral_zero, le_rfl]
    simpa using h0.weightedPoincareConstant_le
  · rw [weightedPoincareConstant_def (v := v) (w := w)]
    have hne : ENNReal.ofReal (a / b) ≠ 0 := (ENNReal.ofReal_pos.mpr hab_pos).ne'
    rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
    refine le_iInf fun p ↦ ?_
    have hp := supportsWeightedPoincare_mono_weights hv' hw' ha hb p.2
    refine hp.weightedPoincareConstant_le.trans_eq ?_
    rw [ENNReal.ofReal_mul (div_nonneg ha hb.le), ENNReal.ofReal_coe_nnreal]

/-- Scaling both weights by the same positive constant leaves `weightedPoincareConstant`
invariant. -/
theorem weightedPoincareConstant_const_mul {v w : EuclideanSpace ℝ (Fin d) → ℝ} {a : ℝ}
    (ha : 0 < a) :
    weightedPoincareConstant (fun x ↦ a * v x) (fun x ↦ a * w x) =
      weightedPoincareConstant v w := by
  apply le_antisymm
  · have h1 := weightedPoincareConstant_mono_weights (v := v) (w := w)
      (fun x ↦ le_rfl) (fun x ↦ le_rfl) ha.le ha
    simpa [div_self ha.ne'] using h1
  · have hv_inv : ∀ x, v x ≤ a⁻¹ * (a * v x) := fun x ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have hw_inv : ∀ x, a⁻¹ * (a * w x) ≤ w x := fun x ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have h2 := weightedPoincareConstant_mono_weights hv_inv hw_inv
      (inv_nonneg.mpr ha.le) (inv_pos.mpr ha)
    simpa [div_self (inv_ne_zero ha.ne')] using h2

/-- When the left weight is identically zero, `weightedPoincareConstant 0 w = 0`. -/
@[simp, grind =]
theorem weightedPoincareConstant_zero_left (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedPoincareConstant (0 : EuclideanSpace ℝ (Fin d) → ℝ) w = 0 := by
  have h0 : SupportsWeightedPoincare (0 : EuclideanSpace ℝ (Fin d) → ℝ) w 0 := by
    refine ⟨le_rfl, fun u _ ↦ ?_⟩
    simp only [Pi.zero_apply, mul_zero, ENNReal.ofReal_zero, lintegral_zero, iInf_const, zero_mul,
      le_rfl]
  exact nonpos_iff_eq_zero.mp (by simpa using h0.weightedPoincareConstant_le)

/-- For any `r : ℝ≥0∞` strictly exceeding `weightedPoincareConstant v w` and any
`IsBoundedSmooth` map `u`, the weighted variance of `u` is bounded by `r` times its weighted
gradient integral. -/
theorem weightedPoincareConstant_apply_le_of_lt {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ≥0∞} (hr : weightedPoincareConstant v w < r) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : IsBoundedSmooth u) :
    (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
      r * ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume := by
  obtain ⟨C, hC, hlt⟩ := weightedPoincareConstant_lt_iff.mp hr
  refine (hC.2 u hu).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  gcongr

/-- Applying the optimal weighted Poincaré constant `weightedPoincareConstant v w` to an
`IsBoundedSmooth` map `u` when `weightedPoincareConstant v w ≠ ⊤` and the weighted gradient
integral is finite (`≠ ⊤`). -/
theorem weightedPoincareConstant_apply_le {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : weightedPoincareConstant v w ≠ ⊤) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : IsBoundedSmooth u)
    (hfin : (∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume) ≠ ⊤) :
    (⨅ c : ℂ, ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2 * v x) ∂volume) ≤
      weightedPoincareConstant v w *
        ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume := by
  set I := ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * w x) ∂volume
  rcases eq_or_ne I 0 with hI0 | hI_pos
  · obtain ⟨C, hC₀⟩ := weightedPoincareConstant_ne_top_iff.mp hC
    refine (hC₀.2 u hu).trans ?_
    change ENNReal.ofReal C * I ≤ weightedPoincareConstant v w * I
    rw [hI0, mul_zero, mul_zero]
  · rw [weightedPoincareConstant_def, ENNReal.iInf_mul_of_ne (by positivity) hfin]
    refine le_iInf fun p ↦ ?_
    simpa only [ENNReal.ofReal_coe_nnreal] using p.2.2 u hu

/-- The indicator function of any open ball `Metric.ball 0 R` (`0 < R`) in
`EuclideanSpace ℝ (Fin d)` supports a symmetric weighted Poincaré inequality with finite constant,
via the convex-domain Poincaré–Wirtinger inequality. -/
theorem supportsWeightedPoincare_indicator_ball {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, SupportsWeightedPoincare
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℝ)))
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ ↦ (1 : ℝ))) C := by
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  set χ := Set.indicator B (fun _ ↦ (1 : ℝ))
  have hχ_meas : Measurable χ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  set C₀ := (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    Metric.diam B ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) / volume.real B) ^ 2
  refine ⟨C₀, (supportsWeightedPoincare_iff_real hχ_meas).mpr ⟨by positivity, fun u hu ↦ ?_⟩⟩
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conv : Convex ℝ B := convex_ball 0 R
  have hB_bdd : Bornology.IsBounded B := Metric.isBounded_ball
  have hB_pos : volume B ≠ 0 := (Metric.measure_ball_pos volume 0 hR).ne'
  have hpw := TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex (μ := volume)
    hB_conv hB_bdd (hu.contDiff.of_le (by simp)) Set.Subset.rfl hB_pos
  set m := ⨍ y in B, u y ∂volume
  have hlhs_eq : ∫⁻ x, ENNReal.ofReal (‖u x - m‖ ^ 2 * χ x) ∂volume =
      ∫⁻ x in B, ENNReal.ofReal (‖u x - m‖ ^ 2) ∂volume := by
    rw [← lintegral_indicator hB_open.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B <;> simp [χ, hx]
  have hrhs_eq : ∫⁻ x, ENNReal.ofReal (euclidGradNormSq u x * χ x) ∂volume =
      ∫⁻ x in B, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) ∂volume := by
    rw [← lintegral_indicator hB_open.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    rw [euclidGradNormSq_real_eq_norm_fderiv_sq]
    by_cases hx : x ∈ B <;> simp [χ, hx]
  have hi₁ : IntegrableOn (fun x ↦ ‖u x - m‖ ^ 2) B volume :=
    ((((hu.contDiff.continuous.sub continuous_const).norm.pow 2).continuousOn).integrableOn_compact
      hB_bdd.isCompact_closure).mono_set subset_closure
  have hi₂ : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) B volume :=
    ((((hu.contDiff.continuous_fderiv (by simp)).norm.pow 2).continuousOn).integrableOn_compact
      hB_bdd.isCompact_closure).mono_set subset_closure
  refine (iInf_le _ m).trans ?_
  rw [hlhs_eq, hrhs_eq, ← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi₂ (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hpw

end WeightedPoincare

/-! ### 4. Coordinate Splitting and Asymmetric Tensorization -/

section Tensorization

/-- Canonical coordinate-concatenation continuous `ℝ`-linear equivalence
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ≃L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂))`,
defined as the inverse of `EuclideanSpace.finAddEquivProd`. -/
def euclideanSplitEquiv (d₁ d₂ : ℕ) :
    (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d₁) (m := d₂)).symm

theorem euclideanSplitEquiv_def (d₁ d₂ : ℕ) :
    euclideanSplitEquiv d₁ d₂ =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d₁) (m := d₂)).symm := by
  rfl

@[simp, grind =]
theorem euclideanSplitEquiv_apply_castAdd {d₁ d₂ : ℕ}
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    euclideanSplitEquiv d₁ d₂ p (Fin.castAdd d₂ i) = p.1 i := by
  simp [euclideanSplitEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem euclideanSplitEquiv_apply_natAdd {d₁ d₂ : ℕ}
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    euclideanSplitEquiv d₁ d₂ p (Fin.natAdd d₁ j) = p.2 j := by
  simp [euclideanSplitEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp, grind =]
theorem euclideanSplitEquiv_symm_fst_apply {d₁ d₂ : ℕ}
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    ((euclideanSplitEquiv d₁ d₂).symm z).1 i = z (Fin.castAdd d₂ i) := by
  rfl

@[simp, grind =]
theorem euclideanSplitEquiv_symm_snd_apply {d₁ d₂ : ℕ}
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) (j : Fin d₂) :
    ((euclideanSplitEquiv d₁ d₂).symm z).2 j = z (Fin.natAdd d₁ j) := by
  rfl

/-- `euclideanSplitEquiv d₁ d₂` sends standard basis vectors in the first factor to the first
`d₁` standard basis vectors of `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
private lemma euclideanSplitEquiv_single_left {d₁ d₂ : ℕ} (i : Fin d₁) :
    euclideanSplitEquiv d₁ d₂ (EuclideanSpace.single i (1 : ℝ), 0) =
      EuclideanSpace.single (Fin.castAdd d₂ i) (1 : ℝ) := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · rw [euclideanSplitEquiv_apply_castAdd]
    simp [Fin.castAdd_inj]
  · rw [euclideanSplitEquiv_apply_natAdd]
    have hne : Fin.natAdd d₁ j' ≠ Fin.castAdd d₂ i := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [hne]

/-- `euclideanSplitEquiv d₁ d₂` sends standard basis vectors in the second factor to the last
`d₂` standard basis vectors of `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
private lemma euclideanSplitEquiv_single_right {d₁ d₂ : ℕ} (j : Fin d₂) :
    euclideanSplitEquiv d₁ d₂ (0, EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ) := by
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · rw [euclideanSplitEquiv_apply_castAdd]
    have hne : Fin.castAdd d₂ i' ≠ Fin.natAdd d₁ j := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [hne]
  · rw [euclideanSplitEquiv_apply_natAdd]
    simp [Fin.natAdd_inj]

/-- Tensor-product weight `(f₁ ⊗ f₂)(x, y) = f₁(x) * f₂(y)` on `EuclideanSpace ℝ (Fin (d₁ + d₂))`
transported along `euclideanSplitEquiv d₁ d₂`. -/
def tensorWeight (d₁ d₂ : ℕ) (f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ)
    (f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ) : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ :=
  fun z ↦
    let p := (euclideanSplitEquiv d₁ d₂).symm z
    f₁ p.1 * f₂ p.2

theorem tensorWeight_def (d₁ d₂ : ℕ) (f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ)
    (f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ) :
    tensorWeight d₁ d₂ f₁ f₂ =
      fun z ↦
        let p := (euclideanSplitEquiv d₁ d₂).symm z
        f₁ p.1 * f₂ p.2 := by
  rfl

@[simp, grind =]
theorem tensorWeight_apply (d₁ d₂ : ℕ) (f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ)
    (f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ) (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    tensorWeight d₁ d₂ f₁ f₂ z =
      f₁ ((euclideanSplitEquiv d₁ d₂).symm z).1 *
        f₂ ((euclideanSplitEquiv d₁ d₂).symm z).2 := by
  rfl

/-- Evaluating `tensorWeight` on `euclideanSplitEquiv d₁ d₂ p` multiplies the marginal weights. -/
@[grind =]
theorem tensorWeight_euclideanSplitEquiv (d₁ d₂ : ℕ) (f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ)
    (f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :
    tensorWeight d₁ d₂ f₁ f₂ (euclideanSplitEquiv d₁ d₂ p) = f₁ p.1 * f₂ p.2 := by
  simp [tensorWeight]

/-- `euclideanSplitEquiv d₁ d₂` preserves Lebesgue measure from the product measure
`volume.prod volume` on `EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` to `volume` on
`EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
theorem measurePreserving_euclideanSplitEquiv (d₁ d₂ : ℕ) :
    MeasurePreserving (euclideanSplitEquiv d₁ d₂) (volume.prod volume) volume := by
  have heq : (euclideanSplitEquiv d₁ d₂ :
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
        EuclideanSpace ℝ (Fin (d₁ + d₂))) =
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv) ∘
        (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d₁ ⊕ Fin d₂ ↦ ℝ)).symm) ∘
        @WithLp.toLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) := by
    ext p k
    simp [euclideanSplitEquiv, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
  rw [heq]
  exact ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv).measurePreserving.comp
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2
      (fun _ : Fin d₁ ⊕ Fin d₂ ↦ ℝ)).symm.measurePreserving).comp
    (WithLp.volume_preserving_toLp
      (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂)))

/-- Continuous linear map embedding the first factor `x ↦ euclideanSplitEquiv d₁ d₂ (x, 0)`. -/
private def splitInlCLM (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  (euclideanSplitEquiv d₁ d₂).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂)))

/-- Continuous linear map embedding the second factor `y ↦ euclideanSplitEquiv d₁ d₂ (0, y)`. -/
private def splitInrCLM (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  (euclideanSplitEquiv d₁ d₂).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂)))

private lemma norm_splitInlCLM_le_one (d₁ d₂ : ℕ) : ‖splitInlCLM d₁ d₂‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖splitInlCLM d₁ d₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← finSumFinEquiv.sum_comp]
    simp [splitInlCLM]
  nlinarith [norm_nonneg (splitInlCLM d₁ d₂ x), norm_nonneg x]

private lemma norm_splitInrCLM_le_one (d₁ d₂ : ℕ) : ‖splitInrCLM d₁ d₂‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  have hsq : ‖splitInrCLM d₁ d₂ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← finSumFinEquiv.sum_comp]
    simp [splitInrCLM]
  nlinarith [norm_nonneg (splitInrCLM d₁ d₂ y), norm_nonneg y]

/-- Slicing an `IsBoundedSmooth` function on `EuclideanSpace ℝ (Fin (d₁ + d₂))` at fixed `y`
yields an `IsBoundedSmooth` function on `EuclideanSpace ℝ (Fin d₁)`. -/
private lemma IsBoundedSmooth.slice_left {d₁ d₂ : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → F} (hu : IsBoundedSmooth u)
    (y : EuclideanSpace ℝ (Fin d₂)) :
    IsBoundedSmooth (fun x ↦ u (euclideanSplitEquiv d₁ d₂ (x, y))) := by
  have heq : (fun x ↦ u (euclideanSplitEquiv d₁ d₂ (x, y))) =
      fun x ↦ u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y) := by
    ext x
    congr 1
    simp [splitInlCLM, splitInrCLM, ← map_add]
  rw [heq]
  have hshift : ContDiff ℝ ∞ (fun z ↦ u (z + splitInrCLM d₁ d₂ y)) :=
    hu.contDiff.comp (contDiff_id.add contDiff_const)
  refine ⟨hshift.comp (splitInlCLM d₁ d₂).contDiff, fun n ↦ ?_⟩
  obtain ⟨M, hM⟩ := hu.bounded_iteratedFDeriv n
  refine ⟨max M 0, fun x ↦ ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun x' ↦ u (splitInlCLM d₁ d₂ x' + splitInrCLM d₁ d₂ y)) x =
      (iteratedFDeriv ℝ n (fun z ↦ u (z + splitInrCLM d₁ d₂ y))
        (splitInlCLM d₁ d₂ x)).compContinuousLinearMap (fun _ ↦ splitInlCLM d₁ d₂) :=
    (splitInlCLM d₁ d₂).iteratedFDeriv_comp_right hshift x (by simp)
  have h2 : iteratedFDeriv ℝ n (fun z ↦ u (z + splitInrCLM d₁ d₂ y)) (splitInlCLM d₁ d₂ x) =
      iteratedFDeriv ℝ n u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y) :=
    iteratedFDeriv_comp_add_right n (splitInrCLM d₁ d₂ y) (splitInlCLM d₁ d₂ x)
  rw [h1, h2]
  calc
    ‖(iteratedFDeriv ℝ n u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y)).compContinuousLinearMap
        (fun _ ↦ splitInlCLM d₁ d₂)‖
      ≤ ‖iteratedFDeriv ℝ n u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y)‖ *
          ∏ _i : Fin n, ‖splitInlCLM d₁ d₂‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ max M 0 * ∏ _i : Fin n, (1 : ℝ) := by
        gcongr
        · exact (hM _).trans (le_max_left M 0)
        · exact norm_splitInlCLM_le_one d₁ d₂
    _ = max M 0 := by simp

/-- Marginal averaging `φ(y) = ∫ x, u(x, y) * v₁(x) dx` of an `IsBoundedSmooth` real function `u`
against an integrable nonnegative density `v₁` is `IsBoundedSmooth`, and its directional
derivatives commute with integration. -/
private lemma marginal_isBoundedSmooth_and_fderiv {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ} (hu : IsBoundedSmooth u)
    {v₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} (hv₁_meas : Measurable v₁)
    (hv₁_nonneg : ∀ x, 0 ≤ v₁ x) (hv₁_int : Integrable v₁ volume) :
    let φ : EuclideanSpace ℝ (Fin d₂) → ℝ :=
      fun y ↦ ∫ x, u (euclideanSplitEquiv d₁ d₂ (x, y)) * v₁ x ∂volume
    IsBoundedSmooth φ ∧
      ∀ y (j : Fin d₂),
        fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ)) =
          ∫ x, fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
            (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ)) * v₁ x ∂volume := by
  intro φ
  set F : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₁) → ℝ :=
    fun y x ↦ u (euclideanSplitEquiv d₁ d₂ (x, y)) * v₁ x
  set p : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₁) →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d₂)) ℝ :=
    fun y x n ↦
      v₁ x • ((iteratedFDeriv ℝ n u (euclideanSplitEquiv d₁ d₂ (x, y))).compContinuousLinearMap
        (fun _ ↦ splitInrCLM d₁ d₂))
  have hM_ex : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖iteratedFDeriv ℝ n u z‖ ≤ M := fun n ↦ by
    obtain ⟨M, hM⟩ := hu.bounded_iteratedFDeriv n
    exact ⟨max M 0, le_max_right M 0, fun z ↦ (hM z).trans (le_max_left M 0)⟩
  choose M hM0 hM using hM_ex
  have h_diff : ∀ x, HasFTaylorSeriesUpToOn ∞ (F · x) (p · x) Set.univ := fun x ↦ by
    have hshift : ContDiff ℝ ∞ (fun z ↦ u (splitInlCLM d₁ d₂ x + z)) :=
      hu.contDiff.comp (contDiff_const.add contDiff_id)
    have hpt : ∀ y, splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y = euclideanSplitEquiv d₁ d₂ (x, y) :=
      fun y ↦ by simp [splitInlCLM, splitInrCLM, ← map_add]
    have hslice_eq : (fun y ↦ F y x) =
        fun y ↦ v₁ x • u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y) := by
      ext y; simp [F, hpt y, mul_comm]
    have hslice_cd : ContDiff ℝ ∞ (fun y ↦ F y x) := by
      rw [hslice_eq]
      exact (hshift.comp (splitInrCLM d₁ d₂).contDiff).const_smul (v₁ x)
    have hft := hslice_cd.contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ
    have hp_eq : ∀ y n, iteratedFDerivWithin ℝ n (fun y' ↦ F y' x) Set.univ y = p y x n := by
      intro y n
      rw [iteratedFDerivWithin_univ, hslice_eq]
      have hsmul : iteratedFDeriv ℝ n
          (fun y' ↦ v₁ x • u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y')) y =
          (ContinuousLinearMap.lsmul ℝ ℝ (v₁ x)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ n (fun y' ↦ u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y')) y) :=
        (ContinuousLinearMap.lsmul ℝ ℝ (v₁ x)).iteratedFDeriv_comp_left
          (hshift.comp (splitInrCLM d₁ d₂).contDiff).contDiffAt (by simp)
      have hcomp : iteratedFDeriv ℝ n
          (fun y' ↦ u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y')) y =
          (iteratedFDeriv ℝ n (fun z ↦ u (splitInlCLM d₁ d₂ x + z))
            (splitInrCLM d₁ d₂ y)).compContinuousLinearMap (fun _ ↦ splitInrCLM d₁ d₂) :=
        (splitInrCLM d₁ d₂).iteratedFDeriv_comp_right hshift y (by simp)
      have hadd : iteratedFDeriv ℝ n (fun z ↦ u (splitInlCLM d₁ d₂ x + z)) (splitInrCLM d₁ d₂ y) =
          iteratedFDeriv ℝ n u (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y) :=
        iteratedFDeriv_comp_add_left n (splitInlCLM d₁ d₂ x) (splitInrCLM d₁ d₂ y)
      rw [hsmul, hcomp, hadd, hpt y]
      ext m; simp [p]
    refine ⟨fun y hy ↦ by rw [← hp_eq y 0]; exact hft.zero_eq y hy, fun i hi y hy ↦ ?_,
      fun i hi ↦ ?_⟩
    · have hc : (fun y' ↦ p y' x i) = fun y' ↦ iteratedFDerivWithin ℝ i (F · x) Set.univ y' :=
        funext fun y' ↦ (hp_eq y' i).symm
      rw [hc, ← hp_eq y i.succ]; exact hft.fderivWithin i hi y hy
    · have hc : (fun y' ↦ p y' x i) = fun y' ↦ iteratedFDerivWithin ℝ i (F · x) Set.univ y' :=
        funext fun y' ↦ (hp_eq y' i).symm
      rw [hc]; exact hft.cont i hi
  have hp_norm : ∀ x y n, ‖p y x n‖ ≤ M n * v₁ x := fun x y n ↦ by
    calc ‖p y x n‖ = ‖v₁ x‖ *
          ‖(iteratedFDeriv ℝ n u (euclideanSplitEquiv d₁ d₂ (x, y))).compContinuousLinearMap
            (fun _ ↦ splitInrCLM d₁ d₂)‖ := norm_smul _ _
      _ ≤ v₁ x * (‖iteratedFDeriv ℝ n u (euclideanSplitEquiv d₁ d₂ (x, y))‖ *
            ∏ _i : Fin n, ‖splitInrCLM d₁ d₂‖) := by
          rw [Real.norm_of_nonneg (hv₁_nonneg x)]
          exact mul_le_mul_of_nonneg_left
            (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (hv₁_nonneg x)
      _ ≤ v₁ x * (M n * ∏ _i : Fin n, (1 : ℝ)) := by
          gcongr
          · exact hv₁_nonneg x
          · exact hM0 n
          · exact hM n _
          · exact norm_splitInrCLM_le_one d₁ d₂
      _ = M n * v₁ x := by simp [mul_comm]
  have hp_meas : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d₂))), ∀ n : ℕ,
      (n : ℕ∞ω) ≤ (⊤ : ℕ∞) → AEStronglyMeasurable (p y · n) volume := fun y _ n _ ↦ by
    have hcd : Continuous (fun x ↦ iteratedFDeriv ℝ n u (euclideanSplitEquiv d₁ d₂ (x, y))) :=
      (hu.contDiff.continuous_iteratedFDeriv (by simp)).comp
        ((euclideanSplitEquiv d₁ d₂).continuous.comp (continuous_id.prodMk continuous_const))
    exact hv₁_meas.aestronglyMeasurable.smul
      (((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin n ↦ splitInrCLM d₁ d₂)).continuous).comp hcd).aestronglyMeasurable
  have hft_int : HasFTaylorSeriesUpToOn ∞ φ (fun y n ↦ ∫ x, p y x n ∂volume) Set.univ :=
    hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun n x ↦ M n * v₁ x)
      isOpen_univ hp_meas (ae_of_all _ fun x y _ n _ ↦ hp_norm x y n)
      (fun n _ ↦ hv₁_int.const_mul (M n)) (ae_of_all _ h_diff)
  have hφ_iter : ∀ n y, iteratedFDeriv ℝ n φ y = ∫ x, p y x n ∂volume := fun n y ↦ by
    rw [← iteratedFDerivWithin_univ]
    exact (hft_int.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ
      (Set.mem_univ y)).symm
  refine ⟨⟨contDiffOn_univ.mp hft_int.contDiffOn,
    fun n ↦ ⟨M n * ∫ x, v₁ x ∂volume, fun y ↦ by
      rw [hφ_iter n y]
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hv₁_int.const_mul (M n)) (ae_of_all _ fun x ↦ hp_norm x y n)).trans_eq
          (integral_const_mul _ _)⟩⟩, fun y j ↦ ?_⟩
  have hp1_int : Integrable (fun x ↦ p y x 1) volume :=
    (hv₁_int.const_mul (M 1)).mono' (hp_meas y (Set.mem_univ y) 1 (by simp))
      (ae_of_all _ fun x ↦ hp_norm x y 1)
  have h1 : fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ)) =
      iteratedFDeriv ℝ 1 φ y (fun _ : Fin 1 ↦ EuclideanSpace.single j (1 : ℝ)) :=
    (iteratedFDeriv_one_apply (fun _ : Fin 1 ↦ EuclideanSpace.single j (1 : ℝ))).symm
  rw [h1, hφ_iter 1 y, ContinuousMultilinearMap.integral_apply hp1_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [p, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_one_apply,
    smul_eq_mul, mul_comm, splitInrCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, euclideanSplitEquiv_single_right]

private lemma lintegral_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v g : α → ℝ} (hv : Measurable v) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x * v x) ∂μ =
      ∫⁻ x, ENNReal.ofReal (g x) ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (v x))) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hv.ennreal_ofReal hg.ennreal_ofReal]
  exact lintegral_congr fun x ↦ by
    simp only [Pi.mul_apply, mul_comm (g x), mul_comm (ENNReal.ofReal (v x)),
      ← ENNReal.ofReal_mul (hg0 x)]

private lemma integral_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (g : α → ℝ) :
    ∫ x, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (v x))) = ∫ x, g x * v x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hv.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (hv0 x), smul_eq_mul, mul_comm])

private lemma integrable_and_sq_of_bounded {α : Type*} [MeasurableSpace α] {σ : Measure α}
    [IsFiniteMeasure σ] {f : α → ℝ} (hf : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    Integrable f σ ∧ Integrable (fun x ↦ f x ^ 2) σ := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hM' : ∀ x, |f x| ≤ max M 0 := fun x ↦ (hM x).trans (le_max_left M 0)
  refine ⟨Integrable.of_bound hf.aestronglyMeasurable (max M 0)
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hM' x),
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (max M 0 ^ 2)
      (ae_of_all _ fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (le_max_right M 0)]; exact hM' x)

private lemma integral_sub_sq_eq {α : Type*} [MeasurableSpace α] {σ : Measure α}
    [IsProbabilityMeasure σ] {f : α → ℝ} (hf : Integrable f σ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) σ) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂σ =
      (∫ x, f x ^ 2 ∂σ) - (∫ x, f x ∂σ) ^ 2 + ((∫ x, f x ∂σ) - c) ^ 2 := by
  have h1 : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - (2 * c) * f x) + c ^ 2 := by
    ext x; ring
  rw [h1, integral_add (hf2.sub' (hf.const_mul (2 * c))) (integrable_const _),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

private lemma iInf_lintegral_sq_sub_eq_ofReal_var {α : Type*} [MeasurableSpace α]
    {σ : Measure α} [IsProbabilityMeasure σ] {f : α → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal (‖f x - c‖ ^ 2) ∂σ) =
      ENNReal.ofReal ((∫ x, f x ^ 2 ∂σ) - (∫ x, f x ∂σ) ^ 2) := by
  obtain ⟨hf_int, hf2_int⟩ := integrable_and_sq_of_bounded (σ := σ) hf hf_bdd
  have hexp : ∀ c : ℝ, ∫⁻ x, ENNReal.ofReal (‖f x - c‖ ^ 2) ∂σ =
      ENNReal.ofReal ((∫ x, f x ^ 2 ∂σ) - (∫ x, f x ∂σ) ^ 2 + ((∫ x, f x ∂σ) - c) ^ 2) := fun c ↦ by
    have hsub_int : Integrable (fun x ↦ (f x - c) ^ 2) σ := by
      have h1 : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - (2 * c) * f x) + c ^ 2 := by
        ext x; ring
      rw [h1]; exact (hf2_int.sub' (hf_int.const_mul (2 * c))).add (integrable_const _)
    rw [← integral_sub_sq_eq hf_int hf2_int c,
      ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by simp only [Real.norm_eq_abs, sq_abs]
  apply le_antisymm
  · refine (iInf_le _ (∫ x, f x ∂σ)).trans ?_; rw [hexp]; simp
  · refine le_iInf fun c ↦ ?_; rw [hexp]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    {σ : Measure α} [IsProbabilityMeasure σ] {f : α → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂σ) ^ 2 ≤ ∫ x, f x ^ 2 ∂σ := by
  obtain ⟨hf_int, hf2_int⟩ := integrable_and_sq_of_bounded (σ := σ) hf hf_bdd
  have h0 : 0 ≤ ∫ x, (f x - ∫ y, f y ∂σ) ^ 2 ∂σ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub_sq_eq hf_int hf2_int] at h0
  linarith

private lemma euclidGradNormSq_split {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ} (hu : IsBoundedSmooth u)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :
    euclidGradNormSq u (euclideanSplitEquiv d₁ d₂ p) =
      euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1 +
        ∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2 := by
  rcases p with ⟨x, y⟩
  rw [euclidGradNormSq_def, euclidGradNormSq_def, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt : ∀ x', splitInlCLM d₁ d₂ x' + splitInrCLM d₁ d₂ y = euclideanSplitEquiv d₁ d₂ (x', y) :=
    fun x' ↦ by simp [splitInlCLM, splitInrCLM, ← map_add]
  have hcomp : fderiv ℝ (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x =
      (fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))).comp (splitInlCLM d₁ d₂) := by
    have hfn : (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) =
        fun x' ↦ u (splitInlCLM d₁ d₂ x' + splitInrCLM d₁ d₂ y) := funext fun x' ↦ by rw [hpt x']
    have hfd1 : HasFDerivAt (fun x' ↦ splitInlCLM d₁ d₂ x' + splitInrCLM d₁ d₂ y)
        (splitInlCLM d₁ d₂) x := (splitInlCLM d₁ d₂).hasFDerivAt.add_const _
    have hfd2 : HasFDerivAt u (fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y)))
        (splitInlCLM d₁ d₂ x + splitInrCLM d₁ d₂ y) := by
      rw [hpt x]; exact (hu.contDiff.differentiable (by simp) _).hasFDerivAt
    rw [hfn]; exact (hfd2.comp x hfd1).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  simp only [finSumFinEquiv_apply_left, splitInlCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe, euclideanSplitEquiv_single_left]

private lemma continuous_euclidGradNormSq_slice_left {d₁ d₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ} (hu : IsBoundedSmooth u) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1) =
      fun p ↦ ∑ i : Fin d₁, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
        (EuclideanSpace.single (Fin.castAdd d₂ i) (1 : ℝ))‖ ^ 2 := by
    ext p
    have hgs := euclidGradNormSq_split hu p
    rw [euclidGradNormSq_def, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hgs
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hgs
    linarith
  rw [heq]
  have hf : Continuous (fun p ↦ fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)) :=
    (hu.contDiff.continuous_fderiv (by simp)).comp (euclideanSplitEquiv d₁ d₂).continuous
  fun_prop

/-- Variance decomposition on the product of two probability measures `ν₁ = v₁ dx`, `ν₂ = v₂ dy`. -/
private lemma tensor_var_decomp {d₁ d₂ : ℕ}
    {v₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {v₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hv₁_nonneg : ∀ x, 0 ≤ v₁ x) (hv₂_nonneg : ∀ y, 0 ≤ v₂ y)
    (hv₁_int : Integrable v₁ volume) (hv₂_int : Integrable v₂ volume)
    (hv₁_one : ∫ x, v₁ x ∂volume = 1) (hv₂_one : ∫ y, v₂ y ∂volume = 1)
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ} (hu : IsBoundedSmooth u) :
    let ν₂ : Measure (EuclideanSpace ℝ (Fin d₂)) :=
      volume.withDensity (fun y ↦ ENNReal.ofReal (v₂ y))
    let φ : EuclideanSpace ℝ (Fin d₂) → ℝ :=
      fun y ↦ ∫ x, u (euclideanSplitEquiv d₁ d₂ (x, y)) * v₁ x ∂volume
    (⨅ c : ℝ, ∫⁻ z, ENNReal.ofReal (‖u z - c‖ ^ 2 * tensorWeight d₁ d₂ v₁ v₂ z) ∂volume) =
      (∫⁻ y, (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal
        (‖u (euclideanSplitEquiv d₁ d₂ (x, y)) - c‖ ^ 2 * v₁ x) ∂volume) ∂ν₂) +
      (⨅ c : ℝ, ∫⁻ y, ENNReal.ofReal (‖φ y - c‖ ^ 2 * v₂ y) ∂volume) := by
  intro ν₂ φ
  set ν₁ : Measure (EuclideanSpace ℝ (Fin d₁)) :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (v₁ x))
  set U : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ :=
    fun p ↦ u (euclideanSplitEquiv d₁ d₂ p)
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hv₁_int (ae_of_all _ hv₁_nonneg), hv₁_one,
      ENNReal.ofReal_one]⟩
  have hν₂_prob : IsProbabilityMeasure ν₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hv₂_int (ae_of_all _ hv₂_nonneg), hv₂_one,
      ENNReal.ofReal_one]⟩
  have hU_cont : Continuous U := hu.contDiff.continuous.comp (euclideanSplitEquiv d₁ d₂).continuous
  obtain ⟨Mu, hMu⟩ := hu.bounded
  have hMu_abs : ∀ p, |U p| ≤ Mu := fun p ↦ by
    simpa only [Real.norm_eq_abs] using hMu (euclideanSplitEquiv d₁ d₂ p)
  have hφ_bs : IsBoundedSmooth φ :=
    (marginal_isBoundedSmooth_and_fderiv hu hv₁_meas hv₁_nonneg hv₁_int).1
  have hφ_bdd : ∃ M : ℝ, ∀ y, |φ y| ≤ M := by
    obtain ⟨M, hM⟩ := hφ_bs.bounded
    exact ⟨M, fun y ↦ by simpa only [Real.norm_eq_abs] using hM y⟩
  have hφ_eq : ∀ y, φ y = ∫ x, U (x, y) ∂ν₁ := fun y ↦
    (integral_withDensity_ofReal hv₁_meas hv₁_nonneg _).symm
  have htw_meas : Measurable (tensorWeight d₁ d₂ v₁ v₂) :=
    (hv₁_meas.comp (continuous_fst.comp (euclideanSplitEquiv d₁ d₂).symm.continuous).measurable).mul
      (hv₂_meas.comp (continuous_snd.comp (euclideanSplitEquiv d₁ d₂).symm.continuous).measurable)
  have hν_prod : ν₁.prod ν₂ =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (v₁ p.1 * v₂ p.2)) := by
    rw [prod_withDensity hv₁_meas.ennreal_ofReal hv₂_meas.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ fun p ↦ (ENNReal.ofReal_mul (hv₁_nonneg p.1)).symm)
  have hlhs_prod : ∀ c : ℝ,
      ∫⁻ z, ENNReal.ofReal (‖u z - c‖ ^ 2 * tensorWeight d₁ d₂ v₁ v₂ z) ∂volume =
        ∫⁻ p, ENNReal.ofReal (‖U p - c‖ ^ 2) ∂(ν₁.prod ν₂) := fun c ↦ by
    have hmz : Measurable (fun z ↦
        ENNReal.ofReal (‖u z - c‖ ^ 2 * tensorWeight d₁ d₂ v₁ v₂ z)) :=
      ((((hu.contDiff.continuous.sub continuous_const).norm.pow 2).measurable).mul htw_meas
        |>.ennreal_ofReal)
    rw [← (measurePreserving_euclideanSplitEquiv d₁ d₂).lintegral_comp hmz]
    simp only [tensorWeight_euclideanSplitEquiv]
    rw [hν_prod]
    exact lintegral_withDensity_ofReal
      ((hv₁_meas.comp measurable_fst).mul (hv₂_meas.comp measurable_snd))
      ((hU_cont.sub continuous_const).norm.pow 2).measurable (fun _ ↦ sq_nonneg _)
  obtain ⟨hU_int, hU2_int⟩ :=
    integrable_and_sq_of_bounded (σ := ν₁.prod ν₂) hU_cont.measurable ⟨Mu, hMu_abs⟩
  have hint_sq : Integrable (fun y ↦ ∫ x, U (x, y) ^ 2 ∂ν₁) ν₂ := hU2_int.integral_prod_right
  have hint_φ2 : Integrable (fun y ↦ φ y ^ 2) ν₂ :=
    (integrable_and_sq_of_bounded (σ := ν₂) hφ_bs.contDiff.continuous.measurable hφ_bdd).2
  have hslice_var : ∀ y,
      (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal (‖U (x, y) - c‖ ^ 2 * v₁ x) ∂volume) =
        ENNReal.ofReal ((∫ x, U (x, y) ^ 2 ∂ν₁) - φ y ^ 2) := fun y ↦ by
    have hcongr : ∀ c : ℝ, ∫⁻ x, ENNReal.ofReal (‖U (x, y) - c‖ ^ 2 * v₁ x) ∂volume =
        ∫⁻ x, ENNReal.ofReal (‖U (x, y) - c‖ ^ 2) ∂ν₁ := fun c ↦
      lintegral_withDensity_ofReal hv₁_meas
        (((hU_cont.comp (continuous_id.prodMk continuous_const)).sub
          continuous_const).norm.pow 2).measurable (fun _ ↦ sq_nonneg _)
    simp_rw [hcongr]
    rw [iInf_lintegral_sq_sub_eq_ofReal_var (f := fun x ↦ U (x, y))
      (hU_cont.comp (continuous_id.prodMk continuous_const)).measurable
      ⟨Mu, fun x ↦ hMu_abs (x, y)⟩, hφ_eq y]
  have hnonneg_y : ∀ y, 0 ≤ (∫ x, U (x, y) ^ 2 ∂ν₁) - φ y ^ 2 := fun y ↦ by
    rw [hφ_eq y]
    exact sub_nonneg.mpr (sq_integral_le_integral_sq
      (hU_cont.comp (continuous_id.prodMk continuous_const)).measurable
      ⟨Mu, fun x ↦ hMu_abs (x, y)⟩)
  have hterm2 : (⨅ c : ℝ, ∫⁻ y, ENNReal.ofReal (‖φ y - c‖ ^ 2 * v₂ y) ∂volume) =
      ENNReal.ofReal ((∫ y, φ y ^ 2 ∂ν₂) - (∫ y, φ y ∂ν₂) ^ 2) := by
    have hcongr : ∀ c : ℝ, ∫⁻ y, ENNReal.ofReal (‖φ y - c‖ ^ 2 * v₂ y) ∂volume =
        ∫⁻ y, ENNReal.ofReal (‖φ y - c‖ ^ 2) ∂ν₂ := fun c ↦
      lintegral_withDensity_ofReal hv₂_meas
        ((hφ_bs.contDiff.continuous.sub continuous_const).norm.pow 2).measurable
        (fun _ ↦ sq_nonneg _)
    simp_rw [hcongr]
    exact iInf_lintegral_sq_sub_eq_ofReal_var hφ_bs.contDiff.continuous.measurable hφ_bdd
  simp_rw [hlhs_prod]
  have hslice_var' : ∀ y,
      (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal (‖u (euclideanSplitEquiv d₁ d₂ (x, y)) - c‖ ^ 2 * v₁ x)
          ∂volume) = ENNReal.ofReal ((∫ x, U (x, y) ^ 2 ∂ν₁) - φ y ^ 2) := hslice_var
  simp_rw [hslice_var']
  rw [iInf_lintegral_sq_sub_eq_ofReal_var hU_cont.measurable ⟨Mu, hMu_abs⟩, hterm2,
    ← ofReal_integral_eq_lintegral_ofReal (hint_sq.sub' hint_φ2) (ae_of_all _ hnonneg_y),
    ← ENNReal.ofReal_add (integral_nonneg hnonneg_y)
      (sub_nonneg.mpr (sq_integral_le_integral_sq hφ_bs.contDiff.continuous.measurable hφ_bdd))]
  congr 1
  rw [integral_sub hint_sq hint_φ2, ← integral_prod_symm _ hU2_int,
    show ∫ y, φ y ∂ν₂ = ∫ p, U p ∂(ν₁.prod ν₂) by
      simp_rw [hφ_eq]; exact (integral_prod_symm _ hU_int).symm]
  ring

/-- Second gradient term bound in asymmetric tensorization via Jensen's inequality and `v₁ ≤ w₁`. -/
private lemma tensor_grad_bound_right {d₁ d₂ : ℕ}
    {v₁ w₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {v₂ w₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hv₁_meas : Measurable v₁) (hw₁_meas : Measurable w₁) (hw₂_meas : Measurable w₂)
    (hv₁_nonneg : ∀ x, 0 ≤ v₁ x) (hv₂_nonneg : ∀ y, 0 ≤ v₂ y)
    (hv₁_int : Integrable v₁ volume) (hv₁_one : ∫ x, v₁ x ∂volume = 1)
    (hvw₁ : ∀ x, v₁ x ≤ w₁ x) (hvw₂ : ∀ y, v₂ y ≤ w₂ y)
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ} (hu : IsBoundedSmooth u) :
    let φ : EuclideanSpace ℝ (Fin d₂) → ℝ :=
      fun y ↦ ∫ x, u (euclideanSplitEquiv d₁ d₂ (x, y)) * v₁ x ∂volume
    (∫⁻ y, ENNReal.ofReal (euclidGradNormSq φ y * w₂ y) ∂volume) ≤
      ∫⁻ p, ENNReal.ofReal
        ((∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (w₁ p.1 * w₂ p.2))
        ∂(volume.prod volume) := by
  intro φ
  set ν₁ : Measure (EuclideanSpace ℝ (Fin d₁)) :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (v₁ x))
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hv₁_int (ae_of_all _ hv₁_nonneg), hv₁_one,
      ENNReal.ofReal_one]⟩
  have hφ_fderiv := (marginal_isBoundedSmooth_and_fderiv hu hv₁_meas hv₁_nonneg hv₁_int).2
  have hf_cont : Continuous (fun p ↦ fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)) :=
    (hu.contDiff.continuous_fderiv (by simp)).comp (euclideanSplitEquiv d₁ d₂).continuous
  have hmeas_g2 : Measurable (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      ENNReal.ofReal ((∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
        (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (w₁ p.1 * w₂ p.2))) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        ∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) := by fun_prop
    exact (hcont.measurable.mul
      ((hw₁_meas.comp measurable_fst).mul (hw₂_meas.comp measurable_snd))).ennreal_ofReal
  rw [lintegral_prod_symm _ hmeas_g2.aemeasurable]
  refine lintegral_mono fun y ↦ ?_
  obtain ⟨Md, hMd⟩ := hu.bounded_fderiv
  have hdir_le : ∀ x (j : Fin d₂), ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
      (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ≤ max Md 0 := fun x j ↦ by
    calc ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
            (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖
        ≤ ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))‖ *
            ‖EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ)‖ := (fderiv ℝ u _).le_opNorm _
      _ = ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))‖ := by simp
      _ ≤ max Md 0 := (hMd _).trans (le_max_left Md 0)
  have hj_cont : ∀ j : Fin d₂, Continuous (fun x ↦ fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
      (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))) := fun j ↦
    (hf_cont.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hpt_jensen : euclidGradNormSq φ y ≤
      ∫ x, (∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
        (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * v₁ x ∂volume := by
    rw [← integral_withDensity_ofReal hv₁_meas hv₁_nonneg]
    change euclidGradNormSq φ y ≤ ∫ x, (∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
      (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) ∂ν₁
    rw [euclidGradNormSq_def, integral_finsetSum _ fun j _ ↦ by
      have hsq := (integrable_and_sq_of_bounded (σ := ν₁) (hj_cont j).measurable
        ⟨max Md 0, fun x ↦ by simpa only [Real.norm_eq_abs] using hdir_le x j⟩).2
      simpa only [Real.norm_eq_abs, sq_abs] using hsq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hφ_fderiv y j, Real.norm_eq_abs, sq_abs, ← integral_withDensity_ofReal hv₁_meas hv₁_nonneg]
    simpa only [Real.norm_eq_abs, sq_abs] using sq_integral_le_integral_sq (hj_cont j).measurable
      ⟨max Md 0, fun x ↦ by simpa only [Real.norm_eq_abs] using hdir_le x j⟩
  have hw₂_nonneg : 0 ≤ w₂ y := (hv₂_nonneg y).trans (hvw₂ y)
  have hint_sum : Integrable (fun x ↦
      (∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
        (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * v₁ x) volume := by
    have hcs : Continuous (fun x ↦ ∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
        (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) := by
      have hfx : Continuous (fun x ↦ fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))) :=
        hf_cont.comp (continuous_id.prodMk continuous_const)
      fun_prop
    refine (hv₁_int.const_mul ((d₂ : ℝ) * max Md 0 ^ 2)).mono'
      (hcs.measurable.mul hv₁_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hsn : 0 ≤ ∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
        (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hsn (hv₁_nonneg x))]
    refine mul_le_mul_of_nonneg_right ?_ (hv₁_nonneg x)
    calc ∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
            (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2
        ≤ ∑ _j : Fin d₂, max Md 0 ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hdir_le x j) 2
      _ = (d₂ : ℝ) * max Md 0 ^ 2 := by simp
  calc ENNReal.ofReal (euclidGradNormSq φ y * w₂ y)
      ≤ ENNReal.ofReal ((∫ x, (∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * v₁ x ∂volume) * w₂ y) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpt_jensen hw₂_nonneg)
    _ = ENNReal.ofReal (∫ x, (∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (v₁ x * w₂ y) ∂volume) := by
        rw [← integral_mul_const]; congr 1
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = ∫⁻ x, ENNReal.ofReal ((∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (v₁ x * w₂ y)) ∂volume :=
        ofReal_integral_eq_lintegral_ofReal
          (by simpa only [mul_assoc] using hint_sum.mul_const (w₂ y))
          (ae_of_all _ fun x ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (mul_nonneg (hv₁_nonneg x) hw₂_nonneg))
    _ ≤ ∫⁻ x, ENNReal.ofReal ((∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ (x, y))
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (w₁ x * w₂ y)) ∂volume :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by gcongr; exact hvw₁ x)

/-- Asymmetric weighted Poincaré tensorization: if `v₁, v₂` are measurable probability densities
on `EuclideanSpace ℝ (Fin d₁)` and `EuclideanSpace ℝ (Fin d₂)` dominated pointwise by measurable
weights `w₁, w₂`, then
`weightedPoincareConstant (tensorWeight d₁ d₂ v₁ v₂) (tensorWeight d₁ d₂ w₁ w₂)` is at most
`max (weightedPoincareConstant v₁ w₁) (weightedPoincareConstant v₂ w₂)`. -/
theorem weightedPoincareConstant_tensorWeight_le {d₁ d₂ : ℕ}
    {v₁ w₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} {v₂ w₂ : EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hv₁_meas : Measurable v₁) (hw₁_meas : Measurable w₁)
    (hv₂_meas : Measurable v₂) (hw₂_meas : Measurable w₂)
    (hv₁_nonneg : ∀ x, 0 ≤ v₁ x) (hv₂_nonneg : ∀ y, 0 ≤ v₂ y)
    (hv₁_int : Integrable v₁ volume) (hv₂_int : Integrable v₂ volume)
    (hv₁_one : ∫ x, v₁ x ∂volume = 1) (hv₂_one : ∫ y, v₂ y ∂volume = 1)
    (hvw₁ : ∀ x, v₁ x ≤ w₁ x) (hvw₂ : ∀ y, v₂ y ≤ w₂ y) :
    weightedPoincareConstant (tensorWeight d₁ d₂ v₁ v₂) (tensorWeight d₁ d₂ w₁ w₂) ≤
      max (weightedPoincareConstant v₁ w₁) (weightedPoincareConstant v₂ w₂) := by
  suffices hsup : ∀ (C₁ C₂ : ℝ≥0),
      SupportsWeightedPoincare v₁ w₁ C₁ → SupportsWeightedPoincare v₂ w₂ C₂ →
      SupportsWeightedPoincare (tensorWeight d₁ d₂ v₁ v₂) (tensorWeight d₁ d₂ w₁ w₂)
        (max (C₁ : ℝ) (C₂ : ℝ)) by
    refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨C₁, hC₁, hlt₁⟩ := weightedPoincareConstant_lt_iff.mp ((le_max_left _ _).trans_lt hr)
    obtain ⟨C₂, hC₂, hlt₂⟩ := weightedPoincareConstant_lt_iff.mp ((le_max_right _ _).trans_lt hr)
    refine (hsup C₁ C₂ hC₁ hC₂).weightedPoincareConstant_le.trans_lt ?_
    rw [← NNReal.coe_max, ENNReal.ofReal_coe_nnreal, ENNReal.coe_max]
    exact max_lt hlt₁ hlt₂
  intro C₁ C₂ hC₁ hC₂
  have htw_meas : Measurable (tensorWeight d₁ d₂ v₁ v₂) :=
    (hv₁_meas.comp (continuous_fst.comp (euclideanSplitEquiv d₁ d₂).symm.continuous).measurable).mul
      (hv₂_meas.comp (continuous_snd.comp (euclideanSplitEquiv d₁ d₂).symm.continuous).measurable)
  rw [supportsWeightedPoincare_iff_real htw_meas]
  refine ⟨le_max_of_le_left C₁.coe_nonneg, fun u hu ↦ ?_⟩
  set ν₂ : Measure (EuclideanSpace ℝ (Fin d₂)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (v₂ y))
  set φ : EuclideanSpace ℝ (Fin d₂) → ℝ :=
    fun y ↦ ∫ x, u (euclideanSplitEquiv d₁ d₂ (x, y)) * v₁ x ∂volume
  have hreal₁ := (supportsWeightedPoincare_iff_real hv₁_meas).mp hC₁
  have hreal₂ := (supportsWeightedPoincare_iff_real hv₂_meas).mp hC₂
  have hφ_bs : IsBoundedSmooth φ :=
    (marginal_isBoundedSmooth_and_fderiv hu hv₁_meas hv₁_nonneg hv₁_int).1
  have hslice_poinc : ∀ y,
      (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal
        (‖u (euclideanSplitEquiv d₁ d₂ (x, y)) - c‖ ^ 2 * v₁ x) ∂volume) ≤
      ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal
        (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * w₁ x) ∂volume :=
    fun y ↦ hreal₁.2 _ (hu.slice_left y)
  have hgrad1 :
      (∫⁻ y, (∫⁻ x, ENNReal.ofReal
          (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * w₁ x) ∂volume)
          ∂ν₂) ≤
        ∫⁻ p, ENNReal.ofReal
          (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1 *
            (w₁ p.1 * w₂ p.2)) ∂(volume.prod volume) := by
    have hgx := (continuous_euclidGradNormSq_slice_left hu).measurable
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        ENNReal.ofReal (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1 *
          (w₁ p.1 * w₂ p.2))) :=
      (hgx.mul ((hw₁_meas.comp measurable_fst).mul (hw₂_meas.comp measurable_snd))).ennreal_ofReal
    have hm_in : Measurable (fun y ↦ ∫⁻ x, ENNReal.ofReal
        (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * w₁ x) ∂volume) :=
      ((hgx.mul (hw₁_meas.comp measurable_fst)).ennreal_ofReal).lintegral_prod_left
    rw [lintegral_prod_symm _ hm1.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hv₂_meas.ennreal_ofReal hm_in]
    refine lintegral_mono fun y ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (hv₂_nonneg y)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw₁_nonneg : 0 ≤ w₁ x := (hv₁_nonneg x).trans (hvw₁ x)
    calc v₂ y * (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * w₁ x)
        = euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * (w₁ x * v₂ y) := by
          ring
      _ ≤ euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * (w₁ x * w₂ y) := by
          gcongr
          · exact euclidGradNormSq_nonneg _ _
          · exact hvw₂ y
  have hgrad2 := tensor_grad_bound_right hv₁_meas hw₁_meas hw₂_meas hv₁_nonneg hv₂_nonneg hv₁_int
    hv₁_one hvw₁ hvw₂ hu
  have hcomb :
      (∫⁻ p, ENNReal.ofReal
          (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1 *
            (w₁ p.1 * w₂ p.2)) ∂(volume.prod volume)) +
        (∫⁻ p, ENNReal.ofReal ((∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
          (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (w₁ p.1 * w₂ p.2))
          ∂(volume.prod volume)) ≤
        ∫⁻ z, ENNReal.ofReal (euclidGradNormSq u z * tensorWeight d₁ d₂ w₁ w₂ z) ∂volume := by
    have htw_w : Measurable (tensorWeight d₁ d₂ w₁ w₂) :=
      (hw₁_meas.comp
          (continuous_fst.comp (euclideanSplitEquiv d₁ d₂).symm.continuous).measurable).mul
        (hw₂_meas.comp
          (continuous_snd.comp (euclideanSplitEquiv d₁ d₂).symm.continuous).measurable)
    have hmz : Measurable (fun z ↦
        ENNReal.ofReal (euclidGradNormSq u z * tensorWeight d₁ d₂ w₁ w₂ z)) :=
      (hu.continuous_euclidGradNormSq.measurable.mul htw_w).ennreal_ofReal
    rw [← (measurePreserving_euclideanSplitEquiv d₁ d₂).lintegral_comp hmz]
    refine (le_lintegral_add _ _).trans (lintegral_mono fun p ↦ ?_)
    simp only [tensorWeight_euclideanSplitEquiv]
    have hwn : 0 ≤ w₁ p.1 * w₂ p.2 :=
      mul_nonneg ((hv₁_nonneg p.1).trans (hvw₁ p.1)) ((hv₂_nonneg p.2).trans (hvw₂ p.2))
    rw [euclidGradNormSq_split hu p, add_mul, ENNReal.ofReal_add
      (mul_nonneg (euclidGradNormSq_nonneg _ _) hwn)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hwn)]
  calc (⨅ c : ℝ, ∫⁻ z, ENNReal.ofReal (‖u z - c‖ ^ 2 * tensorWeight d₁ d₂ v₁ v₂ z) ∂volume)
      = (∫⁻ y, (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal
          (‖u (euclideanSplitEquiv d₁ d₂ (x, y)) - c‖ ^ 2 * v₁ x) ∂volume) ∂ν₂) +
        (⨅ c : ℝ, ∫⁻ y, ENNReal.ofReal (‖φ y - c‖ ^ 2 * v₂ y) ∂volume) :=
        tensor_var_decomp hv₁_meas hv₂_meas hv₁_nonneg hv₂_nonneg hv₁_int hv₂_int hv₁_one hv₂_one hu
    _ ≤ ENNReal.ofReal C₁ * (∫⁻ y, (∫⁻ x, ENNReal.ofReal
          (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', y))) x * w₁ x) ∂volume)
          ∂ν₂) +
        ENNReal.ofReal C₂ * ∫⁻ y, ENNReal.ofReal (euclidGradNormSq φ y * w₂ y) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add (lintegral_mono hslice_poinc) (hreal₂.2 φ hφ_bs)
    _ ≤ ENNReal.ofReal (max (C₁ : ℝ) (C₂ : ℝ)) *
          ((∫⁻ p, ENNReal.ofReal
              (euclidGradNormSq (fun x' ↦ u (euclideanSplitEquiv d₁ d₂ (x', p.2))) p.1 *
                (w₁ p.1 * w₂ p.2)) ∂(volume.prod volume)) +
            (∫⁻ p, ENNReal.ofReal ((∑ j : Fin d₂, ‖fderiv ℝ u (euclideanSplitEquiv d₁ d₂ p)
              (EuclideanSpace.single (Fin.natAdd d₁ j) (1 : ℝ))‖ ^ 2) * (w₁ p.1 * w₂ p.2))
              ∂(volume.prod volume))) := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hgrad1)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hgrad2)
    _ ≤ ENNReal.ofReal (max (C₁ : ℝ) (C₂ : ℝ)) *
          ∫⁻ z, ENNReal.ofReal (euclidGradNormSq u z * tensorWeight d₁ d₂ w₁ w₂ z) ∂volume := by
        gcongr

end Tensorization

end PaperLib.MeasureTheory
