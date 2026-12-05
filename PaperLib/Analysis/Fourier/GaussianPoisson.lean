/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Angular-Frequency Poisson Summation and Multivariate Quadratic Gaussians

Develops the angular-frequency Fourier transform `angularFourier f k = ∫ x, exp(-i ⟪k, x⟫_ℝ) f x`
on `EuclideanSpace ℝ ι`, proves Grafakos's power-decay Poisson summation over `ℤ^ι` and `2π ℤ^ι`,
and establishes Fourier transforms, partition-function dualities, and second-moment
directional-derivative Poisson summation for positive-definite quadratic Gaussians `exp(-xᵀ A x)`.

## Main declarations

* `PaperLib.Fourier.angularFourier`, `PaperLib.Fourier.angularFourier_eq_fourier`,
  `PaperLib.Fourier.intLatticeVec`, `PaperLib.Fourier.twoPiLatticeVec`: angular Fourier transform
  and lattice embeddings.
* `PaperLib.Fourier.integrable_of_power_decay`,
  `PaperLib.Fourier.tsum_angularFourier_twoPi_mul_exp_eq`,
  `PaperLib.Fourier.tsum_angularFourier_twoPi_eq`,
  `PaperLib.Fourier.tsum_angularFourier_twoPi_mul_exp_eq_fin`,
  `PaperLib.Fourier.tsum_angularFourier_twoPi_eq_fin`: Grafakos power-decay Poisson summation.
* `PaperLib.Fourier.quadForm`, `PaperLib.Fourier.quadGaussian`,
  `PaperLib.Fourier.exists_power_decay_quadGaussian`,
  `PaperLib.Fourier.angularFourier_quadGaussian`, `PaperLib.Fourier.tsum_quadGaussian_int_eq`,
  `PaperLib.Fourier.tsum_quadGaussian_int_eq_rpow`: quadratic Gaussians and partition-function
  duality.
* `PaperLib.Fourier.lineDeriv_two_exp_neg_quarter_quadForm`,
  `PaperLib.Fourier.lineDeriv_two_exp_neg_quarter_quadForm_inv`,
  `PaperLib.Fourier.angularFourier_sq_dotProduct_mul_quadGaussian`,
  `PaperLib.Fourier.tsum_sq_dotProduct_mul_quadGaussian_int_eq_neg_lineDeriv`,
  `PaperLib.Fourier.tsum_sq_dotProduct_mul_quadGaussian_int_eq`: directional derivatives and
  second-moment Gaussian Poisson summation.
* `PaperLib.Fourier.cartanA2Matrix`, `PaperLib.Fourier.posDef_cartanA2Matrix`,
  `PaperLib.Fourier.tsum_quadGaussian_cartanA2Matrix_eq`,
  `PaperLib.Fourier.not_summable_quadGaussian_zero_fin_one`,
  `PaperLib.Fourier.not_summable_quadGaussian_neg_one_fin_one`: `A₂` Cartan witness and sharpness.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Module Matrix Set Topology UnitAddTorus
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Nat Real

namespace PaperLib.Fourier

section AngularFourier
variable {ι : Type*} [Fintype ι]

/-- Angular-frequency Fourier transform `f̂(k) = ∫ x, exp(-i ⟪k, x⟫_ℝ) f(x) dx`. -/
@[expose] def angularFourier (f : EuclideanSpace ℝ ι → ℂ) (k : EuclideanSpace ℝ ι) : ℂ :=
  ∫ x : EuclideanSpace ℝ ι, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x

theorem angularFourier_def (f : EuclideanSpace ℝ ι → ℂ) (k : EuclideanSpace ℝ ι) :
    angularFourier f k =
      ∫ x : EuclideanSpace ℝ ι, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x := rfl

private lemma integrable_exp_neg_I_inner_mul {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f)
    (k : EuclideanSpace ℝ ι) :
    Integrable fun x ↦ Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x := by
  convert TauCeti.integrable_exp_neg_inner_smul hf k using 1
  ext x; rw [real_inner_comm x k, smul_eq_mul]; congr 2; ring

/-- Scaling relation `angularFourier f k = 𝓕 f ((2π)⁻¹ • k)`. -/
theorem angularFourier_eq_fourier (f : EuclideanSpace ℝ ι → ℂ) (k : EuclideanSpace ℝ ι) :
    angularFourier f k = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [← TauCeti.integral_exp_smul_eq_fourier, angularFourier_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [real_inner_comm x k, smul_eq_mul]; congr 2; ring)

@[simp, grind =] theorem angularFourier_zero_freq (f : EuclideanSpace ℝ ι → ℂ) :
    angularFourier f 0 = ∫ x : EuclideanSpace ℝ ι, f x := by simp [angularFourier_def]

@[simp, grind =] theorem angularFourier_zero (k : EuclideanSpace ℝ ι) :
    angularFourier (0 : EuclideanSpace ℝ ι → ℂ) k = 0 := by simp [angularFourier_def]

/-- Scalar homogeneity of `angularFourier`. -/
theorem angularFourier_smul (c : ℂ) (f : EuclideanSpace ℝ ι → ℂ) (k : EuclideanSpace ℝ ι) :
    angularFourier (c • f) k = c * angularFourier f k := by
  rw [angularFourier_def, angularFourier_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [Pi.smul_apply]; ring)

/-- Additivity of `angularFourier` on integrable functions. -/
theorem angularFourier_add {f g : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) (hg : Integrable g)
    (k : EuclideanSpace ℝ ι) :
    angularFourier (f + g) k = angularFourier f k + angularFourier g k := by
  rw [angularFourier_def, angularFourier_def, angularFourier_def,
    ← integral_add (integrable_exp_neg_I_inner_mul hf k) (integrable_exp_neg_I_inner_mul hg k)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [Pi.add_apply]; ring)

/-- Evenness of `angularFourier f` when `f(-x) = f(x)`. -/
theorem angularFourier_neg_of_even {f : EuclideanSpace ℝ ι → ℂ} (heven : ∀ x, f (-x) = f x)
    (k : EuclideanSpace ℝ ι) : angularFourier f (-k) = angularFourier f k := by
  rw [angularFourier_def, angularFourier_def, ← integral_neg_eq_self]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [heven x, inner_neg_left, inner_neg_right, neg_neg])

/-- Pointwise `L¹` bound `‖angularFourier f k‖ ≤ ∫ x, ‖f x‖`. -/
theorem norm_angularFourier_le (f : EuclideanSpace ℝ ι → ℂ) (k : EuclideanSpace ℝ ι) :
    ‖angularFourier f k‖ ≤ ∫ x : EuclideanSpace ℝ ι, ‖f x‖ := by
  rw [angularFourier_eq_fourier]; exact Real.norm_fourier_le_integral_norm f _

/-- Continuity of `angularFourier f` for `f ∈ L¹(EuclideanSpace ℝ ι)`. -/
theorem continuous_angularFourier {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) :
    Continuous (angularFourier f) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  rw [funext (angularFourier_eq_fourier f)]
  exact hcont.comp (continuous_id.const_smul (2 * Real.pi)⁻¹)

end AngularFourier

section LatticeVec
variable {ι : Type*}

/-- Canonical embedding of `m : ι → ℤ` into `EuclideanSpace ℝ ι`. -/
@[expose] def intLatticeVec (m : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (m i : ℝ))

theorem intLatticeVec_def (m : ι → ℤ) : intLatticeVec m = WithLp.toLp 2 (fun i ↦ (m i : ℝ)) := rfl

@[simp, grind =] theorem intLatticeVec_ofLp_apply (m : ι → ℤ) (i : ι) :
    (intLatticeVec m).ofLp i = (m i : ℝ) := rfl

@[simp, grind =] theorem intLatticeVec_zero : intLatticeVec (0 : ι → ℤ) = 0 := by
  ext i; simp [intLatticeVec_def]

@[simp, grind =] theorem intLatticeVec_neg (m : ι → ℤ) : intLatticeVec (-m) = -intLatticeVec m := by
  ext i; simp [intLatticeVec_def]

@[simp, grind =] theorem intLatticeVec_add (m n : ι → ℤ) :
    intLatticeVec (m + n) = intLatticeVec m + intLatticeVec n := by ext i; simp [intLatticeVec_def]

@[simp, grind =] theorem intLatticeVec_sub (m n : ι → ℤ) :
    intLatticeVec (m - n) = intLatticeVec m - intLatticeVec n := by ext i; simp [intLatticeVec_def]

/-- `intLatticeVec` is injective. -/
theorem intLatticeVec_injective : Function.Injective (intLatticeVec (ι := ι)) := fun _ _ h ↦ by
  ext i; exact Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) h)

/-- Canonical embedding of `m : ι → ℤ` onto `2π ℤ^ι` inside `EuclideanSpace ℝ ι`. -/
@[expose] def twoPiLatticeVec (m : ι → ℤ) : EuclideanSpace ℝ ι := (2 * Real.pi) • intLatticeVec m

theorem twoPiLatticeVec_def (m : ι → ℤ) : twoPiLatticeVec m = (2 * Real.pi) • intLatticeVec m := rfl

@[simp, grind =] theorem twoPiLatticeVec_ofLp_apply (m : ι → ℤ) (i : ι) :
    (twoPiLatticeVec m).ofLp i = 2 * Real.pi * (m i : ℝ) := rfl

@[simp, grind =] theorem twoPiLatticeVec_zero : twoPiLatticeVec (0 : ι → ℤ) = 0 := by
  simp [twoPiLatticeVec_def]

@[simp, grind =] theorem twoPiLatticeVec_neg (m : ι → ℤ) :
    twoPiLatticeVec (-m) = -twoPiLatticeVec m := by simp [twoPiLatticeVec_def]

@[simp, grind =] theorem twoPiLatticeVec_add (m n : ι → ℤ) :
    twoPiLatticeVec (m + n) = twoPiLatticeVec m + twoPiLatticeVec n := by
  simp [twoPiLatticeVec_def, smul_add]

@[simp, grind =] theorem twoPiLatticeVec_sub (m n : ι → ℤ) :
    twoPiLatticeVec (m - n) = twoPiLatticeVec m - twoPiLatticeVec n := by
  simp [twoPiLatticeVec_def, smul_sub]

private def euclidToTorus (y : EuclideanSpace ℝ ι) : UnitAddTorus ι :=
  fun i ↦ (y.ofLp i : UnitAddCircle)

private theorem euclidToTorus_def (y : EuclideanSpace ℝ ι) :
    euclidToTorus y = fun i ↦ (y.ofLp i : UnitAddCircle) := rfl

private theorem isQuotientMap_euclidToTorus : Topology.IsQuotientMap (euclidToTorus (ι := ι)) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.comp
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isQuotientMap

private theorem euclidToTorus_eq_iff {x y : EuclideanSpace ℝ ι} :
    euclidToTorus x = euclidToTorus y ↔ ∃ m : ι → ℤ, y = intLatticeVec m + x := by
  rw [euclidToTorus_def, euclidToTorus_def, TauCeti.UnitAddTorus.coe_eq_coe_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · ext i; have hi := congrFun hm i
    simp only [Pi.add_apply, WithLp.ofLp_add, intLatticeVec_ofLp_apply] at hi ⊢; linarith
  · ext i; have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hm
    simp only [WithLp.ofLp_add, intLatticeVec_ofLp_apply, Pi.add_apply] at hi ⊢; linarith

private theorem euclidToTorus_add_intLatticeVec (m : ι → ℤ) (y : EuclideanSpace ℝ ι) :
    euclidToTorus (intLatticeVec m + y) = euclidToTorus y := (euclidToTorus_eq_iff.2 ⟨m, rfl⟩).symm

variable [Fintype ι]

@[simp, grind =] theorem inner_intLatticeVec_left (m : ι → ℤ) (y : EuclideanSpace ℝ ι) :
    ⟪intLatticeVec m, y⟫_ℝ = ∑ i, (m i : ℝ) * y.ofLp i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

@[simp, grind =] theorem inner_intLatticeVec_right (x : EuclideanSpace ℝ ι) (m : ι → ℤ) :
    ⟪x, intLatticeVec m⟫_ℝ = ∑ i, x.ofLp i * (m i : ℝ) := by
  rw [real_inner_comm, inner_intLatticeVec_left]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp, grind =] theorem inner_twoPiLatticeVec_left (m : ι → ℤ) (y : EuclideanSpace ℝ ι) :
    ⟪twoPiLatticeVec m, y⟫_ℝ = 2 * Real.pi * ∑ i, (m i : ℝ) * y.ofLp i := by
  rw [twoPiLatticeVec_def, real_inner_smul_left, inner_intLatticeVec_left]

@[simp, grind =] theorem inner_twoPiLatticeVec_right (x : EuclideanSpace ℝ ι) (m : ι → ℤ) :
    ⟪x, twoPiLatticeVec m⟫_ℝ = 2 * Real.pi * ∑ i, x.ofLp i * (m i : ℝ) := by
  rw [twoPiLatticeVec_def, real_inner_smul_right, inner_intLatticeVec_right]

@[simp, grind =] theorem angularFourier_twoPiLatticeVec (f : EuclideanSpace ℝ ι → ℂ) (m : ι → ℤ) :
    angularFourier f (twoPiLatticeVec m) = 𝓕 f (intLatticeVec m) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [angularFourier_eq_fourier, twoPiLatticeVec_def, smul_smul, inv_mul_cancel₀ h2pi, one_smul]

end LatticeVec

section PowerDecayPoisson
variable {ι : Type*} [Fintype ι]

/-- Continuous functions bounded by `C * (1 + ‖x‖)^(-|ι| - δ)` (`δ > 0`) are integrable. -/
theorem integrable_of_power_decay {f : EuclideanSpace ℝ ι → ℂ} (hf : Continuous f) {C δ : ℝ}
    (hδ : 0 < δ) (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ)) :
    Integrable f := by
  have hfin : (finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < (Fintype.card ι : ℝ) + δ := by
    rw [finrank_euclideanSpace]; linarith
  refine ((integrable_one_add_norm hfin).const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [show -((Fintype.card ι : ℝ) + δ) = -(Fintype.card ι : ℝ) - δ by ring]; exact hdecay x

/-- Convergence of the lattice power series `∑ m : ι → ℤ, (1 + ‖intLatticeVec m‖)^(-|ι| - δ)`. -/
theorem summable_one_add_norm_intLatticeVec_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ι → ℤ ↦ (1 + ‖intLatticeVec m‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
  refine Summable.of_norm_bounded_eventually
    (TauCeti.summable_pi_int_norm_rpow (-(Fintype.card ι : ℝ) - δ) (by linarith)) ?_
  filter_upwards [(Set.finite_singleton (0 : ι → ℤ)).compl_mem_cofinite] with m hm
  have hsup : ‖m‖ ≤ ‖intLatticeVec m‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
    rw [← Int.norm_cast_real]; exact PiLp.norm_apply_le (intLatticeVec m) i
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hm) (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])

/-- Uniform Peetre-type majorization of `f (intLatticeVec m + y)` on `closedBall 0 R`. -/
theorem norm_translate_intLatticeVec_le_of_power_decay {f : EuclideanSpace ℝ ι → ℂ} {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ)) {R : ℝ} (hR : 0 ≤ R)
    (m : ι → ℤ) {y : EuclideanSpace ℝ ι} (hy : y ∈ Metric.closedBall 0 R) :
    ‖f (intLatticeVec m + y)‖ ≤ C * (1 + R) ^ ((Fintype.card ι : ℝ) + δ) *
      (1 + ‖intLatticeVec m‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
  rw [mem_closedBall_zero_iff] at hy; set r : ℝ := (Fintype.card ι : ℝ) + δ
  have hr_pos : 0 < r := by positivity
  have hneg : -(Fintype.card ι : ℝ) - δ = -r := by ring
  have hpeetre : 1 + ‖intLatticeVec m‖ ≤ (1 + R) * (1 + ‖intLatticeVec m + y‖) := by
    have htri := norm_sub_le (intLatticeVec m + y) y; rw [add_sub_cancel_right] at htri
    nlinarith [norm_nonneg y, norm_nonneg (intLatticeVec m + y)]
  have hA_pos : 0 < 1 + R := by linarith
  have hB_pos : 0 < 1 + ‖intLatticeVec m + y‖ := by positivity
  have hmono := Real.rpow_le_rpow_of_nonpos (by positivity) hpeetre (neg_nonpos.2 hr_pos.le)
  rw [Real.mul_rpow hA_pos.le hB_pos.le] at hmono
  have hrpow : (1 + ‖intLatticeVec m + y‖) ^ (-r) ≤ (1 + R) ^ r * (1 + ‖intLatticeVec m‖) ^ (-r) :=
    calc (1 + ‖intLatticeVec m + y‖) ^ (-r)
        = (1 + R) ^ r * ((1 + R) ^ (-r) * (1 + ‖intLatticeVec m + y‖) ^ (-r)) := by
          rw [← mul_assoc, ← Real.rpow_add hA_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (1 + R) ^ r * (1 + ‖intLatticeVec m‖) ^ (-r) := by gcongr
  calc ‖f (intLatticeVec m + y)‖
      ≤ C * (1 + ‖intLatticeVec m + y‖) ^ (-r) := by simpa [hneg] using hdecay (intLatticeVec m + y)
    _ ≤ C * ((1 + R) ^ r * (1 + ‖intLatticeVec m‖) ^ (-r)) := by gcongr
    _ = C * (1 + R) ^ r * (1 + ‖intLatticeVec m‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
        rw [hneg, mul_assoc]

/-- Absolute summability of `x ↦ f (intLatticeVec x + y)` under power decay. -/
theorem summable_norm_translate_intLatticeVec_of_power_decay {f : EuclideanSpace ℝ ι → ℂ}
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ))
    (y : EuclideanSpace ℝ ι) : Summable fun x : ι → ℤ ↦ ‖f (intLatticeVec x + y)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun x ↦ norm_translate_intLatticeVec_le_of_power_decay hC hδ hdecay (norm_nonneg y) x
      (mem_closedBall_zero_iff.2 le_rfl)) ((summable_one_add_norm_intLatticeVec_rpow hδ).mul_left _)

/-- Summability of `x ↦ f (intLatticeVec x + y)` under power decay. -/
theorem summable_translate_intLatticeVec_of_power_decay {f : EuclideanSpace ℝ ι → ℂ}
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ))
    (y : EuclideanSpace ℝ ι) : Summable fun x : ι → ℤ ↦ f (intLatticeVec x + y) :=
  (summable_norm_translate_intLatticeVec_of_power_decay hC hδ hdecay y).of_norm

/-- Continuity of the periodization `y ↦ ∑' x : ι → ℤ, f (intLatticeVec x + y)`. -/
theorem continuous_tsum_translate_intLatticeVec_of_power_decay {f : EuclideanSpace ℝ ι → ℂ}
    (hf : Continuous f) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ)) :
    Continuous fun y : EuclideanSpace ℝ ι ↦ ∑' x : ι → ℤ, f (intLatticeVec x + y) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  have hmaj := (summable_one_add_norm_intLatticeVec_rpow (ι := ι) hδ).mul_left
    (C * (1 + (‖y₀‖ + 1)) ^ ((Fintype.card ι : ℝ) + δ))
  have hcontOn : ContinuousOn (fun y ↦ ∑' x : ι → ℤ, f (intLatticeVec x + y)) (Metric.ball y₀ 1) :=
    continuousOn_tsum (fun _ ↦ (hf.comp (continuous_const.add continuous_id)).continuousOn) hmaj
      fun x y hy ↦ norm_translate_intLatticeVec_le_of_power_decay hC hδ hdecay (by positivity) x <|
        mem_closedBall_zero_iff.2 <| by
          rw [Metric.mem_ball, dist_eq_norm] at hy; linarith [norm_le_norm_add_norm_sub' y y₀]
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- **Grafakos Power-Decay Poisson Summation Formula** on `EuclideanSpace ℝ ι`. -/
theorem tsum_angularFourier_twoPi_mul_exp_eq {f : EuclideanSpace ℝ ι → ℂ} (hf : Continuous f)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ))
    (hsum : Summable fun m : ι → ℤ ↦ ‖angularFourier f (twoPiLatticeVec m)‖)
    (y : EuclideanSpace ℝ ι) :
    ∑' m : ι → ℤ, angularFourier f (twoPiLatticeVec m) *
        Complex.exp (Complex.I * (⟪twoPiLatticeVec m, y⟫_ℝ : ℂ)) =
      ∑' x : ι → ℤ, f (intLatticeVec x + y) := by
  let P₀ : C(EuclideanSpace ℝ ι, ℂ) := ⟨fun z ↦ ∑' x : ι → ℤ, f (intLatticeVec x + z),
    continuous_tsum_translate_intLatticeVec_of_power_decay hf hC hδ hdecay⟩
  have hfac : Function.FactorsThrough P₀ (euclidToTorus (ι := ι)) := fun z₁ _ hz ↦ by
    obtain ⟨m, rfl⟩ := euclidToTorus_eq_iff.1 hz
    simp only [P₀, ContinuousMap.coe_mk, ← add_assoc, ← intLatticeVec_add]
    exact ((Equiv.addRight m).tsum_eq fun x ↦ f (intLatticeVec x + z₁)).symm
  let P : C(UnitAddTorus ι, ℂ) := isQuotientMap_euclidToTorus.lift
    (f := ⟨euclidToTorus, isQuotientMap_euclidToTorus.continuous⟩) P₀ hfac
  have hP_eval (z : EuclideanSpace ℝ ι) :
      P (euclidToTorus z) = ∑' x : ι → ℤ, f (intLatticeVec x + z) :=
    DFunLike.congr_fun (isQuotientMap_euclidToTorus.lift_comp
      (f := ⟨euclidToTorus, isQuotientMap_euclidToTorus.continuous⟩) P₀ hfac) z
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  set D : Set (EuclideanSpace ℝ ι) := ZSpan.fundamentalDomain b
  let coords : EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have hmp : MeasurePreserving coords :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  have hcube_ae : coords ⁻¹' {w : ι → ℝ | ∀ i, w i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)}
      =ᵐ[volume] D := by
    have hcube : {w : ι → ℝ | ∀ i, w i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
        Set.univ.pi fun _ : ι ↦ Set.Ico (0 : ℝ) 1 := by
      simpa [Set.pi, volume_pi] using
        (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))
          (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
    have hset : coords ⁻¹' (Set.univ.pi fun _ : ι ↦ Set.Ico (0 : ℝ) 1) = D := by
      ext z; simp [coords, D, b, ZSpan.mem_fundamentalDomain]
    rw [← hset]; exact hmp.quasiMeasurePreserving.preimage_ae_eq hcube
  have hcoeff (n : ι → ℤ) : mFourierCoeff P n = angularFourier f (twoPiLatticeVec n) := by
    have h1 : mFourierCoeff P n =
        ∫ z in D, mFourier (-n) (euclidToTorus z) * ∑' x : ι → ℤ, f (intLatticeVec x + z) := by
      rw [mFourierCoeff_eq_integral P n 0,
        ← hmp.setIntegral_preimage_emb coords.measurableEmbedding, setIntegral_congr_set hcube_ae]
      refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b) fun z _ ↦ ?_
      change mFourier (-n) (euclidToTorus z) • P (euclidToTorus z) = _; rw [smul_eq_mul, hP_eval]
    have hD_bdd := ZSpan.fundamentalDomain_isBounded b
    obtain ⟨R₀, hR₀⟩ := hD_bdd.subset_closedBall 0; set R : ℝ := max R₀ 0
    have hDR : D ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hχ : Continuous fun z ↦ mFourier (-n) (euclidToTorus z) :=
      (mFourier (-n)).continuous.comp isQuotientMap_euclidToTorus.continuous
    have hint_term (x : ι → ℤ) :
        Integrable (fun z ↦ mFourier (-n) (euclidToTorus z) * f (intLatticeVec x + z))
          (volume.restrict D) :=
      ((hχ.mul (hf.comp (continuous_const.add continuous_id))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hDR
    set u : (ι → ℤ) → ℝ := fun x ↦ C * (1 + R) ^ ((Fintype.card ι : ℝ) + δ) *
      (1 + ‖intLatticeVec x‖) ^ (-(Fintype.card ι : ℝ) - δ)
    have hu_sum : Summable u := (summable_one_add_norm_intLatticeVec_rpow hδ).mul_left _
    have hsum_int : Summable fun x : ι → ℤ ↦
        ∫ z in D, ‖mFourier (-n) (euclidToTorus z) * f (intLatticeVec x + z)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun x ↦ ?_) (hu_sum.mul_right (volume.real D))
      have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
        (f := fun z ↦ ‖mFourier (-n) (euclidToTorus z) * f (intLatticeVec x + z)‖)
        (C := u x) hD_bdd.measure_lt_top fun z hz ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, UnitAddTorus.norm_mFourier_apply,
            one_mul]
          exact norm_translate_intLatticeVec_le_of_power_decay hC hδ hdecay
            (le_max_right _ _) x (hDR hz)
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hb
    have hswap : ∫ z in D, mFourier (-n) (euclidToTorus z) * ∑' x : ι → ℤ, f (intLatticeVec x + z) =
        ∑' x : ι → ℤ, ∫ z in D, mFourier (-n) (euclidToTorus z) * f (intLatticeVec x + z) := by
      simp_rw [← tsum_mul_left]
      exact (integral_tsum_of_summable_integral_norm hint_term hsum_int).symm
    let L : Submodule ℤ (EuclideanSpace ℝ ι) := Submodule.span ℤ (Set.range b)
    have : VAddInvariantMeasure L (EuclideanSpace ℝ ι) volume :=
      inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup (EuclideanSpace ℝ ι) volume)
    let eL : (ι → ℤ) ≃ₗ[ℤ] L := (b.restrictScalars ℤ).equivFun.symm
    have heL_val (x : ι → ℤ) : ((eL x : L) : EuclideanSpace ℝ ι) = intLatticeVec x := by
      ext i; have hi : b.repr (eL x) i = x i := by
        rw [← b.restrictScalars_repr_apply ℤ]; dsimp only [eL]
        rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp
      simpa [b] using hi
    have htsum_eL := eL.toEquiv.tsum_eq fun ℓ : L ↦
      ∫ z in D, 𝐞 (-⟪ℓ +ᵥ z, intLatticeVec n⟫_ℝ) • f (ℓ +ᵥ z)
    rw [h1, hswap, angularFourier_twoPiLatticeVec, Real.fourier_eq,
      (ZSpan.isAddFundamentalDomain b volume).integral_eq_tsum'' _
        ((Real.fourierIntegral_convergent_iff _).2 (integrable_of_power_decay hf hδ hdecay)),
      ← htsum_eL]
    congr 1 with x
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b) fun z _ ↦ ?_
    simp only [LinearEquiv.coe_toEquiv, Submodule.vadd_def, vadd_eq_add, heL_val,
      Circle.smul_def, smul_eq_mul]
    congr 1; rw [← euclidToTorus_add_intLatticeVec x z, euclidToTorus_def,
      TauCeti.UnitAddTorus.mFourier_coe_apply, Real.fourierChar_apply]
    congr 1; rw [inner_intLatticeVec_right]; push_cast
    simp only [Pi.neg_apply, Int.cast_neg, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_coeff : Summable (mFourierCoeff P) := .of_norm (by simpa [hcoeff] using hsum)
  have hser := hasSum_mFourier_series_apply_of_summable hsum_coeff (euclidToTorus y)
  rw [hP_eval] at hser; rw [← hser.tsum_eq]; congr 1 with m
  rw [hcoeff m, smul_eq_mul, euclidToTorus_def, TauCeti.UnitAddTorus.mFourier_coe_apply,
    inner_twoPiLatticeVec_left]
  congr 2; push_cast; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unshifted Grafakos Poisson summation (`y = 0`) on `EuclideanSpace ℝ ι`. -/
theorem tsum_angularFourier_twoPi_eq {f : EuclideanSpace ℝ ι → ℂ} (hf : Continuous f)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ))
    (hsum : Summable fun m : ι → ℤ ↦ ‖angularFourier f (twoPiLatticeVec m)‖) :
    ∑' m : ι → ℤ, angularFourier f (twoPiLatticeVec m) = ∑' x : ι → ℤ, f (intLatticeVec x) := by
  simpa using tsum_angularFourier_twoPi_mul_exp_eq hf hC hδ hdecay hsum 0

/-- Grafakos Poisson summation specialized to `EuclideanSpace ℝ (Fin n)`. -/
theorem tsum_angularFourier_twoPi_mul_exp_eq_fin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Continuous f) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) - δ))
    (hsum : Summable fun m : Fin n → ℤ ↦ ‖angularFourier f (twoPiLatticeVec m)‖)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∑' m : Fin n → ℤ, angularFourier f (twoPiLatticeVec m) *
        Complex.exp (Complex.I * (⟪twoPiLatticeVec m, y⟫_ℝ : ℂ)) =
      ∑' x : Fin n → ℤ, f (intLatticeVec x + y) :=
  tsum_angularFourier_twoPi_mul_exp_eq hf hC hδ (by simpa using hdecay) hsum y

/-- Unshifted Grafakos Poisson summation specialized to `EuclideanSpace ℝ (Fin n)`. -/
theorem tsum_angularFourier_twoPi_eq_fin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Continuous f) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hdecay : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) - δ))
    (hsum : Summable fun m : Fin n → ℤ ↦ ‖angularFourier f (twoPiLatticeVec m)‖) :
    ∑' m : Fin n → ℤ, angularFourier f (twoPiLatticeVec m) =
      ∑' x : Fin n → ℤ, f (intLatticeVec x) :=
  tsum_angularFourier_twoPi_eq hf hC hδ (by simpa using hdecay) hsum

end PowerDecayPoisson

section QuadFormBasic
variable {ι : Type*} [Fintype ι]

/-- Matrix quadratic form `xᵀ A x = dotProduct x (A.mulVec x)` on `ι → ℝ`. -/
@[expose] def quadForm (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := dotProduct x (A.mulVec x)

theorem quadForm_def (A : Matrix ι ι ℝ) (x : ι → ℝ) : quadForm A x = dotProduct x (A.mulVec x) :=
  rfl

/-- Multivariate quadratic Gaussian `g_A(x) = exp(-xᵀ A x)` on `EuclideanSpace ℝ ι`. -/
@[expose] def quadGaussian (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-quadForm A x.ofLp)

theorem quadGaussian_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadGaussian A x = Real.exp (-quadForm A x.ofLp) := rfl

@[simp, grind =] theorem quadForm_zero (A : Matrix ι ι ℝ) : quadForm A 0 = 0 := by
  simp [quadForm_def]

@[simp, grind =] theorem quadForm_zero_matrix (x : ι → ℝ) :
    quadForm (0 : Matrix ι ι ℝ) x = 0 := by simp [quadForm_def]

@[simp, grind =] theorem quadForm_one [DecidableEq ι] (x : ι → ℝ) :
    quadForm (1 : Matrix ι ι ℝ) x = x ⬝ᵥ x := by simp [quadForm_def]

@[simp, grind =] theorem quadForm_neg (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm A (-x) = quadForm A x := by
  simp [quadForm_def, mulVec_neg, neg_dotProduct, dotProduct_neg]

@[simp, grind =] theorem quadForm_smul (A : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  rw [quadForm_def, quadForm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]; ring

@[simp, grind =] theorem quadForm_smul_matrix (c : ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (c • A) x = c * quadForm A x := by simp [quadForm_def, smul_mulVec, dotProduct_smul]

@[simp, grind =] theorem quadForm_neg_matrix (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (-A) x = -quadForm A x := by simp [quadForm_def, neg_mulVec, dotProduct_neg]

@[simp, grind =] theorem quadForm_transpose (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm Aᵀ x = quadForm A x := by
  rw [quadForm_def, quadForm_def, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- Bilinear expansion of `quadForm A (x + y)`. -/
theorem quadForm_add (A : Matrix ι ι ℝ) (x y : ι → ℝ) : quadForm A (x + y) =
    quadForm A x + quadForm A y + dotProduct x (A.mulVec y) + dotProduct y (A.mulVec x) := by
  simp only [quadForm_def, mulVec_add, add_dotProduct, dotProduct_add]; ring

private lemma dotProduct_mulVec_comm_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x y : ι → ℝ) : dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
  have htr : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  rw [dotProduct_mulVec, ← vecMul_transpose, htr, dotProduct_comm]

/-- Symmetric polarization identity for `quadForm A (x + y)` when `A` is symmetric. -/
theorem quadForm_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x y : ι → ℝ) :
    quadForm A (x + y) = quadForm A x + quadForm A y + 2 * dotProduct x (A.mulVec y) := by
  rw [quadForm_add, dotProduct_mulVec_comm_of_isHermitian hA y x]; ring

/-- Nonnegativity of `quadForm A x` for positive-semidefinite `A`. -/
theorem quadForm_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : ι → ℝ) :
    0 ≤ quadForm A x := by simpa [quadForm_def] using hA.dotProduct_mulVec_nonneg x

/-- Strict positivity of `quadForm A x` at nonzero `x` for positive-definite `A`. -/
theorem quadForm_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < quadForm A x := by simpa [quadForm_def] using hA.dotProduct_mulVec_pos hx

omit [Fintype ι] in
private lemma posDef_smul_real [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) : (c • A).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simpa [Matrix.IsHermitian] using congrArg (c * ·) (congrFun (congrFun hA.isHermitian i) j)
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hc (hA.dotProduct_mulVec_pos hx)

@[simp, grind =] theorem quadGaussian_zero (A : Matrix ι ι ℝ) : quadGaussian A 0 = 1 := by
  simp [quadGaussian_def]

@[simp, grind =] theorem quadGaussian_neg (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadGaussian A (-x) = quadGaussian A x := by simp [quadGaussian_def]

/-- Pointwise positivity of `quadGaussian A x`. -/
theorem quadGaussian_pos (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : 0 < quadGaussian A x :=
  Real.exp_pos _

/-- Continuity of `quadGaussian A`. -/
theorem continuous_quadGaussian (A : Matrix ι ι ℝ) : Continuous (quadGaussian A) := by
  have hq : Continuous fun x : EuclideanSpace ℝ ι ↦ quadForm A x.ofLp := by
    simp only [quadForm_def, dotProduct, mulVec]; fun_prop
  exact Real.continuous_exp.comp hq.neg

end QuadFormBasic

section PosDefDecay
variable {ι : Type*} [Fintype ι]

private lemma quadForm_eq_sum_of_eigenvectors (M : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (μ : ι → ℝ)
    (heig : ∀ j : ι, M *ᵥ (b j).ofLp = μ j • (b j).ofLp) (x : EuclideanSpace ℝ ι) :
    quadForm M x.ofLp = ∑ j : ι, μ j * ((b.repr x).ofLp j) ^ 2 := by
  set u := b.repr x; have hx : x = ∑ j : ι, u.ofLp j • b j := (b.sum_repr x).symm
  have hMx : M *ᵥ x.ofLp = (∑ j : ι, (u.ofLp j * μ j) • b j).ofLp := by
    rw [hx]; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [heig j, smul_smul]
  have hinner : quadForm M x.ofLp = ⟪x, ∑ j : ι, (u.ofLp j * μ j) • b j⟫_ℝ := by
    rw [quadForm_def, hMx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner, hx]; simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp [b.orthonormal.1 i]; ring
  · intro j _ hji; simp [b.orthonormal.2 hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Uniform spectral coercivity `c * ‖x‖ ^ 2 ≤ quadForm A x.ofLp` (`c > 0`) for `A.PosDef`. -/
theorem exists_pos_mul_norm_sq_le_quadForm {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ quadForm A x.ofLp := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · set hAh := hA.isHermitian
    refine ⟨Finset.univ.inf' Finset.univ_nonempty hAh.eigenvalues,
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hA.eigenvalues_pos j, fun x ↦ ?_⟩
    rw [quadForm_eq_sum_of_eigenvectors A hAh.eigenvectorBasis hAh.eigenvalues
      hAh.mulVec_eigenvectorBasis x]
    have hnorm : ‖x‖ ^ 2 = ∑ j : ι, ((hAh.eigenvectorBasis.repr x).ofLp j) ^ 2 := by
      rw [← hAh.eigenvectorBasis.repr.norm_map x, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

private lemma exists_one_add_norm_rpow_mul_quadGaussian_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (s : ℝ) : ∃ C > 0, ∀ x : EuclideanSpace ℝ ι, (1 + ‖x‖) ^ s * quadGaussian A x ≤ C := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_sq_le_quadForm hA; set m : ℕ := ⌈max s 0⌉₊ + 1
  have hsm : s ≤ m :=
    (le_max_left s 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hm : 0 < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine ⟨(m ! : ℝ) / (c / 2) ^ m * Real.exp c, by positivity, fun x ↦ ?_⟩
  have hrpow : (1 + ‖x‖) ^ s ≤ (1 + ‖x‖) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hsm
  exact (mul_le_mul hrpow (Real.exp_le_exp.2 (by linarith [hcoer x]))
    (quadGaussian_pos A x).le (by positivity)).trans
    (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hc m (r := ‖x‖))

/-- Arbitrary Grafakos power-decay bound for `quadGaussian A` when `A.PosDef`. -/
theorem exists_power_decay_quadGaussian {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∀ δ > 0, ∃ C > 0, ∀ x : EuclideanSpace ℝ ι,
      quadGaussian A x ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
  intro δ _; obtain ⟨C, hC, hbound⟩ :=
    exists_one_add_norm_rpow_mul_quadGaussian_le hA ((Fintype.card ι : ℝ) + δ)
  refine ⟨C, hC, fun x ↦ ?_⟩; have hpos : 0 < 1 + ‖x‖ := by positivity
  have hexp_cancel : (1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + δ) *
      (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) = 1 := by
    rw [← Real.rpow_add hpos,
      show (Fintype.card ι : ℝ) + δ + (-(Fintype.card ι : ℝ) - δ) = 0 by ring, Real.rpow_zero]
  calc quadGaussian A x = ((1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + δ) * quadGaussian A x) *
        (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
          linear_combination quadGaussian A x * hexp_cancel.symm
    _ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) :=
          mul_le_mul_of_nonneg_right (hbound x) (by positivity)

/-- Every polynomial moment `x ↦ ‖x‖ ^ N * quadGaussian A x` is integrable when `A.PosDef`. -/
theorem integrable_norm_pow_mul_quadGaussian {A : Matrix ι ι ℝ} (hA : A.PosDef) (N : ℕ) :
    Integrable fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ N * quadGaussian A x := by
  obtain ⟨C, _, hbound⟩ :=
    exists_one_add_norm_rpow_mul_quadGaussian_le hA ((N : ℝ) + (Fintype.card ι : ℝ) + 1)
  have hfin : (finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < (Fintype.card ι : ℝ) + 1 := by
    rw [finrank_euclideanSpace]; linarith
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ N * quadGaussian A x :=
    (continuous_norm.pow N).mul (continuous_quadGaussian A)
  refine ((integrable_one_add_norm hfin).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) N) (quadGaussian_pos A x).le)]
  have hpow : ‖x‖ ^ N ≤ (1 + ‖x‖) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) N
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hsplit : (1 + ‖x‖) ^ (N : ℝ) = (1 + ‖x‖) ^ ((N : ℝ) + (Fintype.card ι : ℝ) + 1) *
      (1 + ‖x‖) ^ (-((Fintype.card ι : ℝ) + 1)) := by rw [← Real.rpow_add hpos]; congr 1; ring
  calc ‖x‖ ^ N * quadGaussian A x
      ≤ (1 + ‖x‖) ^ (N : ℝ) * quadGaussian A x :=
        mul_le_mul_of_nonneg_right hpow (quadGaussian_pos A x).le
    _ = ((1 + ‖x‖) ^ ((N : ℝ) + (Fintype.card ι : ℝ) + 1) * quadGaussian A x) *
          (1 + ‖x‖) ^ (-((Fintype.card ι : ℝ) + 1)) := by rw [hsplit]; ring
    _ ≤ C * (1 + ‖x‖) ^ (-((Fintype.card ι : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (hbound x) (by positivity)

/-- Summability of shifted quadratic Gaussians `x ↦ quadGaussian A (intLatticeVec x + y)`. -/
theorem summable_quadGaussian_int_add {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (y : EuclideanSpace ℝ ι) : Summable fun x : ι → ℤ ↦ quadGaussian A (intLatticeVec x + y) := by
  obtain ⟨C, hC, hdec⟩ := exists_power_decay_quadGaussian hA 1 one_pos
  have hdecC : ∀ z, ‖(quadGaussian A z : ℂ)‖ ≤ C * (1 + ‖z‖) ^ (-(Fintype.card ι : ℝ) - 1) :=
    fun z ↦ by simpa [Complex.norm_real, Real.norm_of_nonneg (quadGaussian_pos A z).le] using hdec z
  exact (summable_norm_translate_intLatticeVec_of_power_decay hC one_pos hdecC y).congr fun _ ↦ by
    simp [Complex.norm_real, Real.norm_of_nonneg (quadGaussian_pos A _).le]

/-- Summability of `x ↦ quadGaussian A (intLatticeVec x)` over `ι → ℤ` for `A.PosDef`. -/
theorem summable_quadGaussian_int {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Summable fun x : ι → ℤ ↦ quadGaussian A (intLatticeVec x) := by
  simpa using summable_quadGaussian_int_add hA 0

/-- Arbitrary Grafakos power-decay bound for `x ↦ (v ⬝ x)^2 * quadGaussian A x`. -/
theorem exists_power_decay_sq_dotProduct_mul_quadGaussian {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) : ∀ δ > 0, ∃ C > 0, ∀ x : EuclideanSpace ℝ ι,
      |(dotProduct v x.ofLp) ^ 2 * quadGaussian A x| ≤
        C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
  intro δ _; obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_one_add_norm_rpow_mul_quadGaussian_le hA ((Fintype.card ι : ℝ) + 2 + δ)
  let vLp : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  refine ⟨(1 + ‖vLp‖ ^ 2) * C₀, by positivity, fun x ↦ ?_⟩
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (quadGaussian_pos A x).le)]
  have h1 : |dotProduct v x.ofLp| ≤ ‖vLp‖ * ‖x‖ := by
    rw [show dotProduct v x.ofLp = ⟪vLp, x⟫_ℝ by
      simp [vLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
    exact abs_real_inner_le_norm vLp x
  have hcs : (dotProduct v x.ofLp) ^ 2 ≤ (1 + ‖vLp‖ ^ 2) * (1 + ‖x‖) ^ 2 :=
    calc (dotProduct v x.ofLp) ^ 2 = |dotProduct v x.ofLp| ^ 2 := (sq_abs _).symm
      _ ≤ (‖vLp‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖vLp‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖vLp‖ ^ 2 * (1 + ‖x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2) (sq_nonneg _)
      _ ≤ (1 + ‖vLp‖ ^ 2) * (1 + ‖x‖) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hsplit : (1 + ‖x‖) ^ 2 = (1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + 2 + δ) *
      (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  calc (dotProduct v x.ofLp) ^ 2 * quadGaussian A x
      ≤ (1 + ‖vLp‖ ^ 2) * (1 + ‖x‖) ^ 2 * quadGaussian A x :=
        mul_le_mul_of_nonneg_right hcs (quadGaussian_pos A x).le
    _ = (1 + ‖vLp‖ ^ 2) * ((1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + 2 + δ) * quadGaussian A x) *
          (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) := by rw [hsplit]; ring
    _ ≤ (1 + ‖vLp‖ ^ 2) * C₀ * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - δ) := by
        gcongr; exact hbound x

/-- Summability of `x ↦ (v ⬝ x)^2 * quadGaussian A x` over `ι → ℤ` for `A.PosDef`. -/
theorem summable_sq_dotProduct_mul_quadGaussian_int {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) : Summable fun x : ι → ℤ ↦
      (dotProduct v (intLatticeVec x).ofLp) ^ 2 * quadGaussian A (intLatticeVec x) := by
  obtain ⟨C, hC, hdec⟩ := exists_power_decay_sq_dotProduct_mul_quadGaussian hA v 1 one_pos
  have hdecC : ∀ z : EuclideanSpace ℝ ι,
      ‖(((dotProduct v z.ofLp) ^ 2 * quadGaussian A z : ℝ) : ℂ)‖ ≤
        C * (1 + ‖z‖) ^ (-(Fintype.card ι : ℝ) - 1) := fun z ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hdec z
  refine (summable_norm_translate_intLatticeVec_of_power_decay hC one_pos hdecC 0).congr fun _ ↦ ?_
  rw [add_zero, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (quadGaussian_pos A _).le)]

end PosDefDecay

section PosDefGaussian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma div_sqrt_det_eq_mul_rpow_neg_half {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) := by
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hA.det_pos.le]

private lemma prod_sqrt_eq_sqrt_prod {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∏ i ∈ s, Real.sqrt (g i) = Real.sqrt (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hg a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- **Angular Fourier Transform of a Positive-Definite Quadratic Gaussian**. -/
theorem angularFourier_quadGaussian {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : EuclideanSpace ℝ ι) :
    angularFourier (fun x ↦ (quadGaussian A x : ℂ)) k =
      ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
        Complex.exp (-(((1 / 4 : ℝ) * quadForm A⁻¹ k.ofLp : ℝ) : ℂ)) := by
  set hAh := hA.isHermitian
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := hAh.eigenvectorBasis.repr.symm
  have heig_inv (j : ι) : A⁻¹ *ᵥ (hAh.eigenvectorBasis j).ofLp =
      (hAh.eigenvalues j)⁻¹ • (hAh.eigenvectorBasis j).ofLp := by
    have hmul := congrArg (A⁻¹ *ᵥ ·) (hAh.mulVec_eigenvectorBasis j)
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA.det_pos.ne'),
      one_mulVec, mulVec_smul] at hmul
    have hsmul := congrArg ((hAh.eigenvalues j)⁻¹ • ·) hmul.symm
    rwa [smul_smul, inv_mul_cancel₀ (hA.eigenvalues_pos j).ne', one_smul] at hsmul
  rw [angularFourier_def, ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hintegrand (u : ι → ℝ) :
      Complex.exp (-Complex.I * (⟪k, e (WithLp.toLp 2 u)⟫_ℝ : ℂ)) *
          (quadGaussian A (e (WithLp.toLp 2 u)) : ℂ) =
        Complex.exp (-∑ j : ι, (hAh.eigenvalues j : ℂ) * (u j : ℂ) ^ 2 +
          ∑ j : ι, (-Complex.I * ((hAh.eigenvectorBasis.repr k).ofLp j : ℂ)) * (u j : ℂ)) := by
    have hrep : hAh.eigenvectorBasis.repr (e (WithLp.toLp 2 u)) = WithLp.toLp 2 u :=
      hAh.eigenvectorBasis.repr.apply_symm_apply _
    have hq : quadForm A (e (WithLp.toLp 2 u)).ofLp = ∑ j : ι, hAh.eigenvalues j * (u j) ^ 2 := by
      rw [quadForm_eq_sum_of_eigenvectors A hAh.eigenvectorBasis hAh.eigenvalues
        hAh.mulVec_eigenvectorBasis, hrep]
    have hinner : ⟪k, e (WithLp.toLp 2 u)⟫_ℝ =
        ∑ j : ι, (hAh.eigenvectorBasis.repr k).ofLp j * u j := by
      have hk : ⟪k, e (WithLp.toLp 2 u)⟫_ℝ =
          ⟪hAh.eigenvectorBasis.repr k, WithLp.toLp 2 u⟫_ℝ := by
        simpa [e] using (hAh.eigenvectorBasis.repr.inner_map_eq_flip k (WithLp.toLp 2 u)).symm
      rw [hk, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [quadGaussian_def, hq, hinner, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; rw [Finset.mul_sum]; ring_nf
  have hre : ∀ j : ι, 0 < ((hAh.eigenvalues j : ℂ)).re := fun j ↦ by
    simpa using hA.eigenvalues_pos j
  change (∫ u : ι → ℝ, Complex.exp (-Complex.I * (⟪k, e (WithLp.toLp 2 u)⟫_ℝ : ℂ)) *
    (quadGaussian A (e (WithLp.toLp 2 u)) : ℂ)) = _
  simp_rw [hintegrand]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hre _, Finset.prod_mul_distrib,
    ← Complex.exp_sum]; congr 1
  · have hfactor (j : ι) : ((Real.pi : ℂ) / (hAh.eigenvalues j : ℂ)) ^ (1 / 2 : ℂ) =
        (((Real.sqrt Real.pi / Real.sqrt (hAh.eigenvalues j) : ℝ) : ℂ)) := by
      have hdiv_nonneg : 0 ≤ Real.pi / hAh.eigenvalues j :=
        div_nonneg Real.pi_pos.le (hA.eigenvalues_pos j).le
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hdiv_nonneg, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
    simp_rw [hfactor, ← Complex.ofReal_prod, Finset.prod_div_distrib]; congr 1
    have hnum : (∏ _ : ι, Real.sqrt Real.pi) = Real.pi ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
    have hden : (∏ j : ι, Real.sqrt (hAh.eigenvalues j)) = Real.sqrt A.det := by
      rw [prod_sqrt_eq_sqrt_prod _ _ (fun j _ ↦ (hA.eigenvalues_pos j).le)]
      congr 1; simpa using hAh.det_eq_prod_eigenvalues.symm
    rw [hnum, hden]
  · congr 1; rw [quadForm_eq_sum_of_eigenvectors A⁻¹ hAh.eigenvectorBasis
      (fun j ↦ (hAh.eigenvalues j)⁻¹) heig_inv k, Finset.mul_sum]
    push_cast; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlam : (hAh.eigenvalues j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hA.eigenvalues_pos j).ne'
    field_simp [hlam]; ring_nf; simp only [Complex.I_sq]; ring

/-- Equivalent `(det A)^(-1/2)` formulation of `angularFourier_quadGaussian`. -/
theorem angularFourier_quadGaussian_rpow {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (k : EuclideanSpace ℝ ι) :
    angularFourier (fun x ↦ (quadGaussian A x : ℂ)) k =
      ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-(((1 / 4 : ℝ) * quadForm A⁻¹ k.ofLp : ℝ) : ℂ)) := by
  rw [angularFourier_quadGaussian hA, div_sqrt_det_eq_mul_rpow_neg_half hA]

/-- Summability of the dual Gaussian lattice series `m ↦ exp(-(1/4) (2π m)ᵀ A⁻¹ (2π m))`. -/
theorem summable_dual_quadGaussian_int {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Summable fun m : ι → ℤ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) := by
  have hB : ((Real.pi ^ 2) • A⁻¹).PosDef := posDef_smul_real hA.inv (by positivity)
  refine (summable_quadGaussian_int hB).congr fun m ↦ ?_
  rw [quadGaussian_def, twoPiLatticeVec_def, WithLp.ofLp_smul, quadForm_smul, quadForm_smul_matrix]
  congr 1; ring

/-- Shifted multivariate Gaussian Poisson summation over `ℂ` for `A.PosDef`. -/
theorem tsum_quadGaussian_int_add_eq {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (y : EuclideanSpace ℝ ι) :
    ∑' x : ι → ℤ, (quadGaussian A (intLatticeVec x + y) : ℂ) =
      ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
        ∑' m : ι → ℤ, (Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) : ℂ) *
          Complex.exp (Complex.I * (⟪twoPiLatticeVec m, y⟫_ℝ : ℂ)) := by
  let f : EuclideanSpace ℝ ι → ℂ := fun x ↦ (quadGaussian A x : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_quadGaussian A)
  obtain ⟨C, hC, hdec⟩ := exists_power_decay_quadGaussian hA 1 one_pos
  have hdecC : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - 1) := fun x ↦ by
    simpa [f, Complex.norm_real, Real.norm_of_nonneg (quadGaussian_pos A x).le] using hdec x
  have hsum_hat : Summable fun m : ι → ℤ ↦ ‖angularFourier f (twoPiLatticeVec m)‖ := by
    refine ((summable_dual_quadGaussian_int hA).mul_left
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det)).congr fun m ↦ ?_
    have hdet : 0 ≤ Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det := by positivity
    rw [angularFourier_quadGaussian hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdet,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]; ring_nf
  rw [(tsum_angularFourier_twoPi_mul_exp_eq hf_cont hC one_pos hdecC hsum_hat y).symm,
    ← tsum_mul_left]; congr 1 with m
  rw [angularFourier_quadGaussian hA, ← Complex.ofReal_neg, ← Complex.ofReal_exp]; ring_nf

/-- **Multivariate Gaussian Poisson Summation Formula** (`y = 0`) for `A.PosDef`. -/
theorem tsum_quadGaussian_int_eq {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∑' x : ι → ℤ, quadGaussian A (intLatticeVec x) =
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det) *
        ∑' m : ι → ℤ, Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) := by
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_mul, Complex.ofReal_tsum] using tsum_quadGaussian_int_add_eq hA 0

/-- Equivalent `(det A)^(-1/2)` formulation of `tsum_quadGaussian_int_eq`. -/
theorem tsum_quadGaussian_int_eq_rpow {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∑' x : ι → ℤ, quadGaussian A (intLatticeVec x) =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
        ∑' m : ι → ℤ, Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) := by
  rw [tsum_quadGaussian_int_eq hA, div_sqrt_det_eq_mul_rpow_neg_half hA]

end PosDefGaussian

section SecondMoment
variable {ι : Type*} [Fintype ι]

/-- Smoothness of `k ↦ exp(-(1/4) * quadForm B k)` on `ι → ℝ` for all `n : WithTop ℕ∞`. -/
theorem contDiff_exp_neg_quarter_quadForm (B : Matrix ι ι ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun k : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm B k)) := by
  have hq : ContDiff ℝ n (fun k : ι → ℝ ↦ quadForm B k) := by
    simp only [quadForm_def, dotProduct, mulVec]; fun_prop
  exact Real.contDiff_exp.comp (contDiff_const.mul hq)

/-- Smoothness (`ContDiff ℝ ⊤`) of `k ↦ exp(-(1/4) * quadForm A⁻¹ k)` on `ι → ℝ`. -/
theorem contDiff_exp_neg_quarter_quadForm_inv [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ContDiff ℝ ⊤ (fun k : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k)) :=
  contDiff_exp_neg_quarter_quadForm A⁻¹

private lemma hasDerivAt_exp_neg_quarter_quadForm_line {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (k v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 4) * quadForm B (k + s • v)))
      (Real.exp (-(1 / 4) * quadForm B (k + t • v)) *
        (-(1 / 2) * dotProduct v (B.mulVec (k + t • v)))) t := by
  have hpoly (s : ℝ) : -(1 / 4) * quadForm B (k + s • v) =
      -(1 / 4) * quadForm B k - (1 / 2) * dotProduct v (B.mulVec k) * s -
        (1 / 4) * quadForm B v * s ^ 2 := by
    rw [quadForm_symm hB k (s • v), quadForm_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_comm_of_isHermitian hB k v]; ring
  simp_rw [hpoly]
  have hd : HasDerivAt
      (fun s : ℝ ↦ -(1 / 4) * quadForm B k - (1 / 2) * dotProduct v (B.mulVec k) * s -
        (1 / 4) * quadForm B v * s ^ 2)
      (0 - (1 / 2) * dotProduct v (B.mulVec k) * 1 -
        (1 / 4) * quadForm B v * (2 * t ^ (2 - 1))) t :=
    (((hasDerivAt_const t _).sub ((hasDerivAt_id t).const_mul _)).sub
      ((hasDerivAt_pow 2 t).const_mul _))
  convert hd.exp using 1
  rw [← hpoly t, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← quadForm_def]; ring

/-- First directional derivative along `v` of `k ↦ exp(-(1/4) kᵀ B k)` for symmetric `B`. -/
theorem lineDeriv_exp_neg_quarter_quadForm {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (k v : ι → ℝ) : lineDeriv ℝ (fun k' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm B k')) k v =
      Real.exp (-(1 / 4) * quadForm B k) * (-(1 / 2) * dotProduct v (B.mulVec k)) :=
  HasLineDerivAt.lineDeriv
    (by simpa [HasLineDerivAt] using hasDerivAt_exp_neg_quarter_quadForm_line hB k v 0)

/-- First directional derivative along `v` of `k ↦ exp(-(1/4) kᵀ A⁻¹ k)` for `A.PosDef`. -/
theorem lineDeriv_exp_neg_quarter_quadForm_inv [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (k v : ι → ℝ) : lineDeriv ℝ (fun k' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k')) k v =
      Real.exp (-(1 / 4) * quadForm A⁻¹ k) * (-(1 / 2) * dotProduct v (A⁻¹.mulVec k)) :=
  lineDeriv_exp_neg_quarter_quadForm hA.inv.isHermitian k v

/-- Second directional derivative along `v` of `k ↦ exp(-(1/4) kᵀ B k)` for symmetric `B`. -/
theorem lineDeriv_two_exp_neg_quarter_quadForm {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (k v : ι → ℝ) :
    lineDeriv ℝ
        (fun k' ↦ lineDeriv ℝ (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm B k'')) k' v) k v =
      Real.exp (-(1 / 4) * quadForm B k) *
        (((1 / 2) * dotProduct v (B.mulVec k)) ^ 2 - (1 / 2) * quadForm B v) := by
  have hlin (k' : ι → ℝ) := lineDeriv_exp_neg_quarter_quadForm hB k' v
  refine HasLineDerivAt.lineDeriv ?_; rw [HasLineDerivAt]; simp_rw [hlin]
  have h1 := hasDerivAt_exp_neg_quarter_quadForm_line hB k v 0
  simp only [zero_smul, add_zero] at h1
  have h2lin (s : ℝ) : -(1 / 2) * dotProduct v (B.mulVec (k + s • v)) =
      -(1 / 2) * dotProduct v (B.mulVec k) - (1 / 2) * quadForm B v * s := by
    rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, ← quadForm_def]; ring
  simp_rw [h2lin]
  have h2 : HasDerivAt
      (fun s : ℝ ↦ -(1 / 2) * dotProduct v (B.mulVec k) - (1 / 2) * quadForm B v * s)
      (0 - (1 / 2) * quadForm B v * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) _).sub ((hasDerivAt_id (0 : ℝ)).const_mul _)
  convert h1.mul h2 using 1; simp only [zero_smul, add_zero]; ring

/-- Second directional derivative along `v` of `k ↦ exp(-(1/4) kᵀ A⁻¹ k)` for `A.PosDef`. -/
theorem lineDeriv_two_exp_neg_quarter_quadForm_inv [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (k v : ι → ℝ) :
    lineDeriv ℝ
        (fun k' ↦ lineDeriv ℝ (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')) k' v)
        k v =
      Real.exp (-(1 / 4) * quadForm A⁻¹ k) *
        (((1 / 2) * dotProduct v (A⁻¹.mulVec k)) ^ 2 - (1 / 2) * quadForm A⁻¹ v) :=
  lineDeriv_two_exp_neg_quarter_quadForm hA.inv.isHermitian k v

omit [Fintype ι] in
private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (g s : ℂ)) (g' : ℂ) t := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasDerivAt.scomp t hg

omit [Fintype ι] in
private lemma lineDeriv_const_mul_ofReal_ofLp (pref : ℂ) {G : (ι → ℝ) → ℝ}
    {k' : EuclideanSpace ℝ ι} {v : ι → ℝ} (hG : LineDifferentiableAt ℝ G k'.ofLp v) :
    lineDeriv ℝ (fun z : EuclideanSpace ℝ ι ↦ pref * (G z.ofLp : ℂ)) k' (WithLp.toLp 2 v) =
      pref * ((lineDeriv ℝ G k'.ofLp v : ℝ) : ℂ) :=
  HasLineDerivAt.lineDeriv ((hasDerivAt_ofReal_comp hG.hasLineDerivAt).const_mul pref)

private lemma hasLineDerivAt_angularFourier {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f)
    (hxf : Integrable fun x ↦ ‖x‖ * ‖f x‖) (k w : EuclideanSpace ℝ ι) :
    HasLineDerivAt ℝ (angularFourier f)
      (angularFourier (fun x ↦ (-Complex.I * (⟪w, x⟫_ℝ : ℂ)) * f x) k) k w := by
  rw [HasLineDerivAt]
  let F : ℝ → EuclideanSpace ℝ ι → ℂ := fun t x ↦
    Complex.exp (-Complex.I * (⟪k + t • w, x⟫_ℝ : ℂ)) * f x
  let F' : ℝ → EuclideanSpace ℝ ι → ℂ := fun t x ↦
    Complex.exp (-Complex.I * (⟪k + t • w, x⟫_ℝ : ℂ)) * ((-Complex.I * (⟪w, x⟫_ℝ : ℂ)) * f x)
  have hF_int (t : ℝ) : Integrable (F t) := integrable_exp_neg_I_inner_mul hf (k + t • w)
  have hF'_norm (t : ℝ) (x : EuclideanSpace ℝ ι) : ‖F' t x‖ ≤ ‖w‖ * (‖x‖ * ‖f x‖) := by
    have hexp : ‖Complex.exp (-Complex.I * (⟪k + t • w, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show (-Complex.I * (⟪k + t • w, x⟫_ℝ : ℂ)).re = 0 by simp,
        Real.exp_zero]
    rw [norm_mul, hexp, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w x) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hc : Continuous fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (-Complex.I * (⟪k + (0 : ℝ) • w, x⟫_ℝ : ℂ)) *
          (-Complex.I * (⟪w, x⟫_ℝ : ℂ)) := by fun_prop
    exact (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply, F']; ring)
  have hdiff (x : EuclideanSpace ℝ ι) (t : ℝ) : HasDerivAt (F · x) (F' t x) t := by
    have hlin (s : ℝ) : -Complex.I * (⟪k + s • w, x⟫_ℝ : ℂ) =
        -Complex.I * (⟪k, x⟫_ℝ : ℂ) + (-Complex.I * (⟪w, x⟫_ℝ : ℂ)) * (s : ℂ) := by
      rw [inner_add_left, real_inner_smul_left]; push_cast; ring
    have hd_phase : HasDerivAt (fun s : ℝ ↦ -Complex.I * (⟪k + s • w, x⟫_ℝ : ℂ))
        (-Complex.I * (⟪w, x⟫_ℝ : ℂ)) t := by
      simp_rw [hlin]
      have hd0 := ((hasDerivAt_ofReal_comp (hasDerivAt_id' t)).const_mul
        (-Complex.I * (⟪w, x⟫_ℝ : ℂ))).const_add (-Complex.I * (⟪k, x⟫_ℝ : ℂ))
      simpa only [Complex.ofReal_one, mul_one] using hd0
    simpa [F, F', mul_assoc] using hd_phase.cexp.mul_const (f x)
  simpa [angularFourier_def, F, F'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) univ_mem
      (Eventually.of_forall fun t ↦ (hF_int t).aestronglyMeasurable) (hF_int 0) hF'_meas
      (Eventually.of_forall fun x t _ ↦ hF'_norm t x) (hxf.const_mul ‖w‖)
      (Eventually.of_forall fun x t _ ↦ hdiff x t)).2

section PosDefSecondMoment
variable [DecidableEq ι]

/-- **Second-Moment Angular Fourier Transform (Directional-Derivative Form)**. -/
theorem angularFourier_sq_dotProduct_mul_quadGaussian_eq_neg_lineDeriv
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) (k : EuclideanSpace ℝ ι) :
    angularFourier (fun x ↦ (((dotProduct v x.ofLp) ^ 2 * quadGaussian A x : ℝ) : ℂ)) k =
      -(((Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
        ((lineDeriv ℝ (fun k' ↦ lineDeriv ℝ
          (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')) k' v) k.ofLp v : ℝ) : ℂ)) := by
  let vLp : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let gC : EuclideanSpace ℝ ι → ℂ := fun x ↦ (quadGaussian A x : ℂ)
  let g₁ : EuclideanSpace ℝ ι → ℂ := fun x ↦ (-Complex.I * (⟪vLp, x⟫_ℝ : ℂ)) * gC x
  have hgC_int : Integrable gC := by
    convert Complex.ofRealCLM.integrable_comp (integrable_norm_pow_mul_quadGaussian hA 0) using 1
    ext x; simp [gC]
  have hxgC_int : Integrable fun x ↦ ‖x‖ * ‖gC x‖ :=
    (integrable_norm_pow_mul_quadGaussian hA 1).congr (Eventually.of_forall fun x ↦ by
      simp [gC, Complex.norm_real, Real.norm_of_nonneg (quadGaussian_pos A x).le])
  have hg₁_int : Integrable g₁ := by
    have hc : Continuous fun x : EuclideanSpace ℝ ι ↦ -Complex.I * (⟪vLp, x⟫_ℝ : ℂ) := by fun_prop
    refine ((integrable_norm_pow_mul_quadGaussian hA 1).const_mul ‖vLp‖).mono'
      (hc.aestronglyMeasurable.mul hgC_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    simp only [g₁, gC, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (quadGaussian_pos A x), pow_one]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm vLp x)
      (quadGaussian_pos A x).le).trans_eq (by ring)
  have hxg₁_int : Integrable fun x ↦ ‖x‖ * ‖g₁ x‖ := by
    refine ((integrable_norm_pow_mul_quadGaussian hA 2).const_mul ‖vLp‖).mono'
      (continuous_norm.aestronglyMeasurable.mul hg₁_int.norm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg (g₁ x)))]
    simp only [g₁, gC, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (quadGaussian_pos A x)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm vLp x)
      (quadGaussian_pos A x).le) (norm_nonneg x)).trans_eq (by ring)
  have hlin1 (k' : EuclideanSpace ℝ ι) :
      lineDeriv ℝ (angularFourier gC) k' vLp = angularFourier g₁ k' :=
    (hasLineDerivAt_angularFourier hgC_int hxgC_int k' vLp).lineDeriv
  have hlin2 : lineDeriv ℝ (fun k' ↦ lineDeriv ℝ (angularFourier gC) k' vLp) k vLp =
      angularFourier (fun x ↦ (-Complex.I * (⟪vLp, x⟫_ℝ : ℂ)) * g₁ x) k := by
    simp_rw [hlin1]; exact (hasLineDerivAt_angularFourier hg₁_int hxg₁_int k vLp).lineDeriv
  set pref : ℂ := ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ)
  let ψ : (ι → ℝ) → ℝ := fun k'' ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')
  have hfgC : angularFourier gC = fun z ↦ pref * (ψ z.ofLp : ℂ) := funext fun z ↦ by
    rw [angularFourier_quadGaussian hA, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    dsimp only [pref, ψ]; congr 3; ring
  have hψ_diff : Differentiable ℝ ψ :=
    (contDiff_exp_neg_quarter_quadForm_inv A).differentiable (by simp)
  have hψ1_diff : Differentiable ℝ (fun k' : ι → ℝ ↦ lineDeriv ℝ ψ k' v) := by
    rw [funext fun k' ↦ lineDeriv_exp_neg_quarter_quadForm_inv hA k' v]
    have hlin_diff : Differentiable ℝ (fun k' : ι → ℝ ↦ -(1 / 2) * dotProduct v (A⁻¹.mulVec k')) :=
      by simp only [dotProduct, mulVec]; fun_prop
    exact hψ_diff.mul hlin_diff
  have hclosed2 : lineDeriv ℝ (fun k' ↦ lineDeriv ℝ (angularFourier gC) k' vLp) k vLp =
      pref * ((lineDeriv ℝ (fun k' ↦ lineDeriv ℝ ψ k' v) k.ofLp v : ℝ) : ℂ) := by
    rw [hfgC, funext fun k' ↦
      lineDeriv_const_mul_ofReal_ofLp pref (hψ_diff k'.ofLp).lineDifferentiableAt]
    exact lineDeriv_const_mul_ofReal_ofLp pref (hψ1_diff k.ofLp).lineDifferentiableAt
  have hcomb : angularFourier (fun x ↦ (-Complex.I * (⟪vLp, x⟫_ℝ : ℂ)) * g₁ x) k =
      -angularFourier (fun x ↦ (((dotProduct v x.ofLp) ^ 2 * quadGaussian A x : ℝ) : ℂ)) k := by
    have hfn : (fun x : EuclideanSpace ℝ ι ↦ (-Complex.I * (⟪vLp, x⟫_ℝ : ℂ)) * g₁ x) =
        (-1 : ℂ) • fun x ↦ (((dotProduct v x.ofLp) ^ 2 * quadGaussian A x : ℝ) : ℂ) := by
      ext x; have hvx : ⟪vLp, x⟫_ℝ = dotProduct v x.ofLp := by
        simp [vLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [g₁, gC, hvx, Pi.smul_apply, smul_eq_mul]; push_cast; ring_nf
      simp only [Complex.I_sq]; ring
    rw [hfn, angularFourier_smul, neg_one_mul]
  rw [hcomb, hclosed2] at hlin2; exact neg_eq_iff_eq_neg.mp hlin2.symm

/-- **Second-Moment Angular Fourier Transform (Closed-Form Algebra)**. -/
theorem angularFourier_sq_dotProduct_mul_quadGaussian {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) (k : EuclideanSpace ℝ ι) :
    angularFourier (fun x ↦ (((dotProduct v x.ofLp) ^ 2 * quadGaussian A x : ℝ) : ℂ)) k =
      ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) *
        ((Real.exp (-(1 / 4) * quadForm A⁻¹ k.ofLp) *
          ((1 / 2) * quadForm A⁻¹ v -
            (1 / 4) * (dotProduct v (A⁻¹.mulVec k.ofLp)) ^ 2) : ℝ) : ℂ) := by
  rw [angularFourier_sq_dotProduct_mul_quadGaussian_eq_neg_lineDeriv hA v k,
    lineDeriv_two_exp_neg_quarter_quadForm_inv hA k.ofLp v]; push_cast; ring

/-- Absolute summability of the dual second-directional-derivative lattice series over `2π ℤ^ι`. -/
theorem summable_norm_lineDeriv_two_dual_quadGaussian_int {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) : Summable fun m : ι → ℤ ↦
      |lineDeriv ℝ (fun k' ↦ lineDeriv ℝ
        (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')) k' v)
        (twoPiLatticeVec m).ofLp v| := by
  have hB : ((Real.pi ^ 2) • A⁻¹).PosDef := posDef_smul_real hA.inv (by positivity)
  let w : ι → ℝ := Real.pi • (A⁻¹.mulVec v)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    ((summable_sq_dotProduct_mul_quadGaussian_int hB w).add
      ((summable_quadGaussian_int hB).mul_left ((1 / 2) * quadForm A⁻¹ v)))
  rw [lineDeriv_two_exp_neg_quarter_quadForm_inv hA]
  have hexp_eq : Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) =
      quadGaussian ((Real.pi ^ 2) • A⁻¹) (intLatticeVec m) := by
    rw [quadGaussian_def, twoPiLatticeVec_def, WithLp.ofLp_smul, quadForm_smul,
      quadForm_smul_matrix]; congr 1; ring
  have hdot_eq : (1 / 2) * dotProduct v (A⁻¹.mulVec (twoPiLatticeVec m).ofLp) =
      dotProduct w (intLatticeVec m).ofLp := by
    rw [twoPiLatticeVec_def, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_comm_of_isHermitian hA.inv.isHermitian v (intLatticeVec m).ofLp]
    simp only [w, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring
  have hqv_nonneg : 0 ≤ (1 / 2) * quadForm A⁻¹ v :=
    mul_nonneg (by positivity) (quadForm_nonneg_of_posSemidef hA.inv.posSemidef v)
  rw [hexp_eq, hdot_eq, abs_mul, abs_of_pos (quadGaussian_pos _ _)]
  calc quadGaussian ((Real.pi ^ 2) • A⁻¹) (intLatticeVec m) *
          |(dotProduct w (intLatticeVec m).ofLp) ^ 2 - (1 / 2) * quadForm A⁻¹ v|
      ≤ quadGaussian ((Real.pi ^ 2) • A⁻¹) (intLatticeVec m) *
          (|(dotProduct w (intLatticeVec m).ofLp) ^ 2| + |(1 / 2) * quadForm A⁻¹ v|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (quadGaussian_pos _ _).le
    _ = (dotProduct w (intLatticeVec m).ofLp) ^ 2 *
          quadGaussian ((Real.pi ^ 2) • A⁻¹) (intLatticeVec m) +
        (1 / 2) * quadForm A⁻¹ v * quadGaussian ((Real.pi ^ 2) • A⁻¹) (intLatticeVec m) := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hqv_nonneg]; ring

/-- Summability of the dual second-directional-derivative lattice series over `2π ℤ^ι`. -/
theorem summable_lineDeriv_two_dual_quadGaussian_int {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) : Summable fun m : ι → ℤ ↦
      lineDeriv ℝ (fun k' ↦ lineDeriv ℝ
        (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')) k' v)
        (twoPiLatticeVec m).ofLp v :=
  Summable.of_norm (summable_norm_lineDeriv_two_dual_quadGaussian_int hA v)

/-- **Second-Moment Gaussian Poisson Summation Formula (Directional-Derivative Form)**. -/
theorem tsum_sq_dotProduct_mul_quadGaussian_int_eq_neg_lineDeriv
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    ∑' x : ι → ℤ, (dotProduct v (intLatticeVec x).ofLp) ^ 2 * quadGaussian A (intLatticeVec x) =
      -(Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det) *
        ∑' m : ι → ℤ, lineDeriv ℝ
          (fun k' ↦ lineDeriv ℝ (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')) k' v)
          (twoPiLatticeVec m).ofLp v := by
  let h : EuclideanSpace ℝ ι → ℂ := fun x ↦ (((dotProduct v x.ofLp) ^ 2 * quadGaussian A x : ℝ) : ℂ)
  have hh_cont : Continuous h := by
    have hdot : Continuous fun x : EuclideanSpace ℝ ι ↦ dotProduct v x.ofLp := by
      simp only [dotProduct]; fun_prop
    exact Complex.continuous_ofReal.comp ((hdot.pow 2).mul (continuous_quadGaussian A))
  obtain ⟨C, hC, hdec⟩ := exists_power_decay_sq_dotProduct_mul_quadGaussian hA v 1 one_pos
  have hdecC : ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ (-(Fintype.card ι : ℝ) - 1) := fun x ↦ by
    simpa [h, Complex.norm_real, Real.norm_eq_abs] using hdec x
  have hsum_hat : Summable fun m : ι → ℤ ↦ ‖angularFourier h (twoPiLatticeVec m)‖ := by
    refine ((summable_norm_lineDeriv_two_dual_quadGaussian_int hA v).mul_left
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det)).congr fun m ↦ ?_
    have hpref : 0 ≤ Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det := by positivity
    rw [angularFourier_sq_dotProduct_mul_quadGaussian_eq_neg_lineDeriv hA v (twoPiLatticeVec m),
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref, Complex.norm_real,
      Real.norm_eq_abs]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, (tsum_angularFourier_twoPi_eq hh_cont hC one_pos hdecC hsum_hat).symm,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_tsum, ← tsum_mul_left]
  congr 1 with m
  rw [angularFourier_sq_dotProduct_mul_quadGaussian_eq_neg_lineDeriv hA v (twoPiLatticeVec m),
    neg_mul]

/-- Equivalent `(det A)^(-1/2)` form of
`tsum_sq_dotProduct_mul_quadGaussian_int_eq_neg_lineDeriv`. -/
theorem tsum_sq_dotProduct_mul_quadGaussian_int_eq_neg_lineDeriv_rpow
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    ∑' x : ι → ℤ, (dotProduct v (intLatticeVec x).ofLp) ^ 2 * quadGaussian A (intLatticeVec x) =
      -(Real.pi ^ ((Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ))) *
        ∑' m : ι → ℤ, lineDeriv ℝ
          (fun k' ↦ lineDeriv ℝ (fun k'' : ι → ℝ ↦ Real.exp (-(1 / 4) * quadForm A⁻¹ k'')) k' v)
          (twoPiLatticeVec m).ofLp v := by
  rw [tsum_sq_dotProduct_mul_quadGaussian_int_eq_neg_lineDeriv hA v,
    div_sqrt_det_eq_mul_rpow_neg_half hA]

/-- **Second-Moment Gaussian Poisson Summation Formula (Expanded Form)**. -/
theorem tsum_sq_dotProduct_mul_quadGaussian_int_eq {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) :
    ∑' x : ι → ℤ, (dotProduct v (intLatticeVec x).ofLp) ^ 2 * quadGaussian A (intLatticeVec x) =
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det) *
        ∑' m : ι → ℤ, Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) *
          ((1 / 2) * quadForm A⁻¹ v -
            (1 / 4) * (dotProduct v (A⁻¹.mulVec (twoPiLatticeVec m).ofLp)) ^ 2) := by
  rw [tsum_sq_dotProduct_mul_quadGaussian_int_eq_neg_lineDeriv hA v, neg_mul, neg_mul_eq_mul_neg,
    ← tsum_neg]; congr 1; refine tsum_congr fun m ↦ ?_
  rw [lineDeriv_two_exp_neg_quarter_quadForm_inv hA (twoPiLatticeVec m).ofLp v]; ring

/-- Equivalent `(det A)^(-1/2)` form of `tsum_sq_dotProduct_mul_quadGaussian_int_eq`. -/
theorem tsum_sq_dotProduct_mul_quadGaussian_int_eq_rpow {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) :
    ∑' x : ι → ℤ, (dotProduct v (intLatticeVec x).ofLp) ^ 2 * quadGaussian A (intLatticeVec x) =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
        ∑' m : ι → ℤ, Real.exp (-(1 / 4) * quadForm A⁻¹ (twoPiLatticeVec m).ofLp) *
          ((1 / 2) * quadForm A⁻¹ v -
            (1 / 4) * (dotProduct v (A⁻¹.mulVec (twoPiLatticeVec m).ofLp)) ^ 2) := by
  rw [tsum_sq_dotProduct_mul_quadGaussian_int_eq hA v, div_sqrt_det_eq_mul_rpow_neg_half hA]

end PosDefSecondMoment
end SecondMoment

section ExamplesAndSharpness

/-- Non-diagonal symmetric `2 × 2` Cartan matrix of root system `A₂`. -/
@[expose] def cartanA2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1

theorem cartanA2Matrix_def :
    cartanA2Matrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := rfl

/-- Explicit quadratic form `2 x₀² - 2 x₀ x₁ + 2 x₁²` of `cartanA2Matrix`. -/
theorem quadForm_cartanA2Matrix (x : Fin 2 → ℝ) :
    quadForm cartanA2Matrix x = 2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
  simp only [quadForm_def, cartanA2Matrix_def, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.of_apply, Fin.isValue]; norm_num; ring

/-- `cartanA2Matrix` has determinant `3`. -/
theorem det_cartanA2Matrix : cartanA2Matrix.det = 3 := by
  rw [Matrix.det_fin_two]; simp [cartanA2Matrix_def]; norm_num

/-- `cartanA2Matrix` is genuinely non-diagonal (`cartanA2Matrix ≠ diagonal d`). -/
theorem cartanA2Matrix_ne_diagonal (d : Fin 2 → ℝ) : cartanA2Matrix ≠ Matrix.diagonal d := by
  intro h; have h01 := congrFun (congrFun h 0) 1; simp [cartanA2Matrix_def, Matrix.diagonal] at h01

/-- `cartanA2Matrix` is symmetric positive definite. -/
theorem posDef_cartanA2Matrix : cartanA2Matrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cartanA2Matrix_def]
  · change 0 < quadForm cartanA2Matrix x
    rw [quadForm_cartanA2Matrix, show 2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 =
        x 0 ^ 2 + (x 0 - x 1) ^ 2 + x 1 ^ 2 by ring]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1; positivity
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0; positivity

/-- Concrete Gaussian Poisson summation instantiated on `cartanA2Matrix`. -/
theorem tsum_quadGaussian_cartanA2Matrix_eq :
    ∑' x : Fin 2 → ℤ, Real.exp (-(2 * (x 0 : ℝ) ^ 2 - 2 * (x 0 : ℝ) * (x 1 : ℝ) +
        2 * (x 1 : ℝ) ^ 2)) =
      (Real.pi / Real.sqrt 3) * ∑' m : Fin 2 → ℤ,
        Real.exp (-(1 / 4) * quadForm cartanA2Matrix⁻¹ (twoPiLatticeVec m).ofLp) := by
  have h := tsum_quadGaussian_int_eq posDef_cartanA2Matrix
  rw [Fintype.card_fin, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    det_cartanA2Matrix] at h
  refine (tsum_congr fun x ↦ ?_).trans h; rw [quadGaussian_def, quadForm_cartanA2Matrix]; rfl

/-- Concrete second-moment Gaussian Poisson summation instantiated on `cartanA2Matrix`. -/
theorem tsum_sq_dotProduct_mul_quadGaussian_cartanA2Matrix_eq (v : Fin 2 → ℝ) :
    ∑' x : Fin 2 → ℤ, (dotProduct v (intLatticeVec x).ofLp) ^ 2 *
        quadGaussian cartanA2Matrix (intLatticeVec x) =
      (Real.pi / Real.sqrt 3) * ∑' m : Fin 2 → ℤ,
        Real.exp (-(1 / 4) * quadForm cartanA2Matrix⁻¹ (twoPiLatticeVec m).ofLp) *
          ((1 / 2) * quadForm cartanA2Matrix⁻¹ v -
            (1 / 4) * (dotProduct v (cartanA2Matrix⁻¹.mulVec (twoPiLatticeVec m).ofLp)) ^ 2) := by
  have h := tsum_sq_dotProduct_mul_quadGaussian_int_eq posDef_cartanA2Matrix v
  rwa [Fintype.card_fin, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    det_cartanA2Matrix] at h

/-- **Sharpness of Positive Definiteness**: for `A = 0` on `Fin 1`, `exp(-quadForm 0 x)` is not
summable over `Fin 1 → ℤ`. -/
theorem not_summable_quadGaussian_zero_fin_one :
    ¬ Summable (fun x : Fin 1 → ℤ ↦
        Real.exp (-quadForm (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun i ↦ (x i : ℝ)))) := by
  intro hsum
  have _ : Infinite (Fin 1 → ℤ) :=
    Infinite.of_surjective (fun f : Fin 1 → ℤ ↦ f 0) fun z ↦ ⟨fun _ ↦ z, rfl⟩
  have htend := hsum.tendsto_cofinite_zero
  simp only [quadForm_zero_matrix, neg_zero, Real.exp_zero] at htend
  exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)

/-- **Sharpness of Positive Definiteness**: for symmetric invertible `A = -1` on `Fin 1`,
`exp(-quadForm (-1) x)` is not summable over `Fin 1 → ℤ`. -/
theorem not_summable_quadGaussian_neg_one_fin_one :
    ¬ Summable (fun x : Fin 1 → ℤ ↦
        Real.exp (-quadForm (-1 : Matrix (Fin 1) (Fin 1) ℝ) (fun i ↦ (x i : ℝ)))) := by
  intro hsum
  have _ : Infinite (Fin 1 → ℤ) :=
    Infinite.of_surjective (fun f : Fin 1 → ℤ ↦ f 0) fun z ↦ ⟨fun _ ↦ z, rfl⟩
  obtain ⟨x, hx⟩ := Filter.Eventually.exists
    (hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos))
  have hge : 1 ≤ Real.exp (-quadForm (-1 : Matrix (Fin 1) (Fin 1) ℝ) (fun i ↦ (x i : ℝ))) := by
    rw [quadForm_neg_matrix, neg_neg, quadForm_one, Real.one_le_exp_iff]
    simpa [dotProduct] using mul_self_nonneg (x 0 : ℝ)
  exact not_lt_of_ge hge hx

end ExamplesAndSharpness
end PaperLib.Fourier
