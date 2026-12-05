module

public import PaperLib.Analysis.FunctionalSpaces.SobolevInterpolation
public import PaperLib.Analysis.Sobolev.TorusChannel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Anisotropic Gagliardo--Nirenberg Interpolation on Cylinders `ℝ × 𝕋^m`

First-order differential operators, transverse torus averaging, and the anisotropic
Gagliardo--Nirenberg interpolation inequality on the cylinder `ℝ × UnitAddTorus (Fin m)` for every
dimension `m : ℕ` (Huang--Yuan, *Methods Appl. Anal.* 28(3), 2021, Theorem 1.4):
```
‖f‖_{L²(ℝ × 𝕋^m)} ≤ C ∑_{k=0}^{m} ‖∇f‖_{L²(ℝ × 𝕋^m)}^{(k+1)/(k+3)} ‖f‖_{L¹(ℝ × 𝕋^m)}^{2/(k+3)}.
```
The proof decomposes `f(x, y) = f̄(x) + g(x, y)` into its transverse torus average
`f̄(x) = ∫_{y : 𝕋^m} f(x, y)` and zero-mean transverse oscillation `g(x, y) = f(x, y) - f̄(x)`,
bounding `‖f̄‖_{L²(ℝ)}` via the 1D whole-space Gagliardo--Nirenberg inequality (`k = 0` term) and
`‖g‖_{L²(ℝ × 𝕋^m)}` via the sharp `L²` Poincaré--Wirtinger inequality on `𝕋^m` combined with a
transverse smooth cutoff and the `(m + 1)`-dimensional whole-space Gagliardo--Nirenberg inequality
(`k = m` term).

## Main declarations

* `MeasureTheory.cylinderTorusAverage`, `MeasureTheory.cylinderDerivLong`,
  `MeasureTheory.cylinderPartDeriv`, `MeasureTheory.cylinderGradNormSq`: transverse torus mean,
  axial derivative, coordinate torus derivatives, and squared Euclidean gradient norm on
  `ℝ × UnitAddTorus (Fin m)`.
* `MeasureTheory.exists_pos_cylinder_gagliardoNirenberg`: anisotropic Gagliardo--Nirenberg
  interpolation inequality on `ℝ × UnitAddTorus (Fin m)` for all `m : ℕ`.
* `MeasureTheory.cylinder_gagliardoNirenberg_witness`: concrete non-vacuity witness
  `(x, y) ↦ exp(-x²) * (2 + cos(2π y₀))` on `ℝ × UnitAddTorus (Fin 1)` with strictly positive
  `L²` norm and nontrivial transverse oscillation.
-/

noncomputable section

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace MeasureTheory
/-! ### Torus average and first-order differential operators on `ℝ × UnitAddTorus (Fin m)` -/
section CylinderOperators

/-- Transverse torus average `x ↦ ∫_{y : UnitAddTorus (Fin m)} f (x, y)` on `ℝ × 𝕋^m`. -/
@[expose] def cylinderTorusAverage {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) (x : ℝ) : ℝ :=
  ∫ y : UnitAddTorus (Fin m), f (x, y)

theorem cylinderTorusAverage_def {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) :
    cylinderTorusAverage f = fun x ↦ ∫ y : UnitAddTorus (Fin m), f (x, y) := rfl

@[simp, grind =]
theorem cylinderTorusAverage_apply {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) (x : ℝ) :
    cylinderTorusAverage f x = ∫ y : UnitAddTorus (Fin m), f (x, y) := rfl

/-- Longitudinal (`ℝ`-direction) partial derivative `∂_x f` on `ℝ × UnitAddTorus (Fin m)`. -/
@[expose] def cylinderDerivLong {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ)
    (p : ℝ × UnitAddTorus (Fin m)) : ℝ :=
  deriv (fun s : ℝ ↦ f (s, p.2)) p.1

theorem cylinderDerivLong_def {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) :
    cylinderDerivLong f = fun p ↦ deriv (fun s : ℝ ↦ f (s, p.2)) p.1 := rfl

@[simp, grind =]
theorem cylinderDerivLong_apply {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ)
    (p : ℝ × UnitAddTorus (Fin m)) :
    cylinderDerivLong f p = deriv (fun s : ℝ ↦ f (s, p.2)) p.1 := rfl

/-- Transverse `i`-th torus coordinate partial derivative `∂_{y_i} f` on
`ℝ × UnitAddTorus (Fin m)`. -/
@[expose] def cylinderPartDeriv {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) (i : Fin m)
    (p : ℝ × UnitAddTorus (Fin m)) : ℝ :=
  TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f (p.1, y)) i p.2

theorem cylinderPartDeriv_def {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) (i : Fin m) :
    cylinderPartDeriv f i =
      fun p ↦ TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f (p.1, y)) i p.2 := rfl

@[simp, grind =]
theorem cylinderPartDeriv_apply {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) (i : Fin m)
    (p : ℝ × UnitAddTorus (Fin m)) :
    cylinderPartDeriv f i p =
      TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ f (p.1, y)) i p.2 := rfl

/-- Squared Euclidean gradient norm `|∂_x f|² + ∑_i |∂_{y_i} f|²` on `ℝ × UnitAddTorus (Fin m)`. -/
@[expose] def cylinderGradNormSq {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ)
    (p : ℝ × UnitAddTorus (Fin m)) : ℝ :=
  cylinderDerivLong f p ^ 2 + ∑ i : Fin m, cylinderPartDeriv f i p ^ 2

theorem cylinderGradNormSq_def {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ) :
    cylinderGradNormSq f =
      fun p ↦ cylinderDerivLong f p ^ 2 + ∑ i : Fin m, cylinderPartDeriv f i p ^ 2 := rfl

@[simp, grind =]
theorem cylinderGradNormSq_apply {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ)
    (p : ℝ × UnitAddTorus (Fin m)) :
    cylinderGradNormSq f p =
      cylinderDerivLong f p ^ 2 + ∑ i : Fin m, cylinderPartDeriv f i p ^ 2 := rfl

end CylinderOperators
/-! ### Regularity, differentiation under the integral sign, and orthogonal decomposition -/
section CylinderCalculus

private abbrev cylinderLift {m : ℕ} (f : ℝ × UnitAddTorus (Fin m) → ℝ)
    (q : ℝ × (Fin m → ℝ)) : ℝ :=
  f (q.1, fun i ↦ (q.2 i : UnitAddCircle))

private lemma isOpenQuotientMap_cylinderQuot (m : ℕ) :
    IsOpenQuotientMap fun q : ℝ × (Fin m → ℝ) ↦ (q.1, fun i ↦ (q.2 i : UnitAddCircle)) :=
  IsOpenQuotientMap.id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe

private lemma continuous_of_contDiff_cylinderLift {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) : Continuous f :=
  (isOpenQuotientMap_cylinderQuot m).isQuotientMap.continuous_iff.2 hf.continuous

private lemma contDiff_torusSlice {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) (x : ℝ) :
    ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun y ↦ f (x, y)) := by
  have heq : TauCeti.UnitAddTorus.torusLift (fun y ↦ f (x, y)) =
      cylinderLift f ∘ fun w : Fin m → ℝ ↦ (x, w) := funext fun w ↦ by
    rw [TauCeti.UnitAddTorus.torusLift_apply]; rfl
  rw [heq]; exact hf.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_cylinderSlice {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    {q : ℝ × (Fin m → ℝ)} (hf : DifferentiableAt ℝ (cylinderLift f) q) :
    HasDerivAt (fun s : ℝ ↦ f (s, fun i ↦ (q.2 i : UnitAddCircle)))
      (fderiv ℝ (cylinderLift f) q ((1 : ℝ), (0 : Fin m → ℝ))) q.1 := by
  have hline : HasFDerivAt (fun s : ℝ ↦ (s, q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (Fin m → ℝ))) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  exact (hf.hasFDerivAt.comp q.1 hline).hasDerivAt

private lemma cylinderDerivLong_coe_eq_fderiv {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    {q : ℝ × (Fin m → ℝ)} (hf : DifferentiableAt ℝ (cylinderLift f) q) :
    cylinderDerivLong f (q.1, fun i ↦ (q.2 i : UnitAddCircle)) =
      fderiv ℝ (cylinderLift f) q ((1 : ℝ), (0 : Fin m → ℝ)) :=
  (hasDerivAt_cylinderSlice hf).deriv

private lemma cylinderPartDeriv_coe_eq_fderiv {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    {q : ℝ × (Fin m → ℝ)} (hf : DifferentiableAt ℝ (cylinderLift f) q) (i : Fin m) :
    cylinderPartDeriv f i (q.1, fun j ↦ (q.2 j : UnitAddCircle)) =
      fderiv ℝ (cylinderLift f) q ((0 : ℝ), Pi.single i (1 : ℝ)) := by
  have hline : HasFDerivAt (fun w : Fin m → ℝ ↦ (q.1, w))
      ((0 : (Fin m → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ))) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp := hf.hasFDerivAt.comp q.2 hline
  have heq : TauCeti.UnitAddTorus.torusLift (fun y ↦ f (q.1, y)) =
      cylinderLift f ∘ fun w : Fin m → ℝ ↦ (q.1, w) := funext fun w ↦ by
    rw [TauCeti.UnitAddTorus.torusLift_apply]; rfl
  rw [cylinderPartDeriv_apply,
    TauCeti.UnitAddTorus.torusPartDeriv_coe_eq_fderiv (heq ▸ hcomp.differentiableAt),
    heq, hcomp.fderiv]
  simp

private lemma continuous_cylinderDerivLong {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) : Continuous (cylinderDerivLong f) := by
  refine (isOpenQuotientMap_cylinderQuot m).isQuotientMap.continuous_iff.2 ?_
  have heq : (cylinderDerivLong f ∘ fun q : ℝ × (Fin m → ℝ) ↦
      (q.1, fun i ↦ (q.2 i : UnitAddCircle))) =
      fun q ↦ fderiv ℝ (cylinderLift f) q ((1 : ℝ), (0 : Fin m → ℝ)) :=
    funext fun q ↦ cylinderDerivLong_coe_eq_fderiv (hf.differentiable one_ne_zero q)
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_cylinderPartDeriv {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) (i : Fin m) : Continuous (cylinderPartDeriv f i) := by
  refine (isOpenQuotientMap_cylinderQuot m).isQuotientMap.continuous_iff.2 ?_
  have heq : (cylinderPartDeriv f i ∘ fun q : ℝ × (Fin m → ℝ) ↦
      (q.1, fun j ↦ (q.2 j : UnitAddCircle))) =
      fun q ↦ fderiv ℝ (cylinderLift f) q ((0 : ℝ), Pi.single i (1 : ℝ)) :=
    funext fun q ↦ cylinderPartDeriv_coe_eq_fderiv (hf.differentiable one_ne_zero q) i
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_cylinderLong {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) (x : ℝ) (y : UnitAddTorus (Fin m)) :
    HasDerivAt (fun s : ℝ ↦ f (s, y)) (cylinderDerivLong f (x, y)) x := by
  obtain ⟨w, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe y
  rw [cylinderDerivLong_coe_eq_fderiv (hf.differentiable one_ne_zero (x, w))]
  exact hasDerivAt_cylinderSlice (hf.differentiable one_ne_zero (x, w))

private lemma integrable_cylinderDerivLong_sq {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) (hgrad : Integrable (cylinderGradNormSq f)) :
    Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦ cylinderDerivLong f p ^ 2 := by
  refine hgrad.mono' ((continuous_cylinderDerivLong hf).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), cylinderGradNormSq_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma integrable_cylinderPartDeriv_sq {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) (hgrad : Integrable (cylinderGradNormSq f)) (i : Fin m) :
    Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦ cylinderPartDeriv f i p ^ 2 := by
  refine hgrad.mono' ((continuous_cylinderPartDeriv hf i).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), cylinderGradNormSq_apply]
  exact (Finset.single_le_sum (f := fun j : Fin m ↦ cylinderPartDeriv f j p ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma integrable_sum_cylinderPartDeriv_sq {m : ℕ} {f : ℝ × UnitAddTorus (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 (cylinderLift f)) (hgrad : Integrable (cylinderGradNormSq f)) :
    Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦ ∑ i : Fin m, cylinderPartDeriv f i p ^ 2 :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_cylinderPartDeriv_sq hf hgrad i

private lemma integrable_compact_torus {m : ℕ} {h : UnitAddTorus (Fin m) → ℝ}
    (hh : Continuous h) : Integrable h :=
  hh.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_prod_fst_torus {m : ℕ} {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦ g p.1 := by
  have hp := hg.mul_prod
    (integrable_const (1 : ℝ) : Integrable (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℝ)))
  convert hp using 1; ext p; simp

private lemma integral_prod_fst_torus {m : ℕ} {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ p : ℝ × UnitAddTorus (Fin m), g p.1 = ∫ x : ℝ, g x := by
  change ∫ p : ℝ × UnitAddTorus (Fin m), g p.1 ∂(volume.prod volume) = _
  rw [integral_prod _ (integrable_prod_fst_torus hg)]; simp [Measure.real]

private lemma contDiff_and_deriv_cylinderTorusAverage {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf : ContDiff ℝ 1 (cylinderLift f)) :
    ContDiff ℝ 1 (cylinderTorusAverage f) ∧
      ∀ x : ℝ, deriv (cylinderTorusAverage f) x =
        ∫ y : UnitAddTorus (Fin m), cylinderDerivLong f (x, y) := by
  have hf_cont : Continuous f := continuous_of_contDiff_cylinderLift hf
  have hdx_cont : Continuous (cylinderDerivLong f) := continuous_cylinderDerivLong hf
  have hloc (x₀ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBall x₀ 1, ∀ y : UnitAddTorus (Fin m),
      ‖cylinderDerivLong f (x, y)‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
      hdx_cont.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx y ↦ (hB (x, y) ⟨hx, mem_univ y⟩).trans
      (le_max_left _ _)⟩
  have hderiv (x₀ : ℝ) :
      HasDerivAt (cylinderTorusAverage f)
        (∫ y : UnitAddTorus (Fin m), cylinderDerivLong f (x₀, y)) x₀ := by
    obtain ⟨B, -, hB⟩ := hloc x₀
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦
        (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_compact_torus (hf_cont.comp (continuous_const.prodMk continuous_id)))
      (hdx_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y x hx ↦ hB x (ball_subset_closedBall hx) y)
      (integrable_const B)
      (Eventually.of_forall fun y x _ ↦ hasDerivAt_cylinderLong hf x y)).2
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩,
    fun x ↦ (hderiv x).deriv⟩
  rw [show deriv (cylinderTorusAverage f) =
      fun x ↦ ∫ y : UnitAddTorus (Fin m), cylinderDerivLong f (x, y) from
    funext fun x ↦ (hderiv x).deriv]
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨B, -, hB⟩ := hloc x₀
  refine continuousAt_of_dominated (bound := fun _ : UnitAddTorus (Fin m) ↦ B)
    (Eventually.of_forall fun x ↦
      (hdx_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const B)
    (Eventually.of_forall fun y ↦
      (hdx_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
  exact Eventually.of_forall fun y ↦ hB x (ball_subset_closedBall hx) y

private lemma sq_integral_torus_le_integral_sq {m : ℕ} {h : UnitAddTorus (Fin m) → ℝ}
    (hh : Continuous h) :
    (∫ y : UnitAddTorus (Fin m), h y) ^ 2 ≤ ∫ y : UnitAddTorus (Fin m), h y ^ 2 := by
  set μ := ∫ y : UnitAddTorus (Fin m), h y
  have hnonneg : 0 ≤ ∫ y : UnitAddTorus (Fin m), (h y - μ) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun y : UnitAddTorus (Fin m) ↦ (h y - μ) ^ 2) =
      fun y ↦ (h y ^ 2 - 2 * μ * h y) + μ ^ 2 := funext fun y ↦ by ring
  rw [hexp, integral_add (integrable_compact_torus (by fun_prop)) (integrable_const _),
    integral_sub (integrable_compact_torus (by fun_prop))
      (integrable_compact_torus (by fun_prop)),
    integral_const_mul, integral_const] at hnonneg
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  nlinarith

private lemma integrable_and_integral_deriv_cylinderTorusAverage_sq_le {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf : ContDiff ℝ 1 (cylinderLift f))
    (hgrad : Integrable (cylinderGradNormSq f)) :
    Integrable (fun x : ℝ ↦ deriv (cylinderTorusAverage f) x ^ 2) ∧
      ∫ x : ℝ, deriv (cylinderTorusAverage f) x ^ 2 ≤
        ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p := by
  obtain ⟨hfBar_cd, hfBar_deriv⟩ := contDiff_and_deriv_cylinderTorusAverage hf
  have hdx_cont : Continuous (cylinderDerivLong f) := continuous_cylinderDerivLong hf
  have hdx2_int : Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦ cylinderDerivLong f p ^ 2 :=
    integrable_cylinderDerivLong_sq hf hgrad
  have hpt (x : ℝ) : deriv (cylinderTorusAverage f) x ^ 2 ≤
      ∫ y : UnitAddTorus (Fin m), cylinderDerivLong f (x, y) ^ 2 := by
    rw [hfBar_deriv x]
    exact sq_integral_torus_le_integral_sq (hdx_cont.comp (continuous_const.prodMk continuous_id))
  have hint : Integrable fun x : ℝ ↦ deriv (cylinderTorusAverage f) x ^ 2 := by
    refine hdx2_int.integral_prod_left.mono'
      ((hfBar_cd.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x
  refine ⟨hint, (integral_mono hint hdx2_int.integral_prod_left hpt).trans ?_⟩
  rw [← integral_prod _ hdx2_int]
  exact integral_mono hdx2_int hgrad fun p ↦ by
    rw [cylinderGradNormSq_apply]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma integrable_and_integral_abs_cylinderTorusAverage_le {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf1 : Integrable f) :
    Integrable (cylinderTorusAverage f) ∧
      ∫ x : ℝ, |cylinderTorusAverage f x| ≤ ∫ p : ℝ × UnitAddTorus (Fin m), |f p| := by
  refine ⟨hf1.integral_prod_left, ?_⟩
  refine (integral_mono hf1.integral_prod_left.norm hf1.norm.integral_prod_left
    fun _ ↦ abs_integral_le_integral_abs).trans_eq ?_
  rw [← integral_prod _ hf1.norm]; rfl

/-! ### Zero-mean transverse oscillation and `L²` orthogonal decomposition -/

private lemma integral_sub_cylinderTorusAverage_sq_slice {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf : ContDiff ℝ 1 (cylinderLift f)) (x : ℝ) :
    ∫ y : UnitAddTorus (Fin m), (f (x, y) - cylinderTorusAverage f x) ^ 2 ≤
      1 / (2 * π) ^ 2 *
        ∫ y : UnitAddTorus (Fin m), ∑ i : Fin m, cylinderPartDeriv f i (x, y) ^ 2 :=
  TauCeti.UnitAddTorus.integral_sub_integral_sq_le_sum_torusPartDeriv_sq (contDiff_torusSlice hf x)

private lemma integrable_and_integral_fluctuation_sq_le {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf : ContDiff ℝ 1 (cylinderLift f))
    (hgrad : Integrable (cylinderGradNormSq f)) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin m) ↦ (f p - cylinderTorusAverage f p.1) ^ 2) ∧
      ∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2 ≤
        1 / (2 * π) ^ 2 * ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p := by
  have hf_cont : Continuous f := continuous_of_contDiff_cylinderLift hf
  obtain ⟨hfBar_cd, -⟩ := contDiff_and_deriv_cylinderTorusAverage hf
  have hsum_int := integrable_sum_cylinderPartDeriv_sq hf hgrad
  have hg2_cont : Continuous fun p : ℝ × UnitAddTorus (Fin m) ↦
      (f p - cylinderTorusAverage f p.1) ^ 2 := by fun_prop
  have hslice_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ ∫ y : UnitAddTorus (Fin m), (f (x, y) - cylinderTorusAverage f x) ^ 2)
      volume :=
    hg2_cont.aestronglyMeasurable.integral_prod_right'
  have hslice_int : Integrable fun x : ℝ ↦
      ∫ y : UnitAddTorus (Fin m), (f (x, y) - cylinderTorusAverage f x) ^ 2 := by
    refine (hsum_int.integral_prod_left.const_mul (1 / (2 * π) ^ 2)).mono' hslice_meas
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_sub_cylinderTorusAverage_sq_slice hf x
  have hg2_int : Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦
      (f p - cylinderTorusAverage f p.1) ^ 2 := by
    change Integrable (fun p : ℝ × UnitAddTorus (Fin m) ↦
      (f p - cylinderTorusAverage f p.1) ^ 2) (volume.prod volume)
    rw [integrable_prod_iff hg2_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ integrable_compact_torus (by fun_prop),
      hslice_int.congr (Eventually.of_forall fun x ↦
        integral_congr_ae (Eventually.of_forall fun y ↦
          ((Real.norm_eq_abs ((f (x, y) - cylinderTorusAverage f x) ^ 2)).trans
            (abs_of_nonneg (sq_nonneg _))).symm))⟩
  refine ⟨hg2_int, ?_⟩
  change ∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2
    ∂(volume.prod volume) ≤ _
  rw [integral_prod _ hg2_int]
  refine (integral_mono hslice_int (hsum_int.integral_prod_left.const_mul (1 / (2 * π) ^ 2))
    (integral_sub_cylinderTorusAverage_sq_slice hf)).trans ?_
  rw [integral_const_mul, ← integral_prod _ hsum_int]
  gcongr
  exact integral_mono hsum_int hgrad fun p ↦ by
    rw [cylinderGradNormSq_apply]; exact le_add_of_nonneg_left (sq_nonneg _)

private lemma integrable_sq_and_norm_le_average_add_fluctuation {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf : ContDiff ℝ 1 (cylinderLift f))
    (hfBar2 : Integrable fun x : ℝ ↦ cylinderTorusAverage f x ^ 2)
    (hg2 : Integrable fun p : ℝ × UnitAddTorus (Fin m) ↦ (f p - cylinderTorusAverage f p.1) ^ 2) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin m) ↦ f p ^ 2) ∧
      √(∫ p : ℝ × UnitAddTorus (Fin m), f p ^ 2) ≤
        √(∫ x : ℝ, cylinderTorusAverage f x ^ 2) +
          √(∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2) := by
  have hf_cont : Continuous f := continuous_of_contDiff_cylinderLift hf
  have hf2_int : Integrable (fun p : ℝ × UnitAddTorus (Fin m) ↦ f p ^ 2) := by
    refine (((integrable_prod_fst_torus hfBar2).add hg2).const_mul 2).mono'
      (hf_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (f p - 2 * cylinderTorusAverage f p.1)]
  refine ⟨hf2_int, ?_⟩
  have horth : ∫ p : ℝ × UnitAddTorus (Fin m), f p ^ 2 =
      (∫ x : ℝ, cylinderTorusAverage f x ^ 2) +
        ∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2 := by
    change ∫ p : ℝ × UnitAddTorus (Fin m), f p ^ 2 ∂(volume.prod volume) =
      (∫ x : ℝ, cylinderTorusAverage f x ^ 2) +
        ∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2
          ∂(volume.prod volume)
    rw [integral_prod _ hf2_int, integral_prod _ hg2, ← integral_add hfBar2 hg2.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    set μ := cylinderTorusAverage f x
    have hmean : ∫ y : UnitAddTorus (Fin m), (f (x, y) - μ) = 0 := by
      rw [integral_sub (integrable_compact_torus (by fun_prop)) (integrable_const _),
        integral_const]
      simp [μ, Measure.real]
    have hexp : (fun y : UnitAddTorus (Fin m) ↦ f (x, y) ^ 2) =
        fun y ↦ (μ ^ 2 + 2 * μ * (f (x, y) - μ)) + (f (x, y) - μ) ^ 2 := funext fun y ↦ by ring
    rw [hexp, integral_add (integrable_compact_torus (by fun_prop))
        (integrable_compact_torus (by fun_prop)),
      integral_add (integrable_const _) (integrable_compact_torus (by fun_prop)),
      integral_const, integral_const_mul, hmean]
    simp [Measure.real]
  rw [horth]
  have hA : 0 ≤ ∫ x : ℝ, cylinderTorusAverage f x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_pow_two, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith [Real.sqrt_nonneg (∫ x : ℝ, cylinderTorusAverage f x ^ 2),
    Real.sqrt_nonneg (∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2)]

/-! ### 1D Gagliardo--Nirenberg bound for the torus average (`k = 0` mode) -/

private lemma eLpNorm_two_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
    (hv_cont : AEStronglyMeasurable v μ) :
    (eLpNorm v 2 μ).toReal = √(∫ x : α, v x ^ 2 ∂μ) := by
  have h := integral_norm_rpow_eq_toReal_eLpNorm μ (s := 2) two_ne_zero hv_cont
  simp only [Real.norm_eq_abs, NNReal.coe_ofNat, ENNReal.coe_ofNat, Real.rpow_two, sq_abs] at h
  rw [h, Real.sqrt_sq ENNReal.toReal_nonneg]

private lemma eLpNorm_one_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
    (hv_cont : AEStronglyMeasurable v μ) :
    (eLpNorm v 1 μ).toReal = ∫ x : α, |v x| ∂μ := by
  have h := integral_norm_rpow_eq_toReal_eLpNorm μ (s := 1) one_ne_zero hv_cont
  simp only [Real.norm_eq_abs, NNReal.coe_one, Real.rpow_one] at h
  exact h.symm

private lemma integrable_and_sqrt_integral_cylinderTorusAverage_sq_le {m : ℕ}
    {f : ℝ × UnitAddTorus (Fin m) → ℝ} (hf : ContDiff ℝ 1 (cylinderLift f))
    (hf1 : Integrable f) (hgrad : Integrable (cylinderGradNormSq f)) :
    Integrable (fun x : ℝ ↦ cylinderTorusAverage f x ^ 2) ∧
      √(∫ x : ℝ, cylinderTorusAverage f x ^ 2) ≤
        ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) *
          (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^ ((1 : ℝ) / 3) *
          (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / 3) := by
  obtain ⟨hfBar_cd, -⟩ := contDiff_and_deriv_cylinderTorusAverage hf
  obtain ⟨hfBar1, hfBar1_le⟩ := integrable_and_integral_abs_cylinderTorusAverage_le hf1
  obtain ⟨hdfBar2, hdfBar2_le⟩ := integrable_and_integral_deriv_cylinderTorusAverage_sq_le hf hgrad
  have hmem_df : MemLp (fderiv ℝ (cylinderTorusAverage f)) 2 volume := by
    refine (memLp_norm_iff
      ((hfBar_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume))).1 ?_
    refine (memLp_two_iff_integrable_sq
      ((hfBar_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable (μ := volume))).2 ?_
    simpa only [norm_deriv_eq_norm_fderiv.symm, Real.norm_eq_abs, sq_abs] using hdfBar2
  have hsob : MemSobolevW1 (cylinderTorusAverage f) 1 2 volume :=
    ⟨hfBar_cd, memLp_one_iff_integrable.2 hfBar1, hmem_df⟩
  have hgn := eLpNorm_le_gagliardoNirenberg_real hsob zero_lt_one one_le_two
  have hθ : gagliardoNirenbergExponent 1 2 1 2 = (1 : ℝ) / 3 := by
    rw [gagliardoNirenbergExponent_dim_one two_ne_zero (by norm_num)]; norm_num
  dsimp only at hgn
  simp only [NNReal.coe_ofNat, NNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_one, hθ] at hgn
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)] at hgn
  have hfBar2_int : Integrable (fun x : ℝ ↦ cylinderTorusAverage f x ^ 2) := by
    have h2 := (memLp_two_iff_integrable_sq
      (hfBar_cd.continuous.aestronglyMeasurable (μ := volume))).1 hgn.1
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  refine ⟨hfBar2_int, ?_⟩
  have hnt : ENNReal.ofReal (((1 : ℝ) + 2) / 4) ^ ((1 : ℝ) / 3) *
      eLpNorm (cylinderTorusAverage f) 1 volume ^ (1 - (1 : ℝ) / 3) *
      eLpNorm (fderiv ℝ (cylinderTorusAverage f)) 2 volume ^ ((1 : ℝ) / 3) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hsob.memLp.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hsob.memLp_fderiv.eLpNorm_ne_top)
  have htoReal := ENNReal.toReal_mono hnt hgn.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by norm_num), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show ((1 : ℝ) + 2) / 4 = 3 / 4 by norm_num,
    eLpNorm_two_toReal (hfBar_cd.continuous.aestronglyMeasurable (μ := volume)),
    eLpNorm_one_toReal (hfBar_cd.continuous.aestronglyMeasurable (μ := volume)),
    ← eLpNorm_norm (fderiv ℝ (cylinderTorusAverage f))
      ((hfBar_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume)),
    eLpNorm_two_toReal
      ((hfBar_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable (μ := volume))] at htoReal
  simp only [norm_deriv_eq_norm_fderiv.symm, Real.norm_eq_abs, sq_abs] at htoReal
  refine htoReal.trans ?_
  have h1 : (∫ x : ℝ, |cylinderTorusAverage f x|) ^ ((2 : ℝ) / 3) ≤
      (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hfBar1_le (by norm_num)
  have h2 : (√(∫ x : ℝ, deriv (cylinderTorusAverage f) x ^ 2)) ^ ((1 : ℝ) / 3) ≤
      (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hdfBar2_le) (by norm_num)
  calc ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) *
        (∫ x : ℝ, |cylinderTorusAverage f x|) ^ ((2 : ℝ) / 3) *
        (√(∫ x : ℝ, deriv (cylinderTorusAverage f) x ^ 2)) ^ ((1 : ℝ) / 3)
      ≤ ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) *
          (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / 3) *
          (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^ ((1 : ℝ) / 3) := by
        gcongr
    _ = ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) *
          (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^ ((1 : ℝ) / 3) *
          (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / 3) := by ring

/-! ### Unit-cube tiling and `(m + 1)`-dimensional bump Gagliardo--Nirenberg (`k = m` mode) -/

private lemma integral_torus_eq_integral_box :
    ∀ {m : ℕ} (a : Fin m → ℤ) {h : UnitAddTorus (Fin m) → ℝ}, Continuous h →
      (∫ y in Set.univ.pi (fun i : Fin m ↦ Set.Ioc (a i : ℝ) (a i + 1)),
        TauCeti.UnitAddTorus.torusLift h y) = ∫ w : UnitAddTorus (Fin m), h w
  | 0, a, h, _ => by
      have hbox0 : Set.univ.pi (fun i : Fin 0 ↦ Set.Ioc (a i : ℝ) (a i + 1)) = Set.univ := by
        ext y; simp
      rw [hbox0, setIntegral_univ]
      have h1 : ∀ y : Fin 0 → ℝ, TauCeti.UnitAddTorus.torusLift h y =
          h (fun i : Fin 0 ↦ Fin.elim0 i) := fun y ↦ by
        rw [TauCeti.UnitAddTorus.torusLift_apply]
        congr 1; ext i; exact Fin.elim0 i
      have h2 : ∀ w : UnitAddTorus (Fin 0), h w = h (fun i : Fin 0 ↦ Fin.elim0 i) := fun w ↦ by
        congr 1; ext i; exact Fin.elim0 i
      simp_rw [h1, h2]
      have hvol0 : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 :=
        (Measure.pi_univ _).trans (by simp)
      simp [Measure.real, hvol0]
  | m + 1, a, h, hh => by
      let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmpR : MeasurePreserving eR volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      let box' : Set (Fin m → ℝ) :=
        Set.univ.pi fun j : Fin m ↦ Set.Ioc (a j.succ : ℝ) (a j.succ + 1)
      have hpre : eR ⁻¹' (Set.Ioc (a 0 : ℝ) (a 0 + 1) ×ˢ box') =
          Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i : ℝ) (a i + 1) := by
        ext y; simp only [mem_preimage, mem_prod, mem_univ_pi, eR, box',
          MeasurableEquiv.piFinSuccAbove_apply]
        exact ⟨fun h i ↦ Fin.cases h.1 (fun j ↦ h.2 j) i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
      have hrew : (∫ y in eR ⁻¹' (Set.Ioc (a 0 : ℝ) (a 0 + 1) ×ˢ box'),
          TauCeti.UnitAddTorus.torusLift h y) =
          ∫ y in eR ⁻¹' (Set.Ioc (a 0 : ℝ) (a 0 + 1) ×ˢ box'),
            (TauCeti.UnitAddTorus.torusLift h ∘ eR.symm) (eR y) := by
        refine setIntegral_congr_fun (eR.measurableSet_preimage.2
          (measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc))) fun y _ ↦ ?_
        simp
      rw [← hpre, hrew, hmpR.setIntegral_preimage_emb eR.measurableEmbedding]
      have heR_symm : ∀ q : ℝ × (Fin m → ℝ), eR.symm q = Fin.cons q.1 q.2 := fun q ↦ by
        simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hcont_lift : Continuous (TauCeti.UnitAddTorus.torusLift h) := by
        have heq : TauCeti.UnitAddTorus.torusLift h =
            h ∘ fun y : Fin (m + 1) → ℝ ↦ fun i ↦ (y i : UnitAddCircle) :=
          funext fun y ↦ TauCeti.UnitAddTorus.torusLift_apply h y
        rw [heq]
        exact hh.comp
          (continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i))
      have heR_symm_cont : Continuous eR.symm := by
        rw [funext heR_symm]
        exact continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i
      have hint_prod : IntegrableOn (TauCeti.UnitAddTorus.torusLift h ∘ eR.symm)
          (Set.Ioc (a 0 : ℝ) (a 0 + 1) ×ˢ box') (volume.prod volume) :=
        (hcont_lift.comp heR_symm_cont).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
          |>.mono_set (prod_mono Ioc_subset_Icc_self (pi_mono fun _ _ ↦ Ioc_subset_Icc_self))
      change ∫ y in Set.Ioc (a 0 : ℝ) (a 0 + 1) ×ˢ box',
        (TauCeti.UnitAddTorus.torusLift h ∘ eR.symm) y ∂(volume.prod volume) = _
      rw [setIntegral_prod (TauCeti.UnitAddTorus.torusLift h ∘ eR.symm) hint_prod]
      have hslice (s : ℝ) :
          (∫ w in box', (TauCeti.UnitAddTorus.torusLift h ∘ eR.symm) (s, w)) =
            ∫ z : UnitAddTorus (Fin m), h (Fin.cons (s : UnitAddCircle) z) := by
        have heq : (fun w : Fin m → ℝ ↦ (TauCeti.UnitAddTorus.torusLift h ∘ eR.symm) (s, w)) =
            TauCeti.UnitAddTorus.torusLift (fun z : UnitAddTorus (Fin m) ↦
              h (Fin.cons (s : UnitAddCircle) z)) := funext fun w ↦ by
          dsimp only [Function.comp_apply]
          rw [heR_symm, TauCeti.UnitAddTorus.torusLift_apply, TauCeti.UnitAddTorus.torusLift_apply]
          congr 1; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        rw [heq]
        exact integral_torus_eq_integral_box (fun j ↦ a j.succ)
          (hh.comp (continuous_pi fun i ↦ Fin.cases continuous_const
            (fun j ↦ continuous_apply j) i))
      simp_rw [hslice]
      rw [← intervalIntegral.integral_of_le (by linarith : (a 0 : ℝ) ≤ (a 0 : ℝ) + 1),
        UnitAddCircle.intervalIntegral_preimage (a 0)
          (fun t : UnitAddCircle ↦ ∫ z : UnitAddTorus (Fin m), h (Fin.cons t z))]
      let eT := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) 0
      have hmpT := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) 0
      rw [← hmpT.symm.integral_comp']
      have heT_symm : ∀ p : UnitAddCircle × UnitAddTorus (Fin m),
          eT.symm p = Fin.cons (α := fun _ ↦ UnitAddCircle) p.1 p.2 := fun p ↦ by
        simp [eT, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hcont_prod : Continuous fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
          h (Fin.cons p.1 p.2) :=
        hh.comp (continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      rw [← integral_prod (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦ h (Fin.cons p.1 p.2))
        (hcont_prod.integrable_of_hasCompactSupport (.of_compactSpace _))]
      dsimp only [eT] at heT_symm
      simp_rw [heT_symm]; rfl

private lemma cylinderLift_pair_eq_torusLift {m : ℕ} (H : ℝ × UnitAddTorus (Fin m) → ℝ)
    (x : ℝ) (w : Fin m → ℝ) :
    cylinderLift H (x, w) = TauCeti.UnitAddTorus.torusLift (fun z ↦ H (x, z)) w := by
  rw [TauCeti.UnitAddTorus.torusLift_apply]

private lemma integrableOn_cylinder_box {m : ℕ} (a : Fin m → ℤ)
    {H : ℝ × UnitAddTorus (Fin m) → ℝ} (hH_cont : Continuous H) (hH_int : Integrable H) :
    IntegrableOn (cylinderLift H)
      ((Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun i : Fin m ↦ Set.Ioc (a i : ℝ) (a i + 1)))
      (volume.prod volume) := by
  let box : Set (Fin m → ℝ) := Set.univ.pi fun i : Fin m ↦ Set.Ioc (a i : ℝ) (a i + 1)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable (H ∘ fun q : ℝ × (Fin m → ℝ) ↦ (q.1, fun i ↦ (q.2 i : UnitAddCircle)))
    (volume.prod (volume.restrict box))
  rw [integrable_prod_iff
    (hH_cont.comp (isOpenQuotientMap_cylinderQuot m).continuous).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · exact (hH_cont.comp (continuous_const.prodMk
      (continuous_pi fun i ↦
        QuotientAddGroup.continuous_mk.comp (continuous_apply i)))).continuousOn
      |>.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      |>.mono_set (pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
  · have hnorm_eq : (fun x : ℝ ↦ ∫ w in box, ‖cylinderLift H (x, w)‖) =
        fun x ↦ ∫ y : UnitAddTorus (Fin m), |H (x, y)| := funext fun x ↦ by
      have hpt : (fun w : Fin m → ℝ ↦ ‖cylinderLift H (x, w)‖) =
          TauCeti.UnitAddTorus.torusLift (fun z : UnitAddTorus (Fin m) ↦ |H (x, z)|) :=
        funext fun w ↦ by
          rw [Real.norm_eq_abs, TauCeti.UnitAddTorus.torusLift_apply]
      rw [hpt]
      exact integral_torus_eq_integral_box a
        (hH_cont.abs.comp (continuous_const.prodMk continuous_id))
    exact hnorm_eq ▸ hH_int.norm.integral_prod_left

private lemma integral_cylinder_eq_integral_box {m : ℕ} (a : Fin m → ℤ)
    {H : ℝ × UnitAddTorus (Fin m) → ℝ} (hH_cont : Continuous H) (hH_int : Integrable H) :
    (∫ q in (Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun i : Fin m ↦ Set.Ioc (a i : ℝ) (a i + 1)),
      cylinderLift H q) = ∫ p : ℝ × UnitAddTorus (Fin m), H p := by
  let box : Set (Fin m → ℝ) := Set.univ.pi fun i : Fin m ↦ Set.Ioc (a i : ℝ) (a i + 1)
  have hint_prod := integrableOn_cylinder_box a hH_cont hH_int
  change ∫ q in (Set.univ : Set ℝ) ×ˢ box, cylinderLift H q ∂(volume.prod volume) =
    ∫ p : ℝ × UnitAddTorus (Fin m), H p ∂(volume.prod volume)
  rw [setIntegral_prod _ hint_prod, setIntegral_univ, integral_prod _ hH_int]
  change ∫ x : ℝ, ∫ w in box, cylinderLift H (x, w) =
    ∫ x : ℝ, ∫ y : UnitAddTorus (Fin m), H (x, y)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [cylinderLift_pair_eq_torusLift H x]
  exact integral_torus_eq_integral_box a (hH_cont.comp (continuous_const.prodMk continuous_id))

private def cylinderEmbedEquiv (m : ℕ) :
    (ℝ × (Fin m → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))

private lemma cylinderEmbedEquiv_apply (m : ℕ) (q : ℝ × (Fin m → ℝ)) :
    cylinderEmbedEquiv m q = WithLp.toLp 2 (Fin.cons q.1 q.2) := by
  ext i; simp [cylinderEmbedEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma measurePreserving_cylinderEmbedEquiv (m : ℕ) :
    MeasurePreserving (cylinderEmbedEquiv m) (volume.prod volume)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :=
  (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm

private lemma integral_box_le_integral_euclidean {m : ℕ}
    {U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hU_nonneg : ∀ z, 0 ≤ U z)
    (hU_int : Integrable U volume) :
    (∫ q in (Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1),
      U (WithLp.toLp 2 (Fin.cons q.1 q.2))) ≤
      ∫ z : EuclideanSpace ℝ (Fin (m + 1)), U z := by
  have hmp := measurePreserving_cylinderEmbedEquiv m
  have hint_comp : Integrable (U ∘ cylinderEmbedEquiv m) (volume.prod volume) :=
    (hmp.integrable_comp_emb (cylinderEmbedEquiv m).measurableEmbedding).2 hU_int
  simp_rw [← cylinderEmbedEquiv_apply]
  change ∫ q in (Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1),
    (U ∘ cylinderEmbedEquiv m) q ∂(volume.prod volume) ≤ _
  calc ∫ q in (Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1),
        (U ∘ cylinderEmbedEquiv m) q ∂(volume.prod volume)
      ≤ ∫ q : ℝ × (Fin m → ℝ), (U ∘ cylinderEmbedEquiv m) q ∂(volume.prod volume) :=
        setIntegral_le_integral hint_comp
          (Eventually.of_forall fun q ↦ hU_nonneg (cylinderEmbedEquiv m q))
    _ = ∫ z : EuclideanSpace ℝ (Fin (m + 1)), U z := hmp.integral_comp' U

private lemma integrableOn_biUnion_finset_of_forall {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (s : Finset ι) {t : ι → Set α}
    (ht : ∀ i ∈ s, IntegrableOn g (t i) μ) :
    IntegrableOn g (⋃ i ∈ s, t i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' _ ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact (ht a (Finset.mem_insert_self a s')).union
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))

private lemma integral_biUnion_finset_le_of_nonneg {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) (s : Finset ι) {t : ι → Set α}
    (ht : ∀ i ∈ s, IntegrableOn g (t i) μ) :
    (∫ x in ⋃ i ∈ s, t i, g x ∂μ) ≤ ∑ i ∈ s, ∫ x in t i, g x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
      have h1 : Integrable g (μ.restrict (t a)) := ht a (Finset.mem_insert_self a s')
      have h2 : Integrable g (μ.restrict (⋃ i ∈ s', t i)) :=
        integrableOn_biUnion_finset_of_forall s' fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have hunion : (∫ x in t a ∪ ⋃ i ∈ s', t i, g x ∂μ) ≤
          (∫ x in t a, g x ∂μ) + ∫ x in ⋃ i ∈ s', t i, g x ∂μ :=
        (integral_mono_measure (Measure.restrict_union_le (μ := μ) (t a) (⋃ i ∈ s', t i))
          (Eventually.of_forall hg) (h1.add_measure h2)).trans_eq (integral_add_measure h1 h2)
      have hrec := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      linarith

private lemma integral_euclidean_slab_le {m : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {H : ℝ × UnitAddTorus (Fin m) → ℝ} (hH_nonneg : ∀ p, 0 ≤ H p)
    (hH_cont : Continuous H) (hH_int : Integrable H) :
    let N : ℤ := ⌈R⌉ + 1
    Integrable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Set.indicator {z | ∀ i : Fin m, |z i.succ| ≤ R}
        (fun z ↦ H (z 0, fun i ↦ (z i.succ : UnitAddCircle))) z) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
        Set.indicator {z | ∀ i : Fin m, |z i.succ| ≤ R}
          (fun z ↦ H (z 0, fun i ↦ (z i.succ : UnitAddCircle))) z ≤
        ((2 * (N : ℝ) + 1) ^ m) * ∫ p : ℝ × UnitAddTorus (Fin m), H p := by
  intro N
  have hmp := measurePreserving_cylinderEmbedEquiv m
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | ∀ i : Fin m, |z i.succ| ≤ R}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin m, {z : EuclideanSpace ℝ (Fin (m + 1)) | |z i.succ| ≤ R} := by
      ext z; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ isClosed_le (continuous_abs.comp
      ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _))) continuous_const |>.measurableSet
  let boxes : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-N) N
  let boxSet (a : Fin m → ℤ) : Set (ℝ × (Fin m → ℝ)) :=
    (Set.univ : Set ℝ) ×ˢ Set.univ.pi fun i : Fin m ↦ Set.Ioc (a i : ℝ) (a i + 1)
  have hcov : (cylinderEmbedEquiv m) ⁻¹' S ⊆ ⋃ a ∈ boxes, boxSet a := by
    intro q hq
    rw [mem_preimage, cylinderEmbedEquiv_apply] at hq
    simp only [S, mem_ofPred_eq, Fin.cons_succ] at hq
    refine mem_iUnion₂.2 ⟨fun i ↦ ⌈q.2 i⌉ - 1, ?_, ?_⟩
    · simp only [boxes, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h1 : -R ≤ q.2 i := (abs_le.1 (hq i)).1
      have h2 : q.2 i ≤ R := (abs_le.1 (hq i)).2
      have hc1 : -⌈R⌉ ≤ ⌈q.2 i⌉ := by
        have hfl : ⌊R⌋ ≤ ⌈R⌉ := Int.floor_le_ceil R
        have hneg : ⌈-R⌉ ≤ ⌈q.2 i⌉ := Int.ceil_mono h1
        rw [Int.ceil_neg] at hneg
        omega
      have hc2 : ⌈q.2 i⌉ ≤ ⌈R⌉ := Int.ceil_mono h2
      dsimp [N]; omega
    · simp only [boxSet, mem_prod, mem_univ, true_and, mem_univ_pi, mem_Ioc]
      intro i
      have hlt : (⌈q.2 i⌉ : ℝ) - 1 < q.2 i := by linarith [Int.ceil_lt_add_one (q.2 i)]
      have hle : q.2 i ≤ (⌈q.2 i⌉ : ℝ) := Int.le_ceil (q.2 i)
      push_cast; exact ⟨hlt, by linarith⟩
  have hbox_int (a : Fin m → ℤ) :
      IntegrableOn (cylinderLift H) (boxSet a) (volume.prod volume) :=
    integrableOn_cylinder_box a hH_cont hH_int
  have hunion_int : IntegrableOn (cylinderLift H) (⋃ a ∈ boxes, boxSet a) (volume.prod volume) :=
    integrableOn_biUnion_finset_of_forall boxes fun a _ ↦ hbox_int a
  have hpre_int :
      IntegrableOn (cylinderLift H) ((cylinderEmbedEquiv m) ⁻¹' S) (volume.prod volume) :=
    hunion_int.mono_set hcov
  have hcomp_eq : (S.indicator fun z ↦ H (z 0, fun i ↦ (z i.succ : UnitAddCircle))) ∘
      cylinderEmbedEquiv m = ((cylinderEmbedEquiv m) ⁻¹' S).indicator (cylinderLift H) := by
    ext q
    simp only [Function.comp_apply]
    by_cases hq : cylinderEmbedEquiv m q ∈ S
    · have hq' : q ∈ (cylinderEmbedEquiv m) ⁻¹' S := hq
      rw [indicator_of_mem hq, indicator_of_mem hq', cylinderEmbedEquiv_apply]
      rfl
    · have hq' : q ∉ (cylinderEmbedEquiv m) ⁻¹' S := hq
      rw [indicator_of_notMem hq, indicator_of_notMem hq']
  have hcomp_pt (q : ℝ × (Fin m → ℝ)) :
      S.indicator (fun z ↦ H (z 0, fun i ↦ (z i.succ : UnitAddCircle))) (cylinderEmbedEquiv m q) =
        ((cylinderEmbedEquiv m) ⁻¹' S).indicator (cylinderLift H) q := congrFun hcomp_eq q
  have hind_int : Integrable (S.indicator fun z ↦ H (z 0, fun i ↦ (z i.succ : UnitAddCircle)))
      volume := by
    rw [← hmp.integrable_comp_emb (cylinderEmbedEquiv m).measurableEmbedding, hcomp_eq]
    exact hpre_int.integrable_indicator ((cylinderEmbedEquiv m).measurableSet_preimage.2 hS_meas)
  refine ⟨hind_int, ?_⟩
  rw [← hmp.integral_comp']
  have hcomp_int :
      (∫ q : ℝ × (Fin m → ℝ),
        (S.indicator fun z ↦ H (z 0, fun i ↦ (z i.succ : UnitAddCircle))) (cylinderEmbedEquiv m q)
          ∂(volume.prod volume)) =
      ∫ q : ℝ × (Fin m → ℝ),
        ((cylinderEmbedEquiv m) ⁻¹' S).indicator (cylinderLift H) q ∂(volume.prod volume) :=
    integral_congr_ae (Eventually.of_forall hcomp_pt)
  rw [hcomp_int, integral_indicator ((cylinderEmbedEquiv m).measurableSet_preimage.2 hS_meas)]
  calc (∫ q in (cylinderEmbedEquiv m) ⁻¹' S, cylinderLift H q ∂(volume.prod volume))
      ≤ ∫ q in ⋃ a ∈ boxes, boxSet a, cylinderLift H q ∂(volume.prod volume) :=
        setIntegral_mono_set hunion_int (.of_forall fun _ ↦ hH_nonneg _) hcov.eventuallySubset
    _ ≤ ∑ a ∈ boxes, ∫ q in boxSet a, cylinderLift H q ∂(volume.prod volume) :=
        integral_biUnion_finset_le_of_nonneg (fun q ↦ hH_nonneg _) boxes fun a _ ↦ hbox_int a
    _ = ∑ _a ∈ boxes, ∫ p : ℝ × UnitAddTorus (Fin m), H p :=
        Finset.sum_congr rfl fun a _ ↦ integral_cylinder_eq_integral_box a hH_cont hH_int
    _ = ((2 * (N : ℝ) + 1) ^ m) * ∫ p : ℝ × UnitAddTorus (Fin m), H p := by
        rw [Finset.sum_const, nsmul_eq_mul]; congr 1
        simp only [boxes, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Int.card_Icc, Nat.cast_pow]
        congr 1
        have hN : 0 ≤ N := by dsimp [N]; linarith [Int.ceil_nonneg hR]
        have htoNat : ((N + 1 - -N).toNat : ℝ) = (N + 1 - -N : ℤ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [htoNat]; push_cast; ring

private lemma opNorm_sq_le_sum_basis_sq {k : ℕ} (L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ ∑ j : Fin k, (L (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) ^ 2 := by
  let e (j : Fin k) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, (L (e j)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sq_sqrt hsum_nonneg, sq_le_sq,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv_eq : v = ∑ j : Fin k, v j • e j := by
    ext l; simp [e, Pi.single_apply, Finset.sum_apply]
  have hlin : L v = ∑ j : Fin k, v j * L (e j) := by
    conv_lhs => rw [hv_eq]
    rw [map_sum]; simp [smul_eq_mul]
  rw [hlin, Real.norm_eq_abs]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j : Fin k ↦ |v j|) (fun j : Fin k ↦ |L (e j)|)
  have hsum_abs : |∑ j : Fin k, v j * L (e j)| ≤ ∑ j : Fin k, |v j| * |L (e j)| := by
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j : Fin k ↦ v j * L (e j)) Finset.univ
  have hv_norm : √(∑ j : Fin k, |v j| ^ 2) = ‖v‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
  rw [hv_norm, mul_comm] at hcs
  simpa only [sq_abs] using hsum_abs.trans hcs

private lemma exists_pos_fluctuation_gagliardoNirenberg (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ × UnitAddTorus (Fin m) → ℝ},
        ContDiff ℝ 1 (cylinderLift f) →
        Integrable f →
        Integrable (cylinderGradNormSq f) →
        √(∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2) ≤
          C * (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^
            (((m : ℝ) + 1) / ((m : ℝ) + 3)) *
          (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / ((m : ℝ) + 3)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E' := EuclideanSpace ℝ (Fin m)
  have hdim : Module.finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨K, hK, hgn⟩ := exists_pos_eLpNorm_le_gagliardoNirenberg_two
    (volume : Measure E) (F' := ℝ) (by omega) (p := 2) (q := 1) zero_lt_one one_le_two
    (fun h2 ↦ (two_lt_sobolevCriticalExponent (by omega)).le)
  let R₁ : ℝ := √(m : ℝ) + 1
  let R₂ : ℝ := √(m : ℝ) + 2
  have hR₁ : 0 < R₁ := by positivity
  have hR₁₂ : R₁ < R₂ := by dsimp [R₁, R₂]; linarith
  have hR₂ : 0 ≤ R₂ := by positivity
  let φ : ContDiffBump (0 : E') := ⟨R₁, R₂, hR₁, hR₁₂⟩
  obtain ⟨B₀, hB₀⟩ := (((φ.contDiff (n := 2)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support (φ.hasCompactSupport.fderiv (𝕜 := ℝ)))
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB (y : E') : ‖fderiv ℝ (φ : E' → ℝ) y‖ ≤ B := (hB₀ y).trans (le_max_left _ _)
  let ofLpE : E →L[ℝ] (Fin (m + 1) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearMap
  let proj : E →L[ℝ] E' :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun i : Fin m ↦ ContinuousLinearMap.proj (R := ℝ) i.succ).comp ofLpE)
  let χ : E → ℝ := fun z ↦ φ (proj z)
  have hχ_cd : ContDiff ℝ 1 χ := (φ.contDiff (n := 1)).comp proj.contDiff
  have hχ_one : ∀ z : E, (∀ i : Fin m, z i.succ ∈ Set.Ioc (0 : ℝ) 1) → χ z = 1 := fun z hz ↦ by
    refine φ.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖proj z‖ ^ 2 ≤ R₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle : ∑ i : Fin m, ‖proj z i‖ ^ 2 ≤ (m : ℝ) := by
        calc ∑ i : Fin m, ‖proj z i‖ ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi0 : 0 ≤ z i.succ := (hz i).1.le
              have hi1 : z i.succ ≤ 1 := (hz i).2
              have hcomp : ‖proj z i‖ = |z i.succ| := rfl
              rw [hcomp, abs_of_nonneg hi0]; nlinarith
          _ = (m : ℝ) := by simp
      have hmsq : (m : ℝ) = √(m : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg m)).symm
      have hrt : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
      have hr1 : R₁ ^ 2 = √(m : ℝ) ^ 2 + 2 * √(m : ℝ) + 1 := by dsimp [R₁]; ring
      linarith
    nlinarith [norm_nonneg (proj z), hR₁]
  have hχ_supp : ∀ z : E, (¬ ∀ i : Fin m, |z i.succ| ≤ R₂) → χ z = 0 := fun z hnot ↦ by
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine φ.zero_of_le_dist ?_
    rw [dist_zero_right]
    exact hi.le.trans (PiLp.norm_apply_le (proj z) i)
  have hdχ_supp : ∀ z : E, (¬ ∀ i : Fin m, |z i.succ| ≤ R₂) → fderiv ℝ χ z = 0 := fun z hnot ↦ by
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hopen : IsOpen {w : E | R₂ < |w i.succ|} :=
      isOpen_lt continuous_const (continuous_abs.comp
        ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)))
    have hev : χ =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hi] with w hw
      exact hχ_supp w fun hall ↦ not_le_of_gt hw (hall i)
    rw [hev.fderiv_eq, fderiv_zero]; simp
  have hdχ_bound : ∀ z : E, ‖fderiv ℝ χ z‖ ≤ B := fun z ↦ by
    have hcomp : fderiv ℝ χ z = (fderiv ℝ (φ : E' → ℝ) (proj z)).comp proj :=
      (((φ.contDiff (n := 1)).differentiable one_ne_zero (proj z)).hasFDerivAt.comp z
        proj.hasFDerivAt).fderiv
    rw [hcomp]
    refine ((fderiv ℝ (φ : E' → ℝ) (proj z)).opNorm_comp_le proj).trans ?_
    have hproj_norm : ‖proj‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      have hsq : ‖proj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [norm_nonneg (proj v), norm_nonneg v]
    calc ‖fderiv ℝ (φ : E' → ℝ) (proj z)‖ * ‖proj‖ ≤ B * 1 :=
          mul_le_mul (hB _) hproj_norm (norm_nonneg _) hB0
      _ = B := mul_one _
  let N : ℤ := ⌈R₂⌉ + 1
  let M : ℝ := (2 * (N : ℝ) + 1) ^ m
  have hM_pos : 0 < M := pow_pos (by positivity) m
  let A : ℝ := √(2 * M * (B ^ 2 / (2 * π) ^ 2 + 4 + 2))
  have hA_pos : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hθ_eq : gagliardoNirenbergExponent (Module.finrank ℝ E) 2 1 2 =
      ((m : ℝ) + 1) / ((m : ℝ) + 3) := by
    rw [hdim, gagliardoNirenbergExponent_of_ne two_ne_zero two_ne_zero (by push_cast; linarith)]
    push_cast; ring
  have h1θ_eq : 1 - gagliardoNirenbergExponent (Module.finrank ℝ E) 2 1 2 =
      (2 : ℝ) / ((m : ℝ) + 3) := by
    rw [hθ_eq]; field_simp; ring
  let C : ℝ := K * (2 * M) ^ ((2 : ℝ) / ((m : ℝ) + 3)) * A ^ (((m : ℝ) + 1) / ((m : ℝ) + 3))
  refine ⟨C, mul_pos (mul_pos hK (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos hA_pos _), fun {f} hf hf1 hgrad ↦ ?_⟩
  have hf_cont : Continuous f := continuous_of_contDiff_cylinderLift hf
  obtain ⟨hfBar_cd, hfBar_deriv⟩ := contDiff_and_deriv_cylinderTorusAverage hf
  obtain ⟨hfBar1, hfBar1_le⟩ := integrable_and_integral_abs_cylinderTorusAverage_le hf1
  obtain ⟨hdfBar2, hdfBar2_le⟩ := integrable_and_integral_deriv_cylinderTorusAverage_sq_le hf hgrad
  obtain ⟨hg2_int, hg2_le⟩ := integrable_and_integral_fluctuation_sq_le hf hgrad
  let g : ℝ × UnitAddTorus (Fin m) → ℝ := fun p ↦ f p - cylinderTorusAverage f p.1
  have hg_cont : Continuous g := by fun_prop
  have hg1 : Integrable g := hf1.sub (integrable_prod_fst_torus (m := m) hfBar1)
  have hg1_le : ∫ p : ℝ × UnitAddTorus (Fin m), |g p| ≤
      2 * ∫ p : ℝ × UnitAddTorus (Fin m), |f p| := by
    have hfBar1_prod := integrable_prod_fst_torus (m := m) hfBar1.norm
    calc ∫ p : ℝ × UnitAddTorus (Fin m), |g p|
        ≤ ∫ p : ℝ × UnitAddTorus (Fin m), (|f p| + |cylinderTorusAverage f p.1|) :=
          integral_mono hg1.norm (hf1.norm.add hfBar1_prod) fun p ↦ abs_sub _ _
      _ = (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) +
            ∫ p : ℝ × UnitAddTorus (Fin m), |cylinderTorusAverage f p.1| :=
          integral_add hf1.norm hfBar1_prod
      _ ≤ 2 * ∫ p : ℝ × UnitAddTorus (Fin m), |f p| := by
          simp_rw [← Real.norm_eq_abs]
          rw [integral_prod_fst_torus (m := m) hfBar1.norm]
          simp only [Real.norm_eq_abs] at *; linarith
  let gLift : E → ℝ := fun z ↦ g (z 0, fun i ↦ (z i.succ : UnitAddCircle))
  have hcoord_cd : ContDiff ℝ 1 fun z : E ↦ (z 0, fun i : Fin m ↦ z i.succ) :=
    ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0).comp ofLpE.contDiff).prodMk
      (contDiff_pi.2 fun i ↦
        (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) i.succ).comp ofLpE.contDiff)
  have hgLift_cd : ContDiff ℝ 1 gLift := (hf.sub (hfBar_cd.comp contDiff_fst)).comp hcoord_cd
  let u : E → ℝ := fun z ↦ χ z * gLift z
  have hu_cd : ContDiff ℝ 1 u := hχ_cd.mul hgLift_cd
  let S : Set E := {z | ∀ i : Fin m, |z i.succ| ≤ R₂}
  have hu1_bound : ∀ z : E, |u z| ≤
      S.indicator (fun z ↦ |g (z 0, fun i ↦ (z i.succ : UnitAddCircle))|) z := fun z ↦ by
    by_cases hz : ∀ i : Fin m, |z i.succ| ≤ R₂
    · have hzS : z ∈ S := hz
      rw [indicator_of_mem hzS]
      dsimp [u, χ, gLift]
      rw [abs_mul, abs_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) φ.le_one
    · have hzS : z ∉ S := hz
      rw [indicator_of_notMem hzS]
      simp [u, hχ_supp z hz]
  obtain ⟨hslab_g1_int, hslab_g1_le⟩ := integral_euclidean_slab_le R₂ hR₂
    (fun _ ↦ abs_nonneg _) hg_cont.abs hg1.norm
  have hu1 : Integrable u volume :=
    hslab_g1_int.mono' (hu_cd.continuous.aestronglyMeasurable (μ := volume))
      (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hu1_bound z)
  have hu1_le : (eLpNorm u 1 volume).toReal ≤ 2 * M * ∫ p : ℝ × UnitAddTorus (Fin m), |f p| := by
    rw [eLpNorm_one_toReal (hu_cd.continuous.aestronglyMeasurable (μ := volume))]
    calc ∫ z : E, |u z|
        ≤ ∫ z : E, S.indicator (fun z ↦ |g (z 0, fun i ↦ (z i.succ : UnitAddCircle))|) z :=
          integral_mono hu1.norm hslab_g1_int hu1_bound
      _ ≤ M * ∫ p : ℝ × UnitAddTorus (Fin m), |g p| := hslab_g1_le
      _ ≤ M * (2 * ∫ p : ℝ × UnitAddTorus (Fin m), |f p|) :=
          mul_le_mul_of_nonneg_left hg1_le hM_pos.le
      _ = 2 * M * ∫ p : ℝ × UnitAddTorus (Fin m), |f p| := by ring
  let RhsGrad : ℝ × UnitAddTorus (Fin m) → ℝ := fun p ↦
    B ^ 2 * g p ^ 2 + 4 * deriv (cylinderTorusAverage f) p.1 ^ 2 +
      2 * cylinderDerivLong f p ^ 2 + 2 * ∑ i : Fin m, cylinderPartDeriv f i p ^ 2
  have hRhsGrad_nonneg : ∀ p, 0 ≤ RhsGrad p := fun p ↦ by dsimp [RhsGrad]; positivity
  have hRhsGrad_cont : Continuous RhsGrad := by
    have hc1 : Continuous (deriv (cylinderTorusAverage f)) := hfBar_cd.continuous_deriv le_rfl
    have hc2 : Continuous (cylinderDerivLong f) := continuous_cylinderDerivLong hf
    have hc3 : Continuous fun p : ℝ × UnitAddTorus (Fin m) ↦
        ∑ i : Fin m, cylinderPartDeriv f i p ^ 2 :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_cylinderPartDeriv hf i).pow 2
    exact (((continuous_const.mul (hg_cont.pow 2)).add
      (continuous_const.mul ((hc1.comp continuous_fst).pow 2))).add
      (continuous_const.mul (hc2.pow 2))).add (continuous_const.mul hc3)
  have hRhsGrad_int : Integrable RhsGrad :=
    (((hg2_int.const_mul (B ^ 2)).add
      ((integrable_prod_fst_torus (m := m) hdfBar2).const_mul 4)).add
      ((integrable_cylinderDerivLong_sq hf hgrad).const_mul 2)).add
      ((integrable_sum_cylinderPartDeriv_sq hf hgrad).const_mul 2)
  have hRhsGrad_le : ∫ p : ℝ × UnitAddTorus (Fin m), RhsGrad p ≤
      (B ^ 2 / (2 * π) ^ 2 + 4 + 2) * ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p := by
    have hdfBar2_prod := integrable_prod_fst_torus (m := m) hdfBar2
    have h1 := integral_add
      ((hg2_int.const_mul (B ^ 2)).add (hdfBar2_prod.const_mul 4))
      (((integrable_cylinderDerivLong_sq hf hgrad).const_mul 2).add
        ((integrable_sum_cylinderPartDeriv_sq hf hgrad).const_mul 2))
    have h2 := integral_add (hg2_int.const_mul (B ^ 2)) (hdfBar2_prod.const_mul 4)
    have h3 := integral_add ((integrable_cylinderDerivLong_sq hf hgrad).const_mul 2)
      ((integrable_sum_cylinderPartDeriv_sq hf hgrad).const_mul 2)
    have h5 : (∫ p : ℝ × UnitAddTorus (Fin m), cylinderDerivLong f p ^ 2) +
        (∫ p : ℝ × UnitAddTorus (Fin m), ∑ i : Fin m, cylinderPartDeriv f i p ^ 2) =
        ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p := by
      rw [← integral_add (integrable_cylinderDerivLong_sq hf hgrad)
        (integrable_sum_cylinderPartDeriv_sq hf hgrad)]
      rfl
    dsimp only [RhsGrad, g]
    simp only [Pi.add_apply, add_assoc] at h1 h2 h3 ⊢
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_fst_torus (m := m) hdfBar2]
    have hb1 : B ^ 2 * ∫ p, (f p - cylinderTorusAverage f p.1) ^ 2 ≤
        (B ^ 2 / (2 * π) ^ 2) * ∫ p, cylinderGradNormSq f p :=
      (mul_le_mul_of_nonneg_left hg2_le (sq_nonneg B)).trans_eq (by ring)
    have hb2 : 4 * ∫ x : ℝ, deriv (cylinderTorusAverage f) x ^ 2 ≤
        4 * ∫ p, cylinderGradNormSq f p := mul_le_mul_of_nonneg_left hdfBar2_le (by norm_num)
    have hb3 : 2 * (∫ p, cylinderDerivLong f p ^ 2) +
        2 * ∫ p, ∑ i : Fin m, cylinderPartDeriv f i p ^ 2 =
        2 * ∫ p, cylinderGradNormSq f p := by rw [← mul_add, h5]
    linarith
  have hdu_prod (z : E) : fderiv ℝ u z = gLift z • fderiv ℝ χ z + χ z • fderiv ℝ gLift z := by
    have hp := ((hχ_cd.differentiable one_ne_zero z).hasFDerivAt.mul
      (hgLift_cd.differentiable one_ne_zero z).hasFDerivAt).fderiv
    have hu_mul : u = χ * gLift := rfl
    rw [hu_mul, hp]
    exact add_comm _ _
  let basisE (j : Fin (m + 1)) : E := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hdu_pt (z : E) : ‖fderiv ℝ u z‖ ^ 2 ≤
      2 * S.indicator (fun z ↦ RhsGrad (z 0, fun i ↦ (z i.succ : UnitAddCircle))) z := by
    by_cases hz : ∀ i : Fin m, |z i.succ| ≤ R₂
    · have hzS : z ∈ S := hz
      rw [indicator_of_mem hzS]
      have hnorm_le : ‖fderiv ℝ u z‖ ≤ B * |gLift z| + ‖fderiv ℝ gLift z‖ := by
        rw [hdu_prod z]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hdχ_bound z) (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
      have hsq1 : ‖fderiv ℝ u z‖ ^ 2 ≤ 2 * (B ^ 2 * gLift z ^ 2 + ‖fderiv ℝ gLift z‖ ^ 2) := by
        calc ‖fderiv ℝ u z‖ ^ 2 ≤ (B * |gLift z| + ‖fderiv ℝ gLift z‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ ≤ 2 * ((B * |gLift z|) ^ 2 + ‖fderiv ℝ gLift z‖ ^ 2) := by
              nlinarith [sq_nonneg (B * |gLift z| - ‖fderiv ℝ gLift z‖)]
          _ = 2 * (B ^ 2 * gLift z ^ 2 + ‖fderiv ℝ gLift z‖ ^ 2) := by rw [mul_pow, sq_abs]
      have hd0 : fderiv ℝ gLift z (basisE 0) =
          cylinderDerivLong f (z 0, fun i ↦ (z i.succ : UnitAddCircle)) -
            deriv (cylinderTorusAverage f) (z 0) := by
        have hline : HasDerivAt (fun s : ℝ ↦ z + s • basisE 0) (basisE 0) 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const (basisE 0)).const_add z).congr_deriv (one_smul _ _)
        have hcomp : HasDerivAt (fun s : ℝ ↦ gLift (z + s • basisE 0))
            (fderiv ℝ gLift z (basisE 0)) 0 := by
          have hc := (hgLift_cd.differentiable one_ne_zero
            (z + (0 : ℝ) • basisE 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
          rwa [zero_smul, add_zero] at hc
        have hfun : (fun s : ℝ ↦ gLift (z + s • basisE 0)) =
            fun s : ℝ ↦ f (z 0 + s, fun i ↦ (z i.succ : UnitAddCircle)) -
              cylinderTorusAverage f (z 0 + s) := funext fun s ↦ by
          have hcoord0 (k : Fin (m + 1)) :
              (z + s • basisE 0).ofLp k =
                z.ofLp k + s * (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Fin (m + 1) → ℝ) k := rfl
          have h0 : (z + s • basisE 0).ofLp 0 = z.ofLp 0 + s := by
            rw [hcoord0 0, Pi.single_eq_same, mul_one]
          have hsucc : (fun i : Fin m ↦
              ((z + s • basisE 0).ofLp i.succ : UnitAddCircle)) =
              fun i ↦ (z.ofLp i.succ : UnitAddCircle) := by
            ext i
            rw [hcoord0 i.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, add_zero]
          dsimp [gLift, g]
          rw [h0, hsucc]
        rw [hfun] at hcomp
        have hd1 : HasDerivAt (fun s : ℝ ↦ f (z 0 + s, fun i ↦ (z i.succ : UnitAddCircle)))
            (cylinderDerivLong f (z 0, fun i ↦ (z i.succ : UnitAddCircle))) 0 := by
          have h1 := (hasDerivAt_cylinderLong hf (z.ofLp 0 + 0)
            (fun i ↦ (z.ofLp i.succ : UnitAddCircle))).comp_const_add (z.ofLp 0) (0 : ℝ)
          rwa [add_zero] at h1
        have hd2 : HasDerivAt (fun s : ℝ ↦ cylinderTorusAverage f (z 0 + s))
            (deriv (cylinderTorusAverage f) (z 0)) 0 := by
          have h2 := ((hfBar_cd.differentiable one_ne_zero
            (z.ofLp 0 + 0)).hasDerivAt).comp_const_add (z.ofLp 0) (0 : ℝ)
          rwa [add_zero] at h2
        exact hcomp.unique (hd1.sub hd2)
      have hdi (i : Fin m) : fderiv ℝ gLift z (basisE i.succ) =
          cylinderPartDeriv f i (z 0, fun j ↦ (z j.succ : UnitAddCircle)) := by
        have hline : HasDerivAt (fun s : ℝ ↦ z + s • basisE i.succ) (basisE i.succ) 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const (basisE i.succ)).const_add z).congr_deriv
            (one_smul _ _)
        have hcomp : HasDerivAt (fun s : ℝ ↦ gLift (z + s • basisE i.succ))
            (fderiv ℝ gLift z (basisE i.succ)) 0 := by
          have hc := (hgLift_cd.differentiable one_ne_zero
            (z + (0 : ℝ) • basisE i.succ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
          rwa [zero_smul, add_zero] at hc
        have hfun : (fun s : ℝ ↦ gLift (z + s • basisE i.succ)) =
            fun s : ℝ ↦ (fun y : UnitAddTorus (Fin m) ↦ f (z 0, y))
              ((fun j : Fin m ↦ (z j.succ : UnitAddCircle)) + Pi.single i (s : UnitAddCircle)) -
              cylinderTorusAverage f (z 0) := funext fun s ↦ by
          have hcoord (k : Fin (m + 1)) :
              (z + s • basisE i.succ).ofLp k =
                z.ofLp k + s * (Pi.single i.succ (1 : ℝ) : Fin (m + 1) → ℝ) k := rfl
          have h0 : (z + s • basisE i.succ).ofLp 0 = z.ofLp 0 := by
            rw [hcoord 0, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]; ring
          have hsucc : (fun j : Fin m ↦
              ((z + s • basisE i.succ).ofLp j.succ : UnitAddCircle)) =
              (fun j : Fin m ↦ (z.ofLp j.succ : UnitAddCircle)) +
                (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin m)) := by
            ext j; by_cases hj : j = i
            · subst hj
              rw [hcoord j.succ, Pi.single_eq_same, mul_one, Pi.add_apply, Pi.single_eq_same,
                QuotientAddGroup.mk_add]
            · rw [hcoord j.succ, Pi.single_eq_of_ne (Fin.succ_inj.ne.mpr hj), mul_zero, add_zero,
                Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
          dsimp [gLift, g]
          rw [h0, hsucc]
        rw [hfun] at hcomp
        have hd_torus := (TauCeti.UnitAddTorus.hasDerivAt_torus_single
          (contDiff_torusSlice hf (z 0)) i (fun j ↦ (z j.succ : UnitAddCircle)) 0).sub_const
          (cylinderTorusAverage f (z 0))
        simpa [cylinderPartDeriv_apply] using hcomp.unique hd_torus
      have hfg_norm_sq := opNorm_sq_le_sum_basis_sq (fderiv ℝ gLift z)
      change ‖fderiv ℝ gLift z‖ ^ 2 ≤ ∑ j : Fin (m + 1), (fderiv ℝ gLift z (basisE j)) ^ 2
        at hfg_norm_sq
      rw [Fin.sum_univ_succ, hd0] at hfg_norm_sq
      simp_rw [hdi] at hfg_norm_sq
      have hd0_sq : (cylinderDerivLong f (z 0, fun i ↦ (z i.succ : UnitAddCircle)) -
          deriv (cylinderTorusAverage f) (z 0)) ^ 2 ≤
          2 * cylinderDerivLong f (z 0, fun i ↦ (z i.succ : UnitAddCircle)) ^ 2 +
            2 * deriv (cylinderTorusAverage f) (z 0) ^ 2 := by
        nlinarith [sq_nonneg (cylinderDerivLong f (z 0, fun i ↦ (z i.succ : UnitAddCircle)) +
          deriv (cylinderTorusAverage f) (z 0))]
      calc ‖fderiv ℝ u z‖ ^ 2
          ≤ 2 * (B ^ 2 * gLift z ^ 2 + ‖fderiv ℝ gLift z‖ ^ 2) := hsq1
        _ ≤ 2 * (B ^ 2 * gLift z ^ 2 +
              ((2 * cylinderDerivLong f (z 0, fun i ↦ (z i.succ : UnitAddCircle)) ^ 2 +
                2 * deriv (cylinderTorusAverage f) (z 0) ^ 2) +
              ∑ i : Fin m,
                cylinderPartDeriv f i (z 0, fun j ↦ (z j.succ : UnitAddCircle)) ^ 2)) := by
            gcongr
            exact hfg_norm_sq.trans (add_le_add_left hd0_sq _)
        _ ≤ 2 * RhsGrad (z 0, fun i ↦ (z i.succ : UnitAddCircle)) := by
            have hsum_nonneg : 0 ≤ ∑ i : Fin m,
                cylinderPartDeriv f i (z 0, fun j ↦ (z j.succ : UnitAddCircle)) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have havg_nonneg : 0 ≤ deriv (cylinderTorusAverage f) (z 0) ^ 2 := sq_nonneg _
            dsimp [RhsGrad, gLift, cylinderDerivLong, cylinderPartDeriv] at hsum_nonneg ⊢
            linarith
    · have hzS : z ∉ S := hz
      rw [indicator_of_notMem hzS, hdu_prod z, hχ_supp z hz, hdχ_supp z hz]
      simp
  obtain ⟨hslab_du_int, hslab_du_le⟩ := integral_euclidean_slab_le R₂ hR₂
    hRhsGrad_nonneg hRhsGrad_cont hRhsGrad_int
  have hdu2_int : Integrable (fun z : E ↦ ‖fderiv ℝ u z‖ ^ 2) volume :=
    (hslab_du_int.const_mul 2).mono'
      (((hu_cd.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable (μ := volume))
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdu_pt z)
  have hdu2_le : ∫ z : E, ‖fderiv ℝ u z‖ ^ 2 ≤
      A ^ 2 * ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p := by
    calc ∫ z : E, ‖fderiv ℝ u z‖ ^ 2
        ≤ ∫ z : E, 2 * S.indicator (fun z ↦ RhsGrad (z 0, fun i ↦ (z i.succ : UnitAddCircle))) z :=
          integral_mono hdu2_int (hslab_du_int.const_mul 2) hdu_pt
      _ = 2 * ∫ z : E, S.indicator (fun z ↦ RhsGrad (z 0, fun i ↦ (z i.succ : UnitAddCircle))) z :=
          integral_const_mul 2 _
      _ ≤ 2 * (M * ∫ p : ℝ × UnitAddTorus (Fin m), RhsGrad p) :=
          mul_le_mul_of_nonneg_left hslab_du_le zero_le_two
      _ ≤ 2 * (M * ((B ^ 2 / (2 * π) ^ 2 + 4 + 2) *
            ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRhsGrad_le hM_pos.le) zero_le_two
      _ = A ^ 2 * ∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p := by
          dsimp [A]; rw [Real.sq_sqrt (by positivity)]; ring
  have hmem_du : MemLp (fderiv ℝ u) 2 volume :=
    (memLp_norm_iff
      ((hu_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume))).1
      ((memLp_two_iff_integrable_sq
        ((hu_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable (μ := volume))).2 hdu2_int)
  have hu_sob : MemSobolevW1 u 1 2 volume := ⟨hu_cd, memLp_one_iff_integrable.2 hu1, hmem_du⟩
  obtain ⟨hu_mem2, -, hu_toReal⟩ := hgn hu_sob
  have hu2_int : Integrable (fun z : E ↦ u z ^ 2) volume := by
    have h2 := (memLp_two_iff_integrable_sq
      (hu_cd.continuous.aestronglyMeasurable (μ := volume))).1 hu_mem2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hg2_le_u2 : ∫ p : ℝ × UnitAddTorus (Fin m), g p ^ 2 ≤ ∫ z : E, u z ^ 2 := by
    rw [← integral_cylinder_eq_integral_box (fun _ : Fin m ↦ (0 : ℤ))
      (by fun_prop : Continuous fun p : ℝ × UnitAddTorus (Fin m) ↦ g p ^ 2) hg2_int]
    simp only [Int.cast_zero, zero_add]
    have hbox_eq : (∫ q in (Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1),
        cylinderLift (fun p ↦ g p ^ 2) q) =
        ∫ q in (Set.univ : Set ℝ) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1),
          u (WithLp.toLp 2 (Fin.cons q.1 q.2)) ^ 2 := by
      refine setIntegral_congr_fun (MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ ↦
        measurableSet_Ioc)) fun q hq ↦ ?_
      have hχ1 : χ (WithLp.toLp 2 (Fin.cons q.1 q.2)) = 1 :=
        hχ_one _ fun i ↦ by simpa using hq.2 i (mem_univ i)
      simp [u, hχ1, gLift, cylinderLift]
    rw [hbox_eq]
    exact integral_box_le_integral_euclidean (fun z ↦ sq_nonneg (u z)) hu2_int
  have hdu_norm_le : √(∫ z : E, ‖fderiv ℝ u z‖ ^ 2) ≤
      A * √(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p) := by
    refine (Real.sqrt_le_sqrt hdu2_le).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA_pos.le]
  have hdu_eLp : (eLpNorm (fderiv ℝ u) 2 volume).toReal = √(∫ z : E, ‖fderiv ℝ u z‖ ^ 2) := by
    rw [← eLpNorm_norm (fderiv ℝ u)
        ((hu_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume)),
      eLpNorm_two_toReal
        ((hu_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable (μ := volume))]
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, NNReal.coe_one] at hu_toReal
  rw [hθ_eq, show (1 : ℝ) - ((m : ℝ) + 1) / ((m : ℝ) + 3) = (2 : ℝ) / ((m : ℝ) + 3) by
      field_simp; ring,
    eLpNorm_two_toReal (hu_cd.continuous.aestronglyMeasurable (μ := volume)),
    hdu_eLp] at hu_toReal
  calc √(∫ p : ℝ × UnitAddTorus (Fin m), g p ^ 2)
      ≤ √(∫ z : E, u z ^ 2) := Real.sqrt_le_sqrt hg2_le_u2
    _ ≤ K * (eLpNorm u 1 volume).toReal ^ ((2 : ℝ) / ((m : ℝ) + 3)) *
          (√(∫ z : E, ‖fderiv ℝ u z‖ ^ 2)) ^ (((m : ℝ) + 1) / ((m : ℝ) + 3)) := hu_toReal
    _ ≤ K * (2 * M * ∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / ((m : ℝ) + 3)) *
          (A * √(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^
            (((m : ℝ) + 1) / ((m : ℝ) + 3)) := by
        gcongr
    _ = C * (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^
          (((m : ℝ) + 1) / ((m : ℝ) + 3)) *
        (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / ((m : ℝ) + 3)) := by
        dsimp [C]
        rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _),
          Real.mul_rpow hA_pos.le (Real.sqrt_nonneg _)]
        ring

end CylinderCalculus

/-! ### Main anisotropic cylindrical Gagliardo--Nirenberg theorem and witness -/

section MainTheorem

/-- **Anisotropic Gagliardo--Nirenberg interpolation inequality on `ℝ × UnitAddTorus (Fin m)`**
for all `m : ℕ`: there exists `C > 0` depending only on `m` such that every `C¹`-lifted
`f ∈ L¹(ℝ × 𝕋^m)` with `∇f ∈ L²(ℝ × 𝕋^m)` satisfies `f ∈ L²(ℝ × 𝕋^m)` and
`‖f‖_{L²} ≤ C ∑_{k=0}^{m} ‖∇f‖_{L²}^{(k+1)/(k+3)} ‖f‖_{L¹}^{2/(k+3)}`. -/
theorem exists_pos_cylinder_gagliardoNirenberg (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ × UnitAddTorus (Fin m) → ℝ},
        (ContDiff ℝ 1 fun p : ℝ × (Fin m → ℝ) ↦ f (p.1, fun i ↦ (p.2 i : UnitAddCircle))) →
        Integrable f →
        Integrable (cylinderGradNormSq f) →
        Integrable (fun p : ℝ × UnitAddTorus (Fin m) ↦ f p ^ 2) ∧
          √(∫ p : ℝ × UnitAddTorus (Fin m), f p ^ 2) ≤
            C * ∑ k ∈ Finset.range (m + 1),
              (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^
                (((k : ℝ) + 1) / ((k : ℝ) + 3)) *
              (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / ((k : ℝ) + 3)) := by
  obtain ⟨Cₘ, hCₘ, hfluct⟩ := exists_pos_fluctuation_gagliardoNirenberg m
  let C₀ : ℝ := ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3)
  have hC₀ : 0 < C₀ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max C₀ Cₘ, lt_max_of_lt_left hC₀, fun {f} hf hf1 hgrad ↦ ?_⟩
  obtain ⟨hfBar2, havg_le⟩ := integrable_and_sqrt_integral_cylinderTorusAverage_sq_le hf hf1 hgrad
  obtain ⟨hg2, -⟩ := integrable_and_integral_fluctuation_sq_le hf hgrad
  obtain ⟨hf2, horth⟩ := integrable_sq_and_norm_le_average_add_fluctuation hf hfBar2 hg2
  refine ⟨hf2, ?_⟩
  let T : ℕ → ℝ := fun k ↦
    (√(∫ p : ℝ × UnitAddTorus (Fin m), cylinderGradNormSq f p)) ^
      (((k : ℝ) + 1) / ((k : ℝ) + 3)) *
    (∫ p : ℝ × UnitAddTorus (Fin m), |f p|) ^ ((2 : ℝ) / ((k : ℝ) + 3))
  have hT_nonneg (k : ℕ) : 0 ≤ T k :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
  have h0_le : √(∫ x : ℝ, cylinderTorusAverage f x ^ 2) ≤ C₀ * T 0 :=
    havg_le.trans_eq (by dsimp [C₀, T]; norm_num; ring)
  have hm_le : √(∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2) ≤
      Cₘ * T m :=
    (hfluct hf hf1 hgrad).trans_eq (by dsimp [T]; ring)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hg_zero : ∫ p : ℝ × UnitAddTorus (Fin 0), (f p - cylinderTorusAverage f p.1) ^ 2 = 0 := by
      have hle := integral_sub_cylinderTorusAverage_sq_slice hf
      have h0 : (fun x : ℝ ↦
          ∫ y : UnitAddTorus (Fin 0), (f (x, y) - cylinderTorusAverage f x) ^ 2) = fun _ ↦ 0 :=
        funext fun x ↦ le_antisymm (by simpa using hle x) (integral_nonneg fun _ ↦ sq_nonneg _)
      change ∫ p : ℝ × UnitAddTorus (Fin 0), (f p - cylinderTorusAverage f p.1) ^ 2
        ∂(volume.prod volume) = 0
      rw [integral_prod _ hg2, h0, integral_zero]
    rw [hg_zero, Real.sqrt_zero, add_zero] at horth
    calc √(∫ p : ℝ × UnitAddTorus (Fin 0), f p ^ 2)
        ≤ C₀ * T 0 := horth.trans h0_le
      _ ≤ max C₀ Cₘ * T 0 := mul_le_mul_of_nonneg_right (le_max_left _ _) (hT_nonneg 0)
      _ = max C₀ Cₘ * ∑ k ∈ Finset.range 1, T k := by simp
  · have hsum_ge : T 0 + T m ≤ ∑ k ∈ Finset.range (m + 1), T k := by
      have hsub : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp
      rw [← Finset.sum_pair hm_pos.ne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hT_nonneg k
    calc √(∫ p : ℝ × UnitAddTorus (Fin m), f p ^ 2)
        ≤ √(∫ x : ℝ, cylinderTorusAverage f x ^ 2) +
            √(∫ p : ℝ × UnitAddTorus (Fin m), (f p - cylinderTorusAverage f p.1) ^ 2) := horth
      _ ≤ C₀ * T 0 + Cₘ * T m := add_le_add h0_le hm_le
      _ ≤ max C₀ Cₘ * T 0 + max C₀ Cₘ * T m :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hT_nonneg 0))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (hT_nonneg m))
      _ = max C₀ Cₘ * (T 0 + T m) := by ring
      _ ≤ max C₀ Cₘ * ∑ k ∈ Finset.range (m + 1), T k :=
          mul_le_mul_of_nonneg_left hsum_ge (lt_max_of_lt_left hC₀).le

/-- **Non-vacuity witness on `ℝ × UnitAddTorus (Fin 1)`**: the profile
`(x, y) ↦ exp(-x²) * (2 + cos(2π y₀))` satisfies all regularity and integrability hypotheses of
`exists_pos_cylinder_gagliardoNirenberg 1`, has strictly positive `L²` norm, and has strictly
positive transverse oscillation `‖f - f̄‖_{L²} > 0`. -/
theorem cylinder_gagliardoNirenberg_witness :
    let f : ℝ × UnitAddTorus (Fin 1) → ℝ :=
      fun p ↦ Real.exp (-p.1 ^ 2) * (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2)
    (ContDiff ℝ 1 fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, fun i ↦ (p.2 i : UnitAddCircle))) ∧
      Integrable f ∧
      Integrable (cylinderGradNormSq f) ∧
      0 < ∫ p : ℝ × UnitAddTorus (Fin 1), f p ^ 2 ∧
      0 < ∫ p : ℝ × UnitAddTorus (Fin 1), (f p - cylinderTorusAverage f p.1) ^ 2 := by
  intro f
  have hlift : (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, fun i ↦ (p.2 i : UnitAddCircle))) =
      fun p ↦ Real.exp (-p.1 ^ 2) *
        (2 + TauCeti.UnitAddTorus.torusLift TauCeti.UnitAddTorus.firstHarmonicOne p.2) :=
    funext fun p ↦ by rw [TauCeti.UnitAddTorus.torusLift_apply]
  have hf_cd : ContDiff ℝ 1
      (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, fun i ↦ (p.2 i : UnitAddCircle))) := by
    rw [hlift]
    exact (Real.contDiff_exp.comp ((contDiff_fst.pow 2).neg)).mul
      (contDiff_const.add
        (TauCeti.UnitAddTorus.contDiff_torusLift_firstHarmonicOne.comp contDiff_snd))
  have hg_int : Integrable fun x : ℝ ↦ Real.exp (-x ^ 2) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hx2_exp_int : Integrable fun x : ℝ ↦ x ^ 2 * Real.exp (-2 * x ^ 2) := by
    refine hg_int.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (Real.exp_pos _),
      show Real.exp (-2 * x ^ 2) = Real.exp (-x ^ 2) * Real.exp (-x ^ 2) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    have hexp_ge : x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
    have hprod_le : x ^ 2 * Real.exp (-x ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    nlinarith [Real.exp_nonneg (-x ^ 2)]
  have h1_torus : Integrable fun y : UnitAddTorus (Fin 1) ↦
      2 + TauCeti.UnitAddTorus.firstHarmonicOne y :=
    integrable_compact_torus (continuous_const.add
      (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift
        TauCeti.UnitAddTorus.contDiff_torusLift_firstHarmonicOne))
  have hf1 : Integrable f := hg_int.mul_prod h1_torus
  have hdx : ∀ p : ℝ × UnitAddTorus (Fin 1),
      cylinderDerivLong f p =
        (-2 * p.1 * Real.exp (-p.1 ^ 2)) * (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2) :=
    fun p ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-2 * p.1) p.1 :=
        ((hasDerivAt_pow 2 p.1).neg).congr_deriv (by simp)
      have h2 : HasDerivAt
          (fun s : ℝ ↦ Real.exp (-s ^ 2) * (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2))
          ((-2 * p.1 * Real.exp (-p.1 ^ 2)) * (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2))
          p.1 :=
        (((Real.hasDerivAt_exp (-p.1 ^ 2)).comp p.1 h1).mul_const
          (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2)).congr_deriv (by ring)
      exact h2.deriv
  have hdy : ∀ p : ℝ × UnitAddTorus (Fin 1),
      cylinderPartDeriv f 0 p =
        Real.exp (-p.1 ^ 2) *
          TauCeti.UnitAddTorus.torusPartDeriv TauCeti.UnitAddTorus.firstHarmonicOne 0 p.2 :=
    fun p ↦ by
      have h1 := (TauCeti.UnitAddTorus.hasDerivAt_torus_single
        TauCeti.UnitAddTorus.contDiff_torusLift_firstHarmonicOne 0 p.2 0).const_add (2 : ℝ)
      have h2 := h1.const_mul (Real.exp (-p.1 ^ 2))
      rw [cylinderPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply, h2.deriv]
      simp [TauCeti.UnitAddTorus.torusPartDeriv_apply]
  have hgrad_eq : cylinderGradNormSq f = fun p : ℝ × UnitAddTorus (Fin 1) ↦
      (4 * p.1 ^ 2 * Real.exp (-2 * p.1 ^ 2)) *
        (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2) ^ 2 +
      Real.exp (-2 * p.1 ^ 2) *
        TauCeti.UnitAddTorus.torusPartDeriv TauCeti.UnitAddTorus.firstHarmonicOne 0 p.2 ^ 2 := by
    ext p
    rw [cylinderGradNormSq_apply, Fin.sum_univ_one, hdx p, hdy p]
    have hexp2 : Real.exp (-p.1 ^ 2) ^ 2 = Real.exp (-2 * p.1 ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ((-2 * p.1 * Real.exp (-p.1 ^ 2)) *
            (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2)) ^ 2 +
          (Real.exp (-p.1 ^ 2) *
            TauCeti.UnitAddTorus.torusPartDeriv TauCeti.UnitAddTorus.firstHarmonicOne 0 p.2) ^ 2
        = (4 * p.1 ^ 2 * Real.exp (-p.1 ^ 2) ^ 2) *
            (2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2) ^ 2 +
          Real.exp (-p.1 ^ 2) ^ 2 *
            TauCeti.UnitAddTorus.torusPartDeriv
              TauCeti.UnitAddTorus.firstHarmonicOne 0 p.2 ^ 2 := by
          ring
      _ = _ := by rw [hexp2]
  have hgrad : Integrable (cylinderGradNormSq f) := by
    rw [hgrad_eq]
    have hterm1 :=
      (hx2_exp_int.const_mul 4).mul_prod (integrable_compact_torus
        (((continuous_const : Continuous fun _ : UnitAddTorus (Fin 1) ↦ (2 : ℝ)).add
          (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift
            TauCeti.UnitAddTorus.contDiff_torusLift_firstHarmonicOne)).pow 2))
    have hterm2 := (integrable_exp_neg_mul_sq zero_lt_two).mul_prod (integrable_compact_torus
      ((TauCeti.UnitAddTorus.continuous_torusPartDeriv
        TauCeti.UnitAddTorus.contDiff_torusLift_firstHarmonicOne 0).pow 2))
    convert hterm1.add hterm2 using 1
    ext p; simp [mul_assoc]
  obtain ⟨-, hsharp_pos⟩ := TauCeti.UnitAddTorus.integral_sub_integral_sq_eq_firstHarmonicOne
  have hfluct_eq : (fun p : ℝ × UnitAddTorus (Fin 1) ↦ (f p - cylinderTorusAverage f p.1) ^ 2) =
      fun p ↦ Real.exp (-2 * p.1 ^ 2) *
        (TauCeti.UnitAddTorus.firstHarmonicOne p.2 -
          ∫ y : UnitAddTorus (Fin 1), TauCeti.UnitAddTorus.firstHarmonicOne y) ^ 2 := by
    ext p
    have havg : cylinderTorusAverage f p.1 =
        Real.exp (-p.1 ^ 2) * (2 + ∫ y : UnitAddTorus (Fin 1),
          TauCeti.UnitAddTorus.firstHarmonicOne y) := by
      rw [cylinderTorusAverage_apply]
      have hadd : (fun y : UnitAddTorus (Fin 1) ↦
          Real.exp (-p.1 ^ 2) * (2 + TauCeti.UnitAddTorus.firstHarmonicOne y)) =
          fun y ↦ Real.exp (-p.1 ^ 2) * 2 +
            Real.exp (-p.1 ^ 2) * TauCeti.UnitAddTorus.firstHarmonicOne y :=
        funext fun y ↦ by ring
      have hint_add : Integrable (fun y : UnitAddTorus (Fin 1) ↦
          Real.exp (-p.1 ^ 2) * TauCeti.UnitAddTorus.firstHarmonicOne y) :=
        integrable_compact_torus (continuous_const.mul
          (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift
            TauCeti.UnitAddTorus.contDiff_torusLift_firstHarmonicOne))
      have hconst_mul :
          (∫ y : UnitAddTorus (Fin 1),
            Real.exp (-p.1 ^ 2) * TauCeti.UnitAddTorus.firstHarmonicOne y) =
          Real.exp (-p.1 ^ 2) *
            ∫ y : UnitAddTorus (Fin 1), TauCeti.UnitAddTorus.firstHarmonicOne y :=
        integral_const_mul _ _
      rw [hadd, integral_add (integrable_const _) hint_add, integral_const, hconst_mul]
      simp [Measure.real]; ring
    rw [havg]
    have hdiff : f p - Real.exp (-p.1 ^ 2) *
        (2 + ∫ y : UnitAddTorus (Fin 1), TauCeti.UnitAddTorus.firstHarmonicOne y) =
        Real.exp (-p.1 ^ 2) * (TauCeti.UnitAddTorus.firstHarmonicOne p.2 -
          ∫ y : UnitAddTorus (Fin 1), TauCeti.UnitAddTorus.firstHarmonicOne y) := by
      dsimp [f]; ring
    rw [hdiff, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hfluct_pos : 0 < ∫ p : ℝ × UnitAddTorus (Fin 1), (f p - cylinderTorusAverage f p.1) ^ 2 := by
    rw [hfluct_eq]
    change 0 < ∫ p : ℝ × UnitAddTorus (Fin 1),
      Real.exp (-2 * p.1 ^ 2) * (TauCeti.UnitAddTorus.firstHarmonicOne p.2 -
        ∫ y : UnitAddTorus (Fin 1), TauCeti.UnitAddTorus.firstHarmonicOne y) ^ 2
      ∂(volume.prod volume)
    rw [integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-2 * x ^ 2))
      (g := fun y : UnitAddTorus (Fin 1) ↦ (TauCeti.UnitAddTorus.firstHarmonicOne y -
        ∫ z : UnitAddTorus (Fin 1), TauCeti.UnitAddTorus.firstHarmonicOne z) ^ 2),
      integral_gaussian]
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) hsharp_pos
  have hf2_pos : 0 < ∫ p : ℝ × UnitAddTorus (Fin 1), f p ^ 2 := by
    have hcos_ge : ∀ y : UnitAddTorus (Fin 1), -1 ≤ TauCeti.UnitAddTorus.firstHarmonicOne y := by
      intro y; obtain ⟨w, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe y
      have h := TauCeti.UnitAddTorus.torusLift_firstHarmonicOne w
      rw [TauCeti.UnitAddTorus.torusLift_apply] at h
      rw [h]; exact Real.neg_one_le_cos _
    have hf_ge : ∀ p : ℝ × UnitAddTorus (Fin 1), Real.exp (-2 * p.1 ^ 2) ≤ f p ^ 2 := fun p ↦ by
      have h1 : 1 ≤ 2 + TauCeti.UnitAddTorus.firstHarmonicOne p.2 := by linarith [hcos_ge p.2]
      have h2 : Real.exp (-p.1 ^ 2) ≤ f p := by
        dsimp [f]; nlinarith [Real.exp_pos (-p.1 ^ 2)]
      have h3 : Real.exp (-p.1 ^ 2) ^ 2 ≤ f p ^ 2 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) h2 2
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -p.1 ^ 2 = -2 * p.1 ^ 2 by push_cast; ring]
        at h3
    have hf2_int := (integrable_sq_and_norm_le_average_add_fluctuation hf_cd
      (integrable_and_sqrt_integral_cylinderTorusAverage_sq_le hf_cd hf1 hgrad).1
      (integrable_and_integral_fluctuation_sq_le hf_cd hgrad).1).1
    have hlow_int : Integrable (fun p : ℝ × UnitAddTorus (Fin 1) ↦ Real.exp (-2 * p.1 ^ 2)) := by
      have hp := (integrable_exp_neg_mul_sq zero_lt_two).mul_prod
        (integrable_const (1 : ℝ) : Integrable (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)))
      convert hp using 1; ext p; simp
    have hlow_pos : 0 < ∫ p : ℝ × UnitAddTorus (Fin 1), Real.exp (-2 * p.1 ^ 2) := by
      have heq : (fun p : ℝ × UnitAddTorus (Fin 1) ↦ Real.exp (-2 * p.1 ^ 2)) =
          fun p ↦ Real.exp (-2 * p.1 ^ 2) * (1 : ℝ) := funext fun p ↦ (mul_one _).symm
      rw [heq]
      change 0 < ∫ p : ℝ × UnitAddTorus (Fin 1), Real.exp (-2 * p.1 ^ 2) * (1 : ℝ)
        ∂(volume.prod volume)
      rw [integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-2 * x ^ 2))
        (g := fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)), integral_gaussian, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
      exact Real.sqrt_pos.2 (by positivity)
    exact hlow_pos.trans_le (integral_mono hlow_int hf2_int hf_ge)
  exact ⟨hf_cd, hf1, hgrad, hf2_pos, hfluct_pos⟩
end MainTheorem
end MeasureTheory
end
