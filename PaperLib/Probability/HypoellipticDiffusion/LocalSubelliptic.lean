module

public import PaperLib.Probability.HypoellipticDiffusion.KohnSubelliptic
public import PaperLib.Probability.HypoellipticDiffusion.HormanderCondition

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Localized Hörmander Operators, Bracket Induction, and Local Subelliptic Estimates

This module bridges the global Schwartz-space Kohn calculus of `KohnSubelliptic` with smooth
Hörmander diffusions `(V₀, V)` on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `ProbabilityTheory.ballCutoff`: smooth compactly supported radial cutoff in
  `𝓢(EuclideanSpace ℝ (Fin n), ℝ)` equal to `1` on `closedBall x₀ rIn` and supported in
  `closedBall x₀ rOut`.
- `ProbabilityTheory.SchwartzVecField.toVecField`: interprets a `SchwartzVecField n` as a smooth
  vector field on `EuclideanSpace ℝ (Fin n)`, matching `ProbabilityTheory.vecFieldAct` and
  `VectorField.lieBracket`.
- `ProbabilityTheory.localizeVecField`, `ProbabilityTheory.driftOfStratonovich`,
  `ProbabilityTheory.stratonovichAdjCLM`: localization of a Stratonovich diffusion `(V₀, V)` by a
  smooth cutoff `θ` into a Kohn sum-of-squares operator `P = ∑ X_k^* X_k + X₀ + M_{div X₀}` whose
  exact formal $L^2$-adjoint is `P^* = -2 X₀_raw - ∑ X_k^2`.
- `ProbabilityTheory.exists_local_subelliptic_hormander`: around every point `x₀`, under
  `IsHormanderDiffusion V₀ V` and `IsInfinitesimallyInvariantProbMeasure V₀ V μ`, constructs a
  localized Kohn operator `P`, a radius `R > 0`, and a gain `ε ∈ (0, 1]` such that `∫ P^* w dμ = 0`
  for all `w` supported in `ball x₀ R` and `‖M_χ u‖_{H^ε} ≤ C (‖P u‖_{H^0} + ‖u‖_{H^0})` for every
  cutoff `χ` supported in `ball x₀ R`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped SchwartzMap LineDeriv ContDiff InnerProductSpace

namespace ProbabilityTheory

variable {n : ℕ}

/-! ### Real/imaginary decomposition and conjugation on complex Schwartz space -/

/-- Real part of a complex Schwartz function as a real Schwartz function. -/
def complexRe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) : 𝓢(E, ℝ) :=
  w.postcompCLM Complex.reCLM

/-- Imaginary part of a complex Schwartz function as a real Schwartz function. -/
def complexIm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) : 𝓢(E, ℝ) :=
  w.postcompCLM Complex.imCLM

/-- Complex conjugate of a complex Schwartz function. -/
def complexConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  w.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp]
lemma complexRe_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) (x : E) : complexRe w x = (w x).re := rfl

@[simp]
lemma complexIm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) (x : E) : complexIm w x = (w x).im := rfl

@[simp]
lemma complexConj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) (x : E) : complexConj w x = starRingEnd ℂ (w x) := rfl

lemma eq_realToComplex_re_add_I_smul_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) :
    w = realToComplex (complexRe w) + Complex.I • realToComplex (complexIm w) := by
  ext x
  simp only [add_apply, smul_apply, realToComplex_apply, complexRe_apply, complexIm_apply,
    smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

lemma hasCompactSupport_complexRe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : 𝓢(E, ℂ)} (hw : HasCompactSupport (w : E → ℂ)) :
    HasCompactSupport (complexRe w : E → ℝ) :=
  hw.mono fun x hx ↦ by
    intro h0; exact hx (by simp [complexRe_apply, h0])

lemma hasCompactSupport_complexIm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : 𝓢(E, ℂ)} (hw : HasCompactSupport (w : E → ℂ)) :
    HasCompactSupport (complexIm w : E → ℝ) :=
  hw.mono fun x hx ↦ by
    intro h0; exact hx (by simp [complexIm_apply, h0])

lemma tsupport_complexRe_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) : tsupport (complexRe w : E → ℝ) ⊆ tsupport (w : E → ℂ) :=
  closure_mono fun x hx ↦ by
    intro h0; exact hx (by simp [complexRe_apply, h0])

lemma tsupport_complexIm_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : 𝓢(E, ℂ)) : tsupport (complexIm w : E → ℝ) ⊆ tsupport (w : E → ℂ) :=
  closure_mono fun x hx ↦ by
    intro h0; exact hx (by simp [complexIm_apply, h0])

lemma complexConj_actCLM (X : SchwartzVecField n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    X.actCLM (complexConj u) = complexConj (X.actCLM u) := by
  ext x
  simp only [SchwartzVecField.actCLM_apply, complexConj_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex (X.comp j)).hasTemperateGrowth]
  simp only [realToComplex_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  change (∂_{EuclideanSpace.single j (1 : ℝ)}
      (u.postcompCLM Complex.conjCLE.toContinuousLinearMap)) x =
    (starRingEnd ℂ) ((∂_{EuclideanSpace.single j (1 : ℝ)} u) x)
  rw [TauCeti.lineDerivOp_postcompCLM]
  rfl

lemma complexConj_adjCLM (X : SchwartzVecField n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    X.adjCLM (complexConj u) = complexConj (X.adjCLM u) := by
  ext x
  rw [SchwartzVecField.adjCLM_apply, SchwartzVecField.adjCLM_apply, complexConj_actCLM]
  simp only [complexConj_apply, sub_apply, neg_apply, map_sub, map_neg]
  congr 1
  rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex X.div).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (realToComplex X.div).hasTemperateGrowth]
  simp [smul_eq_mul]

/-! ### Smooth compactly supported radial ball cutoffs -/

/-- Smooth compactly supported radial cutoff in `𝓢(EuclideanSpace ℝ (Fin n), ℝ)` equal to `1` on
`Metric.closedBall x₀ rIn` and supported in `Metric.closedBall x₀ rOut`. -/
def ballCutoff (x₀ : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

lemma ballCutoff_apply_of_mem_closedBall {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall x₀ rIn) :
    ballCutoff x₀ rIn rOut hrIn hInOut x = 1 := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.one_of_mem_closedBall hx

lemma ballCutoff_apply_of_le_dist {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) {x : EuclideanSpace ℝ (Fin n)}
    (hx : rOut ≤ dist x x₀) :
    ballCutoff x₀ rIn rOut hrIn hInOut x = 0 := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.zero_of_le_dist hx

lemma ballCutoff_nonneg {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ballCutoff x₀ rIn rOut hrIn hInOut x := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.nonneg

lemma ballCutoff_le_one {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) (x : EuclideanSpace ℝ (Fin n)) :
    ballCutoff x₀ rIn rOut hrIn hInOut x ≤ 1 := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.le_one

lemma ballCutoff_pos_of_mem_ball {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ rOut) :
    0 < ballCutoff x₀ rIn rOut hrIn hInOut x := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.pos_of_mem_ball hx

lemma hasCompactSupport_ballCutoff {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) :
    HasCompactSupport (ballCutoff x₀ rIn rOut hrIn hInOut : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.hasCompactSupport

lemma tsupport_ballCutoff_eq {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) :
    tsupport (ballCutoff x₀ rIn rOut hrIn hInOut : EuclideanSpace ℝ (Fin n) → ℝ) =
      Metric.closedBall x₀ rOut := by
  let b : ContDiffBump x₀ := ⟨rIn, rOut, hrIn, hInOut⟩
  exact b.tsupport_eq

lemma mul_ballCutoff_eq_of_tsupport_subset {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) {χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hχ : tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.closedBall x₀ rIn)
    (x : EuclideanSpace ℝ (Fin n)) :
    χ x * ballCutoff x₀ rIn rOut hrIn hInOut x = χ x := by
  by_cases hx : x ∈ Metric.closedBall x₀ rIn
  · rw [ballCutoff_apply_of_mem_closedBall hrIn hInOut hx, mul_one]
  · have hx0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ h)
    rw [hx0, zero_mul]

lemma realToComplex_mul_ballCutoff_eq_of_tsupport_subset {x₀ : EuclideanSpace ℝ (Fin n)}
    {rIn rOut : ℝ} (hrIn : 0 < rIn) (hInOut : rIn < rOut)
    {χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hχ : tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.closedBall x₀ rIn)
    (x : EuclideanSpace ℝ (Fin n)) :
    realToComplex χ x * realToComplex (ballCutoff x₀ rIn rOut hrIn hInOut) x =
      realToComplex χ x := by
  simp only [realToComplex_apply, ← Complex.ofReal_mul,
    mul_ballCutoff_eq_of_tsupport_subset hrIn hInOut hχ]

/-! ### Bridge between `SchwartzVecField` and smooth vector fields on `EuclideanSpace` -/

namespace SchwartzVecField

/-- View a `SchwartzVecField n` as a smooth vector field on `EuclideanSpace ℝ (Fin n)`. -/
def toVecField (X : SchwartzVecField n) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ WithLp.toLp 2 fun j ↦ X.comp j x

@[simp]
lemma toVecField_apply_coord (X : SchwartzVecField n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    X.toVecField x j = X.comp j x := rfl

lemma toVecField_eq_sum_single (X : SchwartzVecField n) (x : EuclideanSpace ℝ (Fin n)) :
    X.toVecField x = ∑ j : Fin n, X.comp j x • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

lemma contDiff_toVecField (X : SchwartzVecField n) : ContDiff ℝ ∞ X.toVecField := by
  have heq : X.toVecField =
      fun x ↦ ∑ j : Fin n, X.comp j x • EuclideanSpace.single j (1 : ℝ) :=
    funext X.toVecField_eq_sum_single
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (X.comp j).smooth'.smul contDiff_const

lemma actReal_apply_eq_vecFieldAct (X : SchwartzVecField n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    X.actReal f x = vecFieldAct X.toVecField f x := by
  have hf : DifferentiableAt ℝ (f : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    (f.smooth'.differentiable (by simp)) x
  rw [vecFieldAct_eq_fderiv _ hf, X.toVecField_eq_sum_single x, map_sum, actReal_eq, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (X.comp j).hasTemperateGrowth, map_smul, smul_eq_mul,
    smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]

lemma actCLM_realToComplex (X : SchwartzVecField n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    X.actCLM (realToComplex f) = realToComplex (X.actReal f) := by
  rw [actCLM_apply, actReal_eq, realToComplex_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [realToComplex_smulLeftCLM, lineDerivOp_realToComplex]

lemma toVecField_lieBracket (X Y : SchwartzVecField n) :
    (X.lieBracket Y).toVecField = VectorField.lieBracket ℝ X.toVecField Y.toVecField := by
  ext x j
  have hp : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ Y.toVecField =
      (Y.comp j : _ → ℝ) := by
    ext y; rfl
  have hpX : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ X.toVecField =
      (X.comp j : _ → ℝ) := by
    ext y; rfl
  have hdY : DifferentiableAt ℝ Y.toVecField x :=
    (Y.contDiff_toVecField.differentiable (by simp)) x
  have hdX : DifferentiableAt ℝ X.toVecField x :=
    (X.contDiff_toVecField.differentiable (by simp)) x
  have h1 : fderiv ℝ (Y.comp j : _ → ℝ) x (X.toVecField x) =
      (fderiv ℝ Y.toVecField x (X.toVecField x)) j := by
    rw [← hp]
    have hcomp := ((EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hdY.hasFDerivAt).fderiv
    rw [hcomp]; rfl
  have h2 : fderiv ℝ (X.comp j : _ → ℝ) x (Y.toVecField x) =
      (fderiv ℝ X.toVecField x (Y.toVecField x)) j := by
    rw [← hpX]
    have hcomp := ((EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hdX.hasFDerivAt).fderiv
    rw [hcomp]; rfl
  have hdYj : DifferentiableAt ℝ (Y.comp j : _ → ℝ) x :=
    (Y.comp j).smooth'.differentiable (by simp) x
  have hdXj : DifferentiableAt ℝ (X.comp j : _ → ℝ) x :=
    (X.comp j).smooth'.differentiable (by simp) x
  change (X.actReal (Y.comp j) - Y.actReal (X.comp j)) x = _
  rw [sub_apply, actReal_apply_eq_vecFieldAct, actReal_apply_eq_vecFieldAct,
    vecFieldAct_eq_fderiv _ hdYj, vecFieldAct_eq_fderiv _ hdXj, h1, h2, VectorField.lieBracket_eq]
  rfl

/-- Finite sum of Schwartz vector fields. -/
def sum {ι : Type*} (s : Finset ι) (Y : ι → SchwartzVecField n) : SchwartzVecField n :=
  ⟨fun j ↦ ∑ i ∈ s, (Y i).comp j⟩

@[simp]
lemma sum_comp {ι : Type*} (s : Finset ι) (Y : ι → SchwartzVecField n) (j : Fin n) :
    (sum s Y).comp j = ∑ i ∈ s, (Y i).comp j := rfl

lemma sum_empty {ι : Type*} (Y : ι → SchwartzVecField n) :
    sum (∅ : Finset ι) Y = zero := by
  ext j x; simp

lemma sum_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (Y : ι → SchwartzVecField n) :
    sum (insert a s) Y = (Y a).add (sum s Y) := by
  ext j x; simp [Finset.sum_insert ha]

lemma actCLM_sum {ι : Type*} (s : Finset ι) (Y : ι → SchwartzVecField n) :
    (sum s Y).actCLM = ∑ i ∈ s, (Y i).actCLM := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_empty]
  | insert a s ha ih =>
    rw [sum_insert ha, actCLM_add, ih, Finset.sum_insert ha]

lemma lieBracket_add_left (A B Y : SchwartzVecField n) :
    (A.add B).lieBracket Y = (A.lieBracket Y).add (B.lieBracket Y) := by
  ext j x
  simp only [lieBracket_comp, add_comp, sub_apply, add_apply, actReal_apply_eq_vecFieldAct]
  have hdY : DifferentiableAt ℝ (Y.comp j : _ → ℝ) x :=
    ((Y.comp j).smooth'.differentiable (by simp)) x
  have hdA : DifferentiableAt ℝ (A.comp j : _ → ℝ) x :=
    ((A.comp j).smooth'.differentiable (by simp)) x
  have hdB : DifferentiableAt ℝ (B.comp j : _ → ℝ) x :=
    ((B.comp j).smooth'.differentiable (by simp)) x
  have hAB : (A.add B).toVecField = A.toVecField + B.toVecField := by
    ext y i; rfl
  have hadd_f : ((A.comp j + B.comp j : 𝓢(_, ℝ)) : _ → ℝ) =
      fun y ↦ A.comp j y + B.comp j y := rfl
  rw [hAB, vecFieldAct_add_left _ _ hdY, hadd_f, vecFieldAct_add _ hdA hdB]
  ring

lemma lieBracket_scale_left (c : ℝ) (A Y : SchwartzVecField n) :
    (A.scale c).lieBracket Y = (A.lieBracket Y).scale c := by
  ext j x
  simp only [lieBracket_comp, scale_comp, sub_apply, smul_apply, smul_eq_mul,
    actReal_apply_eq_vecFieldAct]
  have hdY : DifferentiableAt ℝ (Y.comp j : _ → ℝ) x :=
    ((Y.comp j).smooth'.differentiable (by simp)) x
  have hsc : (A.scale c).toVecField = c • A.toVecField := by
    ext y i; rfl
  have hscf : ((c • A.comp j : 𝓢(_, ℝ)) : _ → ℝ) = fun y ↦ c * A.comp j y := by
    ext y; simp [smul_eq_mul]
  rw [hsc, vecFieldAct_smul_left _ _ hdY, hscf, vecFieldAct_const_mul]
  ring

lemma lieBracket_smul_left (a : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (A Y : SchwartzVecField n) :
    (A.smul a).lieBracket Y = ((A.lieBracket Y).smul a).add ((A.smul (Y.actReal a)).neg) := by
  ext j x
  simp only [lieBracket_comp, add_comp, neg_comp, smul_comp, sub_apply, add_apply, neg_apply,
    SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (Y.actReal a).hasTemperateGrowth, smul_eq_mul,
    actReal_apply_eq_vecFieldAct]
  have hdY : DifferentiableAt ℝ (Y.comp j : _ → ℝ) x :=
    ((Y.comp j).smooth'.differentiable (by simp)) x
  have hda : DifferentiableAt ℝ (a : _ → ℝ) x :=
    (a.smooth'.differentiable (by simp)) x
  have hdA : DifferentiableAt ℝ (A.comp j : _ → ℝ) x :=
    ((A.comp j).smooth'.differentiable (by simp)) x
  have hsmul_v : (A.smul a).toVecField x = a x • A.toVecField x := by
    ext i
    simp [toVecField_apply_coord, SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth]
  have h1 : vecFieldAct (A.smul a).toVecField (Y.comp j) x =
      a x * vecFieldAct A.toVecField (Y.comp j) x := by
    rw [vecFieldAct_eq_fderiv _ hdY, vecFieldAct_eq_fderiv _ hdY, hsmul_v, map_smul, smul_eq_mul]
  have hmul_f : (SchwartzMap.smulLeftCLM ℝ (a : _ → ℝ) (A.comp j) : _ → ℝ) =
      fun y ↦ a y * A.comp j y := by
    ext y; simp [SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth]
  rw [h1, hmul_f, vecFieldAct_mul _ hda hdA]
  ring

lemma lieBracket_sum_left {ι : Type*} (s : Finset ι) (A : ι → SchwartzVecField n)
    (Y : SchwartzVecField n) :
    (sum s A).lieBracket Y = sum s fun i ↦ (A i).lieBracket Y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext j x
    simp [sum_empty, actReal_apply_eq_vecFieldAct, vecFieldAct_apply, toVecField_eq_sum_single,
      lineDeriv]
  | insert a s ha ih =>
    rw [sum_insert ha, lieBracket_add_left, ih, sum_insert ha]

end SchwartzVecField

/-- Closure of `KohnSubelliptic` under finite sums. -/
theorem kohnSubelliptic_sum {ι : Type*}
    {P : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (s : Finset ι) (Y : ι → SchwartzVecField n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hY : ∀ i ∈ s, KohnSubelliptic P (Y i) ε) :
    KohnSubelliptic P (SchwartzVecField.sum s Y) ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [SchwartzVecField.sum_empty]
    exact kohnSubelliptic_zero P hε0 hε1
  | insert a s ha ih =>
    rw [SchwartzVecField.sum_insert ha]
    exact kohnSubelliptic_add (hY a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))

/-! ### Localization of Stratonovich diffusions and exact global formal adjoint -/

/-- Localize a smooth vector field `V` by a compactly supported real Schwartz cutoff `θ`. -/
def localizeVecField (θ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ ∞ V)
    (hθ : HasCompactSupport (θ : EuclideanSpace ℝ (Fin n) → ℝ)) : SchwartzVecField n :=
  ⟨fun j ↦ (hθ.mul_right (f' := fun x ↦ V x j)).toSchwartzMap
    (θ.smooth'.mul
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hV))⟩

lemma localizeVecField_toVecField_eq {θ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ ∞ V)
    (hθ : HasCompactSupport (θ : EuclideanSpace ℝ (Fin n) → ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : θ x = 1) :
    (localizeVecField θ V hV hθ).toVecField x = V x := by
  ext j
  simp [localizeVecField, SchwartzVecField.toVecField, hx]

/-- Adjusted Kohn drift `X₀ = 2 X₀_raw - ∑_k (div X_k) X_k` whose sum-of-squares operator
`P = ∑ X_k^* X_k + X₀ + M_{div X₀}` has formal adjoint `P^* = -2 X₀_raw - ∑ X_k^2`. -/
def driftOfStratonovich {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n) : SchwartzVecField n :=
  (X₀_raw.scale 2).add ((SchwartzVecField.sum Finset.univ fun k ↦ (X k).smul (X k).div).neg)

/-- Exact formal $L^2$-adjoint `P^* = -2 X₀_raw - ∑_k X_k^2` of the localized Kohn operator
associated to `(X, X₀_raw)`. -/
def stratonovichAdjCLM {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  -((2 : ℂ) • X₀_raw.actCLM) - ∑ k : κ, (X k).actCLM ∘L (X k).actCLM

lemma stratonovichAdjCLM_apply {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    stratonovichAdjCLM X X₀_raw w =
      -((2 : ℂ) • X₀_raw.actCLM w) - ∑ k : κ, (X k).actCLM ((X k).actCLM w) := by
  simp [stratonovichAdjCLM]

lemma driftOfStratonovich_actCLM {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (driftOfStratonovich X X₀_raw).actCLM w =
      (2 : ℂ) • X₀_raw.actCLM w -
        ∑ k : κ, SchwartzMap.smulLeftCLM ℂ (realToComplex (X k).div : _ → ℂ)
          ((X k).actCLM w) := by
  simp [driftOfStratonovich, SchwartzVecField.actCLM_sum, sub_eq_add_neg]

/-- Exact global $L^2$ formal adjoint identity for the localized Kohn operator:
`∫ ⟨P u, w⟩ = ∫ ⟨u, P^* w⟩`. -/
theorem integral_inner_sumOfSquaresOp_driftOfStratonovich {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    (u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, inner ℂ
        (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
          (driftOfStratonovich X X₀_raw).div u x) (w x) =
      ∫ x, inner ℂ (u x) (stratonovichAdjCLM X X₀_raw w x) := by
  let X₀ := driftOfStratonovich X X₀_raw
  have hP_eq : sumOfSquaresOp X X₀ X₀.div u =
      (∑ k : κ, (X k).adjCLM ((X k).actCLM u)) - X₀.adjCLM u := by
    rw [sumOfSquaresOp_apply, X₀.adjCLM_apply]
    abel
  have h1 : ∫ x, inner ℂ (sumOfSquaresOp X X₀ X₀.div u x) (w x) =
      (∑ k : κ, ∫ x, inner ℂ ((X k).adjCLM ((X k).actCLM u) x) (w x)) -
        ∫ x, inner ℂ (X₀.adjCLM u x) (w x) := by
    have hpt : (fun x ↦ inner ℂ (sumOfSquaresOp X X₀ X₀.div u x) (w x)) =
        fun x ↦ (∑ k : κ, inner ℂ ((X k).adjCLM ((X k).actCLM u) x) (w x)) -
          inner ℂ (X₀.adjCLM u x) (w x) := by
      ext x
      rw [hP_eq, sub_apply, inner_sub_left, sum_apply, sum_inner]
    rw [hpt, integral_sub (integrable_finsetSum _ fun k _ ↦ integrable_inner_schwartz _ _)
      (integrable_inner_schwartz _ _),
      integral_finsetSum _ fun k _ ↦ integrable_inner_schwartz _ _]
  have hIBP_k : ∀ k : κ,
      ∫ x, inner ℂ ((X k).adjCLM ((X k).actCLM u) x) (w x) =
        ∫ x, inner ℂ (u x) ((X k).adjCLM ((X k).actCLM w) x) := fun k ↦ by
    rw [(X k).integral_inner_adjCLM, (X k).integral_inner_actCLM]
  have hIBP_0 : ∫ x, inner ℂ (X₀.adjCLM u x) (w x) = ∫ x, inner ℂ (u x) (X₀.actCLM w x) :=
    X₀.integral_inner_adjCLM u w
  have hcancel : (∑ k : κ, (X k).adjCLM ((X k).actCLM w)) - X₀.actCLM w =
      stratonovichAdjCLM X X₀_raw w := by
    rw [stratonovichAdjCLM_apply, driftOfStratonovich_actCLM]
    have hsum : ∑ k : κ, (X k).adjCLM ((X k).actCLM w) =
        -(∑ k : κ, (X k).actCLM ((X k).actCLM w)) -
          ∑ k : κ, SchwartzMap.smulLeftCLM ℂ (realToComplex (X k).div : _ → ℂ)
            ((X k).actCLM w) := by
      simp_rw [SchwartzVecField.adjCLM_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsum]; abel
  rw [h1, hIBP_0]
  simp_rw [hIBP_k]
  rw [← integral_finsetSum _ fun k _ ↦ integrable_inner_schwartz _ _,
    ← integral_sub (integrable_finsetSum _ fun k _ ↦ integrable_inner_schwartz _ _)
      (integrable_inner_schwartz _ _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← hcancel, sub_apply, inner_sub_right, sum_apply, inner_sum]

/-- Bilinear $L^2$ formal adjoint identity `∫ (P u) * w = ∫ u * (P^* w)`. -/
theorem integral_mul_sumOfSquaresOp_driftOfStratonovich {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    (u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
        (driftOfStratonovich X X₀_raw).div u x * w x =
      ∫ x, u x * stratonovichAdjCLM X X₀_raw w x := by
  let X₀ := driftOfStratonovich X X₀_raw
  have hPconj : sumOfSquaresOp X X₀ X₀.div (complexConj u) =
      complexConj (sumOfSquaresOp X X₀ X₀.div u) := by
    ext x
    rw [sumOfSquaresOp_apply, sumOfSquaresOp_apply]
    simp_rw [complexConj_actCLM, complexConj_adjCLM]
    simp only [complexConj_apply, add_apply, sum_apply, map_add, map_sum]
    congr 1
    rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex X₀.div).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex X₀.div).hasTemperateGrowth]
    simp [smul_eq_mul]
  have hinner : ∀ (a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      ∫ x, a x * b x = ∫ x, inner ℂ (complexConj a x) (b x) := fun a b ↦ by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, complexConj_apply, Complex.conj_conj, mul_comm]
  rw [hinner _ w, hinner u _, ← hPconj]
  exact integral_inner_sumOfSquaresOp_driftOfStratonovich X X₀_raw (complexConj u) w

/-- On the region where `θ ≡ 1`, `stratonovichAdjCLM X X₀_raw (realToComplex φ)` equals
`-2 * stratonovichDiffusionOp V₀ V φ` everywhere for any `φ` compactly supported in that open
region. -/
lemma stratonovichAdjCLM_realToComplex_eq {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ k, ContDiff ℝ ∞ (V k))
    {θ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hθ : HasCompactSupport (θ : EuclideanSpace ℝ (Fin n) → ℝ))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hθU : ∀ x ∈ U, θ x = 1)
    {φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hφ_sub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ U)
    (x : EuclideanSpace ℝ (Fin n)) :
    stratonovichAdjCLM (fun k ↦ localizeVecField θ (V k) (hV k) hθ)
        (localizeVecField θ V₀ hV₀ hθ) (realToComplex φ) x =
      ((-2 * stratonovichDiffusionOp V₀ V φ x : ℝ) : ℂ) := by
  let X : κ → SchwartzVecField n := fun k ↦ localizeVecField θ (V k) (hV k) hθ
  let X₀_raw : SchwartzVecField n := localizeVecField θ V₀ hV₀ hθ
  have hreal : stratonovichAdjCLM X X₀_raw (realToComplex φ) x =
      ((-(2 * X₀_raw.actReal φ x) - ∑ k : κ, (X k).actReal ((X k).actReal φ) x : ℝ) : ℂ) := by
    rw [stratonovichAdjCLM_apply]
    simp only [SchwartzVecField.actCLM_realToComplex, sub_apply, neg_apply, smul_apply, sum_apply,
      realToComplex_apply, smul_eq_mul]
    push_cast; ring
  rw [hreal, stratonovichDiffusionOp_apply]
  congr 1
  by_cases hx : x ∈ U
  · have hX0_eq : X₀_raw.actReal φ x = vecFieldAct V₀ φ x := by
      rw [SchwartzVecField.actReal_apply_eq_vecFieldAct, vecFieldAct_apply, vecFieldAct_apply,
        localizeVecField_toVecField_eq hV₀ hθ (hθU x hx)]
    have hXk_eq : ∀ k : κ,
        (X k).actReal ((X k).actReal φ) x = vecFieldAct (V k) (vecFieldAct (V k) φ) x := by
      intro k
      have hev : ((X k).actReal φ : _ → ℝ) =ᶠ[𝓝 x] vecFieldAct (V k) φ := by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [SchwartzVecField.actReal_apply_eq_vecFieldAct, vecFieldAct_apply, vecFieldAct_apply,
          localizeVecField_toVecField_eq (hV k) hθ (hθU y hy)]
      rw [SchwartzVecField.actReal_apply_eq_vecFieldAct, vecFieldAct_apply, vecFieldAct_apply,
        localizeVecField_toVecField_eq (hV k) hθ (hθU x hx), hev.lineDeriv_eq]
    rw [hX0_eq]
    simp_rw [hXk_eq]
    ring
  · have hx_not : x ∈ (tsupport (φ : _ → ℝ))ᶜ := fun h ↦ hx (hφ_sub h)
    have hopen : IsOpen (tsupport (φ : _ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
    have hφ_ev : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx_not] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hvf_zero : ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        vecFieldAct W φ x = 0 := fun W ↦ by
      rw [vecFieldAct_apply, hφ_ev.lineDeriv_eq]; simp [lineDeriv]
    have hvf2_zero : ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        vecFieldAct W (vecFieldAct W φ) x = 0 := fun W ↦ by
      have hev : vecFieldAct W φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx_not] with y hy
        have hφy : (φ : _ → ℝ) =ᶠ[𝓝 y] 0 := by
          filter_upwards [hopen.mem_nhds hy] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        change vecFieldAct W φ y = 0
        rw [vecFieldAct_apply, hφy.lineDeriv_eq]; simp [lineDeriv]
      rw [vecFieldAct_apply, hev.lineDeriv_eq]; simp [lineDeriv]
    have hX0_zero : X₀_raw.actReal φ x = 0 := by
      rw [SchwartzVecField.actReal_apply_eq_vecFieldAct]; exact hvf_zero _
    have hXk_zero : ∀ k : κ, (X k).actReal ((X k).actReal φ) x = 0 := fun k ↦ by
      have hev : ((X k).actReal φ : _ → ℝ) =ᶠ[𝓝 x] vecFieldAct (X k).toVecField φ :=
        Eventually.of_forall fun y ↦ SchwartzVecField.actReal_apply_eq_vecFieldAct (X k) φ y
      rw [SchwartzVecField.actReal_apply_eq_vecFieldAct, vecFieldAct_apply, hev.lineDeriv_eq]
      exact hvf2_zero (X k).toVecField
    rw [hX0_zero, hvf_zero V₀]
    simp_rw [hXk_zero, hvf2_zero]
    simp

/-- For an infinitesimally invariant probability measure `μ`, the localized adjoint operator
annihilates `μ` on all complex Schwartz functions compactly supported in the open set `U` where
`θ ≡ 1`. -/
theorem integral_stratonovichAdjCLM_eq_zero {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ k, ContDiff ℝ ∞ (V k))
    {θ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hθ : HasCompactSupport (θ : EuclideanSpace ℝ (Fin n) → ℝ))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hθU : ∀ x ∈ U, θ x = 1)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ)
    {w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hw_supp : HasCompactSupport (w : EuclideanSpace ℝ (Fin n) → ℂ))
    (hw_sub : tsupport (w : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ U) :
    ∫ x, stratonovichAdjCLM (fun k ↦ localizeVecField θ (V k) (hV k) hθ)
        (localizeVecField θ V₀ hV₀ hθ) w x ∂μ = 0 := by
  let X : κ → SchwartzVecField n := fun k ↦ localizeVecField θ (V k) (hV k) hθ
  let X₀_raw : SchwartzVecField n := localizeVecField θ V₀ hV₀ hθ
  have hreal_zero : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      HasCompactSupport (φ : _ → ℝ) → tsupport (φ : _ → ℝ) ⊆ U →
      ∫ x, stratonovichAdjCLM X X₀_raw (realToComplex φ) x ∂μ = 0 := by
    intro φ hφ_supp hφ_sub
    have hpt : (fun x ↦ stratonovichAdjCLM X X₀_raw (realToComplex φ) x) =
        fun x ↦ Complex.ofRealCLM (-2 * stratonovichDiffusionOp V₀ V φ x) :=
      funext fun x ↦ stratonovichAdjCLM_realToComplex_eq hV₀ hV hθ hU hθU hφ_sub x
    rw [hpt, Complex.ofRealCLM.integral_comp_comm ((hμ.2 φ φ.smooth' hφ_supp).1.const_mul (-2)),
      integral_const_mul, (hμ.2 φ φ.smooth' hφ_supp).2, mul_zero, map_zero]
  have hint_schwartz : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable f μ := fun f ↦ by
    have : IsProbabilityMeasure μ := hμ.1
    obtain ⟨C, hC⟩ := f.decay' 0 0
    refine Integrable.of_bound f.continuous.aestronglyMeasurable C (.of_forall fun x ↦ ?_)
    have hx := hC x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
    exact hx
  have hsplit : stratonovichAdjCLM X X₀_raw w =
      stratonovichAdjCLM X X₀_raw (realToComplex (complexRe w)) +
        Complex.I • stratonovichAdjCLM X X₀_raw (realToComplex (complexIm w)) := by
    conv_lhs => rw [eq_realToComplex_re_add_I_smul_im w]
    rw [map_add, map_smul]
  have hpt : (fun x ↦ stratonovichAdjCLM X X₀_raw w x) =
      fun x ↦ stratonovichAdjCLM X X₀_raw (realToComplex (complexRe w)) x +
        Complex.I * stratonovichAdjCLM X X₀_raw (realToComplex (complexIm w)) x := by
    ext x; rw [hsplit]; simp [smul_eq_mul]
  rw [hpt, integral_add (hint_schwartz _) ((hint_schwartz _).const_mul _),
    integral_const_mul,
    hreal_zero (complexRe w) (hasCompactSupport_complexRe hw_supp)
      ((tsupport_complexRe_subset w).trans hw_sub),
    hreal_zero (complexIm w) (hasCompactSupport_complexIm hw_supp)
      ((tsupport_complexIm_subset w).trans hw_sub),
    mul_zero, add_zero]

/-! ### Bracket induction and local subelliptic estimate -/

/-- The raw Stratonovich drift `X₀_raw` preserves `KohnSubelliptic` at quartered gain `ε / 4`
for the adjusted operator `P = sumOfSquaresOp X (driftOfStratonovich X X₀_raw) X₀.div`. -/
theorem kohnSubelliptic_lieBracket_driftRaw {κ : Type*} [Fintype κ]
    {X : κ → SchwartzVecField n} {X₀_raw : SchwartzVecField n}
    {Y : SchwartzVecField n} {ε : ℝ}
    (hY : KohnSubelliptic (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
      (driftOfStratonovich X X₀_raw).div) Y ε) :
    KohnSubelliptic (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
      (driftOfStratonovich X X₀_raw).div) (X₀_raw.lieBracket Y) (ε / 4) := by
  set X₀ := driftOfStratonovich X X₀_raw
  set P := sumOfSquaresOp X X₀ X₀.div
  have ⟨hε0, hε1, _⟩ := hY
  have hX0raw : X₀_raw =
      (X₀.scale (1 / 2)).add
        ((SchwartzVecField.sum Finset.univ fun k ↦ (X k).smul (X k).div).scale (1 / 2)) := by
    ext j x
    simp only [X₀, driftOfStratonovich, SchwartzVecField.add_comp, SchwartzVecField.scale_comp,
      SchwartzVecField.neg_comp, SchwartzVecField.sum_comp, SchwartzVecField.smul_comp,
      add_apply, neg_apply, smul_apply, sum_apply, smul_eq_mul]
    ring
  have hbr : X₀_raw.lieBracket Y =
      ((X₀.lieBracket Y).scale (1 / 2)).add
        ((SchwartzVecField.sum Finset.univ fun k ↦
          ((X k).smul (X k).div).lieBracket Y).scale (1 / 2)) := by
    conv_lhs => rw [hX0raw]
    rw [SchwartzVecField.lieBracket_add_left, SchwartzVecField.lieBracket_scale_left,
      SchwartzVecField.lieBracket_scale_left, SchwartzVecField.lieBracket_sum_left]
  rw [hbr]
  refine kohnSubelliptic_add ?_ ?_
  · exact kohnSubelliptic_scale (1 / 2) (kohnSubelliptic_lieBracket_drift hY)
  · refine kohnSubelliptic_scale (1 / 2) (kohnSubelliptic_sum Finset.univ _
      (by linarith) (by linarith) fun k _ ↦ ?_)
    rw [SchwartzVecField.lieBracket_smul_left]
    refine kohnSubelliptic_add ?_ ?_
    · exact kohnSubelliptic_smul (X k).div
        (kohnSubelliptic_mono (by linarith) (by linarith)
          (kohnSubelliptic_lieBracket_diffusion hY k))
    · exact kohnSubelliptic_neg (kohnSubelliptic_smul (Y.actReal (X k).div)
        (kohnSubelliptic_mono (by linarith) (by linarith)
          (kohnSubelliptic_diffusion X X₀ X₀.div k)))

/-- Local agreement of `VectorField.lieBracket` on an open set `U`. -/
private lemma lieBracket_eq_on_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {V₁ V₂ W₁ W₂ : E → E}
    (hV : ∀ x ∈ U, V₁ x = V₂ x) (hW : ∀ x ∈ U, W₁ x = W₂ x) {x : E} (hx : x ∈ U) :
    VectorField.lieBracket ℝ V₁ W₁ x = VectorField.lieBracket ℝ V₂ W₂ x := by
  have hVev : V₁ =ᶠ[𝓝 x] V₂ := by filter_upwards [hU.mem_nhds hx] with y hy; exact hV y hy
  have hWev : W₁ =ᶠ[𝓝 x] W₂ := by filter_upwards [hU.mem_nhds hx] with y hy; exact hW y hy
  rw [VectorField.lieBracket_eq, VectorField.lieBracket_eq]
  dsimp only
  rw [hVev.fderiv_eq, hWev.fderiv_eq, hV x hx, hW x hx]

/-- Every iterated bracket field `W ∈ iteratedBracketSet V₀ V r` admits a Schwartz localization `Y`
agreeing with `W` on the open set `U` where `θ ≡ 1` and satisfying `KohnSubelliptic P Y ε` for
some `ε ∈ (0, 1]`. -/
theorem exists_kohnSubelliptic_of_mem_iteratedBracketSet {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ k, ContDiff ℝ ∞ (V k))
    {θ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hθ : HasCompactSupport (θ : EuclideanSpace ℝ (Fin n) → ℝ))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hθU : ∀ x ∈ U, θ x = 1)
    (r : ℕ) {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : W ∈ iteratedBracketSet V₀ V r) :
    ∃ (Y : SchwartzVecField n) (ε : ℝ),
      KohnSubelliptic
        (sumOfSquaresOp (fun k ↦ localizeVecField θ (V k) (hV k) hθ)
          (driftOfStratonovich (fun k ↦ localizeVecField θ (V k) (hV k) hθ)
            (localizeVecField θ V₀ hV₀ hθ))
          (driftOfStratonovich (fun k ↦ localizeVecField θ (V k) (hV k) hθ)
            (localizeVecField θ V₀ hV₀ hθ)).div) Y ε ∧
      ∀ x ∈ U, Y.toVecField x = W x := by
  let X : κ → SchwartzVecField n := fun k ↦ localizeVecField θ (V k) (hV k) hθ
  let X₀_raw : SchwartzVecField n := localizeVecField θ V₀ hV₀ hθ
  induction r generalizing W with
  | zero =>
    obtain ⟨k, rfl⟩ := hW
    exact ⟨X k, 1, kohnSubelliptic_diffusion X _ _ k,
      fun x hx ↦ localizeVecField_toVecField_eq (hV k) hθ (hθU x hx)⟩
  | succ r ih =>
    rcases hW with hW_prev | ⟨W', hW', hstep⟩
    · exact ih hW_prev
    · obtain ⟨Y', ε', hY', hY'eq⟩ := ih hW'
      rcases hstep with ⟨k, rfl⟩ | rfl
      · refine ⟨(X k).lieBracket Y', ε' / 2, kohnSubelliptic_lieBracket_diffusion hY' k,
          fun x hx ↦ ?_⟩
        rw [SchwartzVecField.toVecField_lieBracket]
        exact lieBracket_eq_on_isOpen hU
          (fun y hy ↦ localizeVecField_toVecField_eq (hV k) hθ (hθU y hy)) hY'eq hx
      · refine ⟨X₀_raw.lieBracket Y', ε' / 4, kohnSubelliptic_lieBracket_driftRaw hY',
          fun x hx ↦ ?_⟩
        rw [SchwartzVecField.toVecField_lieBracket]
        exact lieBracket_eq_on_isOpen hU
          (fun y hy ↦ localizeVecField_toVecField_eq hV₀ hθ (hθU y hy)) hY'eq hx

/-- Smoothness of the determinant of a smooth family of real `n × n` matrices. -/
private lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) :
    ContDiff ℝ ∞ fun x ↦ (A x).det := by
  have hdet : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hA (σ i) i)

/-- Smoothness of each entry of the adjugate of a smooth family of real `n × n` matrices. -/
private lemma contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (i j : Fin n) :
    ContDiff ℝ ∞ fun x ↦ (A x).adjugate i j := by
  have hadj : (fun x ↦ (A x).adjugate i j) =
      fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x; rw [Matrix.adjugate_apply]
  rw [hadj]
  refine contDiff_matrix_det fun k l ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne hkj] using hA k l

/-- Minimum of a finite nonempty family of positive numbers in `(0, 1]`. -/
private lemma exists_min_pos_le_one {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 < ε i) (h1 : ∀ i ∈ s, ε i ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ i ∈ s, ε₀ ≤ ε i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert a s ha ih =>
    obtain ⟨ε₁, hε₁0, hε₁1, hle⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    refine ⟨min (ε a) ε₁, lt_min (h0 a (Finset.mem_insert_self a s)) hε₁0,
      (min_le_right _ _).trans hε₁1, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi')

/-- Coordinate Schwartz vector field `χ ∂_j` supported by `χ`. -/
private def coordField (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (j : Fin n) :
    SchwartzVecField n :=
  ⟨fun l ↦ if l = j then χ else 0⟩

private lemma coordField_actCLM_apply (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (j : Fin n)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (coordField χ j).actCLM u =
      SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ)
        (∂_{EuclideanSpace.single j (1 : ℝ)} u) := by
  ext x
  rw [SchwartzVecField.actCLM_apply, sum_apply, Finset.sum_eq_single j]
  · simp [coordField]
  · intro l _ hlj
    have hz : (0 : EuclideanSpace ℝ (Fin n) → ℂ).HasTemperateGrowth :=
      Function.HasTemperateGrowth.const 0
    simp [coordField, hlj, SchwartzMap.smulLeftCLM_apply_apply hz]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- **Local subelliptic estimate under Hörmander's condition.**
Around every point `x₀ ∈ EuclideanSpace ℝ (Fin n)`, for a smooth Hörmander diffusion `(V₀, V)`
and infinitesimally invariant probability measure `μ`, there exist localized Schwartz vector fields
`(X, X₀_raw)`, a radius `R ∈ (0, 1]`, and a gain `ε ∈ (0, 1]` such that:
1. `∫ stratonovichAdjCLM X X₀_raw w dμ = 0` for every complex Schwartz `w` compactly supported in
   `Metric.ball x₀ R`;
2. for every real Schwartz cutoff `χ` compactly supported in `Metric.ball x₀ R`, there exists
   `C ≥ 0` such that `‖M_χ u‖_{H^ε} ≤ C * opEnergy P u` for all `u : 𝓢(E_n, ℂ)`. -/
theorem exists_local_subelliptic_hormander {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [hDiff : IsHormanderDiffusion V₀ V]
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n) (R ε : ℝ),
      0 < R ∧ R ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        HasCompactSupport (w : EuclideanSpace ℝ (Fin n) → ℂ) →
        tsupport (w : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ Metric.ball x₀ R →
        ∫ x, stratonovichAdjCLM X X₀_raw w x ∂μ = 0) ∧
      (∀ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        HasCompactSupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) →
        tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.ball x₀ R →
        ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
              (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤
            C * opEnergy (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
              (driftOfStratonovich X X₀_raw).div) u) := by
  let θ := ballCutoff x₀ 2 3 (by norm_num) (by norm_num)
  have hθ_supp : HasCompactSupport (θ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hasCompactSupport_ballCutoff _ _
  have hθ_ball : ∀ x ∈ Metric.ball x₀ (2 : ℝ), θ x = 1 := fun x hx ↦
    ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)
  let X : κ → SchwartzVecField n :=
    fun k ↦ localizeVecField θ (V k) (hDiff.contDiff_diffusion k) hθ_supp
  let X₀_raw : SchwartzVecField n := localizeVecField θ V₀ hDiff.contDiff_drift hθ_supp
  let X₀ : SchwartzVecField n := driftOfStratonovich X X₀_raw
  let P := sumOfSquaresOp X X₀ X₀.div
  obtain ⟨r, hr⟩ := hDiff.hormander x₀
  have hframe : ∀ i : Fin n, ∃ (Z : SchwartzVecField n) (ε : ℝ),
      KohnSubelliptic P Z ε ∧ Z.toVecField x₀ = EuclideanSpace.single i (1 : ℝ) := by
    intro i
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        Submodule.span ℝ ((fun W : _ → _ ↦ W x₀) '' iteratedBracketSet V₀ V r) := by
      rw [← iteratedBracketSpanAt_apply, hr]; trivial
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨c, hc_supp, hc_eq⟩ := hmem
    have hloc : ∀ W ∈ c.support, ∃ (Y : SchwartzVecField n) (ε : ℝ),
        KohnSubelliptic P Y ε ∧ ∀ x ∈ Metric.ball x₀ 2, Y.toVecField x = W x := fun W hW ↦
      exists_kohnSubelliptic_of_mem_iteratedBracketSet hDiff.contDiff_drift
        hDiff.contDiff_diffusion hθ_supp Metric.isOpen_ball hθ_ball r (hc_supp hW)
    choose Yf εf hYf hYfeq using fun W : c.support ↦ hloc W.1 W.2
    obtain ⟨ε₀, hε₀0, hε₀1, hε₀le⟩ := exists_min_pos_le_one (Finset.univ : Finset c.support) εf
      (fun W _ ↦ (hYf W).1) (fun W _ ↦ (hYf W).2.1)
    let Z : SchwartzVecField n :=
      SchwartzVecField.sum (Finset.univ : Finset c.support) fun W ↦ (Yf W).scale (c W.1)
    refine ⟨Z, ε₀, kohnSubelliptic_sum Finset.univ _ hε₀0 hε₀1 fun W _ ↦
      kohnSubelliptic_scale (c W.1) (kohnSubelliptic_mono hε₀0 (hε₀le W (Finset.mem_univ _))
        (hYf W)), ?_⟩
    rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    ext l
    change (Z.toVecField x₀) l =
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (∑ a ∈ c.support, c a • a x₀)
    rw [map_sum]
    have hproj : ∀ v : EuclideanSpace ℝ (Fin n),
        (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v = v l := fun _ ↦ rfl
    simp only [Z, SchwartzVecField.toVecField_apply_coord, SchwartzVecField.sum_comp,
      SchwartzVecField.scale_comp, sum_apply, smul_apply, smul_eq_mul, hproj]
    have hpt : ∀ W : c.support, (Yf W).comp l x₀ = W.1 x₀ l := fun W ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v l)
        (hYfeq W x₀ (Metric.mem_ball_self (by norm_num)))
    simp_rw [hpt]
    exact (Finset.sum_attach (s := c.support) (f := fun W ↦ c W * W x₀ l))
  choose Z εZ hZ hZx₀ using hframe
  obtain ⟨ε, hε0, hε1, hεle⟩ := exists_min_pos_le_one (Finset.univ : Finset (Fin n)) εZ
    (fun i _ ↦ (hZ i).1) (fun i _ ↦ (hZ i).2.1)
  have hZε : ∀ i : Fin n, KohnSubelliptic P (Z i) ε := fun i ↦
    kohnSubelliptic_mono hε0 (hεle i (Finset.mem_univ i)) (hZ i)
  let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x i j ↦ (Z i).comp j x
  have hMx₀ : M x₀ = 1 := by
    ext i j
    change (Z i).toVecField x₀ j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hZx₀ i, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hM_smooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ M x i j := fun i j ↦ (Z i).comp j |>.smooth'
  have hdet_cont : Continuous fun x ↦ (M x).det := (contDiff_matrix_det hM_smooth).continuous
  have hdet_ne0 : (M x₀).det ≠ 0 := by rw [hMx₀, Matrix.det_one]; exact one_ne_zero
  have hopen_det : IsOpen {x | (M x).det ≠ 0} := isOpen_ne_fun hdet_cont continuous_const
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hopen_det x₀ hdet_ne0
  let R : ℝ := min R₀ 1
  have hR_pos : 0 < R := lt_min hR₀_pos zero_lt_one
  have hR_le1 : R ≤ 1 := min_le_right _ _
  have hR_det : ∀ x ∈ Metric.ball x₀ R, (M x).det ≠ 0 := fun x hx ↦
    hR₀_sub (Metric.ball_subset_ball (min_le_left _ _) hx)
  refine ⟨X, X₀_raw, R, ε, hR_pos, hR_le1, hε0, hε1, ?_, ?_⟩
  · intro w hw_supp hw_sub
    exact integral_stratonovichAdjCLM_eq_zero hDiff.contDiff_drift hDiff.contDiff_diffusion
      hθ_supp Metric.isOpen_ball hθ_ball hμ hw_supp
      (hw_sub.trans (Metric.ball_subset_ball (by linarith)))
  · intro χ hχ_supp hχ_sub
    have hcoord_kohn : ∀ j : Fin n, KohnSubelliptic P (coordField χ j) ε := by
      intro j
      let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun i x ↦ χ x * (M x).adjugate j i / (M x).det
      have hg_smooth : ∀ i : Fin n, ContDiff ℝ ∞ (g i) := fun i ↦ by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x ∈ Metric.ball x₀ R
        · exact ((χ.smooth'.contDiffAt.mul
            (contDiff_matrix_adjugate hM_smooth j i).contDiffAt).div
            (contDiff_matrix_det hM_smooth).contDiffAt (hR_det x hx))
        · have hx_not : x ∈ (tsupport (χ : _ → ℝ))ᶜ := fun h ↦ hx (hχ_sub h)
          have h0 : g i =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with y hy
            simp [g, image_eq_zero_of_notMem_tsupport hy]
          exact contDiffAt_const.congr_of_eventuallyEq h0
      have hg_supp : ∀ i : Fin n, HasCompactSupport (g i) := fun i ↦
        hχ_supp.mono fun x hx ↦ by
          intro h0; exact hx (by simp [g, h0])
      let a : Fin n → 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
        fun i ↦ (hg_supp i).toSchwartzMap (hg_smooth i)
      have hcoord_eq : coordField χ j =
          SchwartzVecField.sum Finset.univ fun i ↦ (Z i).smul (a i) := by
        ext l x
        simp only [coordField, SchwartzVecField.sum_comp, SchwartzVecField.smul_comp, sum_apply,
          SchwartzMap.smulLeftCLM_apply_apply (a _).hasTemperateGrowth, smul_eq_mul]
        by_cases hx : x ∈ Metric.ball x₀ R
        · have hd : (M x).det ≠ 0 := hR_det x hx
          have hmul : ∑ i : Fin n, (M x).adjugate j i * M x i l =
              (M x).det * (if j = l then (1 : ℝ) else 0) := by
            have := congrFun (congrFun (Matrix.adjugate_mul (M x)) j) l
            simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using this
          have hsum_eq : ∑ i : Fin n, a i x * (Z i).comp l x =
              χ x / (M x).det * ∑ i : Fin n, (M x).adjugate j i * M x i l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (χ x * (M x).adjugate j i / (M x).det) * M x i l = _
            ring
          rw [hsum_eq, hmul]
          by_cases hlj : l = j
          · subst hlj; simp [div_mul_cancel₀ _ hd]
          · simp [hlj, Ne.symm hlj]
        · have hx0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ_sub h)
          have hterm0 : ∀ i : Fin n, a i x * (Z i).comp l x = 0 := fun i ↦ by
            change (χ x * (M x).adjugate j i / (M x).det) * (Z i).comp l x = 0
            rw [hx0, zero_mul, zero_div, zero_mul]
          simp only [hterm0, Finset.sum_const_zero]
          split_ifs <;> simp [hx0]
      rw [hcoord_eq]
      exact kohnSubelliptic_sum Finset.univ _ hε0 hε1 fun i _ ↦ kohnSubelliptic_smul (a i) (hZε i)
    choose Ccoord hCcoord0 hCcoord using fun j : Fin n ↦ (hcoord_kohn j).2.2
    choose Cdχ hCdχ0 hCdχ using fun j : Fin n ↦
      exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε - 1)
        (realToComplex (∂_{EuclideanSpace.single j (1 : ℝ)} χ))
    obtain ⟨Cχ, hCχ0, hCχ⟩ :=
      exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (ε - 1) (realToComplex χ)
    let K : ℝ := Cχ ^ 2 + (2 * π) ^ (-2 : ℤ) * ∑ j : Fin n, (Ccoord j + Cdχ j) ^ 2
    have hK0 : 0 ≤ K := by positivity
    refine ⟨√K, Real.sqrt_nonneg _, fun u ↦ ?_⟩
    have hR0 := opEnergy_nonneg P u
    have hnu : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2 u‖ ≤ opEnergy P u :=
      (norm_toBesselPotentialSpaceCLM_mono (by linarith) u).trans (norm_zero_le_opEnergy P u)
    have h0 : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
        (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤ Cχ * opEnergy P u :=
      (hCχ u).trans (mul_le_mul_of_nonneg_left hnu hCχ0)
    have hj : ∀ j : Fin n,
        ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
          (∂_{EuclideanSpace.single j (1 : ℝ)}
            (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u))‖ ≤
          (Ccoord j + Cdχ j) * opEnergy P u := fun j ↦ by
      rw [lineDerivOp_smulLeftCLM_schwartz, lineDerivOp_realToComplex,
        ← coordField_actCLM_apply χ j u, map_add, add_mul]
      refine (norm_add_le _ _).trans ?_
      rw [add_comm]
      exact add_le_add (hCcoord j u)
        ((hCdχ j u).trans (mul_le_mul_of_nonneg_left hnu (hCdχ0 j)))
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
        (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ^ 2 ≤
        K * opEnergy P u ^ 2 := by
      rw [norm_toBesselPotentialSpaceCLM_sq_eq_sum_lineDerivOp ε]
      have h0sq : ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ^ 2 ≤
          Cχ ^ 2 * opEnergy P u ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h0 2
      have hjsq : ∑ j : Fin n,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
            (∂_{EuclideanSpace.single j (1 : ℝ)}
              (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u))‖ ^ 2 ≤
          (∑ j : Fin n, (Ccoord j + Cdχ j) ^ 2) * opEnergy P u ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hj j) 2
      have hpi_nn : (0 : ℝ) ≤ (2 * π) ^ (-2 : ℤ) := by positivity
      calc ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
              (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ^ 2 +
            (2 * π) ^ (-2 : ℤ) * ∑ j : Fin n,
              ‖SchwartzMap.toBesselPotentialSpaceCLM (ε - 1) 2
                (∂_{EuclideanSpace.single j (1 : ℝ)}
                  (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u))‖ ^ 2
          ≤ Cχ ^ 2 * opEnergy P u ^ 2 +
              (2 * π) ^ (-2 : ℤ) *
                ((∑ j : Fin n, (Ccoord j + Cdχ j) ^ 2) * opEnergy P u ^ 2) :=
            add_le_add h0sq (mul_le_mul_of_nonneg_left hjsq hpi_nn)
        _ = K * opEnergy P u ^ 2 := by dsimp only [K]; ring
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0, Real.sqrt_sq hR0] at hrt
    exact hrt

end ProbabilityTheory
