module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Correlated Multivariate Wiener Measure on Path Space

This module constructs the correlated `d`-dimensional Wiener probability measure
`PaperLib.ProbabilityTheory.multivariateWienerMeasure` on
`C(unitInterval, EuclideanSpace ℝ (Fin d))` for any positive semidefinite covariance matrix
`S : Matrix (Fin d) (Fin d) ℝ` and establishes its linear-combination Gaussian characterization,
pushforward factorization from independent copies of `stdWienerMeasure`, single-time marginals,
almost-sure initial vanishing, and positive-definite scalar rescaling.

## Main declarations

* `PaperLib.ProbabilityTheory.posDef_smul_of_posDef`: positive scalar rescaling preserves
  `Matrix.PosDef`.
* `PaperLib.ProbabilityTheory.wienerCorrelateMap`,
  `PaperLib.ProbabilityTheory.wienerCorrelateMap_def`,
  `PaperLib.ProbabilityTheory.wienerCorrelateMap_apply`,
  `PaperLib.ProbabilityTheory.wienerCorrelateMap_coord`,
  `PaperLib.ProbabilityTheory.wienerCorrelateMap_zero_left`,
  `PaperLib.ProbabilityTheory.wienerCorrelateMap_zero_right`,
  `PaperLib.ProbabilityTheory.continuous_wienerCorrelateMap`,
  `PaperLib.ProbabilityTheory.measurable_wienerCorrelateMap`: continuous pathwise linear
  correlation map from `Fin d → C(unitInterval, ℝ)` to
  `C(unitInterval, EuclideanSpace ℝ (Fin d))`.
* `PaperLib.ProbabilityTheory.stdMultiWienerMeasure01`,
  `PaperLib.ProbabilityTheory.stdMultiWienerMeasure01_def`,
  `PaperLib.ProbabilityTheory.coe_stdMultiWienerMeasure01`: finite product of `d` independent
  copies of `stdWienerMeasure`.
* `PaperLib.ProbabilityTheory.existsUnique_multivariateWienerMeasure`,
  `PaperLib.ProbabilityTheory.multivariateWienerMeasure`,
  `PaperLib.ProbabilityTheory.multivariateWienerMeasure_def`,
  `PaperLib.ProbabilityTheory.map_wienerCorrelateMap_stdMultiWienerMeasure01`,
  `PaperLib.ProbabilityTheory.multivariateWienerMeasure_eq_map_sqrt`,
  `PaperLib.ProbabilityTheory.multivariateWienerMeasure_zero`,
  `PaperLib.ProbabilityTheory.sum_min_inner_toEuclideanLin_nonneg`,
  `PaperLib.ProbabilityTheory.hasLaw_sum_inner_eval_multivariateWienerMeasure`,
  `PaperLib.ProbabilityTheory.map_eval_multivariateWienerMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_eval_multivariateWienerMeasure`,
  `PaperLib.ProbabilityTheory.ae_eval_zero_multivariateWienerMeasure`: existence, uniqueness,
  finite linear-combination laws, and single-time Gaussian marginals of
  `multivariateWienerMeasure S hS`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

section FlattenHelpers

/-- Flatten a finite time-indexed family of Euclidean vectors into a single Euclidean vector. -/
private def finsetFlatten {d : ℕ} (I : Finset unitInterval)
    (y : I → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (I × Fin d) :=
  toLp 2 fun p : I × Fin d ↦ y p.1 p.2

private def finsetUnflatten {d : ℕ} (I : Finset unitInterval)
    (z : EuclideanSpace ℝ (I × Fin d)) (t : I) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun a : Fin d ↦ z (t, a)

private lemma continuous_finsetFlatten {d : ℕ} (I : Finset unitInterval) :
    Continuous (finsetFlatten (d := d) I) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp (continuous_apply p.1))

private lemma continuous_finsetUnflatten {d : ℕ} (I : Finset unitInterval) :
    Continuous (finsetUnflatten (d := d) I) :=
  continuous_pi fun t ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a ↦ (EuclideanSpace.proj (𝕜 := ℝ) (t, a)).continuous)

private lemma finsetUnflatten_comp_finsetFlatten {d : ℕ} (I : Finset unitInterval) :
    finsetUnflatten (d := d) I ∘ finsetFlatten I = id := by
  ext y t a; simp [finsetFlatten, finsetUnflatten]

private lemma inner_finsetFlatten {d : ℕ} (I : Finset unitInterval)
    (y : I → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (I × Fin d)) :
    ⟪finsetFlatten I y, z⟫ = ∑ t : I, ⟪y t, finsetUnflatten I z t⟫ := by
  simp only [finsetFlatten, finsetUnflatten, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Fintype.sum_prod_type fun p : I × Fin d ↦ z p * y p.1 p.2

end FlattenHelpers

/-! ### Positive-Definite Matrix Scaling and Correlated Multivariate Wiener Measure -/

section MultivariateWienerMeasure

/-- Scaling a positive-definite real matrix `S` by `c > 0` preserves positive definiteness. -/
theorem posDef_smul_of_posDef {ι : Type*} {S : Matrix ι ι ℝ} {c : ℝ}
    (hS : S.PosDef) (hc : 0 < c) : (c • S).PosDef := hS.smul hc

/-- Linear path-correlation map sending `w : Fin d → C(unitInterval, ℝ)` to
`t ↦ A.toEuclideanLin (WithLp.toLp 2 fun j ↦ w j t)` in `C(unitInterval, EuclideanSpace ℝ (Fin d))`.
-/
def wienerCorrelateMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → C(unitInterval, ℝ)) : C(unitInterval, EuclideanSpace ℝ (Fin d)) where
  toFun t := A.toEuclideanLin (toLp 2 fun j ↦ w j t)
  continuous_toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (w j).continuous))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.wienerCorrelateMap`. -/
theorem wienerCorrelateMap_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → C(unitInterval, ℝ)) :
    ⇑(wienerCorrelateMap A w) = fun t : unitInterval ↦
      A.toEuclideanLin (toLp 2 fun j ↦ w j t) := by rfl

@[simp, grind =]
theorem wienerCorrelateMap_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval) :
    wienerCorrelateMap A w t = A.toEuclideanLin (toLp 2 fun j ↦ w j t) := by rfl

/-- Coordinatewise formula for `PaperLib.ProbabilityTheory.wienerCorrelateMap A w t` at
`i : Fin d`. -/
theorem wienerCorrelateMap_coord {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → C(unitInterval, ℝ)) (t : unitInterval) (i : Fin d) :
    wienerCorrelateMap A w t i = ∑ j : Fin d, A i j * w j t := by
  simp [wienerCorrelateMap_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem wienerCorrelateMap_zero_left {d : ℕ} (w : Fin d → C(unitInterval, ℝ)) :
    wienerCorrelateMap (0 : Matrix (Fin d) (Fin d) ℝ) w = 0 := by
  ext t i; rw [wienerCorrelateMap_coord]; simp

@[simp, grind =]
theorem wienerCorrelateMap_zero_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    wienerCorrelateMap A 0 = 0 := by
  ext t i; rw [wienerCorrelateMap_coord]; simp

/-- `wienerCorrelateMap A` is continuous for the compact-open topologies. -/
@[fun_prop]
theorem continuous_wienerCorrelateMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (wienerCorrelateMap A) := by
  let colVec (j : Fin d) : EuclideanSpace ℝ (Fin d) := toLp 2 fun i ↦ A i j
  let term (j : Fin d) (f : C(unitInterval, ℝ)) : C(unitInterval, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun t ↦ f t • colVec j, f.continuous.smul continuous_const⟩
  have hlip (j : Fin d) : LipschitzWith (‖colVec j‖₊) (term j) :=
    LipschitzWith.of_dist_le_mul fun f g ↦ (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ by
      change ‖f t • colVec j - g t • colVec j‖ ≤ (‖colVec j‖₊ : ℝ) * dist f g
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, coe_nnNorm, mul_comm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) (norm_nonneg _)
  have hsum : wienerCorrelateMap A = fun w ↦ ∑ j : Fin d, term j (w j) := by
    ext w t i; rw [wienerCorrelateMap_coord, ContinuousMap.coe_sum, Finset.sum_apply]
    simp [term, colVec, mul_comm]
  rw [hsum]
  exact continuous_finsetSum _ fun j _ ↦ (hlip j).continuous.comp (continuous_apply j)

/-- `wienerCorrelateMap A` is Borel measurable into `C(unitInterval, EuclideanSpace ℝ (Fin d))`. -/
@[fun_prop]
theorem measurable_wienerCorrelateMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (wienerCorrelateMap A) := (continuous_wienerCorrelateMap A).measurable

/-- Standard uncorrelated `d`-dimensional Wiener probability measure on
`Fin d → C(unitInterval, ℝ)`, defined as the finite product of `d` copies of `stdWienerMeasure`. -/
def stdMultiWienerMeasure01 (d : ℕ) : ProbabilityMeasure (Fin d → C(unitInterval, ℝ)) :=
  ⟨Measure.pi fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)), inferInstance⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.stdMultiWienerMeasure01`. -/
theorem stdMultiWienerMeasure01_def (d : ℕ) :
    stdMultiWienerMeasure01 d =
      ⟨Measure.pi fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)),
        inferInstance⟩ := by rfl

@[simp, grind =]
theorem coe_stdMultiWienerMeasure01 (d : ℕ) :
    (stdMultiWienerMeasure01 d : Measure (Fin d → C(unitInterval, ℝ))) =
      Measure.pi fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by rfl

private lemma hasLaw_finsetSum_gaussianReal {ι Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Y : ι → Ω₀ → ℝ} {v : ι → ℝ≥0}
    (hind : iIndepFun Y μ) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 (v i)) μ) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, Y i ω) (gaussianReal 0 (∑ i ∈ s, v i)) μ := by
  refine ⟨Finset.aemeasurable_fun_sum s fun i _ ↦ (hlaw i).aemeasurable, Measure.ext_of_charFun ?_⟩
  ext t
  have hprod := congrFun ((hind.restrict s).charFun_map_fun_finsetSum_eq_prod
    fun i _ ↦ (hlaw i).aemeasurable) t
  simp only [Finset.prod_apply] at hprod
  have hterm (i : ι) : charFun (μ.map (Y i)) t = Complex.exp (-((v i : ℝ) * t ^ 2 : ℂ) / 2) := by
    rw [(hlaw i).map_eq, charFun_gaussianReal]; simp [neg_div]
  rw [hprod, charFun_gaussianReal]; simp_rw [hterm, ← Complex.exp_sum]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sum, Complex.ofReal_sum,
    Finset.sum_mul, neg_div, Finset.sum_div, Finset.sum_neg_distrib]

private lemma quadForm_wienerCorrelateMap_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (I : Finset unitInterval) (u : I → EuclideanSpace ℝ (Fin d)) :
    (∑ k : Fin d, (fun s : I ↦ (Aᵀ.mulVec (u s).ofLp) k) ⬝ᵥ
        (wienerCovMatrix 1 I).mulVec (fun t : I ↦ (Aᵀ.mulVec (u t).ofLp) k)) =
      ∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, (A * Aᵀ).toEuclideanLin (u t)⟫ := by
  have h1 (k : Fin d) :
      (fun s : I ↦ (Aᵀ.mulVec (u s).ofLp) k) ⬝ᵥ
          (wienerCovMatrix 1 I).mulVec (fun t : I ↦ (Aᵀ.mulVec (u t).ofLp) k) =
        ∑ s : I, ∑ t : I,
          min (s.1 : ℝ) (t.1 : ℝ) * ((Aᵀ.mulVec (u s).ofLp) k * (Aᵀ.mulVec (u t).ofLp) k) := by
    simp only [dotProduct, Matrix.mulVec, wienerCovMatrix_apply, NNReal.coe_one, one_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ k : Fin d, (∑ i : Fin d, A i k * (u s).ofLp i) * (∑ j : Fin d, A j k * (u t).ofLp j)
      = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, A i k * A j k * (u t).ofLp j * (u s).ofLp i := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, A i k * A j k) * (u t).ofLp j * (u s).ofLp i := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [Finset.sum_mul]
    _ = ⟪u s, (A * Aᵀ).toEuclideanLin (u t)⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-- For positive semidefinite `S : Matrix (Fin d) (Fin d) ℝ`, the Wiener quadratic form
`∑ s : I, ∑ t : I, min s t * ⟪u s, S.toEuclideanLin (u t)⟫` is nonnegative. -/
theorem sum_min_inner_toEuclideanLin_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (I : Finset unitInterval) (u : I → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, S.toEuclideanLin (u t)⟫ := by
  rw [← hS.sqrt_mul_transpose_sqrt, ← quadForm_wienerCorrelateMap_eq (CFC.sqrt S) I u]
  exact Finset.sum_nonneg fun _ _ ↦ (posSemidef_wienerCovMatrix 1 I).dotProduct_mulVec_nonneg _

private lemma hasLaw_sum_inner_wienerCorrelateMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hA : A * Aᵀ = S)
    (I : Finset unitInterval) (u : I → EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ ∑ t : I, ⟪γ t.1, u t⟫)
      (gaussianReal 0
        (∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, S.toEuclideanLin (u t)⟫).toNNReal)
      ((stdMultiWienerMeasure01 d).map (wienerCorrelateMap A)) := by
  let L : C(unitInterval, EuclideanSpace ℝ (Fin d)) → ℝ := fun γ ↦ ∑ t : I, ⟪γ t.1, u t⟫
  have hL_meas : Measurable L := Finset.measurable_sum _ fun t _ ↦
    (continuous_id.inner continuous_const).measurable.comp (ContinuousMap.measurable_eval t.1)
  let v (k : Fin d) : EuclideanSpace ℝ I := toLp 2 fun t : I ↦ (Aᵀ.mulVec (u t).ofLp) k
  let q (k : Fin d) : ℝ≥0 := ⟨(v k).ofLp ⬝ᵥ (wienerCovMatrix 1 I).mulVec (v k).ofLp,
    (posSemidef_wienerCovMatrix 1 I).dotProduct_mulVec_nonneg (v k).ofLp⟩
  let g (k : Fin d) (γ₀ : C(unitInterval, ℝ)) : ℝ := ∑ t : I, (v k).ofLp t * γ₀ t.1
  have hg_meas (k : Fin d) : Measurable (g k) :=
    Finset.measurable_sum _ fun t _ ↦ (ContinuousMap.measurable_eval t.1).const_mul _
  let Y (k : Fin d) (w : Fin d → C(unitInterval, ℝ)) : ℝ := g k (w k)
  have hY_indep : iIndepFun Y (stdMultiWienerMeasure01 d) :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp g hg_meas
  have hY_law (k : Fin d) : HasLaw (Y k) (gaussianReal 0 (q k)) (stdMultiWienerMeasure01 d) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) k
    have hfdd : HasLaw (fun γ₀ : C(unitInterval, ℝ) ↦ toLp 2 (ContinuousMap.evalFinset I γ₀))
        (multivariateGaussian 0 (wienerCovMatrix 1 I))
        (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
      ⟨(PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
          (ContinuousMap.measurable_evalFinset I).aemeasurable, by
        change (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          (toLp 2 ∘ ContinuousMap.evalFinset I) = _
        rw [← Measure.map_map (PiLp.continuous_toLp 2 _).measurable
          (ContinuousMap.measurable_evalFinset I), map_evalFinset_wienerMeasure,
          map_toLp_wienerFDD]⟩
    have hinner := hasLaw_inner_right_multivariateGaussian (posSemidef_wienerCovMatrix 1 I)
      hfdd (v k)
    rw [inner_zero_left] at hinner
    have hg_eq : g k = fun γ₀ : C(unitInterval, ℝ) ↦
        ⟪toLp 2 (ContinuousMap.evalFinset I γ₀), v k⟫ := by ext γ₀; simp [g, PiLp.inner_apply]
    have hgk : HasLaw (g k) (gaussianReal 0 (q k))
        (stdWienerMeasure : Measure C(unitInterval, ℝ)) := hg_eq ▸ hinner
    exact ⟨(hg_meas k).comp_aemeasurable (measurable_pi_apply k).aemeasurable, by
      change (Measure.pi fun _ : Fin d ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))).map
        (g k ∘ Function.eval (β := fun _ : Fin d ↦ C(unitInterval, ℝ)) k) = _
      rw [← Measure.map_map (hg_meas k) (measurable_pi_apply k), hmp.map_eq, hgk.map_eq]⟩
  have hsum_law := hasLaw_finsetSum_gaussianReal hY_indep hY_law Finset.univ
  have hcomp_eq : L ∘ wienerCorrelateMap A = fun w ↦ ∑ k : Fin d, Y k w := by
    ext w; dsimp only [Function.comp_apply, L, Y, g, v]
    simp_rw [wienerCorrelateMap_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ t : I, ∑ i : Fin d, (u t).ofLp i * ∑ k : Fin d, A i k * w k t.1
        = ∑ t : I, ∑ k : Fin d, (∑ i : Fin d, A i k * (u t).ofLp i) * w k t.1 := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k : Fin d, ∑ t : I, (∑ i : Fin d, A i k * (u t).ofLp i) * w k t.1 := Finset.sum_comm
  have hq_sum : ∑ k : Fin d, q k =
      (∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, S.toEuclideanLin (u t)⟫).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, Real.coe_toNNReal _ (sum_min_inner_toEuclideanLin_nonneg hS I u), ← hA,
      ← quadForm_wienerCorrelateMap_eq A I u]; rfl
  refine ⟨hL_meas.aemeasurable, ?_⟩
  change (((stdMultiWienerMeasure01 d : Measure _).map (wienerCorrelateMap A)).map L) = _
  rw [Measure.map_map hL_meas (measurable_wienerCorrelateMap A), hcomp_eq, hsum_law.map_eq, hq_sum]

private lemma eq_of_forall_map_sum_inner_eval_eq {d : ℕ}
    {W₁ W₂ : ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin d))}
    (h : ∀ (I : Finset unitInterval) (u : I → EuclideanSpace ℝ (Fin d)),
      (W₁ : Measure C(unitInterval, EuclideanSpace ℝ (Fin d))).map
        (fun γ ↦ ∑ t : I, ⟪γ t.1, u t⟫) =
      (W₂ : Measure C(unitInterval, EuclideanSpace ℝ (Fin d))).map
        (fun γ ↦ ∑ t : I, ⟪γ t.1, u t⟫)) : W₁ = W₂ := by
  rw [ProbabilityMeasure.eq_iff_forall_finset_map_evalFinset_eq]; intro I
  apply ProbabilityMeasure.toMeasure_injective
  have hφ_c := continuous_finsetFlatten (d := d) I
  have hψ_c := continuous_finsetUnflatten (d := d) I
  let m₁ : Measure C(unitInterval, EuclideanSpace ℝ (Fin d)) := W₁
  let m₂ : Measure C(unitInterval, EuclideanSpace ℝ (Fin d)) := W₂
  have hmap : (m₁.map (ContinuousMap.evalFinset I)).map (finsetFlatten I) =
      (m₂.map (ContinuousMap.evalFinset I)).map (finsetFlatten I) := by
    refine Measure.ext_of_charFun ?_; ext z
    have hfz : Measurable fun x : I → EuclideanSpace ℝ (Fin d) ↦ ⟪finsetFlatten I x, z⟫ :=
      (hφ_c.inner continuous_const).measurable
    have hcf (m : Measure C(unitInterval, EuclideanSpace ℝ (Fin d))) :
        charFun ((m.map (ContinuousMap.evalFinset I)).map (finsetFlatten I)) z =
          charFun (m.map (fun γ ↦ ∑ t : I, ⟪γ t.1, finsetUnflatten I z t⟫)) 1 := by
      rw [charFun_map_eq_charFun_map_inner_one hφ_c.measurable.aemeasurable z,
        Measure.map_map hfz (ContinuousMap.measurable_evalFinset I)]
      congr 2; ext γ
      simpa [ContinuousMap.evalFinset_apply] using
        inner_finsetFlatten I (ContinuousMap.evalFinset I γ) z
    rw [hcf m₁, hcf m₂, h I (finsetUnflatten I z)]
  calc m₁.map (ContinuousMap.evalFinset I)
      = ((m₁.map (ContinuousMap.evalFinset I)).map (finsetFlatten I)).map (finsetUnflatten I) := by
        rw [Measure.map_map hψ_c.measurable hφ_c.measurable, finsetUnflatten_comp_finsetFlatten,
          Measure.map_id]
    _ = ((m₂.map (ContinuousMap.evalFinset I)).map (finsetFlatten I)).map (finsetUnflatten I) := by
        rw [hmap]
    _ = m₂.map (ContinuousMap.evalFinset I) := by
        rw [Measure.map_map hψ_c.measurable hφ_c.measurable, finsetUnflatten_comp_finsetFlatten,
          Measure.map_id]

/-- **Existence and uniqueness of correlated `d`-dimensional Wiener probability measure.** -/
theorem existsUnique_multivariateWienerMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) :
    ∃! W : ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin d)),
      ∀ (I : Finset unitInterval) (u : I → EuclideanSpace ℝ (Fin d)),
        HasLaw (fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ ∑ t : I, ⟪γ t.1, u t⟫)
          (gaussianReal 0
            (∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, S.toEuclideanLin (u t)⟫).toNNReal)
          W := by
  refine ⟨(stdMultiWienerMeasure01 d).map (wienerCorrelateMap (CFC.sqrt S)),
    fun I u ↦ hasLaw_sum_inner_wienerCorrelateMap (CFC.sqrt S) hS hS.sqrt_mul_transpose_sqrt I u,
    fun W' hW' ↦ eq_of_forall_map_sum_inner_eval_eq fun I u ↦ ?_⟩
  exact (hW' I u).map_eq.trans
    (hasLaw_sum_inner_wienerCorrelateMap (CFC.sqrt S) hS hS.sqrt_mul_transpose_sqrt I u).map_eq.symm

/-- Centered correlated `d`-dimensional Wiener probability measure on
`C(unitInterval, EuclideanSpace ℝ (Fin d))` with positive semidefinite covariance matrix `S`. -/
def multivariateWienerMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin d)) :=
  (existsUnique_multivariateWienerMeasure S hS).choose

/-- Definitional expansion of `PaperLib.ProbabilityTheory.multivariateWienerMeasure`. -/
theorem multivariateWienerMeasure_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    multivariateWienerMeasure S hS = (existsUnique_multivariateWienerMeasure S hS).choose := by rfl

/-- Under `multivariateWienerMeasure S hS`, `γ ↦ ∑ t : I, ⟪γ t.1, u t⟫` has centered Gaussian law
of variance `∑ s : I, ∑ t : I, min s t * ⟪u s, S.toEuclideanLin (u t)⟫`. -/
theorem hasLaw_sum_inner_eval_multivariateWienerMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (I : Finset unitInterval) (u : I → EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ ∑ t : I, ⟪γ t.1, u t⟫)
      (gaussianReal 0
        (∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, S.toEuclideanLin (u t)⟫).toNNReal)
      (multivariateWienerMeasure S hS) :=
  (existsUnique_multivariateWienerMeasure S hS).choose_spec.1 I u

/-- Pushing `stdMultiWienerMeasure01 d` forward along `wienerCorrelateMap A` for `A * Aᵀ = S`
yields `multivariateWienerMeasure S hS`. -/
theorem map_wienerCorrelateMap_stdMultiWienerMeasure01 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hA : A * Aᵀ = S) :
    (stdMultiWienerMeasure01 d).map (wienerCorrelateMap A) = multivariateWienerMeasure S hS :=
  (existsUnique_multivariateWienerMeasure S hS).choose_spec.2 _
    fun I u ↦ hasLaw_sum_inner_wienerCorrelateMap A hS hA I u

/-- Representation of `multivariateWienerMeasure S hS` via `wienerCorrelateMap (CFC.sqrt S)`. -/
theorem multivariateWienerMeasure_eq_map_sqrt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) :
    multivariateWienerMeasure S hS =
      (stdMultiWienerMeasure01 d).map (wienerCorrelateMap (CFC.sqrt S)) :=
  (map_wienerCorrelateMap_stdMultiWienerMeasure01 (CFC.sqrt S) hS hS.sqrt_mul_transpose_sqrt).symm

/-- At the zero covariance matrix, `multivariateWienerMeasure 0` is the Dirac probability measure
at the zero path. -/
@[simp, grind =]
theorem multivariateWienerMeasure_zero (d : ℕ) :
    multivariateWienerMeasure (0 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.zero =
      ⟨Measure.dirac 0, inferInstance⟩ := by
  refine (map_wienerCorrelateMap_stdMultiWienerMeasure01 0 Matrix.PosSemidef.zero
    (by simp)).symm.trans (ProbabilityMeasure.toMeasure_injective ?_)
  change (stdMultiWienerMeasure01 d : Measure _).map
    (wienerCorrelateMap (0 : Matrix (Fin d) (Fin d) ℝ)) = Measure.dirac 0
  rw [funext wienerCorrelateMap_zero_left, Measure.map_const, measure_univ, one_smul]

/-- Single-time marginal pushforward of `multivariateWienerMeasure S hS` at `t : unitInterval` is
`multivariateGaussian 0 ((t : ℝ) • S)`. -/
theorem map_eval_multivariateWienerMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (t : unitInterval) :
    (multivariateWienerMeasure S hS : Measure C(unitInterval, EuclideanSpace ℝ (Fin d))).map
      (fun γ ↦ γ t) = multivariateGaussian 0 ((t : ℝ) • S) := by
  refine Measure.ext_of_charFun ?_; ext ξ
  rw [charFun_map_eq_charFun_map_inner_one (ContinuousMap.measurable_eval t).aemeasurable ξ]
  have hlaw := hasLaw_sum_inner_eval_multivariateWienerMeasure S hS {t} (fun _ ↦ ξ)
  have hcomp : (fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ ⟪γ t, ξ⟫) =
      fun γ ↦ ∑ s : ({t} : Finset unitInterval), ⟪γ s.1, ξ⟫ := by ext γ; simp
  have hv_nn : 0 ≤ (t : ℝ) * ⟪ξ, S.toEuclideanLin ξ⟫ := mul_nonneg t.2.1 (by
    simpa [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
      hS.dotProduct_mulVec_nonneg ξ.ofLp)
  have hv_eq : (∑ s : ({t} : Finset unitInterval), ∑ r : ({t} : Finset unitInterval),
      min (s.1 : ℝ) (r.1 : ℝ) * ⟪ξ, S.toEuclideanLin ξ⟫).toNNReal =
      ((t : ℝ) * ⟪ξ, S.toEuclideanLin ξ⟫).toNNReal := by simp
  rw [hcomp, hlaw.map_eq, hv_eq, charFun_gaussianReal, charFun_multivariateGaussian (hS.smul t.2.1)]
  have hdot : ξ.ofLp ⬝ᵥ ((t : ℝ) • S).mulVec ξ.ofLp = (t : ℝ) * ⟪ξ, S.toEuclideanLin ξ⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Real.coe_toNNReal _ hv_nn, hdot]; simp

/-- Under `multivariateWienerMeasure S hS`, point evaluation `γ ↦ γ t` at `t : unitInterval` has law
`multivariateGaussian 0 ((t : ℝ) • S)`. -/
theorem hasLaw_eval_multivariateWienerMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (t : unitInterval) :
    HasLaw (fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ γ t)
      (multivariateGaussian 0 ((t : ℝ) • S)) (multivariateWienerMeasure S hS) :=
  ⟨(ContinuousMap.measurable_eval t).aemeasurable, map_eval_multivariateWienerMeasure S hS t⟩

/-- Almost every path under `multivariateWienerMeasure S hS` vanishes at time `0`. -/
theorem ae_eval_zero_multivariateWienerMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) :
    ∀ᵐ γ ∂(multivariateWienerMeasure S hS : Measure C(unitInterval, EuclideanSpace ℝ (Fin d))),
      γ 0 = 0 := by
  have hmap := map_eval_multivariateWienerMeasure S hS 0
  rw [show (((0 : unitInterval) : ℝ) • S) = 0 by simp,
    show multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 0 = Measure.dirac 0 by
      simp [multivariateGaussian]] at hmap
  rw [ae_iff]
  change (multivariateWienerMeasure S hS : Measure C(unitInterval, EuclideanSpace ℝ (Fin d)))
    ((fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ γ 0) ⁻¹'
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) = 0
  rw [← Measure.map_apply (ContinuousMap.measurable_eval 0) (measurableSet_singleton 0).compl,
    hmap, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]; simp

end MultivariateWienerMeasure

end PaperLib.ProbabilityTheory
