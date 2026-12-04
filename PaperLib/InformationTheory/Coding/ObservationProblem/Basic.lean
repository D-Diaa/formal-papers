module

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Observation Systems, Bernoulli–Gaussian Measures, and Lasso Optimization

Formalization of finite-dimensional linear observation systems $\bm{y} = \bm{A}\bm{s} + \bm{n}$,
Bernoulli–Gaussian signal distributions, additive white Gaussian noise measures, induced
observation and joint signal–observation laws with finite moments, convexity and
non-differentiability of the coordinate $\ell_1$ norm on `EuclideanSpace ℝ ι`, and the Lasso
optimization problem with coercivity, global minimizer existence, and non-differentiability at
vectors with zero coordinates, proved under standard Lean axioms.

## Main declarations

- **Coordinate $\ell_1$ norm properties**: `EuclideanSpace.convexOn_l1Norm` and
  `EuclideanSpace.not_differentiableAt_l1Norm_of_eq_zero`.
- **Linear observation system**: `InformationTheory.ObservationProblem`,
  `InformationTheory.ObservationProblem.ofSignalNoise`, `@[simp]` projection lemmas
  `InformationTheory.ObservationProblem.ofSignalNoise_A`,
  `InformationTheory.ObservationProblem.ofSignalNoise_s`,
  `InformationTheory.ObservationProblem.ofSignalNoise_noise`,
  `InformationTheory.ObservationProblem.ofSignalNoise_y`, and
  `InformationTheory.ObservationProblem.y_sub_eq_noise`.
- **Bernoulli–Gaussian and multivariate Gaussian measures**:
  `InformationTheory.bernoulliCoordMeasure`, `InformationTheory.bernoulliCoordMeasure_def`,
  `InformationTheory.bernoulliCoordMeasure_zero`, `InformationTheory.bernoulliCoordMeasure_one`,
  `InformationTheory.bernoulliCoordMeasure_eq_add`,
  `InformationTheory.isProbabilityMeasure_bernoulliCoordMeasure`,
  `InformationTheory.instIsFiniteMeasureBernoulliCoordMeasure`,
  `InformationTheory.memLp_id_bernoulliCoordMeasure`,
  `InformationTheory.bernoulliGaussianMeasure`, `InformationTheory.bernoulliGaussianMeasure_def`,
  `InformationTheory.bernoulliGaussianMeasure_one`,
  `InformationTheory.isProbabilityMeasure_bernoulliGaussianMeasure`,
  `InformationTheory.instIsFiniteMeasureBernoulliGaussianMeasure`,
  `InformationTheory.memLp_id_bernoulliGaussianMeasure`,
  `InformationTheory.noiseMeasure`, `InformationTheory.noiseMeasure_def`,
  `InformationTheory.noiseMeasure_one`, `InformationTheory.instIsProbabilityMeasureNoiseMeasure`,
  `InformationTheory.integral_id_noiseMeasure`, `InformationTheory.covarianceBilin_noiseMeasure`,
  `InformationTheory.memLp_id_noiseMeasure`, `InformationTheory.observationMeasure`,
  `InformationTheory.observationMeasure_def`,
  `InformationTheory.isProbabilityMeasure_observationMeasure`,
  `InformationTheory.map_ofSignalNoise_y_eq_observationMeasure`,
  `InformationTheory.signalObservationMeasure`, `InformationTheory.signalObservationMeasure_def`,
  `InformationTheory.isProbabilityMeasure_signalObservationMeasure`,
  `InformationTheory.memLp_fst_signalObservationMeasure`, and
  `InformationTheory.memLp_snd_signalObservationMeasure`.
- **Lasso optimization problem**: `InformationTheory.LassoProblem`,
  `InformationTheory.LassoProblem.ofObservation`,
  `InformationTheory.LassoProblem.ofObservation_A`,
  `InformationTheory.LassoProblem.ofObservation_y`,
  `InformationTheory.LassoProblem.ofObservation_lam`, `InformationTheory.lassoObj`,
  `InformationTheory.lassoObj_def`, `InformationTheory.lassoObj_nonneg`,
  `InformationTheory.continuous_lassoObj`, `InformationTheory.IsLassoMinimizer`,
  `InformationTheory.isLassoMinimizer_def`, `InformationTheory.isLassoMinimizer_iff`,
  `InformationTheory.convexOn_lassoObj`, `InformationTheory.mul_norm_le_lassoObj`,
  `InformationTheory.tendsto_lassoObj_cocompact`, `InformationTheory.exists_isLassoMinimizer`,
  `InformationTheory.not_differentiableAt_lassoObj_of_eq_zero`, and
  `InformationTheory.exists_observation_and_lasso_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Coordinate $\ell_1$ Norm Convexity and Non-Differentiability -/

namespace EuclideanSpace

/-- Convexity of `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ ι`. -/
theorem convexOn_l1Norm {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ ι → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    EuclideanSpace.l1Norm (a • x + b • y)
      ≤ EuclideanSpace.l1Norm (a • x) + EuclideanSpace.l1Norm (b • y) :=
        EuclideanSpace.l1Norm_add_le (a • x) (b • y)
    _ = |a| * EuclideanSpace.l1Norm x + |b| * EuclideanSpace.l1Norm y := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul]
    _ = a * EuclideanSpace.l1Norm x + b * EuclideanSpace.l1Norm y := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- Non-differentiability of `EuclideanSpace.l1Norm` at any vector having a zero coordinate. -/
theorem not_differentiableAt_l1Norm_of_eq_zero {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {i : ι} (hxi : x i = 0) :
    ¬ DifferentiableAt ℝ (EuclideanSpace.l1Norm : EuclideanSpace ℝ ι → ℝ) x := by
  classical
  intro hdiff
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • e
  have hγ : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_id.smul_const e).const_add x
  have hdiff0 : DifferentiableAt ℝ (EuclideanSpace.l1Norm : EuclideanSpace ℝ ι → ℝ)
      (γ 0) := by
    simpa [γ] using hdiff
  have hcomp : DifferentiableAt ℝ (EuclideanSpace.l1Norm ∘ γ) 0 := hdiff0.comp 0 hγ
  let C : ℝ := ∑ j ∈ Finset.univ.erase i, |x j|
  have hval : (EuclideanSpace.l1Norm ∘ γ) = fun t : ℝ ↦ |t| + C := by
    ext t
    simp only [Function.comp_apply, EuclideanSpace.l1Norm_def, γ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [e, hxi]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [e, hji]
  rw [hval] at hcomp
  exact not_differentiableAt_abs_zero (by simpa using hcomp.sub_const C)

end EuclideanSpace

namespace InformationTheory

/-! ### Linear Observation System -/

/-- Linear compressed-sensing observation model $\bm{y} = \bm{A}\bm{s} + \bm{n}$ with sensing
matrix $\bm{A} \in \mathbb{R}^{m \times n}$, sparse signal $\bm{s} \in \mathbb{R}^n$, additive
noise $\bm{n} \in \mathbb{R}^m$, and observation vector $\bm{y} \in \mathbb{R}^m$. -/
@[ext]
structure ObservationProblem (m n : ℕ) where
  /-- Sensing matrix $\bm{A} \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Original sparse signal vector $\bm{s} \in \mathbb{R}^n$. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Additive noise vector $\bm{n} \in \mathbb{R}^m$. -/
  noise : EuclideanSpace ℝ (Fin m)
  /-- Linear observation vector $\bm{y} \in \mathbb{R}^m$. -/
  y : EuclideanSpace ℝ (Fin m)
  /-- Linear observation equation $\bm{y} = \bm{A}\bm{s} + \bm{n}$. -/
  obs_eq : y = A.toEuclideanLin s + noise

/-- Construct an `ObservationProblem` from a sensing matrix `A`, signal `s`, and `noise`,
setting `y := A.toEuclideanLin s + noise`. -/
def ObservationProblem.ofSignalNoise {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (noise : EuclideanSpace ℝ (Fin m)) :
    ObservationProblem m n where
  A := A
  s := s
  noise := noise
  y := A.toEuclideanLin s + noise
  obs_eq := rfl

/-- Projection of `A` from `ObservationProblem.ofSignalNoise`. -/
@[simp]
theorem ObservationProblem.ofSignalNoise_A {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (noise : EuclideanSpace ℝ (Fin m)) :
    (ObservationProblem.ofSignalNoise A s noise).A = A := by rfl

/-- Projection of `s` from `ObservationProblem.ofSignalNoise`. -/
@[simp]
theorem ObservationProblem.ofSignalNoise_s {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (noise : EuclideanSpace ℝ (Fin m)) :
    (ObservationProblem.ofSignalNoise A s noise).s = s := by rfl

/-- Projection of `noise` from `ObservationProblem.ofSignalNoise`. -/
@[simp]
theorem ObservationProblem.ofSignalNoise_noise {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (noise : EuclideanSpace ℝ (Fin m)) :
    (ObservationProblem.ofSignalNoise A s noise).noise = noise := by rfl

/-- Projection of `y` from `ObservationProblem.ofSignalNoise`. -/
@[simp]
theorem ObservationProblem.ofSignalNoise_y {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (noise : EuclideanSpace ℝ (Fin m)) :
    (ObservationProblem.ofSignalNoise A s noise).y = A.toEuclideanLin s + noise := by rfl

/-- Residual identity $\bm{y} - \bm{A}\bm{s} = \bm{n}$ for an `ObservationProblem`. -/
theorem ObservationProblem.y_sub_eq_noise {m n : ℕ} (obs : ObservationProblem m n) :
    obs.y - obs.A.toEuclideanLin obs.s = obs.noise := by
  rw [obs.obs_eq, add_sub_cancel_left]

/-! ### Bernoulli–Gaussian and Multivariate Gaussian Distributions -/

private lemma measurable_bernoulliCoordMap :
    Measurable (fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const

/-- Coordinate-wise Bernoulli–Gaussian distribution on $\mathbb{R}$: with probability $p \le 1$,
the coordinate is drawn from $\mathcal{N}(0, 1)$, and with probability $1 - p$ it is $0$ (extended
by the zero measure when $p > 1$). -/
def bernoulliCoordMeasure (p : ℝ≥0) : Measure ℝ :=
  if hp : p ≤ 1 then
    ((ProbabilityTheory.bernoulliMeasure true false ⟨p, p.coe_nonneg, hp⟩).prod
      (ProbabilityTheory.gaussianReal 0 1)).map
      (fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0)
  else
    0

/-- Unfolding of `bernoulliCoordMeasure` for $p \le 1$. -/
theorem bernoulliCoordMeasure_def (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliCoordMeasure p =
      ((ProbabilityTheory.bernoulliMeasure true false ⟨p, p.coe_nonneg, hp⟩).prod
        (ProbabilityTheory.gaussianReal 0 1)).map
        (fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) :=
  dite_eq_left hp

/-- At activity probability $p = 0$, `bernoulliCoordMeasure` is the Dirac mass at $0$. -/
@[simp]
theorem bernoulliCoordMeasure_zero :
    bernoulliCoordMeasure 0 = Measure.dirac 0 := by
  rw [bernoulliCoordMeasure_def 0 zero_le_one]
  have hp0 : (⟨(0 : ℝ≥0), (0 : ℝ≥0).coe_nonneg, zero_le_one⟩ : unitInterval) = 0 :=
    Subtype.ext rfl
  rw [hp0, ProbabilityTheory.bernoulliMeasure_zero, Measure.dirac_prod,
    Measure.map_map measurable_bernoulliCoordMap measurable_prodMk_left]
  rw [show ((fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) ∘ Prod.mk false) =
      fun _ ↦ (0 : ℝ) from rfl,
    Measure.map_const, measure_univ, one_smul]

/-- At activity probability $p = 1$, `bernoulliCoordMeasure` is the standard Gaussian
$\mathcal{N}(0, 1)$. -/
@[simp]
theorem bernoulliCoordMeasure_one :
    bernoulliCoordMeasure 1 = ProbabilityTheory.gaussianReal 0 1 := by
  rw [bernoulliCoordMeasure_def 1 le_rfl]
  have hp1 : (⟨(1 : ℝ≥0), (1 : ℝ≥0).coe_nonneg, le_rfl⟩ : unitInterval) = 1 :=
    Subtype.ext rfl
  rw [hp1, ProbabilityTheory.bernoulliMeasure_one, Measure.dirac_prod,
    Measure.map_map measurable_bernoulliCoordMap measurable_prodMk_left]
  rw [show ((fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) ∘ Prod.mk true) = id from rfl,
    Measure.map_id]

/-- Spike-and-slab mixture representation of `bernoulliCoordMeasure p` for $p \le 1$:
$p\,\mathcal{N}(0, 1) + (1 - p)\delta_0$. -/
theorem bernoulliCoordMeasure_eq_add (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliCoordMeasure p =
      p • ProbabilityTheory.gaussianReal 0 1 + (1 - p) • Measure.dirac 0 := by
  let q : unitInterval := ⟨p, p.coe_nonneg, hp⟩
  have hq1 : unitInterval.toNNReal q = p := rfl
  have hq2 : unitInterval.toNNReal (unitInterval.symm q) = 1 - p :=
    Subtype.ext <| by simp [q, unitInterval.symm, NNReal.coe_sub hp]
  rw [bernoulliCoordMeasure_def p hp]
  change ((ProbabilityTheory.bernoulliMeasure true false q).prod
    (ProbabilityTheory.gaussianReal 0 1)).map
    (fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) = _
  rw [ProbabilityTheory.bernoulliMeasure_def, hq1, hq2,
    Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ measurable_bernoulliCoordMap,
    Measure.map_smul _ measurable_bernoulliCoordMap.aemeasurable,
    Measure.map_smul _ measurable_bernoulliCoordMap.aemeasurable,
    Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map measurable_bernoulliCoordMap measurable_prodMk_left,
    Measure.map_map measurable_bernoulliCoordMap measurable_prodMk_left]
  rw [show ((fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) ∘ Prod.mk true) = id from rfl,
    show ((fun bg : Bool × ℝ ↦ if bg.1 then bg.2 else 0) ∘ Prod.mk false) =
      fun _ ↦ (0 : ℝ) from rfl,
    Measure.map_id, Measure.map_const, measure_univ, one_smul]

/-- `bernoulliCoordMeasure p` is a probability measure whenever $p \le 1$. -/
theorem isProbabilityMeasure_bernoulliCoordMeasure (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliCoordMeasure p) := by
  rw [bernoulliCoordMeasure_def p hp]
  infer_instance

/-- `bernoulliCoordMeasure p` is a finite measure for every parameter `p : ℝ≥0`. -/
instance instIsFiniteMeasureBernoulliCoordMeasure (p : ℝ≥0) :
    IsFiniteMeasure (bernoulliCoordMeasure p) := by
  by_cases hp : p ≤ 1
  · have := isProbabilityMeasure_bernoulliCoordMeasure p hp
    infer_instance
  · rw [bernoulliCoordMeasure, dite_eq_right hp]
    infer_instance

/-- Every finite moment of `bernoulliCoordMeasure p` exists (`MemLp id q`). -/
theorem memLp_id_bernoulliCoordMeasure (p q : ℝ≥0) :
    MemLp id q (bernoulliCoordMeasure p) := by
  by_cases hp : p ≤ 1
  · rw [bernoulliCoordMeasure_def p hp,
      memLp_map_measure_iff measurable_id.aestronglyMeasurable
        measurable_bernoulliCoordMap.aemeasurable]
    have hm : MeasurePreserving (Prod.snd : Bool × ℝ → ℝ)
        ((ProbabilityTheory.bernoulliMeasure true false ⟨p, p.coe_nonneg, hp⟩).prod
          (ProbabilityTheory.gaussianReal 0 1))
        (ProbabilityTheory.gaussianReal 0 1) :=
      MeasureTheory.measurePreserving_snd
    have hsnd : MemLp (Prod.snd : Bool × ℝ → ℝ) q
        ((ProbabilityTheory.bernoulliMeasure true false ⟨p, p.coe_nonneg, hp⟩).prod
          (ProbabilityTheory.gaussianReal 0 1)) := by
      have hmap : MemLp id q
          (((ProbabilityTheory.bernoulliMeasure true false ⟨p, p.coe_nonneg, hp⟩).prod
            (ProbabilityTheory.gaussianReal 0 1)).map Prod.snd) := by
        rw [hm.map_eq]
        exact ProbabilityTheory.memLp_id_gaussianReal q
      exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        measurable_snd.aemeasurable).mp hmap
    refine hsnd.mono
      (measurable_id.comp measurable_bernoulliCoordMap).aestronglyMeasurable
      (Eventually.of_forall fun bg ↦ ?_)
    by_cases hb : bg.1 <;> simp [hb]
  · rw [bernoulliCoordMeasure, dite_eq_right hp]
    simp [MemLp]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm

/-- $n$-dimensional i.i.d. Bernoulli–Gaussian signal measure on $\mathbb{R}^n$ with activity
parameter $p$. -/
def bernoulliGaussianMeasure (n : ℕ) (p : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ bernoulliCoordMeasure p)).map (WithLp.toLp 2)

/-- Definitional unfolding of `bernoulliGaussianMeasure`. -/
theorem bernoulliGaussianMeasure_def (n : ℕ) (p : ℝ≥0) :
    bernoulliGaussianMeasure n p =
      (Measure.pi (fun _ : Fin n ↦ bernoulliCoordMeasure p)).map (WithLp.toLp 2) := by rfl

/-- At $p = 1$, `bernoulliGaussianMeasure n 1` coincides with the standard Gaussian measure on
$\mathbb{R}^n$. -/
@[simp]
theorem bernoulliGaussianMeasure_one (n : ℕ) :
    bernoulliGaussianMeasure n 1 = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [bernoulliGaussianMeasure_def, bernoulliCoordMeasure_one,
    ProbabilityTheory.map_pi_eq_stdGaussian]

/-- `bernoulliGaussianMeasure n p` is a probability measure whenever $p \le 1$. -/
theorem isProbabilityMeasure_bernoulliGaussianMeasure (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliGaussianMeasure n p) := by
  have := isProbabilityMeasure_bernoulliCoordMeasure p hp
  rw [bernoulliGaussianMeasure_def]
  infer_instance

/-- `bernoulliGaussianMeasure n p` is a finite measure for every parameter `p : ℝ≥0`. -/
instance instIsFiniteMeasureBernoulliGaussianMeasure (n : ℕ) (p : ℝ≥0) :
    IsFiniteMeasure (bernoulliGaussianMeasure n p) := by
  rw [bernoulliGaussianMeasure_def]
  infer_instance

/-- `bernoulliGaussianMeasure n p` has finite $q$-th moment (`MemLp id q`) for all $p \le 1$ and
$q \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_id_bernoulliGaussianMeasure (n : ℕ) {p : ℝ≥0} (hp : p ≤ 1) (q : ℝ≥0) :
    MemLp id q (bernoulliGaussianMeasure n p) := by
  have := isProbabilityMeasure_bernoulliCoordMeasure p hp
  have heq : (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, fun x : EuclideanSpace ℝ (Fin n) ↦ x i • EuclideanSpace.single i (1 : ℝ) := by
    ext x j
    rw [Finset.sum_apply, ← euclideanSpace_eq_sum_single x]
    rfl
  rw [heq]
  refine memLp_finsetSum' Finset.univ fun i _ ↦ ?_
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).measurable
  have hmap_eq : (bernoulliGaussianMeasure n p).map
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) = bernoulliCoordMeasure p := by
    rw [bernoulliGaussianMeasure_def, Measure.map_map hproj_meas htoLp]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ bernoulliCoordMeasure p) i).map_eq
  have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) q
      (bernoulliGaussianMeasure n p) := by
    have hmap : MemLp id q
        ((bernoulliGaussianMeasure n p).map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)) := by
      rw [hmap_eq]
      exact memLp_id_bernoulliCoordMeasure p q
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).measurable.aemeasurable).mp hmap
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
    hcoord

/-- Additive white Gaussian noise measure $\mathcal{N}(\bm{0}, \sigma^2 \bm{I})$ on
$\mathbb{R}^m$. -/
def noiseMeasure (m : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional unfolding of `noiseMeasure`. -/
theorem noiseMeasure_def (m : ℕ) (σ : ℝ) :
    noiseMeasure m σ =
      ProbabilityTheory.multivariateGaussian 0
        ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by rfl

/-- At unit noise scale $\sigma = 1$, `noiseMeasure m 1` is the standard Gaussian measure on
$\mathbb{R}^m$. -/
@[simp]
theorem noiseMeasure_one (m : ℕ) :
    noiseMeasure m 1 = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  simp [noiseMeasure_def]

/-- `noiseMeasure m σ` is always a probability measure. -/
instance instIsProbabilityMeasureNoiseMeasure (m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (noiseMeasure m σ) := by
  rw [noiseMeasure_def]
  infer_instance

/-- The noise measure $\mathcal{N}(\bm{0}, \sigma^2 \bm{I})$ has mean zero. -/
@[simp]
theorem integral_id_noiseMeasure (m : ℕ) (σ : ℝ) :
    ∫ x, x ∂(noiseMeasure m σ) = 0 := by
  rw [noiseMeasure_def, ProbabilityTheory.integral_id_multivariateGaussian]

/-- The covariance bilinear form of `noiseMeasure m σ` is $\sigma^2 \langle x, y \rangle$. -/
theorem covarianceBilin_noiseMeasure (m : ℕ) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ProbabilityTheory.covarianceBilin (noiseMeasure m σ) x y = σ ^ 2 * ⟪x, y⟫ := by
  have hpsd : ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [noiseMeasure_def, ProbabilityTheory.covarianceBilin_multivariateGaussian hpsd]
  simp [Matrix.smul_mulVec, Matrix.one_mulVec, PiLp.inner_apply, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm]

/-- `noiseMeasure m σ` has finite $q$-th moment (`MemLp id q`) for all $q \in \mathbb{R}_{\ge 0}$.
-/
theorem memLp_id_noiseMeasure (m : ℕ) (σ : ℝ) (q : ℝ≥0) :
    MemLp id q (noiseMeasure m σ) := by
  have hpsd : ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have heq : (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      ∑ i : Fin m, fun x : EuclideanSpace ℝ (Fin m) ↦ x i • EuclideanSpace.single i (1 : ℝ) := by
    ext x j
    rw [Finset.sum_apply, ← euclideanSpace_eq_sum_single x]
    rfl
  rw [heq]
  refine memLp_finsetSum' Finset.univ fun i _ ↦ ?_
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin m))) hpsd (i := i)
  have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) q (noiseMeasure m σ) := by
    rw [noiseMeasure_def]
    have hmap : MemLp id q
        ((ProbabilityTheory.multivariateGaussian 0
          ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))).map
          (fun x : EuclideanSpace ℝ (Fin m) ↦ x i)) := by
      rw [hmp.map_eq]
      exact ProbabilityTheory.memLp_id_gaussianReal q
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).measurable.aemeasurable).mp hmap
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
    hcoord

/-- Induced observation measure of $\bm{y} = \bm{A}\bm{s} + \bm{n}$ when
$\bm{s} \sim \mathrm{bernoulliGaussianMeasure}(n, p)$ and
$\bm{n} \sim \mathrm{noiseMeasure}(m, \sigma)$ are independent. -/
def observationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ≥0) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map
    (fun sn ↦ A.toEuclideanLin sn.1 + sn.2)

/-- Definitional unfolding of `observationMeasure`. -/
theorem observationMeasure_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ≥0) (σ : ℝ) :
    observationMeasure m n A p σ =
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map
        (fun sn ↦ A.toEuclideanLin sn.1 + sn.2) := by rfl

/-- `observationMeasure m n A p σ` is a probability measure whenever $p \le 1$. -/
theorem isProbabilityMeasure_observationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : ℝ≥0) (σ : ℝ) (hp : p ≤ 1) :
    IsProbabilityMeasure (observationMeasure m n A p σ) := by
  have := isProbabilityMeasure_bernoulliGaussianMeasure n p hp
  rw [observationMeasure_def]
  infer_instance

/-- Pushing the product of `bernoulliGaussianMeasure n p` and `noiseMeasure m σ` forward along
`(s, noise) ↦ (ObservationProblem.ofSignalNoise A s noise).y` yields
`observationMeasure m n A p σ`. -/
theorem map_ofSignalNoise_y_eq_observationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : ℝ≥0) (σ : ℝ) :
    ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map
        (fun sn ↦ (ObservationProblem.ofSignalNoise A sn.1 sn.2).y) =
      observationMeasure m n A p σ := by rfl

/-- Joint signal-observation measure of $(\bm{s}, \bm{y}) = (\bm{s}, \bm{A}\bm{s} + \bm{n})$ on
$\mathbb{R}^n \times \mathbb{R}^m$ for independent Bernoulli–Gaussian signal $\bm{s}$ and
additive white Gaussian noise $\bm{n}$. -/
def signalObservationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ≥0) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map
    (fun sn ↦ (sn.1, A.toEuclideanLin sn.1 + sn.2))

/-- Definitional unfolding of `signalObservationMeasure`. -/
theorem signalObservationMeasure_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ≥0) (σ : ℝ) :
    signalObservationMeasure m n A p σ =
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map
        (fun sn ↦ (sn.1, A.toEuclideanLin sn.1 + sn.2)) := by rfl

/-- `signalObservationMeasure m n A p σ` is a probability measure whenever $p \le 1$. -/
theorem isProbabilityMeasure_signalObservationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : ℝ≥0) (σ : ℝ) (hp : p ≤ 1) :
    IsProbabilityMeasure (signalObservationMeasure m n A p σ) := by
  have := isProbabilityMeasure_bernoulliGaussianMeasure n p hp
  have hcont : Continuous (fun sn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (sn.1, A.toEuclideanLin sn.1 + sn.2)) := by
    have hA : Continuous (A.toEuclideanLin :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
      A.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop
  rw [signalObservationMeasure_def,
    Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable]
  infer_instance

/-- The signal coordinate `Prod.fst` has finite $q$-th moment under `signalObservationMeasure`
for $p \le 1$. -/
theorem memLp_fst_signalObservationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    {p : ℝ≥0} (hp : p ≤ 1) (σ : ℝ) (q : ℝ≥0) :
    MemLp Prod.fst q (signalObservationMeasure m n A p σ) := by
  have := isProbabilityMeasure_bernoulliGaussianMeasure n p hp
  have hcont : Continuous (fun sn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (sn.1, A.toEuclideanLin sn.1 + sn.2)) := by
    have hA : Continuous (A.toEuclideanLin :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
      A.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop
  rw [signalObservationMeasure_def,
    memLp_map_measure_iff measurable_fst.aestronglyMeasurable hcont.measurable.aemeasurable]
  have hm : MeasurePreserving
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin n))
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ))
      (bernoulliGaussianMeasure n p) :=
    MeasureTheory.measurePreserving_fst
  have hmap : MemLp id q
      (((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map Prod.fst) := by
    rw [hm.map_eq]
    exact memLp_id_bernoulliGaussianMeasure n hp q
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hmap

/-- The observation coordinate `Prod.snd` has finite $q$-th moment under
`signalObservationMeasure` for $p \le 1$. -/
theorem memLp_snd_signalObservationMeasure (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    {p : ℝ≥0} (hp : p ≤ 1) (σ : ℝ) (q : ℝ≥0) :
    MemLp Prod.snd q (signalObservationMeasure m n A p σ) := by
  have := isProbabilityMeasure_bernoulliGaussianMeasure n p hp
  let Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨A.toEuclideanLin, A.toEuclideanLin.continuous_of_finiteDimensional⟩
  have hcont : Continuous (fun sn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (sn.1, A.toEuclideanLin sn.1 + sn.2)) := by
    change Continuous fun sn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (sn.1, Aclm sn.1 + sn.2)
    fun_prop
  rw [signalObservationMeasure_def,
    memLp_map_measure_iff measurable_snd.aestronglyMeasurable hcont.measurable.aemeasurable]
  have hm1 : MeasurePreserving
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin n))
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ))
      (bernoulliGaussianMeasure n p) :=
    MeasureTheory.measurePreserving_fst
  have hfst : MemLp
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin n)) q
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)) := by
    have hmap : MemLp id q
        (((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map Prod.fst) := by
      rw [hm1.map_eq]
      exact memLp_id_bernoulliGaussianMeasure n hp q
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hmap
  have hs : MemLp (fun sn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ Aclm sn.1) q
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)) :=
    Aclm.comp_memLp' hfst
  have hm2 : MeasurePreserving
      (Prod.snd : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m))
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ))
      (noiseMeasure m σ) :=
    MeasureTheory.measurePreserving_snd
  have hn : MemLp (Prod.snd : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m)) q
      ((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)) := by
    have hmap : MemLp id q
        (((bernoulliGaussianMeasure n p).prod (noiseMeasure m σ)).map Prod.snd) := by
      rw [hm2.map_eq]
      exact memLp_id_noiseMeasure m σ q
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hmap
  exact hs.add hn

/-! ### Lasso Optimization Problem -/

/-- Parameters of the Lasso optimization problem
$\min_{\bm{x} \in \mathbb{R}^n} \|\bm{y} - \bm{A}\bm{x}\|_2^2 + \lambda \|\bm{x}\|_1$. -/
@[ext]
structure LassoProblem (m n : ℕ) where
  /-- Sensing matrix $\bm{A} \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Observation vector $\bm{y} \in \mathbb{R}^m$. -/
  y : EuclideanSpace ℝ (Fin m)
  /-- Regularization parameter $\lambda > 0$. -/
  lam : ℝ
  /-- Positivity witness $0 < \lambda$. -/
  lam_pos : 0 < lam

/-- Construct a `LassoProblem` from an `ObservationProblem` and a positive regularization
parameter `lam`. -/
def LassoProblem.ofObservation {m n : ℕ} (obs : ObservationProblem m n) (lam : ℝ)
    (hlam : 0 < lam) : LassoProblem m n where
  A := obs.A
  y := obs.y
  lam := lam
  lam_pos := hlam

/-- Projection of `A` from `LassoProblem.ofObservation`. -/
@[simp]
theorem LassoProblem.ofObservation_A {m n : ℕ} (obs : ObservationProblem m n) (lam : ℝ)
    (hlam : 0 < lam) : (LassoProblem.ofObservation obs lam hlam).A = obs.A := by rfl

/-- Projection of `y` from `LassoProblem.ofObservation`. -/
@[simp]
theorem LassoProblem.ofObservation_y {m n : ℕ} (obs : ObservationProblem m n) (lam : ℝ)
    (hlam : 0 < lam) : (LassoProblem.ofObservation obs lam hlam).y = obs.y := by rfl

/-- Projection of `lam` from `LassoProblem.ofObservation`. -/
@[simp]
theorem LassoProblem.ofObservation_lam {m n : ℕ} (obs : ObservationProblem m n) (lam : ℝ)
    (hlam : 0 < lam) : (LassoProblem.ofObservation obs lam hlam).lam = lam := by rfl

/-- The Lasso objective function
$f(\bm{x}) = \|\bm{y} - \bm{A}\bm{x}\|_2^2 + \lambda \|\bm{x}\|_1$. -/
def lassoObj {m n : ℕ} (prob : LassoProblem m n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖prob.y - prob.A.toEuclideanLin x‖ ^ 2 + prob.lam * EuclideanSpace.l1Norm x

/-- Definitional unfolding of `lassoObj`. -/
theorem lassoObj_def {m n : ℕ} (prob : LassoProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    lassoObj prob x =
      ‖prob.y - prob.A.toEuclideanLin x‖ ^ 2 + prob.lam * EuclideanSpace.l1Norm x := by rfl

/-- Nonnegativity of the Lasso objective `lassoObj`. -/
theorem lassoObj_nonneg {m n : ℕ} (prob : LassoProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lassoObj prob x :=
  add_nonneg (sq_nonneg _) (mul_nonneg prob.lam_pos.le (EuclideanSpace.l1Norm_nonneg x))

/-- Continuity of the Lasso objective `lassoObj` on $\mathbb{R}^n$. -/
@[continuity, fun_prop]
theorem continuous_lassoObj {m n : ℕ} (prob : LassoProblem m n) :
    Continuous (lassoObj prob) := by
  have hlin : Continuous (prob.A.toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
    prob.A.toEuclideanLin.continuous_of_finiteDimensional
  rw [show lassoObj prob =
      fun x ↦ ‖prob.y - prob.A.toEuclideanLin x‖ ^ 2 + prob.lam * EuclideanSpace.l1Norm x from
    funext (lassoObj_def prob)]
  exact ((continuous_const.sub hlin).norm.pow 2).add
    (continuous_const.mul EuclideanSpace.continuous_l1Norm)

/-- Predicate asserting that $\hat{\bm{x}}$ is a global minimizer of `lassoObj prob` on
$\mathbb{R}^n$. -/
def IsLassoMinimizer {m n : ℕ} (prob : LassoProblem m n)
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (lassoObj prob) Set.univ xHat

/-- Definitional unfolding of `IsLassoMinimizer`. -/
theorem isLassoMinimizer_def {m n : ℕ} (prob : LassoProblem m n)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsLassoMinimizer prob xHat = IsMinOn (lassoObj prob) Set.univ xHat := by rfl

/-- Characterization of `IsLassoMinimizer` as global pointwise optimality. -/
@[simp]
theorem isLassoMinimizer_iff {m n : ℕ} (prob : LassoProblem m n)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsLassoMinimizer prob xHat ↔
      ∀ x : EuclideanSpace ℝ (Fin n), lassoObj prob xHat ≤ lassoObj prob x := by
  simp [IsLassoMinimizer, isMinOn_univ_iff]

/-- Convexity of the Lasso objective `lassoObj prob` on $\mathbb{R}^n$. -/
theorem convexOn_lassoObj {m n : ℕ} (prob : LassoProblem m n) :
    ConvexOn ℝ Set.univ (lassoObj prob) := by
  have hquad : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖prob.y - prob.A.toEuclideanLin x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    set u := prob.y - prob.A.toEuclideanLin x
    set v := prob.y - prob.A.toEuclideanLin z
    have hcomb : prob.y - prob.A.toEuclideanLin (a • x + b • z) = a • u + b • v := by
      have hy : prob.y = (a + b) • prob.y := by rw [hab, one_smul]
      rw [map_add, map_smul, map_smul]
      conv_lhs => rw [hy]
      rw [add_smul]
      simp only [u, v, smul_sub]
      abel
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      calc
        ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = |a| * ‖u‖ + |b| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = a * ‖u‖ + b * ‖v‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq1 : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
          a * b * (‖u‖ - ‖v‖) ^ 2 := by
        calc
          a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2
            = a * (1 - a) * ‖u‖ ^ 2 + b * (1 - b) * ‖v‖ ^ 2 -
                2 * a * b * ‖u‖ * ‖v‖ := by ring
          _ = a * b * ‖u‖ ^ 2 + b * a * ‖v‖ ^ 2 - 2 * a * b * ‖u‖ * ‖v‖ := by
            rw [show (1 : ℝ) - a = b by linarith, show (1 : ℝ) - b = a by linarith]
          _ = a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
      have hpos : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    dsimp only
    rw [hcomb]
    exact hsq1.trans hsq2
  exact hquad.add (EuclideanSpace.convexOn_l1Norm.smul prob.lam_pos.le)

/-- Linear growth lower bound $\lambda \|\bm{x}\|_2 \le f(\bm{x})$ for the Lasso objective. -/
theorem mul_norm_le_lassoObj {m n : ℕ} (prob : LassoProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.lam * ‖x‖ ≤ lassoObj prob x := by
  calc
    prob.lam * ‖x‖ ≤ prob.lam * EuclideanSpace.l1Norm x :=
      mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Norm x) prob.lam_pos.le
    _ ≤ ‖prob.y - prob.A.toEuclideanLin x‖ ^ 2 + prob.lam * EuclideanSpace.l1Norm x :=
      le_add_of_nonneg_left (sq_nonneg _)
    _ = lassoObj prob x := rfl

/-- Coercivity of the Lasso objective: $f(\bm{x}) \to +\infty$ as $\|\bm{x}\|_2 \to +\infty$. -/
theorem tendsto_lassoObj_cocompact {m n : ℕ} (prob : LassoProblem m n) :
    Tendsto (lassoObj prob) (cocompact (EuclideanSpace ℝ (Fin n))) atTop := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_atTop_mono (mul_norm_le_lassoObj prob)
    (tendsto_norm_cobounded_atTop.const_mul_atTop prob.lam_pos)

/-- Existence of a global minimizer of the Lasso objective on $\mathbb{R}^n$. -/
theorem exists_isLassoMinimizer {m n : ℕ} (prob : LassoProblem m n) :
    ∃ xHat : EuclideanSpace ℝ (Fin n), IsLassoMinimizer prob xHat := by
  let R : ℝ := lassoObj prob 0 / prob.lam
  have hR : 0 ≤ R := div_nonneg (lassoObj_nonneg prob 0) prob.lam_pos.le
  obtain ⟨xHat, _, hxHat_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR) (continuous_lassoObj prob).continuousOn
  refine ⟨xHat, (isLassoMinimizer_iff prob xHat).mpr fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · exact hxHat_min hx
  · have hlt : R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have h0_le : lassoObj prob 0 ≤ lassoObj prob x := by
      calc
        lassoObj prob 0 = prob.lam * R := (mul_div_cancel₀ _ prob.lam_pos.ne').symm
        _ ≤ prob.lam * ‖x‖ := mul_le_mul_of_nonneg_left hlt.le prob.lam_pos.le
        _ ≤ lassoObj prob x := mul_norm_le_lassoObj prob x
    exact (hxHat_min (Metric.mem_closedBall_self hR)).trans h0_le

/-- Non-differentiability of the Lasso objective `lassoObj prob` at any vector having a zero
coordinate. -/
theorem not_differentiableAt_lassoObj_of_eq_zero {m n : ℕ} (prob : LassoProblem m n)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hxi : x i = 0) :
    ¬ DifferentiableAt ℝ (lassoObj prob) x := by
  intro hdiff
  let Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨prob.A.toEuclideanLin, prob.A.toEuclideanLin.continuous_of_finiteDimensional⟩
  have hA : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin n) ↦ prob.y - prob.A.toEuclideanLin z) x :=
    Aclm.differentiableAt.const_sub prob.y
  have hquad : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖prob.y - prob.A.toEuclideanLin z‖ ^ 2) x := by
    simpa only [← real_inner_self_eq_norm_sq] using hA.inner ℝ hA
  have heq1 : (fun z : EuclideanSpace ℝ (Fin n) ↦ prob.lam * EuclideanSpace.l1Norm z) =
      lassoObj prob - fun z ↦ ‖prob.y - prob.A.toEuclideanLin z‖ ^ 2 := by
    ext z
    simp [lassoObj_def]
  have hscaled : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin n) ↦ prob.lam * EuclideanSpace.l1Norm z) x :=
    heq1 ▸ hdiff.sub hquad
  have heq2 : (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) =
      prob.lam⁻¹ • fun z : EuclideanSpace ℝ (Fin n) ↦ prob.lam * EuclideanSpace.l1Norm z := by
    ext z
    simp [prob.lam_pos.ne']
  have hl1 : DifferentiableAt ℝ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    heq2 ▸ hscaled.const_smul prob.lam⁻¹
  exact EuclideanSpace.not_differentiableAt_l1Norm_of_eq_zero hxi hl1

/-- Non-vacuity witness showing that `ObservationProblem`, `LassoProblem`, `observationMeasure`,
`signalObservationMeasure`, and `IsLassoMinimizer` are simultaneously inhabited on a concrete
nontrivial instance ($m = 2, n = 3$). -/
theorem exists_observation_and_lasso_witness :
    ∃ (obs : ObservationProblem 2 3) (prob : LassoProblem 2 3)
      (xHat : EuclideanSpace ℝ (Fin 3)),
      prob = LassoProblem.ofObservation obs 1 one_pos ∧
        IsProbabilityMeasure (observationMeasure 2 3 obs.A (1 / 2) 1) ∧
        IsProbabilityMeasure (signalObservationMeasure 2 3 obs.A (1 / 2) 1) ∧
        IsLassoMinimizer prob xHat := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => -1
    | _, 0 => 0 | _, 1 => 1 | _, _ => 1
  let s : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let noise : EuclideanSpace ℝ (Fin 2) := 0
  let obs := ObservationProblem.ofSignalNoise A s noise
  let prob := LassoProblem.ofObservation obs 1 one_pos
  obtain ⟨xHat, hxHat⟩ := exists_isLassoMinimizer prob
  exact ⟨obs, prob, xHat, rfl,
    isProbabilityMeasure_observationMeasure 2 3 obs.A (1 / 2) 1 (by norm_num),
    isProbabilityMeasure_signalObservationMeasure 2 3 obs.A (1 / 2) 1 (by norm_num),
    hxHat⟩

end InformationTheory
