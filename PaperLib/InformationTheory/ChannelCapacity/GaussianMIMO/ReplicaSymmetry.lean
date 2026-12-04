module

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.RightUnitaryEnsemble

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Decoupled Scalar RLS Parameters and Asymmetric Replica Symmetry

This module provides reusable mathematical foundations for the decoupled scalar representation of
regularized least-squares (RLS) detection in multiple-input multiple-output (MIMO) linear inverse
problems with asymmetric two-block sparse priors:

1. **Decoupled scalar RLS parameters** (`PaperLib.InformationTheory.decoupledVarianceTau`,
   `PaperLib.InformationTheory.decoupledNoiseStdTheta`): explicit formulas `τ(c) = 1 / R(-c)` and
   `θ(c, q) = τ(c) * √(d/dc [(σ² c - q) R(-c)])`, with closed-form Rayleigh-fading evaluations
   `τ(c) = ξ * (1 + c)` and `θ(c, q) = √(ξ * (σ² + q))`.
2. **Vector and scalar RLS variational optimality & equivariance**
   (`PaperLib.InformationTheory.rlsVectorObjective`,
   `PaperLib.InformationTheory.IsVectorRLSMinimizer`,
   `PaperLib.InformationTheory.isVectorRLSMinimizer_perm_iff`,
   `PaperLib.InformationTheory.rlsScalarObjective`,
   `PaperLib.InformationTheory.IsScalarRLSMinimizer`): exact finite-dimensional column-permutation
   equivariance for additively separable regularizers `fReg(v) = ∑ m, φ(v m)`.
3. **Asymmetric two-block priors & decoupled replica-symmetry framework**:
   the canonical scalar complex Gaussian law
   `PaperLib.InformationTheory.stdProperComplexScalarLaw`, the two-block product law
   `PaperLib.InformationTheory.asymmetricTwoBlockLaw` (with permutation pushforward identity),
   the single-letter Bernoulli-mixture signal prior
   `PaperLib.InformationTheory.coupledSignalPrior`, the decoupled fixed-point predicate
   `PaperLib.InformationTheory.IsDecoupledRSFixedPoint`, the finite-$M$ and decoupled distortions
   `PaperLib.InformationTheory.twoBlockVectorDistortion` and
   `PaperLib.InformationTheory.decoupledScalarDistortion`, the asymmetric replica-symmetry
   predicate `PaperLib.InformationTheory.AsymmetricReplicaSymmetryAt`, the canonical convex
   conjecture `PaperLib.InformationTheory.AsymmetricReplicaSymmetryConjecture`, and an
   unconditional random Haar-unitary witness
   `PaperLib.InformationTheory.exists_asymmetricReplicaSymmetryAt_haarUnitary`.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.decoupledVarianceTau`,
  `PaperLib.InformationTheory.decoupledNoiseStdTheta`,
  `PaperLib.InformationTheory.decoupledVarianceTau_rayleigh`,
  `PaperLib.InformationTheory.decoupledNoiseStdTheta_rayleigh`: decoupled RLS parameters and
  Rayleigh closed forms.
* `PaperLib.InformationTheory.IsVectorRLSMinimizer`,
  `PaperLib.InformationTheory.IsScalarRLSMinimizer`,
  `PaperLib.InformationTheory.isVectorRLSMinimizer_perm_iff`: RLS minimizer predicates and exact
  finite-dimensional permutation equivariance.
* `PaperLib.InformationTheory.stdProperComplexScalarLaw`,
  `PaperLib.InformationTheory.asymmetricTwoBlockLaw`,
  `PaperLib.InformationTheory.coupledSignalPrior`: scalar Gaussian noise law, two-block vector
  signal law, and single-letter mixture prior.
* `PaperLib.InformationTheory.IsDecoupledRSFixedPoint`,
  `PaperLib.InformationTheory.AsymmetricReplicaSymmetryAt`,
  `PaperLib.InformationTheory.AsymmetricReplicaSymmetryConjecture`,
  `PaperLib.InformationTheory.exists_asymmetricReplicaSymmetryAt_haarUnitary`: decoupled
  fixed-point equations, two-block replica-symmetry predicate, convex conjecture, and Haar-unitary
  witness.

## References

* A. Bereyhi and R. R. Müller, *Maximum-a-posteriori signal recovery with prior information:
  Applications to compressive sensing*, Proc. IEEE ICASSP, 2018, 4494–4498.
* A. Bereyhi, R. R. Müller, and H. Schulz-Baldes, *Statistical mechanics of MAP estimation:
  General replica ansatz*, IEEE Trans. Inf. Theory **65** (2019), no. 12, 7896–7934.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

namespace PaperLib.InformationTheory

/-! ### 1. Decoupled Scalar RLS Parameters and Variational Equivariance -/

section DecoupledRLS

/-- The decoupled effective regularization variance scale `τ(c) = 1 / R(-c)`. -/
def decoupledVarianceTau (R : ℝ → ℝ) (c : ℝ) : ℝ := (R (-c))⁻¹

/-- Definitional unfolding of `PaperLib.InformationTheory.decoupledVarianceTau`. -/
theorem decoupledVarianceTau_def (R : ℝ → ℝ) (c : ℝ) :
    decoupledVarianceTau R c = (R (-c))⁻¹ := by
  rw [decoupledVarianceTau]

/-- Under i.i.d. Rayleigh fading (`R(ω) = ξ⁻¹ / (1 - ω)`), the decoupled variance scale is
`τ(c) = ξ * (1 + c)`. -/
theorem decoupledVarianceTau_rayleigh (ξ c : ℝ) :
    decoupledVarianceTau (fun ω : ℝ ↦ ξ⁻¹ / (1 - ω)) c = ξ * (1 + c) := by
  rw [decoupledVarianceTau_def]
  simp [sub_neg_eq_add, div_eq_mul_inv, mul_comm]

/-- The decoupled scalar noise standard deviation
`θ(c, q) = τ(c) * √(d/dc [(σ² c - q) R(-c)])`. -/
def decoupledNoiseStdTheta (R : ℝ → ℝ) (σSq c q : ℝ) : ℝ :=
  decoupledVarianceTau R c * Real.sqrt (deriv (fun t : ℝ ↦ (σSq * t - q) * R (-t)) c)

/-- Definitional unfolding of `PaperLib.InformationTheory.decoupledNoiseStdTheta`. -/
theorem decoupledNoiseStdTheta_def (R : ℝ → ℝ) (σSq c q : ℝ) :
    decoupledNoiseStdTheta R σSq c q =
      decoupledVarianceTau R c * Real.sqrt (deriv (fun t : ℝ ↦ (σSq * t - q) * R (-t)) c) := by
  rw [decoupledNoiseStdTheta]

/-- Under i.i.d. Rayleigh fading (`R(ω) = ξ⁻¹ / (1 - ω)`), for `0 < ξ`, `-1 < c`, and
`0 ≤ σSq + q`, the decoupled noise standard deviation evaluates to `√(ξ * (σ² + q))`. -/
theorem decoupledNoiseStdTheta_rayleigh {ξ σSq c q : ℝ} (hξ : 0 < ξ) (hc : -1 < c)
    (hsq : 0 ≤ σSq + q) :
    decoupledNoiseStdTheta (fun ω : ℝ ↦ ξ⁻¹ / (1 - ω)) σSq c q =
      Real.sqrt (ξ * (σSq + q)) := by
  have h1c : 0 < 1 + c := by linarith
  have hd : HasDerivAt (fun t : ℝ ↦ (σSq * t - q) * (ξ⁻¹ / (1 - (-t))))
      ((σSq + q) * ξ⁻¹ / (1 + c) ^ 2) c := by
    let f : ℝ → ℝ := fun t ↦ σSq * t - q
    let g : ℝ → ℝ := fun t ↦ ξ⁻¹ / (1 + t)
    have hf : HasDerivAt f σSq c := by
      simpa [f] using ((hasDerivAt_id c).const_mul σSq).sub_const q
    have hg : HasDerivAt g (-(ξ⁻¹) / (1 + c) ^ 2) c := by
      have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 c := by
        simpa using (hasDerivAt_id c).const_add 1
      have hdiv := (hasDerivAt_const c ξ⁻¹).div hden h1c.ne'
      convert hdiv using 1
      ring
    have hfg := hf.mul hg
    have heq : (fun t : ℝ ↦ (σSq * t - q) * (ξ⁻¹ / (1 - (-t)))) = fun t ↦ f t * g t := by
      ext t; simp [f, g, sub_neg_eq_add]
    rw [heq]
    refine hfg.congr_deriv ?_
    dsimp [f, g]
    field_simp [h1c.ne']
    ring
  rw [decoupledNoiseStdTheta_def, decoupledVarianceTau_rayleigh, hd.deriv]
  have hdiv_eq : (σSq + q) * ξ⁻¹ / (1 + c) ^ 2 = (ξ * (σSq + q)) * (ξ * (1 + c))⁻¹ ^ 2 := by
    field_simp [hξ.ne', h1c.ne']
  rw [hdiv_eq, Real.sqrt_mul (mul_nonneg hξ.le hsq), Real.sqrt_sq (by positivity), mul_comm,
    mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- Vector regularized least-squares (RLS) objective
`v ↦ ∑ i, ‖y i - (H *ᵥ v) i‖ ^ 2 + fReg v`. -/
def rlsVectorObjective {nR nT : Type*} [Fintype nR] [Fintype nT]
    (H : Matrix nR nT ℂ) (y : nR → ℂ) (fReg : (nT → ℂ) → ℝ) (v : nT → ℂ) : ℝ :=
  (∑ i : nR, ‖y i - (H *ᵥ v) i‖ ^ 2) + fReg v

/-- Definitional unfolding of `PaperLib.InformationTheory.rlsVectorObjective`. -/
theorem rlsVectorObjective_def {nR nT : Type*} [Fintype nR] [Fintype nT]
    (H : Matrix nR nT ℂ) (y : nR → ℂ) (fReg : (nT → ℂ) → ℝ) (v : nT → ℂ) :
    rlsVectorObjective H y fReg v = (∑ i : nR, ‖y i - (H *ᵥ v) i‖ ^ 2) + fReg v := by
  rw [rlsVectorObjective]

/-- `IsVectorRLSMinimizer X0 H y fReg v` asserts that `v` is entrywise constrained to `X0` and
globally minimizes `rlsVectorObjective H y fReg` over all `X0`-valued vectors. -/
def IsVectorRLSMinimizer {nR nT : Type*} [Fintype nR] [Fintype nT]
    (X0 : Set ℂ) (H : Matrix nR nT ℂ) (y : nR → ℂ)
    (fReg : (nT → ℂ) → ℝ) (v : nT → ℂ) : Prop :=
  (∀ m : nT, v m ∈ X0) ∧
    ∀ w : nT → ℂ, (∀ m : nT, w m ∈ X0) →
      rlsVectorObjective H y fReg v ≤ rlsVectorObjective H y fReg w

/-- Definitional unfolding of `PaperLib.InformationTheory.IsVectorRLSMinimizer`. -/
theorem isVectorRLSMinimizer_def {nR nT : Type*} [Fintype nR] [Fintype nT]
    (X0 : Set ℂ) (H : Matrix nR nT ℂ) (y : nR → ℂ) (fReg : (nT → ℂ) → ℝ) (v : nT → ℂ) :
    IsVectorRLSMinimizer X0 H y fReg v =
      ((∀ m : nT, v m ∈ X0) ∧
        ∀ w : nT → ℂ, (∀ m : nT, w m ∈ X0) →
          rlsVectorObjective H y fReg v ≤ rlsVectorObjective H y fReg w) := by
  rw [IsVectorRLSMinimizer]

/-- Equivalence characterization of `PaperLib.InformationTheory.IsVectorRLSMinimizer`. -/
@[grind =]
theorem isVectorRLSMinimizer_iff {nR nT : Type*} [Fintype nR] [Fintype nT]
    (X0 : Set ℂ) (H : Matrix nR nT ℂ) (y : nR → ℂ) (fReg : (nT → ℂ) → ℝ) (v : nT → ℂ) :
    IsVectorRLSMinimizer X0 H y fReg v ↔
      ((∀ m : nT, v m ∈ X0) ∧
        ∀ w : nT → ℂ, (∀ m : nT, w m ∈ X0) →
          rlsVectorObjective H y fReg v ≤ rlsVectorObjective H y fReg w) := by
  rw [isVectorRLSMinimizer_def]

/-- Permutation equivariance for vector RLS minimizers under an additively separable
regularizer `fReg(v) = ∑ m, φ(v m)`: `v` minimizes `rlsVectorObjective H y` iff `v ∘ σ`
minimizes `rlsVectorObjective (H * permutationUnitary σ) y`. -/
theorem isVectorRLSMinimizer_perm_iff {nR nT : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nT] (X0 : Set ℂ) (H : Matrix nR nT ℂ) (y : nR → ℂ)
    (φ : ℂ → ℝ) (σ : Equiv.Perm nT) (v : nT → ℂ) :
    IsVectorRLSMinimizer X0 (H * (Matrix.permutationUnitary (R := ℂ) σ : Matrix nT nT ℂ))
        y (fun w ↦ ∑ m : nT, φ (w m)) (v ∘ σ) ↔
      IsVectorRLSMinimizer X0 H y (fun w ↦ ∑ m : nT, φ (w m)) v := by
  have hmulVec (u : nT → ℂ) :
      (H * (Matrix.permutationUnitary (R := ℂ) σ : Matrix nT nT ℂ)) *ᵥ (u ∘ σ) = H *ᵥ u := by
    rw [Matrix.coe_permutationUnitary, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
    congr 1
    ext m
    simp
  have hobj (u : nT → ℂ) :
      rlsVectorObjective (H * (Matrix.permutationUnitary (R := ℂ) σ : Matrix nT nT ℂ))
          y (fun w ↦ ∑ m : nT, φ (w m)) (u ∘ σ) =
        rlsVectorObjective H y (fun w ↦ ∑ m : nT, φ (w m)) u := by
    rw [rlsVectorObjective_def, rlsVectorObjective_def, hmulVec]
    congr 1
    simp only [Function.comp_apply]
    exact Equiv.sum_comp σ fun m ↦ φ (u m)
  constructor
  · rintro ⟨hv, hmin⟩
    refine ⟨fun m ↦ by simpa using hv (σ.symm m), fun w hw ↦ ?_⟩
    have hwσ : ∀ m : nT, (w ∘ σ) m ∈ X0 := fun m ↦ hw (σ m)
    have hle := hmin (w ∘ σ) hwσ
    rwa [hobj v, hobj w] at hle
  · rintro ⟨hv, hmin⟩
    refine ⟨fun m ↦ hv (σ m), fun w hw ↦ ?_⟩
    have hwσ : ∀ m : nT, (w ∘ σ.symm) m ∈ X0 := fun m ↦ hw (σ.symm m)
    have hcomp : (w ∘ σ.symm) ∘ σ = w := by
      ext m
      simp
    have hle := hmin (w ∘ σ.symm) hwσ
    rw [← hobj v, ← hobj (w ∘ σ.symm), hcomp] at hle
    exact hle

/-- Scalar regularized least-squares (RLS) objective `v ↦ τ⁻¹ * ‖y - v‖ ^ 2 + φ v`. -/
def rlsScalarObjective (τ : ℝ) (y : ℂ) (φ : ℂ → ℝ) (v : ℂ) : ℝ :=
  τ⁻¹ * ‖y - v‖ ^ 2 + φ v

/-- Definitional unfolding of `PaperLib.InformationTheory.rlsScalarObjective`. -/
theorem rlsScalarObjective_def (τ : ℝ) (y : ℂ) (φ : ℂ → ℝ) (v : ℂ) :
    rlsScalarObjective τ y φ v = τ⁻¹ * ‖y - v‖ ^ 2 + φ v := by
  rw [rlsScalarObjective]

/-- `IsScalarRLSMinimizer X0 τ y φ v` asserts that `v ∈ X0` globally minimizes
`rlsScalarObjective τ y φ` over `X0`. -/
def IsScalarRLSMinimizer (X0 : Set ℂ) (τ : ℝ) (y : ℂ) (φ : ℂ → ℝ) (v : ℂ) : Prop :=
  v ∈ X0 ∧ ∀ w ∈ X0, rlsScalarObjective τ y φ v ≤ rlsScalarObjective τ y φ w

/-- Definitional unfolding of `PaperLib.InformationTheory.IsScalarRLSMinimizer`. -/
theorem isScalarRLSMinimizer_def (X0 : Set ℂ) (τ : ℝ) (y : ℂ) (φ : ℂ → ℝ) (v : ℂ) :
    IsScalarRLSMinimizer X0 τ y φ v =
      (v ∈ X0 ∧ ∀ w ∈ X0, rlsScalarObjective τ y φ v ≤ rlsScalarObjective τ y φ w) := by
  rw [IsScalarRLSMinimizer]

/-- Equivalence characterization of `PaperLib.InformationTheory.IsScalarRLSMinimizer`. -/
@[grind =]
theorem isScalarRLSMinimizer_iff (X0 : Set ℂ) (τ : ℝ) (y : ℂ) (φ : ℂ → ℝ) (v : ℂ) :
    IsScalarRLSMinimizer X0 τ y φ v ↔
      (v ∈ X0 ∧ ∀ w ∈ X0, rlsScalarObjective τ y φ v ≤ rlsScalarObjective τ y φ w) := by
  rw [isScalarRLSMinimizer_def]

/-! ### 2. Canonical Signal Priors, Fixed-Point Equations, and Replica Symmetry -/

/-- The standard scalar proper complex Gaussian law `CN(0, 1)` on `ℂ`, obtained by projecting
coordinate `0` of `TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1`. -/
def stdProperComplexScalarLaw : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z : Fin 1 → ℂ ↦ z 0)

/-- Definitional unfolding of `PaperLib.InformationTheory.stdProperComplexScalarLaw`. -/
theorem stdProperComplexScalarLaw_def :
    stdProperComplexScalarLaw =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
        (fun z : Fin 1 → ℂ ↦ z 0) := by
  rw [stdProperComplexScalarLaw]

/-- `PaperLib.InformationTheory.stdProperComplexScalarLaw` is a Borel probability measure on
`ℂ`. -/
instance instIsProbabilityMeasureStdProperComplexScalarLaw :
    IsProbabilityMeasure stdProperComplexScalarLaw := by
  rw [stdProperComplexScalarLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr
    inferInstance

/-- The real part of `z ~ CN(0, 1)` (`stdProperComplexScalarLaw`) has law `gaussianReal 0 (1 / 2)`.
-/
@[simp]
theorem map_re_stdProperComplexScalarLaw :
    stdProperComplexScalarLaw.map Complex.re = ProbabilityTheory.gaussianReal 0 (1 / 2) := by
  have h2 := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
  simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero,
    Matrix.one_apply_eq, Complex.one_re] at h2
  have hfst := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν.map Prod.fst) h2
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod] at hfst
  have hhalf : ((1 : ℝ) / 2).toNNReal = (1 / 2 : ℝ≥0) := by
    ext
    simp
  simp only [measure_univ, one_smul, Function.comp_def, hhalf] at hfst
  rw [stdProperComplexScalarLaw_def,
    Measure.map_map Complex.continuous_re.measurable (measurable_pi_apply 0)]
  exact hfst

/-- The mean of `stdProperComplexScalarLaw` is `0`. -/
@[simp]
theorem integral_id_stdProperComplexScalarLaw :
    ∫ z : ℂ, z ∂stdProperComplexScalarLaw = 0 := by
  rw [stdProperComplexScalarLaw_def]
  change ∫ z : ℂ, id z ∂_ = 0
  rw [MeasureTheory.integral_map (φ := fun z : Fin 1 → ℂ ↦ z 0) (f := id)
    (measurable_pi_apply 0).aemeasurable continuous_id.aestronglyMeasurable]
  have hz0 : Integrable (fun z : Fin 1 → ℂ ↦ z 0)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 0 1
      (by norm_num)).integrable le_rfl
  have hint : Integrable id
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) := by
    have heq : id = ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm.toContinuousLinearMap) ∘
        (fun z : Fin 1 → ℂ ↦ z 0) := by
      ext z i
      exact congrArg z (Subsingleton.elim i 0)
    rw [heq]
    exact ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm.toContinuousLinearMap).integrable_comp
      hz0
  have hproj :
      (∫ z : Fin 1 → ℂ, z 0 ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1))
          (∫ z : Fin 1 → ℂ, z
            ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).integral_comp_id_comm
      hint
  change ∫ z : Fin 1 → ℂ, z 0 ∂_ = 0
  rw [hproj, TauCeti.Probability.integral_id_properComplexGaussianMeasure, map_zero]

/-- The squared modulus `z ↦ ‖z‖ ^ 2` is integrable under `stdProperComplexScalarLaw`. -/
theorem integrable_norm_sq_stdProperComplexScalarLaw :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdProperComplexScalarLaw := by
  rw [stdProperComplexScalarLaw_def,
    integrable_map_measure (f := fun z : Fin 1 → ℂ ↦ z 0) (g := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop) (measurable_pi_apply 0).aemeasurable]
  simpa [Function.comp_def] using
    TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) 1 0

/-- The second moment `∫ z, ‖z‖ ^ 2 ∂stdProperComplexScalarLaw` equals `1`. -/
@[simp]
theorem integral_norm_sq_stdProperComplexScalarLaw :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂stdProperComplexScalarLaw = 1 := by
  rw [stdProperComplexScalarLaw_def,
    MeasureTheory.integral_map (φ := fun z : Fin 1 → ℂ ↦ z 0) (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (measurable_pi_apply 0).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) _)]
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0

/-- The two-block independent product law on `nT → ℂ` assigning coordinate `m ∈ S` the signal
law `μIn` and coordinate `m ∉ S` the inactive law `μOut` (typically `Measure.dirac 0`). -/
def asymmetricTwoBlockLaw {nT : Type*} [Fintype nT]
    (S : Finset nT) (μIn μOut : Measure ℂ) : Measure (nT → ℂ) :=
  Measure.pi (fun m : nT ↦ @ite _ (m ∈ S) (Classical.propDecidable _) μIn μOut)

/-- Definitional unfolding of `PaperLib.InformationTheory.asymmetricTwoBlockLaw`. -/
theorem asymmetricTwoBlockLaw_def {nT : Type*} [Fintype nT]
    (S : Finset nT) (μIn μOut : Measure ℂ) :
    asymmetricTwoBlockLaw S μIn μOut =
      Measure.pi (fun m : nT ↦ @ite _ (m ∈ S) (Classical.propDecidable _) μIn μOut) := by
  rw [asymmetricTwoBlockLaw]

/-- Under `[DecidableEq nT]`, `asymmetricTwoBlockLaw S μIn μOut` equals
`Measure.pi (fun m ↦ if m ∈ S then μIn else μOut)`. -/
theorem asymmetricTwoBlockLaw_eq_pi {nT : Type*} [Fintype nT] [DecidableEq nT]
    (S : Finset nT) (μIn μOut : Measure ℂ) :
    asymmetricTwoBlockLaw S μIn μOut =
      Measure.pi (fun m : nT ↦ if m ∈ S then μIn else μOut) := by
  rw [asymmetricTwoBlockLaw_def]
  congr 1
  ext m
  split_ifs <;> rfl

/-- `asymmetricTwoBlockLaw S μIn μOut` is a probability measure whenever `μIn` and `μOut` are. -/
instance instIsProbabilityMeasureAsymmetricTwoBlockLaw {nT : Type*} [Fintype nT]
    (S : Finset nT) (μIn μOut : Measure ℂ)
    [IsProbabilityMeasure μIn] [IsProbabilityMeasure μOut] :
    IsProbabilityMeasure (asymmetricTwoBlockLaw S μIn μOut) := by
  classical
  rw [asymmetricTwoBlockLaw_def]
  have : ∀ m : nT, IsProbabilityMeasure (if m ∈ S then μIn else μOut) := fun m ↦ by
    split_ifs <;> infer_instance
  convert (inferInstance : IsProbabilityMeasure
    (Measure.pi (fun m : nT ↦ if m ∈ S then μIn else μOut)))

/-- Permuting coordinates by `x ↦ x ∘ σ` transforms `asymmetricTwoBlockLaw S μIn μOut` into
`asymmetricTwoBlockLaw (S.preimage σ σ.injective.injOn) μIn μOut`. -/
theorem asymmetricTwoBlockLaw_map_comp_perm {nT : Type*} [Fintype nT]
    (S : Finset nT) (μIn μOut : Measure ℂ)
    [IsProbabilityMeasure μIn] [IsProbabilityMeasure μOut] (σ : Equiv.Perm nT) :
    (asymmetricTwoBlockLaw S μIn μOut).map (fun x : nT → ℂ ↦ x ∘ σ) =
      asymmetricTwoBlockLaw (S.preimage σ σ.injective.injOn) μIn μOut := by
  classical
  let μ : nT → Measure ℂ := fun m ↦ @ite _ (m ∈ S) (Classical.propDecidable _) μIn μOut
  have : ∀ m, IsProbabilityMeasure (μ m) := fun m ↦ by
    dsimp [μ]
    split_ifs <;> infer_instance
  have hpi : (Measure.pi μ).map (fun x : nT → ℂ ↦ x ∘ σ) =
      Measure.pi (fun m ↦ μ (σ m)) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hmap_pi : Measurable (fun x : nT → ℂ ↦ x ∘ σ) :=
      measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (σ m)
    rw [Measure.map_apply hmap_pi (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : nT → ℂ ↦ x ∘ σ) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun m ↦ s (σ.symm m)) := by
      ext x
      simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
      exact ⟨fun h m ↦ by simpa using h (σ.symm m), fun h m ↦ by simpa using h (σ m)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv σ.symm (fun m ↦ μ m (s (σ.symm m)))
      (fun m ↦ μ (σ m) (s m)) fun m ↦ by simp
  rw [asymmetricTwoBlockLaw_def, asymmetricTwoBlockLaw_def]
  change (Measure.pi μ).map (fun x : nT → ℂ ↦ x ∘ σ) = _
  rw [hpi]
  congr 1
  funext m
  dsimp [μ]
  simp only [Finset.mem_preimage]
  split_ifs <;> rfl

/-- The single-letter sparse signal mixture prior `coupledSignalPrior η μs`:
`(1 - η) • Measure.dirac 0 + η • μs`, matching `x = ψ s` with `ψ ~ Bernoulli(η)` and
`s ~ μs` independent. -/
def coupledSignalPrior (η : ℝ) (μs : Measure ℂ) : Measure ℂ :=
  ENNReal.ofReal (1 - η) • Measure.dirac (0 : ℂ) + ENNReal.ofReal η • μs

/-- Definitional unfolding of `PaperLib.InformationTheory.coupledSignalPrior`. -/
theorem coupledSignalPrior_def (η : ℝ) (μs : Measure ℂ) :
    coupledSignalPrior η μs =
      ENNReal.ofReal (1 - η) • Measure.dirac (0 : ℂ) + ENNReal.ofReal η • μs := by
  rw [coupledSignalPrior]

/-- When `0 ≤ η ≤ 1` and `μs` is a probability measure, `coupledSignalPrior η μs` is a
probability measure. -/
theorem isProbabilityMeasure_coupledSignalPrior {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (μs : Measure ℂ) [IsProbabilityMeasure μs] :
    IsProbabilityMeasure (coupledSignalPrior η μs) := by
  refine ⟨?_⟩
  rw [coupledSignalPrior_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hη1) hη0]
  simp

/-- Integration formula against `coupledSignalPrior η μs` for `0 ≤ η ≤ 1`. -/
theorem integral_coupledSignalPrior {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (μs : Measure ℂ) {g : ℂ → ℝ} (hg : Integrable g μs) :
    ∫ x : ℂ, g x ∂coupledSignalPrior η μs = (1 - η) * g 0 + η * ∫ s : ℂ, g s ∂μs := by
  rw [coupledSignalPrior_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (hg.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hη1), ENNReal.toReal_ofReal hη0, smul_eq_mul,
    smul_eq_mul]

/-- The decoupled scalar replica-symmetry fixed-point equations (`cStar, qStar`) together with
domain, positivity, differentiability, scalar RLS optimality, and integrability conditions. -/
def IsDecoupledRSFixedPoint (R : ℝ → ℝ) (D : Set ℝ) (σSq η : ℝ) (μs : Measure ℂ)
    (X0 : Set ℂ) (φ : ℂ → ℝ) (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ) : Prop :=
  let τ : ℝ := decoupledVarianceTau R cStar;
  let θ : ℝ := decoupledNoiseStdTheta R σSq cStar qStar;
  let μDec : Measure (ℂ × ℂ) := (coupledSignalPrior η μs).prod stdProperComplexScalarLaw;
  -cStar ∈ D ∧
  0 < R (-cStar) ∧
  DifferentiableAt ℝ (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) cStar ∧
  0 ≤ deriv (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) cStar ∧
  (∀ y : ℂ, IsScalarRLSMinimizer X0 τ y φ (xStarScalar τ y)) ∧
  Integrable (fun p : ℂ × ℂ ↦
    ((xStarScalar τ (p.1 + θ * p.2) - p.1) * star p.2).re) μDec ∧
  Integrable (fun p : ℂ × ℂ ↦ ‖xStarScalar τ (p.1 + θ * p.2) - p.1‖ ^ 2) μDec ∧
  cStar * θ = τ * ∫ p : ℂ × ℂ,
    ((xStarScalar τ (p.1 + θ * p.2) - p.1) * star p.2).re ∂μDec ∧
  qStar = ∫ p : ℂ × ℂ, ‖xStarScalar τ (p.1 + θ * p.2) - p.1‖ ^ 2 ∂μDec

/-- Definitional unfolding of `PaperLib.InformationTheory.IsDecoupledRSFixedPoint`. -/
theorem isDecoupledRSFixedPoint_def (R : ℝ → ℝ) (D : Set ℝ) (σSq η : ℝ) (μs : Measure ℂ)
    (X0 : Set ℂ) (φ : ℂ → ℝ) (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ) :
    IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar =
      (let τ : ℝ := decoupledVarianceTau R cStar;
      let θ : ℝ := decoupledNoiseStdTheta R σSq cStar qStar;
      let μDec : Measure (ℂ × ℂ) := (coupledSignalPrior η μs).prod stdProperComplexScalarLaw;
      -cStar ∈ D ∧
      0 < R (-cStar) ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) cStar ∧
      0 ≤ deriv (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) cStar ∧
      (∀ y : ℂ, IsScalarRLSMinimizer X0 τ y φ (xStarScalar τ y)) ∧
      Integrable (fun p : ℂ × ℂ ↦
        ((xStarScalar τ (p.1 + θ * p.2) - p.1) * star p.2).re) μDec ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖xStarScalar τ (p.1 + θ * p.2) - p.1‖ ^ 2) μDec ∧
      cStar * θ = τ * ∫ p : ℂ × ℂ,
        ((xStarScalar τ (p.1 + θ * p.2) - p.1) * star p.2).re ∂μDec ∧
      qStar = ∫ p : ℂ × ℂ, ‖xStarScalar τ (p.1 + θ * p.2) - p.1‖ ^ 2 ∂μDec) := by
  rw [IsDecoupledRSFixedPoint]

/-- Equivalence characterization of `PaperLib.InformationTheory.IsDecoupledRSFixedPoint`. -/
@[grind =]
theorem isDecoupledRSFixedPoint_iff (R : ℝ → ℝ) (D : Set ℝ) (σSq η : ℝ) (μs : Measure ℂ)
    (X0 : Set ℂ) (φ : ℂ → ℝ) (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ) :
    IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar ↔
      (let τ : ℝ := decoupledVarianceTau R cStar;
      let θ : ℝ := decoupledNoiseStdTheta R σSq cStar qStar;
      let μDec : Measure (ℂ × ℂ) := (coupledSignalPrior η μs).prod stdProperComplexScalarLaw;
      -cStar ∈ D ∧
      0 < R (-cStar) ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) cStar ∧
      0 ≤ deriv (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) cStar ∧
      (∀ y : ℂ, IsScalarRLSMinimizer X0 τ y φ (xStarScalar τ y)) ∧
      Integrable (fun p : ℂ × ℂ ↦
        ((xStarScalar τ (p.1 + θ * p.2) - p.1) * star p.2).re) μDec ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖xStarScalar τ (p.1 + θ * p.2) - p.1‖ ^ 2) μDec ∧
      cStar * θ = τ * ∫ p : ℂ × ℂ,
        ((xStarScalar τ (p.1 + θ * p.2) - p.1) * star p.2).re ∂μDec ∧
      qStar = ∫ p : ℂ × ℂ, ‖xStarScalar τ (p.1 + θ * p.2) - p.1‖ ^ 2 ∂μDec) := by
  rw [isDecoupledRSFixedPoint_def]

/-- Average normalized distortion of a vector RLS estimator under a two-block product prior
with active support `S`, right unitarily invariant channel `μH`, and additive proper complex
Gaussian noise `CN(0, σSq • 1)`. -/
def twoBlockVectorDistortion {nR nT : ℕ}
    (μH : Measure (Matrix (Fin nR) (Fin nT) ℂ)) (σSq : ℝ) (μs : Measure ℂ)
    (S : Finset (Fin nT)) (FD : ℂ → ℂ → ℝ)
    (xStarVec : Matrix (Fin nR) (Fin nT) ℂ → (Fin nR → ℂ) → (Fin nT → ℂ)) : ℝ :=
  ∫ p : Matrix (Fin nR) (Fin nT) ℂ × (Fin nT → ℂ) × (Fin nR → ℂ),
    (nT : ℝ)⁻¹ * ∑ m : Fin nT, FD (xStarVec p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m)
    ∂(μH.prod ((asymmetricTwoBlockLaw S μs (Measure.dirac 0)).prod
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR → ℂ) ((σSq : ℂ) • 1))))

/-- Definitional unfolding of `PaperLib.InformationTheory.twoBlockVectorDistortion`. -/
theorem twoBlockVectorDistortion_def {nR nT : ℕ}
    (μH : Measure (Matrix (Fin nR) (Fin nT) ℂ)) (σSq : ℝ) (μs : Measure ℂ)
    (S : Finset (Fin nT)) (FD : ℂ → ℂ → ℝ)
    (xStarVec : Matrix (Fin nR) (Fin nT) ℂ → (Fin nR → ℂ) → (Fin nT → ℂ)) :
    twoBlockVectorDistortion μH σSq μs S FD xStarVec =
      ∫ p : Matrix (Fin nR) (Fin nT) ℂ × (Fin nT → ℂ) × (Fin nR → ℂ),
        (nT : ℝ)⁻¹ * ∑ m : Fin nT, FD (xStarVec p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m)
        ∂(μH.prod ((asymmetricTwoBlockLaw S μs (Measure.dirac 0)).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR → ℂ)
            ((σSq : ℂ) • 1)))) := by
  rw [twoBlockVectorDistortion]

/-- Decoupled scalar average distortion `D_asy(c, q)` under `coupledSignalPrior η μs` and
independent `stdProperComplexScalarLaw`. -/
def decoupledScalarDistortion (R : ℝ → ℝ) (σSq η : ℝ) (μs : Measure ℂ)
    (FD : ℂ → ℂ → ℝ) (xStarScalar : ℝ → ℂ → ℂ) (c q : ℝ) : ℝ :=
  ∫ p : ℂ × ℂ,
    FD (xStarScalar (decoupledVarianceTau R c)
      (p.1 + decoupledNoiseStdTheta R σSq c q * p.2)) p.1
    ∂((coupledSignalPrior η μs).prod stdProperComplexScalarLaw)

/-- Definitional unfolding of `PaperLib.InformationTheory.decoupledScalarDistortion`. -/
theorem decoupledScalarDistortion_def (R : ℝ → ℝ) (σSq η : ℝ) (μs : Measure ℂ)
    (FD : ℂ → ℂ → ℝ) (xStarScalar : ℝ → ℂ → ℂ) (c q : ℝ) :
    decoupledScalarDistortion R σSq η μs FD xStarScalar c q =
      ∫ p : ℂ × ℂ,
        FD (xStarScalar (decoupledVarianceTau R c)
          (p.1 + decoupledNoiseStdTheta R σSq c q * p.2)) p.1
        ∂((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) := by
  rw [decoupledScalarDistortion]

/-- Asymmetric replica-symmetry decoupling predicate for a two-block MIMO RLS sequence
`k ↦ (N k, M k, μH k, S k)` at fixed point `(cStar, qStar)`. -/
def AsymmetricReplicaSymmetryAt
    (N M : ℕ → ℕ)
    (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
    (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
    (ξ σSq η : ℝ) (μs : Measure ℂ)
    (S : ∀ k : ℕ, Finset (Fin (M k)))
    (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
    (xStarVec : ∀ k : ℕ, Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
    (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ) : Prop :=
  0 < ξ ∧
  0 ≤ σSq ∧
  0 ≤ η ∧
  η ≤ 1 ∧
  (0 : ℂ) ∈ X0 ∧
  IsProbabilityMeasure μs ∧
  (∀ k : ℕ, 0 < N k) ∧
  (∀ k : ℕ, 0 < M k) ∧
  Tendsto M atTop atTop ∧
  Tendsto (fun k : ℕ ↦ (M k : ℝ) / (N k : ℝ)) atTop (𝓝 ξ) ∧
  (∀ k : ℕ, IsProbabilityMeasure (μH k)) ∧
  (∀ k : ℕ, IsRightUnitarilyInvariant (μH k)) ∧
  HasRealRTransform (ν : Measure ℝ) R D ∧
  (∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
    ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
      (fun k H ↦
        have : Nonempty (Fin (M k)) := hM k
        Matrix.spectralMeasure (Hᴴ * H)
          (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν) ∧
  Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) ∧
  (∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
    IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y)) ∧
  (∀ k : ℕ, Integrable
    (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
      (M k : ℝ)⁻¹ * ∑ m : Fin (M k), FD (xStarVec k p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m))
    ((μH k).prod ((asymmetricTwoBlockLaw (S k) μs (Measure.dirac 0)).prod
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ)
        ((σSq : ℂ) • 1))))) ∧
  Integrable (fun p : ℂ × ℂ ↦
    FD (xStarScalar (decoupledVarianceTau R cStar)
      (p.1 + decoupledNoiseStdTheta R σSq cStar qStar * p.2)) p.1)
    ((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) ∧
  IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar ∧
  Tendsto (fun k : ℕ ↦ twoBlockVectorDistortion (μH k) σSq μs (S k) FD (xStarVec k))
    atTop (𝓝 (decoupledScalarDistortion R σSq η μs FD xStarScalar cStar qStar))

/-- Definitional unfolding of `PaperLib.InformationTheory.AsymmetricReplicaSymmetryAt`. -/
theorem asymmetricReplicaSymmetryAt_def
    (N M : ℕ → ℕ) (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
    (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
    (ξ σSq η : ℝ) (μs : Measure ℂ) (S : ∀ k : ℕ, Finset (Fin (M k)))
    (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
    (xStarVec : ∀ k : ℕ, Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
    (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ) :
    AsymmetricReplicaSymmetryAt N M μH ν R D ξ σSq η μs S X0 φ FD
        xStarVec xStarScalar cStar qStar =
      (0 < ξ ∧ 0 ≤ σSq ∧ 0 ≤ η ∧ η ≤ 1 ∧ (0 : ℂ) ∈ X0 ∧ IsProbabilityMeasure μs ∧
      (∀ k : ℕ, 0 < N k) ∧ (∀ k : ℕ, 0 < M k) ∧ Tendsto M atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (M k : ℝ) / (N k : ℝ)) atTop (𝓝 ξ) ∧
      (∀ k : ℕ, IsProbabilityMeasure (μH k)) ∧
      (∀ k : ℕ, IsRightUnitarilyInvariant (μH k)) ∧
      HasRealRTransform (ν : Measure ℝ) R D ∧
      (∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
        ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
          (fun k H ↦
            have : Nonempty (Fin (M k)) := hM k
            Matrix.spectralMeasure (Hᴴ * H)
              (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν) ∧
      Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) ∧
      (∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
        IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y)) ∧
      (∀ k : ℕ, Integrable
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ m : Fin (M k), FD (xStarVec k p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m))
        ((μH k).prod ((asymmetricTwoBlockLaw (S k) μs (Measure.dirac 0)).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ)
            ((σSq : ℂ) • 1))))) ∧
      Integrable (fun p : ℂ × ℂ ↦
        FD (xStarScalar (decoupledVarianceTau R cStar)
          (p.1 + decoupledNoiseStdTheta R σSq cStar qStar * p.2)) p.1)
        ((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) ∧
      IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar ∧
      Tendsto (fun k : ℕ ↦ twoBlockVectorDistortion (μH k) σSq μs (S k) FD (xStarVec k))
        atTop (𝓝 (decoupledScalarDistortion R σSq η μs FD xStarScalar cStar qStar))) := by
  rw [AsymmetricReplicaSymmetryAt]

/-- Equivalence characterization of `PaperLib.InformationTheory.AsymmetricReplicaSymmetryAt`. -/
@[grind =]
theorem asymmetricReplicaSymmetryAt_iff
    (N M : ℕ → ℕ) (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
    (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
    (ξ σSq η : ℝ) (μs : Measure ℂ) (S : ∀ k : ℕ, Finset (Fin (M k)))
    (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
    (xStarVec : ∀ k : ℕ, Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
    (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ) :
    AsymmetricReplicaSymmetryAt N M μH ν R D ξ σSq η μs S X0 φ FD
        xStarVec xStarScalar cStar qStar ↔
      (0 < ξ ∧ 0 ≤ σSq ∧ 0 ≤ η ∧ η ≤ 1 ∧ (0 : ℂ) ∈ X0 ∧ IsProbabilityMeasure μs ∧
      (∀ k : ℕ, 0 < N k) ∧ (∀ k : ℕ, 0 < M k) ∧ Tendsto M atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (M k : ℝ) / (N k : ℝ)) atTop (𝓝 ξ) ∧
      (∀ k : ℕ, IsProbabilityMeasure (μH k)) ∧
      (∀ k : ℕ, IsRightUnitarilyInvariant (μH k)) ∧
      HasRealRTransform (ν : Measure ℝ) R D ∧
      (∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
        ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
          (fun k H ↦
            have : Nonempty (Fin (M k)) := hM k
            Matrix.spectralMeasure (Hᴴ * H)
              (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν) ∧
      Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) ∧
      (∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
        IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y)) ∧
      (∀ k : ℕ, Integrable
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ m : Fin (M k), FD (xStarVec k p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m))
        ((μH k).prod ((asymmetricTwoBlockLaw (S k) μs (Measure.dirac 0)).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ)
            ((σSq : ℂ) • 1))))) ∧
      Integrable (fun p : ℂ × ℂ ↦
        FD (xStarScalar (decoupledVarianceTau R cStar)
          (p.1 + decoupledNoiseStdTheta R σSq cStar qStar * p.2)) p.1)
        ((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) ∧
      IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar ∧
      Tendsto (fun k : ℕ ↦ twoBlockVectorDistortion (μH k) σSq μs (S k) FD (xStarVec k))
        atTop (𝓝 (decoupledScalarDistortion R σSq η μs FD xStarScalar cStar qStar))) := by
  rw [asymmetricReplicaSymmetryAt_def]

/-- **Convex Asymmetric Replica-Symmetry Conjecture** (Bereyhi–Müller–Schulz-Baldes 2019;
Bereyhi–Müller, ICASSP 2018): for any right unitarily invariant MIMO channel sequence with
real-axis $R$-transform `R` on `D`, positive noise `σSq > 0`, compact convex constraint set `X0`
containing `0`, continuous convex regularizer `φ`, compactly supported signal law `μs`,
two-block support sequence `S k` of asymptotic density `η ∈ [0, 1]`, continuous distortion `FD`,
and unique decoupled RS fixed point `(cStar, qStar)`, the normalized vector RLS distortion converges
to the decoupled scalar distortion (`AsymmetricReplicaSymmetryAt`). -/
def AsymmetricReplicaSymmetryConjecture : Prop :=
  ∀ (N M : ℕ → ℕ)
    (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
    (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
    (ξ σSq η : ℝ) (μs : Measure ℂ)
    (S : ∀ k : ℕ, Finset (Fin (M k)))
    (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
    (xStarVec : ∀ k : ℕ, Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
    (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ),
    0 < ξ →
    0 < σSq →
    0 ≤ η →
    η ≤ 1 →
    (0 : ℂ) ∈ X0 →
    IsCompact X0 →
    Convex ℝ X0 →
    Continuous φ →
    ConvexOn ℝ X0 φ →
    Continuous (Function.uncurry FD) →
    IsProbabilityMeasure μs →
    IsCompact (μs.support) →
    (∀ k : ℕ, 0 < N k) →
    (∀ k : ℕ, 0 < M k) →
    Tendsto M atTop atTop →
    Tendsto (fun k : ℕ ↦ (M k : ℝ) / (N k : ℝ)) atTop (𝓝 ξ) →
    (∀ k : ℕ, IsProbabilityMeasure (μH k)) →
    (∀ k : ℕ, IsRightUnitarilyInvariant (μH k)) →
    HasRealRTransform (ν : Measure ℝ) R D →
    (∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
      ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
        (fun k H ↦
          have : Nonempty (Fin (M k)) := hM k
          Matrix.spectralMeasure (Hᴴ * H)
            (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν) →
    Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) →
    (∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
      IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y)) →
    (∀ k : ℕ, Measurable (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (N k) → ℂ) ↦
      xStarVec k p.1 p.2)) →
    IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar →
    (∀ c q : ℝ, IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar c q →
      c = cStar ∧ q = qStar) →
    AsymmetricReplicaSymmetryAt N M μH ν R D ξ σSq η μs S X0 φ FD
      xStarVec xStarScalar cStar qStar

/-- Definitional unfolding of `PaperLib.InformationTheory.AsymmetricReplicaSymmetryConjecture`. -/
theorem asymmetricReplicaSymmetryConjecture_def :
    AsymmetricReplicaSymmetryConjecture =
      (∀ (N M : ℕ → ℕ)
        (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
        (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
        (ξ σSq η : ℝ) (μs : Measure ℂ)
        (S : ∀ k : ℕ, Finset (Fin (M k)))
        (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
        (xStarVec : ∀ k : ℕ,
          Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
        (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ),
        0 < ξ →
        0 < σSq →
        0 ≤ η →
        η ≤ 1 →
        (0 : ℂ) ∈ X0 →
        IsCompact X0 →
        Convex ℝ X0 →
        Continuous φ →
        ConvexOn ℝ X0 φ →
        Continuous (Function.uncurry FD) →
        IsProbabilityMeasure μs →
        IsCompact (μs.support) →
        (∀ k : ℕ, 0 < N k) →
        (∀ k : ℕ, 0 < M k) →
        Tendsto M atTop atTop →
        Tendsto (fun k : ℕ ↦ (M k : ℝ) / (N k : ℝ)) atTop (𝓝 ξ) →
        (∀ k : ℕ, IsProbabilityMeasure (μH k)) →
        (∀ k : ℕ, IsRightUnitarilyInvariant (μH k)) →
        HasRealRTransform (ν : Measure ℝ) R D →
        (∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
          ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
            (fun k H ↦
              have : Nonempty (Fin (M k)) := hM k
              Matrix.spectralMeasure (Hᴴ * H)
                (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν) →
        Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) →
        (∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
          IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y)) →
        (∀ k : ℕ, Measurable (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (N k) → ℂ) ↦
          xStarVec k p.1 p.2)) →
        IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar →
        (∀ c q : ℝ, IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar c q →
          c = cStar ∧ q = qStar) →
        AsymmetricReplicaSymmetryAt N M μH ν R D ξ σSq η μs S X0 φ FD
          xStarVec xStarScalar cStar qStar) := by
  rw [AsymmetricReplicaSymmetryConjecture]

/-- Equivalence characterization of
`PaperLib.InformationTheory.AsymmetricReplicaSymmetryConjecture`. -/
@[grind =]
theorem asymmetricReplicaSymmetryConjecture_iff :
    AsymmetricReplicaSymmetryConjecture ↔
      (∀ (N M : ℕ → ℕ)
        (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
        (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
        (ξ σSq η : ℝ) (μs : Measure ℂ)
        (S : ∀ k : ℕ, Finset (Fin (M k)))
        (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
        (xStarVec : ∀ k : ℕ,
          Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
        (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ),
        0 < ξ →
        0 < σSq →
        0 ≤ η →
        η ≤ 1 →
        (0 : ℂ) ∈ X0 →
        IsCompact X0 →
        Convex ℝ X0 →
        Continuous φ →
        ConvexOn ℝ X0 φ →
        Continuous (Function.uncurry FD) →
        IsProbabilityMeasure μs →
        IsCompact (μs.support) →
        (∀ k : ℕ, 0 < N k) →
        (∀ k : ℕ, 0 < M k) →
        Tendsto M atTop atTop →
        Tendsto (fun k : ℕ ↦ (M k : ℝ) / (N k : ℝ)) atTop (𝓝 ξ) →
        (∀ k : ℕ, IsProbabilityMeasure (μH k)) →
        (∀ k : ℕ, IsRightUnitarilyInvariant (μH k)) →
        HasRealRTransform (ν : Measure ℝ) R D →
        (∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
          ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
            (fun k H ↦
              have : Nonempty (Fin (M k)) := hM k
              Matrix.spectralMeasure (Hᴴ * H)
                (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν) →
        Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) →
        (∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
          IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y)) →
        (∀ k : ℕ, Measurable (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (N k) → ℂ) ↦
          xStarVec k p.1 p.2)) →
        IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar →
        (∀ c q : ℝ, IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar c q →
          c = cStar ∧ q = qStar) →
        AsymmetricReplicaSymmetryAt N M μH ν R D ξ σSq η μs S X0 φ FD
          xStarVec xStarScalar cStar qStar) := by
  rw [asymmetricReplicaSymmetryConjecture_def]

private lemma sum_norm_sq_mulVec_of_conjTranspose_mul_self {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℂ} (hH : Hᴴ * H = 1) (u : n → ℂ) :
    ∑ i : n, ‖(H *ᵥ u) i‖ ^ 2 = ∑ j : n, ‖u j‖ ^ 2 := by
  have h1 : ∑ i : n, ‖(H *ᵥ u) i‖ ^ 2 = Complex.re (star (H *ᵥ u) ⬝ᵥ (H *ᵥ u)) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : ∑ j : n, ‖u j‖ ^ 2 = Complex.re (star u ⬝ᵥ u) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2]
  have hquad : star (H *ᵥ u) ⬝ᵥ (H *ᵥ u) = star u ⬝ᵥ u := by
    calc star (H *ᵥ u) ⬝ᵥ (H *ᵥ u)
        = (star u ᵥ* Hᴴ) ⬝ᵥ (H *ᵥ u) := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Hᴴ *ᵥ (H *ᵥ u)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ ((Hᴴ * H) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ u := by rw [hH, Matrix.one_mulVec]
  rw [hquad]

private lemma spectralMeasure_one_eq_dirac_one (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    ((1 : Matrix n n ℂ).spectralMeasure Matrix.isHermitian_one : Measure ℝ) = Measure.dirac 1 := by
  have h1 : (1 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_one
  have heig : ∀ i : n, h1.eigenvalues i = 1 := by
    intro i
    let U : Matrix n n ℂ := (h1.eigenvectorUnitary : Matrix n n ℂ)
    have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp h1.eigenvectorUnitary.prop
    have hspec : (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) * star U :=
      h1.spectral_theorem
    have hdiag : (1 : Matrix n n ℂ) = Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) := by
      calc (1 : Matrix n n ℂ)
          = star U * (1 : Matrix n n ℂ) * U := by rw [Matrix.mul_one, hU1]
        _ = star U * (U * Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) * star U) * U := by
            conv_lhs => rw [hspec]
        _ = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have hii := congrArg (fun M : Matrix n n ℂ ↦ M i i) hdiag
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Function.comp_apply,
      Complex.coe_algebraMap] at hii
    exact_mod_cast hii.symm
  ext s hs
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : ((Fintype.card n : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _), one_mul]

/-- **Unconditional non-vacuous intended-domain witness**: for the `Haar(U(k + 1))` channel
ensemble (`ξ = 1`, `ν = δ₁`, `R(ω) = 1`), zero regularization (`φ = 0`, `X0 = ℂ`), `σSq = 1`,
`η = 1 / 2`, `μs = δ₁`, and `FD(v, x) = ‖v - x‖ ^ 2`, `AsymmetricReplicaSymmetryAt` holds
unconditionally at fixed point `(cStar, qStar) = (1, 1)` under standard Lean axioms. -/
theorem exists_asymmetricReplicaSymmetryAt_haarUnitary :
    ∃ (N M : ℕ → ℕ)
      (μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ))
      (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (D : Set ℝ)
      (ξ σSq η : ℝ) (μs : Measure ℂ)
      (S : ∀ k : ℕ, Finset (Fin (M k)))
      (X0 : Set ℂ) (φ : ℂ → ℝ) (FD : ℂ → ℂ → ℝ)
      (xStarVec : ∀ k : ℕ, Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ))
      (xStarScalar : ℝ → ℂ → ℂ) (cStar qStar : ℝ),
      AsymmetricReplicaSymmetryAt N M μH ν R D ξ σSq η μs S X0 φ FD
        xStarVec xStarScalar cStar qStar := by
  let N : ℕ → ℕ := fun k ↦ k + 1
  let M : ℕ → ℕ := fun k ↦ k + 1
  let μH : ∀ k : ℕ, Measure (Matrix (Fin (N k)) (Fin (M k)) ℂ) := fun k ↦
    (Matrix.unitaryHaarMeasure (Fin (k + 1))).map
      (fun V : Matrix.unitaryGroup (Fin (k + 1)) ℂ ↦
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᴴ)
  let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
  let R : ℝ → ℝ := fun _ ↦ 1
  let D : Set ℝ := Set.univ
  let ξ : ℝ := 1
  let σSq : ℝ := 1
  let η : ℝ := 1 / 2
  let μs : Measure ℂ := Measure.dirac 1
  let S : ∀ k : ℕ, Finset (Fin (M k)) := fun k ↦
    Finset.univ.filter fun m : Fin (k + 1) ↦ m.val < (k + 1) / 2
  let X0 : Set ℂ := Set.univ
  let φ : ℂ → ℝ := fun _ ↦ 0
  let FD : ℂ → ℂ → ℝ := fun v x ↦ ‖v - x‖ ^ 2
  let xStarVec : ∀ k : ℕ,
      Matrix (Fin (N k)) (Fin (M k)) ℂ → (Fin (N k) → ℂ) → (Fin (M k) → ℂ) :=
    fun _ H y ↦ Hᴴ *ᵥ y
  let xStarScalar : ℝ → ℂ → ℂ := fun _ y ↦ y
  let cStar : ℝ := 1
  let qStar : ℝ := 1
  refine ⟨N, M, μH, ν, R, D, ξ, σSq, η, μs, S, X0, φ, FD, xStarVec, xStarScalar, cStar, qStar, ?_⟩
  have hmeasV (k : ℕ) : Measurable (fun V : Matrix.unitaryGroup (Fin (k + 1)) ℂ ↦
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) *
        (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᴴ) := by
    have hsub : Continuous
        (fun V : Matrix.unitaryGroup (Fin (k + 1)) ℂ ↦
          (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :=
      continuous_subtype_val
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.one_mul, Matrix.conjTranspose_apply]
    exact ((continuous_apply i).comp ((continuous_apply j).comp hsub)).star.measurable
  have hprob_μH : ∀ k : ℕ, IsProbabilityMeasure (μH k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (hmeasV k).aemeasurable).mpr inferInstance
  have hU_ae (k : ℕ) : ∀ᵐ H ∂(μH k), Hᴴ * H = 1 ∧ H * Hᴴ = 1 := by
    rw [ae_iff, Measure.map_apply (hmeasV k)]
    · have hpre : (fun V : Matrix.unitaryGroup (Fin (k + 1)) ℂ ↦
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) *
            (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᴴ) ⁻¹'
          {H | ¬ (Hᴴ * H = 1 ∧ H * Hᴴ = 1)} = ∅ := by
        ext V
        simp only [mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not,
          Matrix.one_mul, Matrix.conjTranspose_conjTranspose]
        have hmem := Matrix.mem_unitaryGroup_iff.mp V.2
        have hmem' := Matrix.mem_unitaryGroup_iff'.mp V.2
        rw [Matrix.star_eq_conjTranspose] at hmem hmem'
        exact ⟨hmem, hmem'⟩
      rw [hpre, measure_empty]
    · have hc_sum (f : Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ → ℂ)
          (hf : ∀ t, Continuous (f t)) :
          Continuous (fun H ↦ ∑ t : Fin (k + 1), f t H) := by
        have hrec : ∀ s : Finset (Fin (k + 1)),
            Continuous (fun H ↦ ∑ t ∈ s, f t H) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha hs =>
            simp_rw [Finset.sum_insert ha]
            exact Continuous.add (hf a) hs
        exact hrec Finset.univ
      have hc1 : Continuous (fun H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ Hᴴ * H) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine hc_sum _ fun t ↦ ?_
        have hti : Continuous (fun H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ H t i) :=
          (continuous_apply i).comp (continuous_apply t)
        have htj : Continuous (fun H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ H t j) :=
          (continuous_apply j).comp (continuous_apply t)
        exact hti.star.mul htj
      have hc2 : Continuous (fun H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ H * Hᴴ) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine hc_sum _ fun t ↦ ?_
        have hit : Continuous (fun H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ H i t) :=
          (continuous_apply t).comp (continuous_apply i)
        have hjt : Continuous (fun H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ H j t) :=
          (continuous_apply t).comp (continuous_apply j)
        exact hit.mul hjt.star
      exact ((isClosed_eq hc1 continuous_const).inter
        (isClosed_eq hc2 continuous_const)).measurableSet.compl
  have hspec : ∀ hM : ∀ k : ℕ, Nonempty (Fin (M k)),
      ProbabilityTheory.TendstoSpectralMeasureInProb atTop μH
        (fun k H ↦
          have : Nonempty (Fin (M k)) := hM k
          Matrix.spectralMeasure (Hᴴ * H)
            (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) ν := by
    intro hM
    refine ((ProbabilityTheory.tendstoSpectralMeasureInProb_const μH (fun _ ↦ ν) ν).mpr
      tendsto_const_nhds).congr (Eventually.of_forall fun k ↦ ?_)
    filter_upwards [hU_ae k] with H hH
    have : Nonempty (Fin (M k)) := hM k
    have heq_cp :
        (Matrix.spectralMeasure (Hᴴ * H)
          (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian) =
        (Matrix.spectralMeasure (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
          Matrix.isHermitian_one) :=
      Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (by rw [hH.1])
    rw [heq_cp]
    exact Subtype.ext (spectralMeasure_one_eq_dirac_one (Fin (k + 1))).symm
  have hdensity : Tendsto (fun k : ℕ ↦ ((S k).card : ℝ) / (M k : ℝ)) atTop (𝓝 η) := by
    have hcard (k : ℕ) : (S k).card = (k + 1) / 2 := by
      let e : {m : Fin (k + 1) // m.val < (k + 1) / 2} ≃ Fin ((k + 1) / 2) :=
        { toFun := fun m ↦ ⟨m.1.val, m.2⟩
          invFun := fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.div_le_self _ _)⟩, j.isLt⟩
          left_inv := fun m ↦ by ext; rfl
          right_inv := fun j ↦ by ext; rfl }
      rw [show (S k).card = Fintype.card {m : Fin (k + 1) // m.val < (k + 1) / 2} by
          simp [S, Fintype.card_subtype], Fintype.card_congr e, Fintype.card_fin]
    have hlo (k : ℕ) :
        1 / 2 - (2 * ((k + 1 : ℕ) : ℝ))⁻¹ ≤ ((S k).card : ℝ) / (M k : ℝ) := by
      have hdiv : ((k + 1 : ℕ) : ℝ) - 1 ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
        have hnat : k + 1 ≤ 2 * ((k + 1) / 2) + 1 := by omega
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      rw [hcard]
      change 1 / 2 - (2 * ((k + 1 : ℕ) : ℝ))⁻¹ ≤ (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hkpos]
      field_simp [hkpos.ne']
      linarith
    have hhi (k : ℕ) : ((S k).card : ℝ) / (M k : ℝ) ≤ 1 / 2 := by
      have hdiv : 2 * (((k + 1) / 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have hnat : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
        exact_mod_cast hnat
      rw [hcard]
      change (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hkpos]
      linarith
    have hlim_lo : Tendsto (fun k : ℕ ↦ 1 / 2 - (2 * ((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (1 / 2)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_const_nhds.pos_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 1)))
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlo hhi
  have hmin : ∀ k : ℕ, ∀ᵐ H ∂(μH k), ∀ y : Fin (N k) → ℂ,
      IsVectorRLSMinimizer X0 H y (fun v ↦ ∑ m : Fin (M k), φ (v m)) (xStarVec k H y) := by
    intro k
    filter_upwards [hU_ae k] with H hH y
    refine ⟨fun _ ↦ mem_univ _, fun w _ ↦ ?_⟩
    have hy : H *ᵥ (Hᴴ *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hH.2, Matrix.one_mulVec]
    rw [rlsVectorObjective_def, rlsVectorObjective_def]
    simp only [xStarVec, φ, hy, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hint_vec : ∀ k : ℕ, Integrable
      (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
        (M k : ℝ)⁻¹ * ∑ m : Fin (M k), FD (xStarVec k p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m))
      ((μH k).prod ((asymmetricTwoBlockLaw (S k) μs (Measure.dirac 0)).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ)
          ((σSq : ℂ) • 1)))) := by
    intro k
    let μX := asymmetricTwoBlockLaw (S k) μs (Measure.dirac 0)
    let μN := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ) ((σSq : ℂ) • 1)
    let μP := (μH k).prod (μX.prod μN)
    have hae_fst : ∀ᵐ p ∂μP, p.1ᴴ * p.1 = 1 ∧ p.1 * p.1ᴴ = 1 :=
      Measure.quasiMeasurePreserving_fst.ae (hU_ae k)
    have hae_eq :
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ m : Fin (M k),
            FD (xStarVec k p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m)) =ᵐ[μP]
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖p.2.2 i‖ ^ 2) := by
      filter_upwards [hae_fst] with p hp
      dsimp only [FD, xStarVec]
      congr 1
      have hvec : p.1ᴴ *ᵥ (p.1 *ᵥ p.2.1 + p.2.2) - p.2.1 = p.1ᴴ *ᵥ p.2.2 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hp.1, Matrix.one_mulVec, add_sub_cancel_left]
      have hsum : ∑ m : Fin (M k), ‖(p.1ᴴ *ᵥ (p.1 *ᵥ p.2.1 + p.2.2)) m - p.2.1 m‖ ^ 2 =
          ∑ m : Fin (M k), ‖(p.1ᴴ *ᵥ p.2.2) m‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by
          have := congrFun hvec m
          simp only [Pi.sub_apply] at this
          rw [this]
      rw [hsum]
      exact sum_norm_sq_mulVec_of_conjTranspose_mul_self
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hp.2) p.2.2
    have hμN_one : μN = TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ) 1 := by
      simp [μN, σSq]
    have hint_n : Integrable (fun n : Fin (N k) → ℂ ↦ (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖n i‖ ^ 2)
        μN := by
      rw [hμN_one]
      refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
      simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin (N k) → ℂ) 1 i
    have hmp : MeasurePreserving
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦ p.2.2)
        μP μN :=
      MeasurePreserving.comp measurePreserving_snd measurePreserving_snd
    have hmeas_g : Measurable
        (fun n : Fin (N k) → ℂ ↦ (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖n i‖ ^ 2) := by
      fun_prop
    have hint_p : Integrable
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖p.2.2 i‖ ^ 2) μP :=
      (integrable_map_measure (μ := μP) (f := fun p ↦ p.2.2)
        (g := fun n : Fin (N k) → ℂ ↦ (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖n i‖ ^ 2)
        hmeas_g.aestronglyMeasurable hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq])
    exact hint_p.congr hae_eq.symm
  have hvec_one (k : ℕ) :
      twoBlockVectorDistortion (μH k) σSq μs (S k) FD (xStarVec k) = 1 := by
    rw [twoBlockVectorDistortion_def]
    let μX := asymmetricTwoBlockLaw (S k) μs (Measure.dirac 0)
    let μN := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ) ((σSq : ℂ) • 1)
    let μP := (μH k).prod (μX.prod μN)
    have hae_fst : ∀ᵐ p ∂μP, p.1ᴴ * p.1 = 1 ∧ p.1 * p.1ᴴ = 1 :=
      Measure.quasiMeasurePreserving_fst.ae (hU_ae k)
    have hae_eq :
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ m : Fin (M k),
            FD (xStarVec k p.1 (p.1 *ᵥ p.2.1 + p.2.2) m) (p.2.1 m)) =ᵐ[μP]
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦
          (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖p.2.2 i‖ ^ 2) := by
      filter_upwards [hae_fst] with p hp
      dsimp only [FD, xStarVec]
      congr 1
      have hvec : p.1ᴴ *ᵥ (p.1 *ᵥ p.2.1 + p.2.2) - p.2.1 = p.1ᴴ *ᵥ p.2.2 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hp.1, Matrix.one_mulVec, add_sub_cancel_left]
      have hsum : ∑ m : Fin (M k), ‖(p.1ᴴ *ᵥ (p.1 *ᵥ p.2.1 + p.2.2)) m - p.2.1 m‖ ^ 2 =
          ∑ m : Fin (M k), ‖(p.1ᴴ *ᵥ p.2.2) m‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by
          have := congrFun hvec m
          simp only [Pi.sub_apply] at this
          rw [this]
      rw [hsum]
      exact sum_norm_sq_mulVec_of_conjTranspose_mul_self
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hp.2) p.2.2
    have hμN_one : μN = TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ) 1 := by
      simp [μN, σSq]
    have hmp : MeasurePreserving
        (fun p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ) ↦ p.2.2)
        μP μN :=
      MeasurePreserving.comp measurePreserving_snd measurePreserving_snd
    have hmeas_g : Measurable
        (fun n : Fin (N k) → ℂ ↦ (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖n i‖ ^ 2) := by
      fun_prop
    have hint_eq_map :
        ∫ p : Matrix (Fin (N k)) (Fin (M k)) ℂ × (Fin (M k) → ℂ) × (Fin (N k) → ℂ),
          (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖p.2.2 i‖ ^ 2 ∂μP =
        ∫ n : Fin (N k) → ℂ, (M k : ℝ)⁻¹ * ∑ i : Fin (N k), ‖n i‖ ^ 2 ∂μN := by
      rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
        hmeas_g.aestronglyMeasurable]
    rw [integral_congr_ae hae_eq, hint_eq_map,
      hμN_one, integral_const_mul, integral_finsetSum _ fun i _ ↦ by
        simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin (N k) → ℂ) 1 i]
    have hterm (i : Fin (N k)) :
        ∫ n : Fin (N k) → ℂ, ‖n i‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (N k) → ℂ) 1 = 1 := by
      simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin (N k) → ℂ) Matrix.PosSemidef.one i
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity : (M k : ℝ) ≠ 0)
  have hτ : decoupledVarianceTau R cStar = 1 := by
    rw [decoupledVarianceTau_def]
    norm_num [R]
  have hθ : decoupledNoiseStdTheta R σSq cStar qStar = 1 := by
    rw [decoupledNoiseStdTheta_def, hτ, one_mul]
    have hd : HasDerivAt (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) 1 cStar := by
      simpa [σSq, qStar, R] using ((hasDerivAt_id cStar).sub_const (1 : ℝ))
    rw [hd.deriv, Real.sqrt_one]
  have : IsProbabilityMeasure (coupledSignalPrior η μs) :=
    isProbabilityMeasure_coupledSignalPrior (by norm_num [η]) (by norm_num [η]) μs
  have hmeas_sq : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := by fun_prop
  have hsnd_map : Measure.map Prod.snd
      ((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) = stdProperComplexScalarLaw := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hint_norm_prod :
      Integrable (fun p : ℂ × ℂ ↦ ‖p.2‖ ^ 2)
        ((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) :=
    (integrable_map_measure (f := Prod.snd) (g := fun z : ℂ ↦ ‖z‖ ^ 2)
      hmeas_sq.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by rw [hsnd_map]; exact integrable_norm_sq_stdProperComplexScalarLaw)
  have hint_eq_prod :
      ∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 ∂((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) = 1 := by
    have h1 :
        ∫ z : ℂ, ‖z‖ ^ 2 ∂(Measure.map Prod.snd
          ((coupledSignalPrior η μs).prod stdProperComplexScalarLaw)) =
        ∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 ∂((coupledSignalPrior η μs).prod stdProperComplexScalarLaw) :=
      MeasureTheory.integral_map measurable_snd.aemeasurable hmeas_sq.aestronglyMeasurable
    rw [← h1, hsnd_map, integral_norm_sq_stdProperComplexScalarLaw]
  have hre_eq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hfp : IsDecoupledRSFixedPoint R D σSq η μs X0 φ xStarScalar cStar qStar := by
    rw [isDecoupledRSFixedPoint_iff]
    refine ⟨mem_univ _, by norm_num [R], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((hasDerivAt_id cStar).const_mul σSq |>.sub_const qStar |>.mul_const 1).differentiableAt
    · have hd : HasDerivAt (fun t : ℝ ↦ (σSq * t - qStar) * R (-t)) 1 cStar := by
        simpa [σSq, qStar, R] using ((hasDerivAt_id cStar).sub_const (1 : ℝ))
      rw [hd.deriv]
      norm_num
    · intro y
      refine ⟨mem_univ _, fun w _ ↦ ?_⟩
      rw [rlsScalarObjective_def, rlsScalarObjective_def, hτ, inv_one, one_mul]
      simp only [xStarScalar, φ, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      positivity
    · refine hint_norm_prod.congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [xStarScalar]
      rw [hθ, Complex.ofReal_one, one_mul, add_sub_cancel_left, hre_eq]
    · simpa [hθ, xStarScalar] using hint_norm_prod
    · rw [hτ, hθ, mul_one]
      dsimp only [cStar]
      rw [one_mul]
      simp_rw [xStarScalar, Complex.ofReal_one, one_mul, add_sub_cancel_left, hre_eq]
      exact hint_eq_prod.symm
    · simp [hθ, xStarScalar, hint_eq_prod, qStar]
  refine ⟨by norm_num [ξ], by norm_num [σSq], by norm_num [η], by norm_num [η], mem_univ _,
    inferInstance, fun k ↦ Nat.succ_pos k, fun k ↦ Nat.succ_pos k,
    tendsto_add_atTop_nat 1,
    tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (div_self (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)).symm),
    hprob_μH,
    fun k ↦ isRightUnitarilyInvariant_map_mul_haar
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
    hasRealRTransform_dirac 1,
    hspec, hdensity, hmin, hint_vec,
    by simpa [FD, hθ, xStarScalar] using hint_norm_prod,
    hfp, ?_⟩
  have hdec : decoupledScalarDistortion R σSq η μs FD xStarScalar cStar qStar = 1 := by
    rw [decoupledScalarDistortion_def]
    simpa [FD, hθ, xStarScalar] using hint_eq_prod
  rw [hdec]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hvec_one k).symm)

end DecoupledRLS

end PaperLib.InformationTheory

end
