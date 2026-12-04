module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

/-!
# McKean–Vlasov Stochastic Differential Equations and Interacting Particle Systems

Canonical definitions and foundational APIs for scalar McKean–Vlasov SDEs and interacting
`n`-particle Itô SDE systems on filtered probability spaces, built on
`TauCeti.Probability.empiricalFiniteMeasure`:

1. **Scalar McKean–Vlasov SDEs (`ProbabilityTheory.IsScalarMcKeanVlasovSDESolution`)**:
   strong continuous Itô-process solutions of $\mathrm{d}X_t = b(X_t, \mathcal{L}(X_t))\,\mathrm{d}t
   + \sigma(X_t, \mathcal{L}(X_t))\,\mathrm{d}W_t$ built on `ProbabilityTheory.IsItoProcess`.
2. **Interacting particle SDE systems (`ProbabilityTheory.IsParticleSystemSDESolution`,
   `ProbabilityTheory.IsMeanFieldParticleSDESolution`)**:
   multi-Brownian $L^2$ solutions in `EuclideanSpace ℝ (Fin n)` with canonical empirical-measure
   interaction `(TauCeti.Probability.empiricalFiniteMeasure ν^n_t : Measure ℝ)`, symmetric
   mean-field specialization for scalar $(b_0, \sigma_0)$, and coordinatewise integral reduction.
3. **Domain-authentic witnesses**:
   positive witnesses on `SingleWienerSpace` and `MultiWienerSpace (Fin 2)`, plus a separating
   negative witness at `X = 0` under unit volatility.

## Main declarations

* `ProbabilityTheory.IsScalarMcKeanVlasovSDESolution` (`_def`, `_iff`, projections,
  `isScalarMcKeanVlasovSDESolution_of_isItoProcess`).
* `ProbabilityTheory.IsParticleSystemSDESolution` (`_def`, `_iff`, projections, `ae_eq_coord`).
* `ProbabilityTheory.IsMeanFieldParticleSDESolution` (`_def`, `_iff`,
  `isMeanFieldParticleSDESolution_iff_isParticleSystemSDESolution`, projections).
* `ProbabilityTheory.exists_isScalarMcKeanVlasovSDESolution_witness`,
  `ProbabilityTheory.exists_isScalarMcKeanVlasovSDESolution_meanDrift_witness`,
  `ProbabilityTheory.exists_isMeanFieldParticleSDESolution_witness`,
  `ProbabilityTheory.exists_not_isScalarMcKeanVlasovSDESolution_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal

/-! ### 2. Scalar McKean–Vlasov Stochastic Differential Equations -/

namespace ProbabilityTheory

section ScalarMcKeanVlasov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {b : ℝ → Measure ℝ → ℝ} {σ : ℝ → Measure ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}

/-- **Strong solution of a scalar McKean–Vlasov SDE**: `X` starts `P`-a.e. at an `ℱ 0`-strongly
measurable `X₀` and is a continuous Brownian Itô process relative to `(ℱ, W, P)` with
law-dependent drift `(s, ω) ↦ b (X s ω) (P.map (X s))` and diffusion
`(s, ω) ↦ σ (X s ω) (P.map (X s))`. -/
def IsScalarMcKeanVlasovSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (b σ : ℝ → Measure ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) : Prop :=
  (X 0 =ᵐ[P] X₀) ∧ StronglyMeasurable[ℱ 0] X₀ ∧
    IsItoProcess ℱ W P X
      (fun s ω ↦ b (X s ω) (P.map (X s))) (fun s ω ↦ σ (X s ω) (P.map (X s)))

/-- Definitional unfolding of `ProbabilityTheory.IsScalarMcKeanVlasovSDESolution`. -/
theorem isScalarMcKeanVlasovSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (b σ : ℝ → Measure ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) :
    IsScalarMcKeanVlasovSDESolution ℱ W P b σ X X₀ =
      ((X 0 =ᵐ[P] X₀) ∧ StronglyMeasurable[ℱ 0] X₀ ∧
        IsItoProcess ℱ W P X
          (fun s ω ↦ b (X s ω) (P.map (X s))) (fun s ω ↦ σ (X s ω) (P.map (X s)))) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsScalarMcKeanVlasovSDESolution`. -/
@[simp, grind =]
theorem isScalarMcKeanVlasovSDESolution_iff :
    IsScalarMcKeanVlasovSDESolution ℱ W P b σ X X₀ ↔
      (X 0 =ᵐ[P] X₀) ∧ StronglyMeasurable[ℱ 0] X₀ ∧
        IsItoProcess ℱ W P X
          (fun s ω ↦ b (X s ω) (P.map (X s))) (fun s ω ↦ σ (X s ω) (P.map (X s))) := by
  exact Iff.rfl

section ScalarProjections

variable (hX : IsScalarMcKeanVlasovSDESolution ℱ W P b σ X X₀)
include hX

/-- Initial equality `X 0 =ᵐ[P] X₀` of a scalar McKean–Vlasov SDE solution. -/
theorem IsScalarMcKeanVlasovSDESolution.zero_ae_eq : X 0 =ᵐ[P] X₀ := hX.1

/-- Strong `ℱ 0`-measurability of the initial state `X₀`. -/
theorem IsScalarMcKeanVlasovSDESolution.stronglyMeasurable_init :
    StronglyMeasurable[ℱ 0] X₀ := hX.2.1

/-- Underlying `IsItoProcess` witness of a scalar McKean–Vlasov SDE solution. -/
theorem IsScalarMcKeanVlasovSDESolution.isItoProcess :
    IsItoProcess ℱ W P X
      (fun s ω ↦ b (X s ω) (P.map (X s))) (fun s ω ↦ σ (X s ω) (P.map (X s))) := hX.2.2

/-- Driving filtered pre-Brownian motion property of `W`. -/
theorem IsScalarMcKeanVlasovSDESolution.isFilteredPreBrownian :
    IsFilteredPreBrownianReal ℱ W P := hX.isItoProcess.isFilteredPreBrownian

/-- Almost-sure sample-path continuity of the driving Brownian motion `W`. -/
theorem IsScalarMcKeanVlasovSDESolution.ae_continuous_W :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := hX.isItoProcess.ae_continuous_W

/-- Strong predictability of the scalar McKean–Vlasov solution `X`. -/
theorem IsScalarMcKeanVlasovSDESolution.isStronglyPredictable :
    IsStronglyPredictable ℱ X := hX.isItoProcess.isStronglyPredictable_X

/-- Almost-sure sample-path continuity of the scalar McKean–Vlasov solution `X`. -/
theorem IsScalarMcKeanVlasovSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.isItoProcess.ae_continuous_X

/-- Strong adaptedness of the scalar McKean–Vlasov solution `X`. -/
theorem IsScalarMcKeanVlasovSDESolution.stronglyAdapted :
    StronglyAdapted ℱ X := hX.isItoProcess.stronglyAdapted_X

/-- Strong predictability of the distribution-dependent drift process. -/
theorem IsScalarMcKeanVlasovSDESolution.stronglyPredictable_drift :
    IsStronglyPredictable ℱ (fun s ω ↦ b (X s ω) (P.map (X s))) :=
  hX.isItoProcess.stronglyPredictable_drift

/-- Pathwise local Lebesgue integrability of the distribution-dependent drift process. -/
theorem IsScalarMcKeanVlasovSDESolution.ae_integrableOn_drift :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ b (X s ω) (P.map (X s))) (Set.Ioc 0 T) nnvolume :=
  hX.isItoProcess.ae_integrableOn_drift

/-- Local Brownian integrability of the distribution-dependent diffusion process. -/
theorem IsScalarMcKeanVlasovSDESolution.locallyBrownianIntegrable_diff :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) (P.map (X s))) :=
  hX.isItoProcess.locallyBrownianIntegrable_diff

/-- Integral representation of a scalar McKean–Vlasov SDE solution starting at `X 0`. -/
theorem IsScalarMcKeanVlasovSDESolution.eq_indist :
    X ≡ᵐ[P] fun t ω ↦
      X 0 ω + (∫ s in Set.Ioc 0 t, b (X s ω) (P.map (X s)) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral (fun s ω ↦ σ (X s ω) (P.map (X s))) t ω :=
  hX.isItoProcess.eq_indist

/-- Integral representation of a scalar McKean–Vlasov SDE solution in terms of `X₀`. -/
theorem IsScalarMcKeanVlasovSDESolution.eq_indist_init :
    X ≡ᵐ[P] fun t ω ↦
      X₀ ω + (∫ s in Set.Ioc 0 t, b (X s ω) (P.map (X s)) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral (fun s ω ↦ σ (X s ω) (P.map (X s))) t ω := by
  filter_upwards [hX.eq_indist, hX.zero_ae_eq] with ω hω h0 t
  simpa only [h0] using hω t

end ScalarProjections

/-- Any classical scalar Itô SDE solution `(b₀, σ₀)` is a scalar McKean–Vlasov solution with
measure-independent coefficients `(fun x _ ↦ b₀ x)` and `(fun x _ ↦ σ₀ x)`. -/
theorem isScalarMcKeanVlasovSDESolution_of_isItoProcess {b₀ σ₀ : ℝ → ℝ}
    (h0 : X 0 =ᵐ[P] X₀) (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hIto : IsItoProcess ℱ W P X (fun s ω ↦ b₀ (X s ω)) (fun s ω ↦ σ₀ (X s ω))) :
    IsScalarMcKeanVlasovSDESolution ℱ W P (fun x _ ↦ b₀ x) (fun x _ ↦ σ₀ x) X X₀ :=
  ⟨h0, hX₀, hIto⟩

end ScalarMcKeanVlasov

/-! ### 3. Interacting Particle Systems and Symmetric Mean-Field Particle Systems -/

section ParticleSystems

variable {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P}
  {b σ : EuclideanSpace ℝ (Fin n) → Measure ℝ → EuclideanSpace ℝ (Fin n)}
  {b₀ σ₀ : ℝ → Measure ℝ → ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {X₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- **Strong $L^2$ solution of an interacting $n$-particle SDE system** in
`EuclideanSpace ℝ (Fin n)` with empirical-measure interaction
$\nu^n_s = \frac{1}{n}\sum_{i=1}^n \delta_{X^{(i)}_s}$ and coordinatewise diagonal Brownian
noise $\mathrm{d}X^{(j)}_t = b_j(X_t, \nu^n_t)\,\mathrm{d}t +
\sigma_j(X_t, \nu^n_t)\,\mathrm{d}W^{(j)}_t$. -/
def IsParticleSystemSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (b σ : EuclideanSpace ℝ (Fin n) → Measure ℝ → EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (X₀ : Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X X₀
    (fun s ω ↦
      b (X s ω) (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ))
    (fun j s ω ↦
      ((σ (X s ω)
        (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ)).ofLp j) •
        EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.IsParticleSystemSDESolution`. -/
theorem isParticleSystemSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (b σ : EuclideanSpace ℝ (Fin n) → Measure ℝ → EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (X₀ : Ω → EuclideanSpace ℝ (Fin n)) :
    IsParticleSystemSDESolution ℱ W P hW b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦
          b (X s ω) (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ))
        (fun j s ω ↦
          ((σ (X s ω)
            (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ)).ofLp j) •
            EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsParticleSystemSDESolution`. -/
@[simp, grind =]
theorem isParticleSystemSDESolution_iff :
    IsParticleSystemSDESolution ℱ W P hW b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦
          b (X s ω) (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ))
        (fun j s ω ↦
          ((σ (X s ω)
            (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ)).ofLp j) •
            EuclideanSpace.single j (1 : ℝ)) := by
  exact Iff.rfl

section ParticleProjections

variable (hX : IsParticleSystemSDESolution ℱ W P hW b σ X X₀)
include hX

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsParticleSystemSDESolution`. -/
theorem IsParticleSystemSDESolution.isVectorMultiItoProcess :
    IsVectorMultiItoProcess ℱ W P hW X X₀
      (fun s ω ↦
        b (X s ω) (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ))
      (fun j s ω ↦
        ((σ (X s ω)
          (empiricalFiniteMeasure (fun i : Fin n ↦ (X s ω).ofLp i) : Measure ℝ)).ofLp j) •
          EuclideanSpace.single j (1 : ℝ)) :=
  hX

/-- Coordinate `IsMultiItoProcess` projection of an interacting particle system solution. -/
theorem IsParticleSystemSDESolution.coord (i : Fin n) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (X t ω).ofLp i) (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦
        (b (X s ω) (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)).ofLp i)
      (fun j s ω ↦
        (((σ (X s ω)
          (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)).ofLp j) •
          EuclideanSpace.single j (1 : ℝ)).ofLp i) :=
  hX.isVectorMultiItoProcess.coord i

/-- Strong `ℱ 0`-measurability of the initial state vector `X₀`. -/
theorem IsParticleSystemSDESolution.stronglyMeasurable_init :
    StronglyMeasurable[ℱ 0] X₀ := hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Square integrability of the initial state vector `X₀`. -/
theorem IsParticleSystemSDESolution.memLp_init :
    MemLp X₀ 2 P := hX.isVectorMultiItoProcess.memLp_init

/-- Strong predictability of the particle system trajectory `X`. -/
theorem IsParticleSystemSDESolution.isStronglyPredictable :
    IsStronglyPredictable ℱ X := hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost-sure sample-path continuity of the particle system trajectory `X`. -/
theorem IsParticleSystemSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.isVectorMultiItoProcess.ae_continuous

/-- Pointwise-in-time `L²(P)` membership of `X t`. -/
theorem IsParticleSystemSDESolution.memLp (t : ℝ≥0) :
    MemLp (X t) 2 P := hX.isVectorMultiItoProcess.memLp t

/-- Initial condition agreement `X 0 =ᵐ[P] X₀`. -/
theorem IsParticleSystemSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Compact-horizon product `L²` integrability of `X`. -/
theorem IsParticleSystemSDESolution.memLp_timeMeasure [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont T

/-- Coordinatewise `BrownianIntegrable` regularity of `X`. -/
theorem IsParticleSystemSDESolution.brownianIntegrable_coord [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (i : Fin n) :
    BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i) :=
  hX.isVectorMultiItoProcess.brownianIntegrable_coord hW_cont i

/-- Coordinatewise Itô integral reduction: because the dispersion of coordinate `i` vanishes on
all channels `j ≠ i`, the `i`-th particle satisfies the single-driver equation driven by `W i`. -/
theorem IsParticleSystemSDESolution.ae_eq_coord
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (i : Fin n) (t : ℝ≥0) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
      (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t,
          (b (X s ω)
            (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)).ofLp i
          ∂nnvolume) +
        (hW i).itoIntegral
          (fun s ω ↦
            (σ (X s ω)
              (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)).ofLp i)
          t ω := by
  have hcoord := (hX.coord i).ae_eq t
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, j ≠ i →
      (hW j).itoIntegral (fun s ω' ↦ (((σ (X s ω')
        (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω').ofLp k) : Measure ℝ)).ofLp j) •
        EuclideanSpace.single j (1 : ℝ)).ofLp i) t ω = 0 := by
    rw [ae_all_iff]
    intro j
    by_cases hji : j = i
    · exact .of_forall fun _ hj ↦ absurd hji hj
    · have hfun : (fun s ω' ↦ (((σ (X s ω')
          (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω').ofLp k) : Measure ℝ)).ofLp j) •
          EuclideanSpace.single j (1 : ℝ)).ofLp i) = 0 := by
        ext s ω'; simp [Ne.symm hji]
      rw [hfun]
      exact (((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t).mono fun _ hω _ ↦ hω
  filter_upwards [hcoord, hall] with ω hω hj0
  rw [hω]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj ↦ hj0 j hj) (by simp)]
  congr 1; ext s ω'; simp

end ParticleProjections

/-- **Strong $L^2$ solution of a symmetric mean-field $n$-particle SDE system** in
`EuclideanSpace ℝ (Fin n)` with scalar coefficients `b₀, σ₀ : ℝ → Measure ℝ → ℝ`:
$$\mathrm{d}X^{(i)}_t = b_0(X^{(i)}_t, \nu^n_t)\,\mathrm{d}t +
  \sigma_0(X^{(i)}_t, \nu^n_t)\,\mathrm{d}W^{(i)}_t, \qquad
  \nu^n_t = \frac{1}{n}\sum_{k=1}^n \delta_{X^{(k)}_t}.$$ -/
def IsMeanFieldParticleSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (b₀ σ₀ : ℝ → Measure ℝ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (X₀ : Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X X₀
    (fun s ω ↦ WithLp.toLp 2 fun i ↦
      b₀ ((X s ω).ofLp i) (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ))
    (fun j s ω ↦
      (σ₀ ((X s ω).ofLp j)
        (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)) •
        EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.IsMeanFieldParticleSDESolution`. -/
theorem isMeanFieldParticleSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (b₀ σ₀ : ℝ → Measure ℝ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (X₀ : Ω → EuclideanSpace ℝ (Fin n)) :
    IsMeanFieldParticleSDESolution ℱ W P hW b₀ σ₀ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ WithLp.toLp 2 fun i ↦
          b₀ ((X s ω).ofLp i)
            (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ))
        (fun j s ω ↦
          (σ₀ ((X s ω).ofLp j)
            (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)) •
            EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsMeanFieldParticleSDESolution`. -/
@[simp, grind =]
theorem isMeanFieldParticleSDESolution_iff :
    IsMeanFieldParticleSDESolution ℱ W P hW b₀ σ₀ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ WithLp.toLp 2 fun i ↦
          b₀ ((X s ω).ofLp i)
            (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ))
        (fun j s ω ↦
          (σ₀ ((X s ω).ofLp j)
            (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)) •
            EuclideanSpace.single j (1 : ℝ)) := by
  exact Iff.rfl

/-- Equivalence between `IsMeanFieldParticleSDESolution` and `IsParticleSystemSDESolution` with
coordinatewise symmetric coefficients `(b₀, σ₀)`. -/
theorem isMeanFieldParticleSDESolution_iff_isParticleSystemSDESolution :
    IsMeanFieldParticleSDESolution ℱ W P hW b₀ σ₀ X X₀ ↔
      IsParticleSystemSDESolution ℱ W P hW
        (fun x ν ↦ WithLp.toLp 2 fun i ↦ b₀ (x.ofLp i) ν)
        (fun x ν ↦ WithLp.toLp 2 fun i ↦ σ₀ (x.ofLp i) ν) X X₀ := by
  exact Iff.rfl

section MeanFieldProjections

variable (hX : IsMeanFieldParticleSDESolution ℱ W P hW b₀ σ₀ X X₀)
include hX

/-- View a symmetric mean-field particle solution as an `IsParticleSystemSDESolution`. -/
theorem IsMeanFieldParticleSDESolution.isParticleSystemSDESolution :
    IsParticleSystemSDESolution ℱ W P hW
      (fun x ν ↦ WithLp.toLp 2 fun i ↦ b₀ (x.ofLp i) ν)
      (fun x ν ↦ WithLp.toLp 2 fun i ↦ σ₀ (x.ofLp i) ν) X X₀ :=
  hX

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsMeanFieldParticleSDESolution`. -/
theorem IsMeanFieldParticleSDESolution.isVectorMultiItoProcess :
    IsVectorMultiItoProcess ℱ W P hW X X₀
      (fun s ω ↦ WithLp.toLp 2 fun i ↦
        b₀ ((X s ω).ofLp i) (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ))
      (fun j s ω ↦
        (σ₀ ((X s ω).ofLp j)
          (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)) •
          EuclideanSpace.single j (1 : ℝ)) :=
  hX

/-- Coordinate `IsMultiItoProcess` projection of a mean-field particle SDE solution. -/
theorem IsMeanFieldParticleSDESolution.coord (i : Fin n) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ (X t ω).ofLp i) (fun ω ↦ (X₀ ω).ofLp i)
      (fun s ω ↦
        b₀ ((X s ω).ofLp i) (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ))
      (fun j s ω ↦
        ((σ₀ ((X s ω).ofLp j)
          (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ)) •
          EuclideanSpace.single j (1 : ℝ)).ofLp i) :=
  hX.isVectorMultiItoProcess.coord i

/-- Strong `ℱ 0`-measurability of the initial state vector `X₀`. -/
theorem IsMeanFieldParticleSDESolution.stronglyMeasurable_init :
    StronglyMeasurable[ℱ 0] X₀ := hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Square integrability of the initial state vector `X₀`. -/
theorem IsMeanFieldParticleSDESolution.memLp_init :
    MemLp X₀ 2 P := hX.isVectorMultiItoProcess.memLp_init

/-- Strong predictability of the mean-field particle system trajectory `X`. -/
theorem IsMeanFieldParticleSDESolution.isStronglyPredictable :
    IsStronglyPredictable ℱ X := hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost-sure sample-path continuity of the mean-field particle trajectory `X`. -/
theorem IsMeanFieldParticleSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.isVectorMultiItoProcess.ae_continuous

/-- Pointwise-in-time `L²(P)` membership of `X t`. -/
theorem IsMeanFieldParticleSDESolution.memLp (t : ℝ≥0) :
    MemLp (X t) 2 P := hX.isVectorMultiItoProcess.memLp t

/-- Initial condition agreement `X 0 =ᵐ[P] X₀`. -/
theorem IsMeanFieldParticleSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Compact-horizon product `L²` integrability of `X`. -/
theorem IsMeanFieldParticleSDESolution.memLp_timeMeasure [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont T

/-- Coordinatewise `BrownianIntegrable` regularity of `X`. -/
theorem IsMeanFieldParticleSDESolution.brownianIntegrable_coord [IsProbabilityMeasure P]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (i : Fin n) :
    BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i) :=
  hX.isVectorMultiItoProcess.brownianIntegrable_coord hW_cont i

/-- Coordinatewise single-Brownian integral equation for a symmetric mean-field particle system. -/
theorem IsMeanFieldParticleSDESolution.ae_eq_coord
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) (i : Fin n) (t : ℝ≥0) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
      (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t,
          b₀ ((X s ω).ofLp i)
            (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ) ∂nnvolume) +
        (hW i).itoIntegral
          (fun s ω ↦
            σ₀ ((X s ω).ofLp i)
              (empiricalFiniteMeasure (fun k : Fin n ↦ (X s ω).ofLp k) : Measure ℝ))
          t ω :=
  hX.isParticleSystemSDESolution.ae_eq_coord hW_cont i t

end MeanFieldProjections

end ParticleSystems

/-! ### 4. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

private lemma isStronglyPredictable_gluedWiener :
    IsStronglyPredictable singleWienerFiltration gluedWienerProcess := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  rw [singleWienerFiltration_def]
  exact (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
    continuous_gluedWienerProcess

private lemma nontrivial_singleWienerSpace : Nontrivial SingleWienerSpace :=
  ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩

private lemma nontrivial_multiWienerSpace_fin_two : Nontrivial (MultiWienerSpace (Fin 2)) :=
  ⟨0, fun _ ↦ fun _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩

/-- **Positive witness (scalar McKean–Vlasov SDE)**: on `SingleWienerSpace`, the standard
Brownian motion `gluedWienerProcess` starting at `0` satisfies
`IsScalarMcKeanVlasovSDESolution` with drift `0` and diffusion `1`. -/
theorem exists_isScalarMcKeanVlasovSDESolution_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧
        IsScalarMcKeanVlasovSDESolution ℱ W P (fun _ _ ↦ 0) (fun _ _ ↦ 1) X X₀ := by
  refine ⟨SingleWienerSpace, inferInstance, stdWienerInfinitePi, inferInstance,
    singleWienerFiltration, gluedWienerProcess, gluedWienerProcess, 0,
    nontrivial_singleWienerSpace, ?_⟩
  refine isScalarMcKeanVlasovSDESolution_of_isItoProcess
    (.of_forall fun ω ↦ gluedWienerProcess_zero ω) stronglyMeasurable_zero ?_
  exact IsItoProcess.of_brownian isFilteredPreBrownianReal_singleGluedWiener
    (.of_forall continuous_gluedWienerProcess) isStronglyPredictable_gluedWiener

/-- **Positive witness with nontrivial law-dependent drift**: on `SingleWienerSpace`, standard
Brownian motion `gluedWienerProcess` solves `IsScalarMcKeanVlasovSDESolution` for the
mean-interaction drift $b(x, \mu) = \int y\,\mathrm{d}\mu(y)$ and unit diffusion $\sigma = 1$,
since its marginal law at every time $s$ is $\mathcal{N}(0, s)$ with mean zero. -/
theorem exists_isScalarMcKeanVlasovSDESolution_meanDrift_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ),
      Nontrivial Ω ∧
        IsScalarMcKeanVlasovSDESolution ℱ W P (fun _ μ ↦ ∫ y, y ∂μ) (fun _ _ ↦ 1) X X₀ := by
  refine ⟨SingleWienerSpace, inferInstance, stdWienerInfinitePi, inferInstance,
    singleWienerFiltration, gluedWienerProcess, gluedWienerProcess, 0,
    nontrivial_singleWienerSpace, ?_⟩
  have hmean : ∀ s : ℝ≥0, ∫ y, y ∂(stdWienerInfinitePi.map (gluedWienerProcess s)) = 0 := by
    intro s
    have hlaw := hasLaw_sub_gluedWienerProcess (zero_le : (0 : ℝ≥0) ≤ s)
    have hsub : gluedWienerProcess s - gluedWienerProcess 0 = gluedWienerProcess s := by
      ext ω; simp [gluedWienerProcess_zero]
    rw [hsub, tsub_zero] at hlaw
    rw [hlaw.map_eq, integral_id_gaussianReal]
  have hfn : (fun s (_ : SingleWienerSpace) ↦
      ∫ y, y ∂(stdWienerInfinitePi.map (gluedWienerProcess s))) = 0 := by
    ext s ω; exact hmean s
  refine ⟨.of_forall fun ω ↦ gluedWienerProcess_zero ω, stronglyMeasurable_zero, ?_⟩
  rw [hfn]
  exact IsItoProcess.of_brownian isFilteredPreBrownianReal_singleGluedWiener
    (.of_forall continuous_gluedWienerProcess) isStronglyPredictable_gluedWiener

/-- **Positive witness (mean-field particle system)**: on `MultiWienerSpace (Fin 2)`, the pair of
independent coordinate Brownian motions `(W⁰, W¹)` starting at `0` satisfies
`IsMeanFieldParticleSDESolution` with drift `b₀ = 0` and diffusion `σ₀ = 1`. -/
theorem exists_isMeanFieldParticleSDESolution_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : ∀ k : Fin 2, IsFilteredPreBrownianReal ℱ (W k) P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (X₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
        IsMeanFieldParticleSDESolution ℱ W P hW (fun _ _ ↦ 0) (fun _ _ ↦ 1) X X₀ := by
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
  let X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2 ![W 0 t ω, W 1 t ω]
  refine ⟨MultiWienerSpace (Fin 2), inferInstance, P, inferInstance, ℱ, W, hW, X, 0,
    nontrivial_multiWienerSpace_fin_two, ?_⟩
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  rw [isMeanFieldParticleSDESolution_iff, isVectorMultiItoProcess_iff]
  intro i
  have hcoord_eq : (fun t ω ↦ (X t ω).ofLp i) = W i := by
    ext t ω; fin_cases i <;> rfl
  rw [hcoord_eq, isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_zero, memLp_const 0,
    (adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord i),
    hW_cont i,
    fun t ↦ by simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2) i (zero_le : (0 : ℝ≥0) ≤ t) 2,
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩,
    fun j ↦ (brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩,
    fun t ↦ ?_⟩
  have hi_one : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2)) ↦
      ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)).ofLp i) = 1 := by
    ext s ω; simp
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin 2, j ≠ i →
      (hW j).itoIntegral
        (fun _ _ ↦ ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)).ofLp i) t ω = 0 := by
    rw [ae_all_iff]
    intro j
    by_cases hji : j = i
    · exact .of_forall fun _ hj ↦ absurd hji hj
    · have hj0 : (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2)) ↦
          ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)).ofLp i) = 0 := by
        ext s ω; simp [Ne.symm hji]
      rw [hj0]
      exact (((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t).mono fun _ hω _ ↦ hω
  filter_upwards [((hW i).itoIntegral_one_indist (hW_cont i)).ae_eq_eval t, hall] with ω hω hj0
  simp only [Pi.zero_apply, WithLp.ofLp_zero, integral_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ hj0 j hj) (by simp), hi_one, hω]

/-- **Negative witness**: on `SingleWienerSpace`, the identically zero process `0` does not
satisfy `IsScalarMcKeanVlasovSDESolution` with drift `0` and unit diffusion `1`. -/
theorem exists_not_isScalarMcKeanVlasovSDESolution_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧
        ¬ IsScalarMcKeanVlasovSDESolution ℱ W P (fun _ _ ↦ 0) (fun _ _ ↦ 1) 0 0 := by
  refine ⟨SingleWienerSpace, inferInstance, stdWienerInfinitePi, inferInstance,
    singleWienerFiltration, gluedWienerProcess, nontrivial_singleWienerSpace,
    isFilteredPreBrownianReal_singleGluedWiener, fun h ↦ ?_⟩
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hW := isFilteredPreBrownianReal_singleGluedWiener
  have heq1 : (0 : SingleWienerSpace → ℝ) =ᵐ[stdWienerInfinitePi] gluedWienerProcess 1 := by
    filter_upwards [h.eq_indist.ae_eq_eval 1,
      (hW.localItoIntegral_one_indist hc).ae_eq_eval 1] with ω h1 h2
    have h2' : hW.localItoIntegral 1 1 ω = gluedWienerProcess 1 ω := h2
    change (0 : ℝ) = 0 + (∫ _ in Set.Ioc 0 (1 : ℝ≥0), (0 : ℝ) ∂nnvolume) +
        hW.localItoIntegral 1 1 ω at h1
    rw [integral_zero, zero_add, zero_add, h2'] at h1
    exact h1
  have hsq : (fun ω ↦ (gluedWienerProcess 1 ω) ^ 2) =ᵐ[stdWienerInfinitePi] fun _ ↦ 0 :=
    heq1.symm.mono fun ω hω ↦ by simp [hω]
  have hint0 : ∫ ω, (gluedWienerProcess 1 ω) ^ 2 ∂stdWienerInfinitePi = 0 := by
    rw [integral_congr_ae hsq, integral_zero]
  have hint1 : ∫ ω, (gluedWienerProcess 1 ω) ^ 2 ∂stdWienerInfinitePi = 1 := by
    have hlaw := hasLaw_sub_gluedWienerProcess (zero_le : (0 : ℝ≥0) ≤ 1)
    have hsub : gluedWienerProcess 1 - gluedWienerProcess 0 = gluedWienerProcess 1 := by
      ext ω; simp [gluedWienerProcess_zero]
    rw [hsub, tsub_zero] at hlaw
    have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at hvar
    exact hcomp.trans hvar
  linarith

end Witnesses

end ProbabilityTheory

end
