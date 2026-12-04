module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import PaperLib.Probability.MarkovProcess.Accessibility
public import PaperLib.Probability.MarkovProcess.FellerHilleYosida
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import TauCeti.Analysis.Semigroups.Identity

import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.TimeAverage
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Riesz–Markov Transition Kernels, Dynkin Martingales, and Compound Poisson Feller Semigroups

This module bridges locally compact `C₀`-Feller semigroups (`FellerHilleYosida`) with Borel
transition measures, Markov semigroups, Dynkin optional sampling, and Euclidean witnesses under
standard Lean axioms:

1. **Riesz–Markov representation** (`rieszSubMarkovFunctional`, `rieszSubMarkovMeasure`,
   `semigroupRieszMeasure`): positivity-preserving contractions on `C₀(E, ℝ)` yield regular
   sub-probability measures, Laplace-resolvent integral formulas, and `μ₀(x) = δₓ`.
2. **Feller semigroup bridge** (`FellerSemigroup.rieszMeasure`,
   `FellerSemigroup.ofIsFellerSemigroup`, `isFellerSemigroup_of_c0_compact`,
   `contractionSemigroupOfIsFellerSemigroup`): bidirectional kernel-to-`C₀` equivalence.
3. **Martingale problem & Dynkin optional sampling** (`FellerSemigroup.isMartingale_dynkin`,
   `FellerSemigroup.dynkin_stopped_expectation`,
   `isMartingaleProblemSolution_of_c0_semigroup_condExp`).
4. **Compound Poisson Feller semigroup & sharpness** (`compoundPoissonFellerSemigroup`,
   `compoundPoissonFellerSemigroup_generator`, `unitJumpC0Generator`,
   `killingC0Generator_feller_strict_contraction`, `id_c0_not_isC0FellerGenerator`).
-/

public section

noncomputable section

open Filter Set
open scoped CompactlySupported ENNReal NNReal Topology ZeroAtInfty

namespace Semigroups

open MeasureTheory TauCeti.Semigroups

/-! ### 1. Riesz–Markov–Kakutani sub-Markov representation -/

private lemma norm_coe_abs_le {E : Type*} [TopologicalSpace E] (f : C₀(E, ℝ)) (x : E) :
    |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x

section Functional

variable {E : Type*} [TopologicalSpace E]

/-- Positive linear functional on `C_c(E, ℝ)` induced by evaluating a positivity-preserving
operator `T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)` at `x ∈ E`. -/
def rieszSubMarkovFunctional (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (x : E) :
    C_c(E, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := T (φ : C₀(E, ℝ)) x
  map_add' φ ψ := by
    have h : ((φ + ψ : C_c(E, ℝ)) : C₀(E, ℝ)) = (φ : C₀(E, ℝ)) + (ψ : C₀(E, ℝ)) := by ext; rfl
    rw [h, map_add, add_apply]
  map_smul' c φ := by
    have h : ((c • φ : C_c(E, ℝ)) : C₀(E, ℝ)) = c • (φ : C₀(E, ℝ)) := by ext; rfl
    rw [h, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
  monotone' φ ψ hle := by
    have hs : 0 ≤ T ((ψ - φ : C_c(E, ℝ)) : C₀(E, ℝ)) x :=
      hpos _ (fun y ↦ sub_nonneg.mpr (hle y)) x
    have h : ((ψ - φ : C_c(E, ℝ)) : C₀(E, ℝ)) = (ψ : C₀(E, ℝ)) - (φ : C₀(E, ℝ)) := by ext; rfl
    rwa [h, map_sub, sub_apply, sub_nonneg] at hs

/-- Definitional evaluation of `Semigroups.rieszSubMarkovFunctional`. -/
@[simp, grind =]
theorem rieszSubMarkovFunctional_apply (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (x : E)
    (φ : C_c(E, ℝ)) : rieszSubMarkovFunctional T hpos x φ = T (φ : C₀(E, ℝ)) x := by
  rw [rieszSubMarkovFunctional]; rfl

end Functional

section MeasureRep

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Regular Borel measure representing `φ ↦ T (φ : C₀(E, ℝ)) x` via Riesz–Markov–Kakutani. -/
def rieszSubMarkovMeasure (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (x : E) : Measure E :=
  RealRMK.rieszMeasure (rieszSubMarkovFunctional T hpos x)

/-- Definitional unfolding of `Semigroups.rieszSubMarkovMeasure`. -/
theorem rieszSubMarkovMeasure_def (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (x : E) :
    rieszSubMarkovMeasure T hpos x =
      RealRMK.rieszMeasure (rieszSubMarkovFunctional T hpos x) := by rw [rieszSubMarkovMeasure]

/-- Integral representation formula for `Semigroups.rieszSubMarkovMeasure` on `C_c(E, ℝ)`. -/
@[simp]
theorem integral_rieszSubMarkovMeasure (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (x : E)
    (φ : C_c(E, ℝ)) :
    ∫ y, φ y ∂(rieszSubMarkovMeasure T hpos x) = T (φ : C₀(E, ℝ)) x :=
  RealRMK.integral_rieszMeasure (rieszSubMarkovFunctional T hpos x) φ

/-- The Riesz measure `Semigroups.rieszSubMarkovMeasure` is regular. -/
theorem rieszSubMarkovMeasure_regular (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (x : E) :
    (rieszSubMarkovMeasure T hpos x).Regular :=
  RealRMK.regular_rieszMeasure (rieszSubMarkovFunctional T hpos x)

/-- Every positive contraction `T` on `C₀(E, ℝ)` induces a sub-probability measure at `x ∈ E`. -/
theorem rieszSubMarkovMeasure_isSubProbabilityMeasure (T : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ))
    (hpos : ∀ f : C₀(E, ℝ), (∀ y : E, 0 ≤ f y) → ∀ y : E, 0 ≤ T f y) (hnorm : ‖T‖ ≤ 1)
    (x : E) : IsSubProbabilityMeasure (rieszSubMarkovMeasure T hpos x) := by
  let μ := rieszSubMarkovMeasure T hpos x
  have : μ.Regular := rieszSubMarkovMeasure_regular T hpos x
  rw [isSubProbabilityMeasure_iff, isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf1, hKcomp, _, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let φ : C_c(E, ℝ) := ⟨f, hasCompactSupport_def.mpr hKcomp⟩
  refine (RealRMK.rieszMeasure_le_of_eq_one (rieszSubMarkovFunctional T hpos x) (f := φ)
    (fun y ↦ (hf01 y).1) hK hf1).trans (ENNReal.ofReal_le_one.mpr ?_)
  have hφnorm : ‖(φ : C₀(E, ℝ))‖ ≤ 1 :=
    (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun y ↦ by
      have hy : 0 ≤ (φ : C₀(E, ℝ)) y ∧ (φ : C₀(E, ℝ)) y ≤ 1 := hf01 y
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hy.1], hy.2⟩
  calc rieszSubMarkovFunctional T hpos x φ = T (φ : C₀(E, ℝ)) x := rfl
    _ ≤ ‖T (φ : C₀(E, ℝ))‖ := (le_abs_self _).trans (norm_coe_abs_le (T (φ : C₀(E, ℝ))) x)
    _ ≤ ‖T‖ * ‖(φ : C₀(E, ℝ))‖ := T.le_opNorm _
    _ ≤ 1 := (mul_le_mul hnorm hφnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Transition sub-probability measure of a positive contraction semigroup `S` on `C₀(E, ℝ)`. -/
def semigroupRieszMeasure (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (t : ℝ≥0) (x : E) : Measure E :=
  rieszSubMarkovMeasure (S t) (fun _ hf ↦ hS.apply_nonneg t hf) x

/-- Definitional unfolding of `Semigroups.semigroupRieszMeasure`. -/
theorem semigroupRieszMeasure_def (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (t : ℝ≥0) (x : E) :
    semigroupRieszMeasure S hS t x =
      rieszSubMarkovMeasure (S t) (fun _ hf ↦ hS.apply_nonneg t hf) x := by
  rw [semigroupRieszMeasure]

/-- Every transition measure `semigroupRieszMeasure S hS t x` is regular. -/
theorem semigroupRieszMeasure_regular (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (t : ℝ≥0) (x : E) :
    (semigroupRieszMeasure S hS t x).Regular :=
  rieszSubMarkovMeasure_regular (S t) (fun _ hf ↦ hS.apply_nonneg t hf) x

/-- Every transition measure `semigroupRieszMeasure S hS t x` is a sub-probability measure. -/
theorem semigroupRieszMeasure_isSubProbabilityMeasure (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (t : ℝ≥0) (x : E) :
    IsSubProbabilityMeasure (semigroupRieszMeasure S hS t x) :=
  rieszSubMarkovMeasure_isSubProbabilityMeasure (S t) (fun _ hf ↦ hS.apply_nonneg t hf)
    (S.contracting t) x

/-- Integral representation formula for `Semigroups.semigroupRieszMeasure` on `C_c(E, ℝ)`. -/
@[simp]
theorem integral_semigroupRieszMeasure (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (t : ℝ≥0) (x : E)
    (φ : C_c(E, ℝ)) :
    ∫ y, φ y ∂(semigroupRieszMeasure S hS t x) = S t (φ : C₀(E, ℝ)) x :=
  integral_rieszSubMarkovMeasure (S t) (fun _ hf ↦ hS.apply_nonneg t hf) x φ

/-- **Laplace-transform resolvent integral representation**. -/
theorem resolvent_apply_eq_integral_semigroupRieszMeasure (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) {lam : ℝ} (hlam : 0 < lam)
    (φ : C_c(E, ℝ)) (x : E) :
    S.resolvent lam hlam (φ : C₀(E, ℝ)) x =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * ∫ y, φ y ∂(semigroupRieszMeasure S hS t.toNNReal x) := by
  let ev : C₀(E, ℝ) →L[ℝ] ℝ := ZeroAtInftyContinuousMap.evalCLM ℝ x
  have hint := (S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    S.hasGrowthBound lam hlam (φ : C₀(E, ℝ))).integrable
  rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ x, S.resolvent_apply,
    ← ev.integral_comp_comm hint]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [map_smul, smul_eq_mul, ZeroAtInftyContinuousMap.evalCLM_apply, S.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, integral_semigroupRieszMeasure]

omit [LocallyCompactSpace E] in
private theorem dirac_regular (x : E) : (Measure.dirac x).Regular where
  outerRegular A _ r hr := by
    by_cases hx : x ∈ A
    · exact ⟨Set.univ, Set.subset_univ A, isOpen_univ, by simpa [hx] using hr⟩
    · exact ⟨{x}ᶜ, Set.subset_compl_singleton_iff.mpr hx, isClosed_singleton.isOpen_compl,
        by simpa [hx] using hr⟩
  innerRegular U _ r hr := by
    have hx : x ∈ U := by by_contra hnx; simp [hnx] at hr
    exact ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, by simpa [hx] using hr⟩

/-- At time `t = 0`, `semigroupRieszMeasure S hS 0 x` is the Dirac measure at `x`. -/
@[simp]
theorem semigroupRieszMeasure_zero (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (x : E) :
    semigroupRieszMeasure S hS 0 x = Measure.dirac x := by
  have : (semigroupRieszMeasure S hS 0 x).Regular := semigroupRieszMeasure_regular S hS 0 x
  have : (Measure.dirac x).Regular := dirac_regular x
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  rw [integral_semigroupRieszMeasure, show (S 0 (φ : C₀(E, ℝ))) x = φ x by
    rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      S.toStronglyContinuousSemigroup.map_zero]; rfl]
  exact (integral_dirac' _ x φ.continuous.stronglyMeasurable).symm

/-- Uniqueness of regular transition measures realizing `S t` on `C_c(E, ℝ)`. -/
theorem eq_semigroupRieszMeasure_of_integral_eq (S : ContractionSemigroup C₀(E, ℝ))
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) (t : ℝ≥0) (x : E)
    {μ : Measure E} [μ.Regular]
    (hμ : ∀ φ : C_c(E, ℝ), ∫ y, φ y ∂μ = S t (φ : C₀(E, ℝ)) x) :
    μ = semigroupRieszMeasure S hS t x := by
  have : (semigroupRieszMeasure S hS t x).Regular := semigroupRieszMeasure_regular S hS t x
  exact Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦
    (hμ φ).trans (integral_semigroupRieszMeasure S hS t x φ).symm

end MeasureRep

end Semigroups

/-! ### 2. Bridges with `ProbabilityTheory.FellerSemigroup` and `IsFellerSemigroup` -/

namespace ProbabilityTheory

open MeasureTheory Semigroups TauCeti.Semigroups

/-- A Markov semigroup `P` on compact `K` agreeing with a `C₀`-semigroup on `C₀(K, ℝ)` is
`ProbabilityTheory.IsFellerSemigroup`. -/
theorem isFellerSemigroup_of_c0_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] {P : ℝ → Kernel K K} (hP : IsMarkovSemigroup P)
    (S : StronglyContinuousSemigroup C₀(K, ℝ))
    (hmatch : ∀ (t : ℝ), 0 ≤ t → ∀ (f : C₀(K, ℝ)) (x : K),
      ∫ y, f y ∂(P t x) = S t.toNNReal f x) : IsFellerSemigroup P := by
  refine ⟨hP, fun t ht ↦ isFellerKernel_iff.mpr fun g ↦ ?_⟩
  let f : C₀(K, ℝ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g.toContinuousMap
  rw [show (fun x : K ↦ ∫ y, g y ∂(P t x)) = fun x : K ↦ S t.toNNReal f x from
    funext fun x ↦ hmatch t ht f x]
  exact map_continuous (S t.toNNReal f)

private lemma abs_integral_markov_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {g : E → ℝ} (hg : Measurable g) {M : ℝ}
    (hbdd : ∀ y, |g y| ≤ M) : |∫ y, g y ∂μ| ≤ M :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono (Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hbdd y))).abs
      (integrable_const M) hbdd).trans_eq (by simp [Measure.real, measure_univ])

private lemma integrable_c0_measure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (f : C₀(E, ℝ)) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound (map_continuous f).measurable.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)

private def fellerKernelCLM {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (t : ℝ≥0) : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)
          continuous_toFun := (hP.isFellerKernel t.coe_nonneg).continuous_integral f.toBCF
          zero_at_infty' := hc0 t f }
      map_add' := fun f g ↦ ZeroAtInftyContinuousMap.ext fun x ↦ by
        have := hP.isMarkovSemigroup.isMarkovKernel t.coe_nonneg
        exact integral_add (integrable_c0_measure f _) (integrable_c0_measure g _)
      map_smul' := fun c f ↦ ZeroAtInftyContinuousMap.ext fun _ ↦ integral_smul c (fun y ↦ f y) }
    1 (fun f ↦ by
      rw [one_mul]; refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
      have := hP.isMarkovSemigroup.isMarkovKernel t.coe_nonneg
      exact abs_integral_markov_le (P (t : ℝ) x) (map_continuous f).measurable
        (norm_coe_abs_le f))

private theorem fellerKernelCLM_apply {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (t : ℝ≥0) (f : C₀(E, ℝ)) (x : E) :
    fellerKernelCLM hP hc0 t f x = ∫ y, f y ∂(P (t : ℝ) x) := rfl

/-- A Feller Markov semigroup `P` preserving `C₀(E, ℝ)` and uniformly continuous at `t = 0`
induces a contraction `C₀`-semigroup on `C₀(E, ℝ)`. -/
def contractionSemigroupOfIsFellerSemigroup {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0)) :
    ContractionSemigroup C₀(E, ℝ) where
  toFun := fellerKernelCLM hP hc0
  map_zero' := by
    ext f x; simp [fellerKernelCLM_apply, hP.isMarkovSemigroup.zero_eq_id, Kernel.id_apply,
      integral_dirac' _ x (map_continuous f).measurable.stronglyMeasurable]
  map_add' s t := by
    ext f x
    have := hP.isMarkovSemigroup.isMarkovKernel s.coe_nonneg
    have := hP.isMarkovSemigroup.isMarkovKernel (s + t).coe_nonneg
    have hint := integrable_c0_measure f (P ((s + t : ℝ≥0) : ℝ) x)
    change ∫ z, f z ∂(P ((s + t : ℝ≥0) : ℝ) x) = ∫ y, (∫ z, f z ∂(P (t : ℝ) y)) ∂(P (s : ℝ) x)
    rw [NNReal.coe_add, hP.isMarkovSemigroup.comp_apply s.coe_nonneg t.coe_nonneg x] at hint ⊢
    exact Measure.integral_bind (P (t : ℝ)).aemeasurable hint
  continuousAt_zero' f := by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp (hcont f) (ε / 2) (half_pos hε)] with t ht
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_)
      (half_lt_self hε)
    rw [sub_apply, Real.norm_eq_abs, fellerKernelCLM_apply, fellerKernelCLM_apply,
      show ∫ y, f y ∂(P ((0 : ℝ≥0) : ℝ) x) = f x by
        simp [hP.isMarkovSemigroup.zero_eq_id, Kernel.id_apply,
          integral_dirac' _ x (map_continuous f).measurable.stronglyMeasurable]]
    exact (Real.dist_eq _ _ ▸ ht x).le
  contracting t := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise expectation formula for `contractionSemigroupOfIsFellerSemigroup`. -/
@[simp, grind =]
theorem contractionSemigroupOfIsFellerSemigroup_apply {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0))
    (t : ℝ≥0) (f : C₀(E, ℝ)) (x : E) :
    contractionSemigroupOfIsFellerSemigroup hP hc0 hcont t f x = ∫ y, f y ∂(P (t : ℝ) x) := by
  rw [contractionSemigroupOfIsFellerSemigroup]; rfl

/-- The contraction semigroup induced by a Feller semigroup is positive. -/
theorem isC0PositiveSemigroup_of_isFellerSemigroup {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0)) :
    IsC0PositiveSemigroup
      (contractionSemigroupOfIsFellerSemigroup hP hc0 hcont).toStronglyContinuousSemigroup := by
  rw [isC0PositiveSemigroup_iff]; intro t f hf x
  rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    contractionSemigroupOfIsFellerSemigroup_apply]
  exact integral_nonneg hf

/-- Compact specialization of `ProbabilityTheory.contractionSemigroupOfIsFellerSemigroup`. -/
def contractionSemigroupOfIsFellerSemigroupCompact {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {P : ℝ → Kernel K K}
    (hP : IsFellerSemigroup P)
    (hcont : ∀ f : C₀(K, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0)) :
    ContractionSemigroup C₀(K, ℝ) :=
  contractionSemigroupOfIsFellerSemigroup hP (fun _ _ ↦ by simp) hcont

/-- Compact specialization of `ProbabilityTheory.isC0PositiveSemigroup_of_isFellerSemigroup`. -/
theorem isC0PositiveSemigroup_of_isFellerSemigroup_compact {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {P : ℝ → Kernel K K}
    (hP : IsFellerSemigroup P)
    (hcont : ∀ f : C₀(K, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0)) :
    IsC0PositiveSemigroup
      (contractionSemigroupOfIsFellerSemigroupCompact hP
        hcont).toStronglyContinuousSemigroup :=
  isC0PositiveSemigroup_of_isFellerSemigroup hP (fun _ _ ↦ by simp) hcont

/-- Regular transition kernels of a Feller semigroup match its Riesz transition measures. -/
theorem semigroupRieszMeasure_contractionSemigroupOfIsFellerSemigroup {E : Type*}
    [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0))
    (t : ℝ≥0) (x : E) [(P (t : ℝ) x).Regular] :
    semigroupRieszMeasure (contractionSemigroupOfIsFellerSemigroup hP hc0 hcont)
        (isC0PositiveSemigroup_of_isFellerSemigroup hP hc0 hcont) t x = P (t : ℝ) x :=
  (eq_semigroupRieszMeasure_of_integral_eq
    (contractionSemigroupOfIsFellerSemigroup hP hc0 hcont)
    (isC0PositiveSemigroup_of_isFellerSemigroup hP hc0 hcont) t x (μ := P (t : ℝ) x) fun φ ↦ by
      rw [contractionSemigroupOfIsFellerSemigroup_apply]; rfl).symm

namespace FellerSemigroup

section RieszMeasure

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Transition sub-probability Borel measure `P_t(x, ·)` associated with a
`ProbabilityTheory.FellerSemigroup` via Riesz–Markov–Kakutani. -/
def rieszMeasure (T : FellerSemigroup E) (t : ℝ≥0) (x : E) : Measure E :=
  semigroupRieszMeasure T.toSemigroup T.isPositive t x

/-- Definitional unfolding of `FellerSemigroup.rieszMeasure`. -/
theorem rieszMeasure_def (T : FellerSemigroup E) (t : ℝ≥0) (x : E) :
    T.rieszMeasure t x = semigroupRieszMeasure T.toSemigroup T.isPositive t x := by
  rw [rieszMeasure]

/-- Integral representation formula for `FellerSemigroup.rieszMeasure` on `C_c(E, ℝ)`. -/
@[simp]
theorem integral_rieszMeasure (T : FellerSemigroup E) (t : ℝ≥0) (x : E) (φ : C_c(E, ℝ)) :
    ∫ y, φ y ∂(T.rieszMeasure t x) = T.apply t (φ : C₀(E, ℝ)) x := by
  rw [rieszMeasure_def, integral_semigroupRieszMeasure, T.apply_eq]

/-- Regularity of `FellerSemigroup.rieszMeasure`. -/
theorem rieszMeasure_regular (T : FellerSemigroup E) (t : ℝ≥0) (x : E) :
    (T.rieszMeasure t x).Regular := semigroupRieszMeasure_regular T.toSemigroup T.isPositive t x

/-- Every `FellerSemigroup.rieszMeasure` is a sub-probability measure. -/
theorem rieszMeasure_isSubProbabilityMeasure (T : FellerSemigroup E) (t : ℝ≥0) (x : E) :
    IsSubProbabilityMeasure (T.rieszMeasure t x) :=
  semigroupRieszMeasure_isSubProbabilityMeasure T.toSemigroup T.isPositive t x

/-- At time `t = 0`, `FellerSemigroup.rieszMeasure` is the Dirac mass at `x`. -/
@[simp]
theorem rieszMeasure_zero (T : FellerSemigroup E) (x : E) :
    T.rieszMeasure 0 x = Measure.dirac x := by rw [rieszMeasure_def, semigroupRieszMeasure_zero]

/-- Uniqueness of regular measures representing `T.apply t` on `C_c(E, ℝ)`. -/
theorem eq_rieszMeasure_of_integral_eq (T : FellerSemigroup E) (t : ℝ≥0) (x : E)
    {μ : Measure E} [μ.Regular]
    (hμ : ∀ φ : C_c(E, ℝ), ∫ y, φ y ∂μ = T.apply t (φ : C₀(E, ℝ)) x) :
    μ = T.rieszMeasure t x := by
  rw [rieszMeasure_def]
  exact eq_semigroupRieszMeasure_of_integral_eq T.toSemigroup T.isPositive t x fun φ ↦ by
    rw [← T.apply_eq]; exact hμ φ

/-- Laplace-transform resolvent integral formula against `FellerSemigroup.rieszMeasure`. -/
theorem resolvent_apply_eq_integral_rieszMeasure (T : FellerSemigroup E) {lam : ℝ}
    (hlam : 0 < lam) (φ : C_c(E, ℝ)) (x : E) :
    T.resolvent lam (φ : C₀(E, ℝ)) x =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * ∫ y, φ y ∂(T.rieszMeasure t.toNNReal x) := by
  rw [T.resolvent_eq_laplace hlam]
  simpa only [rieszMeasure_def] using
    resolvent_apply_eq_integral_semigroupRieszMeasure T.toSemigroup T.isPositive hlam φ x

end RieszMeasure

/-- Constructs a `ProbabilityTheory.FellerSemigroup` from a kernel `IsFellerSemigroup`
preserving `C₀(E, ℝ)` and uniformly continuous at `t = 0`. -/
def ofIsFellerSemigroup {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0)) :
    FellerSemigroup E where
  toSemigroup := contractionSemigroupOfIsFellerSemigroup hP hc0 hcont
  isPositive := isC0PositiveSemigroup_of_isFellerSemigroup hP hc0 hcont

/-- Pointwise expectation formula for `FellerSemigroup.ofIsFellerSemigroup`. -/
@[simp, grind =]
theorem ofIsFellerSemigroup_apply {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℝ → Kernel E E} (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0))
    (t : ℝ≥0) (f : C₀(E, ℝ)) (x : E) :
    (ofIsFellerSemigroup hP hc0 hcont).apply t f x = ∫ y, f y ∂(P (t : ℝ) x) := by
  rw [apply_eq, ofIsFellerSemigroup]
  exact contractionSemigroupOfIsFellerSemigroup_apply hP hc0 hcont t f x

/-- Riesz transition measures of `FellerSemigroup.ofIsFellerSemigroup` recover regular kernel
transition probabilities. -/
theorem rieszMeasure_ofIsFellerSemigroup {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E] {P : ℝ → Kernel E E}
    (hP : IsFellerSemigroup P)
    (hc0 : ∀ (t : ℝ≥0) (f : C₀(E, ℝ)),
      Tendsto (fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) (cocompact E) (𝓝 0))
    (hcont : ∀ f : C₀(E, ℝ),
      TendstoUniformly (fun t : ℝ≥0 ↦ fun x ↦ ∫ y, f y ∂(P (t : ℝ) x)) f (𝓝 0))
    (t : ℝ≥0) (x : E) [(P (t : ℝ) x).Regular] :
    (ofIsFellerSemigroup hP hc0 hcont).rieszMeasure t x = P (t : ℝ) x :=
  semigroupRieszMeasure_contractionSemigroupOfIsFellerSemigroup hP hc0 hcont t x

end FellerSemigroup

/-! ### 3. Martingale problem bridge & Dynkin optional sampling -/

private lemma c0_comp_adp {E Ω : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (φ : C₀(E, ℝ)) : StronglyAdapted ℱ (fun t ω ↦ φ (X t ω)) := fun t ↦
  ((map_continuous φ).measurable.comp (hadp t)).stronglyMeasurable

private lemma c0_comp_prog {E Ω : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) (φ : C₀(E, ℝ)) :
    IsStronglyProgressive ℱ (fun t ω ↦ φ (X t ω)) :=
  (c0_comp_adp hadp φ).isStronglyProgressive_of_isRightContinuous fun ω t ↦
    (map_continuous φ).continuousWithinAt.comp (hrc ω t) (mapsTo_univ _ _)

private lemma abs_dynkin_sub_le {E Ω : Type*} [TopologicalSpace E] (f₀ Lf : C₀(E, ℝ))
    (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :
    |(f₀ (X t ω) - f₀ (X 0 ω)) - ∫ s in (0 : ℝ)..(t : ℝ), Lf (X s.toNNReal ω)| ≤
      2 * ‖f₀‖ + ‖Lf‖ * (t : ℝ) := by
  have hb : |∫ s in (0 : ℝ)..(t : ℝ), Lf (X s.toNNReal ω)| ≤ ‖Lf‖ * (t : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
        (C := ‖Lf‖) (f := fun s : ℝ ↦ Lf (X s.toNNReal ω))
        fun s _ ↦ norm_coe_abs_le Lf (X s.toNNReal ω)
  linarith [abs_sub (f₀ (X t ω) - f₀ (X 0 ω)) (∫ s in (0 : ℝ)..(t : ℝ), Lf (X s.toNNReal ω)),
    abs_sub (f₀ (X t ω)) (f₀ (X 0 ω)), norm_coe_abs_le f₀ (X t ω), norm_coe_abs_le f₀ (X 0 ω)]

private lemma intervalIntegrable_of_prog_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {g : ℝ≥0 → Ω → ℝ} {K : ℝ} (hg : IsStronglyProgressive ℱ g)
    (hbdd : ∀ u ω, |g u ω| ≤ K) (a b : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun s : ℝ ↦ g s.toNNReal ω) volume (a : ℝ) (b : ℝ) := by
  let T : ℝ≥0 := max a b; let : MeasurableSpace Ω := ℱ T
  have hm1 : Measurable (fun s : ℝ ↦
      ((⟨min s.toNNReal T, mem_Iic.mpr (min_le_right _ _)⟩ : Iic T), ω)) :=
    (continuous_real_toNNReal.measurable.min measurable_const).subtype_mk.prodMk measurable_const
  have : Fact (volume (uIoc (a : ℝ) (b : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  have hint_cap : IntegrableOn (fun s : ℝ ↦ g (min s.toNNReal T) ω)
      (uIoc (a : ℝ) (b : ℝ)) volume :=
    Integrable.of_bound ((hg T).comp_measurable hm1).aestronglyMeasurable.restrict K
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hbdd _ _)
  refine intervalIntegrable_iff.mpr (hint_cap.congr_fun (fun s hs ↦ ?_) measurableSet_uIoc)
  have hs_le : s ≤ (T : ℝ) := by rw [uIoc] at hs; exact hs.2.trans (by simp [T])
  simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs_le)]

private lemma setIntegral_intervalIntegral_swap_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G : ℝ → Ω → ℝ} {K : ℝ}
    (hG : StronglyMeasurable (Function.uncurry G)) (hbdd : ∀ u ω, |G u ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) :
    ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), G u ω) ∂P =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, G u ω ∂P) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (s : ℝ) (t : ℝ))) := ⟨by simp⟩
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc (s : ℝ) (t : ℝ))).prod (P.restrict A)) :=
    Integrable.of_bound hG.aestronglyMeasurable K
      (ae_of_all _ fun _ ↦ by simpa [Function.uncurry, Real.norm_eq_abs] using hbdd _ _)
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  rw [intervalIntegral.integral_of_le hst_coe]
  exact (integral_congr_ae (ae_of_all _ fun _ ↦
    intervalIntegral.integral_of_le hst_coe)).trans (integral_integral_swap hint).symm

private lemma setIntegral_intervalIntegral_swap_prog {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {g : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hg : IsStronglyProgressive ℱ g) (hbdd : ∀ u ω, |g u ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) :
    ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), g u.toNNReal ω) ∂P =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, g u.toNNReal ω ∂P) := by
  have hsub : Measurable (fun p : ℝ × Ω ↦ (⟨min (Real.toNNReal p.1) t,
      mem_Iic.mpr (min_le_right _ _)⟩ : Iic t)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const).subtype_mk
  have hg_joint : StronglyMeasurable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ g (min u.toNNReal t) ω) :=
    ((hg t).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).comp_measurable
      (hsub.prodMk measurable_snd)
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hswap := setIntegral_intervalIntegral_swap_bdd (P := P) hg_joint (fun _ _ ↦ hbdd _ _) hst A
  have hcongr : ∀ ω, ∫ u in (s : ℝ)..(t : ℝ), g u.toNNReal ω =
      ∫ u in (s : ℝ)..(t : ℝ), g (min u.toNNReal t) ω := fun _ ↦
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hst_coe] at hu; simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]
  simp_rw [hcongr] at hswap ⊢; rw [hswap]
  exact intervalIntegral.integral_congr fun u hu ↦ by
    rw [uIcc_of_le hst_coe] at hu; simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]

private lemma c0_eval_joint_continuous {E : Type*} [TopologicalSpace E]
    (S : StronglyContinuousSemigroup C₀(E, ℝ)) (g : C₀(E, ℝ)) :
    Continuous (fun p : ℝ × E ↦ S.realOperator p.1 g p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨u₀, x₀⟩ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have h1 := Metric.tendsto_nhds.mp
    ((S.continuous_realOperator_apply g).tendsto u₀) (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp
    ((map_continuous (S.realOperator u₀ g)).tendsto x₀) (ε / 2) (half_pos hε)
  filter_upwards [h1.prod_nhds h2] with ⟨u, x⟩ ⟨hu, hx⟩
  have hpt : |S.realOperator u g x - S.realOperator u₀ g x| ≤
      dist (S.realOperator u g) (S.realOperator u₀ g) :=
    (norm_coe_abs_le (S.realOperator u g - S.realOperator u₀ g) x).trans_eq
      (dist_eq_norm _ _).symm
  rw [Real.dist_eq] at hx ⊢
  linarith [abs_sub_le (S.realOperator u g x) (S.realOperator u₀ g x) (S.realOperator u₀ g x₀)]

/-- **Feller-semigroup to martingale-problem bridge**: if `X` is adapted and right-continuous with
`P[f (X (s + h)) | ℱ s] = S h f (X s)` a.s., then `X` solves the martingale problem for `L`. -/
theorem isMartingaleProblemSolution_of_c0_semigroup_condExp {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    (S : StronglyContinuousSemigroup C₀(E, ℝ)) {L : (E → ℝ) → E → ℝ}
    (hL : ∀ f : S.generator.domain, ∀ x : E, L (f : C₀(E, ℝ)) x = S.generator f x)
    (hcond : ∀ (f : C₀(E, ℝ)) (s h : ℝ≥0),
      P[fun ω ↦ f (X (s + h) ω) | ℱ s] =ᵐ[P] fun ω ↦ S h f (X s ω)) :
    IsMartingaleProblemSolution L {g : E → ℝ | ∃ f : S.generator.domain, g = ⇑(f : C₀(E, ℝ))}
      ℱ X P := by
  rintro g ⟨f, rfl⟩
  let f₀ : C₀(E, ℝ) := (f : C₀(E, ℝ)); let Lf : C₀(E, ℝ) := S.generator f
  have hcomp_adp := c0_comp_adp hadp
  have hLf_eq : ∀ u ω, L f₀ (X u ω) = Lf (X u ω) := fun u ω ↦ hL f (X u ω)
  have hLfX_prog : IsStronglyProgressive ℱ (fun t ω ↦ L f₀ (X t ω)) := by
    simpa only [hLf_eq] using c0_comp_prog hadp hrc Lf
  have hLf_bdd : ∀ u ω, |L f₀ (X u ω)| ≤ ‖Lf‖ := fun u ω ↦ hLf_eq u ω ▸ norm_coe_abs_le Lf (X u ω)
  have h_int_traj := intervalIntegrable_of_prog_bdd hLfX_prog hLf_bdd
  refine ⟨fun t ↦ ae_of_all _ fun ω ↦ h_int_traj 0 t ω, ?_⟩
  have hM_adp : StronglyAdapted ℱ (dynkinProcess L X f₀) := fun t ↦
    ((hcomp_adp f₀ t).sub ((hcomp_adp f₀ 0).mono (ℱ.mono (zero_le (a := t))))).sub
      (hLfX_prog.stronglyAdapted_timeIntegral t)
  have hM_int : ∀ t : ℝ≥0, Integrable (dynkinProcess L X f₀ t) P := fun t ↦
    Integrable.of_bound ((hM_adp t).mono (ℱ.le t)).aestronglyMeasurable
      (2 * ‖f₀‖ + ‖Lf‖ * (t : ℝ)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, dynkinProcess_apply]
        simpa only [hLf_eq] using abs_dynkin_sub_le f₀ Lf X t ω)
  refine (hM_adp.martingale_iff_setIntegral_eq hM_int).mpr fun s t hst A hA ↦ ?_
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hpt : ∀ ω, dynkinProcess L X f₀ t ω - dynkinProcess L X f₀ s ω =
      (f₀ (X t ω) - f₀ (X s ω)) - ∫ u in (s : ℝ)..(t : ℝ), L f₀ (X u.toNNReal ω) :=
    fun ω ↦ dynkinProcess_sub L X f₀ (h_int_traj 0 s ω) (h_int_traj s t ω)
  have hcomp_int : ∀ (φ : C₀(E, ℝ)) (r : ℝ≥0), Integrable (fun ω ↦ φ (X r ω)) P := fun φ r ↦
    Integrable.of_bound ((hcomp_adp φ r).mono (ℱ.le r)).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun ω ↦ φ.norm_coe_le_norm (X r ω))
  have hI_int : Integrable (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), L f₀ (X u.toNNReal ω)) P :=
    (((hcomp_int f₀ t).sub (hcomp_int f₀ s)).sub ((hM_int t).sub (hM_int s))).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.sub_apply]; linarith [hpt ω])
  have hcond_int : ∀ (φ : C₀(E, ℝ)) {u : ℝ≥0}, s ≤ u →
      ∫ ω in A, φ (X u ω) ∂P = ∫ ω in A, S (u - s) φ (X s ω) ∂P := fun φ {u} hsu ↦ by
    rw [← setIntegral_condExp (ℱ.le s) (hcomp_int φ u) hA]
    refine setIntegral_congr_ae (ℱ.le s A hA) ?_
    filter_upwards [hcond φ s (u - s)] with ω hω _; rwa [add_tsub_cancel_of_le hsu] at hω
  obtain ⟨M, hM_bdd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ((t - s : ℝ≥0) : ℝ))).bddAbove_image
    ((S.continuous_realOperator_apply Lf).norm.continuousOn)
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min (u - (s : ℝ)) ((t - s : ℝ≥0) : ℝ))
  let G : ℝ → Ω → ℝ := fun u ω ↦ S.realOperator (clamp u) Lf (X s ω)
  have hG_bdd : ∀ u ω, |G u ω| ≤ M := fun u ω ↦
    (norm_coe_abs_le (S.realOperator (clamp u) Lf) (X s ω)).trans
      (hM_bdd ⟨clamp u, ⟨le_max_left _ _, max_le (t - s).coe_nonneg (min_le_right _ _)⟩, rfl⟩)
  have hG_sm : StronglyMeasurable (Function.uncurry G) :=
    ((c0_eval_joint_continuous S Lf).comp
      ((continuous_const.max ((continuous_fst.sub continuous_const).min
        continuous_const)).prodMk continuous_snd)).measurable.comp
      (measurable_fst.prodMk (((hadp s).mono (ℱ.le s) le_rfl).comp measurable_snd))
      |>.stronglyMeasurable
  have h_G_eq : ∀ u ∈ Set.uIcc (s : ℝ) (t : ℝ), clamp u = u - (s : ℝ) := fun u hu ↦ by
    rw [uIcc_of_le hst_coe] at hu
    have h2 : u - (s : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := by rw [NNReal.coe_sub hst]; linarith [hu.2]
    simp [clamp, min_eq_left h2, max_eq_right (sub_nonneg.mpr hu.1)]
  have h_rhs_eq : ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, G u ω ∂P) =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, L f₀ (X u.toNNReal ω) ∂P) := by
    rw [intervalIntegral.integral_of_le hst_coe, intervalIntegral.integral_of_le hst_coe]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hsu_nn : s ≤ u.toNNReal :=
      (Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans hu.1.le)).mpr hu.1.le
    have hclamp_u : clamp u = ((u.toNNReal - s : ℝ≥0) : ℝ) := by
      rw [h_G_eq u (by rw [uIcc_of_le hst_coe]; exact ⟨hu.1.le, hu.2⟩), NNReal.coe_sub hsu_nn,
        Real.coe_toNNReal u (s.coe_nonneg.trans hu.1.le)]
    simp only [hLf_eq]; rw [hcond_int Lf hsu_nn]
    exact setIntegral_congr_fun (ℱ.le s A hA) fun ω _ ↦ by
      simp only [G, hclamp_u, StronglyContinuousSemigroup.realOperator_coe]
  have hftc_omega : ∫ ω in A, (S (t - s) f₀ (X s ω) - f₀ (X s ω)) ∂P =
      ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), G u ω) ∂P := by
    refine setIntegral_congr_fun (ℱ.le s A hA) fun ω _ ↦ ?_
    have hback := c0_realOperator_sub_eq_integral_backward S f (t - s).coe_nonneg (X s ω)
    rw [S.realOperator_coe] at hback
    rw [hback, show (0 : ℝ) = (s : ℝ) - (s : ℝ) from (sub_self _).symm,
      show ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) from NNReal.coe_sub hst,
      ← intervalIntegral.integral_comp_sub_right (fun τ ↦ S.realOperator τ Lf (X s ω)) (s : ℝ)]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [← h_G_eq u (by rw [uIcc_of_le hst_coe] at hu ⊢; exact hu)]
  have hdiff_eq : ∫ ω in A, (dynkinProcess L X f₀ t ω - dynkinProcess L X f₀ s ω) ∂P = 0 := by
    have hft : IntegrableOn (fun ω ↦ f₀ (X t ω) - f₀ (X s ω)) A P :=
      (hcomp_int f₀ t).integrableOn.sub (hcomp_int f₀ s).integrableOn
    simp_rw [hpt]
    rw [integral_sub hft hI_int.integrableOn,
      integral_sub (hcomp_int f₀ t).integrableOn (hcomp_int f₀ s).integrableOn,
      hcond_int f₀ hst, setIntegral_intervalIntegral_swap_prog hLfX_prog hLf_bdd hst A,
      ← integral_sub (hcomp_int (S (t - s) f₀) s).integrableOn (hcomp_int f₀ s).integrableOn,
      hftc_omega, setIntegral_intervalIntegral_swap_bdd (P := P) hG_sm hG_bdd hst A, h_rhs_eq,
      sub_self]
  rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hdiff_eq; linarith

namespace FellerSemigroup

section DynkinMartingale

variable {E : Type*} [TopologicalSpace E]

/-- Canonical extension of `T.generator` to `(E → ℝ) → E → ℝ`, agreeing with `T.generator f`
for every `f ∈ T.generatorDomain`. -/
def generatorExtend (T : FellerSemigroup E) (g : E → ℝ) (x : E) : ℝ := by
  classical
  exact if h : ∃ f : T.generatorDomain, ⇑(f : C₀(E, ℝ)) = g then T.generator h.choose x else 0

/-- Evaluation of `FellerSemigroup.generatorExtend` on `f ∈ T.generatorDomain`. -/
@[simp, grind =]
theorem generatorExtend_coe (T : FellerSemigroup E) (f : T.generatorDomain) (x : E) :
    T.generatorExtend (f : C₀(E, ℝ)) x = T.generator f x := by
  classical
  simp only [generatorExtend]
  split_ifs with h
  · rw [Subtype.ext (DFunLike.coe_injective h.choose_spec)]
  · exact absurd ⟨f, rfl⟩ h

/-- Pointwise evaluation of the Dynkin process associated with `T.generatorExtend`. -/
theorem dynkinProcess_generatorExtend_apply {Ω : Type*} (T : FellerSemigroup E)
    (X : ℝ≥0 → Ω → E) (f : T.generatorDomain) (t : ℝ≥0) (ω : Ω) :
    dynkinProcess T.generatorExtend X (f : C₀(E, ℝ)) t ω =
      (f : C₀(E, ℝ)) (X t ω) - (f : C₀(E, ℝ)) (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), T.generator f (X s.toNNReal ω) := by
  simp only [dynkinProcess_apply, generatorExtend_coe]

/-- **Feller Markov processes solve the Dynkin martingale problem** on `T.generatorDomain`. -/
theorem isMartingaleProblemSolution [MeasurableSpace E] [OpensMeasurableSpace E]
    (T : FellerSemigroup E) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    (hcond : ∀ (g : C₀(E, ℝ)) (s h : ℝ≥0),
      P[fun ω ↦ g (X (s + h) ω) | ℱ s] =ᵐ[P] fun ω ↦ T.apply h g (X s ω)) :
    IsMartingaleProblemSolution T.generatorExtend
      {g : E → ℝ | ∃ f : T.generatorDomain, g = ⇑(f : C₀(E, ℝ))} ℱ X P := by
  rw [show {g : E → ℝ | ∃ f : T.generatorDomain, g = ⇑(f : C₀(E, ℝ))} =
      {g : E → ℝ | ∃ f : T.toStronglyContinuousSemigroup.generator.domain, g = ⇑(f : C₀(E, ℝ))} by
    ext g; simp [T.mem_generatorDomain_iff]]
  refine isMartingaleProblemSolution_of_c0_semigroup_condExp (P := P) hadp hrc
    T.toStronglyContinuousSemigroup (fun f x ↦ ?_) fun g s h ↦ ?_
  · rw [T.generatorExtend_coe ⟨(f : C₀(E, ℝ)),
      (T.mem_generatorDomain_iff (f : C₀(E, ℝ))).mpr f.2⟩ x, T.generator_apply_eq]
  · simpa only [T.apply_eq, T.toStronglyContinuousSemigroup_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hcond g s h

/-- **Dynkin's martingale theorem for `FellerSemigroup`**: for an adapted right-continuous Markov
process `X` with conditional semigroup transition `T`, `dynkinProcess T.generatorExtend X f` is an
`ℱ`-martingale for every `f ∈ T.generatorDomain`. -/
theorem isMartingale_dynkin [MeasurableSpace E] [OpensMeasurableSpace E]
    (T : FellerSemigroup E) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    (hcond : ∀ (g : C₀(E, ℝ)) (s h : ℝ≥0),
      P[fun ω ↦ g (X (s + h) ω) | ℱ s] =ᵐ[P] fun ω ↦ T.apply h g (X s ω))
    (f : T.generatorDomain) :
    Martingale (dynkinProcess T.generatorExtend X (f : C₀(E, ℝ))) ℱ P :=
  (T.isMartingaleProblemSolution hadp hrc hcond ⟨f, rfl⟩).2

private lemma continuous_timeIntegral_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {g : ℝ≥0 → Ω → ℝ} {C : ℝ} (hg : IsStronglyProgressive ℱ g)
    (hbdd : ∀ u ω, |g u ω| ≤ C) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal ω) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbdd 0 ω)
  have hint := intervalIntegrable_of_prog_bdd hg hbdd
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht ↦ ?_⟩
  have hsub : (∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal ω) -
      (∫ s in (0 : ℝ)..(t₀ : ℝ), g s.toNNReal ω) = ∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal ω :=
    intervalIntegral.integral_interval_sub_left (hint 0 t ω) (hint 0 t₀ ω)
  have hbound : |∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal ω| ≤ C * |(t : ℝ) - (t₀ : ℝ)| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (t₀ : ℝ)) (b := (t : ℝ)) (C := C) (f := fun s : ℝ ↦ g s.toNNReal ω)
      fun s _ ↦ by simpa only [Real.norm_eq_abs] using hbdd s.toNNReal ω
  have hdist_lt : |(t : ℝ) - (t₀ : ℝ)| < ε / (C + 1) := by simpa only [NNReal.dist_eq] using ht
  rw [Real.dist_eq, hsub]
  calc |∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal ω| ≤ C * |(t : ℝ) - (t₀ : ℝ)| := hbound
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith [abs_nonneg ((t : ℝ) - (t₀ : ℝ))]
    _ = ε := by field_simp

/-- **Dynkin's stopped expectation formula for `FellerSemigroup`**: for a bounded `ℱ`-stopping
time `τ ≤ K` and an adapted right-continuous Markov process `X` with transition semigroup `T`,
`E[f(X_τ)] - E[f(X_0)] = E[∫₀^τ (A f)(X_s) ds]` for every `f ∈ T.generatorDomain`. -/
theorem dynkin_stopped_expectation [MeasurableSpace E] [OpensMeasurableSpace E]
    (T : FellerSemigroup E) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E}
    (hadp : Adapted ℱ X) (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    (hcond : ∀ (g : C₀(E, ℝ)) (s h : ℝ≥0),
      P[fun ω ↦ g (X (s + h) ω) | ℱ s] =ᵐ[P] fun ω ↦ T.apply h g (X s ω))
    (f : T.generatorDomain) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {K : ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ K) :
    (∫ ω, (f : C₀(E, ℝ)) (X ((τ ω).untopD 0) ω) ∂P) - ∫ ω, (f : C₀(E, ℝ)) (X 0 ω) ∂P =
      ∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        T.generator f (X s.toNNReal ω)) ∂P := by
  let f₀ : C₀(E, ℝ) := (f : C₀(E, ℝ)); let Lf : C₀(E, ℝ) := T.generator f
  let M : ℝ≥0 → Ω → ℝ := dynkinProcess T.generatorExtend X f₀
  have hM : Martingale M ℱ P := T.isMartingale_dynkin hadp hrc hcond f
  have hcomp_adp := c0_comp_adp hadp
  have hLf_bdd : ∀ u ω, |Lf (X u ω)| ≤ ‖Lf‖ := fun u ω ↦ norm_coe_abs_le Lf (X u ω)
  have hgen_f₀ : ∀ x, T.generatorExtend (f₀ : C₀(E, ℝ)) x = Lf x := T.generatorExtend_coe f
  have hM_eq : ∀ t ω, M t ω =
      (f₀ (X t ω) - f₀ (X 0 ω)) - ∫ s in (0 : ℝ)..(t : ℝ), Lf (X s.toNNReal ω) :=
    fun t ω ↦ by simp only [M, dynkinProcess_apply, hgen_f₀]
  let C : ℝ := 2 * ‖f₀‖ + ‖Lf‖ * ((K + 1 : ℝ≥0) : ℝ)
  have hM_bdd : ∀ t : ℝ≥0, t ≤ K + 1 → ∀ ω, |M t ω| ≤ C := fun t ht ω ↦ by
    rw [hM_eq]; refine (abs_dynkin_sub_le f₀ Lf X t ω).trans ?_; dsimp only [C]; gcongr
  let τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ TauCeti.dyadicCeilTime n (τ ω)
  have hτn (n : ℕ) : IsStoppingTime ℱ (τn n) := hτ.dyadicCeilTime n
  have hτn_cnt (n : ℕ) : (Set.range (τn n)).Countable :=
    TauCeti.countable_range_dyadicCeilTime τ n
  have hτn_le (n : ℕ) (ω : Ω) : τn n ω ≤ ((K + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    (TauCeti.monotone_dyadicCeilTime n (hτ_le ω)).trans ((TauCeti.dyadicCeilTime_lt n K).le.trans
      (WithTop.coe_le_coe.mpr
        (add_le_add_right (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) K)))
  have hM_rc (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun u : ℝ≥0 ↦ M u ω) (Set.Ici t) t := by
    have hf_rc := (map_continuous f₀).continuousWithinAt.comp
      (continuousWithinAt_Ioi_iff_Ici.mp (hrc ω t)) (mapsTo_univ _ _)
    have hint_c : ContinuousAt (fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), Lf (X s.toNNReal ω)) t :=
      (continuous_timeIntegral_of_bounded (c0_comp_prog hadp hrc Lf) hLf_bdd ω).continuousAt
    exact ((hf_rc.sub (continuousWithinAt_const (b := f₀ (X 0 ω)))).sub
      hint_c.continuousWithinAt).congr
      (fun u _ ↦ by simp only [Pi.sub_apply, Function.comp_apply, hM_eq])
      (by simp only [Pi.sub_apply, Function.comp_apply, hM_eq])
  have hτ_ne_top (ω : Ω) : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top K))
  have hM_tendsto (ω : Ω) : Tendsto (fun n ↦ stoppedValue M (τn n) ω) atTop
      (𝓝 (stoppedValue M τ ω)) :=
    TauCeti.tendsto_stoppedValue_dyadicCeilTime M τ ω (hτ_ne_top ω) (hM_rc ω _)
  have hint_M_n (n : ℕ) : ∫ ω, stoppedValue M (τn n) ω ∂P = 0 := by
    rw [integral_congr_ae (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτn n)
      (hτn_le n) (hτn_cnt n)), integral_condExp (hτn n).measurableSpace_le]
    have h0 := hM.setIntegral_eq (zero_le (a := K + 1)) MeasurableSet.univ
    rw [Measure.restrict_univ] at h0
    linarith [show ∫ ω, M 0 ω ∂P = 0 by simp [M, dynkinProcess_apply]]
  have hM_int_n (n : ℕ) : AEStronglyMeasurable (stoppedValue M (τn n)) P :=
    (hM.integrable_stoppedValue_of_countable_range (hτn n) (hτn_cnt n)
      (hτn_le n)).aestronglyMeasurable
  have hM_zero : ∫ ω, stoppedValue M τ ω ∂P = 0 := tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun _ ↦ C) hM_int_n (integrable_const C)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        have hle : (τn n ω).untopA ≤ K + 1 := (WithTop.untopA_le_iff
          (ne_of_lt (lt_of_le_of_lt (hτn_le n ω) (WithTop.coe_lt_top (K + 1))))).mpr (hτn_le n ω)
        simpa only [stoppedValue, Real.norm_eq_abs] using hM_bdd _ hle ω)
      (Filter.Eventually.of_forall hM_tendsto))
    (by simpa only [hint_M_n] using tendsto_const_nhds)
  have huntop_eq (ω : Ω) : (τ ω).untopD 0 = (τ ω).untopA := by
    lift τ ω to ℝ≥0 using hτ_ne_top ω with r
    rw [WithTop.untopD_coe, WithTop.untopA_eq_untop WithTop.coe_ne_top]; rfl
  have hstopped_M (ω : Ω) : stoppedValue M τ ω =
      (f₀ (X ((τ ω).untopD 0) ω) - f₀ (X 0 ω)) -
        ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ), Lf (X s.toNNReal ω) := by
    simp only [stoppedValue, huntop_eq ω, hM_eq]
  let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ f₀ (X t ω)
  have hu_int : Integrable (fun ω ↦ f₀ (X ((τ ω).untopD 0) ω)) P := by
    rw [show (fun ω ↦ f₀ (X ((τ ω).untopD 0) ω)) = stoppedValue u τ from
      funext fun ω ↦ by simp only [stoppedValue, u, huntop_eq ω]]
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((hcomp_adp f₀).stronglyMeasurable_stoppedValue_of_countable_range
        (hτn n) (hτn_cnt n)).mono (hτn n).measurableSpace_le |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ TauCeti.tendsto_stoppedValue_dyadicCeilTime u τ ω
        (hτ_ne_top ω) <| (map_continuous f₀).continuousWithinAt.comp
          (continuousWithinAt_Ioi_iff_Ici.mp (hrc ω _)) (mapsTo_univ _ _))) ‖f₀‖
      (Filter.Eventually.of_forall fun ω ↦ f₀.norm_coe_le_norm _)
  have h0_int : Integrable (fun ω ↦ f₀ (X 0 ω)) P := Integrable.of_bound
    ((hcomp_adp f₀ 0).mono (ℱ.le 0)).aestronglyMeasurable ‖f₀‖
    (Filter.Eventually.of_forall fun ω ↦ f₀.norm_coe_le_norm (X 0 ω))
  have hM_stopped_int : Integrable (stoppedValue M τ) P := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop hM_int_n (Filter.Eventually.of_forall hM_tendsto)) C
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [stoppedValue, Real.norm_eq_abs] using hM_bdd _
        (((WithTop.untopA_le_iff (hτ_ne_top ω)).mpr (hτ_le ω)).trans le_self_add) ω)
  have hI_int : Integrable
      (fun ω ↦ ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) P :=
    ((hu_int.sub h0_int).sub hM_stopped_int).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; linarith [hstopped_M ω])
  have hsplit : ∫ ω, stoppedValue M τ ω ∂P =
      ((∫ ω, f₀ (X ((τ ω).untopD 0) ω) ∂P) - ∫ ω, f₀ (X 0 ω) ∂P) -
        ∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ), Lf (X s.toNNReal ω)) ∂P := by
    have hu0 : Integrable (fun ω ↦ f₀ (X ((τ ω).untopD 0) ω) - f₀ (X 0 ω)) P := hu_int.sub h0_int
    simp_rw [hstopped_M]; rw [integral_sub hu0 hI_int, integral_sub hu_int h0_int]
  linarith

end DynkinMartingale

end FellerSemigroup

end ProbabilityTheory

/-! ### 4. Euclidean compound Poisson Feller semigroup & non-compact witnesses -/

namespace ProbabilityTheory

open MeasureTheory Semigroups TauCeti.Semigroups

private lemma abs_translate_sub_le {d : ℕ} (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (x z : EuclideanSpace ℝ (Fin d)) : |f (x + z) - f x| ≤ 2 * ‖f‖ := by
  linarith [abs_sub (f (x + z)) (f x), norm_coe_abs_le f (x + z), norm_coe_abs_le f x]

private lemma integrable_translate_sub {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ f (x + z) - f x) ν :=
  Integrable.of_bound
    (((map_continuous f).comp (continuous_const_add x)).sub continuous_const).aestronglyMeasurable
    (2 * ‖f‖) (Filter.Eventually.of_forall fun z ↦
      (Real.norm_eq_abs _).trans_le (abs_translate_sub_le f x z))

private lemma tendsto_cocompact_translate_sub_integral {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    Tendsto (fun x ↦ ∫ z, (f (x + z) - f x) ∂ν)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [Metric.tendsto_nhds]; intro ε hε
  let B : ℕ → Set E := fun R ↦ Metric.closedBall (0 : E) (R : ℝ)
  have hmono : Monotone B := fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have hunion : (⋃ R : ℕ, B R) = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Metric.mem_closedBall,
      dist_zero_right]; exact exists_nat_ge ‖z‖
  have hlim : Tendsto (fun R : ℕ ↦ ν (B R)) atTop (𝓝 (ν Set.univ)) := by
    simpa only [Function.comp_def, hunion] using MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have hδ₁_pos : 0 < ε / (8 * (‖f‖ + 1)) := by positivity
  have hν1 : (0 : ℝ) < ν.real Set.univ + 1 := by positivity
  have hδ₂_pos : 0 < ε / (4 * (ν.real Set.univ + 1)) := by positivity
  obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.mp (by
      simpa [tsub_self] using
        ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top ν Set.univ))))
    (ENNReal.ofReal (ε / (8 * (‖f‖ + 1)))) (ENNReal.ofReal_pos.mpr hδ₁_pos)).exists
  have hnu_compl_le : ν.real (B R)ᶜ ≤ ε / (8 * (‖f‖ + 1)) := by
    rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal hδ₁_pos.le ?_
    rwa [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top ν (B R))]
  obtain ⟨C, hCc, hCsub⟩ := mem_cocompact.mp ((zero_at_infty f) (Metric.ball_mem_nhds 0 hδ₂_pos))
  obtain ⟨Rf, hCRf⟩ := hCc.isBounded.subset_closedBall (0 : E)
  let R₀ : ℝ := max Rf 0
  refine mem_cocompact.mpr
    ⟨Metric.closedBall (0 : E) (R₀ + (R : ℝ) + 1), isCompact_closedBall (0 : E) _, fun x hx ↦ ?_⟩
  have hx_norm : R₀ + (R : ℝ) + 1 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hfy_small : ∀ y : E, R₀ < ‖y‖ → |f y| < ε / (4 * (ν.real Set.univ + 1)) := fun y hy ↦ by
    simpa [Real.dist_eq] using hCsub fun hyC ↦ by
      have hyB : ‖y‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hCRf hyC
      linarith [le_max_left Rf 0]
  have hfx_small := hfy_small x (by linarith [le_max_right Rf 0, Nat.cast_nonneg (α := ℝ) R])
  have hfxz_small : ∀ z ∈ B R, |f (x + z) - f x| ≤ ε / (2 * (ν.real Set.univ + 1)) :=
    fun z hz ↦ by
      have hz_norm : ‖z‖ ≤ (R : ℝ) := by simpa [B, dist_zero_right] using hz
      have htri : ‖x‖ - ‖z‖ ≤ ‖x + z‖ := by
        have := norm_add_le (x + z) (-z)
        simp only [add_neg_cancel_right, norm_neg] at this; linarith
      have hadd := (abs_sub (f (x + z)) (f x)).trans
        (add_le_add (hfy_small (x + z) (by linarith)).le hfx_small.le)
      exact hadd.trans_eq (by field_simp; ring)
  have hfi := integrable_translate_sub ν f x
  have hBR_le : ∫ z in B R, |f (x + z) - f x| ∂ν ≤ ε / 2 := by
    refine (integral_mono_ae hfi.abs.integrableOn (integrable_const _)
      ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
        (Filter.Eventually.of_forall hfxz_small))).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hmass : ν.real (B R) ≤ ν.real Set.univ + 1 :=
      (ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (subset_univ _))).trans
        (le_add_of_nonneg_right zero_le_one)
    calc ν.real (B R) * (ε / (2 * (ν.real Set.univ + 1)))
        ≤ (ν.real Set.univ + 1) * (ε / (2 * (ν.real Set.univ + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  have hBRc_le : ∫ z in (B R)ᶜ, |f (x + z) - f x| ∂ν ≤ ε / 4 := by
    refine (integral_mono_ae hfi.abs.integrableOn (integrable_const _)
      (Filter.Eventually.of_forall fun z ↦ abs_translate_sub_le f x z)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have hpos : (0 : ℝ) < ‖f‖ + 1 := by positivity
    calc ν.real (B R)ᶜ * (2 * ‖f‖)
        ≤ (ε / (8 * (‖f‖ + 1))) * (2 * ‖f‖ + 2) := by gcongr; linarith
      _ = ε / 4 := by field_simp; ring
  have h1 : |∫ z, (f (x + z) - f x) ∂ν| ≤ ∫ z, |f (x + z) - f x| ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ f (x + z) - f x)
  have h2 := integral_add_compl (s := B R) Metric.isClosed_closedBall.measurableSet hfi.abs
  change dist (∫ z, (f (x + z) - f x) ∂ν) 0 < ε; rw [Real.dist_eq, sub_zero]; linarith

/-- Continuous linear generator `f ↦ (x ↦ ∫ z, (f (x + z) - f x) ∂ν)` on
`C₀(EuclideanSpace ℝ (Fin d), ℝ)` for a finite Borel intensity measure `ν`. -/
def compoundPoissonGeneratorCLM {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun x ↦ ∫ z, (f (x + z) - f x) ∂ν
          continuous_toFun := MeasureTheory.continuous_of_dominated
            (bound := fun _ ↦ (2 * ‖f‖ : ℝ))
            (fun x ↦ (((map_continuous f).comp (continuous_const_add x)).sub
              continuous_const).aestronglyMeasurable)
            (fun x ↦ Filter.Eventually.of_forall fun z ↦
              (Real.norm_eq_abs _).trans_le (abs_translate_sub_le f x z))
            (integrable_const _)
            (Filter.Eventually.of_forall fun z ↦
              ((map_continuous f).comp (continuous_add_const z)).sub (map_continuous f))
          zero_at_infty' := tendsto_cocompact_translate_sub_integral ν f }
      map_add' := fun f g ↦ ZeroAtInftyContinuousMap.ext fun x ↦ by
        change ∫ z, ((f (x + z) + g (x + z)) - (f x + g x)) ∂ν =
          (∫ z, (f (x + z) - f x) ∂ν) + ∫ z, (g (x + z) - g x) ∂ν
        simpa only [add_sub_add_comm] using
          integral_add (integrable_translate_sub ν f x) (integrable_translate_sub ν g x)
      map_smul' := fun c f ↦ ZeroAtInftyContinuousMap.ext fun x ↦ by
        change ∫ z, (c * f (x + z) - c * f x) ∂ν = c * ∫ z, (f (x + z) - f x) ∂ν
        simp_rw [← mul_sub]; exact integral_const_mul c _ }
    (2 * ν.real Set.univ)
    (fun f ↦ (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ by
      rw [Real.norm_eq_abs]
      change |∫ z, (f (x + z) - f x) ∂ν| ≤ 2 * ν.real Set.univ * ‖f‖
      rw [← compoundPoissonGenerator_apply ν (⇑f) x]
      exact (abs_compoundPoissonGenerator_le ν (norm_coe_abs_le f) x).trans_eq (by ring))

/-- Pointwise evaluation of `ProbabilityTheory.compoundPoissonGeneratorCLM`. -/
@[simp, grind =]
theorem compoundPoissonGeneratorCLM_apply {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    compoundPoissonGeneratorCLM ν f x = ∫ z, (f (x + z) - f x) ∂ν := by
  rw [compoundPoissonGeneratorCLM]; rfl

/-- Identification of `compoundPoissonGeneratorCLM` with `compoundPoissonGenerator`. -/
theorem compoundPoissonGeneratorCLM_eq_compoundPoissonGenerator {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    compoundPoissonGeneratorCLM ν f x = compoundPoissonGenerator ν f x := by
  rw [compoundPoissonGeneratorCLM_apply, compoundPoissonGenerator_apply]

private lemma compoundPoissonGeneratorCLM_pow_apply {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((compoundPoissonGeneratorCLM ν ^ n) f) x = (compoundPoissonGenerator ν)^[n] f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply',
      compoundPoissonGeneratorCLM_apply, compoundPoissonGenerator_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp only [ih (x + z), ih x])

private lemma compoundPoissonSemigroup_ofBounded_apply {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (t : ℝ≥0)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyContinuousSemigroup.ofBounded (compoundPoissonGeneratorCLM ν) t f x =
      ∫ y, f (x + y) ∂(compoundPoissonSemigroup ν t) := by
  let E := EuclideanSpace ℝ (Fin d); let B := compoundPoissonGeneratorCLM ν
  let φ : (C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)) →L[ℝ] ℝ :=
    LinearMap.mkContinuous { toFun := fun A ↦ A f x, map_add' := by simp, map_smul' := by simp }
      ‖f‖ (fun A ↦ (Real.norm_eq_abs _).trans_le <|
        (norm_coe_abs_le (A f) x).trans (A.le_opNorm f) |>.trans (by rw [mul_comm]))
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℝ) • B)).mapL φ
  rw [show (fun n : ℕ ↦ φ ((Nat.factorial n : ℝ)⁻¹ • ((t : ℝ) • B) ^ n)) = fun n : ℕ ↦
      ((t : ℝ) ^ n / (Nat.factorial n : ℝ)) * (compoundPoissonGenerator ν)^[n] f x from
    funext fun n ↦ by
      change (Nat.factorial n : ℝ)⁻¹ * (((((t : ℝ) • B) ^ n) f) x) = _
      rw [smul_pow, smul_apply, smul_apply, smul_eq_mul, compoundPoissonGeneratorCLM_pow_apply]
      ring] at hsum
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply]
  change φ (NormedSpace.exp ((t : ℝ) • B)) = _
  rw [← hsum.tsum_eq, ← integral_dirac_conv_compoundPoissonSemigroup_eq_tsum_generator ν
      (map_continuous f).measurable (C := ‖f‖) (norm_coe_abs_le f) t x,
    Measure.dirac_conv, integral_map (measurable_const_add x).aemeasurable
      (map_continuous f).measurable.aestronglyMeasurable]

/-- **Euclidean compound Poisson Feller semigroup**: for any dimension `d` and finite Borel jump
intensity measure `ν` on `EuclideanSpace ℝ (Fin d)`, `compoundPoissonFellerSemigroup ν` is the
`FellerSemigroup` generated by `compoundPoissonGeneratorCLM ν` on `C₀`. -/
def compoundPoissonFellerSemigroup {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] : FellerSemigroup (EuclideanSpace ℝ (Fin d)) where
  toSemigroup :=
    { toStronglyContinuousSemigroup :=
        StronglyContinuousSemigroup.ofBounded (compoundPoissonGeneratorCLM ν)
      contracting := fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
        rw [one_mul]; refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun x ↦ ?_
        change |StronglyContinuousSemigroup.ofBounded (compoundPoissonGeneratorCLM ν) t f x| ≤ ‖f‖
        rw [compoundPoissonSemigroup_ofBounded_apply]
        exact abs_integral_markov_le (compoundPoissonSemigroup ν t)
          ((map_continuous f).comp (continuous_const_add x)).measurable
          (fun y ↦ norm_coe_abs_le f (x + y)) }
  isPositive := isC0PositiveSemigroup_iff.mpr fun t f hf x ↦ by
    rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    change 0 ≤ StronglyContinuousSemigroup.ofBounded (compoundPoissonGeneratorCLM ν) t f x
    rw [compoundPoissonSemigroup_ofBounded_apply]; exact integral_nonneg fun y ↦ hf (x + y)

/-- Convolution-integral formula for `ProbabilityTheory.compoundPoissonFellerSemigroup`. -/
@[simp, grind =]
theorem compoundPoissonFellerSemigroup_apply {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (t : ℝ≥0) (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (compoundPoissonFellerSemigroup ν).apply t f x =
      ∫ y, f (x + y) ∂(compoundPoissonSemigroup ν t) := by
  rw [FellerSemigroup.apply_eq, compoundPoissonFellerSemigroup]
  exact compoundPoissonSemigroup_ofBounded_apply ν t f x

/-- The generator domain of `ProbabilityTheory.compoundPoissonFellerSemigroup ν` is `⊤`. -/
@[simp, grind =]
theorem compoundPoissonFellerSemigroup_generatorDomain {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    (compoundPoissonFellerSemigroup ν).generatorDomain = ⊤ := by
  rw [FellerSemigroup.generatorDomain_def, FellerSemigroup.toStronglyContinuousSemigroup_def,
    compoundPoissonFellerSemigroup]
  change (StronglyContinuousSemigroup.ofBounded _).generator.domain = ⊤
  rw [StronglyContinuousSemigroup.ofBounded_generator]; rfl

/-- Generator formula for `ProbabilityTheory.compoundPoissonFellerSemigroup`:
`A f x = ∫ z, (f (x + z) - f x) ∂ν`. -/
@[simp, grind =]
theorem compoundPoissonFellerSemigroup_generator {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (f : (compoundPoissonFellerSemigroup ν).generatorDomain)
    (x : EuclideanSpace ℝ (Fin d)) :
    (compoundPoissonFellerSemigroup ν).generator f x =
      ∫ z, ((f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x + z) -
        (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x) ∂ν := by
  have hpmap : LinearPMap.mk (compoundPoissonFellerSemigroup ν).generatorDomain
      (compoundPoissonFellerSemigroup ν).generator =
      ((compoundPoissonGeneratorCLM ν :
        C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)).toPMap ⊤) := by
    rw [FellerSemigroup.linearPMap_generator, FellerSemigroup.toStronglyContinuousSemigroup_def,
      compoundPoissonFellerSemigroup]
    change (StronglyContinuousSemigroup.ofBounded (compoundPoissonGeneratorCLM ν)).generator = _
    rw [StronglyContinuousSemigroup.ofBounded_generator]
  simpa [compoundPoissonGeneratorCLM_apply] using
    congrArg (fun h : C₀(EuclideanSpace ℝ (Fin d), ℝ) ↦ h x)
      (LinearPMap.congr_fun hpmap f.2 trivial)

/-- Characterization of `compoundPoissonFellerSemigroup` matching `compoundPoissonGeneratorCLM`.
-/
theorem compoundPoissonFellerSemigroup_matchesGenerator {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    (compoundPoissonFellerSemigroup ν).MatchesGenerator ⊤
      ((compoundPoissonGeneratorCLM ν :
        C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)).comp
        (⊤ : Submodule ℝ C₀(EuclideanSpace ℝ (Fin d), ℝ)).subtype) := by
  rw [FellerSemigroup.matchesGenerator_iff, FellerSemigroup.toStronglyContinuousSemigroup_def,
    compoundPoissonFellerSemigroup]
  change (StronglyContinuousSemigroup.ofBounded (compoundPoissonGeneratorCLM ν)).generator = _
  rw [StronglyContinuousSemigroup.ofBounded_generator]; rfl

/-- Identification of the Riesz transition measure of `compoundPoissonFellerSemigroup ν` with
the shifted compound Poisson distribution `δₓ ∗ P_t^ν`. -/
@[simp, grind =]
theorem compoundPoissonFellerSemigroup_rieszMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (compoundPoissonFellerSemigroup ν).rieszMeasure t x =
      Measure.dirac x ∗ compoundPoissonSemigroup ν t := by
  refine ((compoundPoissonFellerSemigroup ν).eq_rieszMeasure_of_integral_eq t x
    (μ := Measure.dirac x ∗ compoundPoissonSemigroup ν t) fun φ ↦ ?_).symm
  rw [compoundPoissonFellerSemigroup_apply, Measure.dirac_conv]
  exact integral_map (measurable_const_add x).aemeasurable
    φ.continuous.stronglyMeasurable.aestronglyMeasurable

/-- Non-degenerate compound Poisson Feller witness on `EuclideanSpace ℝ (Fin 1)`: with unit Dirac
jump intensity `ν = δ₁`, `0 < ν Set.univ`, the semigroup is strictly nontrivial, its generator is
nonzero, and its Riesz transition measure at `t > 0` differs from `δ₀`. -/
theorem exists_compoundPoissonFellerSemigroup_nontrivial :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsFiniteMeasure ν),
      0 < ν Set.univ ∧
      (compoundPoissonFellerSemigroup ν).toStronglyContinuousSemigroup ≠
        StronglyContinuousSemigroup.id C₀(EuclideanSpace ℝ (Fin 1), ℝ) ∧
      (compoundPoissonFellerSemigroup ν).rieszMeasure 1 0 ≠ Measure.dirac 0 := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e : E := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  let ν : Measure E := Measure.dirac e
  have he_ne : e ≠ 0 := fun h ↦ by
    have := congrArg (fun x : E ↦ EuclideanSpace.equiv (Fin 1) ℝ x 0) h; simp [e] at this
  refine ⟨ν, inferInstance, by simp [ν], fun hid ↦ ?_, fun hdirac ↦ ?_⟩
  · let f : C₀(E, ℝ) :=
      { toFun := fun x ↦ max (1 - ‖x‖) 0
        continuous_toFun := (continuous_const.sub continuous_norm).max continuous_const
        zero_at_infty' := HasCompactSupport.is_zero_at_infty <|
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
            fun x hx ↦ by
              by_contra hnx; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnx
              exact hx (max_eq_right (by linarith)) }
    have hpmap : LinearPMap.mk (compoundPoissonFellerSemigroup ν).generatorDomain
        (compoundPoissonFellerSemigroup ν).generator = 0 := by
      rw [FellerSemigroup.linearPMap_generator, hid,
        StronglyContinuousSemigroup.id_generator_eq_zero]
    have hval := congrArg (fun h : C₀(E, ℝ) ↦ h 0)
      (LinearPMap.congr_fun hpmap (show f ∈ _ by simp) trivial)
    change (compoundPoissonFellerSemigroup ν).generator ⟨f, _⟩ 0 = (0 : C₀(E, ℝ)) 0 at hval
    rw [compoundPoissonFellerSemigroup_generator] at hval
    have hnorm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e]
      nlinarith [norm_nonneg e]
    have hint_eq : ∫ z, (f (0 + z) - f 0) ∂ν = -1 := by
      simp only [zero_add]; rw [integral_dirac' (fun z ↦ f z - f 0) e
        ((map_continuous f).sub continuous_const).stronglyMeasurable]; simp [f, hnorm]
    change _ = (0 : ℝ) at hval; linarith [hval]
  · have hmeas : (compoundPoissonFellerSemigroup ν).rieszMeasure 1 0 {e} =
        Measure.dirac (0 : E) {e} := by rw [hdirac]
    rw [compoundPoissonFellerSemigroup_rieszMeasure, Measure.dirac_conv,
      Measure.map_apply (measurable_const_add 0) (measurableSet_singleton e),
      show (0 + · : E → E) ⁻¹' {e} = {e} by ext x; simp,
      Measure.dirac_apply' _ (measurableSet_singleton e), Set.indicator_of_notMem he_ne.symm,
      compoundPoissonSemigroup_apply_eq_tsum, NNReal.coe_one] at hmeas
    have hcond1 : (ProbabilityTheory.cond ν Set.univ).convolutionPower 1 {e} = 1 := by
      simp [ν, ProbabilityTheory.cond, Measure.dirac_apply' _ (measurableSet_singleton e)]
    let term : ℕ → ℝ≥0∞ := fun n ↦
      ENNReal.ofReal (Real.exp (-(ν.real Set.univ * (1 : ℝ))) *
        (ν.real Set.univ * (1 : ℝ)) ^ n / (Nat.factorial n : ℝ)) *
        (ProbabilityTheory.cond ν Set.univ).convolutionPower n {e}
    have hpos1 : 0 < term 1 := by
      dsimp only [term]; rw [hcond1, mul_one, ENNReal.ofReal_pos]; simp [ν, Real.exp_pos]
    exact not_lt_of_ge ((le_tsum term 1).trans_eq (by dsimp only [term]; exact hmeas)) hpos1

end ProbabilityTheory

/-! ### 5. Non-compact witnesses and sharpness counterexamples on `C₀(ℝ, ℝ)` -/

namespace Semigroups

open MeasureTheory TauCeti.Semigroups

private def tentC0 : C₀(ℝ, ℝ) :=
  { toFun := fun x ↦ max (1 - |x|) 0
    continuous_toFun := (continuous_const.sub continuous_abs).max continuous_const
    zero_at_infty' := HasCompactSupport.is_zero_at_infty <|
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun x hx ↦ by
          by_contra hnx; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnx
          have h1 : 1 < |x| := by rcases hnx with h | h <;> linarith [neg_le_abs x, le_abs_self x]
          exact hx (max_eq_right (by linarith)) }

private theorem tentC0_apply (x : ℝ) : tentC0 x = max (1 - |x|) 0 := rfl

/-- Bounded right-shift operator `f ↦ (x ↦ f (x + 1))` on `C₀(ℝ, ℝ)`. -/
def unitShiftC0CLM : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  LinearMap.mkContinuous
    (ZeroAtInftyContinuousMap.compLinearMap (Homeomorph.addRight (1 : ℝ)).toCocompactMap) 1
    fun f ↦ by rw [one_mul]; exact (ZeroAtInftyContinuousMap.norm_comp_toCocompactMap f _).le

/-- Pointwise evaluation of `Semigroups.unitShiftC0CLM`. -/
@[simp, grind =]
theorem unitShiftC0CLM_apply (f : C₀(ℝ, ℝ)) (x : ℝ) : unitShiftC0CLM f x = f (x + 1) := by
  rw [unitShiftC0CLM]; rfl

/-- Norm bound `‖unitShiftC0CLM‖ ≤ 1`. -/
theorem norm_unitShiftC0CLM_le : ‖unitShiftC0CLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The compound-Poisson unit-jump Feller generator `A f x = f (x + 1) - f x` on `C₀(ℝ, ℝ)`. -/
def unitJumpC0Generator : C₀(ℝ, ℝ) →ₗ.[ℝ] C₀(ℝ, ℝ) :=
  ((unitShiftC0CLM - ContinuousLinearMap.id ℝ C₀(ℝ, ℝ) :
      C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) →ₗ[ℝ] C₀(ℝ, ℝ)).toPMap ⊤

/-- Definitional unfolding of `Semigroups.unitJumpC0Generator`. -/
theorem unitJumpC0Generator_def :
    unitJumpC0Generator =
      ((unitShiftC0CLM - ContinuousLinearMap.id ℝ C₀(ℝ, ℝ) :
          C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) →ₗ[ℝ] C₀(ℝ, ℝ)).toPMap ⊤ := by
  rw [unitJumpC0Generator]

/-- Domain of `Semigroups.unitJumpC0Generator`. -/
@[simp, grind =]
theorem unitJumpC0Generator_domain : unitJumpC0Generator.domain = ⊤ := by
  rw [unitJumpC0Generator]; rfl

/-- Pointwise evaluation of `Semigroups.unitJumpC0Generator`. -/
@[simp, grind =]
theorem unitJumpC0Generator_apply (f : unitJumpC0Generator.domain) (x : ℝ) :
    unitJumpC0Generator f x = (f : C₀(ℝ, ℝ)) (x + 1) - (f : C₀(ℝ, ℝ)) x := by
  change ((unitShiftC0CLM - ContinuousLinearMap.id ℝ C₀(ℝ, ℝ)) (f : C₀(ℝ, ℝ))) x = _
  simp [sub_apply]

/-- `Semigroups.unitJumpC0Generator` satisfies the `C₀` positive maximum principle on
`C₀(ℝ, ℝ)`. -/
theorem unitJumpC0Generator_satisfiesC0PositiveMaxPrinciple :
    SatisfiesC0PositiveMaxPrinciple unitJumpC0Generator :=
  satisfiesC0PositiveMaxPrinciple_iff.mpr fun f x₀ _ hmax ↦ by
    rw [unitJumpC0Generator_apply]; linarith [hmax (x₀ + 1)]

/-- `Semigroups.unitJumpC0Generator` is a `C₀`-Feller generator on non-compact `C₀(ℝ, ℝ)`. -/
theorem unitJumpC0Generator_isC0FellerGenerator :
    IsC0FellerGenerator unitJumpC0Generator := by
  refine
    unitJumpC0Generator_satisfiesC0PositiveMaxPrinciple.isC0FellerGenerator_of_dense_surjective
      (by simp) ⟨1, one_pos, fun g ↦ ?_⟩
  let T : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) := (2⁻¹ : ℝ) • unitShiftC0CLM
  have hTnorm : ‖T‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [norm_unitShiftC0CLM_le]
  let u := Units.oneSub T hTnorm
  let f : C₀(ℝ, ℝ) := (2⁻¹ : ℝ) • (u⁻¹ : (C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ))ˣ).1 g
  refine ⟨⟨f, trivial⟩, ?_⟩
  have hinv : (1 - T) (u⁻¹.1 g) = g := by
    simpa [u, mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun op : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) ↦ op g) (Units.mul_inv u)
  ext x
  have h1 := congrArg (fun h : C₀(ℝ, ℝ) ↦ h x) hinv
  change (1 - T) (u⁻¹.1 g) x = g x at h1
  simp only [sub_apply, one_apply_eq_self, T, smul_apply, smul_eq_mul, unitShiftC0CLM_apply] at h1
  change (1 : ℝ) * (2⁻¹ * u⁻¹.1 g x) - (2⁻¹ * u⁻¹.1 g (x + 1) - 2⁻¹ * u⁻¹.1 g x) = g x; linarith

/-- Non-vacuity witness on non-compact `C₀(ℝ, ℝ)`: the compound-Poisson jump operator generates a
positive contraction semigroup distinct from `StronglyContinuousSemigroup.id`. -/
theorem unitJumpC0Generator_exists_feller_semigroup :
    ∃ S : ContractionSemigroup C₀(ℝ, ℝ),
      IsC0PositiveSemigroup S.toStronglyContinuousSemigroup ∧
        S.toStronglyContinuousSemigroup.generator = unitJumpC0Generator ∧
        S.toStronglyContinuousSemigroup ≠ StronglyContinuousSemigroup.id C₀(ℝ, ℝ) := by
  obtain ⟨S, hpos, hgen⟩ := isC0FellerGenerator_iff.mp unitJumpC0Generator_isC0FellerGenerator
  refine ⟨S, hpos, hgen, fun hid ↦ ?_⟩
  have heq : unitJumpC0Generator = 0 :=
    hgen.symm.trans (by rw [hid, StronglyContinuousSemigroup.id_generator_eq_zero])
  have heval := congrArg (fun h : C₀(ℝ, ℝ) ↦ h 0)
    (LinearPMap.congr_fun heq (show tentC0 ∈ unitJumpC0Generator.domain by trivial) (by trivial))
  simp [unitJumpC0Generator_apply, tentC0_apply] at heval

/-- Strict killing contraction witness on non-compact `C₀(ℝ, ℝ)`: `-I` generates `S(t) = e^{-t} I`
with Riesz transition measure `e^{-t} δₓ` of total mass `e^{-t} < 1` for `t > 0`. -/
theorem killingC0Generator_feller_strict_contraction :
    ∃ (A : C₀(ℝ, ℝ) →ₗ.[ℝ] C₀(ℝ, ℝ)) (S : ContractionSemigroup C₀(ℝ, ℝ))
      (hpos : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup),
      IsC0FellerGenerator A ∧
        S.toStronglyContinuousSemigroup.generator = A ∧
        (∀ t : ℝ≥0, ∀ f : C₀(ℝ, ℝ), S t f = Real.exp (-(t : ℝ)) • f) ∧
        (∀ t : ℝ≥0, 0 < t → ∀ x : ℝ,
          semigroupRieszMeasure S hpos t x Set.univ = ENNReal.ofReal (Real.exp (-(t : ℝ))) ∧
          semigroupRieszMeasure S hpos t x Set.univ < 1) := by
  let B : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) := -ContinuousLinearMap.id ℝ C₀(ℝ, ℝ)
  let A : C₀(ℝ, ℝ) →ₗ.[ℝ] C₀(ℝ, ℝ) := (B : C₀(ℝ, ℝ) →ₗ[ℝ] C₀(ℝ, ℝ)).toPMap ⊤
  have hpmp : SatisfiesC0PositiveMaxPrinciple A :=
    satisfiesC0PositiveMaxPrinciple_iff.mpr fun f x₀ hfx₀ _ ↦ by
      change -((f : C₀(ℝ, ℝ)) x₀) ≤ 0; linarith
  have hF : IsC0FellerGenerator A :=
    hpmp.isC0FellerGenerator_of_dense_surjective (by simp [A])
      ⟨1, one_pos, fun g ↦ ⟨⟨(2⁻¹ : ℝ) • g, trivial⟩, by
        ext x; change (1 : ℝ) * (2⁻¹ * g x) - -(2⁻¹ * g x) = g x; ring⟩⟩
  obtain ⟨S, hpos, hgen⟩ := isC0FellerGenerator_iff.mp hF
  have hS_eq := StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq B hgen
  have hS_apply : ∀ (t : ℝ≥0) (f : C₀(ℝ, ℝ)), S t f = Real.exp (-(t : ℝ)) • f := fun t f ↦ by
    have h1 := congrArg (fun T : StronglyContinuousSemigroup C₀(ℝ, ℝ) ↦ T t f) hS_eq
    change S t f = StronglyContinuousSemigroup.ofBounded B t f at h1
    rw [h1, StronglyContinuousSemigroup.ofBounded_apply_apply]
    have heig : ((t : ℝ) • B) f = (-(t : ℝ)) • f := by ext x; simp [B]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, ← Real.exp_eq_exp_ℝ]
  refine ⟨A, S, hpos, hF, hgen, hS_apply, fun t ht x ↦ ?_⟩
  let ν : Measure ℝ := ENNReal.ofReal (Real.exp (-(t : ℝ))) • Measure.dirac x
  have : IsFiniteMeasure ν := ⟨by simp [ν, ENNReal.ofReal_lt_top]⟩
  have hμ_eq : ν = semigroupRieszMeasure S hpos t x := by
    refine eq_semigroupRieszMeasure_of_integral_eq S hpos t x (μ := ν) fun φ ↦ ?_
    have hS_phi : (S t (φ : C₀(ℝ, ℝ))) x = Real.exp (-(t : ℝ)) * φ x := by rw [hS_apply]; rfl
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hS_phi]
    congr 1; exact integral_dirac' _ x φ.continuous.stronglyMeasurable
  rw [← hμ_eq]
  have huniv : ν Set.univ = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by simp [ν]
  refine ⟨huniv, huniv.symm ▸ (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    (Real.exp_lt_one_iff.mpr (by linarith [NNReal.coe_pos.mpr ht])))⟩

/-- Sharpness witness on `C₀(ℝ, ℝ)`: the identity fails `SatisfiesC0PositiveMaxPrinciple`. -/
theorem id_c0_not_satisfiesC0PositiveMaxPrinciple :
    ¬ SatisfiesC0PositiveMaxPrinciple (LinearMap.id.toPMap (⊤ : Submodule ℝ C₀(ℝ, ℝ))) := by
  intro hpmp
  have h := (satisfiesC0PositiveMaxPrinciple_iff.mp hpmp) ⟨tentC0, trivial⟩ 0
    (by simp [tentC0_apply]) fun x ↦ by
      simp only [tentC0_apply, abs_zero, sub_zero, max_eq_left zero_le_one]
      exact max_le (sub_le_self 1 (abs_nonneg x)) zero_le_one
  change tentC0 0 ≤ 0 at h; simp [tentC0_apply] at h; norm_num at h

/-- Sharpness witness on `C₀(ℝ, ℝ)`: the identity operator is not a `C₀`-Feller generator. -/
theorem id_c0_not_isC0FellerGenerator :
    ¬ IsC0FellerGenerator (LinearMap.id.toPMap (⊤ : Submodule ℝ C₀(ℝ, ℝ))) :=
  fun hF ↦ id_c0_not_satisfiesC0PositiveMaxPrinciple hF.satisfiesC0PositiveMaxPrinciple

/-- Full hypothesis-sharpness witness on non-compact `C₀(ℝ, ℝ)`: the positive maximum principle
cannot be omitted from the `C₀`-Feller generation theorem. -/
theorem exists_dense_surjective_not_isC0FellerGenerator_real :
    ∃ A : C₀(ℝ, ℝ) →ₗ.[ℝ] C₀(ℝ, ℝ),
      Dense (A.domain : Set C₀(ℝ, ℝ)) ∧
        (∃ lam : ℝ, 0 < lam ∧
          Function.Surjective fun f : A.domain ↦ lam • (f : C₀(ℝ, ℝ)) - A f) ∧
        ¬ SatisfiesC0PositiveMaxPrinciple A ∧ ¬ IsC0FellerGenerator A := by
  refine ⟨LinearMap.id.toPMap ⊤, by simp, ⟨2, by norm_num, fun g ↦ ⟨⟨g, trivial⟩, ?_⟩⟩,
    id_c0_not_satisfiesC0PositiveMaxPrinciple, id_c0_not_isC0FellerGenerator⟩
  ext x; change (2 : ℝ) * g x - g x = g x; ring

/-- Negative witness for `IsC0PositiveSemigroup` on `C₀(ℝ, ℝ)`: `-unitShiftC0CLM`. -/
theorem negShift_c0_not_isC0PositiveSemigroup :
    ∃ S : StronglyContinuousSemigroup C₀(ℝ, ℝ), ¬ IsC0PositiveSemigroup S := by
  let B : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) := -unitShiftC0CLM
  refine ⟨StronglyContinuousSemigroup.ofBounded B, fun hpos ↦ ?_⟩
  have hfdom : tentC0 ∈ (StronglyContinuousSemigroup.ofBounded B).generator.domain := by
    rw [StronglyContinuousSemigroup.ofBounded_generator]; trivial
  have hge := hpos.generator_nonneg_of_eq_zero ⟨tentC0, hfdom⟩ (x₀ := -1)
    (fun _ ↦ le_max_right _ _) (by simp [tentC0_apply])
  have heval := congrArg (fun h : C₀(ℝ, ℝ) ↦ h (-1))
    (LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator B) hfdom (by simp))
  rw [heval] at hge; change -(tentC0 (-1 + 1)) ≥ 0 at hge
  simp [tentC0_apply] at hge; norm_num at hge

end Semigroups

end
