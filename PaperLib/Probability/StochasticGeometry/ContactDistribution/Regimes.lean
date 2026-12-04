/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import PaperLib.Probability.StochasticGeometry.PalmCalculus
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Clustered and Hard-Core Repulsive Point-Process Regimes for the Empty-Space $J$-Function

This module constructs two explicit stationary simple point processes on $\mathbb{R}$ witnessing
both strict non-Poisson regimes of the Van Lieshout–Baddeley empty-space $J$-function:

- A Bernoulli($1/2$)-modulated homogeneous Poisson process of base rate $2\alpha$ on $\mathbb{R}$,
  with intensity $\alpha \cdot \mathrm{vol}$, reduced Palm kernel equal to the unmodulated Poisson
  law of rate $2\alpha$, and strictly clustered $J$-function
  $J_x(r) = 2e^{-4\alpha r} / (1 + e^{-4\alpha r}) < 1$ for all $\alpha > 0$ and $r > 0$.
- The randomly shifted unit lattice $\sum_{k \in \mathbb{Z}} \delta_{k + u}$
  ($u \sim \mathrm{Unif}[0, 1)$), with unit Lebesgue intensity, deterministic punctured-lattice
  reduced Palm kernel, and strictly hard-core repulsive $J$-function $J_x(r) = (1 - 2r)^{-1} > 1$
  for all $r \in (0, 1/2)$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.clusteredBernoulliPoissonLaw`: sample-space law
  $\mathrm{Ber}(1/2) \otimes \Pi_{2\alpha \cdot \lambda}$ on `Bool × Measure ℝ`.
- `PaperLib.ProbabilityTheory.clusteredBernoulliPoissonProcess`: Bernoulli-modulated Poisson random
  measure `(b, μ) ↦ if b then μ else 0` on `ℝ`.
- `PaperLib.ProbabilityTheory.shiftedLatticeLaw`: uniform shift law on `Ico (0 : ℝ) 1`.
- `PaperLib.ProbabilityTheory.shiftedLatticeProcess`: shifted unit lattice
  `∑ k : ℤ, Measure.dirac ((k : ℝ) + u)` on `ℝ`.
- `PaperLib.ProbabilityTheory.reducedLatticeMeasure`: punctured lattice configuration
  `∑ m : {m : ℤ // m ≠ 0}, Measure.dirac (x + (m : ℤ))` centered at `x : ℝ`.
- `PaperLib.ProbabilityTheory.shiftedLatticeReducedPalmKernel`: deterministic Markov kernel
  `x ↦ Measure.dirac (reducedLatticeMeasure x)`.

## Main results

- `PaperLib.ProbabilityTheory.clusteredBernoulliPoissonLaw_eq_bernoulliMeasure_prod`,
  `PaperLib.ProbabilityTheory.ae_clusteredBernoulliPoissonProcess`,
  `PaperLib.ProbabilityTheory.bind_clusteredBernoulliPoissonProcess`,
  `PaperLib.ProbabilityTheory.isReducedPalmKernel_clusteredBernoulliPoissonProcess`,
  `PaperLib.ProbabilityTheory.toReal_voidProb_clusteredBernoulliPoissonProcess`,
  `PaperLib.ProbabilityTheory.emptySpaceJ_clusteredBernoulliPoissonProcess`,
  `PaperLib.ProbabilityTheory.emptySpaceJ_clusteredBernoulliPoissonProcess_lt_one`:
  intensity, reduced Palm kernel, void probability, and strict clustering ($J_x(r) < 1$) for the
  Bernoulli-modulated Poisson process on $\mathbb{R}$.
- `PaperLib.ProbabilityTheory.shiftedLatticeLaw_eq_uniformMeasure`,
  `PaperLib.ProbabilityTheory.isReducedPalmKernel_shiftedLatticeProcess`,
  `PaperLib.ProbabilityTheory.bind_shiftedLatticeProcess`,
  `PaperLib.ProbabilityTheory.voidProb_shiftedLatticeReducedPalmKernel`,
  `PaperLib.ProbabilityTheory.voidProb_shiftedLatticeProcess`,
  `PaperLib.ProbabilityTheory.emptySpaceJ_shiftedLatticeProcess`,
  `PaperLib.ProbabilityTheory.one_lt_emptySpaceJ_shiftedLatticeProcess`:
  reduced Palm kernel, unit Lebesgue intensity, void probabilities, and strict hard-core repulsion
  ($J_x(r) > 1$) for the randomly shifted unit lattice on $\mathbb{R}$.

## References

- M. N. M. van Lieshout and A. J. Baddeley, *A nonparametric measure of spatial interaction in
  point patterns*, Statistica Neerlandica **50** (1996), 344–361,
  doi:10.1111/j.1467-9574.1996.tb01501.x.
- D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, New York, 2008, doi:10.1007/978-0-387-49835-5.
- J. Illian, A. Penttinen, H. Stoyan, and D. Stoyan, *Statistical Analysis and Modelling of Spatial
  Point Patterns*, Wiley, 2008, doi:10.1002/9780470725160.
- S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, doi:10.1002/9781118658222.

## Tags

stochastic geometry, point process, empty-space J-function, Palm kernel, clustering,
hard-core repulsion
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma measurable_sum_setLIntegral_sub_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X]
    {E : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hDisj : Pairwise (Disjoint on E))
    (hEcov : ⋃ n, E n = univ) {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∃ Φ : Measure X → ℝ≥0∞, Measurable Φ ∧ Φ 0 = 0 ∧
      ∀ μ : Measure X, (∀ n, μ (E n) < ∞) →
        Φ μ = ∫⁻ x, g (x, μ - Measure.dirac x) ∂μ := by
  let Ψ : X × Measure X → Measure X := fun p ↦
    {q : X × Measure X | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p
  have hΨ : Measurable Ψ := Measure.measurable_indicator_forall_lt_top_sub_dirac hEm hEcov
  let g₁ : X × Measure X → ℝ≥0∞ := fun p ↦ g (p.1, Ψ p)
  have hg₁ : Measurable g₁ := hg.comp (measurable_fst.prodMk hΨ)
  refine ⟨fun μ ↦ ∑' n, {μ : Measure X | μ (E n) < ∞}.indicator
    (fun μ ↦ ∫⁻ x in E n, g₁ (x, μ) ∂μ) μ,
    Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral (hEm n) hg₁,
    by simp, fun μ hμ ↦ ?_⟩
  have hterm (n : ℕ) :
      {ν : Measure X | ν (E n) < ∞}.indicator (fun ν ↦ ∫⁻ x in E n, g₁ (x, ν) ∂ν) μ =
        ∫⁻ x in E n, g (x, μ - Measure.dirac x) ∂μ := by
    simp only [mem_ofPred_eq, hμ n, indicator_of_mem]
    exact setLIntegral_congr_fun (hEm n) fun x _ ↦ by simp [g₁, Ψ, hμ]
  simp_rw [hterm]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion hDisj hEm, hEcov, Measure.restrict_univ]

/-! ### Clustered Bernoulli-modulated Poisson process on `ℝ` (`J_x(r) < 1`) -/

section ClusteredRegime

/-- Sample-space law on `Bool × Measure ℝ` for the Bernoulli(`1/2`)-modulated homogeneous Poisson
process of base rate `2 * α` on `ℝ`. -/
def clusteredBernoulliPoissonLaw (α : ℝ≥0) : Measure (Bool × Measure ℝ) :=
  ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)).prod
    (((2 * α) • (volume : Measure ℝ)).poissonLaw)

/-- Defining equation for `PaperLib.ProbabilityTheory.clusteredBernoulliPoissonLaw`. -/
theorem clusteredBernoulliPoissonLaw_def (α : ℝ≥0) :
    clusteredBernoulliPoissonLaw α =
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)).prod
        (((2 * α) • (volume : Measure ℝ)).poissonLaw) := (rfl)

/-- Carrier bridge identifying the Bernoulli(`1/2`) factor of `clusteredBernoulliPoissonLaw α`
with `ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩`. -/
theorem clusteredBernoulliPoissonLaw_eq_bernoulliMeasure_prod (α : ℝ≥0) :
    clusteredBernoulliPoissonLaw α =
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).prod
        (((2 * α) • (volume : Measure ℝ)).poissonLaw) := by
  rw [clusteredBernoulliPoissonLaw_def]
  congr 1
  rw [bernoulliMeasure_def]
  have h1 : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : ℝ≥0)⁻¹ := by
    ext; simp
  have h2 :
      unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (2 : ℝ≥0)⁻¹ := by
    ext; simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num
  rw [h1, h2, ← smul_add]
  ext A
  simp [ENNReal.smul_def]

private lemma isProbabilityMeasure_bernoulliHalf :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) := by
  refine ⟨?_⟩
  rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ true),
    Measure.dirac_apply_of_mem (mem_univ false), smul_eq_mul]
  norm_num [ENNReal.inv_mul_cancel]

/-- `clusteredBernoulliPoissonLaw α` is a probability measure for every `α : ℝ≥0`. -/
instance instIsProbabilityMeasureClusteredBernoulliPoissonLaw (α : ℝ≥0) :
    IsProbabilityMeasure (clusteredBernoulliPoissonLaw α) := by
  rw [clusteredBernoulliPoissonLaw_def]
  let := isProbabilityMeasure_bernoulliHalf
  let :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      ((2 * α) • (volume : Measure ℝ))).isProbabilityMeasure
  infer_instance

/-- The Bernoulli-modulated random measure `(b, μ) ↦ if b then μ else 0` on `ℝ`. -/
def clusteredBernoulliPoissonProcess (ω : Bool × Measure ℝ) : Measure ℝ :=
  if ω.1 then ω.2 else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.clusteredBernoulliPoissonProcess`. -/
theorem clusteredBernoulliPoissonProcess_def (ω : Bool × Measure ℝ) :
    clusteredBernoulliPoissonProcess ω = if ω.1 then ω.2 else 0 := (rfl)

/-- On the active branch `true`, `clusteredBernoulliPoissonProcess` returns the underlying
measure `μ`. -/
@[simp, grind =]
theorem clusteredBernoulliPoissonProcess_true (μ : Measure ℝ) :
    clusteredBernoulliPoissonProcess (true, μ) = μ := (rfl)

/-- On the inactive branch `false`, `clusteredBernoulliPoissonProcess` returns the zero measure. -/
@[simp, grind =]
theorem clusteredBernoulliPoissonProcess_false (μ : Measure ℝ) :
    clusteredBernoulliPoissonProcess (false, μ) = 0 := (rfl)

/-- `clusteredBernoulliPoissonProcess` is Giry-measurable. -/
@[fun_prop]
theorem measurable_clusteredBernoulliPoissonProcess :
    Measurable clusteredBernoulliPoissonProcess :=
  Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
    measurable_snd measurable_const

private lemma lintegral_clusteredBernoulliPoissonLaw (α : ℝ≥0)
    {f : Bool × Measure ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂clusteredBernoulliPoissonLaw α =
      (2 : ℝ≥0∞)⁻¹ * ((∫⁻ μ, f (true, μ) ∂((2 * α) • (volume : Measure ℝ)).poissonLaw) +
        ∫⁻ μ, f (false, μ) ∂((2 * α) • (volume : Measure ℝ)).poissonLaw) := by
  let := isProbabilityMeasure_bernoulliHalf
  let :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      ((2 * α) • (volume : Measure ℝ))).isProbabilityMeasure
  rw [clusteredBernoulliPoissonLaw_def, MeasureTheory.lintegral_prod _ hf.aemeasurable,
    lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]

/-- Almost every realization of `clusteredBernoulliPoissonProcess` under
`clusteredBernoulliPoissonLaw α` is locally finite, integer-valued, and simple. -/
theorem ae_clusteredBernoulliPoissonProcess (α : ℝ≥0) :
    ∀ᵐ ω ∂clusteredBernoulliPoissonLaw α,
      IsLocallyFiniteMeasure (clusteredBernoulliPoissonProcess ω) ∧
        (clusteredBernoulliPoissonProcess ω).IsIntegerValued ∧
        ∀ x : ℝ, clusteredBernoulliPoissonProcess ω {x} ≤ 1 := by
  let P₀ := ((2 * α) • (volume : Measure ℝ)).poissonLaw
  have hp₀ : TauCeti.Probability.IsPoissonRandomMeasure P₀ id ((2 * α) • (volume : Measure ℝ)) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have : NullSingletonClass ((2 * α) • (volume : Measure ℝ)) := ⟨fun x ↦ by simp⟩
  let := isProbabilityMeasure_bernoulliHalf
  let := hp₀.isProbabilityMeasure
  have hae₀ : ∀ᵐ μ ∂P₀, IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x : ℝ, μ {x} ≤ 1 := by
    filter_upwards [hp₀.ae_isLocallyFiniteMeasure, hp₀.ae_isIntegerValued,
      hp₀.ae_apply_singleton_le_one] with μ hlf hint hsimp
    exact ⟨hlf, hint, hsimp⟩
  rw [clusteredBernoulliPoissonLaw_def]
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (2 : ℝ≥0∞)⁻¹ •
      (Measure.dirac true + Measure.dirac false)) (ν := P₀)).ae hae₀] with ⟨b, μ⟩ hμ
  cases b
  · rw [clusteredBernoulliPoissonProcess_false]
    exact ⟨inferInstance, Measure.isIntegerValued_zero, fun _ ↦ by simp⟩
  · simpa using hμ

/-- The intensity measure of `clusteredBernoulliPoissonProcess` under
`clusteredBernoulliPoissonLaw α` is `α • volume`. -/
theorem bind_clusteredBernoulliPoissonProcess (α : ℝ≥0) :
    (clusteredBernoulliPoissonLaw α).bind clusteredBernoulliPoissonProcess =
      α • (volume : Measure ℝ) := by
  have hp₀ : TauCeti.Probability.IsPoissonRandomMeasure
      (((2 * α) • (volume : Measure ℝ)).poissonLaw) id ((2 * α) • (volume : Measure ℝ)) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  ext A hA
  have hm : Measurable fun ω : Bool × Measure ℝ ↦ clusteredBernoulliPoissonProcess ω A :=
    (Measure.measurable_coe hA).comp measurable_clusteredBernoulliPoissonProcess
  rw [Measure.bind_apply hA measurable_clusteredBernoulliPoissonProcess.aemeasurable,
    lintegral_clusteredBernoulliPoissonLaw α hm]
  have htrue : ∫⁻ μ, clusteredBernoulliPoissonProcess (true, μ) A
      ∂((2 * α) • (volume : Measure ℝ)).poissonLaw = ((2 * α) • (volume : Measure ℝ)) A := by
    simpa [clusteredBernoulliPoissonProcess_true,
      Measure.bind_apply hA measurable_id.aemeasurable] using
        congrArg (fun ν : Measure ℝ ↦ ν A) hp₀.bind_eq
  rw [htrue]
  simp only [clusteredBernoulliPoissonProcess_false, FunLike.coe_zero, Pi.zero_apply,
    lintegral_zero, add_zero, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul,
    ENNReal.coe_ofNat]
  rw [mul_assoc (2 : ℝ≥0∞) (α : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The constant kernel `Kernel.const ℝ (((2 * α) • volume).poissonLaw)` is a reduced Palm kernel
of `clusteredBernoulliPoissonProcess` relative to `α • volume`. -/
theorem isReducedPalmKernel_clusteredBernoulliPoissonProcess (α : ℝ≥0) :
    IsReducedPalmKernel (clusteredBernoulliPoissonLaw α) clusteredBernoulliPoissonProcess
      (α • (volume : Measure ℝ))
      (Kernel.const ℝ (((2 * α) • (volume : Measure ℝ)).poissonLaw)) := by
  let Λ₂ : Measure ℝ := (2 * α) • (volume : Measure ℝ)
  let P₀ : Measure (Measure ℝ) := Λ₂.poissonLaw
  have hp₀ : TauCeti.Probability.IsPoissonRandomMeasure P₀ id Λ₂ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ₂
  let := isProbabilityMeasure_bernoulliHalf
  let := hp₀.isProbabilityMeasure
  rw [isReducedPalmKernel_iff]
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  -- Step 1: Represent the inner Dirac-erasure integral by a measurable functional `Φ`.
  let E : ℕ → Set ℝ := disjointed (spanningSets Λ₂)
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets Λ₂) n
  have hEcov : ⋃ n, E n = univ :=
    (iUnion_disjointed (f := spanningSets Λ₂)).trans (iUnion_spanningSets Λ₂)
  obtain ⟨Φ, hΦ, hΦ0, hΦ_eq⟩ :=
    measurable_sum_setLIntegral_sub_dirac hEm (disjoint_disjointed _) hEcov hg
  have hae₀ : ∀ᵐ μ ∂P₀, ∀ n, μ (E n) < ∞ :=
    ae_all_iff.mpr fun n ↦ hp₀.ae_lt_top (hEm n)
      ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top Λ₂ n))
  have hlhs_congr :
      (∫⁻ ω, ∫⁻ x, g (x, clusteredBernoulliPoissonProcess ω - Measure.dirac x)
          ∂clusteredBernoulliPoissonProcess ω ∂clusteredBernoulliPoissonLaw α) =
        ∫⁻ ω, (Φ ∘ clusteredBernoulliPoissonProcess) ω ∂clusteredBernoulliPoissonLaw α := by
    rw [clusteredBernoulliPoissonLaw_def]
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (2 : ℝ≥0∞)⁻¹ •
      (Measure.dirac true + Measure.dirac false)) (ν := P₀)).ae hae₀] with ⟨b, μ⟩ hμ
    cases b
    · simp [hΦ0]
    · exact (hΦ_eq μ hμ).symm
  -- Step 2: Integrate out the Bernoulli factor and apply Slivnyak–Mecke on the active branch.
  rw [hlhs_congr, lintegral_clusteredBernoulliPoissonLaw α
    (hΦ.comp measurable_clusteredBernoulliPoissonProcess)]
  have htrue_int : ∫⁻ μ, (Φ ∘ clusteredBernoulliPoissonProcess) (true, μ) ∂P₀ =
      ∫⁻ x, ∫⁻ ν, g (x, ν) ∂(Kernel.const ℝ P₀) x ∂Λ₂ := by
    calc ∫⁻ μ, Φ μ ∂P₀
        = ∫⁻ μ, ∫⁻ x, g (x, μ - Measure.dirac x) ∂μ ∂P₀ :=
          lintegral_congr_ae (hae₀.mono fun μ hμ ↦ hΦ_eq μ hμ)
      _ = ∫⁻ x, ∫⁻ ν, g (x, ν) ∂(Kernel.const ℝ (P₀.map id)) x ∂Λ₂ :=
          hp₀.isReducedPalmKernel_const_map.lintegral_eq hg
      _ = ∫⁻ x, ∫⁻ ν, g (x, ν) ∂(Kernel.const ℝ P₀) x ∂Λ₂ := by rw [Measure.map_id]
  simp only [Function.comp_apply, clusteredBernoulliPoissonProcess_false, hΦ0, lintegral_zero,
    add_zero]
  change (2 : ℝ≥0∞)⁻¹ * ∫⁻ μ, (Φ ∘ clusteredBernoulliPoissonProcess) (true, μ) ∂P₀ = _
  rw [htrue_int]
  dsimp [Λ₂]
  rw [lintegral_smul_measure, lintegral_smul_measure, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
    mul_assoc (2 : ℝ≥0∞) (α : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Every set `A : Set ℝ` has void probability at least `2⁻¹` under
`clusteredBernoulliPoissonLaw α` because the inactive Bernoulli branch has probability `1/2`. -/
theorem inv_two_le_voidProb_clusteredBernoulliPoissonProcess (α : ℝ≥0) (A : Set ℝ) :
    (2 : ℝ≥0∞)⁻¹ ≤
      (clusteredBernoulliPoissonLaw α).voidProb clusteredBernoulliPoissonProcess A := by
  let :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      ((2 * α) • (volume : Measure ℝ))).isProbabilityMeasure
  have hsub : ({false} : Set Bool) ×ˢ (univ : Set (Measure ℝ)) ⊆
      {ω | clusteredBernoulliPoissonProcess ω A = 0} := by
    rintro ⟨b, μ⟩ ⟨hb, _⟩
    obtain rfl : b = false := mem_singleton_iff.mp hb
    simp
  calc (2 : ℝ≥0∞)⁻¹
      = (clusteredBernoulliPoissonLaw α) (({false} : Set Bool) ×ˢ univ) := by
        rw [clusteredBernoulliPoissonLaw_def, Measure.prod_prod, smul_apply, add_apply,
          Measure.dirac_apply' _ (measurableSet_singleton false)]
        simp
    _ ≤ (clusteredBernoulliPoissonLaw α).voidProb clusteredBernoulliPoissonProcess A := by
        rw [Measure.voidProb_def]; exact measure_mono hsub

/-- Every set `A : Set ℝ` has nonzero void probability under `clusteredBernoulliPoissonLaw α`
because the inactive Bernoulli branch has probability `1/2`. -/
theorem voidProb_clusteredBernoulliPoissonProcess_ne_zero (α : ℝ≥0) (A : Set ℝ) :
    (clusteredBernoulliPoissonLaw α).voidProb clusteredBernoulliPoissonProcess A ≠ 0 :=
  ((ENNReal.inv_pos.mpr (by norm_num)).trans_le
    (inv_two_le_voidProb_clusteredBernoulliPoissonProcess α A)).ne'

private lemma poissonLaw_two_mul_voidProb_closedBall (α : ℝ≥0) (x r : ℝ) :
    (((2 * α) • (volume : Measure ℝ)).poissonLaw).voidProb id (Metric.closedBall x r) =
      (ENNReal.expNeg ((Real.toNNReal (4 * (α : ℝ) * r)) : ℝ≥0∞) : ℝ≥0∞) := by
  rw [(TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
    ((2 * α) • (volume : Measure ℝ))).voidProb_eq measurableSet_closedBall]
  have harg : (((2 * α) • (volume : Measure ℝ)) (Metric.closedBall x r)) =
      (Real.toNNReal (4 * (α : ℝ) * r) : ℝ≥0∞) := by
    rw [smul_apply, Real.closedBall_eq_Icc, Real.volume_Icc, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    push_cast; ring_nf; rfl
  rw [harg]

/-- Closed-ball void probability of `clusteredBernoulliPoissonProcess`: for `0 ≤ r`,
`V_{N_cl}(closedBall x r) = (1 + exp(-4 * α * r)) / 2`. -/
theorem toReal_voidProb_clusteredBernoulliPoissonProcess (α : ℝ≥0) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((clusteredBernoulliPoissonLaw α).voidProb clusteredBernoulliPoissonProcess
        (Metric.closedBall x r)).toReal =
      (1 + Real.exp (-4 * (α : ℝ) * r)) / 2 := by
  let P₀ : Measure (Measure ℝ) := ((2 * α) • (volume : Measure ℝ)).poissonLaw
  let :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      ((2 * α) • (volume : Measure ℝ))).isProbabilityMeasure
  let A : Set ℝ := Metric.closedBall x r
  have hm : MeasurableSet {ω : Bool × Measure ℝ | clusteredBernoulliPoissonProcess ω A = 0} :=
    (measurableSet_singleton 0).preimage
      ((Measure.measurable_coe measurableSet_closedBall).comp
        measurable_clusteredBernoulliPoissonProcess)
  have hm0 : MeasurableSet {μ : Measure ℝ | μ A = 0} :=
    (measurableSet_singleton 0).preimage (Measure.measurable_coe measurableSet_closedBall)
  have ht : (∫⁻ μ, {ω : Bool × Measure ℝ | clusteredBernoulliPoissonProcess ω A = 0}.indicator
      (1 : Bool × Measure ℝ → ℝ≥0∞) (true, μ) ∂P₀) = P₀.voidProb id A := by
    calc (∫⁻ μ, {ω : Bool × Measure ℝ | clusteredBernoulliPoissonProcess ω A = 0}.indicator
          (1 : Bool × Measure ℝ → ℝ≥0∞) (true, μ) ∂P₀)
        = ∫⁻ μ, ({μ : Measure ℝ | μ A = 0} : Set (Measure ℝ)).indicator 1 μ ∂P₀ :=
          lintegral_congr fun μ ↦ by by_cases hμ : μ A = 0 <;> simp [hμ]
      _ = P₀ {μ : Measure ℝ | μ A = 0} := lintegral_indicator_one hm0
      _ = P₀.voidProb id A := (Measure.voidProb_def P₀ id A).symm
  have hvoid_ennreal :
      (clusteredBernoulliPoissonLaw α).voidProb clusteredBernoulliPoissonProcess A =
        (2 : ℝ≥0∞)⁻¹ * (P₀.voidProb id A + 1) := by
    rw [Measure.voidProb_def, ← lintegral_indicator_one hm,
      lintegral_clusteredBernoulliPoissonLaw α (measurable_one.indicator hm), ht]
    simp
  rw [hvoid_ennreal, show P₀.voidProb id A = _ from poissonLaw_two_mul_voidProb_closedBall α x r,
    ENNReal.expNeg_coe, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * (α : ℝ) * r)]
  norm_num; ring

/-- Exact formula for the empty-space $J$-function of `clusteredBernoulliPoissonProcess` at any
`x : ℝ` and `0 ≤ r`. -/
theorem emptySpaceJ_clusteredBernoulliPoissonProcess (α : ℝ≥0) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (clusteredBernoulliPoissonLaw α).emptySpaceJ clusteredBernoulliPoissonProcess
        (Kernel.const ℝ (((2 * α) • (volume : Measure ℝ)).poissonLaw)) x r =
      2 * Real.exp (-4 * (α : ℝ) * r) / (1 + Real.exp (-4 * (α : ℝ) * r)) := by
  rw [Measure.emptySpaceJ_def, Kernel.const_apply,
    toReal_voidProb_clusteredBernoulliPoissonProcess α x hr,
    poissonLaw_two_mul_voidProb_closedBall α x r, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * (α : ℝ) * r)]
  have hden : 1 + Real.exp (-4 * (α : ℝ) * r) ≠ 0 := by positivity
  rw [show -(4 * (α : ℝ) * r) = -4 * (α : ℝ) * r by ring]
  field_simp [hden]

/-- **Strict clustering regime (`J_x(r) < 1`).** For every `α > 0`, `x : ℝ`, and `r > 0`, the
Bernoulli-modulated Poisson process satisfies `J_x(r) < 1`. -/
theorem emptySpaceJ_clusteredBernoulliPoissonProcess_lt_one {α : ℝ≥0} (hα : 0 < α)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (clusteredBernoulliPoissonLaw α).emptySpaceJ clusteredBernoulliPoissonProcess
        (Kernel.const ℝ (((2 * α) • (volume : Measure ℝ)).poissonLaw)) x r < 1 := by
  rw [emptySpaceJ_clusteredBernoulliPoissonProcess α x hr.le]
  have hαr : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hexp_lt : Real.exp (-4 * (α : ℝ) * r) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact (div_lt_one (by positivity)).mpr (by linarith)

end ClusteredRegime

/-! ### Hard-core repulsive randomly shifted lattice on `ℝ` (`J_x(r) > 1`) -/

section RepulsiveLatticeRegime

/-- Uniform probability measure on `Ico (0 : ℝ) 1` driving the randomly shifted unit lattice. -/
def shiftedLatticeLaw : Measure ℝ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)

/-- Defining equation for `PaperLib.ProbabilityTheory.shiftedLatticeLaw`. -/
theorem shiftedLatticeLaw_def :
    shiftedLatticeLaw = (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := (rfl)

/-- Carrier bridge identifying `shiftedLatticeLaw` with the canonical uniform probability measure
`TauCeti.Probability.uniformMeasure 0 1` on the unit interval. -/
theorem shiftedLatticeLaw_eq_uniformMeasure :
    shiftedLatticeLaw = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [shiftedLatticeLaw_def, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

/-- `shiftedLatticeLaw` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureShiftedLatticeLaw : IsProbabilityMeasure shiftedLatticeLaw := by
  refine ⟨?_⟩; rw [shiftedLatticeLaw_def, Measure.restrict_apply_univ, Real.volume_Ico]; norm_num

/-- The shifted unit lattice `∑_{k ∈ ℤ} δ_{k + u}` on `ℝ`. -/
def shiftedLatticeProcess (u : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℤ ↦ Measure.dirac ((k : ℝ) + u)

/-- Defining equation for `PaperLib.ProbabilityTheory.shiftedLatticeProcess`. -/
theorem shiftedLatticeProcess_def (u : ℝ) :
    shiftedLatticeProcess u = Measure.sum fun k : ℤ ↦ Measure.dirac ((k : ℝ) + u) := (rfl)

/-- `shiftedLatticeProcess` is Giry-measurable. -/
@[fun_prop]
theorem measurable_shiftedLatticeProcess : Measurable shiftedLatticeProcess := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun u : ℝ ↦ shiftedLatticeProcess u A) =
      fun u ↦ ∑' k : ℤ, Measure.dirac ((k : ℝ) + u) A := funext fun u ↦ Measure.sum_apply _ hA
  rw [heq]
  exact Measurable.tsum fun _ ↦
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (by fun_prop))

/-- Every realization of `shiftedLatticeProcess` is integer-valued. -/
theorem isIntegerValued_shiftedLatticeProcess (u : ℝ) :
    (shiftedLatticeProcess u).IsIntegerValued :=
  Measure.IsIntegerValued.sum fun _ ↦ Measure.isIntegerValued_dirac _

/-- Every realization of `shiftedLatticeProcess` is simple (`∀ x, N_lat u {x} ≤ 1`). -/
theorem apply_singleton_shiftedLatticeProcess_le_one (u x : ℝ) :
    shiftedLatticeProcess u {x} ≤ 1 := by
  rw [shiftedLatticeProcess_def, Measure.sum_apply _ (measurableSet_singleton x)]
  by_cases hex : ∃ k : ℤ, (k : ℝ) + u = x
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [tsum_eq_single k₀]
    · simp [hk₀]
    · intro k hk
      simp [show (k : ℝ) + u ≠ x from fun hkx ↦
        hk (Int.cast_injective (add_right_cancel (hkx.trans hk₀.symm)))]
  · push Not at hex; simp [hex]

/-- Every realization of `shiftedLatticeProcess` is a locally finite measure on `ℝ`. -/
theorem isLocallyFiniteMeasure_shiftedLatticeProcess (u : ℝ) :
    IsLocallyFiniteMeasure (shiftedLatticeProcess u) := by
  refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [shiftedLatticeProcess_def, Measure.sum_apply _ measurableSet_Ioo]
  let S : Finset ℤ := Finset.Icc ⌊x - u - 1⌋ ⌈x - u + 1⌉
  have hout (k : ℤ) (hk : k ∉ S) : Measure.dirac ((k : ℝ) + u) (Ioo (x - 1) (x + 1)) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioo]
    refine indicator_of_notMem (fun hmem ↦ hk (Finset.mem_Icc.mpr ?_)) _
    obtain ⟨h1, h2⟩ := mem_Ioo.mp hmem
    exact ⟨(Int.cast_lt.mp ((Int.floor_le (x - u - 1)).trans_lt (by linarith))).le,
      (Int.cast_lt.mp ((by linarith : (k : ℝ) < x - u + 1).trans_le
        (Int.le_ceil (x - u + 1)))).le⟩
  rw [tsum_eq_sum hout]
  exact (Finset.sum_le_sum fun _ _ ↦ (prob_le_one : Measure.dirac _ _ ≤ 1)).trans_lt (by simp)

/-- The punctured lattice configuration `∑_{m ∈ ℤ \ {0}} δ_{x + m}` centered at `x : ℝ`. -/
def reducedLatticeMeasure (x : ℝ) : Measure ℝ :=
  Measure.sum fun m : {m : ℤ // m ≠ 0} ↦ Measure.dirac (x + (m : ℤ))

/-- Defining equation for `PaperLib.ProbabilityTheory.reducedLatticeMeasure`. -/
theorem reducedLatticeMeasure_def (x : ℝ) :
    reducedLatticeMeasure x =
      Measure.sum fun m : {m : ℤ // m ≠ 0} ↦ Measure.dirac (x + (m : ℤ)) := (rfl)

/-- `reducedLatticeMeasure` is Giry-measurable. -/
@[fun_prop]
theorem measurable_reducedLatticeMeasure : Measurable reducedLatticeMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun x : ℝ ↦ reducedLatticeMeasure x A) =
      fun x ↦ ∑' m : {m : ℤ // m ≠ 0}, Measure.dirac (x + (m.1 : ℝ)) A :=
    funext fun x ↦ Measure.sum_apply _ hA
  rw [heq]
  exact Measurable.tsum fun _ ↦
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (by fun_prop))

/-- The deterministic reduced Palm kernel `x ↦ δ_{reducedLatticeMeasure x}` of the shifted unit
lattice on `ℝ`. -/
def shiftedLatticeReducedPalmKernel : Kernel ℝ (Measure ℝ) :=
  Kernel.deterministic reducedLatticeMeasure measurable_reducedLatticeMeasure

/-- Defining equation for `PaperLib.ProbabilityTheory.shiftedLatticeReducedPalmKernel`. -/
theorem shiftedLatticeReducedPalmKernel_def :
    shiftedLatticeReducedPalmKernel =
      Kernel.deterministic reducedLatticeMeasure measurable_reducedLatticeMeasure := (rfl)

/-- `shiftedLatticeReducedPalmKernel` is a Markov kernel. -/
instance instIsMarkovKernelShiftedLatticeReducedPalmKernel :
    IsMarkovKernel shiftedLatticeReducedPalmKernel := by
  rw [shiftedLatticeReducedPalmKernel_def]; infer_instance

/-- Fiber evaluation of `shiftedLatticeReducedPalmKernel` as the Dirac mass at
`reducedLatticeMeasure x`. -/
@[simp, grind =]
theorem shiftedLatticeReducedPalmKernel_apply (x : ℝ) :
    shiftedLatticeReducedPalmKernel x = Measure.dirac (reducedLatticeMeasure x) := by
  rw [shiftedLatticeReducedPalmKernel_def, Kernel.deterministic_apply]

/-- Removing the atom at `(k : ℝ) + u` from `shiftedLatticeProcess u` leaves
`reducedLatticeMeasure ((k : ℝ) + u)`. -/
theorem shiftedLatticeProcess_sub_dirac (u : ℝ) (k : ℤ) :
    shiftedLatticeProcess u - Measure.dirac ((k : ℝ) + u) =
      reducedLatticeMeasure ((k : ℝ) + u) := by
  suffices hdecomp : shiftedLatticeProcess u =
      reducedLatticeMeasure ((k : ℝ) + u) + Measure.dirac ((k : ℝ) + u) by
    rw [hdecomp, Measure.add_dirac_sub_dirac]
  ext A hA
  rw [shiftedLatticeProcess_def, add_apply, reducedLatticeMeasure_def,
    Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← (Equiv.addLeft k).tsum_eq]
  have hshift (m : ℤ) : Measure.dirac (((Equiv.addLeft k m : ℤ) : ℝ) + u) A =
      Measure.dirac ((k : ℝ) + u + (m : ℝ)) A := by congr 2; simp [Int.cast_add, add_right_comm]
  simp_rw [hshift]
  rw [tsum_eq_add_tsum_ite (0 : ℤ), Int.cast_zero, add_zero, add_comm]
  congr 1; symm
  refine (tsum_subtype ({m : ℤ | m ≠ 0})
    (fun m : ℤ ↦ Measure.dirac ((k : ℝ) + u + (m : ℝ)) A)).trans (tsum_congr fun m ↦ ?_)
  by_cases hm : m = 0 <;> simp [hm]

/-- `shiftedLatticeReducedPalmKernel` is a reduced Palm kernel of `shiftedLatticeProcess` under
`shiftedLatticeLaw` relative to Lebesgue `volume` on `ℝ`. -/
theorem isReducedPalmKernel_shiftedLatticeProcess :
    IsReducedPalmKernel shiftedLatticeLaw shiftedLatticeProcess volume
      shiftedLatticeReducedPalmKernel := by
  rw [isReducedPalmKernel_iff]
  refine ⟨inferInstance, fun g hg ↦ ?_⟩
  -- Step 1: Evaluate the inner Dirac-erasure integral pointwise on the shifted lattice.
  let E : ℕ → Set ℝ := fun n ↦ Metric.closedBall 0 n
  let Ψ : ℝ × Measure ℝ → Measure ℝ := fun p ↦
    {q : ℝ × Measure ℝ | ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2 - Measure.dirac q.1) p
  have hΨ : Measurable Ψ := Measure.measurable_indicator_forall_lt_top_sub_dirac
    (fun _ ↦ measurableSet_closedBall) (Metric.iUnion_closedBall_nat 0)
  have hfin_lat (u : ℝ) (n : ℕ) : shiftedLatticeProcess u (E n) < ∞ := by
    let := isLocallyFiniteMeasure_shiftedLatticeProcess u
    exact (isCompact_closedBall (0 : ℝ) n).measure_lt_top
  have hpt_u (u : ℝ) :
      (∫⁻ x, g (x, shiftedLatticeProcess u - Measure.dirac x) ∂shiftedLatticeProcess u) =
        ∑' k : ℤ, g ((k : ℝ) + u, reducedLatticeMeasure ((k : ℝ) + u)) := by
    have heq_x (x : ℝ) : g (x, shiftedLatticeProcess u - Measure.dirac x) =
        g (x, Ψ (x, shiftedLatticeProcess u)) := by simp [Ψ, hfin_lat u]
    simp_rw [heq_x]
    let f_u : ℝ → ℝ≥0∞ := fun x ↦ g (x, Ψ (x, shiftedLatticeProcess u))
    have hf_u : Measurable f_u :=
      hg.comp (measurable_id.prodMk (hΨ.comp (measurable_id.prodMk measurable_const)))
    calc (∫⁻ x, g (x, Ψ (x, shiftedLatticeProcess u)) ∂shiftedLatticeProcess u)
        = ∫⁻ x, f_u x ∂Measure.sum (fun k : ℤ ↦ Measure.dirac ((k : ℝ) + u)) := rfl
      _ = ∑' k : ℤ, ∫⁻ x, f_u x ∂Measure.dirac ((k : ℝ) + u) := lintegral_sum_measure _ _
      _ = ∑' k : ℤ, g ((k : ℝ) + u, reducedLatticeMeasure ((k : ℝ) + u)) :=
          tsum_congr fun k ↦ by
            rw [lintegral_dirac' _ hf_u]; dsimp [f_u]; rw [← heq_x, shiftedLatticeProcess_sub_dirac]
  -- Step 2: Reassemble the shifted `[0, 1)` integrals over the tiling `⋃ k : ℤ, [k, k + 1) = ℝ`.
  simp_rw [hpt_u]
  let h : ℝ → ℝ≥0∞ := fun x ↦ g (x, reducedLatticeMeasure x)
  have hh : Measurable h := hg.comp (measurable_id.prodMk measurable_reducedLatticeMeasure)
  change ∫⁻ u, ∑' k : ℤ, h ((k : ℝ) + u) ∂shiftedLatticeLaw = _
  rw [lintegral_tsum (fun _ ↦ by fun_prop), shiftedLatticeLaw_def]
  have hpiece (k : ℤ) : (∫⁻ u in Ico (0 : ℝ) 1, h ((k : ℝ) + u) ∂volume) =
      ∫⁻ x in Ico (k : ℝ) ((k : ℝ) + 1), h x ∂volume := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    have hind (u : ℝ) : (Ico (0 : ℝ) 1).indicator (fun u ↦ h ((k : ℝ) + u)) u =
        (Ico (k : ℝ) ((k : ℝ) + 1)).indicator h ((k : ℝ) + u) := by
      by_cases hu : u ∈ Ico (0 : ℝ) 1
      · simp [hu, show (k : ℝ) + u ∈ Ico (k : ℝ) ((k : ℝ) + 1) from
          ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      · simp [hu, show (k : ℝ) + u ∉ Ico (k : ℝ) ((k : ℝ) + 1) from fun hm ↦
          hu ⟨by linarith [hm.1], by linarith [hm.2]⟩]
    simp_rw [hind]
    exact lintegral_add_left_eq_self (fun x ↦ (Ico (k : ℝ) ((k : ℝ) + 1)).indicator h x) (k : ℝ)
  simp_rw [hpiece]
  have hdisj : Pairwise fun i j : ℤ ↦ Disjoint (Ico (i : ℝ) ((i : ℝ) + 1))
      (Ico (j : ℝ) ((j : ℝ) + 1)) := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
    rcases hij.lt_or_gt with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hxi.2, hxj.1]
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hxj.2, hxi.1]
  have hcov : (⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ) + 1)) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, hcov, Measure.restrict_univ]
  exact lintegral_congr fun x ↦ by
    rw [shiftedLatticeReducedPalmKernel_apply,
      lintegral_dirac' _ (by fun_prop : Measurable fun ν ↦ g (x, ν))]

/-- Stationarity / unit Lebesgue intensity of the randomly shifted unit lattice on `ℝ`. -/
theorem bind_shiftedLatticeProcess : shiftedLatticeLaw.bind shiftedLatticeProcess = volume := by
  ext A hA
  rw [Measure.bind_apply hA measurable_shiftedLatticeProcess.aemeasurable]
  exact isReducedPalmKernel_shiftedLatticeProcess.lintegral_apply_eq hA

/-- For every `x : ℝ` and `r < 1`, the reduced Palm configuration of the shifted unit lattice has
no points in `Metric.closedBall x r`, so its reduced Palm void probability equals `1`. -/
theorem voidProb_shiftedLatticeReducedPalmKernel (x : ℝ) {r : ℝ} (hr : r < 1) :
    (shiftedLatticeReducedPalmKernel x).voidProb id (Metric.closedBall x r) = 1 := by
  have hz : reducedLatticeMeasure x (Metric.closedBall x r) = 0 := by
    rw [reducedLatticeMeasure_def, Measure.sum_apply _ measurableSet_closedBall]
    have h0 (m : {m : ℤ // m ≠ 0}) :
        Measure.dirac (x + (m.1 : ℝ)) (Metric.closedBall x r) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_closedBall]
      refine indicator_of_notMem (fun hmem ↦ ?_) _
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs] at hmem
      have hm1 : (1 : ℝ) ≤ |(m.1 : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m.2
      linarith
    simp [h0]
  have hm : MeasurableSet {ω : Measure ℝ | id ω (Metric.closedBall x r) = 0} :=
    (measurableSet_singleton 0).preimage (Measure.measurable_coe measurableSet_closedBall)
  rw [shiftedLatticeReducedPalmKernel_apply, Measure.voidProb_def, Measure.dirac_apply' _ hm]
  simp [hz]

/-- For `0 ≤ r` and `r < 1 / 2`, the unconditional closed-ball void probability of the shifted unit
lattice equals `ENNReal.ofReal (1 - 2 * r)`. -/
theorem voidProb_shiftedLatticeProcess (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    shiftedLatticeLaw.voidProb shiftedLatticeProcess (Metric.closedBall x r) =
      ENNReal.ofReal (1 - 2 * r) := by
  -- Step 1: Rewrite the void probability as `1 - volume (hitting set ∩ [0, 1))`.
  let a : ℝ := x - r
  let b : ℝ := x + r
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = 2 * r := by dsimp [a, b]; ring
  have hm_void : MeasurableSet {u : ℝ | shiftedLatticeProcess u (Metric.closedBall x r) = 0} :=
    (measurableSet_singleton 0).preimage
      ((Measure.measurable_coe measurableSet_closedBall).comp measurable_shiftedLatticeProcess)
  have hcompl : shiftedLatticeLaw.voidProb shiftedLatticeProcess (Metric.closedBall x r) =
      1 - (volume : Measure ℝ) ({u : ℝ | shiftedLatticeProcess u (Icc a b) ≠ 0} ∩ Ico 0 1) := by
    have hc : {u : ℝ | shiftedLatticeProcess u (Metric.closedBall x r) = 0}ᶜ =
        {u : ℝ | shiftedLatticeProcess u (Icc a b) ≠ 0} := by
      ext; simp [Real.closedBall_eq_Icc, a, b]
    have hvoid : shiftedLatticeLaw {u : ℝ | shiftedLatticeProcess u (Metric.closedBall x r) = 0} =
        1 - shiftedLatticeLaw {u : ℝ | shiftedLatticeProcess u (Metric.closedBall x r) = 0}ᶜ := by
      rw [prob_compl_eq_one_sub hm_void]
      exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    rw [Measure.voidProb_def, hvoid, shiftedLatticeLaw_def,
      Measure.restrict_apply hm_void.compl, hc]
  -- Step 2: Characterize hitting shifts `u ∈ [0, 1)` and compute their Lebesgue measure by cases
  -- on `⌊a⌋` vs `⌊b⌋`.
  have hhit_iff (u : ℝ) :
      shiftedLatticeProcess u (Icc a b) ≠ 0 ↔ ∃ k : ℤ, (k : ℝ) + u ∈ Icc a b := by
    rw [shiftedLatticeProcess_def, Measure.sum_apply _ measurableSet_Icc, Ne, tsum_eq_zero_iff,
      not_forall]
    exact exists_congr fun k ↦ by
      by_cases hk : (k : ℝ) + u ∈ Icc a b <;> simp [hk, Measure.dirac_apply' _ measurableSet_Icc]
  set m : ℤ := ⌊a⌋
  set n : ℤ := ⌊b⌋
  have hmn_le : m ≤ n := Int.floor_mono hab
  have hn_lt : n < m + 2 := Int.cast_lt (R := ℝ).mp (by
    push_cast; linarith [Int.lt_floor_add_one a, Int.floor_le b])
  have hvol_hit :
      (volume : Measure ℝ) ({u : ℝ | shiftedLatticeProcess u (Icc a b) ≠ 0} ∩ Ico 0 1) =
        ENNReal.ofReal (2 * r) := by
    have ha_ge : (m : ℝ) ≤ a := Int.floor_le a
    rcases (by omega : n = m ∨ n = m + 1) with hnm | hnm
    · have hb_lt : b < (m : ℝ) + 1 := hnm ▸ Int.lt_floor_add_one b
      have hset : {u : ℝ | shiftedLatticeProcess u (Icc a b) ≠ 0} ∩ Ico 0 1 =
          Icc (a - m) (b - m) := by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, hhit_iff, mem_Ico, mem_Icc]
        refine ⟨?_, fun ⟨hu1, hu2⟩ ↦
          ⟨⟨m, by linarith [hu1], by linarith [hu2]⟩,
            by linarith [ha_ge, hu1], by linarith [hb_lt, hu2]⟩⟩
        rintro ⟨⟨k, hka, hkb⟩, hu0, hu1⟩
        have hk_lt : k < m + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hb_lt])
        have hm_lt : m < k + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [ha_ge])
        obtain rfl : k = m := by omega
        exact ⟨by linarith, by linarith⟩
      rw [hset, Real.volume_Icc]; congr 1; linarith [hba]
    · have ha_lt : a < (m : ℝ) + 1 := Int.lt_floor_add_one a
      have hb_ge : (m : ℝ) + 1 ≤ b := by
        have hnb : (n : ℝ) ≤ b := Int.floor_le b
        rwa [hnm, Int.cast_add, Int.cast_one] at hnb
      have hb_lt : b < (m : ℝ) + 2 := by
        have hbn : b < (n : ℝ) + 1 := Int.lt_floor_add_one b
        rw [hnm, Int.cast_add, Int.cast_one] at hbn; linarith
      have hset : {u : ℝ | shiftedLatticeProcess u (Icc a b) ≠ 0} ∩ Ico 0 1 =
          Icc 0 (b - ((m : ℝ) + 1)) ∪ Ico (a - m) 1 := by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, hhit_iff, mem_Ico, mem_union, mem_Icc]
        constructor
        · rintro ⟨⟨k, hka, hkb⟩, hu0, hu1⟩
          have hk_lt : k < m + 2 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [hb_lt])
          have hm_lt : m < k + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [ha_ge])
          rcases (by omega : k = m ∨ k = m + 1) with rfl | rfl
          · exact Or.inr ⟨by linarith, hu1⟩
          · push_cast at hkb; exact Or.inl ⟨hu0, by linarith⟩
        · rintro (⟨hu0, hub⟩ | ⟨hua, hu1⟩)
          · refine ⟨⟨m + 1, ?_, ?_⟩, hu0, by linarith [hb_lt, hub]⟩ <;> push_cast <;> linarith
          · exact ⟨⟨m, by linarith, by linarith⟩, by linarith [ha_ge, hua], hu1⟩
      have hdisj : Disjoint (Icc (0 : ℝ) (b - ((m : ℝ) + 1))) (Ico (a - m) 1) :=
        Set.disjoint_left.mpr fun _ hu1 hu2 ↦ by linarith [hu1.2, hu2.1, hba]
      rw [hset, measure_union hdisj measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; linarith [hba]
  rw [hcompl, hvol_hit, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]

/-- For `0 ≤ r` and `r < 1 / 2`, the closed-ball void probability of `shiftedLatticeProcess` is
strictly positive (`≠ 0`). -/
theorem voidProb_shiftedLatticeProcess_ne_zero (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    shiftedLatticeLaw.voidProb shiftedLatticeProcess (Metric.closedBall x r) ≠ 0 := by
  rw [voidProb_shiftedLatticeProcess x hr0 hr]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- Exact formula for the empty-space $J$-function of the shifted unit lattice for `0 ≤ r < 1 / 2`:
`J_x(r) = 1 / (1 - 2 * r)`. -/
theorem emptySpaceJ_shiftedLatticeProcess (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    shiftedLatticeLaw.emptySpaceJ shiftedLatticeProcess shiftedLatticeReducedPalmKernel x r =
      1 / (1 - 2 * r) := by
  rw [Measure.emptySpaceJ_def, voidProb_shiftedLatticeReducedPalmKernel x (by linarith),
    voidProb_shiftedLatticeProcess x hr0 hr, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by linarith)]

/-- **Strict hard-core repulsion (`J_x(r) > 1`).** For every `x : ℝ` and `r ∈ Ioo (0 : ℝ) (1 / 2)`,
the randomly shifted unit lattice satisfies `1 < J_x(r)`. -/
theorem one_lt_emptySpaceJ_shiftedLatticeProcess (x : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    1 < shiftedLatticeLaw.emptySpaceJ shiftedLatticeProcess
      shiftedLatticeReducedPalmKernel x r := by
  rw [emptySpaceJ_shiftedLatticeProcess x hr.1.le hr.2]
  exact (one_lt_div (by linarith [hr.2])).mpr (by linarith [hr.1])

end RepulsiveLatticeRegime

end PaperLib.ProbabilityTheory
