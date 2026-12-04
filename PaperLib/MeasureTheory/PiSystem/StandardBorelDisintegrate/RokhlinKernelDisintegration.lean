/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.Real.Cardinality
import PaperLib.MeasureTheory.PiSystem.MonotoneClass.DynkinMonotoneClass
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Countable `π`-Systems, Rokhlin Disintegration, and Blackwell's Borel Isomorphism

This module develops four interconnected results of Borel probability theory and descriptive measure
theory under standard Lean axioms:

1. **Countable `π`-system kernel uniqueness**: On a countably generated measurable space, two finite
   or Markov kernels agree almost everywhere as soon as they agree on every set of a countable
   generating `π`-system (or have identical set-integrals on generating `π`-systems). This yields a
   `π`-system characterization and almost-everywhere uniqueness theorem for the conditional
   expectation kernel `ProbabilityTheory.condExpKernel`.
2. **Rokhlin regular conditional probability disintegration**: On a standard Borel space `X` with a
   measurable factor map `π : X → Y` into a countably separated measurable space `Y`, every Borel
   probability measure `μ` admits a measurable disintegration `p : Y → ProbabilityMeasure X` with
   `μ.map (fun x ↦ (π x, x)) = (μ.map π) ⊗ₘ κ`, proper fiber concentration
   `(p y : Measure X) (π ⁻¹' {y}) = 1` for `(μ.map π)`-a.e. `y`, agreement with
   `condExpKernel μ (MeasurableSpace.comap π _)`, and a.e.-uniqueness among all measurable
   `ProbabilityMeasure`-valued disintegrating maps.
3. **Blackwell's theorem and Kuratowski–Blackwell Borel isomorphism**: A Borel subset of a standard
   Borel space is measurable with respect to a countably generated sub-`σ`-algebra `m₀` if and only
   if it is saturated with respect to the atoms of `m₀`. Consequently, every countably separated
   sub-`σ`-algebra of a standard Borel space equals the full Borel `σ`-algebra, every uncountable
   standard Borel space is Borel-isomorphic to `cantorSet` (in addition to `ℕ → Bool` and `ℝ` from
   Mathlib), and regular conditional probability kernels transport naturally along Borel
   isomorphisms.
4. **Non-degenerate positive and negative examples**: Concrete examples on `ℝ × ℝ` verifying
   non-constant regular conditional probability disintegration and showing that a kernel failing the
   rectangular `π`-system identity is not a.e. equal to `condExpKernel`.

## Main definitions

- `PaperLib.MeasureTheory.regularCondProbKernel`: canonical regular conditional probability kernel
  along a measurable map `π : X → Y`.
- `PaperLib.MeasureTheory.regularCondProbMap`: regular conditional probability kernel viewed as a
  measurable map `Y → ProbabilityMeasure X`.
- `PaperLib.MeasureTheory.standardBorelIsoCantorSet`: Borel isomorphism from an uncountable
  standard Borel space to the middle-thirds Cantor set `cantorSet`.

## Main results

- `PaperLib.MeasureTheory.kernel_ae_eq_of_piSystem`,
  `PaperLib.MeasureTheory.markovKernel_ae_eq_of_piSystem`,
  `PaperLib.MeasureTheory.kernel_ae_eq_of_setLIntegral_piSystem`,
  `PaperLib.MeasureTheory.markovKernel_ae_eq_of_setLIntegral_piSystem`,
  `PaperLib.MeasureTheory.countablePiSystem_determines_condExpKernel`,
  `PaperLib.MeasureTheory.countablePiSystem_condExpKernel_ae_eq_iff`
- `PaperLib.MeasureTheory.regularCondProbKernel_fiber_ae_eq_one`,
  `PaperLib.MeasureTheory.regularCondProbKernel_ae_eq_condExpKernel`,
  `PaperLib.MeasureTheory.regularCondProbKernel_map_measurableEquiv`,
  `PaperLib.MeasureTheory.standardBorel_regularCondProb_disintegration`
- `PaperLib.MeasureTheory.blackwell_measurableSet_iff_saturated`,
  `PaperLib.MeasureTheory.blackwell_subSigmaAlgebra_eq_of_separatesPoints`,
  `PaperLib.MeasureTheory.blackwell_subSigmaAlgebra_eq_of_countablySeparated`,
  `PaperLib.MeasureTheory.blackwellIsomorphism_uncountablePolish_borel`

## References

* D. Blackwell, *On a class of probability spaces*, Proc. Third Berkeley Sympos. Math. Statist.
  Probab., Vol. II, Univ. California Press, Berkeley, 1956, pp. 1–6,
  doi:10.1525/9780520350670-004.
* V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer Nature Switzerland, 2021, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.

## Tags

pi-system, Rokhlin disintegration, regular conditional probability, Blackwell theorem, Borel
isomorphism, standard Borel space
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

public section

namespace PaperLib.MeasureTheory

/-! ### Section 1: Countable Separating `π`-Systems & Kernel Uniqueness -/

/-- Kallenberg's countable `π`-system uniqueness theorem for kernels: if a finite kernel `κ₁` and
a kernel `κ₂` agree `ν`-almost everywhere on every set in a countable generating `π`-system `C` and
have `ν`-a.e. equal total masses, then they agree `ν`-almost everywhere as measures. -/
theorem kernel_ae_eq_of_piSystem
    {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    {ν : Measure α} {κ₁ κ₂ : Kernel α β} [IsFiniteKernel κ₁]
    {C : Set (Set β)} (hC_count : C.Countable)
    (hgen : mβ = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (h_eq : ∀ A ∈ C, ∀ᵐ a ∂ν, κ₁ a A = κ₂ a A)
    (h_univ : ∀ᵐ a ∂ν, κ₁ a Set.univ = κ₂ a Set.univ) :
    ∀ᵐ a ∂ν, κ₁ a = κ₂ a := by
  have hall : ∀ᵐ a ∂ν, ∀ A ∈ C, κ₁ a A = κ₂ a A := (ae_ball_iff hC_count).2 h_eq
  filter_upwards [hall, h_univ] with a ha huniv
  exact DynkinKakutani.finiteMeasure_ext_of_piSystem hgen hpi ha huniv

/-- Countable `π`-system uniqueness for Markov kernels: agreement `ν`-a.e. on a countable
generating `π`-system implies `ν`-a.e. equality of the Markov kernels. -/
theorem markovKernel_ae_eq_of_piSystem
    {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    {ν : Measure α} {κ₁ κ₂ : Kernel α β} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {C : Set (Set β)} (hC_count : C.Countable)
    (hgen : mβ = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (h_eq : ∀ A ∈ C, ∀ᵐ a ∂ν, κ₁ a A = κ₂ a A) :
    ∀ᵐ a ∂ν, κ₁ a = κ₂ a := by
  refine kernel_ae_eq_of_piSystem hC_count hgen hpi h_eq ?_
  exact Filter.Eventually.of_forall fun a ↦ by simp

private theorem ae_eq_of_setLIntegral_eq_piSystem_aux
    {α : Type*} [mα : MeasurableSpace α] {ν : Measure α}
    {D : Set (Set α)} (hD_gen : mα = MeasurableSpace.generateFrom D)
    (hD_pi : IsPiSystem D) (hD_univ : Set.univ ∈ D)
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfi : ∫⁻ a, f a ∂ν ≠ ∞)
    (h_eq : ∀ B ∈ D, ∫⁻ a in B, f a ∂ν = ∫⁻ a in B, g a ∂ν) :
    f =ᵐ[ν] g := by
  have hmeasD : ∀ B ∈ D, MeasurableSet B := fun B hB ↦ by
    rw [hD_gen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hfin_f : IsFiniteMeasure (ν.withDensity f) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hfi.lt_top
  have hwd : ν.withDensity f = ν.withDensity g := by
    refine DynkinKakutani.finiteMeasure_ext_of_piSystem hD_gen hD_pi ?_ ?_
    · intro B hB
      rw [withDensity_apply _ (hmeasD B hB), withDensity_apply _ (hmeasD B hB)]
      exact h_eq B hB
    · rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
      exact h_eq Set.univ hD_univ
  exact (withDensity_eq_iff hf.aemeasurable hg.aemeasurable hfi).mp hwd

private theorem lintegral_kernel_apply_ne_top
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} [IsFiniteMeasure ν] (κ : Kernel α β) [IsFiniteKernel κ] (A : Set β) :
    ∫⁻ a, κ a A ∂ν ≠ ∞ := by
  have hle : ∫⁻ a, κ a A ∂ν ≤ ∫⁻ _, (Kernel.bound κ : ℝ≥0∞) ∂ν :=
    lintegral_mono fun a ↦ (measure_mono (Set.subset_univ A)).trans (Kernel.measure_le_bound κ a _)
  rw [lintegral_const] at hle
  have hfin : (Kernel.bound κ : ℝ≥0∞) * ν Set.univ < ⊤ :=
    ENNReal.mul_lt_top (Kernel.bound_lt_top κ) (measure_lt_top ν Set.univ)
  exact (lt_of_le_of_lt hle hfin).ne

/-- A finite kernel `κ₁` and a kernel `κ₂` whose set-integrals against a finite measure `ν` agree
on generating `π`-systems `C` (countable, on the target) and `D` (containing `Set.univ`, on the
source) agree `ν`-almost everywhere. -/
theorem kernel_ae_eq_of_setLIntegral_piSystem
    {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {ν : Measure α} [IsFiniteMeasure ν]
    {κ₁ κ₂ : Kernel α β} [IsFiniteKernel κ₁]
    {C : Set (Set β)} (hC_count : C.Countable)
    (hC_gen : mβ = MeasurableSpace.generateFrom C) (hC_pi : IsPiSystem C)
    {D : Set (Set α)} (hD_gen : mα = MeasurableSpace.generateFrom D) (hD_pi : IsPiSystem D)
    (hD_univ : Set.univ ∈ D)
    (h_int : ∀ A ∈ C, ∀ B ∈ D, ∫⁻ a in B, κ₁ a A ∂ν = ∫⁻ a in B, κ₂ a A ∂ν)
    (h_univ : ∀ B ∈ D, ∫⁻ a in B, κ₁ a Set.univ ∂ν = ∫⁻ a in B, κ₂ a Set.univ ∂ν) :
    ∀ᵐ a ∂ν, κ₁ a = κ₂ a := by
  have hmeasC : ∀ A ∈ C, MeasurableSet A := fun A hA ↦ by
    rw [hC_gen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  refine kernel_ae_eq_of_piSystem hC_count hC_gen hC_pi ?_ ?_
  · intro A hA
    exact ae_eq_of_setLIntegral_eq_piSystem_aux hD_gen hD_pi hD_univ
      (Kernel.measurable_coe κ₁ (hmeasC A hA)) (Kernel.measurable_coe κ₂ (hmeasC A hA))
      (lintegral_kernel_apply_ne_top κ₁ A) (h_int A hA)
  · exact ae_eq_of_setLIntegral_eq_piSystem_aux hD_gen hD_pi hD_univ
      (Kernel.measurable_coe κ₁ MeasurableSet.univ) (Kernel.measurable_coe κ₂ MeasurableSet.univ)
      (lintegral_kernel_apply_ne_top κ₁ Set.univ) h_univ

/-- Specialization of `kernel_ae_eq_of_setLIntegral_piSystem` to Markov kernels: the total-mass
condition is satisfied automatically. -/
theorem markovKernel_ae_eq_of_setLIntegral_piSystem
    {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {ν : Measure α} [IsFiniteMeasure ν]
    {κ₁ κ₂ : Kernel α β} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {C : Set (Set β)} (hC_count : C.Countable)
    (hC_gen : mβ = MeasurableSpace.generateFrom C) (hC_pi : IsPiSystem C)
    {D : Set (Set α)} (hD_gen : mα = MeasurableSpace.generateFrom D) (hD_pi : IsPiSystem D)
    (hD_univ : Set.univ ∈ D)
    (h_int : ∀ A ∈ C, ∀ B ∈ D, ∫⁻ a in B, κ₁ a A ∂ν = ∫⁻ a in B, κ₂ a A ∂ν) :
    ∀ᵐ a ∂ν, κ₁ a = κ₂ a := by
  refine kernel_ae_eq_of_setLIntegral_piSystem hC_count hC_gen hC_pi hD_gen hD_pi hD_univ h_int ?_
  intro B _
  simp

/-- The conditional expectation kernel `condExpKernel μ m₀` integrates over every `m₀`-measurable
set `B` to the measure of `B ∩ A`. -/
theorem setLIntegral_condExpKernel_eq_measure_inter
    {X : Type*} {m₀ : MeasurableSpace X} [mX : MeasurableSpace X]
    [StandardBorelSpace X] (hm₀ : m₀ ≤ mX)
    {μ : Measure X} [IsFiniteMeasure μ]
    {A B : Set X} (hA : MeasurableSet[mX] A) (hB : MeasurableSet[m₀] B) :
    ∫⁻ ω in B, condExpKernel μ m₀ ω A ∂μ = μ (B ∩ A) := by
  have h1 : ∀ ω, condExpKernel μ m₀ ω A = ENNReal.ofReal ((condExpKernel μ m₀ ω).real A) := by
    intro ω
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : ∫⁻ ω in B, condExpKernel μ m₀ ω A ∂μ =
      ENNReal.ofReal (∫ ω in B, (condExpKernel μ m₀ ω).real A ∂μ) := by
    simp_rw [h1]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (integrable_toReal_condExpKernel hA).integrableOn
    · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  rw [h2]
  have hae : (fun ω ↦ (condExpKernel μ m₀ ω).real A) =ᵐ[μ.restrict B] μ⟦A | m₀⟧ :=
    ae_restrict_of_ae (condExpKernel_ae_eq_condExp hm₀ hA)
  have hind : Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [integral_congr_ae hae, setIntegral_condExp hm₀ hind hB]
  rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), Set.inter_comm]

/-- Characterization and a.e.-uniqueness of `ProbabilityTheory.condExpKernel μ m₀` via a
countable generating `π`-system `C` of `mX` and a generating `π`-system `D` (with `univ ∈ D`)
of a sub-`σ`-algebra `m₀ ≤ mX`. -/
theorem countablePiSystem_determines_condExpKernel
    {X : Type*} {m₀ : MeasurableSpace X} [mX : MeasurableSpace X]
    [StandardBorelSpace X] (hm₀ : m₀ ≤ mX)
    {μ : Measure X} [IsFiniteMeasure μ]
    {κ : @Kernel X X m₀ mX} [IsMarkovKernel κ]
    {C D : Set (Set X)}
    (hC_count : C.Countable) (hC_gen : mX = MeasurableSpace.generateFrom C)
    (hC_pi : IsPiSystem C)
    (hD_gen : m₀ = MeasurableSpace.generateFrom D) (hD_pi : IsPiSystem D)
    (hD_univ : Set.univ ∈ D)
    (h_int : ∀ A ∈ C, ∀ B ∈ D, ∫⁻ ω in B, κ ω A ∂μ = μ (B ∩ A)) :
    ∀ᵐ ω ∂μ, κ ω = condExpKernel μ m₀ ω := by
  have hmeasC : ∀ A ∈ C, MeasurableSet[mX] A := fun A hA ↦ by
    rw [hC_gen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  have hmeasD : ∀ B ∈ D, MeasurableSet[m₀] B := fun B hB ↦ by
    rw [hD_gen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hfin_trim : @IsFiniteMeasure X m₀ (μ.trim hm₀) := isFiniteMeasure_trim hm₀
  have hce_markov : @IsMarkovKernel X X m₀ mX (condExpKernel μ m₀) :=
    @ProbabilityTheory.instIsMarkovKernelCondExpKernel X m₀ mX _ μ _
  have htrim : ∀ᵐ ω ∂(μ.trim hm₀), κ ω = condExpKernel μ m₀ ω := by
    refine @markovKernel_ae_eq_of_setLIntegral_piSystem X X m₀ mX (μ.trim hm₀) hfin_trim
      κ (condExpKernel μ m₀) ‹IsMarkovKernel κ› hce_markov
      C hC_count hC_gen hC_pi D hD_gen hD_pi hD_univ ?_
    intro A hA B hB
    have hκ_meas : Measurable[m₀] (fun ω ↦ κ ω A) :=
      @Kernel.measurable_coe X X m₀ mX κ A (hmeasC A hA)
    have hce_meas : Measurable[m₀] (fun ω ↦ condExpKernel μ m₀ ω A) :=
      @Kernel.measurable_coe X X m₀ mX (condExpKernel μ m₀) A (hmeasC A hA)
    rw [setLIntegral_trim hm₀ hκ_meas (hmeasD B hB),
      setLIntegral_trim hm₀ hce_meas (hmeasD B hB),
      h_int A hA B hB,
      setLIntegral_condExpKernel_eq_measure_inter hm₀ (hmeasC A hA) (hmeasD B hB)]
  exact ae_of_ae_trim hm₀ htrim

/-- A Markov kernel `κ` from `(X, m₀)` to `(X, mX)` agrees `μ`-a.e. with `condExpKernel μ m₀`
if and only if its set-integrals over `D` match `μ (B ∩ A)` for all `A ∈ C` and `B ∈ D`,
where `C` is a countable generating `π`-system of `mX` and `D` (with `univ ∈ D`) is a
generating `π`-system of `m₀ ≤ mX`. -/
theorem countablePiSystem_condExpKernel_ae_eq_iff
    {X : Type*} {m₀ : MeasurableSpace X} [mX : MeasurableSpace X]
    [StandardBorelSpace X] (hm₀ : m₀ ≤ mX)
    {μ : Measure X} [IsFiniteMeasure μ]
    {κ : @Kernel X X m₀ mX} [IsMarkovKernel κ]
    {C D : Set (Set X)}
    (hC_count : C.Countable) (hC_gen : mX = MeasurableSpace.generateFrom C)
    (hC_pi : IsPiSystem C)
    (hD_gen : m₀ = MeasurableSpace.generateFrom D) (hD_pi : IsPiSystem D)
    (hD_univ : Set.univ ∈ D) :
    (∀ᵐ ω ∂μ, κ ω = condExpKernel μ m₀ ω) ↔
      ∀ A ∈ C, ∀ B ∈ D, ∫⁻ ω in B, κ ω A ∂μ = μ (B ∩ A) := by
  constructor
  · intro hae A hA B hB
    have hAm : MeasurableSet[mX] A := by
      rw [hC_gen]
      exact MeasurableSpace.measurableSet_generateFrom hA
    have hBm : MeasurableSet[m₀] B := by
      rw [hD_gen]
      exact MeasurableSpace.measurableSet_generateFrom hB
    have hcongr : (fun ω ↦ κ ω A) =ᵐ[μ.restrict B] (fun ω ↦ condExpKernel μ m₀ ω A) :=
      ae_restrict_of_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [lintegral_congr_ae hcongr, setLIntegral_condExpKernel_eq_measure_inter hm₀ hAm hBm]
  · exact countablePiSystem_determines_condExpKernel hm₀ hC_count hC_gen hC_pi hD_gen hD_pi hD_univ

/-! ### Section 2: Rokhlin Regular Conditional Probability Disintegration -/

/-- Canonical regular conditional probability kernel along a measurable map `π : X → Y`
on a nonempty standard Borel space `X`, defined via `ProbabilityTheory.condDistrib id π μ`. -/
noncomputable def regularCondProbKernel
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (π : X → Y) (μ : Measure X) [IsFiniteMeasure μ] :
    Kernel Y X :=
  condDistrib id π μ

/-- Evaluation of `regularCondProbKernel` at a fiber point `y`. -/
theorem regularCondProbKernel_apply
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (π : X → Y) (μ : Measure X) [IsFiniteMeasure μ] (y : Y) :
    regularCondProbKernel π μ y = condDistrib id π μ y := by
  rw [regularCondProbKernel]

/-- `regularCondProbKernel π μ` is always a Markov kernel. -/
@[instance]
theorem regularCondProbKernel_isMarkovKernel
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (π : X → Y) (μ : Measure X) [IsFiniteMeasure μ] :
    IsMarkovKernel (regularCondProbKernel π μ) :=
  inferInstanceAs (IsMarkovKernel (condDistrib id π μ))

/-- Composition-product disintegration identity for `regularCondProbKernel`:
`(μ.map π) ⊗ₘ regularCondProbKernel π μ = μ.map (fun x ↦ (π x, x))`. -/
theorem regularCondProbKernel_compProd
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsFiniteMeasure μ] :
    (μ.map π) ⊗ₘ regularCondProbKernel π μ = μ.map (fun x ↦ (π x, x)) :=
  compProd_map_condDistrib (X := π) (Y := id) (μ := μ) hπ.aemeasurable aemeasurable_id

/-- Rectangular disintegration identity for `regularCondProbKernel`:
`∫⁻ y in B, regularCondProbKernel π μ y A ∂(μ.map π) = μ (A ∩ π ⁻¹' B)`. -/
theorem setLIntegral_regularCondProbKernel
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    ∫⁻ y in B, regularCondProbKernel π μ y A ∂(μ.map π) = μ (A ∩ π ⁻¹' B) := by
  have hcomp := congrArg (fun m : Measure (Y × X) ↦ m (B ×ˢ A))
    (regularCondProbKernel_compProd hπ (μ := μ))
  have hpair : Measurable (fun x : X ↦ (π x, x)) := hπ.prodMk measurable_id
  rw [Measure.compProd_apply_prod hB hA, Measure.map_apply hpair (hB.prod hA)] at hcomp
  rw [hcomp]
  congr 1
  ext x
  simp [and_comm]

/-- Marginal disintegration identity for `regularCondProbKernel`:
`∫⁻ y, regularCondProbKernel π μ y A ∂(μ.map π) = μ A`. -/
theorem lintegral_regularCondProbKernel
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ y, regularCondProbKernel π μ y A ∂(μ.map π) = μ A := by
  have h := setLIntegral_regularCondProbKernel hπ (μ := μ) hA MeasurableSet.univ
  simpa using h

/-- Measure-kernel composition identity: `regularCondProbKernel π μ ∘ₘ μ.map π = μ`. -/
theorem regularCondProbKernel_comp_map
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsFiniteMeasure μ] :
    regularCondProbKernel π μ ∘ₘ μ.map π = μ := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_regularCondProbKernel hπ hA]

/-- The diagonal `Set.diagonal Y` is measurable in `Y × Y` for every countably separated
measurable space `Y`. -/
@[scoped measurability]
theorem measurableSet_diagonal_of_countablySeparated
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] :
    MeasurableSet (Set.diagonal Y) := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := Y)
  have hdiag : Set.diagonal Y = Prod.map f f ⁻¹' Set.diagonal (ℕ → Bool) := by
    ext ⟨y₁, y₂⟩
    simp [Set.mem_diagonal_iff, hf_inj.eq_iff]
  rw [hdiag]
  exact isClosed_diagonal.measurableSet.preimage (hf_meas.prodMap hf_meas)

/-- Rokhlin properness of regular conditional probabilities: when the target `Y` is countably
separated, `regularCondProbKernel π μ y` concentrates full mass `1` on the fiber `π ⁻¹' {y}`
for `(μ.map π)`-almost every `y`. -/
theorem regularCondProbKernel_fiber_ae_eq_one
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {π : X → Y} (hπ : Measurable π) {μ : Measure X} [IsFiniteMeasure μ] :
    ∀ᵐ y ∂(μ.map π), regularCondProbKernel π μ y (π ⁻¹' {y}) = 1 := by
  have : MeasurableSingletonClass Y :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  let S : Set (Y × X) := Prod.map id π ⁻¹' Set.diagonal Y
  have hS : MeasurableSet S :=
    (measurableSet_diagonal_of_countablySeparated (Y := Y)).preimage (measurable_id.prodMap hπ)
  have hpair : Measurable (fun x : X ↦ (π x, x)) := hπ.prodMk measurable_id
  have hcompl_zero : ((μ.map π) ⊗ₘ regularCondProbKernel π μ) Sᶜ = 0 := by
    rw [regularCondProbKernel_compProd hπ, Measure.map_apply hpair hS.compl]
    have hempty : (fun x ↦ (π x, x)) ⁻¹' Sᶜ = ∅ := by
      ext x
      simp [S, Set.mem_diagonal_iff]
    rw [hempty, measure_empty]
  rw [Measure.compProd_apply hS.compl] at hcompl_zero
  have hmeas_sec : Measurable (fun y ↦ regularCondProbKernel π μ y (Prod.mk y ⁻¹' Sᶜ)) :=
    Kernel.measurable_kernel_prodMk_left hS.compl
  have hae_zero : ∀ᵐ y ∂(μ.map π), regularCondProbKernel π μ y (Prod.mk y ⁻¹' Sᶜ) = 0 :=
    (lintegral_eq_zero_iff hmeas_sec).mp hcompl_zero
  filter_upwards [hae_zero] with y hy
  have hsec : Prod.mk y ⁻¹' Sᶜ = (π ⁻¹' {y})ᶜ := by
    ext x
    simp [S, Set.mem_diagonal_iff, eq_comm]
  rw [hsec] at hy
  have hfib_meas : MeasurableSet (π ⁻¹' {y}) := (measurableSet_singleton y).preimage hπ
  have hsum : regularCondProbKernel π μ y (π ⁻¹' {y}) +
      regularCondProbKernel π μ y (π ⁻¹' {y})ᶜ = 1 := by
    rw [measure_add_measure_compl hfib_meas, measure_univ]
  rw [hy, add_zero] at hsum
  exact hsum

/-- Almost-everywhere identification of `regularCondProbKernel π μ (π x)` with the conditional
expectation kernel `condExpKernel μ (MeasurableSpace.comap π mY) x`. -/
theorem regularCondProbKernel_ae_eq_condExpKernel
    {X Y : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [mY : MeasurableSpace Y] {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, regularCondProbKernel π μ (π x) =
      condExpKernel μ (MeasurableSpace.comap π mY) x := by
  obtain ⟨C, hC_count, hC_pi, _, hC_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hm₀ : MeasurableSpace.comap π mY ≤ mX := hπ.comap_le
  have hπ₀ : @Measurable X Y (MeasurableSpace.comap π mY) mY π := Measurable.of_comap_le le_rfl
  let κ : @Kernel X X (MeasurableSpace.comap π mY) mX :=
    @Kernel.comap Y X mY mX X (MeasurableSpace.comap π mY) (regularCondProbKernel π μ) π hπ₀
  have hκ_markov : @IsMarkovKernel X X (MeasurableSpace.comap π mY) mX κ := by
    dsimp [κ]
    infer_instance
  let D : Set (Set X) := {s | MeasurableSet[MeasurableSpace.comap π mY] s}
  have hD_gen : MeasurableSpace.comap π mY = MeasurableSpace.generateFrom D := by
    symm
    exact @MeasurableSpace.generateFrom_measurableSet X (MeasurableSpace.comap π mY)
  have hD_pi : IsPiSystem D := fun _ hs _ ht _ ↦
    @MeasurableSet.inter X (MeasurableSpace.comap π mY) _ _ hs ht
  have hD_univ : Set.univ ∈ D := @MeasurableSet.univ X (MeasurableSpace.comap π mY)
  have h_int : ∀ A ∈ C, ∀ B ∈ D, ∫⁻ x in B, κ x A ∂μ = μ (B ∩ A) := by
    intro A hA B hB
    have hAm : MeasurableSet[mX] A := by
      rw [hC_gen]
      exact MeasurableSpace.measurableSet_generateFrom hA
    rcases hB with ⟨E, hEm, rfl⟩
    have hκ_eval : ∀ x, κ x A = regularCondProbKernel π μ (π x) A := fun _ ↦ rfl
    simp_rw [hκ_eval]
    rw [← setLIntegral_map hEm (Kernel.measurable_coe (regularCondProbKernel π μ) hAm) hπ,
      setLIntegral_regularCondProbKernel hπ hAm hEm, Set.inter_comm]
  exact @countablePiSystem_determines_condExpKernel X (MeasurableSpace.comap π mY) mX _ hm₀
    μ _ κ hκ_markov C D hC_count hC_gen hC_pi hD_gen hD_pi hD_univ h_int

/-- The regular conditional probability kernel viewed as a measurable map
`Y → ProbabilityMeasure X`. -/
noncomputable def regularCondProbMap
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (π : X → Y) (μ : Measure X) [IsFiniteMeasure μ] :
    Y → ProbabilityMeasure X :=
  Kernel.probabilityMeasure (regularCondProbKernel π μ)

/-- Coercing `regularCondProbMap π μ y` to a measure recovers `regularCondProbKernel π μ y`. -/
@[simp]
theorem regularCondProbMap_apply
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (π : X → Y) (μ : Measure X) [IsFiniteMeasure μ] (y : Y) :
    (regularCondProbMap π μ y : Measure X) = regularCondProbKernel π μ y :=
  Kernel.probabilityMeasure_toMeasure (regularCondProbKernel π μ) y

/-- `regularCondProbMap π μ` is measurable as a map `Y → ProbabilityMeasure X`. -/
@[fun_prop]
theorem measurable_regularCondProbMap
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (π : X → Y) (μ : Measure X) [IsFiniteMeasure μ] :
    Measurable (regularCondProbMap π μ) :=
  Kernel.measurable_probabilityMeasure (regularCondProbKernel π μ)

/-- Transport of `regularCondProbKernel` along measurable equivalences `eX : X ≃ᵐ X'` and
`eY : Y ≃ᵐ Y'`: pushing forward `μ` by `eX` and conjugating `π` by `eX`, `eY` pushes forward
the conditional fiber measures by `eX` almost everywhere. -/
theorem regularCondProbKernel_map_measurableEquiv
    {X X' Y Y' : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace X'] [StandardBorelSpace X'] [Nonempty X']
    [MeasurableSpace Y] [MeasurableSpace Y']
    (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y')
    {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsFiniteMeasure μ] :
    ∀ᵐ y ∂(μ.map π),
      regularCondProbKernel (eY ∘ π ∘ eX.symm) (μ.map eX) (eY y) =
        (regularCondProbKernel π μ y).map eX := by
  let π' : X' → Y' := eY ∘ π ∘ eX.symm
  have hπ' : Measurable π' := eY.measurable.comp (hπ.comp eX.symm.measurable)
  let μ' : Measure X' := μ.map eX
  have : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μ eX
  have : IsMarkovKernel ((regularCondProbKernel π μ).map eX) :=
    Kernel.IsMarkovKernel.map (regularCondProbKernel π μ) eX.measurable
  let η : Kernel Y' X' :=
    ((regularCondProbKernel π μ).map eX).comap eY.symm eY.symm.measurable
  have : IsMarkovKernel η := by
    dsimp [η]
    infer_instance
  have hmapπ' : μ'.map π' = (μ.map π).map eY := by
    rw [Measure.map_map hπ' eX.measurable, Measure.map_map eY.measurable hπ]
    congr 1
    ext x
    simp [π']
  have hpair' : Measurable (fun x' : X' ↦ (π' x', x')) := hπ'.prodMk measurable_id
  have hcomp : μ'.map (fun x' ↦ (π' x', x')) = (μ'.map π') ⊗ₘ η := by
    refine Measure.ext_prod fun {B' A'} hB' hA' ↦ ?_
    rw [Measure.map_apply hpair' (hB'.prod hA'),
      Measure.compProd_apply_prod hB' hA', hmapπ']
    have hη_meas : Measurable (fun y' ↦ η y' A') := Kernel.measurable_coe η hA'
    rw [setLIntegral_map hB' hη_meas eY.measurable]
    have hη_eval : ∀ y, η (eY y) A' = regularCondProbKernel π μ y (eX ⁻¹' A') := by
      intro y
      simp only [η, Kernel.comap_apply, eY.symm_apply_apply]
      rw [Kernel.map_apply' _ eX.measurable _ hA']
    simp_rw [hη_eval]
    rw [setLIntegral_regularCondProbKernel hπ (hA'.preimage eX.measurable)
      (hB'.preimage eY.measurable), Measure.map_apply eX.measurable
      ((hB'.prod hA').preimage hpair')]
    congr 1
    ext x
    simp [π', and_comm]
  have hae' : condDistrib id π' μ' =ᵐ[μ'.map π'] η :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hπ' measurable_id hcomp
  rw [hmapπ'] at hae'
  have hae := ae_of_ae_map eY.measurable.aemeasurable hae'
  filter_upwards [hae] with y hy
  rw [regularCondProbKernel_apply, hy]
  simp only [η, Kernel.comap_apply, eY.symm_apply_apply, Kernel.map_apply _ eX.measurable]

/-- Rokhlin disintegration theorem on standard Borel spaces: for any standard Borel space `X`,
countably separated measurable space `Y`, measurable map `π : X → Y`, and Borel probability
measure `μ` on `X`, there exists a measurable map `p : Y → ProbabilityMeasure X` (with
associated Markov kernel `κ`) disintegrating `μ` along `π`, concentrating full mass on each
fiber `π ⁻¹' {y}` for `(μ.map π)`-a.e. `y`, and unique `(μ.map π)`-almost everywhere among all
measurable `q : Y → ProbabilityMeasure X` satisfying the rectangular disintegration identity. -/
theorem standardBorel_regularCondProb_disintegration
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {π : X → Y} (hπ : Measurable π)
    {μ : Measure X} [IsProbabilityMeasure μ] :
    ∃ (p : Y → ProbabilityMeasure X) (κ : Kernel Y X),
      Measurable p ∧
      IsMarkovKernel κ ∧
      (∀ y, (p y : Measure X) = κ y) ∧
      (∀ A : Set X, MeasurableSet A → μ A = ∫⁻ y, (p y : Measure X) A ∂(μ.map π)) ∧
      (∀ A : Set X, MeasurableSet A → ∀ B : Set Y, MeasurableSet B →
        μ (A ∩ π ⁻¹' B) = ∫⁻ y in B, (p y : Measure X) A ∂(μ.map π)) ∧
      (μ.map (fun x ↦ (π x, x)) = (μ.map π) ⊗ₘ κ) ∧
      (∀ᵐ y ∂(μ.map π), (p y : Measure X) (π ⁻¹' {y}) = 1) ∧
      (∀ q : Y → ProbabilityMeasure X, Measurable q →
        (∀ A : Set X, MeasurableSet A → ∀ B : Set Y, MeasurableSet B →
          μ (A ∩ π ⁻¹' B) = ∫⁻ y in B, (q y : Measure X) A ∂(μ.map π)) →
        ∀ᵐ y ∂(μ.map π), q y = p y) := by
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
    exact absurd (measure_univ (μ := μ)) (by rw [h0]; exact zero_ne_one)
  let κ : Kernel Y X := regularCondProbKernel π μ
  let p : Y → ProbabilityMeasure X := regularCondProbMap π μ
  refine ⟨p, κ, measurable_regularCondProbMap π μ,
    regularCondProbKernel_isMarkovKernel π μ,
    fun y ↦ regularCondProbMap_apply π μ y, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    simp_rw [p, regularCondProbMap_apply]
    exact (lintegral_regularCondProbKernel hπ hA).symm
  · intro A hA B hB
    simp_rw [p, regularCondProbMap_apply]
    exact (setLIntegral_regularCondProbKernel hπ hA hB).symm
  · exact (regularCondProbKernel_compProd hπ).symm
  · simpa [p] using regularCondProbKernel_fiber_ae_eq_one hπ (μ := μ)
  · intro q hq_meas hq_rect
    let κq : Kernel Y X := (TauCeti.Probability.samplingKernel X).comap q hq_meas
    have : IsMarkovKernel κq := by
      dsimp [κq]
      infer_instance
    have hκq_apply : ∀ y, κq y = (q y : Measure X) := fun y ↦ by
      simp [κq, TauCeti.Probability.samplingKernel_apply]
    obtain ⟨C, hC_count, hC_pi, _, hC_gen⟩ :=
      MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
    let D : Set (Set Y) := {B | MeasurableSet B}
    have hD_gen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom D :=
      (MeasurableSpace.generateFrom_measurableSet).symm
    have hD_pi : IsPiSystem D := fun s hs t ht _ ↦ hs.inter ht
    have hD_univ : Set.univ ∈ D := MeasurableSet.univ
    have : IsFiniteMeasure (μ.map π) := Measure.isFiniteMeasure_map μ π
    have hae_meas : ∀ᵐ y ∂(μ.map π), κq y = κ y := by
      refine markovKernel_ae_eq_of_setLIntegral_piSystem hC_count hC_gen hC_pi
        hD_gen hD_pi hD_univ ?_
      intro A hA B hB
      have hAm : MeasurableSet A := by
        rw [hC_gen]
        exact MeasurableSpace.measurableSet_generateFrom hA
      simp_rw [hκq_apply]
      rw [← hq_rect A hAm B hB, setLIntegral_regularCondProbKernel hπ hAm hB]
    filter_upwards [hae_meas] with y hy
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hκq_apply y, hy, regularCondProbMap_apply]

/-! ### Section 3: Blackwell's Theorem & Kuratowski–Blackwell Borel Isomorphism -/

private theorem mapNatBool_eq_iff_measurableSet_iff
    {X : Type*} [m₀ : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (x y : X) :
    MeasurableSpace.mapNatBool X x = MeasurableSpace.mapNatBool X y ↔
      ∀ B : Set X, MeasurableSet[m₀] B → (x ∈ B ↔ y ∈ B) := by
  constructor
  · intro hxy B hB
    have hgen : MeasurableSpace.generateFrom (Set.range (MeasurableSpace.natGeneratingSequence X)) =
        m₀ := MeasurableSpace.generateFrom_natGeneratingSequence X
    rw [← hgen] at hB
    refine MeasurableSpace.generateFrom_induction
      (Set.range (MeasurableSpace.natGeneratingSequence X))
      (fun s _ ↦ x ∈ s ↔ y ∈ s) ?_ ?_ ?_ ?_ B hB
    · rintro _ ⟨n, rfl⟩ _
      have hn := congrFun hxy n
      simpa [MeasurableSpace.mapNatBool] using hn
    · simp
    · intro s _ hs
      simp [hs]
    · intro f _ hf
      simp [hf]
  · intro h
    funext n
    have hn : MeasurableSet[m₀] (MeasurableSpace.natGeneratingSequence X n) :=
      MeasurableSpace.measurableSet_natGeneratingSequence n
    simp [MeasurableSpace.mapNatBool, h _ hn]

/-- Blackwell's atom theorem: in a standard Borel space `X` with a countably generated
sub-`σ`-algebra `m₀ ≤ mX`, a Borel set `A` is `m₀`-measurable if and only if it is a union
of `m₀`-atoms (saturated with respect to `m₀`-indistinguishability). -/
theorem blackwell_measurableSet_iff_saturated
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {m₀ : MeasurableSpace X} (hm₀ : m₀ ≤ mX)
    [hm₀_cg : @MeasurableSpace.CountablyGenerated X m₀]
    {A : Set X} (hA : MeasurableSet[mX] A) :
    MeasurableSet[m₀] A ↔
      ∀ x ∈ A, ∀ y : X, (∀ B : Set X, MeasurableSet[m₀] B → (x ∈ B ↔ y ∈ B)) → y ∈ A := by
  constructor
  · intro hAm₀ x hx y hxy
    exact (hxy A hAm₀).mp hx
  · intro hsat
    let f : X → ℕ → Bool := @MeasurableSpace.mapNatBool X m₀ hm₀_cg
    have hf_m₀ : Measurable[m₀] f := @MeasurableSpace.measurable_mapNatBool X m₀ hm₀_cg
    have hf_mX : @Measurable X (ℕ → Bool) mX _ f := hf_m₀.mono hm₀ le_rfl
    have hA_an : AnalyticSet (f '' A) :=
      @MeasurableSet.analyticSet_image X (ℕ → Bool) mX _ _ _ _ f _ A hA hf_mX
    have hAc_an : AnalyticSet (f '' Aᶜ) :=
      @MeasurableSet.analyticSet_image X (ℕ → Bool) mX _ _ _ _ f _ Aᶜ hA.compl hf_mX
    have hdisj : Disjoint (f '' A) (f '' Aᶜ) := by
      rw [Set.disjoint_left]
      rintro z ⟨x, hxA, rfl⟩ ⟨y, hyAc, hyz⟩
      have hxy := (@mapNatBool_eq_iff_measurableSet_iff X m₀ hm₀_cg x y).mp hyz.symm
      exact hyAc (hsat x hxA y hxy)
    obtain ⟨E, hAE, hAcE, hEm⟩ := hA_an.measurablySeparable hAc_an hdisj
    have hpre : f ⁻¹' E = A := by
      ext x
      constructor
      · intro hxE
        by_contra hxAc
        exact Set.disjoint_left.mp hAcE ⟨x, hxAc, rfl⟩ hxE
      · intro hxA
        exact hAE ⟨x, hxA, rfl⟩
    rw [← hpre]
    exact hf_m₀ hEm

/-- Blackwell's theorem (separating countably generated form): any countably generated
sub-`σ`-algebra `m₀ ≤ mX` of a standard Borel space that separates points equals `mX`. -/
theorem blackwell_subSigmaAlgebra_eq_of_separatesPoints
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {m₀ : MeasurableSpace X} (hm₀ : m₀ ≤ mX)
    [@MeasurableSpace.CountablyGenerated X m₀]
    [@MeasurableSpace.SeparatesPoints X m₀] :
    m₀ = mX := by
  refine le_antisymm hm₀ fun A hA ↦ ?_
  rw [@blackwell_measurableSet_iff_saturated X mX _ m₀ hm₀ _ A hA]
  intro x hx y hxy
  have heq : x = y :=
    @MeasurableSpace.separatesPoints_def X m₀ _ x y fun s hs hxs ↦ (hxy s hs).mp hxs
  rwa [← heq]

/-- Blackwell's theorem (countably separated form): any countably separated sub-`σ`-algebra
`m₀ ≤ mX` of a standard Borel space equals `mX`. -/
theorem blackwell_subSigmaAlgebra_eq_of_countablySeparated
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {m₀ : MeasurableSpace X} (hm₀ : m₀ ≤ mX)
    [@MeasurableSpace.CountablySeparated X m₀] :
    m₀ = mX := by
  obtain ⟨m₁, hm₁_cg, hm₁_sep, hm₁_le⟩ :=
    @MeasurableSpace.exists_countablyGenerated_le_of_countablySeparated X m₀ _
  have hm₁_eq : m₁ = mX :=
    @blackwell_subSigmaAlgebra_eq_of_separatesPoints X mX _ m₁ (hm₁_le.trans hm₀) hm₁_cg hm₁_sep
  exact le_antisymm hm₀ (hm₁_eq ▸ hm₁_le)

/-- Explicit Kuratowski–Blackwell Borel isomorphism from any uncountable standard Borel space
`X` to the middle-thirds Cantor subset `cantorSet ⊆ ℝ`. -/
noncomputable def standardBorelIsoCantorSet
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X) :
    X ≃ᵐ cantorSet :=
  (PolishSpace.measurableEquivNatBoolOfNotCountable hX).trans
    cantorSetHomeomorphNatToBool.symm.toMeasurableEquiv

/-- Kuratowski–Blackwell Borel isomorphism theorem for uncountable Polish Borel spaces:
any uncountable Polish Borel space `X` is Borel-isomorphic to `ℕ → Bool`, `cantorSet`, `ℝ`,
and any second uncountable Polish Borel space `Y`, and every Borel isomorphism `eX : X ≃ᵐ Y`
transports regular conditional probability kernels by pushforward almost everywhere. -/
theorem blackwellIsomorphism_uncountablePolish_borel
    {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hX : ¬ Countable X) (hY : ¬ Countable Y) :
    Nonempty (X ≃ᵐ (ℕ → Bool)) ∧
    Nonempty (X ≃ᵐ cantorSet) ∧
    Nonempty (X ≃ᵐ ℝ) ∧
    Nonempty (X ≃ᵐ Y) ∧
      (∀ (eX : X ≃ᵐ Y) {Z : Type*} [MeasurableSpace Z] {π : X → Z} (_hπ : Measurable π)
        (μ : Measure X) [IsFiniteMeasure μ],
        have : Nonempty X := by
          by_contra h
          exact hX (by rw [not_nonempty_iff] at h; infer_instance)
        have : Nonempty Y := ⟨eX (Classical.arbitrary X)⟩
        ∀ᵐ z ∂(μ.map π),
          regularCondProbKernel (π ∘ eX.symm) (μ.map eX) z =
            (regularCondProbKernel π μ z).map eX) := by
  refine ⟨⟨PolishSpace.measurableEquivNatBoolOfNotCountable hX⟩,
    ⟨standardBorelIsoCantorSet X hX⟩,
    ⟨PolishSpace.measurableEquivOfNotCountable hX not_countable⟩,
    ⟨PolishSpace.measurableEquivOfNotCountable hX hY⟩, ?_⟩
  intro eX Z _ π hπ μ _
  have : Nonempty X := by
    by_contra h
    exact hX (by rw [not_nonempty_iff] at h; infer_instance)
  have : Nonempty Y := ⟨eX (Classical.arbitrary X)⟩
  have h := regularCondProbKernel_map_measurableEquiv eX (MeasurableEquiv.refl Z) hπ (μ := μ)
  have hfn : (⇑(MeasurableEquiv.refl Z) ∘ π ∘ ⇑eX.symm) = π ∘ ⇑eX.symm := rfl
  rw [hfn] at h
  exact h

/-! ### Section 4: Non-Degenerate Positive & Negative Examples -/

private noncomputable def twoPointRealProdMeasure : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (2 : ℝ))

private theorem twoPointRealProdMeasure_isProbability :
    IsProbabilityMeasure twoPointRealProdMeasure := by
  refine ⟨?_⟩
  simp [twoPointRealProdMeasure, ENNReal.inv_two_add_inv_two]

private theorem twoPointRealProdMeasure_map_fst :
    twoPointRealProdMeasure.map Prod.fst =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  simp only [twoPointRealProdMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hs.preimage measurable_fst), Set.indicator]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;> simp [h0, h1]

private theorem twoPointRealProdMeasure_rect
    (p : ℝ → ProbabilityMeasure (ℝ × ℝ))
    (hp0 : (p 0 : Measure (ℝ × ℝ)) = Measure.dirac ((0 : ℝ), (0 : ℝ)))
    (hp1 : (p 1 : Measure (ℝ × ℝ)) = Measure.dirac ((1 : ℝ), (2 : ℝ)))
    (hp_meas : Measurable p)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B) :
    twoPointRealProdMeasure (A ∩ Prod.fst ⁻¹' B) =
      ∫⁻ y in B, (p y : Measure (ℝ × ℝ)) A ∂(twoPointRealProdMeasure.map Prod.fst) := by
  rw [twoPointRealProdMeasure_map_fst, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  have hf_meas : Measurable (fun y ↦ (p y : Measure (ℝ × ℝ)) A) := by
    simpa [TauCeti.Probability.samplingKernel_apply] using
      (Kernel.measurable_coe ((TauCeti.Probability.samplingKernel (ℝ × ℝ)).comap p hp_meas) hA)
  have h0 : ∫⁻ y in B, (p y : Measure (ℝ × ℝ)) A ∂Measure.dirac (0 : ℝ) =
      B.indicator (fun _ ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (0, 0)) 0 := by
    rw [← lintegral_indicator hB, lintegral_dirac' _ (hf_meas.indicator hB)]
    by_cases h0B : (0 : ℝ) ∈ B <;> simp [h0B, hp0, Measure.dirac_apply' _ hA]
  have h1 : ∫⁻ y in B, (p y : Measure (ℝ × ℝ)) A ∂Measure.dirac (1 : ℝ) =
      B.indicator (fun _ ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (1, 2)) 1 := by
    rw [← lintegral_indicator hB, lintegral_dirac' _ (hf_meas.indicator hB)]
    by_cases h1B : (1 : ℝ) ∈ B <;> simp [h1B, hp1, Measure.dirac_apply' _ hA]
  rw [h0, h1]
  have hAB : MeasurableSet (A ∩ Prod.fst ⁻¹' B) := hA.inter (hB.preimage measurable_fst)
  simp only [twoPointRealProdMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hAB]
  by_cases h0B : (0 : ℝ) ∈ B <;> by_cases h1B : (1 : ℝ) ∈ B <;>
    by_cases h0A : ((0 : ℝ), (0 : ℝ)) ∈ A <;> by_cases h1A : ((1 : ℝ), (2 : ℝ)) ∈ A <;>
    simp [h0B, h1B, h0A, h1A]

/- Non-degenerate positive example on `ℝ × ℝ`: there exists a Borel probability measure `μ`
on `ℝ × ℝ` and a non-constant measurable disintegration `p : ℝ → ProbabilityMeasure (ℝ × ℝ)`
along `Prod.fst` satisfying the rectangular disintegration identity, fiber concentration,
and a.e. equality with `regularCondProbKernel Prod.fst μ`. -/
example :
    ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ) (p : ℝ → ProbabilityMeasure (ℝ × ℝ)),
      Measurable p ∧
      p 0 ≠ p 1 ∧
      (∀ A : Set (ℝ × ℝ), MeasurableSet A → ∀ B : Set ℝ, MeasurableSet B →
        μ (A ∩ Prod.fst ⁻¹' B) = ∫⁻ y in B, (p y : Measure (ℝ × ℝ)) A ∂(μ.map Prod.fst)) ∧
      (∀ᵐ y ∂(μ.map Prod.fst), (p y : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' {y}) = 1) ∧
      (∀ᵐ y ∂(μ.map Prod.fst), (p y : Measure (ℝ × ℝ)) = regularCondProbKernel Prod.fst μ y) := by
  have hprob : IsProbabilityMeasure twoPointRealProdMeasure :=
    twoPointRealProdMeasure_isProbability
  let d0 : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac ((0 : ℝ), (0 : ℝ)), inferInstance⟩
  let d1 : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac ((1 : ℝ), (2 : ℝ)), inferInstance⟩
  let p : ℝ → ProbabilityMeasure (ℝ × ℝ) := fun y ↦ if y = 0 then d0 else d1
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const
  have hp0 : (p 0 : Measure (ℝ × ℝ)) = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by simp [p, d0]
  have hp1 : (p 1 : Measure (ℝ × ℝ)) = Measure.dirac ((1 : ℝ), (2 : ℝ)) := by simp [p, d1]
  have hne : p 0 ≠ p 1 := by
    intro heq
    have hmeq : (p 0 : Measure (ℝ × ℝ)) = (p 1 : Measure (ℝ × ℝ)) :=
      congrArg (fun q : ProbabilityMeasure (ℝ × ℝ) ↦ (q : Measure (ℝ × ℝ))) heq
    rw [hp0, hp1] at hmeq
    have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {((0 : ℝ), (0 : ℝ))}) hmeq
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)] at hval
  have hrect : ∀ A : Set (ℝ × ℝ), MeasurableSet A → ∀ B : Set ℝ, MeasurableSet B →
      twoPointRealProdMeasure (A ∩ Prod.fst ⁻¹' B) =
        ∫⁻ y in B, (p y : Measure (ℝ × ℝ)) A ∂(twoPointRealProdMeasure.map Prod.fst) :=
    fun A hA B hB ↦ twoPointRealProdMeasure_rect p hp0 hp1 hp_meas hA hB
  obtain ⟨p₀, _, _, _, _, _, _, _, hp₀_fib, hp₀_uniq⟩ :=
    standardBorel_regularCondProb_disintegration (X := ℝ × ℝ) (Y := ℝ) measurable_fst
      (μ := twoPointRealProdMeasure)
  have huniq_p : ∀ᵐ y ∂(twoPointRealProdMeasure.map Prod.fst), p y = p₀ y :=
    hp₀_uniq p hp_meas hrect
  have huniq_rcp : ∀ᵐ y ∂(twoPointRealProdMeasure.map Prod.fst),
      regularCondProbMap Prod.fst twoPointRealProdMeasure y = p₀ y :=
    hp₀_uniq (regularCondProbMap Prod.fst twoPointRealProdMeasure)
      (measurable_regularCondProbMap Prod.fst twoPointRealProdMeasure)
      (fun A hA B hB ↦ by
        simp_rw [regularCondProbMap_apply]
        exact (setLIntegral_regularCondProbKernel measurable_fst hA hB).symm)
  refine ⟨twoPointRealProdMeasure, hprob, p, hp_meas, hne, hrect, ?_, ?_⟩
  · filter_upwards [huniq_p, hp₀_fib] with y hy hfy
    rwa [hy]
  · filter_upwards [huniq_p, huniq_rcp] with y hy1 hy2
    have hpeq : p y = regularCondProbMap Prod.fst twoPointRealProdMeasure y := hy1.trans hy2.symm
    rw [hpeq, regularCondProbMap_apply]

/- Concrete negative example: on `ℝ × ℝ` with `m₀ = MeasurableSpace.comap Prod.fst _`, a
constant Markov kernel that fails the rectangular disintegration identity on a measurable
rectangle is not `μ`-almost everywhere equal to `condExpKernel μ m₀`. -/
example :
    ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (κ : @Kernel (ℝ × ℝ) (ℝ × ℝ) (MeasurableSpace.comap Prod.fst inferInstance) inferInstance)
      (_ : IsMarkovKernel κ) (A B : Set (ℝ × ℝ)),
      MeasurableSet A ∧
      MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] B ∧
      ∫⁻ ω in B, κ ω A ∂μ ≠ μ (B ∩ A) ∧
      ¬ (∀ᵐ ω ∂μ, κ ω = condExpKernel μ (MeasurableSpace.comap Prod.fst inferInstance) ω) := by
  have hprob : IsProbabilityMeasure twoPointRealProdMeasure :=
    twoPointRealProdMeasure_isProbability
  let κ : @Kernel (ℝ × ℝ) (ℝ × ℝ) (MeasurableSpace.comap Prod.fst inferInstance) inferInstance :=
    @Kernel.const (ℝ × ℝ) (ℝ × ℝ) (MeasurableSpace.comap Prod.fst inferInstance) inferInstance
      (Measure.dirac ((0 : ℝ), (0 : ℝ)))
  have hκ_markov : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  let A : Set (ℝ × ℝ) := {((1 : ℝ), (2 : ℝ))}
  let B : Set (ℝ × ℝ) := Prod.fst ⁻¹' {(1 : ℝ)}
  have hA : MeasurableSet A := measurableSet_singleton _
  have hB : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] B :=
    ⟨{(1 : ℝ)}, measurableSet_singleton _, rfl⟩
  have h_lhs : ∫⁻ ω in B, κ ω A ∂twoPointRealProdMeasure = 0 := by
    have hzero : ∀ ω, κ ω A = 0 := fun ω ↦ by
      simp [κ, A, Measure.dirac_apply' _ hA]
    simp [hzero]
  have h_rhs : twoPointRealProdMeasure (B ∩ A) = (1 / 2 : ℝ≥0∞) := by
    have hBA : B ∩ A = {((1 : ℝ), (2 : ℝ))} := by
      ext ⟨x, y⟩
      simp [A, B]
    rw [hBA]
    simp [twoPointRealProdMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hne : ∫⁻ ω in B, κ ω A ∂twoPointRealProdMeasure ≠ twoPointRealProdMeasure (B ∩ A) := by
    rw [h_lhs, h_rhs]
    exact Ne.symm (by norm_num)
  have hnot_ae : ¬ (∀ᵐ ω ∂twoPointRealProdMeasure,
      κ ω = condExpKernel twoPointRealProdMeasure
        (MeasurableSpace.comap Prod.fst inferInstance) ω) := by
    intro hae
    have hcongr : (fun ω ↦ κ ω A) =ᵐ[twoPointRealProdMeasure.restrict B]
        (fun ω ↦ condExpKernel twoPointRealProdMeasure
          (MeasurableSpace.comap Prod.fst inferInstance) ω A) :=
      ae_restrict_of_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω])
    have heq := lintegral_congr_ae hcongr
    rw [setLIntegral_condExpKernel_eq_measure_inter measurable_fst.comap_le hA hB] at heq
    exact hne heq
  exact ⟨twoPointRealProdMeasure, hprob, κ, hκ_markov, A, B, hA, hB, hne, hnot_ae⟩

end PaperLib.MeasureTheory

end
