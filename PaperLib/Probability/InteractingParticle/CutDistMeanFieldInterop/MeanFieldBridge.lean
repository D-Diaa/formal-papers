module

public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.Regularity.Graph.CutDiscrepancy
public import PaperLib.Combinatorics.Discrepancy.ColoringDiscrepancy
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.FiniteGraph
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Pullback
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Integral
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphon Cut Distance and Mean-Field Spin/Voter Energy Bridge

This module establishes a bridge between dense graph limit theory (graphons, cut norm, and cut
distance), finite-graph regularity partitions (`SimpleGraph.steppedCount` and
`SimpleGraph.cutDiscrepancy`), combinatorial coloring discrepancy (`Discrepancy.signVecOfBool`,
`Discrepancy.colorDiscrepancy`, and `Discrepancy.relColorDiscrepancy`), and mean-field Ising and
voter spin energies.

## Main Results

- `Combinatorics.GraphonCutColorDiscInterop.meanFieldInteraction`,
  `Combinatorics.GraphonCutColorDiscInterop.meanFieldIsingEnergy`,
  `Combinatorics.GraphonCutColorDiscInterop.meanFieldIsingSupEnergy`, and
  `Combinatorics.GraphonCutColorDiscInterop.meanFieldVoterSupEnergy`:
  quadratic mean-field spin/voter interaction functionals and variational supremum energies on
  graphons.
- `Combinatorics.GraphonCutColorDiscInterop.coupling_unitBound_energyDiff`:
  explicit coupling-level comparison between quadratic interaction energies on two graphons.
- `Combinatorics.GraphonCutColorDiscInterop.cutDist_symm_unitBound_energyDiff`:
  conditional-expectation projection along near-optimal couplings transferring any measurable
  `[-1, 1]`-valued spin profile between graphons with preserved magnetization and interaction
  error bounded by `4 * cutDist U W + ε`.
- `Combinatorics.GraphonCutColorDiscInterop.cutDist_meanFieldInteraction_lipschitz`:
  exact `2 * |J|`-Lipschitz continuity of the variational mean-field Ising supremum energy with
  respect to `cutDist` (and `(|J| / 2)`-Lipschitz continuity for `[0, 1]`-valued voter profiles).
- `Combinatorics.GraphonCutColorDiscInterop.steppedCount_empiricalMagnetization_eq`:
  exact algebraic decomposition of the signed `steppedCount` energy in terms of block
  `empiricalMagnetization`, together with exact coloring-discrepancy identities, specializations
  to `P = ⊤` and `P = ⊥` (`graphIsingHamiltonian`), discrepancy bounds via
  `SimpleGraph.cutDiscrepancy`, and graphon identification via `finiteGraphGraphonOnFin`.
- `Combinatorics.GraphonCutColorDiscInterop.balancedBipartite_cutDist_const_half_witness` and
  `Combinatorics.GraphonCutColorDiscInterop.balancedBipartite_fourVertex_witness`:
  concrete `K₂` and `K₂,₂ = C₄` witnesses demonstrating exact sharpness of the `2 * |J|`
  Lipschitz constant and exact bipartite stepped-count magnetization identities.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Combinatorics.GraphonCutColorDiscInterop

open MeasureTheory Set Finset
open scoped BigOperators
open TauCeti.DenseGraphLimits

/-! ### Section 1: Mean-Field Quadratic Spin and Voter Energies on Graphons -/

section MeanFieldEnergies

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
variable {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]

/-- The quadratic mean-field interaction energy `∬ u(x) v(y) W(x, y) dμ(x) dμ(y)` of two real
profiles `u, v : Ω → ℝ` on a graphon `W`. -/
noncomputable def meanFieldInteraction (W : Graphon Ω μ) (u v : Ω → ℝ) : ℝ :=
  W.toSymmKernel.testIntegral μ u v

/-- Definitional unfolding of `meanFieldInteraction`. -/
theorem meanFieldInteraction_def (W : Graphon Ω μ) (u v : Ω → ℝ) :
    meanFieldInteraction W u v = W.toSymmKernel.testIntegral μ u v := by rfl

/-- Symmetry of `meanFieldInteraction` in its two profile arguments. -/
theorem meanFieldInteraction_comm (W : Graphon Ω μ) (u v : Ω → ℝ) :
    meanFieldInteraction W u v = meanFieldInteraction W v u :=
  W.toSymmKernel.testIntegral_comm μ u v

/-- Negation in the left profile argument of `meanFieldInteraction`. -/
theorem meanFieldInteraction_neg_left (W : Graphon Ω μ) (u v : Ω → ℝ) :
    meanFieldInteraction W (fun x ↦ -u x) v = -meanFieldInteraction W u v := by
  rw [meanFieldInteraction_def, meanFieldInteraction_def,
    SymmKernel.testIntegral_def, SymmKernel.testIntegral_def, ← integral_neg]
  congr 1; ext p; ring

/-- Negation in the right profile argument of `meanFieldInteraction`. -/
theorem meanFieldInteraction_neg_right (W : Graphon Ω μ) (u v : Ω → ℝ) :
    meanFieldInteraction W u (fun y ↦ -v y) = -meanFieldInteraction W u v := by
  rw [meanFieldInteraction_comm, meanFieldInteraction_neg_left, meanFieldInteraction_comm]

/-- Mean-field interaction of constant profiles factors through the total edge density of `W`. -/
theorem meanFieldInteraction_const (W : Graphon Ω μ) (a b : ℝ) :
    meanFieldInteraction W (fun _ ↦ a) (fun _ ↦ b) =
      a * b * W.toSymmKernel.rectIntegral μ Set.univ Set.univ := by
  rw [meanFieldInteraction_def, SymmKernel.testIntegral_def, SymmKernel.rectIntegral_univ_univ,
    ← integral_const_mul]

/-- Mean-field interaction on a constant graphon factors as the product of mean magnetizations. -/
theorem meanFieldInteraction_graphonConst (p : unitInterval) {u v : Ω → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    meanFieldInteraction (Graphon.const μ p) u v =
      (p : ℝ) * (∫ x, u x ∂μ) * (∫ y, v y ∂μ) := by
  rw [meanFieldInteraction_def, SymmKernel.testIntegral_def]
  have hEq :
      (fun q : Ω × Ω ↦ u q.1 * v q.2 * (Graphon.const μ p).toSymmKernel q.1 q.2) =
        fun q : Ω × Ω ↦ (p : ℝ) * (u q.1 * v q.2) := by
    ext q; rw [Graphon.coe_toSymmKernel, Graphon.const_apply]; ring
  rw [hEq, integral_const_mul, integral_prod _ (hu.mul_prod hv)]
  simp_rw [integral_const_mul, integral_mul_const]; ring

/-- Pullback of a graphon along a measure-preserving map preserves `meanFieldInteraction`. -/
theorem meanFieldInteraction_comap_of_measurePreserving (W : Graphon Ω₂ μ₂)
    {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂) {u v : Ω₂ → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    meanFieldInteraction (W.comap f hf.measurable μ₁) (u ∘ f) (v ∘ f) =
      meanFieldInteraction W u v := by
  rw [meanFieldInteraction_def, meanFieldInteraction_def,
    SymmKernel.testIntegral_def, SymmKernel.testIntegral_def]
  have hmap : (μ₁.prod μ₁).map (Prod.map f f) = μ₂.prod μ₂ := (hf.prod hf).map_eq
  have hmeas : AEStronglyMeasurable
      (fun p : Ω₂ × Ω₂ ↦ u p.1 * v p.2 * W.toSymmKernel p.1 p.2) (μ₂.prod μ₂) :=
    (((hu.comp measurable_fst).mul (hv.comp measurable_snd)).mul
      W.toSymmKernel.measurable).aestronglyMeasurable
  rw [← hmap, integral_map (hf.measurable.prodMap hf.measurable).aemeasurable (hmap.symm ▸ hmeas)]
  congr 1; ext p
  simp only [Function.comp_apply, Graphon.coe_toSymmKernel, Graphon.comap_apply]
  rfl

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {a b : ℝ} {f : α → ℝ} (hf : Measurable f)
    (hfab : ∀ x, f x ∈ Set.Icc a b) : Integrable f ν := by
  refine Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, (hfab x).1],
    by linarith [le_abs_self b, le_max_right |a| |b|, (hfab x).2]⟩

private lemma integral_uniformOn_univ {κ : Type*} [MeasurableSpace κ] [Fintype κ]
    [MeasurableSingletonClass κ] (f : κ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.uniformOn (Set.univ : Set κ)) =
      (∑ x : κ, f x) / (Fintype.card κ : ℝ) := by
  have hsingle : ∀ x : κ,
      (ProbabilityTheory.uniformOn (Set.univ : Set κ)).real {x} = (Fintype.card κ : ℝ)⁻¹ :=
    fun _ ↦ by simp [measureReal_def, ProbabilityTheory.uniformOn_univ, ENNReal.toReal_inv]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, hsingle]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Any pair of measurable `[-1, 1]`-valued profiles has interaction bounded in magnitude by `1`. -/
theorem abs_meanFieldInteraction_le_one (W : Graphon Ω μ) {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) (hv1 : ∀ y, v y ∈ Set.Icc (-1 : ℝ) 1) :
    |meanFieldInteraction W u v| ≤ 1 := by
  rw [meanFieldInteraction_def]
  have h1 := W.toSymmKernel.abs_testIntegral_le_integral_abs μ hu hv hu1 hv1
  have h2 : ∫ p, |W.toSymmKernel p.1 p.2| ∂(μ.prod μ) ≤ ∫ _ : Ω × Ω, (1 : ℝ) ∂(μ.prod μ) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const 1) (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [Graphon.coe_toSymmKernel, abs_of_nonneg (W.nonneg p.1 p.2)]
    exact W.le_one p.1 p.2
  have h3 : ∫ _ : Ω × Ω, (1 : ℝ) ∂(μ.prod μ) = 1 := by simp
  linarith

/-- For `[0, 1]`-valued measurable profiles, `|meanFieldInteraction W u v| ≤ cutNorm μ W`. -/
theorem abs_meanFieldInteraction_le_cutNorm (W : Graphon Ω μ) {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hv1 : ∀ y, v y ∈ Set.Icc (0 : ℝ) 1) :
    |meanFieldInteraction W u v| ≤ cutNorm μ W.toSymmKernel := by
  rw [meanFieldInteraction_def]
  exact abs_testIntegral_le_cutNorm μ W.toSymmKernel hu hv hu1 hv1

/-- For `[-1, 1]`-valued measurable profiles, `|meanFieldInteraction W u v| ≤ 4 * cutNorm μ W`. -/
theorem abs_meanFieldInteraction_le_four_mul_cutNorm (W : Graphon Ω μ) {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) (hv1 : ∀ y, v y ∈ Set.Icc (-1 : ℝ) 1) :
    |meanFieldInteraction W u v| ≤ 4 * cutNorm μ W.toSymmKernel := by
  rw [meanFieldInteraction_def]
  exact (abs_testIntegral_le_cutNormSigned μ W.toSymmKernel hu hv hu1 hv1).trans
    (cutNormSigned_le_four_mul_cutNorm μ W.toSymmKernel)

/-- The mean-field Ising energy of a profile `σ : Ω → ℝ` on a graphon `W` with coupling `J` and
external field `h`: `(J / 2) * meanFieldInteraction W σ σ + h * ∫ σ dμ`. -/
noncomputable def meanFieldIsingEnergy (W : Graphon Ω μ) (J h : ℝ) (σ : Ω → ℝ) : ℝ :=
  (J / 2) * meanFieldInteraction W σ σ + h * ∫ x, σ x ∂μ

/-- Definitional unfolding of `meanFieldIsingEnergy`. -/
theorem meanFieldIsingEnergy_def (W : Graphon Ω μ) (J h : ℝ) (σ : Ω → ℝ) :
    meanFieldIsingEnergy W J h σ =
      (J / 2) * meanFieldInteraction W σ σ + h * ∫ x, σ x ∂μ := by rfl

/-- Evaluation of `meanFieldIsingEnergy` on a constant profile. -/
theorem meanFieldIsingEnergy_const (W : Graphon Ω μ) (J h m : ℝ) :
    meanFieldIsingEnergy W J h (fun _ ↦ m) =
      (J / 2) * (m ^ 2 * W.toSymmKernel.rectIntegral μ Set.univ Set.univ) + h * m := by
  rw [meanFieldIsingEnergy_def, meanFieldInteraction_const]
  simp only [integral_const, probReal_univ, one_smul]; ring

/-- Uniform upper bound on `|meanFieldIsingEnergy W J h σ|` for measurable `[-1, 1]`-valued `σ`. -/
theorem abs_meanFieldIsingEnergy_le (W : Graphon Ω μ) (J h : ℝ) {σ : Ω → ℝ}
    (hσ : Measurable σ) (hσ1 : ∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1) :
    |meanFieldIsingEnergy W J h σ| ≤ |J| / 2 + |h| := by
  rw [meanFieldIsingEnergy_def]
  have hInt : |meanFieldInteraction W σ σ| ≤ 1 :=
    abs_meanFieldInteraction_le_one W hσ hσ hσ1 hσ1
  have hMag : |∫ x, σ x ∂μ| ≤ 1 := by
    calc |∫ x, σ x ∂μ|
        ≤ ∫ x, |σ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const 1)
          (Filter.Eventually.of_forall fun x ↦ abs_le.mpr (hσ1 x))
      _ = 1 := by simp
  calc |(J / 2) * meanFieldInteraction W σ σ + h * ∫ x, σ x ∂μ|
      ≤ |(J / 2) * meanFieldInteraction W σ σ| + |h * ∫ x, σ x ∂μ| := abs_add_le _ _
    _ = |J / 2| * |meanFieldInteraction W σ σ| + |h| * |∫ x, σ x ∂μ| := by rw [abs_mul, abs_mul]
    _ ≤ |J / 2| * 1 + |h| * 1 := by gcongr
    _ = |J| / 2 + |h| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- Variational supremum of the mean-field Ising energy over all measurable `[-1, 1]`-valued
spin profiles. -/
noncomputable def meanFieldIsingSupEnergy (W : Graphon Ω μ) (J h : ℝ) : ℝ :=
  ⨆ (σ : Ω → ℝ) (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1),
    meanFieldIsingEnergy W J h σ

/-- Definitional unfolding of `meanFieldIsingSupEnergy`. -/
theorem meanFieldIsingSupEnergy_def (W : Graphon Ω μ) (J h : ℝ) :
    meanFieldIsingSupEnergy W J h =
      ⨆ (σ : Ω → ℝ) (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1),
        meanFieldIsingEnergy W J h σ := by rfl

/-- Variational supremum of the mean-field energy over all measurable `[0, 1]`-valued voter
opinion profiles. -/
noncomputable def meanFieldVoterSupEnergy (W : Graphon Ω μ) (J h : ℝ) : ℝ :=
  ⨆ (σ : Ω → ℝ) (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1),
    meanFieldIsingEnergy W J h σ

/-- Definitional unfolding of `meanFieldVoterSupEnergy`. -/
theorem meanFieldVoterSupEnergy_def (W : Graphon Ω μ) (J h : ℝ) :
    meanFieldVoterSupEnergy W J h =
      ⨆ (σ : Ω → ℝ) (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1),
        meanFieldIsingEnergy W J h σ := by rfl

private lemma bddAbove_meanFieldSup_Icc (W : Graphon Ω μ) (J h a b : ℝ)
    (ha : -1 ≤ a) (hb : b ≤ 1) :
    BddAbove (Set.range fun σ : Ω → ℝ ↦
      ⨆ (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc a b), meanFieldIsingEnergy W J h σ) := by
  refine ⟨max (|J| / 2 + |h|) 0, ?_⟩
  rintro _ ⟨σ, rfl⟩; dsimp only
  by_cases hσ : Measurable σ
  · rw [ciSup_pos hσ]
    by_cases h1 : ∀ x, σ x ∈ Set.Icc a b
    · rw [ciSup_pos h1]
      have h1' : ∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1 :=
        fun x ↦ ⟨ha.trans (h1 x).1, (h1 x).2.trans hb⟩
      exact (le_abs_self _).trans
        ((abs_meanFieldIsingEnergy_le W J h hσ h1').trans (le_max_left _ _))
    · rw [ciSup_neg h1, Real.sSup_empty]; exact le_max_right _ _
  · rw [ciSup_neg hσ, Real.sSup_empty]; exact le_max_right _ _

private lemma iSup_meanFieldIsingEnergy_le_of_Icc (W : Graphon Ω μ) (J h a b C : ℝ)
    (ha0 : a ≤ 0) (h0b : 0 ≤ b)
    (hC : ∀ σ : Ω → ℝ, Measurable σ → (∀ x, σ x ∈ Set.Icc a b) →
      meanFieldIsingEnergy W J h σ ≤ C) :
    (⨆ (σ : Ω → ℝ) (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc a b),
      meanFieldIsingEnergy W J h σ) ≤ C := by
  have h0 : 0 ≤ C := by
    have hzero := hC (fun _ ↦ 0) measurable_const (fun _ ↦ ⟨ha0, h0b⟩)
    have heq : meanFieldIsingEnergy W J h (fun _ ↦ 0) = 0 := by
      rw [meanFieldIsingEnergy_const]; ring
    linarith
  refine ciSup_le fun σ ↦ ?_
  by_cases hσ : Measurable σ
  · rw [ciSup_pos hσ]
    by_cases h1 : ∀ x, σ x ∈ Set.Icc a b
    · rw [ciSup_pos h1]; exact hC σ hσ h1
    · rw [ciSup_neg h1, Real.sSup_empty]; exact h0
  · rw [ciSup_neg hσ, Real.sSup_empty]; exact h0

/-- Any measurable `[-1, 1]`-valued spin profile bounds `meanFieldIsingSupEnergy` from below. -/
theorem le_meanFieldIsingSupEnergy (W : Graphon Ω μ) (J h : ℝ) {σ : Ω → ℝ}
    (hσ : Measurable σ) (hσ1 : ∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1) :
    meanFieldIsingEnergy W J h σ ≤ meanFieldIsingSupEnergy W J h := by
  rw [meanFieldIsingSupEnergy_def]
  have h1 : meanFieldIsingEnergy W J h σ =
      ⨆ (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1),
        meanFieldIsingEnergy W J h σ := by rw [ciSup_pos hσ, ciSup_pos hσ1]
  rw [h1]
  exact le_ciSup (bddAbove_meanFieldSup_Icc W J h (-1) 1 le_rfl le_rfl) σ

/-- An upper bound holding on all measurable `[-1, 1]`-valued profiles bounds
`meanFieldIsingSupEnergy` from above. -/
theorem meanFieldIsingSupEnergy_le (W : Graphon Ω μ) (J h C : ℝ)
    (hC : ∀ σ : Ω → ℝ, Measurable σ → (∀ x, σ x ∈ Set.Icc (-1 : ℝ) 1) →
      meanFieldIsingEnergy W J h σ ≤ C) :
    meanFieldIsingSupEnergy W J h ≤ C :=
  iSup_meanFieldIsingEnergy_le_of_Icc W J h (-1) 1 C (by norm_num) (by norm_num) hC

/-- Any measurable `[0, 1]`-valued voter profile bounds `meanFieldVoterSupEnergy` from below. -/
theorem le_meanFieldVoterSupEnergy (W : Graphon Ω μ) (J h : ℝ) {σ : Ω → ℝ}
    (hσ : Measurable σ) (hσ1 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) :
    meanFieldIsingEnergy W J h σ ≤ meanFieldVoterSupEnergy W J h := by
  rw [meanFieldVoterSupEnergy_def]
  have h1 : meanFieldIsingEnergy W J h σ =
      ⨆ (_ : Measurable σ) (_ : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1),
        meanFieldIsingEnergy W J h σ := by rw [ciSup_pos hσ, ciSup_pos hσ1]
  rw [h1]
  exact le_ciSup (bddAbove_meanFieldSup_Icc W J h 0 1 (by norm_num) le_rfl) σ

/-- An upper bound holding on all measurable `[0, 1]`-valued voter profiles bounds
`meanFieldVoterSupEnergy` from above. -/
theorem meanFieldVoterSupEnergy_le (W : Graphon Ω μ) (J h C : ℝ)
    (hC : ∀ σ : Ω → ℝ, Measurable σ → (∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) →
      meanFieldIsingEnergy W J h σ ≤ C) :
    meanFieldVoterSupEnergy W J h ≤ C :=
  iSup_meanFieldIsingEnergy_le_of_Icc W J h 0 1 C le_rfl (by norm_num) hC

/-- Voter supremum energy over `[0, 1]`-valued profiles is bounded above by Ising supremum energy
over `[-1, 1]`-valued profiles. -/
theorem meanFieldVoterSupEnergy_le_meanFieldIsingSupEnergy (W : Graphon Ω μ) (J h : ℝ) :
    meanFieldVoterSupEnergy W J h ≤ meanFieldIsingSupEnergy W J h :=
  meanFieldVoterSupEnergy_le W J h _ fun σ hσ hσ1 ↦
    le_meanFieldIsingSupEnergy W J h hσ fun x ↦ ⟨by linarith [(hσ1 x).1], (hσ1 x).2⟩

/-- Evaluation of `meanFieldInteraction` for a matrix-generated graphon on a finite space with
uniform measure. -/
theorem meanFieldInteraction_ofMatrix_uniformOn {κ : Type*} [MeasurableSpace κ] [Fintype κ]
    [Nonempty κ] [MeasurableSingletonClass κ]
    (b : κ → κ → Set.Icc (0 : ℝ) 1) (hb : ∀ i j, b i j = b j i) (u v : κ → ℝ) :
    meanFieldInteraction
      (Graphon.ofMatrix (ProbabilityTheory.uniformOn (Set.univ : Set κ)) b hb) u v =
      (∑ i : κ, ∑ j : κ, u i * v j * (b i j : ℝ)) / (Fintype.card κ : ℝ) ^ 2 := by
  let ν : Measure κ := ProbabilityTheory.uniformOn (Set.univ : Set κ)
  rw [meanFieldInteraction_def, SymmKernel.testIntegral_def]
  have hEq :
      (fun p : κ × κ ↦ u p.1 * v p.2 * (Graphon.ofMatrix ν b hb).toSymmKernel p.1 p.2) =
        fun p : κ × κ ↦ u p.1 * v p.2 * (b p.1 p.2 : ℝ) := by
    ext p; rw [Graphon.coe_toSymmKernel, Graphon.ofMatrix_apply]
  rw [hEq, integral_prod _ Integrable.of_finite]
  simp_rw [integral_uniformOn_univ]
  rw [← Finset.sum_div, div_div, sq]

end MeanFieldEnergies

/-! ### Section 2: Coupling Projection, `cutDist` Energy Difference, and Lipschitz Continuity -/

section CouplingAndCutDist

variable {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
variable {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]

omit [IsProbabilityMeasure μ₂] in
private lemma meanFieldInteraction_eq_comap_fst {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (U : Graphon Ω₁ μ₁) {u v : Ω₁ → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    meanFieldInteraction U u v =
      (U.toSymmKernel.comap Prod.fst measurable_fst π).testIntegral π
        (u ∘ Prod.fst) (v ∘ Prod.fst) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h := meanFieldInteraction_comap_of_measurePreserving U hπ.measurePreserving_fst hu hv
  rw [meanFieldInteraction_def, Graphon.toSymmKernel_comap] at h
  exact h.symm

omit [IsProbabilityMeasure μ₁] in
private lemma meanFieldInteraction_eq_comap_snd {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (W : Graphon Ω₂ μ₂) {u v : Ω₂ → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    meanFieldInteraction W u v =
      (W.toSymmKernel.comap Prod.snd measurable_snd π).testIntegral π
        (u ∘ Prod.snd) (v ∘ Prod.snd) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure_of_right
  have h := meanFieldInteraction_comap_of_measurePreserving W hπ.measurePreserving_snd hu hv
  rw [meanFieldInteraction_def, Graphon.toSymmKernel_comap] at h
  exact h.symm

omit [IsProbabilityMeasure μ₂] in
/-- Conditional-expectation projection of a bounded measurable profile `σ₁ : Ω₁ → [a, b]` along
any coupling `π` of `μ₁` and `μ₂`. -/
private lemma exists_condExp_profile_projection {a b : ℝ} (hab : a ≤ b)
    {π : Measure (Ω₁ × Ω₂)} (hπ : TauCeti.IsCoupling π μ₁ μ₂)
    {σ₁ : Ω₁ → ℝ} (hσ₁ : Measurable σ₁) (hσ₁_ab : ∀ x, σ₁ x ∈ Set.Icc a b) :
    ∃ σ₂ : Ω₂ → ℝ, Measurable σ₂ ∧ (∀ y, σ₂ y ∈ Set.Icc a b) ∧
      (∀ (ψ : Ω₂ → ℝ), Measurable ψ → (∃ C, ∀ y, |ψ y| ≤ C) →
        ∫ p, σ₁ p.1 * ψ p.2 ∂π = ∫ y, σ₂ y * ψ y ∂μ₂) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hmSnd : m₂.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂) ≤ Prod.instMeasurableSpace :=
    measurable_snd.comap_le
  have : IsFiniteMeasure (π.trim hmSnd) := isFiniteMeasure_trim hmSnd
  let f : Ω₁ × Ω₂ → ℝ := σ₁ ∘ Prod.fst
  have hf_meas : Measurable f := hσ₁.comp measurable_fst
  have hf_ab : ∀ p, f p ∈ Set.Icc a b := fun p ↦ hσ₁_ab p.1
  have hf_int : Integrable f π := integrable_of_mem_Icc hf_meas hf_ab
  obtain ⟨h, hh_sm, hh_eq⟩ :=
    (stronglyMeasurable_condExp (m := m₂.comap Prod.snd) (μ := π)
      (f := f)).exists_eq_measurable_comp
  let σ₂ : Ω₂ → ℝ := fun y ↦ max a (min b (h y))
  have hσ₂_meas : Measurable σ₂ := measurable_const.max (measurable_const.min hh_sm.measurable)
  have hσ₂_ab : ∀ y, σ₂ y ∈ Set.Icc a b := fun y ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have ha_le : (fun _ : Ω₁ × Ω₂ ↦ a) ≤ᵐ[π] π[f | m₂.comap Prod.snd] := by
    rw [← condExp_const (μ := π) hmSnd a]
    exact condExp_mono (integrable_const a) hf_int (Filter.Eventually.of_forall fun p ↦ (hf_ab p).1)
  have hle_b : π[f | m₂.comap Prod.snd] ≤ᵐ[π] (fun _ : Ω₁ × Ω₂ ↦ b) := by
    rw [← condExp_const (μ := π) hmSnd b]
    exact condExp_mono hf_int (integrable_const b) (Filter.Eventually.of_forall fun p ↦ (hf_ab p).2)
  have hσ₂_ae : (fun p : Ω₁ × Ω₂ ↦ σ₂ p.2) =ᵐ[π] π[f | m₂.comap Prod.snd] := by
    filter_upwards [ha_le, hle_b] with p hpa hpb
    have hh_p : (π[f | m₂.comap Prod.snd]) p = h p.2 := congrFun hh_eq p
    rw [hh_p] at hpa hpb ⊢
    simp only [σ₂, min_eq_right hpb, max_eq_right hpa]
  refine ⟨σ₂, hσ₂_meas, hσ₂_ab, fun ψ hψ ⟨C, hψC⟩ ↦ ?_⟩
  have hψ_sm : StronglyMeasurable[m₂.comap Prod.snd] (fun p : Ω₁ × Ω₂ ↦ ψ p.2) :=
    hψ.stronglyMeasurable.comp_measurable (comap_measurable Prod.snd)
  have hprod_int : Integrable (fun p : Ω₁ × Ω₂ ↦ f p * ψ p.2) π := by
    refine Integrable.of_bound (hf_meas.mul (hψ.comp measurable_snd)).aestronglyMeasurable
      (max |a| |b| * max C 0) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hfp : |f p| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, (hf_ab p).1],
       by linarith [le_abs_self b, le_max_right |a| |b|, (hf_ab p).2]⟩
    exact mul_le_mul hfp ((hψC p.2).trans (le_max_left _ _))
      (abs_nonneg _) (le_trans (abs_nonneg a) (le_max_left _ _))
  have hpull := condExp_mul_of_stronglyMeasurable_right hψ_sm hprod_int hf_int
  calc ∫ p, σ₁ p.1 * ψ p.2 ∂π
      = ∫ p, π[f * (fun q : Ω₁ × Ω₂ ↦ ψ q.2) | m₂.comap Prod.snd] p ∂π :=
          (integral_condExp hmSnd).symm
    _ = ∫ p, π[f | m₂.comap Prod.snd] p * ψ p.2 ∂π := integral_congr_ae hpull
    _ = ∫ p, σ₂ p.2 * ψ p.2 ∂π :=
        integral_congr_ae (hσ₂_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    _ = ∫ y, σ₂ y * ψ y ∂μ₂ := hπ.integral_comp_snd (hσ₂_meas.mul hψ).aestronglyMeasurable

private lemma exists_condExp_profile_projection_graphon {a b : ℝ} (hab : a ≤ b)
    (ha1 : -1 ≤ a) (hb1 : b ≤ 1)
    {π : Measure (Ω₁ × Ω₂)} (hπ : TauCeti.IsCoupling π μ₁ μ₂)
    (W : Graphon Ω₂ μ₂) {σ₁ : Ω₁ → ℝ}
    (hσ₁ : Measurable σ₁) (hσ₁_ab : ∀ x, σ₁ x ∈ Set.Icc a b) :
    ∃ σ₂ : Ω₂ → ℝ, Measurable σ₂ ∧ (∀ y, σ₂ y ∈ Set.Icc a b) ∧
      (∫ y, σ₂ y ∂μ₂ = ∫ x, σ₁ x ∂μ₁) ∧
      meanFieldInteraction W σ₂ σ₂ =
        (W.toSymmKernel.comap Prod.snd measurable_snd π).testIntegral π
          (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨σ₂, hσ₂_meas, hσ₂_ab, hproj⟩ := exists_condExp_profile_projection hab hπ hσ₁ hσ₁_ab
  refine ⟨σ₂, hσ₂_meas, hσ₂_ab, ?_, ?_⟩
  · have hconst := hproj (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩
    have hfst : ∫ p, σ₁ p.1 ∂π = ∫ x, σ₁ x ∂μ₁ := hπ.integral_comp_fst hσ₁.aestronglyMeasurable
    simpa [mul_one, hfst] using hconst.symm
  · have hσ₁_unit : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1 :=
      fun x ↦ ⟨ha1.trans (hσ₁_ab x).1, (hσ₁_ab x).2.trans hb1⟩
    have hσ₂_unit : ∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨ha1.trans (hσ₂_ab y).1, (hσ₂_ab y).2.trans hb1⟩
    have hK_int := (W.toSymmKernel.comap Prod.snd measurable_snd π).integrable_testIntegrand π
      (hσ₁.comp measurable_fst) (hσ₁.comp measurable_fst)
      (fun p ↦ hσ₁_unit p.1) (fun p ↦ hσ₁_unit p.1)
    have hW_int := W.toSymmKernel.integrable_testIntegrand μ₂ hσ₂_meas hσ₂_meas hσ₂_unit hσ₂_unit
    have hinner : ∀ y₁ : Ω₂,
        ∫ p₂, σ₁ p₂.1 * W.toSymmKernel y₁ p₂.2 ∂π = W.toSymmKernel.partialIntegral μ₂ σ₂ y₁ :=
      fun y₁ ↦ by
        rw [SymmKernel.partialIntegral_def]
        exact hproj (fun y₂ ↦ W.toSymmKernel y₁ y₂)
          (W.toSymmKernel.measurable.comp (measurable_const.prodMk measurable_id))
          ⟨1, fun y₂ ↦ by rw [Graphon.coe_toSymmKernel,
            abs_of_nonneg (W.nonneg _ _)]; exact W.le_one _ _⟩
    have hphi_bdd : ∃ C, ∀ y₁, |W.toSymmKernel.partialIntegral μ₂ σ₂ y₁| ≤ C := by
      refine ⟨1, fun y₁ ↦ ?_⟩
      rw [SymmKernel.partialIntegral_def]
      calc |∫ y₂, σ₂ y₂ * W.toSymmKernel y₁ y₂ ∂μ₂|
          ≤ ∫ y₂, |σ₂ y₂ * W.toSymmKernel y₁ y₂| ∂μ₂ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω₂, (1 : ℝ) ∂μ₂ := integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const 1)
            (Filter.Eventually.of_forall fun y₂ ↦ by
              dsimp only; rw [abs_mul, Graphon.coe_toSymmKernel, abs_of_nonneg (W.nonneg y₁ y₂)]
              have h1 : |σ₂ y₂| ≤ 1 := abs_le.mpr (hσ₂_unit y₂)
              nlinarith [abs_nonneg (σ₂ y₂), W.nonneg y₁ y₂, W.le_one y₁ y₂])
        _ = 1 := by simp
    symm
    rw [SymmKernel.testIntegral_def, integral_prod _ hK_int]
    have hstep1 :
        ∫ p₁, (∫ p₂, (σ₁ ∘ Prod.fst) p₁ * (σ₁ ∘ Prod.fst) p₂ *
          (W.toSymmKernel.comap Prod.snd measurable_snd π) p₁ p₂ ∂π) ∂π =
          ∫ p₁, σ₁ p₁.1 * W.toSymmKernel.partialIntegral μ₂ σ₂ p₁.2 ∂π := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
      dsimp only
      have hfac :
          (fun p₂ : Ω₁ × Ω₂ ↦ (σ₁ ∘ Prod.fst) p₁ * (σ₁ ∘ Prod.fst) p₂ *
            (W.toSymmKernel.comap Prod.snd measurable_snd π) p₁ p₂) =
            fun p₂ : Ω₁ × Ω₂ ↦ σ₁ p₁.1 * (σ₁ p₂.1 * W.toSymmKernel p₁.2 p₂.2) := by
        ext p₂; simp only [Function.comp_apply, SymmKernel.comap_apply]; ring
      rw [hfac, integral_const_mul, hinner p₁.2]
    rw [hstep1, hproj _ (W.toSymmKernel.measurable_partialIntegral μ₂ hσ₂_meas) hphi_bdd,
      ← W.toSymmKernel.testIntegral_eq_integral_partialIntegral μ₂ hW_int, meanFieldInteraction_def]

private lemma testIntegral_overlayDiff_eq {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    {f : Ω₁ × Ω₂ → ℝ} (hf : Measurable f) (hf1 : ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1) :
    (U.toSymmKernel.comap Prod.fst measurable_fst π).testIntegral π f f -
      (W.toSymmKernel.comap Prod.snd measurable_snd π).testIntegral π f f =
      (overlayDiff U W π).testIntegral π f f := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rw [SymmKernel.testIntegral_def, SymmKernel.testIntegral_def, SymmKernel.testIntegral_def,
    ← integral_sub
      ((U.toSymmKernel.comap Prod.fst measurable_fst π).integrable_testIntegrand π hf hf hf1 hf1)
      ((W.toSymmKernel.comap Prod.snd measurable_snd π).integrable_testIntegrand π hf hf hf1 hf1)]
  congr 1; ext p
  rw [SymmKernel.comap_apply, SymmKernel.comap_apply, overlayDiff_apply,
    Graphon.coe_toSymmKernel, Graphon.coe_toSymmKernel]; ring

private lemma abs_testIntegral_comap_snd_sub_le {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (W : Graphon Ω₂ μ₂)
    {σ₁ : Ω₁ → ℝ} {σ₂ : Ω₂ → ℝ} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1) (hσ₂1 : ∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1) :
    |(W.toSymmKernel.comap Prod.snd measurable_snd π).testIntegral π
        (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst) -
      (W.toSymmKernel.comap Prod.snd measurable_snd π).testIntegral π
        (σ₂ ∘ Prod.snd) (σ₂ ∘ Prod.snd)| ≤
      2 * ∫ p, |σ₁ p.1 - σ₂ p.2| ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let f₁ : Ω₁ × Ω₂ → ℝ := σ₁ ∘ Prod.fst
  let f₂ : Ω₁ × Ω₂ → ℝ := σ₂ ∘ Prod.snd
  have hf₁ : Measurable f₁ := hσ₁.comp measurable_fst
  have hf₂ : Measurable f₂ := hσ₂.comp measurable_snd
  have hf₁1 : ∀ p, f₁ p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦ hσ₁1 p.1
  have hf₂1 : ∀ p, f₂ p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦ hσ₂1 p.2
  let KW := W.toSymmKernel.comap Prod.snd measurable_snd π
  rw [SymmKernel.testIntegral_def, SymmKernel.testIntegral_def,
    ← integral_sub (KW.integrable_testIntegrand π hf₁ hf₁ hf₁1 hf₁1)
      (KW.integrable_testIntegrand π hf₂ hf₂ hf₂1 hf₂1)]
  have hdiff_int : Integrable (fun p : Ω₁ × Ω₂ ↦ |σ₁ p.1 - σ₂ p.2|) π :=
    ((integrable_of_mem_Icc hf₁ hf₁1).sub (integrable_of_mem_Icc hf₂ hf₂1)).abs
  have hdom_int : Integrable (fun q : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
      |σ₁ q.1.1 - σ₂ q.1.2| + |σ₁ q.2.1 - σ₂ q.2.2|) (π.prod π) :=
    (hdiff_int.comp_fst (ν := π)).add (hdiff_int.comp_snd (μ := π))
  calc |∫ q, (f₁ q.1 * f₁ q.2 * KW q.1 q.2 - f₂ q.1 * f₂ q.2 * KW q.1 q.2) ∂(π.prod π)|
      ≤ ∫ q, |f₁ q.1 * f₁ q.2 * KW q.1 q.2 - f₂ q.1 * f₂ q.2 * KW q.1 q.2| ∂(π.prod π) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q, (|σ₁ q.1.1 - σ₂ q.1.2| + |σ₁ q.2.1 - σ₂ q.2.2|) ∂(π.prod π) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hdom_int (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp only
        have hfact : f₁ q.1 * f₁ q.2 * KW q.1 q.2 - f₂ q.1 * f₂ q.2 * KW q.1 q.2 =
            ((f₁ q.1 - f₂ q.1) * f₁ q.2 + f₂ q.1 * (f₁ q.2 - f₂ q.2)) * KW q.1 q.2 := by ring
        rw [hfact, abs_mul]
        have hKW : |KW q.1 q.2| ≤ 1 := by
          simp only [KW, SymmKernel.comap_apply, Graphon.coe_toSymmKernel]
          rw [abs_of_nonneg (W.nonneg _ _)]; exact W.le_one _ _
        have h1 : |f₁ q.2| ≤ 1 := abs_le.mpr (hf₁1 q.2)
        have h2 : |f₂ q.1| ≤ 1 := abs_le.mpr (hf₂1 q.1)
        have htri : |(f₁ q.1 - f₂ q.1) * f₁ q.2 + f₂ q.1 * (f₁ q.2 - f₂ q.2)| ≤
            |f₁ q.1 - f₂ q.1| + |f₁ q.2 - f₂ q.2| := by
          calc |(f₁ q.1 - f₂ q.1) * f₁ q.2 + f₂ q.1 * (f₁ q.2 - f₂ q.2)|
              ≤ |(f₁ q.1 - f₂ q.1) * f₁ q.2| + |f₂ q.1 * (f₁ q.2 - f₂ q.2)| := abs_add_le _ _
            _ = |f₁ q.1 - f₂ q.1| * |f₁ q.2| + |f₂ q.1| * |f₁ q.2 - f₂ q.2| := by
                rw [abs_mul, abs_mul]
            _ ≤ |f₁ q.1 - f₂ q.1| * 1 + 1 * |f₁ q.2 - f₂ q.2| := by gcongr
            _ = |f₁ q.1 - f₂ q.1| + |f₁ q.2 - f₂ q.2| := by ring
        simpa [f₁, f₂] using mul_le_mul htri hKW (abs_nonneg _) (by positivity)
    _ = (∫ q : (Ω₁ × Ω₂) × (Ω₁ × Ω₂), |σ₁ q.1.1 - σ₂ q.1.2| ∂(π.prod π)) +
          (∫ q : (Ω₁ × Ω₂) × (Ω₁ × Ω₂), |σ₁ q.2.1 - σ₂ q.2.2| ∂(π.prod π)) :=
        integral_add (hdiff_int.comp_fst (ν := π)) (hdiff_int.comp_snd (μ := π))
    _ = 2 * ∫ p, |σ₁ p.1 - σ₂ p.2| ∂π := by
        rw [integral_prod _ (hdiff_int.comp_fst (ν := π)),
          integral_prod _ (hdiff_int.comp_snd (μ := π))]; simp; ring

private lemma coupling_energyDiff_of_overlayBound {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    {σ₁ : Ω₁ → ℝ} {σ₂ : Ω₂ → ℝ} {C : ℝ} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1) (hσ₂1 : ∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1)
    (hC : |(overlayDiff U W π).testIntegral π (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst)| ≤ C) :
    |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂| ≤
      C + 2 * ∫ p, |σ₁ p.1 - σ₂ p.2| ∂π := by
  let f₁ : Ω₁ × Ω₂ → ℝ := σ₁ ∘ Prod.fst
  let KW := W.toSymmKernel.comap Prod.snd measurable_snd π
  rw [meanFieldInteraction_eq_comap_fst hπ U hσ₁ hσ₁,
    meanFieldInteraction_eq_comap_snd hπ W hσ₂ hσ₂]
  have hsplit :
      (U.toSymmKernel.comap Prod.fst measurable_fst π).testIntegral π f₁ f₁ -
        KW.testIntegral π (σ₂ ∘ Prod.snd) (σ₂ ∘ Prod.snd) =
        ((U.toSymmKernel.comap Prod.fst measurable_fst π).testIntegral π f₁ f₁ -
          KW.testIntegral π f₁ f₁) +
          (KW.testIntegral π f₁ f₁ - KW.testIntegral π (σ₂ ∘ Prod.snd) (σ₂ ∘ Prod.snd)) := by ring
  rw [hsplit, testIntegral_overlayDiff_eq hπ U W (hσ₁.comp measurable_fst) (fun p ↦ hσ₁1 p.1)]
  exact (abs_add_le _ _).trans
    (add_le_add hC (abs_testIntegral_comap_snd_sub_le hπ W hσ₁ hσ₂ hσ₁1 hσ₂1))

/-- Coupling-level comparison between quadratic interaction energies of two `[-1, 1]`-valued
measurable profiles on two graphons. -/
theorem coupling_unitBound_energyDiff {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    {σ₁ : Ω₁ → ℝ} {σ₂ : Ω₂ → ℝ} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1) (hσ₂1 : ∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1) :
    |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂| ≤
      4 * @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π) +
        2 * ∫ p, |σ₁ p.1 - σ₂ p.2| ∂π :=
  coupling_energyDiff_of_overlayBound hπ U W hσ₁ hσ₂ hσ₁1 hσ₂1 <|
    (@abs_testIntegral_le_cutNormSigned _ _ π hπ.isFiniteMeasure (overlayDiff U W π)
      (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst) (hσ₁.comp measurable_fst) (hσ₁.comp measurable_fst)
      (fun p ↦ hσ₁1 p.1) (fun p ↦ hσ₁1 p.1)).trans
      (@cutNormSigned_le_four_mul_cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π))

/-- Coupling-level comparison for `[0, 1]`-valued voter profiles (sharper `1 * cutNorm` factor). -/
theorem coupling_voter_energyDiff {π : Measure (Ω₁ × Ω₂)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    {σ₁ : Ω₁ → ℝ} {σ₂ : Ω₂ → ℝ} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (0 : ℝ) 1) (hσ₂1 : ∀ y, σ₂ y ∈ Set.Icc (0 : ℝ) 1) :
    |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂| ≤
      @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π) +
        2 * ∫ p, |σ₁ p.1 - σ₂ p.2| ∂π :=
  coupling_energyDiff_of_overlayBound hπ U W hσ₁ hσ₂
    (fun x ↦ ⟨by linarith [(hσ₁1 x).1], (hσ₁1 x).2⟩)
    (fun y ↦ ⟨by linarith [(hσ₂1 y).1], (hσ₂1 y).2⟩) <|
    @abs_testIntegral_le_cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π)
      (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst) (hσ₁.comp measurable_fst) (hσ₁.comp measurable_fst)
      (fun p ↦ hσ₁1 p.1) (fun p ↦ hσ₁1 p.1)

/-- Transfer of any measurable `[-1, 1]`-valued spin profile `σ₁` on `U` to a measurable
`[-1, 1]`-valued spin profile `σ₂` on `W` with identical magnetization and quadratic interaction
energy within `4 * cutDist U W + ε`. -/
theorem cutDist_symm_unitBound_energyDiff (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    {σ₁ : Ω₁ → ℝ} (hσ₁ : Measurable σ₁) (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₂ : Ω₂ → ℝ, Measurable σ₂ ∧ (∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∫ y, σ₂ y ∂μ₂ = ∫ x, σ₁ x ∂μ₁) ∧
      |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂| <
        4 * cutDist U W + ε := by
  obtain ⟨π, hπ, hcut⟩ :=
    exists_isCoupling_cutNorm_lt U W (by linarith : cutDist U W < cutDist U W + ε / 4)
  obtain ⟨σ₂, hσ₂, hσ₂1, hmag, hint⟩ :=
    exists_condExp_profile_projection_graphon (by norm_num : (-1 : ℝ) ≤ 1)
      le_rfl le_rfl hπ W hσ₁ hσ₁1
  refine ⟨σ₂, hσ₂, hσ₂1, hmag, ?_⟩
  rw [meanFieldInteraction_eq_comap_fst hπ U hσ₁ hσ₁, hint,
    testIntegral_overlayDiff_eq hπ U W (hσ₁.comp measurable_fst) (fun p ↦ hσ₁1 p.1)]
  have hbound :
      |(overlayDiff U W π).testIntegral π (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst)| ≤
        4 * @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π) :=
    (@abs_testIntegral_le_cutNormSigned _ _ π hπ.isFiniteMeasure (overlayDiff U W π)
      (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst) (hσ₁.comp measurable_fst) (hσ₁.comp measurable_fst)
      (fun p ↦ hσ₁1 p.1) (fun p ↦ hσ₁1 p.1)).trans
      (@cutNormSigned_le_four_mul_cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π))
  linarith

/-- Voter (`[0, 1]`-valued) transfer lemma with sharper `1 * cutDist U W + ε` interaction bound. -/
theorem cutDist_voter_unitBound_energyDiff (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    {σ₁ : Ω₁ → ℝ} (hσ₁ : Measurable σ₁) (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₂ : Ω₂ → ℝ, Measurable σ₂ ∧ (∀ y, σ₂ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ y, σ₂ y ∂μ₂ = ∫ x, σ₁ x ∂μ₁) ∧
      |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂| <
        cutDist U W + ε := by
  obtain ⟨π, hπ, hcut⟩ :=
    exists_isCoupling_cutNorm_lt U W (by linarith : cutDist U W < cutDist U W + ε)
  obtain ⟨σ₂, hσ₂, hσ₂1, hmag, hint⟩ :=
    exists_condExp_profile_projection_graphon (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (-1 : ℝ) ≤ 0) le_rfl hπ W hσ₁ hσ₁1
  refine ⟨σ₂, hσ₂, hσ₂1, hmag, ?_⟩
  have hσ₁_unit : ∀ p : Ω₁ × Ω₂, (σ₁ ∘ Prod.fst) p ∈ Set.Icc (-1 : ℝ) 1 :=
    fun p ↦ ⟨by have := (hσ₁1 p.1).1; dsimp only [Function.comp_apply]; linarith, (hσ₁1 p.1).2⟩
  rw [meanFieldInteraction_eq_comap_fst hπ U hσ₁ hσ₁, hint,
    testIntegral_overlayDiff_eq hπ U W (hσ₁.comp measurable_fst) hσ₁_unit]
  have hbound :
      |(overlayDiff U W π).testIntegral π (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst)| ≤
        @cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π) :=
    @abs_testIntegral_le_cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π)
      (σ₁ ∘ Prod.fst) (σ₁ ∘ Prod.fst) (hσ₁.comp measurable_fst) (hσ₁.comp measurable_fst)
      (fun p ↦ hσ₁1 p.1) (fun p ↦ hσ₁1 p.1)
  linarith

/-- Transfer of mean-field Ising energy with preserved magnetization and error
`< 2 * |J| * cutDist U W + ε`. -/
theorem cutDist_meanFieldIsingEnergy_transfer (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    (J h : ℝ) {σ₁ : Ω₁ → ℝ} (hσ₁ : Measurable σ₁) (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₂ : Ω₂ → ℝ, Measurable σ₂ ∧ (∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∫ y, σ₂ y ∂μ₂ = ∫ x, σ₁ x ∂μ₁) ∧
      |meanFieldIsingEnergy U J h σ₁ - meanFieldIsingEnergy W J h σ₂| <
        2 * |J| * cutDist U W + ε := by
  by_cases hJ : J = 0
  · subst hJ
    obtain ⟨σ₂, hσ₂, hσ₂1, hmag, _⟩ := cutDist_symm_unitBound_energyDiff U W hσ₁ hσ₁1 hε
    refine ⟨σ₂, hσ₂, hσ₂1, hmag, ?_⟩
    rw [meanFieldIsingEnergy_def, meanFieldIsingEnergy_def, hmag]; simpa using hε
  · have hJpos : 0 < |J| := abs_pos.mpr hJ
    obtain ⟨σ₂, hσ₂, hσ₂1, hmag, hdiff⟩ :=
      cutDist_symm_unitBound_energyDiff U W hσ₁ hσ₁1 (by positivity : 0 < 2 * ε / |J|)
    refine ⟨σ₂, hσ₂, hσ₂1, hmag, ?_⟩
    have heq :
        meanFieldIsingEnergy U J h σ₁ - meanFieldIsingEnergy W J h σ₂ =
          (J / 2) * (meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂) := by
      rw [meanFieldIsingEnergy_def, meanFieldIsingEnergy_def, hmag]; ring
    rw [heq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_lt_mul_of_pos_left hdiff (by positivity : (0 : ℝ) < |J| / 2)
    have hsimp : (|J| / 2) * (4 * cutDist U W + 2 * ε / |J|) = 2 * |J| * cutDist U W + ε := by
      field_simp [hJpos.ne']; ring
    linarith

/-- Global a priori bounds: any two unit-bounded profiles differ in interaction by at most `2`,
while `cutDist U W ∈ [0, 1]`. -/
theorem abs_meanFieldInteraction_sub_le_two_and_cutDist_bounds (U : Graphon Ω₁ μ₁)
    (W : Graphon Ω₂ μ₂) {σ₁ : Ω₁ → ℝ} {σ₂ : Ω₂ → ℝ}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (hσ₁1 : ∀ x, σ₁ x ∈ Set.Icc (-1 : ℝ) 1) (hσ₂1 : ∀ y, σ₂ y ∈ Set.Icc (-1 : ℝ) 1) :
    |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂| ≤ 2 ∧
      0 ≤ cutDist U W ∧ cutDist U W ≤ 1 := by
  refine ⟨?_, cutDist_nonneg U W, cutDist_le_one U W⟩
  calc |meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂|
      ≤ |meanFieldInteraction U σ₁ σ₁| + |meanFieldInteraction W σ₂ σ₂| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_meanFieldInteraction_le_one U hσ₁ hσ₁ hσ₁1 hσ₁1)
        (abs_meanFieldInteraction_le_one W hσ₂ hσ₂ hσ₂1 hσ₂1)
    _ = 2 := by norm_num

private lemma meanFieldIsingSupEnergy_sub_le (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (J h : ℝ) :
    meanFieldIsingSupEnergy U J h - meanFieldIsingSupEnergy W J h ≤ 2 * |J| * cutDist U W := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsup : meanFieldIsingSupEnergy U J h ≤
      meanFieldIsingSupEnergy W J h + (2 * |J| * cutDist U W + ε) :=
    meanFieldIsingSupEnergy_le U J h _ fun σ₁ hσ₁ hσ₁1 ↦ by
      obtain ⟨σ₂, hσ₂, hσ₂1, _, hdiff⟩ :=
        cutDist_meanFieldIsingEnergy_transfer U W J h hσ₁ hσ₁1 hε
      have hle := le_meanFieldIsingSupEnergy W J h hσ₂ hσ₂1
      have habs := le_abs_self (meanFieldIsingEnergy U J h σ₁ - meanFieldIsingEnergy W J h σ₂)
      linarith
  linarith

/-- Exact `2 * |J|`-Lipschitz continuity of the variational mean-field Ising supremum energy with
respect to graphon cut distance `cutDist`. -/
theorem cutDist_meanFieldInteraction_lipschitz (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    (J h : ℝ) :
    |meanFieldIsingSupEnergy U J h - meanFieldIsingSupEnergy W J h| ≤
      2 * |J| * cutDist U W := by
  rw [abs_le]
  refine ⟨?_, meanFieldIsingSupEnergy_sub_le U W J h⟩
  have hrev := meanFieldIsingSupEnergy_sub_le W U J h
  rw [cutDist_comm W U] at hrev
  linarith

private lemma meanFieldVoterSupEnergy_sub_le (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (J h : ℝ) :
    meanFieldVoterSupEnergy U J h - meanFieldVoterSupEnergy W J h ≤
      (1 / 2 : ℝ) * |J| * cutDist U W := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsup : meanFieldVoterSupEnergy U J h ≤
      meanFieldVoterSupEnergy W J h + ((1 / 2 : ℝ) * |J| * cutDist U W + ε) :=
    meanFieldVoterSupEnergy_le U J h _ fun σ₁ hσ₁ hσ₁1 ↦ by
      by_cases hJ : J = 0
      · subst hJ
        obtain ⟨σ₂, hσ₂, hσ₂1, hmag, _⟩ := cutDist_voter_unitBound_energyDiff U W hσ₁ hσ₁1 hε
        have hle := le_meanFieldVoterSupEnergy W 0 h hσ₂ hσ₂1
        have heq : meanFieldIsingEnergy U 0 h σ₁ = meanFieldIsingEnergy W 0 h σ₂ := by
          simp [meanFieldIsingEnergy_def, hmag]
        linarith
      · have hJpos : 0 < |J| := abs_pos.mpr hJ
        obtain ⟨σ₂, hσ₂, hσ₂1, hmag, hdiff⟩ :=
          cutDist_voter_unitBound_energyDiff U W hσ₁ hσ₁1 (by positivity : 0 < 2 * ε / |J|)
        have hle := le_meanFieldVoterSupEnergy W J h hσ₂ hσ₂1
        have heq : meanFieldIsingEnergy U J h σ₁ - meanFieldIsingEnergy W J h σ₂ =
            (J / 2) * (meanFieldInteraction U σ₁ σ₁ - meanFieldInteraction W σ₂ σ₂) := by
          rw [meanFieldIsingEnergy_def, meanFieldIsingEnergy_def, hmag]; ring
        have hbound : |meanFieldIsingEnergy U J h σ₁ - meanFieldIsingEnergy W J h σ₂| <
            (1 / 2 : ℝ) * |J| * cutDist U W + ε := by
          rw [heq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hmul := mul_lt_mul_of_pos_left hdiff (by positivity : (0 : ℝ) < |J| / 2)
          have hsimp : (|J| / 2) * (cutDist U W + 2 * ε / |J|) =
              (1 / 2 : ℝ) * |J| * cutDist U W + ε := by field_simp [hJpos.ne']
          linarith
        linarith [le_abs_self (meanFieldIsingEnergy U J h σ₁ - meanFieldIsingEnergy W J h σ₂)]
  linarith

/-- Sharp `(|J| / 2)`-Lipschitz continuity of the variational mean-field voter supremum energy
over `[0, 1]`-valued opinion profiles with respect to `cutDist`. -/
theorem cutDist_meanFieldVoter_lipschitz (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) (J h : ℝ) :
    |meanFieldVoterSupEnergy U J h - meanFieldVoterSupEnergy W J h| ≤
      (1 / 2 : ℝ) * |J| * cutDist U W := by
  rw [abs_le]
  refine ⟨?_, meanFieldVoterSupEnergy_sub_le U W J h⟩
  have hrev := meanFieldVoterSupEnergy_sub_le W U J h
  rw [cutDist_comm W U] at hrev; linarith

/-- Sharp factor-`m²` Lipschitz continuity of `meanFieldInteraction` on constant magnetization
profiles `fun _ ↦ m` (no factor of `4`). -/
theorem cutDist_meanFieldInteraction_const_lipschitz (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂)
    (m : ℝ) :
    |meanFieldInteraction U (fun _ ↦ m) (fun _ ↦ m) -
      meanFieldInteraction W (fun _ ↦ m) (fun _ ↦ m)| ≤
      m ^ 2 * cutDist U W := by
  by_cases hm : m = 0
  · subst hm; simp [meanFieldInteraction_const]
  · have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    have hrect : |U.toSymmKernel.rectIntegral μ₁ Set.univ Set.univ -
        W.toSymmKernel.rectIntegral μ₂ Set.univ Set.univ| ≤ cutDist U W := by
      refine le_cutDist U W fun π hπ ↦ ?_
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hU : U.toSymmKernel.rectIntegral μ₁ Set.univ Set.univ =
          (U.toSymmKernel.comap Prod.fst measurable_fst π).rectIntegral π Set.univ Set.univ := by
        simpa [Set.preimage_univ] using (SymmKernel.rectIntegral_comap_preimage μ₁
          hπ.measurePreserving_fst U.toSymmKernel MeasurableSet.univ MeasurableSet.univ).symm
      have hW : W.toSymmKernel.rectIntegral μ₂ Set.univ Set.univ =
          (W.toSymmKernel.comap Prod.snd measurable_snd π).rectIntegral π Set.univ Set.univ := by
        simpa [Set.preimage_univ] using (SymmKernel.rectIntegral_comap_preimage μ₂
          hπ.measurePreserving_snd W.toSymmKernel MeasurableSet.univ MeasurableSet.univ).symm
      have hsub : U.toSymmKernel.rectIntegral μ₁ Set.univ Set.univ -
          W.toSymmKernel.rectIntegral μ₂ Set.univ Set.univ =
          (overlayDiff U W π).rectIntegral π Set.univ Set.univ := by
        rw [hU, hW, SymmKernel.rectIntegral_univ_univ, SymmKernel.rectIntegral_univ_univ,
          SymmKernel.rectIntegral_univ_univ, ← integral_sub
            ((U.toSymmKernel.comap Prod.fst measurable_fst π).integrable_uncurry)
            ((W.toSymmKernel.comap Prod.snd measurable_snd π).integrable_uncurry)]
        congr 1; ext p
        rw [SymmKernel.comap_apply, SymmKernel.comap_apply, overlayDiff_apply,
          Graphon.coe_toSymmKernel, Graphon.coe_toSymmKernel]
      rw [hsub]
      exact @abs_rectIntegral_le_cutNorm _ _ π hπ.isFiniteMeasure
        (overlayDiff U W π) Set.univ Set.univ
    rw [meanFieldInteraction_const, meanFieldInteraction_const]
    have hfac : m * m * U.toSymmKernel.rectIntegral μ₁ Set.univ Set.univ -
        m * m * W.toSymmKernel.rectIntegral μ₂ Set.univ Set.univ =
        m ^ 2 * (U.toSymmKernel.rectIntegral μ₁ Set.univ Set.univ -
          W.toSymmKernel.rectIntegral μ₂ Set.univ Set.univ) := by ring
    rw [hfac, abs_mul, abs_of_pos hm2]
    exact mul_le_mul_of_nonneg_left hrect hm2.le

/-- Comparison of variational Ising supremum energy against a constant graphon `Graphon.const`,
rewriting `cutDist` directly into `cutNorm` via `cutDist_const_right`. -/
theorem abs_meanFieldIsingSupEnergy_sub_const_le (U : Graphon Ω₁ μ₁) (p : unitInterval)
    (J h : ℝ) :
    |meanFieldIsingSupEnergy U J h - meanFieldIsingSupEnergy (Graphon.const μ₂ p) J h| ≤
      2 * |J| * cutNorm μ₁ (U.toSymmKernel - (Graphon.const μ₁ p).toSymmKernel) := by
  have hlip := cutDist_meanFieldInteraction_lipschitz U (Graphon.const μ₂ p) J h
  rwa [cutDist_const_right (μ₂ := μ₂) U p] at hlip

/-- Pullback of a graphon along a measure-preserving map leaves `meanFieldIsingSupEnergy`
invariant. -/
theorem meanFieldIsingSupEnergy_comap_eq (W : Graphon Ω₂ μ₂)
    {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂) (J h : ℝ) :
    meanFieldIsingSupEnergy (W.comap f hf.measurable μ₁) J h =
      meanFieldIsingSupEnergy W J h := by
  have hdist : cutDist (W.comap f hf.measurable μ₁) W = 0 := by
    have hle := cutDist_le_cutNorm_sub_of_measurePreserving
      (W.comap f hf.measurable μ₁) W (MeasurePreserving.id μ₁) hf
    have hker :
        ((W.comap f hf.measurable μ₁).toSymmKernel.comap id measurable_id μ₁) -
          W.toSymmKernel.comap f hf.measurable μ₁ = 0 := by
      rw [SymmKernel.comap_id, Graphon.toSymmKernel_comap, sub_self]
    rw [hker, cutNorm_zero] at hle
    exact le_antisymm hle (cutDist_nonneg _ _)
  have hlip := cutDist_meanFieldInteraction_lipschitz (W.comap f hf.measurable μ₁) W J h
  rw [hdist, mul_zero] at hlip
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)

/-- Invariance of `cutNorm` under measure-preserving pullback yields an explicit bound for the
mean-field interaction of a pulled-back profile. -/
theorem abs_meanFieldInteraction_comap_le_four_mul_cutNorm (W : Graphon Ω₂ μ₂)
    {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂) {u v : Ω₁ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) (hv1 : ∀ y, v y ∈ Set.Icc (-1 : ℝ) 1) :
    |meanFieldInteraction (W.comap f hf.measurable μ₁) u v| ≤
      4 * cutNorm μ₂ W.toSymmKernel := by
  have h1 := abs_meanFieldInteraction_le_four_mul_cutNorm (W.comap f hf.measurable μ₁) hu hv hu1 hv1
  rwa [Graphon.toSymmKernel_comap, cutNorm_comap hf W.toSymmKernel] at h1

end CouplingAndCutDist

/-! ### Section 3: Finite-Graph `steppedCount`, Empirical Magnetization, and Ising Hamiltonian -/

section FiniteGraphSteppedCount

variable {V : Type*}

/-- Empirical magnetization of a Boolean spin configuration `ω : V → Bool` on a finite vertex
block `C : Finset V`, defined using the signed spin vector `Discrepancy.signVecOfBool ω`. -/
noncomputable def empiricalMagnetization (ω : V → Bool) (C : Finset V) : ℝ :=
  (∑ x ∈ C, Discrepancy.signVecOfBool ω x) / (C.card : ℝ)

/-- Definitional unfolding of `empiricalMagnetization`. -/
theorem empiricalMagnetization_def (ω : V → Bool) (C : Finset V) :
    empiricalMagnetization ω C =
      (∑ x ∈ C, Discrepancy.signVecOfBool ω x) / (C.card : ℝ) := by rfl

/-- Empirical magnetization on the empty set is `0`. -/
@[simp]
theorem empiricalMagnetization_empty (ω : V → Bool) :
    empiricalMagnetization ω (∅ : Finset V) = 0 := by
  simp [empiricalMagnetization_def]

/-- Multiplying `empiricalMagnetization ω C` by `|C|` recovers the total spin sum on `C`. -/
theorem card_mul_empiricalMagnetization (ω : V → Bool) (C : Finset V) :
    (C.card : ℝ) * empiricalMagnetization ω C =
      ∑ x ∈ C, Discrepancy.signVecOfBool ω x := by
  rw [empiricalMagnetization_def]
  by_cases hC : C = ∅
  · subst hC; simp
  · exact mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hC)))

/-- Empirical magnetization always lies in `[-1, 1]`. -/
theorem abs_empiricalMagnetization_le_one (ω : V → Bool) (C : Finset V) :
    |empiricalMagnetization ω C| ≤ 1 := by
  rw [empiricalMagnetization_def]
  by_cases hC : C = ∅
  · subst hC; simp
  · have hpos : (0 : ℝ) < (C.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC))
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    calc |∑ x ∈ C, Discrepancy.signVecOfBool ω x|
        ≤ ∑ x ∈ C, |Discrepancy.signVecOfBool ω x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ C, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
            rw [Discrepancy.signVecOfBool_apply]; split_ifs <;> norm_num
      _ = (C.card : ℝ) := by simp

/-- The all-up spin configuration has empirical magnetization `1` on any nonempty block. -/
theorem empiricalMagnetization_const_true {C : Finset V} (hC : C.Nonempty) :
    empiricalMagnetization (fun _ : V ↦ true) C = 1 := by
  rw [empiricalMagnetization_def]
  have hpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  simp [Discrepancy.signVecOfBool_apply, div_self hpos]

/-- The all-down spin configuration has empirical magnetization `-1` on any nonempty block. -/
theorem empiricalMagnetization_const_false {C : Finset V} (hC : C.Nonempty) :
    empiricalMagnetization (fun _ : V ↦ false) C = -1 := by
  rw [empiricalMagnetization_def]
  have hpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  simp [Discrepancy.signVecOfBool_apply, neg_div, div_self hpos]

/-- Exact bridge between two-color discrepancy and empirical magnetization on any finite block:
`Discrepancy.colorDiscrepancy ω C = (1 / 2) * |C| * |empiricalMagnetization ω C|`. -/
theorem colorDiscrepancy_eq_half_card_mul_abs_empiricalMagnetization
    (ω : V → Bool) (C : Finset V) :
    Discrepancy.colorDiscrepancy ω C =
      (1 / 2 : ℝ) * (C.card : ℝ) * |empiricalMagnetization ω C| := by
  rw [Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum, ← card_mul_empiricalMagnetization,
    abs_mul, abs_of_nonneg (a := (C.card : ℝ)) (Nat.cast_nonneg C.card)]
  ring

/-- Exact bridge between relative two-color discrepancy and empirical magnetization:
`Discrepancy.relColorDiscrepancy ω C = (1 / 2) * |empiricalMagnetization ω C|`. -/
theorem relColorDiscrepancy_eq_half_abs_empiricalMagnetization
    (ω : V → Bool) (C : Finset V) :
    Discrepancy.relColorDiscrepancy ω C = (1 / 2 : ℝ) * |empiricalMagnetization ω C| := by
  rw [Discrepancy.relColorDiscrepancy_bool_eq_half_abs_sum_div, empiricalMagnetization_def,
    abs_div, abs_of_nonneg (a := (C.card : ℝ)) (Nat.cast_nonneg C.card)]
  ring

/-- Ising Hamiltonian of a finite simple graph `G` with external field `h : V → ℝ` and Boolean
spin configuration `ω : V → Bool`:
`-(1 / 2) * ∑ i, ∑ j, 1_{G.Adj i j} * s_i * s_j - ∑ i, h_i * s_i`. -/
noncomputable def graphIsingHamiltonian [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (ω : V → Bool) : ℝ :=
  -(1 / 2 : ℝ) *
      (∑ i : V, ∑ j : V,
        (if G.Adj i j then (1 : ℝ) else 0) *
          Discrepancy.signVecOfBool ω i * Discrepancy.signVecOfBool ω j) -
    ∑ i : V, h i * Discrepancy.signVecOfBool ω i

/-- Definitional unfolding of `graphIsingHamiltonian`. -/
theorem graphIsingHamiltonian_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (ω : V → Bool) :
    graphIsingHamiltonian G h ω =
      -(1 / 2 : ℝ) *
          (∑ i : V, ∑ j : V,
            (if G.Adj i j then (1 : ℝ) else 0) *
              Discrepancy.signVecOfBool ω i * Discrepancy.signVecOfBool ω j) -
        ∑ i : V, h i * Discrepancy.signVecOfBool ω i := by rfl

private lemma card_inter_spin_sub_eq [Fintype V] [DecidableEq V] (ω : V → Bool) (C : Finset V) :
    let Vp := Finset.univ.filter fun x : V ↦ ω x = true
    let Vm := Finset.univ.filter fun x : V ↦ ω x = false
    ((Vp ∩ C).card : ℝ) - ((Vm ∩ C).card : ℝ) = (C.card : ℝ) * empiricalMagnetization ω C := by
  intro Vp Vm
  rw [card_mul_empiricalMagnetization]
  have hVp : Vp ∩ C = C.filter (fun x : V ↦ ω x = true) := by ext x; simp [Vp, and_comm]
  have hVm : Vm ∩ C = C.filter (fun x : V ↦ ω x = false) := by ext x; simp [Vm, and_comm]
  have hfilt : C.filter (fun x : V ↦ ¬ω x = true) = C.filter (fun x : V ↦ ω x = false) := by
    ext x; cases h : ω x <;> simp [h]
  have hsplit := Finset.sum_filter_add_sum_filter_not C (fun x : V ↦ ω x = true)
    (fun x ↦ Discrepancy.signVecOfBool ω x)
  have hpos : ∑ x ∈ C.filter (fun x : V ↦ ω x = true), Discrepancy.signVecOfBool ω x =
      ((C.filter (fun x : V ↦ ω x = true)).card : ℝ) :=
    (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun x hx ↦ by
      rw [Discrepancy.signVecOfBool_apply, (Finset.mem_filter.mp hx).2]; simp).trans (by simp)
  have hneg : ∑ x ∈ C.filter (fun x : V ↦ ω x = false), Discrepancy.signVecOfBool ω x =
      -((C.filter (fun x : V ↦ ω x = false)).card : ℝ) :=
    (Finset.sum_congr (g := fun _ ↦ (-1 : ℝ)) rfl fun x hx ↦ by
      rw [Discrepancy.signVecOfBool_apply, (Finset.mem_filter.mp hx).2]; simp).trans (by simp)
  rw [hVp, hVm]; rw [hfilt] at hsplit; linarith

/-- Exact algebraic identity expressing the signed `steppedCount` spin energy of a graph `G`
across a partition `P` as a quadratic form in block `empiricalMagnetization`. -/
theorem steppedCount_empiricalMagnetization_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (ω : V → Bool) :
    let Vp := Finset.univ.filter fun x : V ↦ ω x = true
    let Vm := Finset.univ.filter fun x : V ↦ ω x = false
    G.steppedCount P Vp Vp + G.steppedCount P Vm Vm -
      G.steppedCount P Vp Vm - G.steppedCount P Vm Vp =
      ∑ C ∈ P.parts, ∑ D ∈ P.parts,
        (G.edgeDensity C D : ℝ) * (C.card : ℝ) * (D.card : ℝ) *
          empiricalMagnetization ω C * empiricalMagnetization ω D := by
  intro Vp Vm
  simp only [SimpleGraph.steppedCount_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
  have hC := card_inter_spin_sub_eq ω C
  have hD := card_inter_spin_sub_eq ω D
  dsimp only at hC hD
  have hfac :
      (G.edgeDensity C D : ℝ) * ↑(Vp ∩ C).card * ↑(Vp ∩ D).card +
        (G.edgeDensity C D : ℝ) * ↑(Vm ∩ C).card * ↑(Vm ∩ D).card -
        (G.edgeDensity C D : ℝ) * ↑(Vp ∩ C).card * ↑(Vm ∩ D).card -
        (G.edgeDensity C D : ℝ) * ↑(Vm ∩ C).card * ↑(Vp ∩ D).card =
      (G.edgeDensity C D : ℝ) * (((Vp ∩ C).card : ℝ) - ((Vm ∩ C).card : ℝ)) *
        (((Vp ∩ D).card : ℝ) - ((Vm ∩ D).card : ℝ)) := by ring
  rw [hfac, hC, hD]; ring

/-- Specialization of `steppedCount_empiricalMagnetization_eq` to the trivial partition `P = ⊤`. -/
theorem steppedCount_top_empiricalMagnetization_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → Bool) :
    let Vp := Finset.univ.filter fun x : V ↦ ω x = true
    let Vm := Finset.univ.filter fun x : V ↦ ω x = false
    G.steppedCount ⊤ Vp Vp + G.steppedCount ⊤ Vm Vm -
      G.steppedCount ⊤ Vp Vm - G.steppedCount ⊤ Vm Vp =
      (G.edgeDensity Finset.univ Finset.univ : ℝ) * (Fintype.card V : ℝ) ^ 2 *
        (empiricalMagnetization ω Finset.univ) ^ 2 := by
  intro Vp Vm
  simp only [SimpleGraph.steppedCount_top]
  have hU := card_inter_spin_sub_eq ω Finset.univ
  dsimp only at hU; simp only [Finset.inter_univ, Finset.card_univ] at hU
  have hfac :
      (G.edgeDensity Finset.univ Finset.univ : ℝ) * ↑Vp.card * ↑Vp.card +
        (G.edgeDensity Finset.univ Finset.univ : ℝ) * ↑Vm.card * ↑Vm.card -
        (G.edgeDensity Finset.univ Finset.univ : ℝ) * ↑Vp.card * ↑Vm.card -
        (G.edgeDensity Finset.univ Finset.univ : ℝ) * ↑Vm.card * ↑Vp.card =
      (G.edgeDensity Finset.univ Finset.univ : ℝ) * ((Vp.card : ℝ) - (Vm.card : ℝ)) ^ 2 := by ring
  rw [hfac, hU]; ring

private lemma card_interedges_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ((G.interedges A B).card : ℝ) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℝ) else 0 := by
  have hcard : (G.interedges A B).card = ∑ p ∈ A ×ˢ B, if G.Adj p.1 p.2 then 1 else 0 := by
    rw [SimpleGraph.interedges, Rel.interedges, Finset.card_filter]
  rw [hcard, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Specialization of the signed `steppedCount` energy to the discrete partition `P = ⊥`,
recovering `-2` times the zero-field `graphIsingHamiltonian`. -/
theorem steppedCount_bot_isingHamiltonian_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → Bool) :
    let Vp := Finset.univ.filter fun x : V ↦ ω x = true
    let Vm := Finset.univ.filter fun x : V ↦ ω x = false
    G.steppedCount ⊥ Vp Vp + G.steppedCount ⊥ Vm Vm -
      G.steppedCount ⊥ Vp Vm - G.steppedCount ⊥ Vm Vp =
      -2 * graphIsingHamiltonian G 0 ω := by
  intro Vp Vm
  simp only [SimpleGraph.steppedCount_bot, card_interedges_eq_sum, graphIsingHamiltonian_def,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  simp only [Vp, Vm, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hstep :
      (∑ x : V, ((if ω x = true then ∑ y : V, if ω y = true then
          if G.Adj x y then (1 : ℝ) else 0 else 0 else 0) +
        (if ω x = false then ∑ y : V, if ω y = false then
          if G.Adj x y then (1 : ℝ) else 0 else 0 else 0) -
        (if ω x = true then ∑ y : V, if ω y = false then
          if G.Adj x y then (1 : ℝ) else 0 else 0 else 0) -
        (if ω x = false then ∑ y : V, if ω y = true then
          if G.Adj x y then (1 : ℝ) else 0 else 0 else 0))) =
      ∑ x : V, ∑ y : V,
        (if G.Adj x y then (1 : ℝ) else 0) *
          Discrepancy.signVecOfBool ω x * Discrepancy.signVecOfBool ω y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hωx : ω x <;> simp only [Discrepancy.signVecOfBool_apply, hωx, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add, sub_zero,
      ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun y _ ↦ by cases hωy : ω y <;> simp
  rw [hstep]; ring

/-- The difference between `-2 * graphIsingHamiltonian G 0 ω` and the `P`-stepped block
magnetization energy is controlled by `4 * G.cutDiscrepancy P`. -/
theorem abs_isingHamiltonian_sub_steppedMagnetization_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (ω : V → Bool) :
    |(-2 * graphIsingHamiltonian G 0 ω) -
      ∑ C ∈ P.parts, ∑ D ∈ P.parts,
        (G.edgeDensity C D : ℝ) * (C.card : ℝ) * (D.card : ℝ) *
          empiricalMagnetization ω C * empiricalMagnetization ω D| ≤
      4 * G.cutDiscrepancy P := by
  let Vp := Finset.univ.filter fun x : V ↦ ω x = true
  let Vm := Finset.univ.filter fun x : V ↦ ω x = false
  let d : Finset V → Finset V → ℝ := fun A B ↦ ((G.interedges A B).card : ℝ) - G.steppedCount P A B
  have hbot := steppedCount_bot_isingHamiltonian_eq G ω
  have hstep := steppedCount_empiricalMagnetization_eq G P ω
  dsimp only at hbot hstep
  rw [← hbot, ← hstep]; simp only [SimpleGraph.steppedCount_bot]
  have hrearr :
      ((G.interedges Vp Vp).card : ℝ) + (G.interedges Vm Vm).card -
          (G.interedges Vp Vm).card - (G.interedges Vm Vp).card -
        (G.steppedCount P Vp Vp + G.steppedCount P Vm Vm -
          G.steppedCount P Vp Vm - G.steppedCount P Vm Vp) =
      d Vp Vp + d Vm Vm - d Vp Vm - d Vm Vp := by simp only [d]; ring
  rw [hrearr]
  have hd : ∀ A B, |d A B| ≤ G.cutDiscrepancy P :=
    fun A B ↦ G.abs_card_interedges_sub_steppedCount_le_cutDiscrepancy P A B
  linarith [abs_sub (d Vp Vp + d Vm Vm - d Vp Vm) (d Vm Vp),
    abs_sub (d Vp Vp + d Vm Vm) (d Vp Vm), abs_add_le (d Vp Vp) (d Vm Vm),
    hd Vp Vp, hd Vm Vm, hd Vp Vm, hd Vm Vp]

private lemma meanFieldInteraction_finiteGraphGraphonOnFin {m : ℕ} [NeZero m]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (u v : Fin m → ℝ) :
    meanFieldInteraction (finiteGraphGraphonOnFin G) u v =
      (∑ i : Fin m, ∑ j : Fin m, u i * v j * (if G.Adj i j then (1 : ℝ) else 0)) /
        (m : ℝ) ^ 2 := by
  rw [meanFieldInteraction_def, SymmKernel.testIntegral_def]
  have hEq :
      (fun p : Fin m × Fin m ↦
        u p.1 * v p.2 * (finiteGraphGraphonOnFin G).toSymmKernel p.1 p.2) =
        fun p : Fin m × Fin m ↦ u p.1 * v p.2 * (if G.Adj p.1 p.2 then (1 : ℝ) else 0) := by
    ext p; rw [Graphon.coe_toSymmKernel, finiteGraphGraphonOnFin_apply]; split_ifs <;> rfl
  rw [hEq, integral_prod _ Integrable.of_finite]
  simp_rw [integral_uniformOn_univ, Fintype.card_fin]
  rw [← Finset.sum_div, div_div, sq]

/-- Exact identification between the graphon mean-field interaction of a signed spin configuration
on `finiteGraphGraphonOnFin G` and the normalized zero-field `graphIsingHamiltonian`. -/
theorem testIntegral_finiteGraphGraphonOnFin_isingSpin {m : ℕ} [NeZero m]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (ω : Fin m → Bool) :
    meanFieldInteraction (finiteGraphGraphonOnFin G)
      (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) =
      (-(2 : ℝ) / (m : ℝ) ^ 2) * graphIsingHamiltonian G 0 ω := by
  rw [meanFieldInteraction_finiteGraphGraphonOnFin, graphIsingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m,
        Discrepancy.signVecOfBool ω i * Discrepancy.signVecOfBool ω j *
          (if G.Adj i j then (1 : ℝ) else 0)) =
      ∑ i : Fin m, ∑ j : Fin m,
        (if G.Adj i j then (1 : ℝ) else 0) *
          Discrepancy.signVecOfBool ω i * Discrepancy.signVecOfBool ω j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

end FiniteGraphSteppedCount

/-! ### Section 4: Explicit Balanced Bipartite Witnesses (`K₂` and `K₂,₂ = C₄`) -/

section BalancedBipartiteWitnesses

/-- Explicit balanced bipartite witness on `K₂ = (⊤ : SimpleGraph (Fin 2))` versus the constant
`1 / 2` graphon `W₀`, achieving exact sharpness `|1 / 4 - 0| = 2 * |(-1)| * (1 / 8)` of
`cutDist_meanFieldInteraction_lipschitz`. -/
theorem balancedBipartite_cutDist_const_half_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ₂ : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
    let W₀ : Graphon (Fin 2) μ₂ := Graphon.const μ₂ ⟨2⁻¹, by norm_num, by norm_num⟩
    let ω : Fin 2 → Bool := fun i ↦ decide (i = 0)
    cutDist (finiteGraphGraphonOnFin G) W₀ = 1 / 8 ∧
      empiricalMagnetization ω Finset.univ = 0 ∧
      meanFieldInteraction (finiteGraphGraphonOnFin G)
        (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) = -1 / 2 ∧
      meanFieldInteraction W₀
        (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) = 0 ∧
      meanFieldIsingSupEnergy (finiteGraphGraphonOnFin G) (-1) 0 = 1 / 4 ∧
      meanFieldIsingSupEnergy W₀ (-1) 0 = 0 ∧
      |meanFieldIsingSupEnergy (finiteGraphGraphonOnFin G) (-1) 0 -
        meanFieldIsingSupEnergy W₀ (-1) 0| =
        2 * |(-1 : ℝ)| * cutDist (finiteGraphGraphonOnFin G) W₀ := by
  intro G μ₂ W₀ ω
  have hdist : cutDist (finiteGraphGraphonOnFin G) W₀ = 1 / 8 :=
    cutDist_finiteGraphGraphonOnFin_top_two_const_half μ₂
  have hmag : empiricalMagnetization ω Finset.univ = 0 := by
    rw [empiricalMagnetization_def, Fin.sum_univ_two]; simp [ω, Discrepancy.signVecOfBool_apply]
  have hG_int : ∀ σ : Fin 2 → ℝ,
      meanFieldInteraction (finiteGraphGraphonOnFin G) σ σ = σ 0 * σ 1 / 2 := fun σ ↦ by
    rw [meanFieldInteraction_finiteGraphGraphonOnFin G σ σ]
    simp only [Fin.sum_univ_two, G, SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte,
      Fin.reduceEq, not_false_eq_true, mul_zero, mul_one, zero_add, add_zero, Nat.cast_ofNat]; ring
  have hW₀_int : ∀ σ : Fin 2 → ℝ,
      meanFieldInteraction W₀ σ σ = (1 / 2 : ℝ) * ((σ 0 + σ 1) / 2) ^ 2 := fun σ ↦ by
    rw [meanFieldInteraction_graphonConst _ Integrable.of_finite Integrable.of_finite,
      integral_uniformOn_univ, Fin.sum_univ_two, Fintype.card_fin]
    norm_num; ring
  have hG_eval : meanFieldInteraction (finiteGraphGraphonOnFin G)
      (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) = -1 / 2 := by
    rw [hG_int]; simp [ω, Discrepancy.signVecOfBool_apply]
  have hW₀_eval : meanFieldInteraction W₀
      (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) = 0 := by
    rw [hW₀_int]; simp [ω, Discrepancy.signVecOfBool_apply]
  have hsign_unit : ∀ i : Fin 2, Discrepancy.signVecOfBool ω i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    rw [Discrepancy.signVecOfBool_apply]; split_ifs <;> constructor <;> norm_num
  have hG_sup : meanFieldIsingSupEnergy (finiteGraphGraphonOnFin G) (-1) 0 = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · refine meanFieldIsingSupEnergy_le _ (-1) 0 (1 / 4) fun σ _ hσ1 ↦ ?_
      rw [meanFieldIsingEnergy_def, hG_int, zero_mul, add_zero]
      have h0 : |σ 0| ≤ 1 := abs_le.mpr (hσ1 0)
      have h1 : |σ 1| ≤ 1 := abs_le.mpr (hσ1 1)
      have habs : |σ 0 * σ 1| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (σ 0), abs_nonneg (σ 1)]
      linarith [(abs_le.mp habs).1]
    · have hle := le_meanFieldIsingSupEnergy (finiteGraphGraphonOnFin G) (-1) 0
        (σ := Discrepancy.signVecOfBool ω) (measurable_of_finite _) hsign_unit
      rw [meanFieldIsingEnergy_def, hG_eval, zero_mul, add_zero] at hle; linarith
  have hW₀_sup : meanFieldIsingSupEnergy W₀ (-1) 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine meanFieldIsingSupEnergy_le _ (-1) 0 0 fun σ _ _ ↦ ?_
      rw [meanFieldIsingEnergy_def, hW₀_int, zero_mul, add_zero]
      linarith [sq_nonneg ((σ 0 + σ 1) / 2)]
    · have hle := le_meanFieldIsingSupEnergy W₀ (-1) 0
        (σ := Discrepancy.signVecOfBool ω) (measurable_of_finite _) hsign_unit
      rw [meanFieldIsingEnergy_def, hW₀_eval, zero_mul, add_zero] at hle; linarith
  refine ⟨hdist, hmag, hG_eval, hW₀_eval, hG_sup, hW₀_sup, ?_⟩
  rw [hG_sup, hW₀_sup, hdist]; norm_num

private lemma edgeDensity_eq_zero_of_forall_not_adj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) : (G.edgeDensity S T : ℝ) = 0 := by
  have hd := G.card_mul_card_mul_edgeDensity_real S T
  have hi : (G.interedges S T).card = 0 := by
    rw [Finset.card_eq_zero]; ext ⟨x, y⟩
    simp only [SimpleGraph.interedges, Rel.interedges, Finset.mem_filter, Finset.mem_product,
      Finset.notMem_empty, iff_false, not_and]
    exact fun hxy ↦ h x hxy.1 y hxy.2
  rw [hi, Nat.cast_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne') (Nat.cast_ne_zero.mpr hT.card_pos.ne'))

private lemma edgeDensity_eq_one_of_forall_adj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) : (G.edgeDensity S T : ℝ) = 1 := by
  have hd := G.card_mul_card_mul_edgeDensity_real S T
  have hi : (G.interedges S T).card = S.card * T.card := by
    have heq : G.interedges S T = S ×ˢ T := by
      ext ⟨x, y⟩
      simp only [SimpleGraph.interedges, Rel.interedges, Finset.mem_filter, Finset.mem_product,
        and_iff_left_iff_imp]
      exact fun hxy ↦ h x hxy.1 y hxy.2
    rw [heq, Finset.card_product]
  rw [hi, Nat.cast_mul] at hd
  exact mul_left_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne') (Nat.cast_ne_zero.mpr hT.card_pos.ne'))
    (by linarith)

/-- Concrete four-vertex balanced bipartite witness (`K₂,₂ = C₄`) verifying the exact
`steppedCount_empiricalMagnetization_eq` identity, zero global coloring discrepancy, and exact
quadratic magnetization energy on the bipartition `{0, 2}` vs `{1, 3}`. -/
theorem balancedBipartite_fourVertex_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (P : Finpartition (Finset.univ : Finset (Fin 4))) (ω : Fin 4 → Bool),
      (∀ i j : Fin 4, G.Adj i j ↔ i.val % 2 ≠ j.val % 2) ∧
      P.parts = {({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))} ∧
      empiricalMagnetization ω ({0, 2} : Finset (Fin 4)) = 1 ∧
      empiricalMagnetization ω ({1, 3} : Finset (Fin 4)) = -1 ∧
      empiricalMagnetization ω Finset.univ = 0 ∧
      Discrepancy.relColorDiscrepancy ω Finset.univ = 0 ∧
      (let Vp := Finset.univ.filter fun x : Fin 4 ↦ ω x = true
       let Vm := Finset.univ.filter fun x : Fin 4 ↦ ω x = false
       G.steppedCount P Vp Vp + G.steppedCount P Vm Vm -
         G.steppedCount P Vp Vm - G.steppedCount P Vm Vp = -8) ∧
      (∑ C ∈ P.parts, ∑ D ∈ P.parts,
        (G.edgeDensity C D : ℝ) * (C.card : ℝ) * (D.card : ℝ) *
          empiricalMagnetization ω C * empiricalMagnetization ω D) = -8 ∧
      meanFieldInteraction (finiteGraphGraphonOnFin G)
        (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) = -1 / 2 := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  let A : Finset (Fin 4) := {0, 2}
  let B : Finset (Fin 4) := {1, 3}
  have hA_ne : A.Nonempty := ⟨0, by decide⟩
  have hB_ne : B.Nonempty := ⟨1, by decide⟩
  have hsA_eq : (Finset.univ : Finset (Fin 4)) \ A = B := by decide
  have hsA_ne : ((Finset.univ : Finset (Fin 4)) \ A).Nonempty := by rw [hsA_eq]; exact hB_ne
  let P : Finpartition (Finset.univ : Finset (Fin 4)) :=
    Finpartition.splitPartition Finset.univ A hA_ne (Finset.subset_univ A)
  let ω : Fin 4 → Bool := fun i ↦ decide (i.val % 2 = 0)
  have hG_adj : ∀ i j : Fin 4, G.Adj i j ↔ i.val % 2 ≠ j.val % 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [G, SimpleGraph.cycleGraph_adj] <;> decide
  have hP_parts : P.parts = {A, B} := by rw [Finpartition.parts_splitPartition hsA_ne, hsA_eq]
  have hmagA : empiricalMagnetization ω A = 1 := by
    rw [empiricalMagnetization_def]
    have hc : A.card = 2 := by decide
    simp [A, ω, Discrepancy.signVecOfBool_apply, hc]
  have hmagB : empiricalMagnetization ω B = -1 := by
    rw [empiricalMagnetization_def]
    have hc : B.card = 2 := by decide
    simp [B, ω, Discrepancy.signVecOfBool_apply, hc]
  have hmagU : empiricalMagnetization ω Finset.univ = 0 := by
    rw [empiricalMagnetization_def, Fin.sum_univ_four]; simp [ω, Discrepancy.signVecOfBool_apply]
  have hrelU : Discrepancy.relColorDiscrepancy ω Finset.univ = 0 := by
    rw [relColorDiscrepancy_eq_half_abs_empiricalMagnetization, hmagU]; norm_num
  have hdens_AA : (G.edgeDensity A A : ℝ) = 0 := edgeDensity_eq_zero_of_forall_not_adj G hA_ne hA_ne
    fun x hx y hy ↦ by rw [hG_adj]; fin_cases x <;> fin_cases y <;> simp_all [A]
  have hdens_BB : (G.edgeDensity B B : ℝ) = 0 := edgeDensity_eq_zero_of_forall_not_adj G hB_ne hB_ne
    fun x hx y hy ↦ by rw [hG_adj]; fin_cases x <;> fin_cases y <;> simp_all [B]
  have hdens_AB : (G.edgeDensity A B : ℝ) = 1 := edgeDensity_eq_one_of_forall_adj G hA_ne hB_ne
    fun x hx y hy ↦ by rw [hG_adj]; fin_cases x <;> fin_cases y <;> simp_all [A, B]
  have hdens_BA : (G.edgeDensity B A : ℝ) = 1 := edgeDensity_eq_one_of_forall_adj G hB_ne hA_ne
    fun x hx y hy ↦ by rw [hG_adj]; fin_cases x <;> fin_cases y <;> simp_all [A, B]
  have hquad : (∑ C ∈ P.parts, ∑ D ∈ P.parts, (G.edgeDensity C D : ℝ) * (C.card : ℝ) *
      (D.card : ℝ) * empiricalMagnetization ω C * empiricalMagnetization ω D) = -8 := by
    have hAB_ne : A ≠ B := by decide
    rw [hP_parts, Finset.sum_pair hAB_ne, Finset.sum_pair hAB_ne, Finset.sum_pair hAB_ne]
    have hcA : (A.card : ℝ) = 2 := by exact_mod_cast (by decide : A.card = 2)
    have hcB : (B.card : ℝ) = 2 := by exact_mod_cast (by decide : B.card = 2)
    rw [hdens_AA, hdens_AB, hdens_BA, hdens_BB, hcA, hcB, hmagA, hmagB]; norm_num
  have hstep :
      let Vp := Finset.univ.filter fun x : Fin 4 ↦ ω x = true
      let Vm := Finset.univ.filter fun x : Fin 4 ↦ ω x = false
      G.steppedCount P Vp Vp + G.steppedCount P Vm Vm -
        G.steppedCount P Vp Vm - G.steppedCount P Vm Vp = -8 := by
    dsimp only; rw [steppedCount_empiricalMagnetization_eq G P ω, hquad]
  have hgraphon : meanFieldInteraction (finiteGraphGraphonOnFin G)
      (Discrepancy.signVecOfBool ω) (Discrepancy.signVecOfBool ω) = -1 / 2 := by
    rw [meanFieldInteraction_finiteGraphGraphonOnFin]
    have hterm : ∀ i j : Fin 4,
        (if G.Adj i j then (1 : ℝ) else 0) = if i.val % 2 ≠ j.val % 2 then 1 else 0 :=
      fun _ _ ↦ by simp only [hG_adj]
    simp_rw [hterm]; simp only [Fin.sum_univ_four, ω, Discrepancy.signVecOfBool_apply]; norm_num
  exact ⟨G, inferInstance, P, ω, hG_adj, hP_parts, hmagA, hmagB, hmagU, hrelU,
    hstep, hquad, hgraphon⟩

end BalancedBipartiteWitnesses

end Combinatorics.GraphonCutColorDiscInterop
