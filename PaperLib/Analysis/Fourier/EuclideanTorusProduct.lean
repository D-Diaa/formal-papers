module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Mixed Euclidean-Torus Product Groups, Pontryagin Duals, and Unitary Fourier Calculus

This module develops the foundational geometry, measure theory, coordinate-permutation
isomorphisms, covering smoothness, Schwartz test-function spaces, tempered distributions, and
unitary Fourier transforms on finite Cartesian products
`Γ = ∏ i : Fin d, Γ_i` whose factors `Γ_i` are either the real line `ℝ` or the additive circle
`AddCircle L_i = ℝ / L_i ℤ` of period `L_i > 0`, paired with their Pontryagin dual groups
`Γ̂ = ∏ i : Fin d, Γ̂_i` (`Γ̂_i = ℝ` or `ℤ` embedded into `ℝ` via `k ↦ k / L_i`).

## Main declarations

- `EuclideanTorusProduct.FactorSpec`, `EuclideanTorusProduct.PrimalFactor`,
  `EuclideanTorusProduct.DualFactor`: factor specifications (`.real` or `.torus L hL`) and their
  primal (`ℝ` / `AddCircle L`) and dual (`ℝ` / `ℤ`) group carriers, arc-length / counting Haar
  measures, quotient covering map `factorQuot`, frequency embedding `dualFactorFreq`, and unitary
  character `factorChar`.
- `EuclideanTorusProduct.PrimalDomain`, `EuclideanTorusProduct.DualDomain`: the `ℓ²`-normed
  product group `Γ`, its dual group `Γ̂`, Euclidean frequency map `dualFreq`, product measures
  `primalMeasure` and `dualMeasure`, torus volume `torusVolume`, and unitary Fourier normalization
  factor `fourierNormFactor`.
- `EuclideanTorusProduct.coordMask`, `EuclideanTorusProduct.realCoords`,
  `EuclideanTorusProduct.torusCoords`, `EuclideanTorusProduct.IsAdmissibleCrossSection`:
  coordinate-subset zeroing projections `x_E` (`x_E + x_{Eᶜ} = x`), real/toroidal index
  partitions `R_Γ` and `T_Γ`, and the admissible fluid cross-section condition (`R_Γ = ∅` or
  `0 ∈ R_Γ`).
- `EuclideanTorusProduct.primalReorderAddEquiv`, `EuclideanTorusProduct.dualReorderAddEquiv`,
  `EuclideanTorusProduct.pullbackReorder`: coordinate-permutation additive/isometric
  equivalences and function pullbacks `σ_g`.
- `EuclideanTorusProduct.lowFreqRadius`,
  `EuclideanTorusProduct.torus_coord_eq_zero_of_dualNorm_lt_lowFreqRadius`: the low-frequency
  cutoff `0 < r_Γ ≤ 1` (`r_Γ = min(1, min_{i ∈ T_Γ} L_i⁻¹)`) and vanishing of toroidal Fourier
  modes inside `B_{Γ̂}(0, r_Γ)`.
- `EuclideanTorusProduct.primalQuot`, `EuclideanTorusProduct.IsPeriodicLift`,
  `EuclideanTorusProduct.IsSmoothOnPrimal`, `EuclideanTorusProduct.BoundedContinuousCk`,
  `EuclideanTorusProduct.VanishingAtRealInftyCk`: universal covering map `ℝ^d →+ Γ`, smooth/
  `C^k` lifts, bounded `C^k_b` functions, and `C^k_0` decay along real coordinates.
- `EuclideanTorusProduct.ProductSchwartz`, `EuclideanTorusProduct.DualSchwartz`,
  `EuclideanTorusProduct.ProductTemperedDistribution`,
  `EuclideanTorusProduct.DualTemperedDistribution`,
  `EuclideanTorusProduct.fourierTransformFun`, `EuclideanTorusProduct.invFourierTransformFun`:
  Schwartz spaces, dual spaces, and unitary forward/inverse Fourier integrals on `Γ` and `Γ̂`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace EuclideanTorusProduct

/-! ### Part 1: Single-Factor Specifications, Measures, Quotients, and Characters -/

/-- Specification of a single factor of a mixed Euclidean-torus product group: either the real
line `ℝ` or the additive circle `AddCircle period = ℝ / period • ℤ` of period `period > 0`. -/
inductive FactorSpec : Type
  | real : FactorSpec
  | torus (period : ℝ) (period_pos : 0 < period) : FactorSpec

/-- Characteristic length scale associated with `s : FactorSpec` (`1` for `.real` and `period`
for `.torus period _`). -/
@[expose]
def FactorSpec.periodVal : FactorSpec → ℝ
  | .real => 1
  | .torus period _ => period

/-- Boolean test identifying real-line factors. -/
@[expose]
def FactorSpec.isReal : FactorSpec → Bool
  | .real => true
  | .torus _ _ => false

/-- Every `FactorSpec` has strictly positive characteristic period scale. -/
theorem FactorSpec.periodVal_pos (s : FactorSpec) : 0 < s.periodVal := by
  cases s with
  | real => exact one_pos
  | torus _ hpos => exact hpos

@[simp]
theorem FactorSpec.periodVal_real : FactorSpec.real.periodVal = 1 := by rfl

@[simp]
theorem FactorSpec.periodVal_torus (L : ℝ) (hL : 0 < L) :
    (FactorSpec.torus L hL).periodVal = L := by rfl

@[simp]
theorem FactorSpec.isReal_real : FactorSpec.real.isReal = true := by rfl

@[simp]
theorem FactorSpec.isReal_torus (L : ℝ) (hL : 0 < L) :
    (FactorSpec.torus L hL).isReal = false := by rfl

/-- Primal group carrier associated to `s : FactorSpec`: `ℝ` or `AddCircle period`. -/
abbrev PrimalFactor : FactorSpec → Type
  | .real => ℝ
  | .torus period _ => AddCircle period

/-- Normed additive commutative group structure on each primal factor (`ℝ` with absolute value,
`AddCircle period` with quotient distance to `0`). -/
instance instNormedAddCommGroupPrimalFactor : (s : FactorSpec) →
    NormedAddCommGroup (PrimalFactor s)
  | .real => inferInstanceAs (NormedAddCommGroup ℝ)
  | .torus period _ => inferInstanceAs (NormedAddCommGroup (AddCircle period))

/-- Measurable space structure on each primal factor. -/
instance instMeasurableSpacePrimalFactor : (s : FactorSpec) →
    MeasurableSpace (PrimalFactor s)
  | .real => inferInstanceAs (MeasurableSpace ℝ)
  | .torus period _ => inferInstanceAs (MeasurableSpace (AddCircle period))

/-- Arc-length Haar measure on `PrimalFactor s`: Lebesgue `volume` on `ℝ`, and
`Real.toNNReal period • AddCircle.haarAddCircle` (total mass `period`) on `AddCircle period`. -/
def primalFactorMeasure : (s : FactorSpec) → Measure (PrimalFactor s)
  | .real => (volume : Measure ℝ)
  | .torus period hpos =>
      have : Fact (0 < period) := ⟨hpos⟩
      Real.toNNReal period • (AddCircle.haarAddCircle : Measure (AddCircle period))

/-- Every `primalFactorMeasure s` is `σ`-finite. -/
instance instSigmaFinitePrimalFactorMeasure (s : FactorSpec) :
    SigmaFinite (primalFactorMeasure s) := by
  cases s with
  | real =>
      change SigmaFinite (volume : Measure ℝ)
      infer_instance
  | torus period hpos =>
      have : Fact (0 < period) := ⟨hpos⟩
      change SigmaFinite
        (Real.toNNReal period • (AddCircle.haarAddCircle : Measure (AddCircle period)))
      infer_instance

/-- Pontryagin dual factor carrier: `ℝ` for `.real` and `ℤ` (representing `period⁻¹ • ℤ ⊂ ℝ`)
for `.torus period _`. -/
abbrev DualFactor : FactorSpec → Type
  | .real => ℝ
  | .torus _ _ => ℤ

/-- Additive commutative group structure on each dual factor. -/
instance instAddCommGroupDualFactor : (s : FactorSpec) → AddCommGroup (DualFactor s)
  | .real => inferInstanceAs (AddCommGroup ℝ)
  | .torus _ _ => inferInstanceAs (AddCommGroup ℤ)

/-- Topological space structure on each dual factor (`ℝ` Euclidean, `ℤ` discrete). -/
instance instTopologicalSpaceDualFactor : (s : FactorSpec) →
    TopologicalSpace (DualFactor s)
  | .real => inferInstanceAs (TopologicalSpace ℝ)
  | .torus _ _ => inferInstanceAs (TopologicalSpace ℤ)

/-- Measurable space structure on each dual factor. -/
instance instMeasurableSpaceDualFactor : (s : FactorSpec) →
    MeasurableSpace (DualFactor s)
  | .real => inferInstanceAs (MeasurableSpace ℝ)
  | .torus _ _ => inferInstanceAs (MeasurableSpace ℤ)

/-- Haar measure on `DualFactor s`: Lebesgue `volume` on `ℝ` and `Measure.count` on `ℤ`. -/
@[expose]
def dualFactorMeasure : (s : FactorSpec) → Measure (DualFactor s)
  | .real => (volume : Measure ℝ)
  | .torus _ _ => (Measure.count : Measure ℤ)

theorem dualFactorMeasure_real :
    dualFactorMeasure FactorSpec.real = (volume : Measure ℝ) := by rfl

theorem dualFactorMeasure_torus (period : ℝ) (hpos : 0 < period) :
    dualFactorMeasure (FactorSpec.torus period hpos) = (Measure.count : Measure ℤ) := by rfl

/-- Every `dualFactorMeasure s` is `σ`-finite. -/
instance instSigmaFiniteDualFactorMeasure (s : FactorSpec) :
    SigmaFinite (dualFactorMeasure s) := by
  cases s with
  | real =>
      change SigmaFinite (volume : Measure ℝ)
      infer_instance
  | torus _ _ =>
      change SigmaFinite (Measure.count : Measure ℤ)
      infer_instance

/-- Canonical universal-cover additive quotient homomorphism `ℝ →+ PrimalFactor s`. -/
def factorQuot : (s : FactorSpec) → ℝ →+ PrimalFactor s
  | .real => AddMonoidHom.id ℝ
  | .torus period _ => QuotientAddGroup.mk' (AddSubgroup.zmultiples period)

/-- Canonical additive frequency embedding `DualFactor s →+ ℝ` (`ξ ↦ ξ` on `.real`,
`k ↦ k / period` on `.torus period _`). -/
@[expose]
def dualFactorFreq : (s : FactorSpec) → DualFactor s →+ ℝ
  | .real => AddMonoidHom.id ℝ
  | .torus period _ =>
    { toFun := fun k : ℤ ↦ (k : ℝ) / period
      map_zero' := by simp
      map_add' := fun a b ↦ by push_cast; ring }

/-- Unitary Fourier character `e^{-2π i ξ x}` on `DualFactor s × PrimalFactor s`. -/
def factorChar : (s : FactorSpec) → DualFactor s → PrimalFactor s → ℂ
  | .real, ξ, x => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))
  | .torus period _, k, x => (@fourier period (-k) x : ℂ)

/-- Frequency embedding `dualFactorFreq s` is injective for every `s : FactorSpec`. -/
theorem dualFactorFreq_injective (s : FactorSpec) : Function.Injective (dualFactorFreq s) := by
  cases s with
  | real =>
      intro a b hab
      exact hab
  | torus period hpos =>
      intro a b hab
      change (a : ℝ) / period = (b : ℝ) / period at hab
      have hcast : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpos.ne').mp hab
      exact Int.cast_injective hcast

/-- Covering quotient `factorQuot s` is surjective for every `s : FactorSpec`. -/
theorem factorQuot_surjective (s : FactorSpec) : Function.Surjective (factorQuot s) := by
  cases s with
  | real =>
      intro x
      exact ⟨x, rfl⟩
  | torus period _ =>
      exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples period)

/-- Continuity of `factorQuot s : ℝ → PrimalFactor s`. -/
theorem continuous_factorQuot (s : FactorSpec) : Continuous (factorQuot s) := by
  cases s with
  | real =>
      change Continuous (id : ℝ → ℝ)
      exact continuous_id
  | torus period _ =>
      change Continuous (QuotientAddGroup.mk' (AddSubgroup.zmultiples period))
      exact continuous_quotient_mk'

/-- On lifted real coordinates `r : ℝ`, `factorChar s ξ (factorQuot s r)` equals
`exp(-2π i (dualFactorFreq s ξ) r)` uniformly across both real and toroidal factors. -/
theorem factorChar_quot_apply (s : FactorSpec) (ξ : DualFactor s) (r : ℝ) :
    factorChar s ξ (factorQuot s r) =
      Complex.exp (-2 * Real.pi * Complex.I * (dualFactorFreq s ξ : ℂ) * (r : ℂ)) := by
  cases s with
  | real => rfl
  | torus period _ =>
      change (fourier (-ξ) (r : AddCircle period) : ℂ) =
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ : ℝ) / period : ℝ) : ℂ) * (r : ℂ))
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring

/-- Every `factorChar s ξ x` lies on the complex unit circle (`‖factorChar s ξ x‖ = 1`). -/
@[simp]
theorem norm_factorChar (s : FactorSpec) (ξ : DualFactor s) (x : PrimalFactor s) :
    ‖factorChar s ξ x‖ = 1 := by
  obtain ⟨r, rfl⟩ := factorQuot_surjective s x
  rw [factorChar_quot_apply]
  have hre : (-2 * Real.pi * Complex.I * (dualFactorFreq s ξ : ℂ) * (r : ℂ)).re = 0 := by
    simp [mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_zero]

@[simp]
theorem factorChar_zero_left (s : FactorSpec) (x : PrimalFactor s) :
    factorChar s 0 x = 1 := by
  obtain ⟨r, rfl⟩ := factorQuot_surjective s x
  rw [factorChar_quot_apply, map_zero]
  simp

@[simp]
theorem factorChar_zero_right (s : FactorSpec) (ξ : DualFactor s) :
    factorChar s ξ 0 = 1 := by
  rw [← map_zero (factorQuot s), factorChar_quot_apply]
  simp

theorem factorChar_add_left (s : FactorSpec) (ξ η : DualFactor s) (x : PrimalFactor s) :
    factorChar s (ξ + η) x = factorChar s ξ x * factorChar s η x := by
  obtain ⟨r, rfl⟩ := factorQuot_surjective s x
  simp only [factorChar_quot_apply, map_add, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem factorChar_add_right (s : FactorSpec) (ξ : DualFactor s) (x y : PrimalFactor s) :
    factorChar s ξ (x + y) = factorChar s ξ x * factorChar s ξ y := by
  obtain ⟨rx, rfl⟩ := factorQuot_surjective s x
  obtain ⟨ry, rfl⟩ := factorQuot_surjective s y
  rw [← map_add (factorQuot s)]
  simp only [factorChar_quot_apply, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem factorChar_neg_left (s : FactorSpec) (ξ : DualFactor s) (x : PrimalFactor s) :
    factorChar s (-ξ) x = starRingEnd ℂ (factorChar s ξ x) := by
  obtain ⟨r, rfl⟩ := factorQuot_surjective s x
  rw [factorChar_quot_apply, factorChar_quot_apply, map_neg, Complex.ofReal_neg,
    ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofReal 2]
  ring

/-! ### Part 2: Product Domain `Γ`, Dual Group `Γ̂`, Measures, and Characters -/

/-- The `d`-dimensional `ℓ²`-metrized mixed Euclidean-torus product group
`Γ = WithLp 2 (∀ i : Fin d, PrimalFactor (γ i))`. -/
abbrev PrimalDomain {d : ℕ} (γ : Fin d → FactorSpec) : Type :=
  WithLp 2 (∀ i : Fin d, PrimalFactor (γ i))

/-- The Pontryagin dual group `Γ̂ = ∀ i : Fin d, DualFactor (γ i)`. -/
abbrev DualDomain {d : ℕ} (γ : Fin d → FactorSpec) : Type :=
  ∀ i : Fin d, DualFactor (γ i)

/-- Product arc-length / Lebesgue Haar measure on `PrimalDomain γ`. -/
def primalMeasure {d : ℕ} (γ : Fin d → FactorSpec) : Measure (PrimalDomain γ) :=
  (Measure.pi fun i : Fin d ↦ primalFactorMeasure (γ i)).map
    (WithLp.equiv 2 (∀ i : Fin d, PrimalFactor (γ i))).symm

/-- Product Lebesgue / counting Haar measure on `DualDomain γ`. -/
@[expose]
def dualMeasure {d : ℕ} (γ : Fin d → FactorSpec) : Measure (DualDomain γ) :=
  Measure.pi fun i : Fin d ↦ dualFactorMeasure (γ i)

theorem dualMeasure_def {d : ℕ} (γ : Fin d → FactorSpec) :
    dualMeasure γ = Measure.pi fun i : Fin d ↦ dualFactorMeasure (γ i) := by rfl

/-- Additive frequency embedding `Γ̂ →+ EuclideanSpace ℝ (Fin d)` sending `ξ` to the vector with
`i`-th component `dualFactorFreq (γ i) (ξ i)`. -/
@[expose]
def dualFreq {d : ℕ} (γ : Fin d → FactorSpec) :
    DualDomain γ →+ EuclideanSpace ℝ (Fin d) where
  toFun ξ := WithLp.toLp 2 fun i : Fin d ↦ dualFactorFreq (γ i) (ξ i)
  map_zero' := by ext i; simp
  map_add' ξ η := by ext i; simp

@[simp]
theorem dualFreq_apply {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) (i : Fin d) :
    (dualFreq γ ξ).ofLp i = dualFactorFreq (γ i) (ξ i) := by rfl

/-- Induced Euclidean norm `|ξ| = ‖dualFreq γ ξ‖` on `DualDomain γ`. -/
@[expose]
def dualNorm {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) : ℝ :=
  ‖dualFreq γ ξ‖

theorem dualNorm_def {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    dualNorm γ ξ = ‖dualFreq γ ξ‖ := by rfl

/-- Universal-cover additive quotient map `EuclideanSpace ℝ (Fin d) →+ PrimalDomain γ`. -/
@[expose]
def primalQuot {d : ℕ} (γ : Fin d → FactorSpec) :
    EuclideanSpace ℝ (Fin d) →+ PrimalDomain γ where
  toFun r := WithLp.toLp 2 fun i : Fin d ↦ factorQuot (γ i) (r.ofLp i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

@[simp]
theorem primalQuot_apply {d : ℕ} (γ : Fin d → FactorSpec)
    (r : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (primalQuot γ r).ofLp i = factorQuot (γ i) (r.ofLp i) := by rfl

/-- Product Fourier character `∏ i, factorChar (γ i) (ξ i) (x i)` on
`DualDomain γ × PrimalDomain γ`. -/
@[expose]
def productChar {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) (x : PrimalDomain γ) : ℂ :=
  ∏ i : Fin d, factorChar (γ i) (ξ i) (x.ofLp i)

/-- Subset `R_Γ ⊆ Fin d` of real-line factor indices. -/
@[expose]
def realCoords {d : ℕ} (γ : Fin d → FactorSpec) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ (γ i).isReal = true

theorem realCoords_def {d : ℕ} (γ : Fin d → FactorSpec) :
    realCoords γ = Finset.univ.filter fun i : Fin d ↦ (γ i).isReal = true := by rfl

/-- Subset `T_Γ ⊆ Fin d` of toroidal factor indices (`(realCoords γ)ᶜ`). -/
@[expose]
def torusCoords {d : ℕ} (γ : Fin d → FactorSpec) : Finset (Fin d) :=
  (realCoords γ)ᶜ

theorem torusCoords_def {d : ℕ} (γ : Fin d → FactorSpec) :
    torusCoords γ = (realCoords γ)ᶜ := by rfl

/-- Product of toroidal period lengths `∏ i ∈ T_Γ, L_i` (`1` when `T_Γ = ∅`). -/
def torusVolume {d : ℕ} (γ : Fin d → FactorSpec) : ℝ :=
  ∏ i ∈ torusCoords γ, (γ i).periodVal

/-- Unitary Fourier transform normalization factor `(√(∏_{i ∈ T_Γ} L_i))⁻¹`. -/
def fourierNormFactor {d : ℕ} (γ : Fin d → FactorSpec) : ℝ :=
  (Real.sqrt (torusVolume γ))⁻¹

/-- Injectivity of `dualFreq γ : DualDomain γ →+ EuclideanSpace ℝ (Fin d)`. -/
theorem dualFreq_injective {d : ℕ} (γ : Fin d → FactorSpec) :
    Function.Injective (dualFreq γ) := by
  intro ξ η h
  funext i
  have hi : (dualFreq γ ξ).ofLp i = (dualFreq γ η).ofLp i := congrArg (fun v ↦ v.ofLp i) h
  exact dualFactorFreq_injective (γ i) hi

theorem dualNorm_nonneg {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    0 ≤ dualNorm γ ξ :=
  norm_nonneg _

@[simp]
theorem dualNorm_eq_zero_iff {d : ℕ} (γ : Fin d → FactorSpec) {ξ : DualDomain γ} :
    dualNorm γ ξ = 0 ↔ ξ = 0 := by
  rw [dualNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ dualFreq_injective γ (by simpa using h), fun h ↦ by simp [h]⟩

@[simp]
theorem dualNorm_zero {d : ℕ} (γ : Fin d → FactorSpec) : dualNorm γ 0 = 0 := by
  simp [dualNorm_def]

@[simp]
theorem dualNorm_neg {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    dualNorm γ (-ξ) = dualNorm γ ξ := by
  simp [dualNorm_def]

theorem torusVolume_pos {d : ℕ} (γ : Fin d → FactorSpec) : 0 < torusVolume γ :=
  Finset.prod_pos fun i _ ↦ (γ i).periodVal_pos

theorem fourierNormFactor_pos {d : ℕ} (γ : Fin d → FactorSpec) : 0 < fourierNormFactor γ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (torusVolume_pos γ))

@[simp]
theorem norm_productChar {d : ℕ} (γ : Fin d → FactorSpec)
    (ξ : DualDomain γ) (x : PrimalDomain γ) :
    ‖productChar γ ξ x‖ = 1 := by
  rw [productChar, norm_prod]
  simp

/-- On lifted Euclidean coordinates `r : EuclideanSpace ℝ (Fin d)`, the product character equals
`exp(-2π i (inner ℝ (dualFreq γ ξ) r))`. -/
theorem productChar_quot_apply {d : ℕ} (γ : Fin d → FactorSpec)
    (ξ : DualDomain γ) (r : EuclideanSpace ℝ (Fin d)) :
    productChar γ ξ (primalQuot γ r) =
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (dualFreq γ ξ) r : ℂ)) := by
  rw [productChar]
  simp_rw [primalQuot_apply, factorChar_quot_apply, ← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, dualFreq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Part 3: Coordinate Masking, Cross-Section Admissibility, and Reorderings -/

/-- Coordinate masking `x_E` on a finite product `∀ i : Fin d, X i`, keeping entries in `E` and
zeroing entries outside `E`. -/
def coordMask {d : ℕ} {X : Fin d → Type*} [∀ i, Zero (X i)]
    (E : Finset (Fin d)) (x : ∀ i, X i) : ∀ i, X i :=
  fun i ↦ if i ∈ E then x i else 0

theorem coordMask_def {d : ℕ} {X : Fin d → Type*} [∀ i, Zero (X i)]
    (E : Finset (Fin d)) (x : ∀ i, X i) (i : Fin d) :
    coordMask E x i = if i ∈ E then x i else 0 := by rfl

/-- Decomposition `x_E + x_{Eᶜ} = x` on any product of additive monoids. -/
@[simp]
theorem coordMask_add_compl {d : ℕ} {X : Fin d → Type*} [∀ i, AddZeroClass (X i)]
    (E : Finset (Fin d)) (x : ∀ i, X i) :
    coordMask E x + coordMask Eᶜ x = x := by
  funext i
  simp only [Pi.add_apply, coordMask_def, Finset.mem_compl]
  by_cases hi : i ∈ E <;> simp [hi]

/-- Real-coordinate component `x_{R_Γ}` in `PrimalDomain γ`. -/
def primalRealPart {d : ℕ} (γ : Fin d → FactorSpec) (x : PrimalDomain γ) : PrimalDomain γ :=
  WithLp.toLp 2 (coordMask (realCoords γ) x.ofLp)

/-- Toroidal-coordinate component `x_{T_Γ}` in `PrimalDomain γ`. -/
def primalTorusPart {d : ℕ} (γ : Fin d → FactorSpec) (x : PrimalDomain γ) : PrimalDomain γ :=
  WithLp.toLp 2 (coordMask (torusCoords γ) x.ofLp)

/-- Direct-sum decomposition `x_{R_Γ} + x_{T_Γ} = x` in `PrimalDomain γ`. -/
@[simp]
theorem primalRealPart_add_primalTorusPart {d : ℕ} (γ : Fin d → FactorSpec)
    (x : PrimalDomain γ) :
    primalRealPart γ x + primalTorusPart γ x = x := by
  ext i
  exact congrFun (coordMask_add_compl (realCoords γ) x.ofLp) i

/-- Real-coordinate component `ξ_{R_Γ}` in `DualDomain γ`. -/
def dualRealPart {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) : DualDomain γ :=
  coordMask (realCoords γ) ξ

/-- Toroidal-coordinate component `ξ_{T_Γ}` in `DualDomain γ`. -/
def dualTorusPart {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) : DualDomain γ :=
  coordMask (torusCoords γ) ξ

/-- Direct-sum decomposition `ξ_{R_Γ} + ξ_{T_Γ} = ξ` in `DualDomain γ`. -/
@[simp]
theorem dualRealPart_add_dualTorusPart {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    dualRealPart γ ξ + dualTorusPart γ ξ = ξ :=
  coordMask_add_compl (realCoords γ) ξ

/-- Admissible cross-section condition: either full periodicity (`realCoords γ = ∅`) or the first
coordinate is non-periodic (`0 ∈ realCoords γ`, allowing full `ℝ^d` and partial periodicity
orthogonal to `e_1`). -/
@[expose]
def IsAdmissibleCrossSection {d : ℕ} (γ : Fin d → FactorSpec) : Prop :=
  realCoords γ = ∅ ∨ ∃ h0 : 0 < d, ⟨0, h0⟩ ∈ realCoords γ

theorem isAdmissibleCrossSection_def {d : ℕ} (γ : Fin d → FactorSpec) :
    IsAdmissibleCrossSection γ ↔
      (realCoords γ = ∅ ∨ ∃ h0 : 0 < d, ⟨0, h0⟩ ∈ realCoords γ) := Iff.rfl

/-- Three-branch structural characterization of `IsAdmissibleCrossSection γ`: either
`R_Γ = ∅`, `R_Γ = {0}`, or `0 ∈ R_Γ` with `|R_Γ| ≥ 2`. -/
theorem isAdmissibleCrossSection_trichotomy {d : ℕ} (γ : Fin d → FactorSpec) :
    IsAdmissibleCrossSection γ ↔
      (realCoords γ = ∅ ∨
        (∃ h0 : 0 < d, realCoords γ = {⟨0, h0⟩}) ∨
        (∃ h0 : 0 < d, ⟨0, h0⟩ ∈ realCoords γ ∧ 2 ≤ (realCoords γ).card)) := by
  constructor
  · rintro (hempty | ⟨h0, hmem⟩)
    · exact Or.inl hempty
    · by_cases hcard : (realCoords γ).card ≤ 1
      · have heq : realCoords γ = {⟨0, h0⟩} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hmem, fun j hj ↦ ?_⟩
          exact Finset.card_le_one.mp hcard j hj ⟨0, h0⟩ hmem
        exact Or.inr (Or.inl ⟨h0, heq⟩)
      · exact Or.inr (Or.inr ⟨h0, hmem, by omega⟩)
  · rintro (hempty | ⟨h0, heq⟩ | ⟨h0, hmem, _⟩)
    · exact Or.inl hempty
    · exact Or.inr ⟨h0, by simp [heq]⟩
    · exact Or.inr ⟨h0, hmem⟩

/-- The partially periodic cross-section `(L_1 𝕋) × ℝ` (`![.torus L hL, .real]`) violates
`IsAdmissibleCrossSection`. -/
theorem not_isAdmissibleCrossSection_torus_real (L : ℝ) (hL : 0 < L) :
    ¬ IsAdmissibleCrossSection (![FactorSpec.torus L hL, FactorSpec.real]) := by
  rintro (hempty | ⟨_, h0mem⟩)
  · have h1 : (1 : Fin 2) ∈ realCoords (![FactorSpec.torus L hL, FactorSpec.real]) := by
      simp [realCoords]
    rw [hempty] at h1
    exact Finset.notMem_empty _ h1
  · simp [realCoords] at h0mem

/-- Extension of a `d`-dimensional cross-section `γ` to the `(d + 1)`-dimensional ambient product
`Σ × ℝ` by appending a `.real` vertical coordinate at `Fin.last d`. -/
@[expose]
def extendByReal {d : ℕ} (γ : Fin d → FactorSpec) : Fin (d + 1) → FactorSpec :=
  Fin.snoc γ FactorSpec.real

/-- Coordinate-reordering additive equivalence `𝒫_g : PrimalDomain γ ≃+ PrimalDomain (γ ∘ g)` for
`g : Equiv.Perm (Fin d)`. -/
def primalReorderAddEquiv {d : ℕ} (g : Equiv.Perm (Fin d)) (γ : Fin d → FactorSpec) :
    PrimalDomain γ ≃+ PrimalDomain (γ ∘ g) where
  toFun x := WithLp.toLp 2 (Equiv.piCongrLeft' (fun i ↦ PrimalFactor (γ i)) g.symm x.ofLp)
  invFun y := WithLp.toLp 2 ((Equiv.piCongrLeft' (fun i ↦ PrimalFactor (γ i)) g.symm).symm y.ofLp)
  left_inv x := by
    ext i
    exact congrFun
      ((Equiv.piCongrLeft' (fun k ↦ PrimalFactor (γ k)) g.symm).symm_apply_apply x.ofLp) i
  right_inv y := by
    ext i
    exact congrFun
      ((Equiv.piCongrLeft' (fun k ↦ PrimalFactor (γ k)) g.symm).apply_symm_apply y.ofLp) i
  map_add' _ _ := by ext i; rfl

/-- Coordinate-reordering additive equivalence `𝒫_g : DualDomain γ ≃+ DualDomain (γ ∘ g)`. -/
def dualReorderAddEquiv {d : ℕ} (g : Equiv.Perm (Fin d)) (γ : Fin d → FactorSpec) :
    DualDomain γ ≃+ DualDomain (γ ∘ g) where
  toFun := Equiv.piCongrLeft' (fun i ↦ DualFactor (γ i)) g.symm
  invFun := (Equiv.piCongrLeft' (fun i ↦ DualFactor (γ i)) g.symm).symm
  left_inv := (Equiv.piCongrLeft' (fun i ↦ DualFactor (γ i)) g.symm).symm_apply_apply
  right_inv := (Equiv.piCongrLeft' (fun i ↦ DualFactor (γ i)) g.symm).apply_symm_apply
  map_add' _ _ := by funext i; rfl

/-- Function pullback equivalence `σ_g : (PrimalDomain γ → Y) ≃ (PrimalDomain (γ ∘ g) → Y)` via
`σ_g f = f ∘ 𝒫_g⁻¹`. -/
def pullbackReorder {d : ℕ} (g : Equiv.Perm (Fin d)) (γ : Fin d → FactorSpec) (Y : Type*) :
    (PrimalDomain γ → Y) ≃ (PrimalDomain (γ ∘ g) → Y) :=
  Equiv.arrowCongr (primalReorderAddEquiv g γ).toEquiv (Equiv.refl Y)

@[simp]
theorem pullbackReorder_symm_apply {d : ℕ} (g : Equiv.Perm (Fin d)) (γ : Fin d → FactorSpec)
    {Y : Type*} (f : PrimalDomain (γ ∘ g) → Y) (x : PrimalDomain γ) :
    (pullbackReorder g γ Y).symm f x = f (primalReorderAddEquiv g γ x) := by rfl

/-- Coordinate reordering `primalReorderAddEquiv g γ` is an isometry. -/
theorem isometry_primalReorderAddEquiv {d : ℕ} (g : Equiv.Perm (Fin d))
    (γ : Fin d → FactorSpec) :
    Isometry (primalReorderAddEquiv g γ) := by
  refine AddMonoidHomClass.isometry_of_norm (primalReorderAddEquiv g γ) fun x ↦ ?_
  rw [PiLp.norm_eq_of_nat 2 (by norm_num), PiLp.norm_eq_of_nat 2 (by norm_num)]
  dsimp [primalReorderAddEquiv]
  congr 1
  exact Equiv.sum_comp g fun i ↦ ‖x.ofLp i‖ ^ 2

/-- Dual coordinate reordering `dualReorderAddEquiv g γ` preserves `dualNorm`. -/
@[simp]
theorem dualNorm_dualReorderAddEquiv {d : ℕ} (g : Equiv.Perm (Fin d))
    (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    dualNorm (γ ∘ g) (dualReorderAddEquiv g γ ξ) = dualNorm γ ξ := by
  rw [dualNorm_def, dualNorm_def, PiLp.norm_eq_of_nat 2 (by norm_num),
    PiLp.norm_eq_of_nat 2 (by norm_num)]
  dsimp [dualReorderAddEquiv, dualFreq]
  congr 1
  exact Equiv.sum_comp g fun i ↦ ‖dualFactorFreq (γ i) (ξ i)‖ ^ 2

/-- Product characters are invariant under simultaneous primal and dual coordinate reordering. -/
theorem productChar_reorder {d : ℕ} (g : Equiv.Perm (Fin d)) (γ : Fin d → FactorSpec)
    (ξ : DualDomain γ) (x : PrimalDomain γ) :
    productChar (γ ∘ g) (dualReorderAddEquiv g γ ξ) (primalReorderAddEquiv g γ x) =
      productChar γ ξ x := by
  dsimp [productChar, dualReorderAddEquiv, primalReorderAddEquiv]
  exact Equiv.prod_comp g fun i ↦ factorChar (γ i) (ξ i) (x.ofLp i)

/-! ### Part 4: Low-Frequency Cutoff `r_Γ` and Vanishing of Toroidal Modes -/

/-- Low-frequency ball radius `r_Γ ∈ (0, 1]`: equal to `1` when `T_Γ = ∅`, and
`min 1 (min_{i ∈ T_Γ} L_i⁻¹)` when `T_Γ` is nonempty. -/
def lowFreqRadius {d : ℕ} (γ : Fin d → FactorSpec) : ℝ :=
  if h : (torusCoords γ).Nonempty then
    min 1 ((torusCoords γ).inf' h fun i ↦ ((γ i).periodVal)⁻¹)
  else
    1

theorem lowFreqRadius_def {d : ℕ} (γ : Fin d → FactorSpec) :
    lowFreqRadius γ =
      if h : (torusCoords γ).Nonempty then
        min 1 ((torusCoords γ).inf' h fun i ↦ ((γ i).periodVal)⁻¹)
      else 1 := by rfl

theorem lowFreqRadius_pos {d : ℕ} (γ : Fin d → FactorSpec) : 0 < lowFreqRadius γ := by
  rw [lowFreqRadius_def]
  split_ifs with h
  · refine lt_min one_pos ?_
    rw [Finset.lt_inf'_iff]
    intro i _
    exact inv_pos.mpr (γ i).periodVal_pos
  · exact one_pos

theorem lowFreqRadius_le_one {d : ℕ} (γ : Fin d → FactorSpec) : lowFreqRadius γ ≤ 1 := by
  rw [lowFreqRadius_def]
  split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

private theorem torus_dualFactor_eq_zero {s : FactorSpec} (hs : s.isReal = false)
    {ξ : DualFactor s} (hlt : |dualFactorFreq s ξ| < s.periodVal⁻¹) : ξ = 0 := by
  cases s with
  | real => simp at hs
  | torus period hpos =>
      change |(ξ : ℝ) / period| < period⁻¹ at hlt
      rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, inv_mul_cancel₀ hpos.ne'] at hlt
      have hcast : ((|ξ| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa [Int.cast_abs] using hlt
      have habs : |ξ| < 1 := Int.cast_lt.mp hcast
      exact Int.abs_lt_one_iff.mp habs

/-- Any frequency `ξ ∈ DualDomain γ` with `dualNorm γ ξ < lowFreqRadius γ` has vanishing
toroidal mode `ξ i = 0` for every `i ∈ torusCoords γ`. -/
theorem torus_coord_eq_zero_of_dualNorm_lt_lowFreqRadius {d : ℕ} (γ : Fin d → FactorSpec)
    {ξ : DualDomain γ} (hξ : dualNorm γ ξ < lowFreqRadius γ) {i : Fin d}
    (hi : i ∈ torusCoords γ) :
    ξ i = 0 := by
  have hne : (torusCoords γ).Nonempty := ⟨i, hi⟩
  have hle_r : lowFreqRadius γ ≤ ((γ i).periodVal)⁻¹ := by
    rw [lowFreqRadius_def]
    simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hi)
  have hcoord : |dualFactorFreq (γ i) (ξ i)| ≤ dualNorm γ ξ := by
    have := PiLp.norm_apply_le (dualFreq γ ξ) i
    simpa [dualNorm_def, Real.norm_eq_abs] using this
  have hlt : |dualFactorFreq (γ i) (ξ i)| < ((γ i).periodVal)⁻¹ :=
    lt_of_le_of_lt hcoord (lt_of_lt_of_le hξ hle_r)
  have hnotreal : (γ i).isReal = false := by
    simp only [torusCoords, Finset.mem_compl, realCoords, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    exact Bool.eq_false_iff.mpr hi
  exact torus_dualFactor_eq_zero hnotreal hlt

/-- Low-frequency modes `dualNorm γ ξ < lowFreqRadius γ` have `dualTorusPart γ ξ = 0` (so they
lie purely in the real dual subgroup `Γ̂_R`). -/
theorem dualTorusPart_eq_zero_of_dualNorm_lt_lowFreqRadius {d : ℕ} (γ : Fin d → FactorSpec)
    {ξ : DualDomain γ} (hξ : dualNorm γ ξ < lowFreqRadius γ) :
    dualTorusPart γ ξ = 0 := by
  funext i
  simp only [dualTorusPart, coordMask_def, Pi.zero_apply]
  split_ifs with hi
  · exact torus_coord_eq_zero_of_dualNorm_lt_lowFreqRadius γ hξ hi
  · rfl

/-! ### Part 5: Covering Smoothness, `C^k_b` / `C^k_0`, Schwartz Spaces, and Fourier Integrals -/

/-- A function `F : EuclideanSpace ℝ (Fin d) → V` is periodic along the toroidal periods of `γ`
if `F = f ∘ primalQuot γ` for some `f : PrimalDomain γ → V`. -/
def IsPeriodicLift {d : ℕ} (γ : Fin d → FactorSpec) {V : Type*}
    (F : EuclideanSpace ℝ (Fin d) → V) : Prop :=
  ∃ f : PrimalDomain γ → V, F = f ∘ primalQuot γ

/-- `C^k` regularity of `f : PrimalDomain γ → V` on an open set `U ⊆ PrimalDomain γ`, defined via
its universal-cover pullback `f ∘ primalQuot γ` on `(primalQuot γ)⁻¹' U`. -/
def IsCkOnPrimal {d : ℕ} (γ : Fin d → FactorSpec) (k : WithTop ℕ∞)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (PrimalDomain γ)) (f : PrimalDomain γ → V) : Prop :=
  ContDiffOn ℝ k (f ∘ primalQuot γ) (primalQuot γ ⁻¹' U)

/-- Global `C^∞` smoothness on `PrimalDomain γ`. -/
def IsSmoothOnPrimal {d : ℕ} (γ : Fin d → FactorSpec)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : PrimalDomain γ → V) : Prop :=
  ContDiff ℝ (⊤ : WithTop ℕ∞) (f ∘ primalQuot γ)

/-- Predicate `f ∈ C^k_b(U; V)`: `f` is `C^k` on `U` and all iterated Fréchet derivatives of its
covering lift up to order `k` are uniformly bounded on `(primalQuot γ)⁻¹' U`. -/
def BoundedContinuousCk {d : ℕ} (γ : Fin d → FactorSpec) (k : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (PrimalDomain γ)) (f : PrimalDomain γ → V) : Prop :=
  IsCkOnPrimal γ k U f ∧
    ∀ j ≤ k, ∃ M : ℝ, ∀ r ∈ primalQuot γ ⁻¹' U, ‖iteratedFDeriv ℝ j (f ∘ primalQuot γ) r‖ ≤ M

/-- Predicate `f ∈ C^k_0(Γ; V)`: `f ∈ C^k_b(univ; V)` and all iterated derivatives up to order `k`
vanish as `‖x_{R_Γ}‖ → ∞`. -/
def VanishingAtRealInftyCk {d : ℕ} (γ : Fin d → FactorSpec) (k : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : PrimalDomain γ → V) : Prop :=
  BoundedContinuousCk γ k Set.univ f ∧
    ∀ j ≤ k, ∀ ε > 0, ∃ R > 0, ∀ r : EuclideanSpace ℝ (Fin d),
      R ≤ ‖coordMask (realCoords γ) r.ofLp‖ →
        ‖iteratedFDeriv ℝ j (f ∘ primalQuot γ) r‖ < ε

/-- Schwartz test functions `𝒮(Γ; ℂ)` on `PrimalDomain γ`: smooth functions whose derivatives of
every order decay faster than every polynomial in the real coordinates `R_Γ`. -/
structure ProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) : Type where
  /-- Underlying complex-valued function on `Γ`. -/
  toFun : PrimalDomain γ → ℂ
  /-- Smoothness of the universal-cover lift. -/
  smooth' : ContDiff ℝ (⊤ : WithTop ℕ∞) (toFun ∘ primalQuot γ)
  /-- Rapid decay of all derivatives in the non-compact coordinates `R_Γ`. -/
  decay' : ∀ m j : ℕ, ∃ C : ℝ, ∀ r : EuclideanSpace ℝ (Fin d),
    (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
      ‖iteratedFDeriv ℝ j (toFun ∘ primalQuot γ) r‖ ≤ C

/-- Dual Schwartz functions `𝒮(Γ̂; ℂ)` on `DualDomain γ` with rapid decay across `Γ̂`. -/
structure DualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) : Type where
  /-- Underlying complex-valued function on `Γ̂`. -/
  toFun : DualDomain γ → ℂ
  /-- Rapid decay across `Γ̂`. -/
  decay' : ∀ m : ℕ, ∃ C : ℝ, ∀ ξ : DualDomain γ,
    (1 + dualNorm γ ξ) ^ m * ‖toFun ξ‖ ≤ C

@[ext]
theorem ProductSchwartz.ext {d : ℕ} {γ : Fin d → FactorSpec}
    {φ ψ : ProductSchwartz γ} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

@[ext]
theorem DualSchwartz.ext {d : ℕ} {γ : Fin d → FactorSpec}
    {φ ψ : DualSchwartz γ} (h : ∀ ξ, φ.toFun ξ = ψ.toFun ξ) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

/-- Underlying function projection `ProductSchwartz.toFun` is injective. -/
theorem ProductSchwartz.toFun_injective {d : ℕ} (γ : Fin d → FactorSpec) :
    Function.Injective (@ProductSchwartz.toFun d γ) :=
  fun _ _ h ↦ ProductSchwartz.ext (congrFun h)

/-- Underlying function projection `DualSchwartz.toFun` is injective. -/
theorem DualSchwartz.toFun_injective {d : ℕ} (γ : Fin d → FactorSpec) :
    Function.Injective (@DualSchwartz.toFun d γ) :=
  fun _ _ h ↦ DualSchwartz.ext (congrFun h)

instance instZeroProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Zero (ProductSchwartz γ) where
  zero :=
    { toFun := 0
      smooth' := contDiff_const
      decay' := fun _ _ ↦ ⟨0, fun _ ↦ by simp [Function.comp_def]⟩ }

instance instAddProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Add (ProductSchwartz γ) where
  add φ ψ :=
    { toFun := φ.toFun + ψ.toFun
      smooth' := φ.smooth'.add ψ.smooth'
      decay' := fun m j ↦ by
        obtain ⟨C₁, hC₁⟩ := φ.decay' m j
        obtain ⟨C₂, hC₂⟩ := ψ.decay' m j
        refine ⟨C₁ + C₂, fun r ↦ ?_⟩
        have hcomp : ((φ.toFun + ψ.toFun) ∘ primalQuot γ) =
            (φ.toFun ∘ primalQuot γ) + (ψ.toFun ∘ primalQuot γ) := rfl
        rw [hcomp, iteratedFDeriv_add_apply (φ.smooth'.contDiffAt.of_le le_top)
          (ψ.smooth'.contDiffAt.of_le le_top)]
        have hpos : 0 ≤ (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m := by positivity
        calc
          (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
              ‖iteratedFDeriv ℝ j (φ.toFun ∘ primalQuot γ) r +
                iteratedFDeriv ℝ j (ψ.toFun ∘ primalQuot γ) r‖
            ≤ (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
                (‖iteratedFDeriv ℝ j (φ.toFun ∘ primalQuot γ) r‖ +
                  ‖iteratedFDeriv ℝ j (ψ.toFun ∘ primalQuot γ) r‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hpos
          _ = (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
                ‖iteratedFDeriv ℝ j (φ.toFun ∘ primalQuot γ) r‖ +
              (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
                ‖iteratedFDeriv ℝ j (ψ.toFun ∘ primalQuot γ) r‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ r) (hC₂ r) }

instance instNegProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Neg (ProductSchwartz γ) where
  neg φ :=
    { toFun := -φ.toFun
      smooth' := φ.smooth'.neg
      decay' := fun m j ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m j
        refine ⟨C, fun r ↦ ?_⟩
        have hcomp : ((-φ.toFun) ∘ primalQuot γ) = -(φ.toFun ∘ primalQuot γ) := rfl
        rw [hcomp, iteratedFDeriv_neg_apply, norm_neg]
        exact hC r }

instance instSubProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Sub (ProductSchwartz γ) where
  sub φ ψ := φ + -ψ

instance instSMulComplexProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    SMul ℂ (ProductSchwartz γ) where
  smul c φ :=
    { toFun := c • φ.toFun
      smooth' := contDiff_const.smul φ.smooth'
      decay' := fun m j ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m j
        refine ⟨‖c‖ * (|C| + 1), fun r ↦ ?_⟩
        have hcomp : ((c • φ.toFun) ∘ primalQuot γ) = c • (φ.toFun ∘ primalQuot γ) := rfl
        rw [hcomp, iteratedFDeriv_const_smul_apply (φ.smooth'.contDiffAt.of_le le_top),
          norm_smul]
        calc
          (1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
              (‖c‖ * ‖iteratedFDeriv ℝ j (φ.toFun ∘ primalQuot γ) r‖)
            = ‖c‖ * ((1 + ‖coordMask (realCoords γ) r.ofLp‖) ^ m *
                ‖iteratedFDeriv ℝ j (φ.toFun ∘ primalQuot γ) r‖) := by ring
          _ ≤ ‖c‖ * (|C| + 1) :=
              mul_le_mul_of_nonneg_left
                ((hC r).trans ((le_abs_self C).trans (by linarith))) (norm_nonneg c) }

instance instSMulNatProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    SMul ℕ (ProductSchwartz γ) where
  smul n φ := (n : ℂ) • φ

instance instSMulIntProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    SMul ℤ (ProductSchwartz γ) where
  smul z φ := (z : ℂ) • φ

instance instAddCommGroupProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    AddCommGroup (ProductSchwartz γ) := by
  exact (ProductSchwartz.toFun_injective γ).addCommGroup ProductSchwartz.toFun
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun φ n ↦ funext fun x ↦ Nat.cast_smul_eq_nsmul ℂ n (φ.toFun x))
    (fun φ z ↦ funext fun x ↦ Int.cast_smul_eq_zsmul ℂ z (φ.toFun x))

instance instModuleComplexProductSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Module ℂ (ProductSchwartz γ) := by
  exact (ProductSchwartz.toFun_injective γ).module ℂ
    { toFun := ProductSchwartz.toFun
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instZeroDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Zero (DualSchwartz γ) where
  zero := { toFun := 0, decay' := fun _ ↦ ⟨0, fun _ ↦ by simp⟩ }

instance instAddDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Add (DualSchwartz γ) where
  add φ ψ :=
    { toFun := φ.toFun + ψ.toFun
      decay' := fun m ↦ by
        obtain ⟨C₁, hC₁⟩ := φ.decay' m
        obtain ⟨C₂, hC₂⟩ := ψ.decay' m
        refine ⟨C₁ + C₂, fun ξ ↦ ?_⟩
        have hpos : 0 ≤ (1 + dualNorm γ ξ) ^ m := by
          exact pow_nonneg (by linarith [dualNorm_nonneg γ ξ]) m
        calc
          (1 + dualNorm γ ξ) ^ m * ‖φ.toFun ξ + ψ.toFun ξ‖
            ≤ (1 + dualNorm γ ξ) ^ m * (‖φ.toFun ξ‖ + ‖ψ.toFun ξ‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hpos
          _ = (1 + dualNorm γ ξ) ^ m * ‖φ.toFun ξ‖ +
                (1 + dualNorm γ ξ) ^ m * ‖ψ.toFun ξ‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ ξ) (hC₂ ξ) }

instance instNegDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Neg (DualSchwartz γ) where
  neg φ :=
    { toFun := -φ.toFun
      decay' := fun m ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m
        exact ⟨C, fun ξ ↦ by simpa using hC ξ⟩ }

instance instSubDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Sub (DualSchwartz γ) where
  sub φ ψ := φ + -ψ

instance instSMulComplexDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    SMul ℂ (DualSchwartz γ) where
  smul c φ :=
    { toFun := c • φ.toFun
      decay' := fun m ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m
        refine ⟨‖c‖ * (|C| + 1), fun ξ ↦ ?_⟩
        calc
          (1 + dualNorm γ ξ) ^ m * ‖c • φ.toFun ξ‖
            = ‖c‖ * ((1 + dualNorm γ ξ) ^ m * ‖φ.toFun ξ‖) := by rw [norm_smul]; ring
          _ ≤ ‖c‖ * (|C| + 1) :=
              mul_le_mul_of_nonneg_left
                ((hC ξ).trans ((le_abs_self C).trans (by linarith))) (norm_nonneg c) }

instance instSMulNatDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    SMul ℕ (DualSchwartz γ) where
  smul n φ := (n : ℂ) • φ

instance instSMulIntDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    SMul ℤ (DualSchwartz γ) where
  smul z φ := (z : ℂ) • φ

instance instAddCommGroupDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    AddCommGroup (DualSchwartz γ) := by
  exact (DualSchwartz.toFun_injective γ).addCommGroup DualSchwartz.toFun
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun φ n ↦ funext fun x ↦ Nat.cast_smul_eq_nsmul ℂ n (φ.toFun x))
    (fun φ z ↦ funext fun x ↦ Int.cast_smul_eq_zsmul ℂ z (φ.toFun x))

instance instModuleComplexDualSchwartz {d : ℕ} (γ : Fin d → FactorSpec) :
    Module ℂ (DualSchwartz γ) := by
  exact (DualSchwartz.toFun_injective γ).module ℂ
    { toFun := DualSchwartz.toFun
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

private def euclidReorderLI {d : ℕ} (g : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun r := WithLp.toLp 2 fun i ↦ r.ofLp (g i)
  invFun r := WithLp.toLp 2 fun i ↦ r.ofLp (g.symm i)
  left_inv r := by ext i; simp
  right_inv r := by ext i; simp
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' r := by
    rw [PiLp.norm_eq_of_nat 2 (by norm_num), PiLp.norm_eq_of_nat 2 (by norm_num)]
    congr 1
    exact Equiv.sum_comp g fun i ↦ ‖r.ofLp i‖ ^ 2

private theorem norm_coordMask_realCoords_comp {d : ℕ} (g : Equiv.Perm (Fin d))
    (γ : Fin d → FactorSpec) (r : EuclideanSpace ℝ (Fin d)) :
    ‖coordMask (realCoords (γ ∘ g)) (euclidReorderLI g r).ofLp‖ =
      ‖coordMask (realCoords γ) r.ofLp‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    by_cases hi : g i ∈ realCoords γ
    · have hig : i ∈ realCoords (γ ∘ g) := by
        simpa [realCoords, Function.comp_apply] using hi
      have h1 : ‖coordMask (realCoords (γ ∘ g)) (euclidReorderLI g r).ofLp i‖ =
          ‖coordMask (realCoords γ) r.ofLp (g i)‖ := by
        simp [coordMask_def, hi, hig, euclidReorderLI]
      rw [h1]
      exact norm_le_pi_norm (coordMask (realCoords γ) r.ofLp) (g i)
    · have hig : i ∉ realCoords (γ ∘ g) := by
        simpa [realCoords, Function.comp_apply] using hi
      simp [coordMask_def, hig]
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    obtain ⟨i, rfl⟩ := g.surjective j
    by_cases hi : g i ∈ realCoords γ
    · have hig : i ∈ realCoords (γ ∘ g) := by
        simpa [realCoords, Function.comp_apply] using hi
      have h1 : ‖coordMask (realCoords γ) r.ofLp (g i)‖ =
          ‖coordMask (realCoords (γ ∘ g)) (euclidReorderLI g r).ofLp i‖ := by
        simp [coordMask_def, hi, hig, euclidReorderLI]
      rw [h1]
      exact norm_le_pi_norm (coordMask (realCoords (γ ∘ g)) (euclidReorderLI g r).ofLp) i
    · simp [coordMask_def, hi]

private theorem primalReorder_quot {d : ℕ} (g : Equiv.Perm (Fin d))
    (γ : Fin d → FactorSpec) (r : EuclideanSpace ℝ (Fin d)) :
    primalReorderAddEquiv g γ (primalQuot γ r) =
      primalQuot (γ ∘ g) (euclidReorderLI g r) := by
  ext i
  simp [primalReorderAddEquiv, primalQuot, euclidReorderLI, Equiv.piCongrLeft'_apply]

private theorem primalReorder_symm_quot {d : ℕ} (g : Equiv.Perm (Fin d))
    (γ : Fin d → FactorSpec) (r : EuclideanSpace ℝ (Fin d)) :
    (primalReorderAddEquiv g γ).symm (primalQuot (γ ∘ g) r) =
      primalQuot γ ((euclidReorderLI g).symm r) := by
  apply (primalReorderAddEquiv g γ).injective
  rw [AddEquiv.apply_symm_apply, primalReorder_quot]
  congr 1
  exact (euclidReorderLI g).apply_symm_apply r |>.symm

/-- Algebraic linear isomorphism `σ_g : 𝒮(Γ; ℂ) ≃ₗ[ℂ] 𝒮(gΓ; ℂ)` induced by a coordinate
permutation `g : Equiv.Perm (Fin d)`. -/
def productSchwartzReorderEquiv {d : ℕ} (g : Equiv.Perm (Fin d)) (γ : Fin d → FactorSpec) :
    ProductSchwartz γ ≃ₗ[ℂ] ProductSchwartz (γ ∘ g) where
  toFun φ :=
    { toFun := φ.toFun ∘ (primalReorderAddEquiv g γ).symm
      smooth' := by
        have hcomp : (φ.toFun ∘ (primalReorderAddEquiv g γ).symm) ∘ primalQuot (γ ∘ g) =
            (φ.toFun ∘ primalQuot γ) ∘ (euclidReorderLI g).symm :=
          funext fun r ↦ congrArg φ.toFun (primalReorder_symm_quot g γ r)
        rw [hcomp]
        exact φ.smooth'.comp (euclidReorderLI g).symm.contDiff
      decay' := fun m j ↦ by
        obtain ⟨C, hC⟩ := φ.decay' m j
        refine ⟨C, fun r ↦ ?_⟩
        have hcomp : (φ.toFun ∘ (primalReorderAddEquiv g γ).symm) ∘ primalQuot (γ ∘ g) =
            (φ.toFun ∘ primalQuot γ) ∘ (euclidReorderLI g).symm :=
          funext fun s ↦ congrArg φ.toFun (primalReorder_symm_quot g γ s)
        rw [hcomp,
          (euclidReorderLI g).symm.norm_iteratedFDeriv_comp_right (φ.toFun ∘ primalQuot γ) r j]
        have hm : ‖coordMask (realCoords (γ ∘ g)) r.ofLp‖ =
            ‖coordMask (realCoords γ) ((euclidReorderLI g).symm r).ofLp‖ := by
          have := norm_coordMask_realCoords_comp g γ ((euclidReorderLI g).symm r)
          simpa [euclidReorderLI] using this
        rw [hm]
        exact hC ((euclidReorderLI g).symm r) }
  invFun ψ :=
    { toFun := ψ.toFun ∘ primalReorderAddEquiv g γ
      smooth' := by
        have hcomp : (ψ.toFun ∘ primalReorderAddEquiv g γ) ∘ primalQuot γ =
            (ψ.toFun ∘ primalQuot (γ ∘ g)) ∘ euclidReorderLI g :=
          funext fun r ↦ congrArg ψ.toFun (primalReorder_quot g γ r)
        rw [hcomp]
        exact ψ.smooth'.comp (euclidReorderLI g).contDiff
      decay' := fun m j ↦ by
        obtain ⟨C, hC⟩ := ψ.decay' m j
        refine ⟨C, fun r ↦ ?_⟩
        have hcomp : (ψ.toFun ∘ primalReorderAddEquiv g γ) ∘ primalQuot γ =
            (ψ.toFun ∘ primalQuot (γ ∘ g)) ∘ euclidReorderLI g :=
          funext fun s ↦ congrArg ψ.toFun (primalReorder_quot g γ s)
        rw [hcomp,
          (euclidReorderLI g).norm_iteratedFDeriv_comp_right (ψ.toFun ∘ primalQuot (γ ∘ g)) r j,
          ← norm_coordMask_realCoords_comp g γ r]
        exact hC (euclidReorderLI g r) }
  left_inv φ := ProductSchwartz.ext fun x ↦ by simp
  right_inv ψ := ProductSchwartz.ext fun y ↦ by simp
  map_add' _ _ := ProductSchwartz.ext fun _ ↦ rfl
  map_smul' c φ := ProductSchwartz.ext fun x ↦ by
    change c * φ.toFun _ = c * φ.toFun _
    rfl

@[simp]
theorem productSchwartzReorderEquiv_symm_apply {d : ℕ} (g : Equiv.Perm (Fin d))
    (γ : Fin d → FactorSpec) (ψ : ProductSchwartz (γ ∘ g)) (x : PrimalDomain γ) :
    ((productSchwartzReorderEquiv g γ).symm ψ).toFun x =
      ψ.toFun (primalReorderAddEquiv g γ x) := by
  dsimp [productSchwartzReorderEquiv]

/-- Space of linear functionals on `ProductSchwartz γ` (distributional dual carrier on `Γ`). -/
abbrev ProductTemperedDistribution {d : ℕ} (γ : Fin d → FactorSpec) : Type :=
  ProductSchwartz γ →ₗ[ℂ] ℂ

/-- Space of linear functionals on `DualSchwartz γ` (distributional dual carrier on `Γ̂`). -/
abbrev DualTemperedDistribution {d : ℕ} (γ : Fin d → FactorSpec) : Type :=
  DualSchwartz γ →ₗ[ℂ] ℂ

/-- Unitary forward Fourier integral `ℱ_Γ^+{f}(ξ) = (√(∏ L_i))⁻¹ ∫_Γ f(x) e^{-2π i ξ·x} dx`. -/
@[expose]
def fourierTransformFun {d : ℕ} (γ : Fin d → FactorSpec)
    (f : PrimalDomain γ → ℂ) (ξ : DualDomain γ) : ℂ :=
  (fourierNormFactor γ : ℂ) * ∫ x, f x * productChar γ ξ x ∂primalMeasure γ

/-- Unitary inverse Fourier integral `ℱ_Γ^-{f}(ξ) = (√(∏ L_i))⁻¹ ∫_Γ f(x) e^{+2π i ξ·x} dx`. -/
def invFourierTransformFun {d : ℕ} (γ : Fin d → FactorSpec)
    (f : PrimalDomain γ → ℂ) (ξ : DualDomain γ) : ℂ :=
  (fourierNormFactor γ : ℂ) * ∫ x, f x * productChar γ (-ξ) x ∂primalMeasure γ

/-- Unitary forward Fourier integral on `Γ̂`:
`ℱ_{Γ̂}^+{g}(x) = (√(∏ L_i))⁻¹ ∫_{Γ̂} g(ξ) e^{-2π i ξ·x} dξ`. -/
def dualFourierTransformFun {d : ℕ} (γ : Fin d → FactorSpec)
    (g : DualDomain γ → ℂ) (x : PrimalDomain γ) : ℂ :=
  (fourierNormFactor γ : ℂ) * ∫ ξ, g ξ * productChar γ ξ x ∂dualMeasure γ

/-- Unitary inverse Fourier integral on `Γ̂`:
`ℱ_{Γ̂}^-{g}(x) = (√(∏ L_i))⁻¹ ∫_{Γ̂} g(ξ) e^{+2π i ξ·x} dξ`. -/
def dualInvFourierTransformFun {d : ℕ} (γ : Fin d → FactorSpec)
    (g : DualDomain γ → ℂ) (x : PrimalDomain γ) : ℂ :=
  (fourierNormFactor γ : ℂ) * ∫ ξ, g ξ * productChar γ (-ξ) x ∂dualMeasure γ

@[simp]
theorem fourierTransformFun_zero {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    fourierTransformFun γ 0 ξ = 0 := by
  simp [fourierTransformFun]

@[simp]
theorem invFourierTransformFun_zero {d : ℕ} (γ : Fin d → FactorSpec) (ξ : DualDomain γ) :
    invFourierTransformFun γ 0 ξ = 0 := by
  simp [invFourierTransformFun]

/-- Reflection identity `ℱ_Γ^+{f}(-ξ) = ℱ_Γ^-{f}(ξ)`. -/
theorem fourierTransformFun_neg_eq_inv {d : ℕ} (γ : Fin d → FactorSpec)
    (f : PrimalDomain γ → ℂ) (ξ : DualDomain γ) :
    fourierTransformFun γ f (-ξ) = invFourierTransformFun γ f ξ := by rfl

end EuclideanTorusProduct
