/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.FiniteDeterminacy
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Discrete
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Functoriality
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Positive
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Zero
public import TauCeti.Topology.Compactification.OnePoint.Map

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Connected.PathConnected
import TauCeti.AlgebraicTopology.Singular.Point

/-!
# Families of Singularities, Tangent-Cone Milnor Fibers, Borel–Moore Homology, and Thom–$a_f$

This module provides reusable Layer 3 infrastructure for continuous families of formal power-series
singularities, tangent-cone Milnor fibers, constant-coefficient and one-point compactification
Borel–Moore homology interfaces extending `TauCeti.LocalCoefficientSystem.borelMooreHomology`, and
geometric Thom–$a_f$ regularity and stratifications for real and complex maps:

1. **Continuous families of complex formal power series** (`ContinuousPowerSeriesFamily`):
   families $t \mapsto f_t \in \mathbb{C}\llbracket z_1, \dots, z_n \rrbracket$ indexed by
   $t \in [0, 1]$ with the product (coefficientwise) topology `MvPowerSeries.WithPiTopology`,
   natural-number multiplicity `natMultiplicity`, `IsMuConstant`, `IsEquimultiple`, and
   jet-truncation invariance of $\mu$-constancy and equimultiplicity at degree $\mu + 1$.
2. **Tangent-cone Milnor fiber** (`SingularityTheory.tangentConeMilnorFiber`):
   the affine Milnor fiber $\{z \in \mathbb{C}^n : \mathrm{in}(f)(z) = 1\}$ of the homogeneous
   initial form `MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f`, together with
   closedness, scaling monodromy invariance at roots of unity, and invariance under higher-order
   perturbations and $(\mu + 1)$-jet truncation.
3. **Borel–Moore homology interface** (`constBorelMooreHomology`, `onePointBorelMooreHomology`):
   constant-coefficient specialization of `TauCeti.LocalCoefficientSystem.borelMooreHomology`
   with proper-map functoriality, compact comparison, and discrete/noncompact vanishing inherited
   from `TauCeti`, together with the one-point compactification topological-pair formulation
   `onePointPair X = (OnePoint X, {\infty})` and its excision isomorphism with singular homology on
   compact spaces.
4. **Geometric Thom–$a_f$ regularity and stratifications** (`IsThomAFAt`, `IsThomAFPair`,
   `IsThomAFStratification`):
   limiting fiber-tangent containment
   $\lim_{y \to x,\, y \in S} \mathrm{dist}(v, T_y S \cap \ker Df_y) = 0$ for
   $v \in T_x T \cap \ker Df_x$, sequential and filter characterizations, complexification kernel
   compatibility, and locally finite frontier-closed Thom–$a_f$ stratifications.

## Main declarations
- `SingularityTheory.ContinuousPowerSeriesFamily`,
  `SingularityTheory.ContinuousPowerSeriesFamily.ofCoeffContinuous`,
  `SingularityTheory.ContinuousPowerSeriesFamily.jetTruncFamily`,
  `SingularityTheory.natMultiplicity`, `SingularityTheory.IsMuConstant`,
  `SingularityTheory.IsEquimultiple`,
  `SingularityTheory.isMuConstant_jetTruncFamily_iff`,
  `SingularityTheory.isEquimultiple_jetTruncFamily_iff`.
- `SingularityTheory.tangentConeMilnorFiber`,
  `SingularityTheory.tangentConeMilnorFiber_add_of_milnorNumber_le`,
  `SingularityTheory.tangentConeMilnorFiber_jetTrunc`,
  `SingularityTheory.smul_mem_tangentConeMilnorFiber_iff`.
- `SingularityTheory.constBorelMooreHomology`, `SingularityTheory.constBorelMooreHomologyMap`,
  `SingularityTheory.singularHomologyIsoConstBorelMooreHomology`,
  `SingularityTheory.onePointPair`, `SingularityTheory.onePointBorelMooreHomology`,
  `SingularityTheory.onePointBorelMooreHomologyMap`,
  `SingularityTheory.singularHomologyIsoOnePointBorelMooreHomology`,
  `SingularityTheory.constBorelMooreHomologyIsoOnePoint`.
- `SingularityTheory.fiberTangentSpace`, `SingularityTheory.IsThomAFAt`,
  `SingularityTheory.IsThomAFPair`, `SingularityTheory.IsThomAFStratification`.
-/

@[expose] public section

namespace SingularityTheory

/-! ### Continuous Families of Power Series, $\mu$-Constancy, and Equimultiplicity -/

section PowerSeriesFamilies

open scoped MvPowerSeries.WithPiTopology

/-- A continuous family $t \mapsto f_t \in \mathbb{C}\llbracket z_1, \dots, z_n \rrbracket$
indexed by $t \in [0, 1]$, equipped with the coefficientwise (product) topology
`MvPowerSeries.WithPiTopology`. -/
abbrev ContinuousPowerSeriesFamily (n : ℕ) : Type :=
  C(Set.Icc (0 : ℝ) 1, MvPowerSeries (Fin n) ℂ)

namespace ContinuousPowerSeriesFamily

/-- Construct a `ContinuousPowerSeriesFamily n` from a family whose coefficients depend
continuously on $t \in [0, 1]$. -/
noncomputable def ofCoeffContinuous {n : ℕ}
    (f : Set.Icc (0 : ℝ) 1 → MvPowerSeries (Fin n) ℂ)
    (hf : ∀ d : Fin n →₀ ℕ, Continuous fun t ↦ (f t).coeff d) :
    ContinuousPowerSeriesFamily n :=
  ⟨f, continuous_pi_iff.mpr hf⟩

/-- Evaluation of `ofCoeffContinuous` at $t \in [0, 1]$. -/
@[simp, grind =] theorem ofCoeffContinuous_apply {n : ℕ}
    (f : Set.Icc (0 : ℝ) 1 → MvPowerSeries (Fin n) ℂ)
    (hf : ∀ d : Fin n →₀ ℕ, Continuous fun t ↦ (f t).coeff d)
    (t : Set.Icc (0 : ℝ) 1) :
    ofCoeffContinuous f hf t = f t := rfl

/-- Each coefficient of a `ContinuousPowerSeriesFamily` varies continuously in $t \in [0, 1]$. -/
@[fun_prop] theorem continuous_coeff {n : ℕ} (f : ContinuousPowerSeriesFamily n)
    (d : Fin n →₀ ℕ) : Continuous fun t ↦ (f t).coeff d :=
  (MvPowerSeries.WithPiTopology.continuous_coeff ℂ d).comp f.continuous

/-- A family $t \mapsto f_t$ is continuous if and only if every coefficient $t \mapsto c_\alpha(t)$
is continuous. -/
theorem continuous_iff_coeff_continuous {n : ℕ}
    (f : Set.Icc (0 : ℝ) 1 → MvPowerSeries (Fin n) ℂ) :
    Continuous f ↔ ∀ d : Fin n →₀ ℕ, Continuous fun t ↦ (f t).coeff d :=
  continuous_pi_iff

/-- Constant family $t \mapsto f_0$. -/
noncomputable def const {n : ℕ} (f : MvPowerSeries (Fin n) ℂ) :
    ContinuousPowerSeriesFamily n :=
  ContinuousMap.const _ f

/-- Evaluation of `const f` at any $t \in [0, 1]$. -/
@[simp, grind =] theorem const_apply {n : ℕ} (f : MvPowerSeries (Fin n) ℂ)
    (t : Set.Icc (0 : ℝ) 1) : const f t = f := rfl

/-- Inclusive degree-$d$ jet truncation applied fiberwise to a continuous power-series family. -/
noncomputable def jetTruncFamily {n : ℕ} (d : ℕ) (f : ContinuousPowerSeriesFamily n) :
    ContinuousPowerSeriesFamily n :=
  ofCoeffContinuous (fun t ↦ (MvPowerSeries.jetTrunc d (f t) : MvPowerSeries (Fin n) ℂ)) fun e ↦ by
    classical
    simp_rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_jetTrunc]
    by_cases he : e.degree ≤ d
    · simp only [he, ↓reduceIte]
      exact f.continuous_coeff e
    · simp only [he, ↓reduceIte]
      exact continuous_const

/-- Evaluation of `jetTruncFamily d f` at $t \in [0, 1]$. -/
@[simp, grind =] theorem jetTruncFamily_apply {n : ℕ} (d : ℕ)
    (f : ContinuousPowerSeriesFamily n) (t : Set.Icc (0 : ℝ) 1) :
    jetTruncFamily d f t = (MvPowerSeries.jetTrunc d (f t) : MvPowerSeries (Fin n) ℂ) := rfl

end ContinuousPowerSeriesFamily

/-- Natural-number multiplicity `(MvPowerSeries.order f).toNat` of a formal power series
$f \in R\llbracket X_i \rrbracket$. Note that `natMultiplicity 0 = 0` by totalization of
`ENat.toNat ⊤`; use together with `f ≠ 0` or `f.order ≠ ⊤` when distinguishing units from `0`. -/
noncomputable def natMultiplicity {σ R : Type*} [CommSemiring R] (f : MvPowerSeries σ R) : ℕ :=
  (MvPowerSeries.order f).toNat

/-- Definitional unfolding of `natMultiplicity`. -/
theorem natMultiplicity_def {σ R : Type*} [CommSemiring R] (f : MvPowerSeries σ R) :
    natMultiplicity f = (MvPowerSeries.order f).toNat := rfl

/-- The totalized `natMultiplicity` of `0` is `0`. -/
@[simp] theorem natMultiplicity_zero {σ R : Type*} [CommSemiring R] :
    natMultiplicity (0 : MvPowerSeries σ R) = 0 := by
  simp [natMultiplicity_def]

/-- If `f.order = (m : ℕ∞)`, then `natMultiplicity f = m`. -/
theorem natMultiplicity_of_order_eq {σ R : Type*} [CommSemiring R] {f : MvPowerSeries σ R}
    {m : ℕ} (hm : f.order = (m : ℕ∞)) : natMultiplicity f = m := by
  simp [natMultiplicity_def, hm]

/-- If `f ≠ 0`, then `(natMultiplicity f : ℕ∞) = f.order`. -/
theorem natMultiplicity_cast_of_ne_zero {σ R : Type*} [CommSemiring R] {f : MvPowerSeries σ R}
    (hf : f ≠ 0) : ((natMultiplicity f : ℕ) : ℕ∞) = f.order :=
  ENat.natCast_toNat (mt MvPowerSeries.order_eq_top_iff.mp hf)

/-- When `f ≠ 0` has zero constant term, `1 ≤ natMultiplicity f`. -/
theorem one_le_natMultiplicity_of_constantCoeff_eq_zero {σ R : Type*} [CommSemiring R]
    {f : MvPowerSeries σ R} (hf : f ≠ 0) (hf0 : MvPowerSeries.constantCoeff f = 0) :
    1 ≤ natMultiplicity f := by
  rw [← Nat.cast_le (α := ℕ∞), natMultiplicity_cast_of_ne_zero hf, Nat.cast_one]
  exact MvPowerSeries.nat_le_order fun d hd ↦ by
    have hd0 : d = 0 := by
      ext i
      by_cases hi : i ∈ d.support
      · exact Nat.lt_one_iff.mp <| lt_of_le_of_lt
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) hd
      · exact Finsupp.notMem_support_iff.mp hi
    rw [hd0]
    exact hf0

/-- A continuous power-series family is **$\mu$-constant** when the formal Milnor number
`MvPowerSeries.milnorNumber (f t)` is independent of $t \in [0, 1]$. -/
def IsMuConstant {n : ℕ} (f : ContinuousPowerSeriesFamily n) : Prop :=
  ∀ s t : Set.Icc (0 : ℝ) 1,
    MvPowerSeries.milnorNumber (f s) = MvPowerSeries.milnorNumber (f t)

/-- Definitional unfolding of `IsMuConstant`. -/
theorem isMuConstant_iff {n : ℕ} {f : ContinuousPowerSeriesFamily n} :
    IsMuConstant f ↔ ∀ s t : Set.Icc (0 : ℝ) 1,
      MvPowerSeries.milnorNumber (f s) = MvPowerSeries.milnorNumber (f t) := Iff.rfl

/-- Characterization of `IsMuConstant` by comparison with $t = 0$. -/
theorem isMuConstant_iff_eq_zero {n : ℕ} {f : ContinuousPowerSeriesFamily n} :
    IsMuConstant f ↔ ∀ t : Set.Icc (0 : ℝ) 1,
      MvPowerSeries.milnorNumber (f t) =
        MvPowerSeries.milnorNumber (f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) :=
  ⟨fun h t ↦ h t _, fun h s t ↦ (h s).trans (h t).symm⟩

/-- Constant families are $\mu$-constant. -/
@[simp] theorem isMuConstant_const {n : ℕ} (f : MvPowerSeries (Fin n) ℂ) :
    IsMuConstant (ContinuousPowerSeriesFamily.const f) := fun _ _ ↦ rfl

/-- A continuous power-series family is **equimultiple** when the formal order
`MvPowerSeries.order (f t)` is independent of $t \in [0, 1]$. -/
def IsEquimultiple {n : ℕ} (f : ContinuousPowerSeriesFamily n) : Prop :=
  ∀ s t : Set.Icc (0 : ℝ) 1, MvPowerSeries.order (f s) = MvPowerSeries.order (f t)

/-- Definitional unfolding of `IsEquimultiple`. -/
theorem isEquimultiple_iff {n : ℕ} {f : ContinuousPowerSeriesFamily n} :
    IsEquimultiple f ↔ ∀ s t : Set.Icc (0 : ℝ) 1,
      MvPowerSeries.order (f s) = MvPowerSeries.order (f t) := Iff.rfl

/-- Characterization of `IsEquimultiple` by comparison with $t = 0$. -/
theorem isEquimultiple_iff_eq_zero {n : ℕ} {f : ContinuousPowerSeriesFamily n} :
    IsEquimultiple f ↔ ∀ t : Set.Icc (0 : ℝ) 1,
      MvPowerSeries.order (f t) =
        MvPowerSeries.order (f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) :=
  ⟨fun h t ↦ h t _, fun h s t ↦ (h s).trans (h t).symm⟩

/-- Constant families are equimultiple. -/
@[simp] theorem isEquimultiple_const {n : ℕ} (f : MvPowerSeries (Fin n) ℂ) :
    IsEquimultiple (ContinuousPowerSeriesFamily.const f) := fun _ _ ↦ rfl

/-- Equimultiple families of nonzero series have constant `natMultiplicity`. -/
theorem IsEquimultiple.natMultiplicity_eq {n : ℕ} {f : ContinuousPowerSeriesFamily n}
    (hf : IsEquimultiple f) (s t : Set.Icc (0 : ℝ) 1) :
    natMultiplicity (f s) = natMultiplicity (f t) := by
  simp only [natMultiplicity_def, hf s t]

/-- On families of nonzero power series, equimultiplicity is equivalent to constant
`natMultiplicity`. -/
theorem isEquimultiple_iff_natMultiplicity_eq {n : ℕ} {f : ContinuousPowerSeriesFamily n}
    (hnz : ∀ t : Set.Icc (0 : ℝ) 1, f t ≠ 0) :
    IsEquimultiple f ↔
      ∀ s t : Set.Icc (0 : ℝ) 1, natMultiplicity (f s) = natMultiplicity (f t) := by
  refine ⟨fun h ↦ h.natMultiplicity_eq, fun h s t ↦ ?_⟩
  rw [← natMultiplicity_cast_of_ne_zero (hnz s), ← natMultiplicity_cast_of_ne_zero (hnz t), h s t]

/-- In at least one variable over a field $k$, $\mu(f) \le \mu$ implies $f \ne 0$ and
$\mathrm{ord}(f) \le \mu + 1$. -/
theorem order_le_of_milnorNumber_le {σ k : Type*} [Field k] [Finite σ] [Nonempty σ]
    {f : MvPowerSeries σ k} {μ : ℕ} (hμ : MvPowerSeries.milnorNumber f ≤ μ) :
    f ≠ 0 ∧ f.order ≤ ((μ + 1 : ℕ) : ℕ∞) := by
  have hJ := MvPowerSeries.maximalIdeal_pow_le_jacobianIdeal_of_milnorNumber_le hμ
  exact ⟨MvPowerSeries.ne_zero_of_maximalIdeal_pow_le_jacobianIdeal hJ,
    MvPowerSeries.order_le_of_maximalIdeal_pow_le_jacobianIdeal hJ⟩

/-- In at least one variable over a field $k$, a formal power series with zero constant term and
$\mu(f) = 0$ is smooth of order $1$. -/
theorem order_eq_one_of_milnorNumber_eq_zero {σ k : Type*} [Field k] [Finite σ] [Nonempty σ]
    {f : MvPowerSeries σ k} (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hμ : MvPowerSeries.milnorNumber f = 0) :
    f.order = 1 := by
  have hle : f.order ≤ 1 := (order_le_of_milnorNumber_le (μ := 0) (by rw [hμ]; rfl)).2
  have hge : (1 : ℕ∞) ≤ f.order := MvPowerSeries.nat_le_order fun d hd ↦ by
    have hd0 : d = 0 := by
      ext i
      by_cases hi : i ∈ d.support
      · exact Nat.lt_one_iff.mp <| lt_of_le_of_lt
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) hd
      · exact Finsupp.notMem_support_iff.mp hi
    rw [hd0]
    exact hf0
  exact le_antisymm hle hge

/-- For `[NeZero n]`, if `f.constantCoeff = 0` and `f.milnorNumber ≤ μ`, then
$1 \le \mathrm{natMultiplicity}(f) \le \mu + 1$. -/
theorem one_le_natMultiplicity_and_le_of_milnorNumber_le {n : ℕ} [NeZero n]
    {f : MvPowerSeries (Fin n) ℂ} {μ : ℕ} (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hμ : MvPowerSeries.milnorNumber f ≤ μ) :
    1 ≤ natMultiplicity f ∧ natMultiplicity f ≤ μ + 1 := by
  obtain ⟨hnz, hord⟩ := order_le_of_milnorNumber_le hμ
  refine ⟨one_le_natMultiplicity_of_constantCoeff_eq_zero hnz hf0, ?_⟩
  rwa [← Nat.cast_le (α := ℕ∞), natMultiplicity_cast_of_ne_zero hnz]

/-- Jet truncation at degree $\mu + 1$ preserves $\mu$-constancy when every fiber has
$\mu(f_t) \le \mu$. -/
theorem isMuConstant_jetTruncFamily_iff {n : ℕ} {f : ContinuousPowerSeriesFamily n} {μ : ℕ}
    (hμ : ∀ t : Set.Icc (0 : ℝ) 1, MvPowerSeries.milnorNumber (f t) ≤ μ) :
    IsMuConstant (ContinuousPowerSeriesFamily.jetTruncFamily (μ + 1) f) ↔ IsMuConstant f := by
  simp only [isMuConstant_iff, ContinuousPowerSeriesFamily.jetTruncFamily_apply]
  refine forall₂_congr fun s t ↦ ?_
  rw [MvPowerSeries.milnorNumber_jetTrunc (hμ s), MvPowerSeries.milnorNumber_jetTrunc (hμ t)]

/-- For `[NeZero n]`, jet truncation at degree $\mu + 1$ preserves equimultiplicity when every
fiber has $\mu(f_t) \le \mu$. -/
theorem isEquimultiple_jetTruncFamily_iff {n : ℕ} [NeZero n]
    {f : ContinuousPowerSeriesFamily n} {μ : ℕ}
    (hμ : ∀ t : Set.Icc (0 : ℝ) 1, MvPowerSeries.milnorNumber (f t) ≤ μ) :
    IsEquimultiple (ContinuousPowerSeriesFamily.jetTruncFamily (μ + 1) f) ↔
      IsEquimultiple f := by
  simp only [isEquimultiple_iff, ContinuousPowerSeriesFamily.jetTruncFamily_apply]
  refine forall₂_congr fun s t ↦ ?_
  rw [MvPowerSeries.order_jetTrunc (hμ s), MvPowerSeries.order_jetTrunc (hμ t)]

end PowerSeriesFamilies

/-! ### Tangent-Cone Milnor Fibers -/

section TangentConeMilnorFiber

/-- **Tangent-cone Milnor fiber** $\{z \in \mathbb{C}^n : \mathrm{in}(f)(z) = 1\}$ of a formal
power series $f \in \mathbb{C}\llbracket z_1, \dots, z_n \rrbracket$, defined via the homogeneous
initial form `MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f`. -/
noncomputable def tangentConeMilnorFiber {n : ℕ} (f : MvPowerSeries (Fin n) ℂ) :
    Set (Fin n → ℂ) :=
  {z : Fin n → ℂ |
    MvPolynomial.eval z
      (MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f) = 1}

/-- Definitional unfolding of `tangentConeMilnorFiber`. -/
theorem tangentConeMilnorFiber_def {n : ℕ} (f : MvPowerSeries (Fin n) ℂ) :
    tangentConeMilnorFiber f = {z : Fin n → ℂ |
      MvPolynomial.eval z
        (MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f) = 1} := rfl

/-- Membership characterization of `tangentConeMilnorFiber`. -/
@[simp, grind =] theorem mem_tangentConeMilnorFiber_iff {n : ℕ}
    {f : MvPowerSeries (Fin n) ℂ} {z : Fin n → ℂ} :
    z ∈ tangentConeMilnorFiber f ↔
      MvPolynomial.eval z
        (MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f) = 1 := Iff.rfl

/-- The tangent-cone Milnor fiber of any formal power series is closed in $\mathbb{C}^n$. -/
theorem isClosed_tangentConeMilnorFiber {n : ℕ} (f : MvPowerSeries (Fin n) ℂ) :
    IsClosed (tangentConeMilnorFiber f) := by
  rw [tangentConeMilnorFiber_def]
  exact isClosed_singleton.preimage
    (MvPolynomial.continuous_eval
      (p := MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f))

/-- The tangent-cone Milnor fiber of `0` is empty. -/
@[simp] theorem tangentConeMilnorFiber_zero {n : ℕ} :
    tangentConeMilnorFiber (0 : MvPowerSeries (Fin n) ℂ) = ∅ := by
  have h0 : MvPowerSeries.homogeneousPart 0 (0 : MvPowerSeries (Fin n) ℂ) = 0 := by
    ext e
    simp [MvPowerSeries.coeff_homogeneousPart]
  ext z
  simp [tangentConeMilnorFiber_def, h0]

/-- Two formal power series with the same homogeneous initial form have the same tangent-cone
Milnor fiber. -/
theorem tangentConeMilnorFiber_eq_of_homogeneousPart_eq {n : ℕ}
    {f g : MvPowerSeries (Fin n) ℂ}
    (hhom : MvPowerSeries.homogeneousPart f.order.toNat f =
      MvPowerSeries.homogeneousPart g.order.toNat g) :
    tangentConeMilnorFiber f = tangentConeMilnorFiber g := by
  ext z
  rw [mem_tangentConeMilnorFiber_iff, mem_tangentConeMilnorFiber_iff, hhom]

/-- Adding a strictly higher-order perturbation preserves the tangent-cone Milnor fiber of a
nonzero power series. -/
theorem tangentConeMilnorFiber_add_of_order_lt {n : ℕ} {f g : MvPowerSeries (Fin n) ℂ}
    (hf : f ≠ 0) (hlt : f.order < g.order) :
    tangentConeMilnorFiber (f + g) = tangentConeMilnorFiber f := by
  have hord : (f + g).order = f.order := by
    rw [MvPowerSeries.order_add_of_order_ne hlt.ne, inf_eq_left.mpr hlt.le]
  refine tangentConeMilnorFiber_eq_of_homogeneousPart_eq ?_
  rw [hord]
  ext e
  rw [MvPowerSeries.coeff_homogeneousPart, MvPowerSeries.coeff_homogeneousPart, map_add]
  split_ifs with he
  · have hlt_g : ((e.degree : ℕ) : ℕ∞) < g.order := by
      rw [he, ← natMultiplicity_def, natMultiplicity_cast_of_ne_zero hf]
      exact hlt
    rw [MvPowerSeries.coeff_of_lt_order hlt_g, add_zero]
  · rfl

/-- For `[NeZero n]`, if $\mu(f) \le \mu$ and $\mathrm{ord}(g) \ge \mu + 2$, then
`tangentConeMilnorFiber (f + g) = tangentConeMilnorFiber f`. -/
theorem tangentConeMilnorFiber_add_of_milnorNumber_le {n : ℕ} [NeZero n]
    {f g : MvPowerSeries (Fin n) ℂ} {μ : ℕ}
    (hμ : MvPowerSeries.milnorNumber f ≤ μ)
    (hg : ((μ + 2 : ℕ) : ℕ∞) ≤ g.order) :
    tangentConeMilnorFiber (f + g) = tangentConeMilnorFiber f := by
  obtain ⟨hf, hord⟩ := order_le_of_milnorNumber_le hμ
  exact tangentConeMilnorFiber_add_of_order_lt hf
    (lt_of_le_of_lt hord (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (μ + 1))) hg))

/-- For `[NeZero n]`, if $\mu(f) \le \mu$, then the $(\mu + 1)$-jet truncation $j^{\mu + 1} f$
has the exact same tangent-cone Milnor fiber as $f$. -/
theorem tangentConeMilnorFiber_jetTrunc {n : ℕ} [NeZero n]
    {f : MvPowerSeries (Fin n) ℂ} {μ : ℕ} (hμ : MvPowerSeries.milnorNumber f ≤ μ) :
    tangentConeMilnorFiber (MvPowerSeries.jetTrunc (μ + 1) f : MvPowerSeries (Fin n) ℂ) =
      tangentConeMilnorFiber f := by
  have hg : ((μ + 2 : ℕ) : ℕ∞) ≤
      ((MvPowerSeries.jetTrunc (μ + 1) f : MvPowerSeries (Fin n) ℂ) - f).order := by
    rw [← neg_sub, MvPowerSeries.order_neg]
    exact MvPowerSeries.le_order_sub_jetTrunc (μ + 1) f
  simpa only [add_sub_cancel] using tangentConeMilnorFiber_add_of_milnorNumber_le hμ hg

/-- **Root-of-unity scaling monodromy on the tangent-cone Milnor fiber**: if $c \in \mathbb{C}$
satisfies $c^m = 1$ where $m = \mathrm{natMultiplicity}(f)$, then scalar multiplication by $c$
preserves `tangentConeMilnorFiber f`. -/
theorem smul_mem_tangentConeMilnorFiber_iff {n : ℕ} {f : MvPowerSeries (Fin n) ℂ}
    {c : ℂ} (hc : c ^ natMultiplicity f = 1) (z : Fin n → ℂ) :
    c • z ∈ tangentConeMilnorFiber f ↔ z ∈ tangentConeMilnorFiber f := by
  rw [mem_tangentConeMilnorFiber_iff, mem_tangentConeMilnorFiber_iff]
  have hhom := MvPowerSeries.isHomogeneous_homogeneousPart (MvPowerSeries.order f).toNat f
  set P := MvPowerSeries.homogeneousPart (MvPowerSeries.order f).toNat f
  have heval : MvPolynomial.eval (c • z) P =
      c ^ (MvPowerSeries.order f).toNat * MvPolynomial.eval z P := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg : d.degree = (MvPowerSeries.order f).toNat := by
      have hwt := hhom (MvPolynomial.mem_support_iff.mp hd)
      rwa [Finsupp.degree_eq_weight_one]
    have hsum : ∑ i : Fin n, d i = d.degree :=
      (Finsupp.sum_fintype d (fun _ n ↦ n) (fun _ ↦ rfl)).symm
    have hprod : (∏ i : Fin n, (c • z) i ^ d i) = c ^ d.degree * ∏ i : Fin n, z i ^ d i := by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      rw [hsum]
    rw [hprod, hdeg]
    ring
  rw [heval, ← natMultiplicity_def, hc, one_mul]

end TangentConeMilnorFiber

/-! ### Borel–Moore Homology via Locally Finite Chains and One-Point Compactification -/

section BorelMooreHomology

open CategoryTheory TauCeti TauCeti.LocalCoefficientSystem

universe v

/-- Constant-coefficient Borel–Moore homology $H^{\mathrm{BM}}_k(X; M)$ on a topological space
$X : \mathrm{TopCat}$, defined directly by specializing
`TauCeti.LocalCoefficientSystem.borelMooreHomology` to `constantFunctor X |>.obj M`. -/
noncomputable abbrev constBorelMooreHomology {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    (X : TopCat.{v}) (k : ℕ) : ModuleCat.{v} R :=
  borelMooreHomology ((constantFunctor (R := R) X).obj M) k

/-- Pushforward on constant-coefficient Borel–Moore homology induced by a proper continuous map
$f : X \to Y$. -/
noncomputable def constBorelMooreHomologyMap {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    {X Y : TopCat.{v}} (f : X ⟶ Y) (hf : IsProperMap f.hom) (k : ℕ) :
    constBorelMooreHomology M X k ⟶ constBorelMooreHomology M Y k :=
  borelMooreHomologyCoefficientMap (pullbackConstantIso f.hom M).inv k ≫
    borelMooreHomologyMap f hf ((constantFunctor Y).obj M) k

/-- Identity proper map acts as the identity on `constBorelMooreHomology`. -/
@[simp] theorem constBorelMooreHomologyMap_id {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    (X : TopCat.{v}) (k : ℕ) :
    constBorelMooreHomologyMap M (𝟙 X) isProperMap_id k = 𝟙 _ := by
  simp only [constBorelMooreHomologyMap, borelMooreHomologyMap_id,
    ← borelMooreHomologyCoefficientMap_comp]
  have hinv : (pullbackConstantIso (TopCat.Hom.hom (𝟙 X)) M).inv ≫
      ((pullbackIdIso X).hom.app ((constantFunctor X).obj M)) = 𝟙 _ := by
    ext x m
    simp
  rw [hinv, borelMooreHomologyCoefficientMap_id]

/-- Composition of proper maps induces composition on `constBorelMooreHomology`. -/
@[reassoc] theorem constBorelMooreHomologyMap_comp {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    {X Y Z : TopCat.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsProperMap f.hom)
    (hg : IsProperMap g.hom) (hfg : IsProperMap (f ≫ g).hom) (k : ℕ) :
    constBorelMooreHomologyMap M (f ≫ g) hfg k =
      constBorelMooreHomologyMap M f hf k ≫ constBorelMooreHomologyMap M g hg k := by
  simp only [constBorelMooreHomologyMap, borelMooreHomologyMap_comp f g hf hg hfg,
    Category.assoc]
  have h1 : borelMooreHomologyMap f hf ((pullback g.hom).obj ((constantFunctor Z).obj M)) k ≫
      borelMooreHomologyMap g hg ((constantFunctor Z).obj M) k =
      borelMooreHomologyCoefficientMap ((pullback f.hom).map (pullbackConstantIso g.hom M).hom) k ≫
        borelMooreHomologyMap f hf ((constantFunctor Y).obj M) k ≫
          borelMooreHomologyCoefficientMap (pullbackConstantIso g.hom M).inv k ≫
            borelMooreHomologyMap g hg ((constantFunctor Z).obj M) k := by
    rw [← borelMooreHomologyMap_naturality_assoc f hf k (pullbackConstantIso g.hom M).hom,
      ← borelMooreHomologyCoefficientMap_comp_assoc]
    simp
  rw [h1, ← borelMooreHomologyCoefficientMap_comp_assoc,
    ← borelMooreHomologyCoefficientMap_comp_assoc]
  congr 2
  ext x m
  simp

/-- On a compact space, ordinary singular homology is canonically isomorphic to constant-coefficient
Borel–Moore homology. -/
noncomputable def singularHomologyIsoConstBorelMooreHomology {R : Type*} [Ring R]
    (M : ModuleCat.{v} R) (X : TopCat.{v}) [CompactSpace X] (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) k).obj M).obj X ≅
      constBorelMooreHomology M X k :=
  (twistedHomologyConstantIso X M k).symm ≪≫
    twistedHomologyIsoBorelMooreHomology ((constantFunctor X).obj M) k

/-- Positive-degree constant-coefficient Borel–Moore homology vanishes on totally disconnected
spaces. -/
theorem isZero_constBorelMooreHomology_of_totallyDisconnectedSpace {R : Type*} [Ring R]
    (M : ModuleCat.{v} R) (X : TopCat.{v}) [TotallyDisconnectedSpace X] {k : ℕ} (hk : k ≠ 0) :
    Limits.IsZero (constBorelMooreHomology M X k) :=
  isZero_borelMooreHomology_of_totallyDisconnectedSpace ((constantFunctor X).obj M) hk

/-- Degree-zero constant-coefficient Borel–Moore homology vanishes on a locally compact,
$\sigma$-compact, locally path-connected Hausdorff space with no compact connected components. -/
theorem isZero_constBorelMooreHomology_zero {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    (X : TopCat.{v}) [T2Space X] [WeaklyLocallyCompactSpace X] [LocallyPathConnectedSpace X]
    [SigmaCompactSpace X] (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) :
    Limits.IsZero (constBorelMooreHomology M X 0) :=
  isZero_borelMooreHomology_zero ((constantFunctor X).obj M) hX

/-- Zeroth constant-coefficient Borel–Moore homology of a discrete space is isomorphic to the
unrestricted product $\prod_{x \in X} M$. -/
noncomputable def constBorelMooreHomologyZeroIsoPi {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    (X : TopCat.{v}) [DiscreteTopology X] :
    constBorelMooreHomology M X 0 ≅ ModuleCat.of R (X → M) :=
  borelMooreHomologyZeroIsoPi ((constantFunctor X).obj M)

/-- The topological pair `(OnePoint X, {∞})` formed by the one-point compactification of `X` and
its point at infinity. -/
noncomputable def onePointPair (X : Type v) [TopologicalSpace X] : TopPair.{v} :=
  TopPair.ofSubset (X := TopCat.of (OnePoint X))
    ({(OnePoint.infty : OnePoint X)} : Set (OnePoint X))

/-- Definitional unfolding of `onePointPair`. -/
theorem onePointPair_def (X : Type v) [TopologicalSpace X] :
    onePointPair X = TopPair.ofSubset (X := TopCat.of (OnePoint X))
      ({(OnePoint.infty : OnePoint X)} : Set (OnePoint X)) := rfl

/-- Ambient space of `onePointPair X` is `TopCat.of (OnePoint X)`. -/
@[simp] theorem onePointPair_fst (X : Type v) [TopologicalSpace X] :
    (onePointPair X).fst = TopCat.of (OnePoint X) := rfl

/-- Relative singular homology model of Borel–Moore homology via `(OnePoint X, {∞})`. -/
noncomputable abbrev onePointBorelMooreHomology {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    (X : Type v) [TopologicalSpace X] (k : ℕ) : ModuleCat.{v} R :=
  (onePointPair X).singularHomology M k

/-- Functorial pushforward on `onePointBorelMooreHomology` along a proper continuous map
$f : X \to Y$, built from `TauCeti.continuous_onePointMap_of_isProperMap`. -/
noncomputable def onePointBorelMooreHomologyMap {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsProperMap f) (k : ℕ) :
    onePointBorelMooreHomology M X k ⟶ onePointBorelMooreHomology M Y k :=
  TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (X := TopCat.of (OnePoint X)) (Y := TopCat.of (OnePoint Y))
      (TopCat.ofHom ⟨OnePoint.map f, continuous_onePointMap_of_isProperMap hf⟩)
      (Set.mapsTo_singleton.mpr (OnePoint.map_infty f))) M k

/-- `onePointBorelMooreHomologyMap` of the identity map is the identity. -/
@[simp] theorem onePointBorelMooreHomologyMap_id {R : Type*} [Ring R] (M : ModuleCat.{v} R)
    (X : Type v) [TopologicalSpace X] (k : ℕ) :
    onePointBorelMooreHomologyMap M (f := (id : X → X)) isProperMap_id k = 𝟙 _ := by
  have hid : (TopCat.ofHom ⟨OnePoint.map (id : X → X),
      continuous_onePointMap_of_isProperMap isProperMap_id⟩ :
      TopCat.of (OnePoint X) ⟶ TopCat.of (OnePoint X)) = 𝟙 (TopCat.of (OnePoint X)) := by
    ext a
    induction a using OnePoint.rec <;> rfl
  have hpair : ∀ (g : TopCat.of (OnePoint X) ⟶ TopCat.of (OnePoint X))
      (hg : g = 𝟙 (TopCat.of (OnePoint X)))
      (hB : Set.MapsTo g ({(OnePoint.infty : OnePoint X)} : Set (OnePoint X))
        ({(OnePoint.infty : OnePoint X)} : Set (OnePoint X))),
      TopPair.ofSubsetMap g hB =
        𝟙 (TopPair.ofSubset (X := TopCat.of (OnePoint X))
          ({(OnePoint.infty : OnePoint X)} : Set (OnePoint X))) := by
    intro g hg hB
    subst hg
    exact TopPair.ofSubsetMap_id _
  dsimp only [onePointBorelMooreHomologyMap]
  rw [hpair _ hid _, TopPair.singularHomologyMap_id]
  rfl

/-- On a compact space, `OnePoint.some` induces an excision isomorphism from ordinary singular
homology $H_k(X; M)$ to `onePointBorelMooreHomology M X k`. -/
noncomputable def singularHomologyIsoOnePointBorelMooreHomology {R : Type*} [Ring R]
    (M : ModuleCat.{v} R) (X : Type v) [TopologicalSpace X] [CompactSpace X] (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) k).obj M).obj (TopCat.of X) ≅
      onePointBorelMooreHomology M X k := by
  let j : TopPair.incl.obj (TopCat.of X) ⟶ onePointPair X :=
    TopPair.ofHom (TopCat.ofHom ⟨(OnePoint.some : X → OnePoint X), OnePoint.continuous_coe⟩)
      (TopCat.isInitialPEmpty.to _) (by ext x; exact x.elim)
  have hj_emb : Topology.IsEmbedding (TopPair.Hom.fst j) := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hj_snd : ∀ x : X, TopPair.Hom.fst j x ∈ Set.range (onePointPair X).map →
      x ∈ Set.range (TopPair.incl.obj (TopCat.of X)).map := by
    intro x hx
    change (OnePoint.some x : OnePoint X) ∈ Set.range (TopPair.ofSubset
      (X := TopCat.of (OnePoint X)) {(OnePoint.infty : OnePoint X)}).map at hx
    rw [TopPair.range_ofSubset_map] at hx
    exact False.elim (OnePoint.coe_ne_infty x (Set.mem_singleton_iff.mp hx))
  let U : Bool → Set (OnePoint X) := fun b ↦
    if b then Set.range (OnePoint.some : X → OnePoint X) else {OnePoint.infty}
  have hU_open : ∀ b : Bool, IsOpen (U b) := fun b ↦ by
    cases b
    · refine (OnePoint.isOpen_iff_of_mem (X := X) (Set.mem_singleton _)).mpr ⟨?_, ?_⟩
      · simp
      · simpa using isCompact_univ (X := X)
    · simpa [U] using OnePoint.isOpenEmbedding_coe.isOpen_range
  have hU_cov : (⋃ b : Bool, U b) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    induction y using OnePoint.rec
    · exact ⟨false, by simp [U]⟩
    · exact ⟨true, by simp [U]⟩
  have hUf : ∀ b : Bool, U b ⊆ Set.range (onePointPair X).map ∨
      U b ⊆ Set.range (TopPair.Hom.fst j) := fun b ↦ by
    cases b
    · left
      intro y hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · right
      rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have hiso : IsIso (TopPair.singularHomologyMap j M k) :=
    TopPair.isIso_singularHomologyMap_of_open_cover M j hj_emb hj_snd U hU_open hU_cov hUf k
  exact ((TopPair.singularHomologyInclIso (ModuleCat.{v} R) M k).app (TopCat.of X)) ≪≫
    eqToIso (TopPair.singularHomologyFunctor_obj (TopPair.incl.obj (TopCat.of X)) M k) ≪≫
    @asIso _ _ _ _ (TopPair.singularHomologyMap j M k) hiso

/-- On a compact space, `constBorelMooreHomology M (TopCat.of X) k` is canonically isomorphic to
`onePointBorelMooreHomology M X k`. -/
noncomputable def constBorelMooreHomologyIsoOnePoint {R : Type*} [Ring R]
    (M : ModuleCat.{v} R) (X : Type v) [TopologicalSpace X] [CompactSpace X] (k : ℕ) :
    constBorelMooreHomology M (TopCat.of X) k ≅ onePointBorelMooreHomology M X k :=
  (singularHomologyIsoConstBorelMooreHomology M (TopCat.of X) k).symm ≪≫
    singularHomologyIsoOnePointBorelMooreHomology M X k

end BorelMooreHomology

/-! ### Geometric Thom–$a_f$ Regularity and Stratifications -/

section ThomAFStratification

/-- Fiber tangent space $T_y S \cap \ker(Df_y)$ at $y \in E$ for a map $f : E \to F$ and a
tangent-space assignment $TS : E \to \mathrm{Submodule}\,\mathbb{R}\,E$. -/
noncomputable def fiberTangentSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (TS : E → Submodule ℝ E) (y : E) : Submodule ℝ E :=
  TS y ⊓ LinearMap.ker ((fderiv ℝ f y).toLinearMap)

/-- Definitional unfolding of `fiberTangentSpace`. -/
theorem fiberTangentSpace_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (TS : E → Submodule ℝ E) (y : E) :
    fiberTangentSpace f TS y = TS y ⊓ LinearMap.ker ((fderiv ℝ f y).toLinearMap) := rfl

/-- Membership characterization of `fiberTangentSpace`. -/
@[simp, grind =] theorem mem_fiberTangentSpace_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {TS : E → Submodule ℝ E} {y v : E} :
    v ∈ fiberTangentSpace f TS y ↔ v ∈ TS y ∧ fderiv ℝ f y v = 0 := by
  simp [fiberTangentSpace_def]

/-- Every `fiberTangentSpace` contains `0` and is therefore nonempty as a subset of `E`. -/
theorem fiberTangentSpace_nonempty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (TS : E → Submodule ℝ E) (y : E) :
    (fiberTangentSpace f TS y : Set E).Nonempty :=
  ⟨0, (fiberTangentSpace f TS y).zero_mem⟩

/-- Compatibility of the real derivative kernel in `fiberTangentSpace` with complex Fréchet
differentiability on complex normed spaces. -/
theorem ker_fderiv_real_eq_complex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {y v : E}
    (hf : DifferentiableAt ℂ f y) :
    fderiv ℝ f y v = 0 ↔ fderiv ℂ f y v = 0 := by
  rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
  rfl

/-- **Pointwise Thom–$a_f$ regularity**: a pair of strata $(S, T)$ with tangent-space assignments
$TS, TT : E \to \mathrm{Submodule}\,\mathbb{R}\,E$ satisfies Thom's $a_f$-condition for
$f : E \to F$ at $x \in E$ when for every $v \in T_x T \cap \ker(Df_x)$,
$$\lim_{\substack{y \to x \\ y \in S}} \mathrm{dist}\bigl(v,\; T_y S \cap \ker(Df_y)\bigr) = 0.$$ -/
def IsThomAFAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E) (TS TT : E → Submodule ℝ E) (x : E) : Prop :=
  ∀ v ∈ fiberTangentSpace f TT x,
    Filter.Tendsto (fun y ↦ Metric.infDist v (fiberTangentSpace f TS y : Set E))
      (nhdsWithin x S) (nhds 0)

/-- Definitional unfolding of `IsThomAFAt`. -/
theorem isThomAFAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E) (TS TT : E → Submodule ℝ E) (x : E) :
    IsThomAFAt f S TS TT x ↔
      ∀ v ∈ fiberTangentSpace f TT x,
        Filter.Tendsto (fun y ↦ Metric.infDist v (fiberTangentSpace f TS y : Set E))
          (nhdsWithin x S) (nhds 0) := Iff.rfl

/-- Sequential characterization of `IsThomAFAt` on normed spaces: `IsThomAFAt f S TS TT x` holds
if and only if for every sequence $y_k \in S$ converging to $x$ and every
$v \in T_x T \cap \ker Df_x$, $\mathrm{dist}(v, T_{y_k} S \cap \ker Df_{y_k}) \to 0$. -/
theorem isThomAFAt_iff_seqTendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {TS TT : E → Submodule ℝ E} {x : E} :
    IsThomAFAt f S TS TT x ↔
      ∀ (y : ℕ → E), (∀ k, y k ∈ S) → Filter.Tendsto y Filter.atTop (nhds x) →
        ∀ v ∈ fiberTangentSpace f TT x,
          Filter.Tendsto (fun k ↦ Metric.infDist v (fiberTangentSpace f TS (y k) : Set E))
            Filter.atTop (nhds 0) := by
  constructor
  · intro h y hyS hyx v hv
    exact (h v hv).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hyx
      (Filter.Eventually.of_forall hyS))
  · intro h v hv
    refine Filter.tendsto_iff_seq_tendsto.mpr fun y hy ↦ ?_
    rw [tendsto_nhdsWithin_iff] at hy
    have hsub : ∃ k₀, ∀ k ≥ k₀, y k ∈ S := Filter.eventually_atTop.mp hy.2
    obtain ⟨k₀, hk₀⟩ := hsub
    let y' : ℕ → E := fun k ↦ y (k + k₀)
    have hy'S : ∀ k, y' k ∈ S := fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    have hy'x : Filter.Tendsto y' Filter.atTop (nhds x) :=
      hy.1.comp (Filter.tendsto_add_atTop_nat k₀)
    exact (Filter.tendsto_add_atTop_iff_nat k₀).mp (h y' hy'S hy'x v hv)

/-- At points outside $\overline{S}$, Thom–$a_f$ regularity holds vacuously. -/
theorem isThomAFAt_of_notMem_closure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {TS TT : E → Submodule ℝ E} {x : E}
    (hx : x ∉ closure S) : IsThomAFAt f S TS TT x := by
  intro v _
  rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hx]
  simp

/-- If $T_x T \cap \ker(Df_x) \le T_y S \cap \ker(Df_y)$ holds eventually for $y \in S$ near $x$,
then `IsThomAFAt f S TS TT x` holds. -/
theorem isThomAFAt_of_eventually_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S : Set E} {TS TT : E → Submodule ℝ E} {x : E}
    (hle : ∀ᶠ y in nhdsWithin x S, fiberTangentSpace f TT x ≤ fiberTangentSpace f TS y) :
    IsThomAFAt f S TS TT x := by
  intro v hv
  refine tendsto_const_nhds.congr' (hle.mono fun y hy ↦ ?_)
  exact (Metric.infDist_zero_of_mem (hy hv)).symm

/-- **Pairwise Thom–$a_f$ regularity**: a pair of strata $(S, T)$ satisfies Thom's $a_f$-condition
for $f$ if `IsThomAFAt f S TS TT x` holds at every $x \in T \cap \overline{S}$. -/
def IsThomAFPair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S T : Set E) (TS TT : E → Submodule ℝ E) : Prop :=
  ∀ x ∈ T ∩ closure S, IsThomAFAt f S TS TT x

/-- Definitional unfolding of `IsThomAFPair`. -/
theorem isThomAFPair_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S T : Set E} {TS TT : E → Submodule ℝ E} :
    IsThomAFPair f S T TS TT ↔ ∀ x ∈ T ∩ closure S, IsThomAFAt f S TS TT x := Iff.rfl

/-- **Thom–$a_f$ stratification** of a subset $Y \subseteq E$ for a map $f : E \to F$: a locally
finite partition of $Y$ into nonempty pairwise disjoint locally closed strata $S_\alpha$ satisfying
the relative frontier condition, equipped with tangent-space assignments $T_\alpha$ such that every
pair $(S_\alpha, S_\beta)$ satisfies Thom's $a_f$-condition. -/
structure IsThomAFStratification {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (Y : Set E) (S : ι → Set E) (T : ι → E → Submodule ℝ E) : Prop where
  /-- Local finiteness of the stratum family in $E$. -/
  locallyFinite : LocallyFinite S
  /-- Every stratum is nonempty. -/
  nonempty_stratum : ∀ α : ι, (S α).Nonempty
  /-- Every stratum is locally closed in $E$. -/
  isLocallyClosed_stratum : ∀ α : ι, IsLocallyClosed (S α)
  /-- Distinct indices have disjoint strata. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint S)
  /-- The union of all strata equals $Y$. -/
  iUnion_eq : (⋃ α, S α) = Y
  /-- Frontier condition: $\overline{S_\alpha} \cap Y$ is a union of strata. -/
  frontier_cond : ∀ α : ι, ∃ B : Set ι, closure (S α) ∩ Y = ⋃ β ∈ B, S β
  /-- Pairwise Thom–$a_f$ regularity between all pairs of strata. -/
  thomAF : ∀ α β : ι, IsThomAFPair f (S α) (S β) (T α) (T β)

/-- Unfolding characterization of `IsThomAFStratification`. -/
theorem isThomAFStratification_iff {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {Y : Set E} {S : ι → Set E} {T : ι → E → Submodule ℝ E} :
    IsThomAFStratification f Y S T ↔
      LocallyFinite S ∧ (∀ α : ι, (S α).Nonempty) ∧ (∀ α : ι, IsLocallyClosed (S α)) ∧
        Pairwise (Function.onFun Disjoint S) ∧ (⋃ α, S α) = Y ∧
        (∀ α : ι, ∃ B : Set ι, closure (S α) ∩ Y = ⋃ β ∈ B, S β) ∧
        (∀ α β : ι, IsThomAFPair f (S α) (S β) (T α) (T β)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

end ThomAFStratification

/-! ### standard Lean axioms Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

open CategoryTheory

/-- **Positive equimultiple family and tangent-cone Milnor fiber witness**: the continuous family
$f_t = X_0^3 + (1 + t) X_1^2 \in \mathbb{C}\llbracket X_0, X_1 \rrbracket$ ($t \in [0, 1]$) is
equimultiple of order $2$ and $\mu$-constant with $\mu(f_t) = 2$, and the tangent-cone Milnor
fiber of $f_0 = X_0^3 + X_1^2$ is `[Nontrivial]`, containing both `![0, 1]` and `![0, -1]`. -/
theorem exists_equimultiple_cusp_family_witness :
    ∃ f : ContinuousPowerSeriesFamily 2,
      IsEquimultiple f ∧
      IsMuConstant f ∧
      (∀ t : Set.Icc (0 : ℝ) 1, MvPowerSeries.order (f t) = 2) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, MvPowerSeries.milnorNumber (f t) = 2) ∧
      Nontrivial (tangentConeMilnorFiber (f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)) ∧
      ![(0 : ℂ), 1] ∈ tangentConeMilnorFiber (f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ∧
      ![(0 : ℂ), -1] ∈ tangentConeMilnorFiber (f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ∧
      ![(0 : ℂ), 0] ∉ tangentConeMilnorFiber (f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
  let fFun : Set.Icc (0 : ℝ) 1 → MvPowerSeries (Fin 2) ℂ := fun t ↦
    (MvPowerSeries.X (0 : Fin 2)) ^ 3 +
      MvPowerSeries.C ((1 + (t : ℝ) : ℝ) : ℂ) * (MvPowerSeries.X (1 : Fin 2)) ^ 2
  have hf_cont : ∀ d : Fin 2 →₀ ℕ, Continuous fun t ↦ (fFun t).coeff d := fun d ↦ by
    simp only [fFun, map_add]
    refine continuous_const.add ?_
    have hcoeff : ∀ t : Set.Icc (0 : ℝ) 1,
        MvPowerSeries.coeff d
          (MvPowerSeries.C ((1 + (t : ℝ) : ℝ) : ℂ) * (MvPowerSeries.X (1 : Fin 2)) ^ 2) =
          (if d = Finsupp.single 1 2 then ((1 + (t : ℝ) : ℝ) : ℂ) else 0) := fun t ↦ by
      rw [← MvPowerSeries.smul_eq_C_mul, map_smul, MvPowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hcoeff]
    split_ifs
    · exact Complex.continuous_ofReal.comp (continuous_const.add continuous_subtype_val)
    · exact continuous_const
  let f : ContinuousPowerSeriesFamily 2 :=
    ContinuousPowerSeriesFamily.ofCoeffContinuous fFun hf_cont
  have hc_ne (t : Set.Icc (0 : ℝ) 1) : ((1 + (t : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have ht : 0 ≤ (t : ℝ) := t.2.1
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hord (t : Set.Icc (0 : ℝ) 1) : MvPowerSeries.order (f t) = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, MvPowerSeries.order_eq_nat]
    have h0 : (2 : ℕ∞) ≤ ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 3).order :=
      le_trans (b := (3 : ℕ∞)) (by norm_num)
        (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 3 (MvPowerSeries.constantCoeff_X _))
    have h1 : (2 : ℕ∞) ≤ (MvPowerSeries.C ((1 + (t : ℝ) : ℝ) : ℂ) *
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2).order := by
      refine le_trans ?_ MvPowerSeries.le_order_mul
      exact le_add_of_nonneg_of_le zero_le (le_trans (by norm_num)
        (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 (MvPowerSeries.constantCoeff_X _)))
    have hle : (2 : ℕ∞) ≤ (f t).order := by
      change (2 : ℕ∞) ≤ (fFun t).order
      exact le_trans (le_inf h0 h1) MvPowerSeries.min_order_le_add
    refine ⟨⟨Finsupp.single 1 2, ?_, by simp⟩, fun d hd ↦
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hle)⟩
    change MvPowerSeries.coeff (Finsupp.single 1 2) (fFun t) ≠ 0
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 3 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    rw [map_add, MvPowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      zero_add, ← MvPowerSeries.smul_eq_C_mul, map_smul, MvPowerSeries.coeff_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one]
    exact hc_ne t
  have hμ (t : Set.Icc (0 : ℝ) 1) : MvPowerSeries.milnorNumber (f t) = 2 := by
    let bp : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.brieskornPham ![3, 2]
    have hJ : MvPowerSeries.jacobianIdeal (f t) = MvPowerSeries.jacobianIdeal bp := by
      have h0p : MvPowerSeries.pderiv (0 : Fin 2) (f t) =
          3 * (MvPowerSeries.X (0 : Fin 2)) ^ 2 := by
        change MvPowerSeries.pderiv (0 : Fin 2) (fFun t) = _
        rw [map_add, MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_self, mul_one,
          Derivation.leibniz, MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_pow,
          MvPowerSeries.pderiv_X_of_ne (by decide)]
        simp
      have h1p : MvPowerSeries.pderiv (1 : Fin 2) (f t) =
          MvPowerSeries.C (2 * ((1 + (t : ℝ) : ℝ) : ℂ)) * (MvPowerSeries.X (1 : Fin 2)) := by
        change MvPowerSeries.pderiv (1 : Fin 2) (fFun t) = _
        rw [map_add, MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_of_ne (by decide),
          Derivation.leibniz, MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_pow,
          MvPowerSeries.pderiv_X_self]
        simp only [mul_zero, add_zero, mul_one, Nat.cast_ofNat, smul_eq_mul, map_mul, map_ofNat]
        ring
      have hbp0 : MvPowerSeries.pderiv (0 : Fin 2) bp =
          3 * (MvPowerSeries.X (0 : Fin 2)) ^ 2 := by
        rw [show bp = (MvPowerSeries.X (0 : Fin 2)) ^ 3 + (MvPowerSeries.X 1) ^ 2 by
          simp [bp, MvPowerSeries.brieskornPham_def, Fin.sum_univ_two]]
        rw [map_add, MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_self, mul_one,
          MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_of_ne (by decide)]
        simp
      have hbp1 : MvPowerSeries.pderiv (1 : Fin 2) bp =
          2 * (MvPowerSeries.X (1 : Fin 2)) := by
        rw [show bp = (MvPowerSeries.X (0 : Fin 2)) ^ 3 + (MvPowerSeries.X 1) ^ 2 by
          simp [bp, MvPowerSeries.brieskornPham_def, Fin.sum_univ_two]]
        rw [map_add, MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_of_ne (by decide),
          MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_self]
        simp
      apply le_antisymm
      · rw [RingTheory.jacobianIdeal_le_iff]
        intro i
        fin_cases i
        · change MvPowerSeries.pderiv (0 : Fin 2) (f t) ∈ MvPowerSeries.jacobianIdeal bp
          rw [h0p, ← hbp0]
          exact RingTheory.derivation_mem_jacobianIdeal _ bp 0
        · change MvPowerSeries.pderiv (1 : Fin 2) (f t) ∈ MvPowerSeries.jacobianIdeal bp
          have hfac : MvPowerSeries.C (2 * ((1 + (t : ℝ) : ℝ) : ℂ)) *
              (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) =
              MvPowerSeries.C ((1 + (t : ℝ) : ℝ) : ℂ) * (2 * MvPowerSeries.X 1) := by
            rw [map_mul, map_ofNat]
            ring
          rw [h1p, hfac, ← hbp1]
          exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ bp 1)
      · rw [RingTheory.jacobianIdeal_le_iff]
        intro i
        fin_cases i
        · change MvPowerSeries.pderiv (0 : Fin 2) bp ∈ MvPowerSeries.jacobianIdeal (f t)
          rw [hbp0, ← h0p]
          exact RingTheory.derivation_mem_jacobianIdeal _ (f t) 0
        · change MvPowerSeries.pderiv (1 : Fin 2) bp ∈ MvPowerSeries.jacobianIdeal (f t)
          have hfac2 : (2 * (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ)) =
              MvPowerSeries.C ((1 + (t : ℝ) : ℝ) : ℂ)⁻¹ *
                (MvPowerSeries.C (2 * ((1 + (t : ℝ) : ℝ) : ℂ)) * MvPowerSeries.X 1) := by
            rw [← mul_assoc, ← map_mul,
              show ((1 + (t : ℝ) : ℝ) : ℂ)⁻¹ * (2 * ((1 + (t : ℝ) : ℝ) : ℂ)) = 2 by
                rw [mul_left_comm, inv_mul_cancel₀ (hc_ne t), mul_one], map_ofNat]
          rw [hbp1, hfac2, ← h1p]
          exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ (f t) 1)
    have hμ_bp : MvPowerSeries.milnorNumber bp = 2 := by
      rw [show bp = MvPowerSeries.brieskornPham ![3, 2] from rfl,
        MvPowerSeries.milnorNumber_brieskornPham ![3, 2] (fun i ↦ by fin_cases i <;> norm_num),
        Fin.prod_univ_two]
      norm_num
    rw [← hμ_bp]
    have hE : MvPowerSeries.MilnorAlgebra (f t) ≃ₐ[ℂ] MvPowerSeries.MilnorAlgebra bp :=
      AlgEquiv.ofAlgHom
        (RingTheory.liftMilnor _ _ (RingTheory.mkMilnor _ bp) fun i ↦
          RingTheory.mkMilnor_eq_zero_iff.mpr
            (hJ.le (RingTheory.derivation_mem_jacobianIdeal _ (f t) i)))
        (RingTheory.liftMilnor _ _ (RingTheory.mkMilnor _ (f t)) fun i ↦
          RingTheory.mkMilnor_eq_zero_iff.mpr
            (hJ.symm.le (RingTheory.derivation_mem_jacobianIdeal _ bp i)))
        (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun _ ↦ by simp))
        (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun _ ↦ by simp))
    rw [MvPowerSeries.milnorNumber_def, MvPowerSeries.milnorNumber_def]
    exact hE.toLinearEquiv.length_eq
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hhom : MvPowerSeries.homogeneousPart (MvPowerSeries.order (f t0)).toNat (f t0) =
      (MvPolynomial.X 1) ^ 2 := by
    rw [hord t0]
    ext e
    rw [MvPowerSeries.coeff_homogeneousPart]
    change (if e.degree = 2 then MvPowerSeries.coeff e (fFun t0) else 0) =
      ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2).coeff e
    have hco : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2).coeff e =
        MvPowerSeries.coeff e ((MvPowerSeries.X (1 : Fin 2)) ^ 2) := by
      rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    rw [hco]
    by_cases he : e.degree = 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
      change MvPowerSeries.coeff e ((MvPowerSeries.X 0) ^ 3 +
          MvPowerSeries.C ((1 + (0 : ℝ) : ℝ) : ℂ) * (MvPowerSeries.X 1) ^ 2) =
        MvPowerSeries.coeff e ((MvPowerSeries.X 1) ^ 2)
      rw [map_add, MvPowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by rintro rfl; simp at he),
        zero_add, ← MvPowerSeries.smul_eq_C_mul, map_smul]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he), eq_comm, MvPowerSeries.coeff_X_pow,
        ite_eq_right_iff]
      rintro rfl
      simp at he
  have hm1 : ![(0 : ℂ), 1] ∈ tangentConeMilnorFiber (f t0) := by
    rw [mem_tangentConeMilnorFiber_iff, hhom]
    simp
  have hm2 : ![(0 : ℂ), -1] ∈ tangentConeMilnorFiber (f t0) := by
    rw [mem_tangentConeMilnorFiber_iff, hhom]
    simp
  have hm0 : ![(0 : ℂ), 0] ∉ tangentConeMilnorFiber (f t0) := by
    rw [mem_tangentConeMilnorFiber_iff, hhom]
    simp
  have hne : (⟨![(0 : ℂ), 1], hm1⟩ : tangentConeMilnorFiber (f t0)) ≠ ⟨![(0 : ℂ), -1], hm2⟩ := by
    intro h
    have h1 := congrArg (fun p : tangentConeMilnorFiber (f t0) ↦ p.1 1) h
    norm_num at h1
  exact ⟨f, fun s t ↦ (hord s).trans (hord t).symm, fun s t ↦ (hμ s).trans (hμ t).symm,
    hord, hμ, ⟨⟨_, _, hne⟩⟩, hm1, hm2, hm0⟩

/-- **Negative equimultiplicity witness**: the family $g_t = t X_0 + X_0^2 + X_1^2$ fails both
equimultiplicity ($\mathrm{ord}(g_0) = 2 \ne 1 = \mathrm{ord}(g_1)$) and $\mu$-constancy. -/
theorem exists_non_equimultiple_family_witness :
    ∃ g : ContinuousPowerSeriesFamily 2, ¬IsEquimultiple g ∧ ¬IsMuConstant g := by
  let gFun : Set.Icc (0 : ℝ) 1 → MvPowerSeries (Fin 2) ℂ := fun t ↦
    MvPowerSeries.C ((t : ℝ) : ℂ) * MvPowerSeries.X 0 +
      (MvPowerSeries.X 0) ^ 2 + (MvPowerSeries.X 1) ^ 2
  have hg_cont : ∀ d : Fin 2 →₀ ℕ, Continuous fun t ↦ (gFun t).coeff d := fun d ↦ by
    simp only [gFun, map_add]
    refine (Continuous.add ?_ continuous_const).add continuous_const
    have hcoeff : ∀ t : Set.Icc (0 : ℝ) 1,
        MvPowerSeries.coeff d (MvPowerSeries.C ((t : ℝ) : ℂ) * MvPowerSeries.X (0 : Fin 2)) =
          (if d = Finsupp.single 0 1 then ((t : ℝ) : ℂ) else 0) := fun t ↦ by
      rw [← MvPowerSeries.smul_eq_C_mul, map_smul, MvPowerSeries.coeff_X]
      split_ifs <;> simp
    simp_rw [hcoeff]
    split_ifs
    · exact Complex.continuous_ofReal.comp continuous_subtype_val
    · exact continuous_const
  let g : ContinuousPowerSeriesFamily 2 :=
    ContinuousPowerSeriesFamily.ofCoeffContinuous gFun hg_cont
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hg0 : g t0 = (MvPowerSeries.X (0 : Fin 2)) ^ 2 + (MvPowerSeries.X (1 : Fin 2)) ^ 2 := by
    change gFun t0 = _
    simp [gFun, t0]
  have hord0 : MvPowerSeries.order (g t0) = 2 := by
    rw [hg0, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, MvPowerSeries.order_eq_nat]
    have hle : (2 : ℕ∞) ≤
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2 +
          (MvPowerSeries.X 1) ^ 2).order :=
      le_trans (le_inf
        (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 (MvPowerSeries.constantCoeff_X _))
        (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 (MvPowerSeries.constantCoeff_X _)))
        MvPowerSeries.min_order_le_add
    refine ⟨⟨Finsupp.single 0 2, ?_, by simp⟩, fun d hd ↦
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hle)⟩
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 2 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    rw [map_add, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
    exact one_ne_zero
  have hg1 : g t1 = MvPowerSeries.X (0 : Fin 2) +
      (MvPowerSeries.X 0) ^ 2 + (MvPowerSeries.X 1) ^ 2 := by
    change gFun t1 = _
    simp [gFun, t1]
  have hord1 : MvPowerSeries.order (g t1) = 1 := by
    rw [hg1, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, MvPowerSeries.order_eq_nat]
    have hle : (1 : ℕ∞) ≤ (MvPowerSeries.X (0 : Fin 2) +
        (MvPowerSeries.X 0) ^ 2 + (MvPowerSeries.X (1 : Fin 2)) ^ 2 :
        MvPowerSeries (Fin 2) ℂ).order := by
      refine le_trans (le_inf (le_inf ?_ ?_) ?_) (le_trans (inf_le_inf_right _
        MvPowerSeries.min_order_le_add) MvPowerSeries.min_order_le_add)
      · exact MvPowerSeries.nat_le_order fun d hd ↦ by
          have hd0 : d = 0 := by
            ext i
            by_cases hi : i ∈ d.support
            · exact Nat.lt_one_iff.mp <| lt_of_le_of_lt
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) hd
            · exact Finsupp.notMem_support_iff.mp hi
          rw [hd0]
          exact MvPowerSeries.constantCoeff_X _
      · exact le_trans (by norm_num)
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 (MvPowerSeries.constantCoeff_X _))
      · exact le_trans (by norm_num)
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero 2 (MvPowerSeries.constantCoeff_X _))
    refine ⟨⟨Finsupp.single 0 1, ?_, by simp⟩, fun d hd ↦
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hle)⟩
    have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 2 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    rw [map_add, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X_pow,
      MvPowerSeries.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), add_zero, add_zero]
    exact one_ne_zero
  have hμ0 : MvPowerSeries.milnorNumber (g t0) = 1 := by
    rw [hg0, show (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ 2 +
        (MvPowerSeries.X 1) ^ 2 = MvPowerSeries.brieskornPham ![2, 2] by
        simp [MvPowerSeries.brieskornPham_def, Fin.sum_univ_two]]
    rw [MvPowerSeries.milnorNumber_brieskornPham ![2, 2] (fun i ↦ by fin_cases i <;> norm_num),
      Fin.prod_univ_two]
    norm_num
  have hμ1 : MvPowerSeries.milnorNumber (g t1) = 0 := by
    have hp0 : MvPowerSeries.pderiv (0 : Fin 2) (g t1) = 1 + 2 * MvPowerSeries.X 0 := by
      rw [hg1, map_add, map_add, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_pow,
        MvPowerSeries.pderiv_X_self, mul_one, MvPowerSeries.pderiv_pow,
        MvPowerSeries.pderiv_X_of_ne (by decide)]
      simp
    have hunit : IsUnit (MvPowerSeries.pderiv (0 : Fin 2) (g t1)) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hp0, map_add, map_mul, map_one,
        MvPowerSeries.constantCoeff_X, mul_zero, add_zero]
      exact isUnit_one
    have htop : MvPowerSeries.jacobianIdeal (g t1) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (RingTheory.derivation_mem_jacobianIdeal _ (g t1) 0) hunit
    have hsub : Subsingleton (MvPowerSeries.MilnorAlgebra (g t1)) := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := RingTheory.mkMilnor_surjective _ (g t1) x
      obtain ⟨b, rfl⟩ := RingTheory.mkMilnor_surjective _ (g t1) y
      have ha : a ∈ MvPowerSeries.jacobianIdeal (g t1) := htop ▸ trivial
      have hb : b ∈ MvPowerSeries.jacobianIdeal (g t1) := htop ▸ trivial
      rw [RingTheory.mkMilnor_eq_zero_iff.mpr ha, RingTheory.mkMilnor_eq_zero_iff.mpr hb]⟩
    rw [MvPowerSeries.milnorNumber_def]
    exact Module.length_eq_zero_iff.mpr hsub
  refine ⟨g, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h t0 t1
    rw [hord0, hord1] at this
    norm_num at this
  · have := h t0 t1
    rw [hμ0, hμ1] at this
    norm_num at this

/-- **Borel–Moore homology positive and negative witness**: in degree $0$ over $\mathbb{Z}$,
`constBorelMooreHomology` is nontrivial on the compact discrete space `PUnit` (isomorphic to
`PUnit → ℤ`, hence `¬ IsZero`), whereas on the noncompact manifold `ℝ` it vanishes (`IsZero`),
contrasting with ordinary singular homology $H_0(\mathbb{R}; \mathbb{Z}) \ne 0$. -/
theorem exists_borelMooreHomology_compact_vs_real_witness :
    ¬Limits.IsZero (constBorelMooreHomology (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1}) 0) ∧
      Limits.IsZero (constBorelMooreHomology (ModuleCat.of ℤ ℤ) (TopCat.of ℝ) 0) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hpi := Limits.IsZero.of_iso h0
      (constBorelMooreHomologyZeroIsoPi (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1})).symm
    have hid : (𝟙 (ModuleCat.of ℤ (PUnit.{1} → ℤ))) = 0 := hpi.eq_of_src _ _
    have hval := congrArg (fun φ : ModuleCat.of ℤ (PUnit.{1} → ℤ) ⟶ ModuleCat.of ℤ (PUnit.{1} → ℤ) ↦
      φ (fun _ ↦ (1 : ℤ)) PUnit.unit) hid
    change (1 : ℤ) = 0 at hval
    exact one_ne_zero hval
  · exact isZero_constBorelMooreHomology_zero (ModuleCat.of ℤ ℤ) (TopCat.of ℝ)
      fun x ↦ by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        intro hc
        obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hc.isBounded
        have hle := hC (Set.mem_univ (max C 0 + 1)) (Set.mem_univ (0 : ℝ))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hle
        linarith [le_max_left C 0]

/-- **Positive Thom–$a_f$ stratification witness**: for $f(x, y) = x^2$ on $\mathbb{R}^2$, the
two-stratum partition $S_{\mathrm{true}} = \{x \ne 0\}$, $S_{\mathrm{false}} = \{x = 0\}$ with
tangent spaces $T_{\mathrm{true}} = \mathbb{R}^2$ and $T_{\mathrm{false}} = \{0\} \times \mathbb{R}$
forms a valid `IsThomAFStratification`. -/
theorem exists_thomAFStratification_sq_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    let S : Bool → Set (Fin 2 → ℝ) := fun b ↦ if b then {x | x 0 ≠ 0} else {x | x 0 = 0}
    let T : Bool → (Fin 2 → ℝ) → Submodule ℝ (Fin 2 → ℝ) := fun b _ ↦
      if b then ⊤ else Submodule.span ℝ {![0, 1]}
    IsThomAFStratification f Set.univ S T := by
  intro f S T
  have hS_true_open : IsOpen (S true) :=
    isOpen_ne.preimage (continuous_apply (0 : Fin 2))
  have hS_false_closed : IsClosed (S false) :=
    isClosed_eq (continuous_apply (0 : Fin 2)) continuous_const
  have h_ker_all : ∀ y : Fin 2 → ℝ,
      Submodule.span ℝ {![(0 : ℝ), 1]} ≤ LinearMap.ker ((fderiv ℝ f y).toLinearMap) := by
    intro y v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    have hdf : HasFDerivAt f ((2 * y 0) • p0) y := by
      have hp : HasFDerivAt p0 p0 y := ContinuousLinearMap.hasFDerivAt p0
      simpa only [f, p0, ContinuousLinearMap.proj_apply, Pi.mul_def, pow_two, mul_smul,
        two_smul] using hp.mul hp
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdf.fderiv]
    simp [p0]
  have h_ker_nz : ∀ y : Fin 2 → ℝ, y 0 ≠ 0 →
      LinearMap.ker ((fderiv ℝ f y).toLinearMap) = Submodule.span ℝ {![(0 : ℝ), 1]} := by
    intro y hy
    refine le_antisymm ?_ (h_ker_all y)
    intro v hv
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    have hdf : HasFDerivAt f ((2 * y 0) • p0) y := by
      have hp : HasFDerivAt p0 p0 y := ContinuousLinearMap.hasFDerivAt p0
      simpa only [f, p0, ContinuousLinearMap.proj_apply, Pi.mul_def, pow_two, mul_smul,
        two_smul] using hp.mul hp
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdf.fderiv, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_eq_zero] at hv
    have hv0 : v 0 = 0 := hv.resolve_left (mul_ne_zero two_ne_zero hy)
    rw [Submodule.mem_span_singleton]
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i <;> simp [hv0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact locallyFinite_of_finite S
  · intro b
    cases b
    · exact ⟨![0, 0], by simp [S]⟩
    · exact ⟨![1, 0], by simp [S]⟩
  · intro b
    cases b
    · exact hS_false_closed.isLocallyClosed
    · exact hS_true_open.isLocallyClosed
  · intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [Function.onFun, S, ↓reduceIte, Set.disjoint_iff]
      intro x ⟨hx0, hxne⟩
      exact hxne hx0
    · simp only [Function.onFun, S, ↓reduceIte, Set.disjoint_iff]
      intro x ⟨hxne, hx0⟩
      exact hxne hx0
    · exact absurd rfl hab
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x 0 = 0
    · exact ⟨false, by simp [S, hx]⟩
    · exact ⟨true, by simp [S, hx]⟩
  · intro a
    cases a
    · refine ⟨{false}, ?_⟩
      change closure (S false) ∩ Set.univ = ⋃ β ∈ ({false} : Set Bool), S β
      rw [Set.inter_univ, hS_false_closed.closure_eq, Set.biUnion_singleton]
    · refine ⟨Set.univ, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_iUnion, exists_true_left]
      constructor
      · intro _
        by_cases hx : x 0 = 0
        · exact ⟨false, by simp [S, hx]⟩
        · exact ⟨true, by simp [S, hx]⟩
      · intro _
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_cases hx : x 0 = 0
        · refine ⟨fun i ↦ if i = 0 then ε / 2 else x 1, ?_, ?_⟩
          · dsimp only [S]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            change (if (0 : Fin 2) = 0 then ε / 2 else x 1) ≠ 0
            simp [(half_pos hε).ne']
          · rw [dist_pi_lt_iff hε]
            intro i
            fin_cases i
            · simpa [hx, Real.dist_eq, abs_of_pos (half_pos hε)] using half_lt_self hε
            · simpa [Real.dist_eq] using hε
        · exact ⟨x, by simp [S, hx], by simpa using hε⟩
  · intro a b x hx
    cases a <;> cases b
    · refine isThomAFAt_of_eventually_le (Filter.Eventually.of_forall fun y _ ↦ ?_)
      simp only [fiberTangentSpace_def, T, Bool.false_eq_true, ↓reduceIte]
      intro hv
      exact ⟨hv.1, h_ker_all y hv.1⟩
    · exfalso
      have hsub : S true ∩ closure (S false) = ∅ := by
        rw [hS_false_closed.closure_eq]
        ext z; simp [S]
      exact Set.notMem_empty x (hsub ▸ hx)
    · refine isThomAFAt_of_eventually_le ?_
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.of_forall fun y _ ↦ ?_
      simp only [fiberTangentSpace_def, T, ↓reduceIte, Bool.false_eq_true, top_inf_eq]
      exact le_trans inf_le_left (h_ker_all y)
    · refine isThomAFAt_of_eventually_le ?_
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hx_true : x ∈ S true := by
        simpa using hx.1
      have hker_x := h_ker_nz x hx_true
      have hker_y := h_ker_nz y hy
      simp only [fiberTangentSpace_def, T, ↓reduceIte, top_inf_eq, hker_x, hker_y, le_rfl]

/-- **Negative Thom–$a_f$ witness**: for $g(x, y) = x y$ on $\mathbb{R}^2$ with the coarse
two-stratum partition $S_{\mathrm{true}} = \{x \ne 0\}$, $S_{\mathrm{false}} = \{x = 0\}$,
`IsThomAFPair` fails at the origin along the sequence
$y_k = ((k + 1)^{-1}, 0) \in S_{\mathrm{true}}$. -/
theorem exists_not_isThomAFPair_mul_witness :
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let S : Bool → Set (Fin 2 → ℝ) := fun b ↦ if b then {x | x 0 ≠ 0} else {x | x 0 = 0}
    let T : Bool → (Fin 2 → ℝ) → Submodule ℝ (Fin 2 → ℝ) := fun b _ ↦
      if b then ⊤ else Submodule.span ℝ {![0, 1]}
    ¬IsThomAFPair g (S true) (S false) (T true) (T false) := by
  intro g S T hpair
  have h0_mem : (0 : Fin 2 → ℝ) ∈ S false := by simp [S]
  have h0_cl : (0 : Fin 2 → ℝ) ∈ closure (S true) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨![ε / 2, 0], ?_, ?_⟩
    · simp [S, hε.ne']
    · rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · simpa [Real.dist_eq, abs_of_pos (half_pos hε)] using half_lt_self hε
      · simpa [Real.dist_eq] using hε
  have hat := isThomAFAt_iff_seqTendsto.mp (hpair 0 ⟨h0_mem, h0_cl⟩)
  let y : ℕ → Fin 2 → ℝ := fun k ↦ ![((k : ℝ) + 1)⁻¹, 0]
  have hyS : ∀ k, y k ∈ S true := fun k ↦ by
    dsimp only [S, y]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    change (((k : ℝ) + 1)⁻¹ : ℝ) ≠ 0
    positivity
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have ht := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      change Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0)
      exact ht
    · simp [y]
  have hv_mem : ![(0 : ℝ), 1] ∈ fiberTangentSpace g (T false) 0 := by
    rw [mem_fiberTangentSpace_iff]
    refine ⟨by simp [T], ?_⟩
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    have hdf0 : HasFDerivAt g (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      have hp0 : HasFDerivAt p0 p0 0 := ContinuousLinearMap.hasFDerivAt p0
      have hp1 : HasFDerivAt p1 p1 0 := ContinuousLinearMap.hasFDerivAt p1
      simpa only [g, p0, p1, ContinuousLinearMap.proj_apply, Pi.mul_def, Pi.zero_apply,
        zero_smul, add_zero] using hp0.mul hp1
    rw [hdf0.fderiv]
    simp
  have hlim := hat y hyS hy0 ![(0 : ℝ), 1] hv_mem
  have hge1 : ∀ k,
      1 ≤ Metric.infDist ![(0 : ℝ), 1] (fiberTangentSpace g (T true) (y k) : Set _) := by
    intro k
    refine (Metric.le_infDist (fiberTangentSpace_nonempty g (T true) (y k))).mpr fun w hw ↦ ?_
    rw [SetLike.mem_coe, mem_fiberTangentSpace_iff] at hw
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    have hdf_k : HasFDerivAt g ((((k : ℝ) + 1)⁻¹) • p1) (y k) := by
      have hp0 : HasFDerivAt p0 p0 (y k) := ContinuousLinearMap.hasFDerivAt p0
      have hp1 : HasFDerivAt p1 p1 (y k) := ContinuousLinearMap.hasFDerivAt p1
      simpa only [g, y, p0, p1, ContinuousLinearMap.proj_apply, Pi.mul_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_smul,
        add_zero] using hp0.mul hp1
    have hw_ker := hw.2
    rw [hdf_k.fderiv, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, mul_eq_zero] at hw_ker
    have hw1 : w 1 = 0 := hw_ker.resolve_left (by positivity)
    have hnorm := norm_le_pi_norm (![(0 : ℝ), 1] - w) 1
    rw [← dist_eq_norm] at hnorm
    simpa [hw1] using hnorm
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall hge1)
  norm_num at hle0

end Witnesses

end SingularityTheory
