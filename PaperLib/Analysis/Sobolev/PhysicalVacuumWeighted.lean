module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multi-Index Weighted Sobolev Spaces for Three-Dimensional Physical-Vacuum Flows

This module defines defining functions and open domains in `EuclideanSpace ℝ (Fin 3)`, weak
multi-index partial derivatives built from `TauCeti.HasWeakLineDerivOn`, classical multi-index
partial derivatives, weighted Sobolev norms and membership predicates `H_d^{k,σ}(Ω)` for scalar
and vector fields, and the Disconzi-Ifrim-Tataru (DIT) weighted state spaces and sequence
convergence topology for physical-vacuum free-boundary problems.

## Main declarations

* `WeightedSobolev.domainOfDefining`, `WeightedSobolev.openDomainOfDefining`,
  `WeightedSobolev.IsDefiningFunction`, `WeightedSobolev.ballDefiningFunction`,
  `WeightedSobolev.domainOfDefining_ballDefiningFunction`,
  `WeightedSobolev.isDefiningFunction_ballDefiningFunction`: defining functions in `ℝ³` and
  the canonical spherical ball witness.
* `WeightedSobolev.HasWeakCoordPartial3D`, `WeightedSobolev.HasWeakPartial3D`,
  `WeightedSobolev.weakPartial3D`, `WeightedSobolev.hasWeakPartial3D_of_contDiffOn`:
  distributional multi-index partial derivatives on open subsets of `ℝ³`, uniqueness almost
  everywhere, and agreement with classical iterated derivatives on smooth functions.
* `WeightedSobolev.coordPartial3D`, `WeightedSobolev.iteratedCoordPartial3D`,
  `WeightedSobolev.iteratedPartial3D`, `WeightedSobolev.multiIndexOrder`,
  `WeightedSobolev.multiIndexFinset`, `WeightedSobolev.multiIndexFinset_subset_of_le`:
  classical multi-index partial derivatives and multi-index summation sets in `ℝ³`.
* `WeightedSobolev.weightedSobolevNormSq`, `WeightedSobolev.MemWeightedSobolevHks`,
  `WeightedSobolev.weightedSobolevVecNormSq`, `WeightedSobolev.MemWeightedSobolevHksVec`:
  weighted Sobolev spaces `H_d^{k,σ}(Ω)` defined via weak derivatives.
* `WeightedSobolev.MemDITWeightedSpace`, `WeightedSobolev.ditWeightedNormSq`,
  `WeightedSobolev.IsDITState`, `WeightedSobolev.DITSeqConverges`,
  `WeightedSobolev.ditSeqConverges_const`, `WeightedSobolev.ditSeqConverges_const_of_contDiff`,
  `WeightedSobolev.ditSeqConverges_const_ballDefiningFunction`: weighted physical-vacuum state
  spaces, sequence convergence, and a bounded-ball non-vacuity witness.
-/

public section

noncomputable section

namespace WeightedSobolev

open MeasureTheory Filter Topology TopologicalSpace

/-! ### 1. Defining Functions and Domains in `ℝ³` -/

/-- The physical domain `Ω_d = {x ∈ ℝ³ | 0 < d(x)}` cut out by a defining function `d`. -/
def domainOfDefining (d : EuclideanSpace ℝ (Fin 3) → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < d x}

/-- Set-level unfolding of `domainOfDefining`. -/
theorem domainOfDefining_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) :
    domainOfDefining d = {x | 0 < d x} := by rfl

@[simp]
theorem mem_domainOfDefining (d : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : x ∈ domainOfDefining d ↔ 0 < d x := by rfl

/-- The open interior `interior (domainOfDefining d)` packaged as an open subset of `ℝ³`. -/
def openDomainOfDefining (d : EuclideanSpace ℝ (Fin 3) → ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨interior (domainOfDefining d), isOpen_interior⟩

/-- Unfolding of `openDomainOfDefining`. -/
theorem openDomainOfDefining_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) :
    openDomainOfDefining d = ⟨interior (domainOfDefining d), isOpen_interior⟩ := by rfl

@[simp]
theorem openDomainOfDefining_coe (d : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))) =
      interior (domainOfDefining d) := by rfl

/-- When `domainOfDefining d` is open, `openDomainOfDefining d` coincides with it as a set. -/
theorem openDomainOfDefining_coe_of_isOpen {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : IsOpen (domainOfDefining d)) :
    (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))) = domainOfDefining d :=
  hd.interior_eq

/-- A nonnegative continuous function `d : ℝ³ → ℝ` is a defining function if at every boundary
point `x ∈ ∂Ω_d` it admits a nonzero Fréchet derivative within `closure Ω_d`. -/
def IsDefiningFunction (d : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ x, 0 ≤ d x) ∧ Continuous d ∧
    ∀ x ∈ frontier (domainOfDefining d),
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        L ≠ 0 ∧ HasFDerivWithinAt d L (closure (domainOfDefining d)) x

/-- Unfolding characterization of `IsDefiningFunction`. -/
theorem isDefiningFunction_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsDefiningFunction d ↔
      (∀ x, 0 ≤ d x) ∧ Continuous d ∧
        ∀ x ∈ frontier (domainOfDefining d),
          ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
            L ≠ 0 ∧ HasFDerivWithinAt d L (closure (domainOfDefining d)) x := by rfl

/-- A defining function is everywhere nonnegative on `ℝ³`. -/
theorem IsDefiningFunction.nonneg {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : IsDefiningFunction d) : ∀ x, 0 ≤ d x := hd.1

/-- A defining function is continuous on `ℝ³`. -/
theorem IsDefiningFunction.continuous {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : IsDefiningFunction d) : Continuous d := hd.2.1

/-- At every frontier point of `domainOfDefining d`, a defining function has a nonzero Fréchet
derivative within `closure (domainOfDefining d)`. -/
theorem IsDefiningFunction.frontier_hasFDerivWithinAt {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : IsDefiningFunction d) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (domainOfDefining d)) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      L ≠ 0 ∧ HasFDerivWithinAt d L (closure (domainOfDefining d)) x := hd.2.2 x hx

/-- The domain cut out by a defining function is open. -/
theorem IsDefiningFunction.isOpen_domain {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : IsDefiningFunction d) : IsOpen (domainOfDefining d) :=
  isOpen_lt continuous_const hd.continuous

/-- For a defining function `d`, the carrier of `openDomainOfDefining d` is
`domainOfDefining d`. -/
theorem IsDefiningFunction.openDomainOfDefining_coe {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : IsDefiningFunction d) :
    (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))) = domainOfDefining d :=
  openDomainOfDefining_coe_of_isOpen hd.isOpen_domain

/-- Parabolic defining function `x ↦ max 0 (R² - ‖x‖²)` for the ball of radius `R` in `ℝ³`. -/
def ballDefiningFunction (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max 0 (R ^ 2 - ‖x‖ ^ 2)

/-- Function-level unfolding of `ballDefiningFunction`. -/
theorem ballDefiningFunction_def (R : ℝ) :
    ballDefiningFunction R = fun x ↦ max 0 (R ^ 2 - ‖x‖ ^ 2) := by rfl

@[simp]
theorem ballDefiningFunction_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ballDefiningFunction R x = max 0 (R ^ 2 - ‖x‖ ^ 2) := by rfl

/-- For `0 < R`, the domain of `ballDefiningFunction R` is the open ball `Metric.ball 0 R`. -/
theorem domainOfDefining_ballDefiningFunction {R : ℝ} (hR : 0 < R) :
    domainOfDefining (ballDefiningFunction R) = Metric.ball 0 R := by
  ext x
  simp only [mem_domainOfDefining, ballDefiningFunction_apply, lt_max_iff, lt_self_iff_false,
    false_or, sub_pos, Metric.mem_ball, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

private lemma ballDefiningFunction_frontier_hasFDerivWithinAt {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (domainOfDefining (ballDefiningFunction R))) :
    2 * R ≤ ‖-(2 • innerSL ℝ x)‖ ∧
      HasFDerivWithinAt (ballDefiningFunction R) (-(2 • innerSL ℝ x))
        (closure (domainOfDefining (ballDefiningFunction R))) x := by
  rw [domainOfDefining_ballDefiningFunction hR] at hx ⊢
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) = Metric.closedBall 0 R :=
    closure_ball 0 (ne_of_gt hR)
  have hfr : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rwa [frontier_ball 0 (ne_of_gt hR)] at hx
  have hnorm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hfr
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := -(2 • innerSL ℝ x)
  refine ⟨?_, ?_⟩
  · have hval : ‖L x‖ = 2 * R ^ 2 := by
      have hLx : L x = -(2 * ‖x‖ ^ 2) := by simp [L]
      rw [hLx, hnorm, norm_neg, Real.norm_of_nonneg (by positivity)]
    have hle : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    rw [hval, hnorm] at hle
    nlinarith
  · have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
        (2 • innerSL ℝ x) x := by simpa using (hasFDerivAt_id x).norm_sq
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ R ^ 2 - ‖y‖ ^ 2) L x := by
      simpa [L] using hsq.const_sub (R ^ 2)
    refine hf.hasFDerivWithinAt.congr ?_ ?_
    · intro y hy
      rw [hcl, Metric.mem_closedBall, dist_zero_right] at hy
      exact max_eq_right (sub_nonneg.mpr (by nlinarith [norm_nonneg y]))
    · exact max_eq_right (sub_nonneg.mpr (by rw [hnorm]))

/-- For `0 < R`, `ballDefiningFunction R` is a defining function in `ℝ³`. -/
theorem isDefiningFunction_ballDefiningFunction {R : ℝ} (hR : 0 < R) :
    IsDefiningFunction (ballDefiningFunction R) := by
  refine ⟨fun _ ↦ le_max_left 0 _,
    continuous_const.max (continuous_const.sub (continuous_norm.pow 2)), fun x hx ↦ ?_⟩
  obtain ⟨hnorm, hderiv⟩ := ballDefiningFunction_frontier_hasFDerivWithinAt hR hx
  refine ⟨-(2 • innerSL ℝ x), ?_, hderiv⟩
  intro h0
  rw [h0, norm_zero] at hnorm
  linarith

/-! ### 2. Weak and Classical Multi-Index Partial Derivatives in `ℝ³` -/

/-- Inductive characterization of the `n`-th iterated weak coordinate derivative of `f` along the
`i`-th standard basis direction on an open set `Ω ⊆ ℝ³`, built on `TauCeti.HasWeakLineDerivOn`. -/
def HasWeakCoordPartial3D (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    ℕ → (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → ℝ) → Prop
  | 0, f, g => LocallyIntegrableOn f Ω volume ∧ f =ᵐ[volume.restrict Ω] g
  | n + 1, f, g =>
      ∃ h, HasWeakCoordPartial3D Ω i n f h ∧
        TauCeti.HasWeakLineDerivOn volume Ω h g (EuclideanSpace.single i 1)

@[simp]
theorem hasWeakCoordPartial3D_zero (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (i : Fin 3) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasWeakCoordPartial3D Ω i 0 f g ↔
      LocallyIntegrableOn f Ω volume ∧ f =ᵐ[volume.restrict Ω] g := by rfl

@[simp]
theorem hasWeakCoordPartial3D_succ (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (i : Fin 3) (n : ℕ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasWeakCoordPartial3D Ω i (n + 1) f g ↔
      ∃ h, HasWeakCoordPartial3D Ω i n f h ∧
        TauCeti.HasWeakLineDerivOn volume Ω h g (EuclideanSpace.single i 1) := by rfl

/-- Replacing `f` by an a.e. equal function on `Ω` preserves `HasWeakCoordPartial3D`. -/
theorem HasWeakCoordPartial3D.congr_left {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {i : Fin 3}
    {n : ℕ} {f₁ f₂ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : HasWeakCoordPartial3D Ω i n f₁ g) (heq : f₁ =ᵐ[volume.restrict Ω] f₂) :
    HasWeakCoordPartial3D Ω i n f₂ g := by
  induction n generalizing g with
  | zero => exact ⟨hf.1.congr heq, heq.symm.trans hf.2⟩
  | succ m ih =>
    rcases hf with ⟨h, hh, hderiv⟩
    exact ⟨h, ih hh, hderiv⟩

/-- Replacing `g` by an a.e. equal function on `Ω` preserves `HasWeakCoordPartial3D`. -/
theorem HasWeakCoordPartial3D.congr_right {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {i : Fin 3}
    {n : ℕ} {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : HasWeakCoordPartial3D Ω i n f g₁) (heq : g₁ =ᵐ[volume.restrict Ω] g₂) :
    HasWeakCoordPartial3D Ω i n f g₂ := by
  cases n with
  | zero => exact ⟨hg.1, hg.2.trans heq⟩
  | succ m =>
    rcases hg with ⟨h, hh, hderiv⟩
    exact ⟨h, hh, hderiv.congr_ae_deriv heq⟩

/-- Weak coordinate partial derivatives are unique almost everywhere on `Ω`. -/
theorem HasWeakCoordPartial3D.ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {i : Fin 3} {n : ℕ}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : HasWeakCoordPartial3D Ω i n f g₁) (h₂ : HasWeakCoordPartial3D Ω i n f g₂) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  induction n generalizing g₁ g₂ with
  | zero => exact h₁.2.symm.trans h₂.2
  | succ m ih =>
    rcases h₁ with ⟨k₁, hk₁, hd₁⟩
    rcases h₂ with ⟨k₂, hk₂, hd₂⟩
    exact (hd₁.congr_ae (ih hk₁ hk₂)).ae_eq hd₂

/-- The zero function has zero `n`-th weak coordinate partial derivative along every axis. -/
theorem HasWeakCoordPartial3D.zero_fun (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (i : Fin 3) (n : ℕ) : HasWeakCoordPartial3D Ω i n 0 0 := by
  induction n with
  | zero => exact ⟨locallyIntegrableOn_zero, EventuallyEq.rfl⟩
  | succ m ih => exact ⟨0, ih, TauCeti.hasWeakLineDerivOn_zero⟩

/-- Multi-index weak partial derivative predicate `∂^α f = g` on an open set `Ω ⊆ ℝ³`, obtained
by chaining weak coordinate partial derivatives along axes `0`, `1`, and `2`. -/
def HasWeakPartial3D (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (α : Fin 3 → ℕ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ f₀ f₁, HasWeakCoordPartial3D Ω 0 (α 0) f f₀ ∧
    HasWeakCoordPartial3D Ω 1 (α 1) f₀ f₁ ∧
    HasWeakCoordPartial3D Ω 2 (α 2) f₁ g

/-- Unfolding characterization of `HasWeakPartial3D`. -/
theorem hasWeakPartial3D_def (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (α : Fin 3 → ℕ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasWeakPartial3D Ω α f g ↔
      ∃ f₀ f₁, HasWeakCoordPartial3D Ω 0 (α 0) f f₀ ∧
        HasWeakCoordPartial3D Ω 1 (α 1) f₀ f₁ ∧
        HasWeakCoordPartial3D Ω 2 (α 2) f₁ g := by rfl

/-- Replacing `f` by an a.e. equal function on `Ω` preserves `HasWeakPartial3D`. -/
theorem HasWeakPartial3D.congr_left {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {α : Fin 3 → ℕ}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : HasWeakPartial3D Ω α f₁ g) (heq : f₁ =ᵐ[volume.restrict Ω] f₂) :
    HasWeakPartial3D Ω α f₂ g := by
  rcases hf with ⟨h₀, h₁, hh₀, hh₁, hh₂⟩
  exact ⟨h₀, h₁, hh₀.congr_left heq, hh₁, hh₂⟩

/-- Replacing `g` by an a.e. equal function on `Ω` preserves `HasWeakPartial3D`. -/
theorem HasWeakPartial3D.congr_right {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {α : Fin 3 → ℕ}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : HasWeakPartial3D Ω α f g₁) (heq : g₁ =ᵐ[volume.restrict Ω] g₂) :
    HasWeakPartial3D Ω α f g₂ := by
  rcases hg with ⟨h₀, h₁, hh₀, hh₁, hh₂⟩
  exact ⟨h₀, h₁, hh₀, hh₁, hh₂.congr_right heq⟩

/-- Weak multi-index partial derivatives are unique almost everywhere on `Ω`. -/
theorem HasWeakPartial3D.ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {α : Fin 3 → ℕ}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : HasWeakPartial3D Ω α f g₁) (h₂ : HasWeakPartial3D Ω α f g₂) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  rcases h₁ with ⟨a₀, a₁, ha₀, ha₁, ha₂⟩
  rcases h₂ with ⟨b₀, b₁, hb₀, hb₁, hb₂⟩
  exact (ha₂.congr_left ((ha₁.congr_left (ha₀.ae_eq hb₀)).ae_eq hb₁)).ae_eq hb₂

/-- The zero function has zero weak multi-index partial derivative for every `α`. -/
theorem HasWeakPartial3D.zero_fun (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (α : Fin 3 → ℕ) : HasWeakPartial3D Ω α 0 0 :=
  ⟨0, 0, .zero_fun Ω 0 (α 0), .zero_fun Ω 1 (α 1), .zero_fun Ω 2 (α 2)⟩

/-- Chosen representative of the weak multi-index partial derivative `∂^α f` on `Ω`, defaulting
to `0` when no weak derivative exists. -/
def weakPartial3D (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (α : Fin 3 → ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  @dite _ (∃ g, HasWeakPartial3D Ω α f g) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Unfolding of `weakPartial3D`. -/
theorem weakPartial3D_def (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (α : Fin 3 → ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weakPartial3D Ω α f =
      @dite _ (∃ g, HasWeakPartial3D Ω α f g) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- If `HasWeakPartial3D Ω α f g`, then `weakPartial3D Ω α f` agrees with `g` a.e. on `Ω`. -/
theorem HasWeakPartial3D.weakPartial3D_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {α : Fin 3 → ℕ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (h : HasWeakPartial3D Ω α f g) :
    weakPartial3D Ω α f =ᵐ[volume.restrict Ω] g := by
  rw [weakPartial3D_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).ae_eq h
  · exact absurd ⟨g, h⟩ hex

/-- The chosen weak partial derivative of `0` vanishes almost everywhere on `Ω`. -/
theorem weakPartial3D_zero_ae (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (α : Fin 3 → ℕ) :
    weakPartial3D Ω α 0 =ᵐ[volume.restrict Ω] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) :=
  (HasWeakPartial3D.zero_fun Ω α).weakPartial3D_ae_eq

/-- Functions agreeing a.e. on `Ω` have a.e. equal weak partial derivatives on `Ω`. -/
theorem weakPartial3D_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (α : Fin 3 → ℕ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (heq : f₁ =ᵐ[volume.restrict Ω] f₂) :
    weakPartial3D Ω α f₁ =ᵐ[volume.restrict Ω] weakPartial3D Ω α f₂ := by
  by_cases h₁ : ∃ g, HasWeakPartial3D Ω α f₁ g
  · rcases h₁ with ⟨g, hg₁⟩
    exact hg₁.weakPartial3D_ae_eq.trans (hg₁.congr_left heq).weakPartial3D_ae_eq.symm
  · have h₂ : ¬ ∃ g, HasWeakPartial3D Ω α f₂ g := by
      rintro ⟨g, hg₂⟩; exact h₁ ⟨g, hg₂.congr_left heq.symm⟩
    rw [weakPartial3D_def, weakPartial3D_def]
    split_ifs
    exact EventuallyEq.rfl

/-- Functions agreeing pointwise on `Ω` have a.e. equal weak partial derivatives on `Ω`. -/
theorem weakPartial3D_congr_eqOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (α : Fin 3 → ℕ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (heq : Set.EqOn f₁ f₂ (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    weakPartial3D Ω α f₁ =ᵐ[volume.restrict Ω] weakPartial3D Ω α f₂ :=
  weakPartial3D_congr_ae α (ae_restrict_of_forall_mem Ω.isOpen.measurableSet heq)

/-- Classical directional partial derivative of `f : ℝ³ → ℝ` along the `i`-th coordinate vector. -/
def coordPartial3D (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Function-level unfolding of `coordPartial3D`. -/
theorem coordPartial3D_def (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coordPartial3D i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

@[simp]
theorem coordPartial3D_apply (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial3D i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

@[simp]
theorem coordPartial3D_zero (i : Fin 3) : coordPartial3D i 0 = 0 := by
  ext x; simp [coordPartial3D_apply]

/-- Iterated `n`-fold classical partial derivative along coordinate `i ∈ Fin 3`. -/
def iteratedCoordPartial3D (i : Fin 3) :
    ℕ → (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → ℝ)
  | 0 => id
  | n + 1 => fun f ↦ coordPartial3D i (iteratedCoordPartial3D i n f)

@[simp]
theorem iteratedCoordPartial3D_zero (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    iteratedCoordPartial3D i 0 f = f := by rfl

@[simp]
theorem iteratedCoordPartial3D_succ (i : Fin 3) (n : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    iteratedCoordPartial3D i (n + 1) f = coordPartial3D i (iteratedCoordPartial3D i n f) := by rfl

@[simp]
theorem iteratedCoordPartial3D_zero_fun (i : Fin 3) (n : ℕ) :
    iteratedCoordPartial3D i n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [iteratedCoordPartial3D_succ, ih, coordPartial3D_zero]

/-- Classical multi-index partial derivative `∂^α f = ∂_2^{α₂} ∂_1^{α₁} ∂_0^{α₀} f` in `ℝ³`. -/
def iteratedPartial3D (α : Fin 3 → ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  iteratedCoordPartial3D 2 (α 2)
    (iteratedCoordPartial3D 1 (α 1) (iteratedCoordPartial3D 0 (α 0) f))

/-- Unfolding of `iteratedPartial3D`. -/
theorem iteratedPartial3D_def (α : Fin 3 → ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    iteratedPartial3D α f =
      iteratedCoordPartial3D 2 (α 2)
        (iteratedCoordPartial3D 1 (α 1) (iteratedCoordPartial3D 0 (α 0) f)) := by rfl

@[simp]
theorem iteratedPartial3D_zero_index (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    iteratedPartial3D 0 f = f := by rfl

@[simp]
theorem iteratedPartial3D_zero_fun (α : Fin 3 → ℕ) : iteratedPartial3D α 0 = 0 := by
  simp [iteratedPartial3D_def]

private lemma contDiffOn_coordPartial3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (i : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordPartial3D i f) Ω := by
  rw [coordPartial3D_def]
  exact (hf.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const

private lemma contDiffOn_iteratedCoordPartial3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (i : Fin 3) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iteratedCoordPartial3D i n f) Ω := by
  induction n with
  | zero => exact hf
  | succ m ih => exact contDiffOn_coordPartial3D i ih

private lemma hasWeakCoordPartial3D_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (i : Fin 3) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) (n : ℕ) :
    HasWeakCoordPartial3D Ω i n f (iteratedCoordPartial3D i n f) := by
  induction n with
  | zero =>
    exact ⟨hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, EventuallyEq.rfl⟩
  | succ m ih =>
    have hcm := contDiffOn_iteratedCoordPartial3D i hf m
    have hcsucc := contDiffOn_coordPartial3D i hcm
    refine ⟨iteratedCoordPartial3D i m f, ih,
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hcm.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
        (hcsucc.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun x hx ↦ ?_⟩
    have hdiff := (hcm.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hx)
    exact hdiff.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i 1)

/-- For a smooth function on an open set `Ω ⊆ ℝ³`, its classical multi-index partial derivative
`iteratedPartial3D α f` is its weak partial derivative on `Ω`. -/
theorem hasWeakPartial3D_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) (α : Fin 3 → ℕ) :
    HasWeakPartial3D Ω α f (iteratedPartial3D α f) := by
  have h0 := contDiffOn_iteratedCoordPartial3D 0 hf (α 0)
  have h1 := contDiffOn_iteratedCoordPartial3D 1 h0 (α 1)
  exact ⟨_, _, hasWeakCoordPartial3D_of_contDiffOn 0 hf (α 0),
    hasWeakCoordPartial3D_of_contDiffOn 1 h0 (α 1),
    hasWeakCoordPartial3D_of_contDiffOn 2 h1 (α 2)⟩

/-! ### 3. Multi-Index Sets and Weighted Sobolev Spaces `H_d^{k,σ}(Ω)` -/

/-- Total order `|α| = α 0 + α 1 + α 2` of a 3D multi-index `α : Fin 3 → ℕ`. -/
def multiIndexOrder (α : Fin 3 → ℕ) : ℕ := α 0 + α 1 + α 2

/-- Unfolding of `multiIndexOrder`. -/
theorem multiIndexOrder_def (α : Fin 3 → ℕ) : multiIndexOrder α = α 0 + α 1 + α 2 := by rfl

@[simp]
theorem multiIndexOrder_zero : multiIndexOrder 0 = 0 := by rfl

/-- Finite set of all 3D multi-indices `α : Fin 3 → ℕ` of total order at most `k`. -/
def multiIndexFinset (k : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (k + 1)).filter (fun α ↦ multiIndexOrder α ≤ k)

/-- Unfolding of `multiIndexFinset`. -/
theorem multiIndexFinset_def (k : ℕ) :
    multiIndexFinset k =
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (k + 1)).filter
        (fun α ↦ multiIndexOrder α ≤ k) := by rfl

@[simp]
theorem mem_multiIndexFinset (k : ℕ) (α : Fin 3 → ℕ) :
    α ∈ multiIndexFinset k ↔ multiIndexOrder α ≤ k := by
  simp only [multiIndexFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  rw [multiIndexOrder_def] at h
  fin_cases i <;> dsimp <;> omega

/-- Monotonicity of `multiIndexFinset` in the derivative order `k`. -/
theorem multiIndexFinset_subset_of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    multiIndexFinset k₁ ⊆ multiIndexFinset k₂ := fun _ hα ↦
  (mem_multiIndexFinset k₂ _).mpr (le_trans ((mem_multiIndexFinset k₁ _).mp hα) hk)

/-- Squared weighted Sobolev norm `‖f‖_{H_d^{k,σ}(Ω)}²` on `openDomainOfDefining d`, defined
using the distributional multi-index partial derivatives `weakPartial3D`. -/
def weightedSobolevNormSq (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ α ∈ multiIndexFinset k,
    ∫ x in (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))),
      (d x) ^ (2 * σ) * (weakPartial3D (openDomainOfDefining d) α f x) ^ 2

/-- Unfolding of `weightedSobolevNormSq`. -/
theorem weightedSobolevNormSq_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weightedSobolevNormSq d k σ f =
      ∑ α ∈ multiIndexFinset k,
        ∫ x in (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))),
          (d x) ^ (2 * σ) * (weakPartial3D (openDomainOfDefining d) α f x) ^ 2 := by rfl

/-- Membership predicate for the weighted Sobolev space `H_d^{k,σ}(Ω)`: the weight exponent
satisfies `σ > -1/2` and every multi-index of order `≤ k` admits a weak partial derivative on
`openDomainOfDefining d` that is square-integrable against `d^{2σ}`. -/
def MemWeightedSobolevHks (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (-1 / 2 : ℝ) < σ ∧
    ∀ α ∈ multiIndexFinset k,
      ∃ g, HasWeakPartial3D (openDomainOfDefining d) α f g ∧
        IntegrableOn (fun x ↦ (d x) ^ (2 * σ) * (g x) ^ 2)
          (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))) volume

/-- Unfolding characterization of `MemWeightedSobolevHks`. -/
theorem memWeightedSobolevHks_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    MemWeightedSobolevHks d k σ f ↔
      (-1 / 2 : ℝ) < σ ∧
        ∀ α ∈ multiIndexFinset k,
          ∃ g, HasWeakPartial3D (openDomainOfDefining d) α f g ∧
            IntegrableOn (fun x ↦ (d x) ^ (2 * σ) * (g x) ^ 2)
              (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))) volume := by rfl

/-- Squared componentwise weighted Sobolev norm for vector fields `v : ℝ³ → ℝ³`. -/
def weightedSobolevVecNormSq (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, weightedSobolevNormSq d k σ (fun x ↦ (v x).ofLp i)

/-- Unfolding of `weightedSobolevVecNormSq`. -/
theorem weightedSobolevVecNormSq_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    weightedSobolevVecNormSq d k σ v =
      ∑ i : Fin 3, weightedSobolevNormSq d k σ (fun x ↦ (v x).ofLp i) := by rfl

/-- Componentwise membership predicate for vector fields in `H_d^{k,σ}(Ω; ℝ³)`. -/
def MemWeightedSobolevHksVec (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i : Fin 3, MemWeightedSobolevHks d k σ (fun x ↦ (v x).ofLp i)

/-- Unfolding characterization of `MemWeightedSobolevHksVec`. -/
theorem memWeightedSobolevHksVec_def (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MemWeightedSobolevHksVec d k σ v ↔
      ∀ i : Fin 3, MemWeightedSobolevHks d k σ (fun x ↦ (v x).ofLp i) := by rfl

/-! ### 4. DIT Weighted Spaces `ℋ_d^{2k}(Ω)` and State-Space Convergence -/

/-- Membership in the Disconzi-Ifrim-Tataru weighted space
`ℋ_d^{2k}(Ω) = H_d^{2k, k + (1 - κ)/(2κ)}(Ω) × H_d^{2k, k + (1 - κ)/(2κ) + 1/2}(Ω; ℝ³)`
for a positive polytropic exponent `κ > 0`. -/
def MemDITWeightedSpace (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ)
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < κ ∧
    MemWeightedSobolevHks d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ)) r ∧
    MemWeightedSobolevHksVec d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ) + 1 / 2) v

/-- Unfolding characterization of `MemDITWeightedSpace`. -/
theorem memDITWeightedSpace_def (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ)
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MemDITWeightedSpace κ d k r v ↔
      0 < κ ∧
        MemWeightedSobolevHks d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ)) r ∧
        MemWeightedSobolevHksVec d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ) + 1 / 2) v := by rfl

/-- Squared norm on the DIT weighted space `ℋ_d^{2k}(Ω)`. -/
def ditWeightedNormSq (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ)
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  weightedSobolevNormSq d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ)) r +
    weightedSobolevVecNormSq d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ) + 1 / 2) v

/-- Unfolding of `ditWeightedNormSq`. -/
theorem ditWeightedNormSq_def (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ)
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ditWeightedNormSq κ d k r v =
      weightedSobolevNormSq d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ)) r +
        weightedSobolevVecNormSq d (2 * k) ((k : ℝ) + (1 - κ) / (2 * κ) + 1 / 2) v := by rfl

/-- A physical-vacuum DIT state `(r, v)` consists of a defining function `r` together with
membership `(r, v) ∈ ℋ_r^{2k}(Ω_r)`. -/
def IsDITState (κ : ℝ) (k : ℕ) (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsDefiningFunction r ∧ MemDITWeightedSpace κ r k r v

/-- Unfolding characterization of `IsDITState`. -/
theorem isDITState_def (κ : ℝ) (k : ℕ) (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsDITState κ k r v ↔ IsDefiningFunction r ∧ MemDITWeightedSpace κ r k r v := by rfl

/-- Sequential convergence `(r_n, v_n) → (r, v)` in the DIT physical-vacuum state topology:
positivity `0 < κ`, uniform boundary nondegeneracy of `∇ r_n` within `closure (domainOfDefining
(r_n))`, uniform-plus-Lipschitz convergence `r_n → r` on `ℝ³`, and uniform smooth approximation
on an open neighborhood of `closure (domainOfDefining r)` with `MemDITWeightedSpace` guards. -/
def DITSeqConverges (κ : ℝ) (k : ℕ)
    (rn : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vn : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < κ ∧
    (∃ c > 0, ∀ n x, x ∈ frontier (domainOfDefining (rn n)) →
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        c ≤ ‖L‖ ∧ HasFDerivWithinAt (rn n) L (closure (domainOfDefining (rn n))) x) ∧
    (∀ ε (hε : 0 < ε), ∃ N, ∀ n ≥ N,
      (∀ x, |rn n x - r x| ≤ ε) ∧
      LipschitzWith ⟨ε, hε.le⟩ (fun x ↦ rn n x - r x)) ∧
    (∀ ε > 0, ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ closure (domainOfDefining r) ⊆ U ∧
      ∃ (rS : EuclideanSpace ℝ (Fin 3) → ℝ)
        (vS : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ContDiffOn ℝ (⊤ : ℕ∞) rS U ∧ ContDiffOn ℝ (⊤ : ℕ∞) vS U ∧
        MemDITWeightedSpace κ r k (r - rS) (v - vS) ∧
        ditWeightedNormSq κ r k (r - rS) (v - vS) ≤ ε ^ 2 ∧
        ∃ N, ∀ n ≥ N,
          MemDITWeightedSpace κ (rn n) k (rn n - rS) (vn n - vS) ∧
          ditWeightedNormSq κ (rn n) k (rn n - rS) (vn n - vS) ≤ ε ^ 2)

/-- Unfolding characterization of `DITSeqConverges`. -/
theorem ditSeqConverges_def (κ : ℝ) (k : ℕ)
    (rn : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vn : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    DITSeqConverges κ k rn vn r v ↔
      0 < κ ∧
        (∃ c > 0, ∀ n x, x ∈ frontier (domainOfDefining (rn n)) →
          ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
            c ≤ ‖L‖ ∧ HasFDerivWithinAt (rn n) L (closure (domainOfDefining (rn n))) x) ∧
        (∀ ε (hε : 0 < ε), ∃ N, ∀ n ≥ N,
          (∀ x, |rn n x - r x| ≤ ε) ∧
          LipschitzWith ⟨ε, hε.le⟩ (fun x ↦ rn n x - r x)) ∧
        (∀ ε > 0, ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
          IsOpen U ∧ closure (domainOfDefining r) ⊆ U ∧
          ∃ (rS : EuclideanSpace ℝ (Fin 3) → ℝ)
            (vS : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
            ContDiffOn ℝ (⊤ : ℕ∞) rS U ∧ ContDiffOn ℝ (⊤ : ℕ∞) vS U ∧
            MemDITWeightedSpace κ r k (r - rS) (v - vS) ∧
            ditWeightedNormSq κ r k (r - rS) (v - vS) ≤ ε ^ 2 ∧
            ∃ N, ∀ n ≥ N,
              MemDITWeightedSpace κ (rn n) k (rn n - rS) (vn n - vS) ∧
              ditWeightedNormSq κ (rn n) k (rn n - rS) (vn n - vS) ≤ ε ^ 2) := by rfl

/-! ### 5. Basic Properties of Weighted Sobolev and DIT Norms -/

private lemma weightedSobolevTerm_nonneg {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd : ∀ x, 0 ≤ d x) (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (α : Fin 3 → ℕ) :
    0 ≤ ∫ x in (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))),
      (d x) ^ (2 * σ) * (weakPartial3D (openDomainOfDefining d) α f x) ^ 2 :=
  integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hd x) _) (sq_nonneg _)

/-- Nonnegativity of `weightedSobolevNormSq` for nonnegative weights `d`. -/
theorem weightedSobolevNormSq_nonneg {d : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : ∀ x, 0 ≤ d x)
    (k : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ weightedSobolevNormSq d k σ f :=
  Finset.sum_nonneg fun α _ ↦ weightedSobolevTerm_nonneg hd σ f α

/-- Monotonicity of `weightedSobolevNormSq` with respect to derivative order `k`. -/
theorem weightedSobolevNormSq_mono_order {d : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : ∀ x, 0 ≤ d x)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weightedSobolevNormSq d k₁ σ f ≤ weightedSobolevNormSq d k₂ σ f :=
  Finset.sum_le_sum_of_subset_of_nonneg (multiIndexFinset_subset_of_le hk)
    fun α _ _ ↦ weightedSobolevTerm_nonneg hd σ f α

@[simp]
theorem weightedSobolevNormSq_zero (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ) :
    weightedSobolevNormSq d k σ 0 = 0 := by
  rw [weightedSobolevNormSq_def]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hzero : (fun x ↦ (d x) ^ (2 * σ) * (weakPartial3D (openDomainOfDefining d) α 0 x) ^ 2)
      =ᵐ[volume.restrict (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
    filter_upwards [weakPartial3D_zero_ae (openDomainOfDefining d) α] with x hx
    simp [hx]
  rw [integral_congr_ae hzero]
  simp

@[simp]
theorem weightedSobolevVecNormSq_zero (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) (σ : ℝ) :
    weightedSobolevVecNormSq d k σ 0 = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ weightedSobolevNormSq_zero d k σ

/-- Nonnegativity of `weightedSobolevVecNormSq` for nonnegative weights `d`. -/
theorem weightedSobolevVecNormSq_nonneg {d : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : ∀ x, 0 ≤ d x)
    (k : ℕ) (σ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ weightedSobolevVecNormSq d k σ v :=
  Finset.sum_nonneg fun _ _ ↦ weightedSobolevNormSq_nonneg hd k σ _

/-- Functions agreeing on `openDomainOfDefining d` have equal `weightedSobolevNormSq`. -/
theorem weightedSobolevNormSq_congr_eqOn {d : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ} {σ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (heq : Set.EqOn f₁ f₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))) :
    weightedSobolevNormSq d k σ f₁ = weightedSobolevNormSq d k σ f₂ := by
  refine Finset.sum_congr rfl fun α _ ↦ integral_congr_ae ?_
  filter_upwards [weakPartial3D_congr_eqOn α heq] with x hx
  rw [hx]

/-- Vector fields agreeing on `openDomainOfDefining d` have equal `weightedSobolevVecNormSq`. -/
theorem weightedSobolevVecNormSq_congr_eqOn {d : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ} {σ : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (heq : Set.EqOn v₁ v₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))) :
    weightedSobolevVecNormSq d k σ v₁ = weightedSobolevVecNormSq d k σ v₂ :=
  Finset.sum_congr rfl fun _ _ ↦ weightedSobolevNormSq_congr_eqOn fun _ hx ↦ by simp [heq hx]

/-- The zero function belongs to `H_d^{k,σ}(Ω)` whenever `σ > -1/2`. -/
theorem memWeightedSobolevHks_zero (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) {σ : ℝ}
    (hσ : (-1 / 2 : ℝ) < σ) : MemWeightedSobolevHks d k σ 0 := by
  refine ⟨hσ, fun α _ ↦ ⟨0, HasWeakPartial3D.zero_fun (openDomainOfDefining d) α, ?_⟩⟩
  have h0 : (fun x ↦ (d x) ^ (2 * σ) * ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2) = 0 := by
    ext x; simp
  rw [h0]
  exact integrableOn_zero

/-- The zero vector field belongs to `H_d^{k,σ}(Ω; ℝ³)` whenever `σ > -1/2`. -/
theorem memWeightedSobolevHksVec_zero (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) {σ : ℝ}
    (hσ : (-1 / 2 : ℝ) < σ) : MemWeightedSobolevHksVec d k σ 0 :=
  fun _ ↦ memWeightedSobolevHks_zero d k hσ

/-- Membership in `H_d^{k,σ}(Ω)` depends only on values inside `openDomainOfDefining d`. -/
theorem memWeightedSobolevHks_congr_eqOn {d : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ} {σ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (heq : Set.EqOn f₁ f₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))) :
    MemWeightedSobolevHks d k σ f₁ ↔ MemWeightedSobolevHks d k σ f₂ := by
  have hae : f₁ =ᵐ[volume.restrict (openDomainOfDefining d)] f₂ :=
    ae_restrict_of_forall_mem (openDomainOfDefining d).isOpen.measurableSet heq
  constructor <;> rintro ⟨hσ, hmem⟩ <;> refine ⟨hσ, fun α hα ↦ ?_⟩
  · rcases hmem α hα with ⟨g, hg, hint⟩; exact ⟨g, hg.congr_left hae, hint⟩
  · rcases hmem α hα with ⟨g, hg, hint⟩; exact ⟨g, hg.congr_left hae.symm, hint⟩

/-- Vector-valued membership in `H_d^{k,σ}(Ω; ℝ³)` depends only on values inside
`openDomainOfDefining d`. -/
theorem memWeightedSobolevHksVec_congr_eqOn {d : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ} {σ : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (heq : Set.EqOn v₁ v₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))) :
    MemWeightedSobolevHksVec d k σ v₁ ↔ MemWeightedSobolevHksVec d k σ v₂ :=
  forall_congr' fun _ ↦ memWeightedSobolevHks_congr_eqOn fun _ hx ↦ by simp [heq hx]

/-- Nonnegativity of `ditWeightedNormSq` for nonnegative weights `d`. -/
theorem ditWeightedNormSq_nonneg {d : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : ∀ x, 0 ≤ d x)
    (κ : ℝ) (k : ℕ) (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ditWeightedNormSq κ d k r v :=
  add_nonneg (weightedSobolevNormSq_nonneg hd _ _ r) (weightedSobolevVecNormSq_nonneg hd _ _ v)

@[simp]
theorem ditWeightedNormSq_zero (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ) :
    ditWeightedNormSq κ d k 0 0 = 0 := by simp [ditWeightedNormSq_def]

/-- Congruence of `ditWeightedNormSq` for pairs agreeing on `openDomainOfDefining d`. -/
theorem ditWeightedNormSq_congr_eqOn {κ : ℝ} {d : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ}
    {r₁ r₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hr : Set.EqOn r₁ r₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))))
    (hv : Set.EqOn v₁ v₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))) :
    ditWeightedNormSq κ d k r₁ v₁ = ditWeightedNormSq κ d k r₂ v₂ := by
  rw [ditWeightedNormSq_def, ditWeightedNormSq_def, weightedSobolevNormSq_congr_eqOn hr,
    weightedSobolevVecNormSq_congr_eqOn hv]

/-- The zero state `(0, 0)` belongs to `ℋ_d^{2k}(Ω)` for every `κ > 0` and every `k : ℕ`. -/
theorem memDITWeightedSpace_zero {κ : ℝ} (hκ : 0 < κ) (d : EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : ℕ) : MemDITWeightedSpace κ d k 0 0 := by
  have hσ₁ : (-1 / 2 : ℝ) < (k : ℝ) + (1 - κ) / (2 * κ) := by
    have hfrac : (1 - κ) / (2 * κ) = 1 / (2 * κ) - 1 / 2 := by field_simp
    have hpos : (0 : ℝ) < 1 / (2 * κ) := by positivity
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact ⟨hκ, memWeightedSobolevHks_zero d (2 * k) hσ₁,
    memWeightedSobolevHksVec_zero d (2 * k) (by linarith)⟩

/-- Membership in `ℋ_d^{2k}(Ω)` depends only on values inside `openDomainOfDefining d`. -/
theorem memDITWeightedSpace_congr_eqOn {κ : ℝ} {d : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ}
    {r₁ r₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hr : Set.EqOn r₁ r₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3))))
    (hv : Set.EqOn v₁ v₂ (openDomainOfDefining d : Set (EuclideanSpace ℝ (Fin 3)))) :
    MemDITWeightedSpace κ d k r₁ v₁ ↔ MemDITWeightedSpace κ d k r₂ v₂ := by
  rw [memDITWeightedSpace_def, memDITWeightedSpace_def, memWeightedSobolevHks_congr_eqOn hr,
    memWeightedSobolevHksVec_congr_eqOn hv]

/-- A constant sequence `(r, v)` converges to itself in the DIT topology whenever `0 < κ`, `r`
satisfies a uniform boundary gradient lower bound within `closure (domainOfDefining r)`, and
`(r, v)` admits smooth approximations on an open neighborhood of `closure (domainOfDefining r)`. -/
theorem ditSeqConverges_const {κ : ℝ} {k : ℕ} {r : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hκ : 0 < κ)
    (hgrad : ∃ c > 0, ∀ x ∈ frontier (domainOfDefining r),
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        c ≤ ‖L‖ ∧ HasFDerivWithinAt r L (closure (domainOfDefining r)) x)
    (happrox : ∀ ε > 0, ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ closure (domainOfDefining r) ⊆ U ∧
      ∃ (rS : EuclideanSpace ℝ (Fin 3) → ℝ)
        (vS : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ContDiffOn ℝ (⊤ : ℕ∞) rS U ∧ ContDiffOn ℝ (⊤ : ℕ∞) vS U ∧
        MemDITWeightedSpace κ r k (r - rS) (v - vS) ∧
        ditWeightedNormSq κ r k (r - rS) (v - vS) ≤ ε ^ 2) :
    DITSeqConverges κ k (fun _ ↦ r) (fun _ ↦ v) r v := by
  refine ⟨hκ, ?_, ?_, ?_⟩
  · rcases hgrad with ⟨c, hc, hcr⟩
    exact ⟨c, hc, fun _ x hx ↦ hcr x hx⟩
  · intro ε hε
    refine ⟨0, fun _ _ ↦ ⟨fun _ ↦ by simpa using hε.le, ?_⟩⟩
    have hsub : (fun x ↦ r x - r x) = Function.const _ (0 : ℝ) := by ext x; simp
    rw [hsub]
    exact (LipschitzWith.const (0 : ℝ)).weaken (by exact_mod_cast hε.le)
  · intro ε hε
    rcases happrox ε hε with ⟨U, hU, hcl, rS, vS, hrS, hvS, hmem, hle⟩
    exact ⟨U, hU, hcl, rS, vS, hrS, hvS, hmem, hle, 0, fun _ _ ↦ ⟨hmem, hle⟩⟩

/-- Any pair `(r, v)` agreeing on `openDomainOfDefining r` with a pair `(rS, vS)` that is smooth
on an open neighborhood of `closure (domainOfDefining r)` and satisfying a uniform boundary
gradient lower bound converges to itself as a constant sequence in the DIT topology. -/
theorem ditSeqConverges_const_of_contDiff_eqOn {κ : ℝ} {k : ℕ}
    {r rS : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v vS : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hκ : 0 < κ) (hU : IsOpen U)
    (hcl : closure (domainOfDefining r) ⊆ U)
    (hrS : ContDiffOn ℝ (⊤ : ℕ∞) rS U) (hvS : ContDiffOn ℝ (⊤ : ℕ∞) vS U)
    (heqr : Set.EqOn r rS (openDomainOfDefining r : Set (EuclideanSpace ℝ (Fin 3))))
    (heqv : Set.EqOn v vS (openDomainOfDefining r : Set (EuclideanSpace ℝ (Fin 3))))
    (hgrad : ∃ c > 0, ∀ x ∈ frontier (domainOfDefining r),
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        c ≤ ‖L‖ ∧ HasFDerivWithinAt r L (closure (domainOfDefining r)) x) :
    DITSeqConverges κ k (fun _ ↦ r) (fun _ ↦ v) r v := by
  have hsubr : Set.EqOn (r - rS) 0 (openDomainOfDefining r : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun _ hx ↦ by simp [heqr hx]
  have hsubv : Set.EqOn (v - vS) 0 (openDomainOfDefining r : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun _ hx ↦ by simp [heqv hx]
  refine ditSeqConverges_const hκ hgrad fun ε _ ↦ ⟨U, hU, hcl, rS, vS, hrS, hvS, ?_, ?_⟩
  · exact (memDITWeightedSpace_congr_eqOn hsubr hsubv).mpr (memDITWeightedSpace_zero hκ r k)
  · rw [ditWeightedNormSq_congr_eqOn hsubr hsubv, ditWeightedNormSq_zero]
    exact sq_nonneg ε

/-- Any pair `(r, v)` that is smooth on an open neighborhood of `closure (domainOfDefining r)`
and satisfies a uniform boundary gradient lower bound converges to itself as a constant sequence
in the DIT topology. -/
theorem ditSeqConverges_const_of_contDiff {κ : ℝ} {k : ℕ} {r : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hκ : 0 < κ) (hU : IsOpen U)
    (hcl : closure (domainOfDefining r) ⊆ U)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (hgrad : ∃ c > 0, ∀ x ∈ frontier (domainOfDefining r),
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        c ≤ ‖L‖ ∧ HasFDerivWithinAt r L (closure (domainOfDefining r)) x) :
    DITSeqConverges κ k (fun _ ↦ r) (fun _ ↦ v) r v :=
  ditSeqConverges_const_of_contDiff_eqOn hκ hU hcl hr hv (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    hgrad

/-- Bounded-ball non-vacuity witness for `DITSeqConverges`: for every `0 < κ`, `0 < R`, and
`k : ℕ`, the constant sequence `(ballDefiningFunction R, 0)` converges to itself in the DIT
physical-vacuum topology. -/
theorem ditSeqConverges_const_ballDefiningFunction {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (k : ℕ) :
    DITSeqConverges κ k (fun _ ↦ ballDefiningFunction R) (fun _ ↦ 0)
      (ballDefiningFunction R) 0 := by
  let rS : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ R ^ 2 - ‖x‖ ^ 2
  have hrS : ContDiffOn ℝ (⊤ : ℕ∞) rS Set.univ :=
    (contDiff_const.sub (contDiff_id.norm_sq ℝ)).contDiffOn
  have heqr : Set.EqOn (ballDefiningFunction R) rS
      (openDomainOfDefining (ballDefiningFunction R) : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx
    rw [(isDefiningFunction_ballDefiningFunction hR).openDomainOfDefining_coe,
      domainOfDefining_ballDefiningFunction hR, Metric.mem_ball, dist_zero_right] at hx
    exact max_eq_right (sub_nonneg.mpr (by nlinarith [norm_nonneg x]))
  refine ditSeqConverges_const_of_contDiff_eqOn hκ isOpen_univ (Set.subset_univ _)
    hrS contDiffOn_const heqr (Set.eqOn_refl _ _) ?_
  refine ⟨2 * R, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hnorm, hderiv⟩ := ballDefiningFunction_frontier_hasFDerivWithinAt hR hx
  exact ⟨-(2 • innerSL ℝ x), hnorm, hderiv⟩

end WeightedSobolev

end
