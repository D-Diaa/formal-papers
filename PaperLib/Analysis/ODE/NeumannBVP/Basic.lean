/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Banach Space `C²([a, b], E)` of Twice Continuously Differentiable Curves

This module develops the real normed space and Banach space `ODE.C2Interval a b E` of twice
continuously differentiable `E`-valued functions on a compact interval `[a, b]`, defined as
triples `(u, u', u'') ∈ C([a, b], E)³` satisfying the interval-integral fundamental theorem
identities `u(y) - u(x) = ∫ x..y, u'(t) dt` and `u'(y) - u'(x) = ∫ x..y, u''(t) dt` for all
`x, y ∈ [a, b]`, equipped with the product max norm `max ‖u‖_∞ (max ‖u'‖_∞ ‖u''‖_∞)`.

Because Mathlib's Bochner interval integral defaults to `0` when the codomain `E` is not
complete, `ODE.C2Interval a b E` uses `CoeFun` rather than `FunLike` (for `a = b` or incomplete `E`,
the value map alone does not determine `u'` or `u''`), while `ODE.C2Interval.ext_of_lt` gives
extensionality from pointwise values whenever `a < b` and `CompleteSpace E`.

## Main declarations

* `ODE.C2Interval`: space of `C²` jets `(u, u', u'')` on `Set.Icc a b` with `AddCommGroup`,
  `Module ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`, and `ODE.C2Interval.instCompleteSpace`.
* `ODE.C2Interval.toContinuousMapL`, `ODE.C2Interval.derivL`, `ODE.C2Interval.secondDerivL`,
  `ODE.C2Interval.evalCLM`, `ODE.C2Interval.derivEvalCLM`, `ODE.C2Interval.neumannBCL`,
  `ODE.C2Interval.constL`: bounded linear projection, evaluation, Neumann boundary-trace, and
  constant-inclusion operators with operator norm at most `1`.
* `ODE.C2Interval.mkOfHasDerivWithinAt`, `ODE.C2Interval.mkOfContDiffOn`: constructors from
  within-interval derivatives and `ContDiffOn ℝ 2`.
* `ODE.C2Interval.hasDerivWithinAt`, `ODE.C2Interval.hasDerivWithinAt_deriv`,
  `ODE.C2Interval.hasDerivAt`, `ODE.C2Interval.hasDerivAt_deriv`, `ODE.C2Interval.contDiffOn`:
  one-sided and interior differentiation identities for `Set.projIcc`-extended `C2Interval` maps.
* `ODE.C2Interval.cosineMode`: Fourier cosine modes `x ↦ Real.cos (m * π * (x - a) / (b - a)) • c`
  satisfying homogeneous Neumann boundary conditions and the eigenvalue identity for `u''`.
* `ODE.C2Interval.integral_cos_mul_secondDeriv`, `ODE.C2Interval.integral_secondDeriv_mul`,
  `ODE.C2Interval.integral_dotProduct_secondDeriv`: twice-integrated-by-parts identities against
  cosine modes and diagonal-weighted `Fin n → ℝ` dot products.
* `ODE.C2Interval.witnessCosineMode`, `ODE.C2Interval.witnessLinear`: non-vacuity and
  boundary-condition separation witnesses on `[0, 1]`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Real

noncomputable section

namespace ODE

/-! ### 1. Definition, Normed Space Structure, and Completeness -/

/-- The space `C²([a, b], E)` of triples `(u, u', u'') ∈ C([a, b], E)³` satisfying the two
interval-integral fundamental theorem identities on `Set.Icc a b`, equipped with the product
supremum norm `max ‖u‖_∞ (max ‖u'‖_∞ ‖u''‖_∞)`. -/
@[ext]
structure C2Interval (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying continuous function on `[a, b]`. -/
  toContinuousMap : C(Set.Icc a b, E)
  /-- The continuous first-derivative field on `[a, b]`. -/
  derivMap : C(Set.Icc a b, E)
  /-- The continuous second-derivative field on `[a, b]`. -/
  secondDerivMap : C(Set.Icc a b, E)
  /-- First fundamental-theorem integral relation `u(y) - u(x) = ∫ x..y, u'(t) dt`. -/
  sub_eq_integral_deriv' : ∀ x y : Set.Icc a b,
    toContinuousMap y - toContinuousMap x =
      ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then derivMap ⟨t, ht⟩ else 0
  /-- Second fundamental-theorem integral relation `u'(y) - u'(x) = ∫ x..y, u''(t) dt`. -/
  deriv_sub_eq_integral_secondDeriv' : ∀ x y : Set.Icc a b,
    derivMap y - derivMap x =
      ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then secondDerivMap ⟨t, ht⟩ else 0

namespace C2Interval

section Normed

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C2Interval a b E` element coerces to its underlying function on `Set.Icc a b`. -/
instance instCoeFun : CoeFun (C2Interval a b E) (fun _ ↦ Set.Icc a b → E) :=
  ⟨fun u ↦ u.toContinuousMap⟩

/-- First fundamental-theorem identity `u y - u x = ∫ x..y, u'(t) dt`. -/
theorem sub_eq_integral_deriv (u : C2Interval a b E) (x y : Set.Icc a b) :
    u y - u x =
      ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then u.derivMap ⟨t, ht⟩ else 0 :=
  u.sub_eq_integral_deriv' x y

/-- Second fundamental-theorem identity `u' y - u' x = ∫ x..y, u''(t) dt`. -/
theorem deriv_sub_eq_integral_secondDeriv (u : C2Interval a b E) (x y : Set.Icc a b) :
    u.derivMap y - u.derivMap x =
      ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then u.secondDerivMap ⟨t, ht⟩ else 0 :=
  u.deriv_sub_eq_integral_secondDeriv' x y

/-- Pointwise extensionality for `C2Interval a b E`. -/
theorem ext_apply {u v : C2Interval a b E} (h₀ : ∀ x, u x = v x)
    (h₁ : ∀ x, u.derivMap x = v.derivMap x)
    (h₂ : ∀ x, u.secondDerivMap x = v.secondDerivMap x) : u = v :=
  C2Interval.ext (ContinuousMap.ext h₀) (ContinuousMap.ext h₁) (ContinuousMap.ext h₂)

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_extFn (f : C(Set.Icc a b, E)) (x y : Set.Icc a b) :
    IntervalIntegrable (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0)
      volume (x : ℝ) (y : ℝ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0)
      (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.Icc a b).domRestrict
        (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0) = f := by
      ext t; dsimp only [Set.domRestrict_apply]; exact dite_eq_left t.property
    rw [hEq]; exact f.continuous
  exact (hcont.mono (Set.uIcc_subset_Icc x.property y.property)).intervalIntegrable

private lemma integral_extFn_add (f g : C(Set.Icc a b, E)) (x y : Set.Icc a b) :
    ∫ t in (x : ℝ)..(y : ℝ), (if ht : t ∈ Set.Icc a b then (f + g) ⟨t, ht⟩ else 0) =
      (∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0) +
        ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ else 0 := by
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      (if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0) +
        (if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ else 0))
    (fun t ht ↦ by simp [Set.uIcc_subset_Icc x.property y.property ht])]
  exact intervalIntegral.integral_add
    (intervalIntegrable_extFn f x y) (intervalIntegrable_extFn g x y)

private lemma integral_extFn_sub (f g : C(Set.Icc a b, E)) (x y : Set.Icc a b) :
    ∫ t in (x : ℝ)..(y : ℝ), (if ht : t ∈ Set.Icc a b then (f - g) ⟨t, ht⟩ else 0) =
      (∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0) -
        ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ else 0 := by
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      (if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0) -
        (if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ else 0))
    (fun t ht ↦ by simp [Set.uIcc_subset_Icc x.property y.property ht])]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_extFn f x y) (intervalIntegrable_extFn g x y)

private lemma integral_extFn_neg (f : C(Set.Icc a b, E)) (x y : Set.Icc a b) :
    ∫ t in (x : ℝ)..(y : ℝ), (if ht : t ∈ Set.Icc a b then (-f) ⟨t, ht⟩ else 0) =
      -(∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0) := by
  rw [intervalIntegral.integral_congr
    (g := fun t : ℝ ↦ -(if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0))
    (fun t ht ↦ by simp [Set.uIcc_subset_Icc x.property y.property ht])]
  exact intervalIntegral.integral_neg

private lemma integral_extFn_smul (c : ℝ) (f : C(Set.Icc a b, E)) (x y : Set.Icc a b) :
    ∫ t in (x : ℝ)..(y : ℝ), (if ht : t ∈ Set.Icc a b then (c • f) ⟨t, ht⟩ else 0) =
      c • ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0 := by
  rw [intervalIntegral.integral_congr
    (g := fun t : ℝ ↦ c • (if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0))
    (fun t ht ↦ by simp [Set.uIcc_subset_Icc x.property y.property ht])]
  exact intervalIntegral.integral_smul c _

private lemma smul_sub_eq_integral_of_rel {f₀ f₁ : C(Set.Icc a b, E)}
    (hrel : ∀ x y : Set.Icc a b,
      f₀ y - f₀ x = ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f₁ ⟨t, ht⟩ else 0)
    (c : ℝ) (x y : Set.Icc a b) :
    (c • f₀) y - (c • f₀) x =
      ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then (c • f₁) ⟨t, ht⟩ else 0 := by
  rw [integral_extFn_smul, ← hrel x y]; simp only [ContinuousMap.smul_apply, smul_sub]

/-- Zero element of `C2Interval a b E`. -/
instance instZero : Zero (C2Interval a b E) where
  zero :=
    { toContinuousMap := 0, derivMap := 0, secondDerivMap := 0
      sub_eq_integral_deriv' := fun _ _ ↦ by simp
      deriv_sub_eq_integral_secondDeriv' := fun _ _ ↦ by simp }

/-- Addition of `C2Interval a b E` elements. -/
instance instAdd : Add (C2Interval a b E) where
  add u v :=
    { toContinuousMap := u.toContinuousMap + v.toContinuousMap
      derivMap := u.derivMap + v.derivMap, secondDerivMap := u.secondDerivMap + v.secondDerivMap
      sub_eq_integral_deriv' := fun x y ↦ by
        rw [integral_extFn_add, ← u.sub_eq_integral_deriv' x y, ← v.sub_eq_integral_deriv' x y]
        simp only [ContinuousMap.add_apply]; abel
      deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
        rw [integral_extFn_add, ← u.deriv_sub_eq_integral_secondDeriv' x y,
          ← v.deriv_sub_eq_integral_secondDeriv' x y]; simp only [ContinuousMap.add_apply]; abel }

/-- Negation of `C2Interval a b E` elements. -/
instance instNeg : Neg (C2Interval a b E) where
  neg u :=
    { toContinuousMap := -u.toContinuousMap
      derivMap := -u.derivMap, secondDerivMap := -u.secondDerivMap
      sub_eq_integral_deriv' := fun x y ↦ by
        rw [integral_extFn_neg, ← u.sub_eq_integral_deriv' x y]; simp; abel
      deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
        rw [integral_extFn_neg, ← u.deriv_sub_eq_integral_secondDeriv' x y]; simp; abel }

/-- Subtraction of `C2Interval a b E` elements. -/
instance instSub : Sub (C2Interval a b E) where
  sub u v :=
    { toContinuousMap := u.toContinuousMap - v.toContinuousMap
      derivMap := u.derivMap - v.derivMap, secondDerivMap := u.secondDerivMap - v.secondDerivMap
      sub_eq_integral_deriv' := fun x y ↦ by
        rw [integral_extFn_sub, ← u.sub_eq_integral_deriv' x y, ← v.sub_eq_integral_deriv' x y]
        simp only [ContinuousMap.sub_apply]; abel
      deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
        rw [integral_extFn_sub, ← u.deriv_sub_eq_integral_secondDeriv' x y,
          ← v.deriv_sub_eq_integral_secondDeriv' x y]; simp only [ContinuousMap.sub_apply]; abel }

/-- Natural scalar multiplication on `C2Interval a b E`. -/
instance instNSMul : SMul ℕ (C2Interval a b E) where
  smul n u :=
    { toContinuousMap := n • u.toContinuousMap
      derivMap := n • u.derivMap, secondDerivMap := n • u.secondDerivMap
      sub_eq_integral_deriv' := fun x y ↦ by
        simpa only [ContinuousMap.coe_smul, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ] using
          smul_sub_eq_integral_of_rel u.sub_eq_integral_deriv' (n : ℝ) x y
      deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
        simpa only [ContinuousMap.coe_smul, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ] using
          smul_sub_eq_integral_of_rel u.deriv_sub_eq_integral_secondDeriv' (n : ℝ) x y }

/-- Integer scalar multiplication on `C2Interval a b E`. -/
instance instZSMul : SMul ℤ (C2Interval a b E) where
  smul n u :=
    { toContinuousMap := n • u.toContinuousMap
      derivMap := n • u.derivMap, secondDerivMap := n • u.secondDerivMap
      sub_eq_integral_deriv' := fun x y ↦ by
        simpa only [ContinuousMap.coe_smul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ] using
          smul_sub_eq_integral_of_rel u.sub_eq_integral_deriv' (n : ℝ) x y
      deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
        simpa only [ContinuousMap.coe_smul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ] using
          smul_sub_eq_integral_of_rel u.deriv_sub_eq_integral_secondDeriv' (n : ℝ) x y }

/-- Real scalar multiplication on `C2Interval a b E`. -/
instance instSMul : SMul ℝ (C2Interval a b E) where
  smul c u :=
    { toContinuousMap := c • u.toContinuousMap
      derivMap := c • u.derivMap, secondDerivMap := c • u.secondDerivMap
      sub_eq_integral_deriv' := fun x y ↦ by
        exact smul_sub_eq_integral_of_rel u.sub_eq_integral_deriv' c x y
      deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
        exact smul_sub_eq_integral_of_rel u.deriv_sub_eq_integral_secondDeriv' c x y }

@[simp, grind =] theorem toContinuousMap_zero : (0 : C2Interval a b E).toContinuousMap = 0 := rfl

@[simp, grind =] theorem derivMap_zero : (0 : C2Interval a b E).derivMap = 0 := rfl

@[simp, grind =] theorem secondDerivMap_zero : (0 : C2Interval a b E).secondDerivMap = 0 := rfl

@[simp, grind =] theorem toContinuousMap_add (u v : C2Interval a b E) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := rfl

@[simp, grind =] theorem derivMap_add (u v : C2Interval a b E) :
    (u + v).derivMap = u.derivMap + v.derivMap := rfl

@[simp, grind =] theorem secondDerivMap_add (u v : C2Interval a b E) :
    (u + v).secondDerivMap = u.secondDerivMap + v.secondDerivMap := rfl

@[simp, grind =] theorem toContinuousMap_neg (u : C2Interval a b E) :
    (-u).toContinuousMap = -u.toContinuousMap := rfl

@[simp, grind =] theorem derivMap_neg (u : C2Interval a b E) :
    (-u).derivMap = -u.derivMap := rfl

@[simp, grind =] theorem secondDerivMap_neg (u : C2Interval a b E) :
    (-u).secondDerivMap = -u.secondDerivMap := rfl

@[simp, grind =] theorem toContinuousMap_sub (u v : C2Interval a b E) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := rfl

@[simp, grind =] theorem derivMap_sub (u v : C2Interval a b E) :
    (u - v).derivMap = u.derivMap - v.derivMap := rfl

@[simp, grind =] theorem secondDerivMap_sub (u v : C2Interval a b E) :
    (u - v).secondDerivMap = u.secondDerivMap - v.secondDerivMap := rfl

@[simp, grind =] theorem toContinuousMap_smul (c : ℝ) (u : C2Interval a b E) :
    (c • u).toContinuousMap = c • u.toContinuousMap := rfl

@[simp, grind =] theorem derivMap_smul (c : ℝ) (u : C2Interval a b E) :
    (c • u).derivMap = c • u.derivMap := rfl

@[simp, grind =] theorem secondDerivMap_smul (c : ℝ) (u : C2Interval a b E) :
    (c • u).secondDerivMap = c • u.secondDerivMap := rfl

@[simp, grind =] theorem zero_apply (x : Set.Icc a b) : (0 : C2Interval a b E) x = 0 := rfl

@[simp, grind =] theorem add_apply (u v : C2Interval a b E) (x : Set.Icc a b) :
    (u + v) x = u x + v x := rfl

@[simp, grind =] theorem neg_apply (u : C2Interval a b E) (x : Set.Icc a b) : (-u) x = -u x := rfl

@[simp, grind =] theorem sub_apply (u v : C2Interval a b E) (x : Set.Icc a b) :
    (u - v) x = u x - v x := rfl

@[simp, grind =] theorem smul_apply (c : ℝ) (u : C2Interval a b E) (x : Set.Icc a b) :
    (c • u) x = c • u x := rfl

/-- Embeds `C2Interval a b E` into the ambient product `C([a, b], E)³`. -/
def toTriple (u : C2Interval a b E) :
    C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E) :=
  (u.toContinuousMap, u.derivMap, u.secondDerivMap)

/-- Defining formula for `ODE.C2Interval.toTriple`. -/
theorem toTriple_def (u : C2Interval a b E) :
    u.toTriple = (u.toContinuousMap, u.derivMap, u.secondDerivMap) := rfl

/-- Injectivity of `ODE.C2Interval.toTriple`. -/
theorem toTriple_injective :
    Function.Injective (toTriple : C2Interval a b E →
      C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E)) := fun _ _ h ↦
  C2Interval.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
    (congrArg (Prod.snd ∘ Prod.snd) h)

/-- Additive commutative group structure on `C2Interval a b E`. -/
instance instAddCommGroup : AddCommGroup (C2Interval a b E) :=
  toTriple_injective.addCommGroup toTriple rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The forgetful additive homomorphism `ODE.C2Interval.toTriple` into `C([a, b], E)³`. -/
def toTripleAddHom :
    C2Interval a b E →+ C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E) where
  toFun := toTriple; map_zero' := rfl; map_add' _ _ := rfl

/-- Real module structure on `C2Interval a b E`. -/
instance instModule : Module ℝ (C2Interval a b E) :=
  toTriple_injective.module ℝ toTripleAddHom fun _ _ ↦ rfl

/-- Normed additive commutative group structure on `C2Interval a b E`,
induced from `C([a, b], E)³`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (C2Interval a b E) :=
  fast_instance% NormedAddCommGroup.induced (C2Interval a b E)
    (C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E))
    toTripleAddHom toTriple_injective

/-- Real normed space structure on `C2Interval a b E`. -/
instance instNormedSpace : NormedSpace ℝ (C2Interval a b E) where
  norm_smul_le c u := norm_smul_le c (toTriple u)

/-- Exact formula for the `C²` norm on `C2Interval a b E`. -/
theorem norm_def (u : C2Interval a b E) :
    ‖u‖ = max ‖u.toContinuousMap‖ (max ‖u.derivMap‖ ‖u.secondDerivMap‖) := rfl

/-- The supremum norm of `u` is bounded by `‖u‖`. -/
theorem norm_toContinuousMap_le (u : C2Interval a b E) :
    ‖u.toContinuousMap‖ ≤ ‖u‖ := le_max_left _ _

/-- The supremum norm of `u'` is bounded by `‖u‖`. -/
theorem norm_derivMap_le (u : C2Interval a b E) : ‖u.derivMap‖ ≤ ‖u‖ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The supremum norm of `u''` is bounded by `‖u‖`. -/
theorem norm_secondDerivMap_le (u : C2Interval a b E) : ‖u.secondDerivMap‖ ≤ ‖u‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Pointwise evaluation of `u` is bounded by `‖u‖`. -/
theorem norm_apply_le (u : C2Interval a b E) (x : Set.Icc a b) : ‖u x‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm u.toContinuousMap x).trans u.norm_toContinuousMap_le

/-- Pointwise evaluation of `u'` is bounded by `‖u‖`. -/
theorem norm_derivMap_apply_le (u : C2Interval a b E) (x : Set.Icc a b) : ‖u.derivMap x‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm u.derivMap x).trans u.norm_derivMap_le

/-- Pointwise evaluation of `u''` is bounded by `‖u‖`. -/
theorem norm_secondDerivMap_apply_le (u : C2Interval a b E) (x : Set.Icc a b) :
    ‖u.secondDerivMap x‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm u.secondDerivMap x).trans u.norm_secondDerivMap_le

/-- Characterization of norm bounds on `C2Interval a b E`. -/
theorem norm_le_iff {u : C2Interval a b E} {C : ℝ} :
    ‖u‖ ≤ C ↔ ‖u.toContinuousMap‖ ≤ C ∧ ‖u.derivMap‖ ≤ C ∧ ‖u.secondDerivMap‖ ≤ C := by
  simp only [norm_def, max_le_iff]

/-- The map `ODE.C2Interval.toTriple` is an isometry. -/
theorem isometry_toTriple :
    Isometry (toTriple : C2Interval a b E →
      C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private def intervalIntegralCLM (x y : Set.Icc a b) : C(Set.Icc a b, E) →L[ℝ] E :=
  let L : C(Set.Icc a b, E) →ₗ[ℝ] E :=
    { toFun := fun f ↦ ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0
      map_add' := fun f g ↦ integral_extFn_add f g x y
      map_smul' := fun c f ↦ integral_extFn_smul c f x y }
  LinearMap.mkContinuous L |(y : ℝ) - (x : ℝ)| fun f ↦ by
    rw [mul_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have hmem : t ∈ Set.Icc a b :=
      Set.uIcc_subset_Icc x.property y.property (Set.uIoc_subset_uIcc ht)
    change ‖if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0‖ ≤ ‖f‖
    rw [dite_eq_left hmem]
    exact ContinuousMap.norm_coe_le_norm f ⟨t, hmem⟩

private lemma isClosed_range_toTriple :
    IsClosed (Set.range (toTriple : C2Interval a b E →
      C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E))) := by
  let S₁ : Set (C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E)) :=
    ⋂ (x : Set.Icc a b) (y : Set.Icc a b), {J | J.1 y - J.1 x = intervalIntegralCLM x y J.2.1}
  let S₂ : Set (C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E)) :=
    ⋂ (x : Set.Icc a b) (y : Set.Icc a b), {J | J.2.1 y - J.2.1 x = intervalIntegralCLM x y J.2.2}
  have hr : Set.range (toTriple : C2Interval a b E →
      C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E)) = S₁ ∩ S₂ := by
    ext J; simp only [S₁, S₂, Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨u.sub_eq_integral_deriv', u.deriv_sub_eq_integral_secondDeriv'⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨⟨J.1, J.2.1, J.2.2, h₁, h₂⟩, rfl⟩⟩
  rw [hr]
  refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq ?_ ?_)
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq ?_ ?_)
  · exact ((ContinuousMap.evalCLM ℝ y).continuous.comp continuous_fst).sub
      ((ContinuousMap.evalCLM ℝ x).continuous.comp continuous_fst)
  · exact (intervalIntegralCLM x y).continuous.comp (continuous_fst.comp continuous_snd)
  · exact ((ContinuousMap.evalCLM ℝ y).continuous.comp (continuous_fst.comp continuous_snd)).sub
      ((ContinuousMap.evalCLM ℝ x).continuous.comp (continuous_fst.comp continuous_snd))
  · exact (intervalIntegralCLM x y).continuous.comp (continuous_snd.comp continuous_snd)

/-- Completeness of `C2Interval a b E` when `E` is a real Banach space. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (C2Interval a b E) := by
  have hC : CompleteSpace C(Set.Icc a b, E) :=
    (completeSpace_congr
      (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact (Set.Icc a b) E)).mpr
      inferInstance
  have hProd : CompleteSpace (C(Set.Icc a b, E) × C(Set.Icc a b, E) × C(Set.Icc a b, E)) :=
    inferInstance
  exact (completeSpace_iff_isComplete_range isometry_toTriple.isUniformInducing).2
    isClosed_range_toTriple.isComplete

/-! ### 2. Continuous Linear Maps and Constructors -/

/-- The forgetful projection `u ↦ u` from `C2Interval a b E` to `C([a, b], E)`. -/
def toContinuousMapL : C2Interval a b E →L[ℝ] C(Set.Icc a b, E) :=
  let L : C2Interval a b E →ₗ[ℝ] C(Set.Icc a b, E) :=
    { toFun := toContinuousMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous L 1 fun u ↦ by rw [one_mul]; exact u.norm_toContinuousMap_le

/-- Defining formula for `ODE.C2Interval.toContinuousMapL`. -/
theorem toContinuousMapL_def :
    (toContinuousMapL : C2Interval a b E → C(Set.Icc a b, E)) = toContinuousMap := rfl

@[simp, grind =] theorem toContinuousMapL_apply (u : C2Interval a b E) :
    toContinuousMapL u = u.toContinuousMap := rfl

/-- The operator norm of `ODE.C2Interval.toContinuousMapL` is at most `1`. -/
theorem norm_toContinuousMapL_le :
    ‖(toContinuousMapL : C2Interval a b E →L[ℝ] C(Set.Icc a b, E))‖ ≤ 1 := by
  rw [toContinuousMapL]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The first-derivative projection `u ↦ u'` from `C2Interval a b E` to `C([a, b], E)`. -/
def derivL : C2Interval a b E →L[ℝ] C(Set.Icc a b, E) :=
  let L : C2Interval a b E →ₗ[ℝ] C(Set.Icc a b, E) :=
    { toFun := derivMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous L 1 fun u ↦ by rw [one_mul]; exact u.norm_derivMap_le

/-- Defining formula for `ODE.C2Interval.derivL`. -/
theorem derivL_def : (derivL : C2Interval a b E → C(Set.Icc a b, E)) = derivMap := rfl

@[simp, grind =] theorem derivL_apply (u : C2Interval a b E) : derivL u = u.derivMap := rfl

/-- The operator norm of `ODE.C2Interval.derivL` is at most `1`. -/
theorem norm_derivL_le : ‖(derivL : C2Interval a b E →L[ℝ] C(Set.Icc a b, E))‖ ≤ 1 := by
  rw [derivL]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The second-derivative projection `u ↦ u''` from `C2Interval a b E` to `C([a, b], E)`. -/
def secondDerivL : C2Interval a b E →L[ℝ] C(Set.Icc a b, E) :=
  let L : C2Interval a b E →ₗ[ℝ] C(Set.Icc a b, E) :=
    { toFun := secondDerivMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous L 1 fun u ↦ by rw [one_mul]; exact u.norm_secondDerivMap_le

/-- Defining formula for `ODE.C2Interval.secondDerivL`. -/
theorem secondDerivL_def :
    (secondDerivL : C2Interval a b E → C(Set.Icc a b, E)) = secondDerivMap := rfl

@[simp, grind =] theorem secondDerivL_apply (u : C2Interval a b E) :
    secondDerivL u = u.secondDerivMap := rfl

/-- The operator norm of `ODE.C2Interval.secondDerivL` is at most `1`. -/
theorem norm_secondDerivL_le :
    ‖(secondDerivL : C2Interval a b E →L[ℝ] C(Set.Icc a b, E))‖ ≤ 1 := by
  rw [secondDerivL]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise evaluation `u ↦ u x` at `x ∈ [a, b]` as a continuous linear map. -/
def evalCLM (x : Set.Icc a b) : C2Interval a b E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ x).comp toContinuousMapL

/-- Defining formula for `ODE.C2Interval.evalCLM`. -/
theorem evalCLM_def (x : Set.Icc a b) :
    evalCLM (E := E) x = (ContinuousMap.evalCLM ℝ x).comp toContinuousMapL := rfl

@[simp, grind =] theorem evalCLM_apply (x : Set.Icc a b) (u : C2Interval a b E) :
    evalCLM x u = u x := rfl

/-- The operator norm of `ODE.C2Interval.evalCLM x` is at most `1`. -/
theorem norm_evalCLM_le (x : Set.Icc a b) : ‖evalCLM (E := E) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, evalCLM_apply]; exact u.norm_apply_le x

/-- Pointwise evaluation of the first derivative `u ↦ u'(x)` at `x ∈ [a, b]` as a bounded
linear map. -/
def derivEvalCLM (x : Set.Icc a b) : C2Interval a b E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ x).comp derivL

/-- Defining formula for `ODE.C2Interval.derivEvalCLM`. -/
theorem derivEvalCLM_def (x : Set.Icc a b) :
    derivEvalCLM (E := E) x = (ContinuousMap.evalCLM ℝ x).comp derivL := rfl

@[simp, grind =] theorem derivEvalCLM_apply (x : Set.Icc a b) (u : C2Interval a b E) :
    derivEvalCLM x u = u.derivMap x := rfl

/-- The operator norm of `ODE.C2Interval.derivEvalCLM x` is at most `1`. -/
theorem norm_derivEvalCLM_le (x : Set.Icc a b) : ‖derivEvalCLM (E := E) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, derivEvalCLM_apply]; exact u.norm_derivMap_apply_le x

/-- The Neumann boundary trace operator `u ↦ (u'(a), u'(b))` on `C2Interval a b E` for `a ≤ b`. -/
def neumannBCL (hab : a ≤ b) : C2Interval a b E →L[ℝ] E × E :=
  (derivEvalCLM ⟨a, Set.left_mem_Icc.mpr hab⟩).prod
    (derivEvalCLM ⟨b, Set.right_mem_Icc.mpr hab⟩)

/-- Defining formula for `ODE.C2Interval.neumannBCL`. -/
theorem neumannBCL_def (hab : a ≤ b) :
    neumannBCL (E := E) hab =
      (derivEvalCLM ⟨a, Set.left_mem_Icc.mpr hab⟩).prod
        (derivEvalCLM ⟨b, Set.right_mem_Icc.mpr hab⟩) := rfl

@[simp, grind =] theorem neumannBCL_apply (hab : a ≤ b) (u : C2Interval a b E) :
    neumannBCL hab u =
      (u.derivMap ⟨a, Set.left_mem_Icc.mpr hab⟩, u.derivMap ⟨b, Set.right_mem_Icc.mpr hab⟩) := rfl

/-- The operator norm of `ODE.C2Interval.neumannBCL` is at most `1`. -/
theorem norm_neumannBCL_le (hab : a ≤ b) : ‖neumannBCL (E := E) hab‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, neumannBCL_apply, Prod.norm_def]
    exact max_le (u.norm_derivMap_apply_le _) (u.norm_derivMap_apply_le _)

/-- Continuous linear inclusion of constant curves into `C2Interval a b E`. -/
def constL : E →L[ℝ] C2Interval a b E :=
  LinearMap.mkContinuous
    ({ toFun := fun c ↦
        { toContinuousMap := ContinuousMap.const (Set.Icc a b) c
          derivMap := 0, secondDerivMap := 0
          sub_eq_integral_deriv' := fun _ _ ↦ by simp
          deriv_sub_eq_integral_secondDeriv' := fun _ _ ↦ by simp }
       map_add' := fun _ _ ↦ by ext x <;> simp
       map_smul' := fun _ _ ↦ by ext x <;> simp } : E →ₗ[ℝ] C2Interval a b E) 1 fun c ↦ by
    rw [one_mul, norm_le_iff]
    refine ⟨(ContinuousMap.norm_le _ (norm_nonneg c)).2 fun _ ↦ le_rfl, ?_, ?_⟩ <;>
    · change ‖(0 : C(Set.Icc a b, E))‖ ≤ ‖c‖; simp [norm_nonneg]

/-- Defining formula for `ODE.C2Interval.constL`. -/
theorem constL_def (c : E) : (constL (a := a) (b := b) c : Set.Icc a b → E) = fun _ ↦ c := rfl

@[simp, grind =] theorem constL_apply (c : E) (x : Set.Icc a b) :
    constL (a := a) (b := b) c x = c := rfl

@[simp, grind =] theorem toContinuousMap_constL (c : E) :
    (constL (a := a) (b := b) c).toContinuousMap = ContinuousMap.const (Set.Icc a b) c := rfl

@[simp, grind =] theorem derivMap_constL (c : E) : (constL (a := a) (b := b) c).derivMap = 0 := rfl

@[simp, grind =] theorem secondDerivMap_constL (c : E) :
    (constL (a := a) (b := b) c).secondDerivMap = 0 := rfl

/-- The operator norm of `ODE.C2Interval.constL` is at most `1`. -/
theorem norm_constL_le : ‖(constL (a := a) (b := b) : E →L[ℝ] C2Interval a b E)‖ ≤ 1 := by
  rw [constL]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- When `a ≤ b` and `E` is nontrivial, `C2Interval a b E` is nontrivial. -/
theorem nontrivial_of_le (hab : a ≤ b) [Nontrivial E] : Nontrivial (C2Interval a b E) := by
  obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne E
  refine ⟨constL c₁, constL c₂, fun h ↦ hne ?_⟩
  have hx := congrArg (fun u : C2Interval a b E ↦ u ⟨a, Set.left_mem_Icc.mpr hab⟩) h
  simpa only [constL_apply] using hx

private lemma integral_eq_sub_of_hasDerivWithinAt [CompleteSpace E] {f f' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) (x y : Set.Icc a b) :
    f y - f x = ∫ t in (x : ℝ)..(y : ℝ), if _ : t ∈ Set.Icc a b then f' t else 0 := by
  have hsub : Set.uIcc (x : ℝ) (y : ℝ) ⊆ Set.Icc a b :=
    Set.uIcc_subset_Icc x.property y.property
  rw [intervalIntegral.integral_congr (g := f') (fun t ht ↦ by simp [hsub ht])]
  have hright : ∀ t ∈ Set.Ioo (min (x : ℝ) (y : ℝ)) (max (x : ℝ) (y : ℝ)),
      HasDerivWithinAt f (f' t) (Set.Ioi t) t := fun t ht ↦ by
    have hmem : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt (le_min x.property.1 y.property.1) ht.1,
        lt_of_lt_of_le ht.2 (max_le x.property.2 y.property.2)⟩
    exact ((hf t (Set.Ioo_subset_Icc_self hmem)).hasDerivAt
      (Icc_mem_nhds hmem.1 hmem.2)).hasDerivWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht ↦ (hf t (hsub ht)).continuousWithinAt.mono hsub) hright
    (hf'_cont.mono hsub).intervalIntegrable).symm

/-- Construct a `C2Interval a b E` element from functions `f, f', f'' : ℝ → E` satisfying
`HasDerivWithinAt` relations on `Set.Icc a b` and continuity of `f''` on `Set.Icc a b`. -/
def mkOfHasDerivWithinAt [CompleteSpace E] {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f' (f'' t) (Set.Icc a b) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc a b)) : C2Interval a b E where
  toContinuousMap := ⟨fun t ↦ f t, continuousOn_iff_continuous_domRestrict.mp fun t ht ↦
    (hf t ht).continuousWithinAt⟩
  derivMap := ⟨fun t ↦ f' t, continuousOn_iff_continuous_domRestrict.mp fun t ht ↦
    (hf' t ht).continuousWithinAt⟩
  secondDerivMap := ⟨fun t ↦ f'' t, continuousOn_iff_continuous_domRestrict.mp hf''_cont⟩
  sub_eq_integral_deriv' := fun x y ↦ by
    convert integral_eq_sub_of_hasDerivWithinAt hf (fun t ht ↦ (hf' t ht).continuousWithinAt) x y
  deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
    convert integral_eq_sub_of_hasDerivWithinAt hf' hf''_cont x y

@[simp, grind =] theorem mkOfHasDerivWithinAt_apply [CompleteSpace E] {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f' (f'' t) (Set.Icc a b) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc a b)) (x : Set.Icc a b) :
    mkOfHasDerivWithinAt hf hf' hf''_cont x = f x := rfl

@[simp, grind =] theorem derivMap_mkOfHasDerivWithinAt_apply [CompleteSpace E] {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f' (f'' t) (Set.Icc a b) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc a b)) (x : Set.Icc a b) :
    (mkOfHasDerivWithinAt hf hf' hf''_cont).derivMap x = f' x := rfl

@[simp, grind =] theorem secondDerivMap_mkOfHasDerivWithinAt_apply [CompleteSpace E]
    {f f' f'' : ℝ → E} (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f' (f'' t) (Set.Icc a b) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc a b)) (x : Set.Icc a b) :
    (mkOfHasDerivWithinAt hf hf' hf''_cont).secondDerivMap x = f'' x := rfl

/-- Construct a `C2Interval a b E` element from a `C²` function on `Set.Icc a b` when `a < b`. -/
def mkOfContDiffOn [CompleteSpace E] (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) : C2Interval a b E :=
  mkOfHasDerivWithinAt
    (f := f) (f' := derivWithin f (Set.Icc a b)) (f'' := iteratedDerivWithin 2 f (Set.Icc a b))
    (fun t ht ↦ (hf.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      have hw := (ContDiffOn.differentiableOn_iteratedDerivWithin hf (m := 1) (by norm_num)
        (uniqueDiffOn_Icc hab) t ht).hasDerivWithinAt
      rw [iteratedDerivWithin_one] at hw; rwa [iteratedDerivWithin_succ, iteratedDerivWithin_one])
    (ContDiffOn.continuousOn_iteratedDerivWithin hf (m := 2) (by norm_num) (uniqueDiffOn_Icc hab))

@[simp, grind =] theorem mkOfContDiffOn_apply [CompleteSpace E] (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (x : Set.Icc a b) :
    mkOfContDiffOn hab hf x = f x := rfl

@[simp, grind =] theorem derivMap_mkOfContDiffOn_apply [CompleteSpace E] (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (x : Set.Icc a b) :
    (mkOfContDiffOn hab hf).derivMap x = derivWithin f (Set.Icc a b) x := rfl

@[simp, grind =] theorem secondDerivMap_mkOfContDiffOn_apply [CompleteSpace E] (hab : a < b)
    {f : ℝ → E} (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (x : Set.Icc a b) :
    (mkOfContDiffOn hab hf).secondDerivMap x = iteratedDerivWithin 2 f (Set.Icc a b) x := rfl

end Normed

/-! ### 3. Differentiation and `C²` Regularity -/

section Differentiation

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasDerivWithinAt_of_integral (hab : a < b) (f₀ f₁ : C(Set.Icc a b, E))
    (hrel : ∀ x y : Set.Icc a b,
      f₀ y - f₀ x = ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then f₁ ⟨t, ht⟩ else 0)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s : ℝ ↦ f₀ (Set.projIcc a b hab.le s)) (f₁ ⟨x, hx⟩) (Set.Icc a b) x := by
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  let g : ℝ → E := fun t ↦ f₁ (Set.projIcc a b hab.le t)
  have hF : HasDerivAt (fun s : ℝ ↦ f₀ a₀ + ∫ t in a..s, g t) (g x) x :=
    ((f₁.continuous.comp continuous_projIcc).integral_hasStrictDerivAt a x).hasDerivAt.const_add
      (f₀ a₀)
  have heq : Set.EqOn (fun s : ℝ ↦ f₀ a₀ + ∫ t in a..s, g t)
      (fun s : ℝ ↦ f₀ (Set.projIcc a b hab.le s)) (Set.Icc a b) := fun s hs ↦ by
    dsimp only
    have hcongr : EqOn g (fun t ↦ if ht : t ∈ Set.Icc a b then f₁ ⟨t, ht⟩ else 0)
        (Set.uIcc a s) := fun t ht ↦ by
      have hmem : t ∈ Set.Icc a b := Set.uIcc_subset_Icc a₀.property hs ht
      simp [g, Set.projIcc_of_mem hab.le hmem, hmem]
    rw [Set.projIcc_of_mem hab.le hs,
      intervalIntegral.integral_congr hcongr, ← hrel a₀ ⟨s, hs⟩, add_sub_cancel]
  have hx_mem : g x = f₁ ⟨x, hx⟩ := by simp [g, Set.projIcc_of_mem hab.le hx]
  rw [← hx_mem]; exact hF.hasDerivWithinAt.congr heq.symm (heq.symm hx)

/-- Every `u : C2Interval a b E` is differentiable within `[a, b]` with derivative `u.derivMap`
when `a < b` and `CompleteSpace E`. -/
theorem hasDerivWithinAt (hab : a < b) (u : C2Interval a b E) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc a b hab.le s))
      (u.derivMap ⟨x, hx⟩) (Set.Icc a b) x :=
  hasDerivWithinAt_of_integral hab u.toContinuousMap u.derivMap u.sub_eq_integral_deriv' hx

/-- The first-derivative field `u.derivMap` is differentiable within `[a, b]` with derivative
`u.secondDerivMap` when `a < b` and `CompleteSpace E`. -/
theorem hasDerivWithinAt_deriv (hab : a < b) (u : C2Interval a b E) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s : ℝ ↦ u.derivMap (Set.projIcc a b hab.le s))
      (u.secondDerivMap ⟨x, hx⟩) (Set.Icc a b) x :=
  hasDerivWithinAt_of_integral hab u.derivMap u.secondDerivMap
    u.deriv_sub_eq_integral_secondDeriv' hx

/-- At every interior point `x ∈ (a, b)`, `u` has two-sided derivative `u.derivMap x`. -/
theorem hasDerivAt (hab : a < b) (u : C2Interval a b E) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun s : ℝ ↦ u (Set.projIcc a b hab.le s))
      (u.derivMap ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (u.hasDerivWithinAt hab (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- At every interior point `x ∈ (a, b)`, `u.derivMap` has two-sided derivative
`u.secondDerivMap x`. -/
theorem hasDerivAt_deriv (hab : a < b) (u : C2Interval a b E) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun s : ℝ ↦ u.derivMap (Set.projIcc a b hab.le s))
      (u.secondDerivMap ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (u.hasDerivWithinAt_deriv hab (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- For `a < b` and `CompleteSpace E`, `derivWithin` of the `projIcc`-extension of `u` on
`Set.Icc a b` equals `u.derivMap`. -/
theorem derivWithin_eq_derivMap (hab : a < b) (u : C2Interval a b E) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    derivWithin (fun s : ℝ ↦ u (Set.projIcc a b hab.le s)) (Set.Icc a b) x =
      u.derivMap ⟨x, hx⟩ :=
  (u.hasDerivWithinAt hab hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- For `a < b` and `CompleteSpace E`, the second `derivWithin` of the `projIcc`-extension of `u` on
`Set.Icc a b` equals `u.secondDerivMap`. -/
theorem secondDerivWithin_eq_secondDerivMap (hab : a < b) (u : C2Interval a b E) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin 2 (fun s : ℝ ↦ u (Set.projIcc a b hab.le s)) (Set.Icc a b) x =
      u.secondDerivMap ⟨x, hx⟩ := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hcongr : Set.EqOn (derivWithin (fun s : ℝ ↦ u (Set.projIcc a b hab.le s)) (Set.Icc a b))
      (fun s : ℝ ↦ u.derivMap (Set.projIcc a b hab.le s)) (Set.Icc a b) := fun s hs ↦ by
    simp only [u.derivWithin_eq_derivMap hab hs, Set.projIcc_of_mem hab.le hs]
  exact ((u.hasDerivWithinAt_deriv hab hx).congr hcongr (hcongr hx)).derivWithin
    (uniqueDiffOn_Icc hab x hx)

/-- Every `u : C2Interval a b E` is `ContDiffOn ℝ 2` on `Set.Icc a b` when `a < b` and
`CompleteSpace E`. -/
theorem contDiffOn (hab : a < b) (u : C2Interval a b E) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ u (Set.projIcc a b hab.le s)) (Set.Icc a b) := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hab)).2
  have hcongr : Set.EqOn (derivWithin (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) (Set.Icc a b))
      (fun t : ℝ ↦ u.derivMap (Set.projIcc a b hab.le t)) (Set.Icc a b) := fun t ht ↦ by
    simp [u.derivWithin_eq_derivMap hab ht, Set.projIcc_of_mem hab.le ht]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · interval_cases m
    · rw [iteratedDerivWithin_zero]
      exact (u.toContinuousMap.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn
    · rw [iteratedDerivWithin_one]
      refine (u.derivMap.continuous.comp
        (continuous_projIcc (h := hab.le))).continuousOn.congr fun s hs ↦ ?_
      simp [u.derivWithin_eq_derivMap hab hs, Set.projIcc_of_mem hab.le hs]
    · refine (u.secondDerivMap.continuous.comp
        (continuous_projIcc (h := hab.le))).continuousOn.congr fun s hs ↦ ?_
      simp [u.secondDerivWithin_eq_secondDerivMap hab hs, Set.projIcc_of_mem hab.le hs]
  · interval_cases m
    · rw [iteratedDerivWithin_zero]
      exact fun s hs ↦ (u.hasDerivWithinAt hab hs).differentiableWithinAt
    · rw [iteratedDerivWithin_one]
      exact fun s hs ↦
        ((u.hasDerivWithinAt_deriv hab hs).congr hcongr (hcongr hs)).differentiableWithinAt

/-- When `a < b` and `CompleteSpace E`, elements of `C2Interval a b E` are uniquely determined by
their underlying function values on `Set.Icc a b`. -/
theorem ext_of_lt (hab : a < b) {u v : C2Interval a b E} (h : ∀ x, u x = v x) : u = v := by
  have hfun : (fun s : ℝ ↦ u (Set.projIcc a b hab.le s)) =
      fun s : ℝ ↦ v (Set.projIcc a b hab.le s) := funext fun s ↦ h _
  refine ext_apply h (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [← u.derivWithin_eq_derivMap hab x.property, ← v.derivWithin_eq_derivMap hab x.property,
      hfun]
  · rw [← u.secondDerivWithin_eq_secondDerivMap hab x.property,
      ← v.secondDerivWithin_eq_secondDerivMap hab x.property, hfun]

/-- When `a < b` and `CompleteSpace E`, coercion to `Set.Icc a b → E` is injective. -/
theorem coe_injective_of_lt (hab : a < b) :
    Function.Injective (fun (u : C2Interval a b E) (x : Set.Icc a b) ↦ u x) :=
  fun _ _ h ↦ ext_of_lt hab (congrFun h)

end Differentiation

/-! ### 4. Cosine Modes and Integration by Parts -/

section ModesAndIBP

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_linear_phase (a b : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (m : ℝ) * π * (t - a) / (b - a)) ((m : ℝ) * π / (b - a)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) * π / (b - a)) * (t - a))
      ((m : ℝ) * π / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul ((m : ℝ) * π / (b - a))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)

private lemma hasDerivAt_cos_phase (a b : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos ((m : ℝ) * π * (t - a) / (b - a)))
      (-(((m : ℝ) * π / (b - a)) * Real.sin ((m : ℝ) * π * (x - a) / (b - a)))) x := by
  simpa [Function.comp_def, mul_comm, mul_assoc] using
    (Real.hasDerivAt_cos ((m : ℝ) * π * (x - a) / (b - a))).comp x
      (hasDerivAt_linear_phase a b m x)

private lemma hasDerivAt_sin_phase (a b : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -(((m : ℝ) * π / (b - a)) * Real.sin ((m : ℝ) * π * (t - a) / (b - a))))
      (-(((m : ℝ) * π / (b - a)) ^ 2 * Real.cos ((m : ℝ) * π * (x - a) / (b - a)))) x := by
  have hs := (((Real.hasDerivAt_sin ((m : ℝ) * π * (x - a) / (b - a))).comp x
    (hasDerivAt_linear_phase a b m x)).const_mul ((m : ℝ) * π / (b - a))).neg
  convert hs using 1
  · funext t; simp only [Pi.neg_apply, Function.comp_def]
  · ring

/-- The `m`-th Neumann Fourier cosine mode `x ↦ cos(m π (x - a) / (b - a)) • c` as an element of
`C2Interval a b E`. -/
def cosineMode (a b : ℝ) (_hab : a < b) (m : ℕ) (c : E) : C2Interval a b E :=
  mkOfHasDerivWithinAt
    (f := fun x : ℝ ↦ Real.cos ((m : ℝ) * π * (x - a) / (b - a)) • c)
    (f' := fun x : ℝ ↦
      (-(((m : ℝ) * π / (b - a)) * Real.sin ((m : ℝ) * π * (x - a) / (b - a)))) • c)
    (f'' := fun x : ℝ ↦
      (-(((m : ℝ) * π / (b - a)) ^ 2 * Real.cos ((m : ℝ) * π * (x - a) / (b - a)))) • c)
    (fun t _ ↦ by exact ((hasDerivAt_cos_phase a b m t).smul_const c).hasDerivWithinAt)
    (fun t _ ↦ by exact ((hasDerivAt_sin_phase a b m t).smul_const c).hasDerivWithinAt)
    (Continuous.continuousOn (by fun_prop))

/-- Defining formula for `ODE.C2Interval.cosineMode`. -/
theorem cosineMode_def (hab : a < b) (m : ℕ) (c : E) (x : Set.Icc a b) :
    cosineMode a b hab m c x = Real.cos ((m : ℝ) * π * ((x : ℝ) - a) / (b - a)) • c := rfl

@[simp, grind =] theorem cosineMode_apply (hab : a < b) (m : ℕ) (c : E) (x : Set.Icc a b) :
    cosineMode a b hab m c x = Real.cos ((m : ℝ) * π * ((x : ℝ) - a) / (b - a)) • c := rfl

@[simp, grind =] theorem derivMap_cosineMode_apply (hab : a < b) (m : ℕ) (c : E)
    (x : Set.Icc a b) : (cosineMode a b hab m c).derivMap x =
      (-(((m : ℝ) * π / (b - a)) * Real.sin ((m : ℝ) * π * ((x : ℝ) - a) / (b - a)))) • c := rfl

@[simp, grind =] theorem secondDerivMap_cosineMode_apply (hab : a < b) (m : ℕ) (c : E)
    (x : Set.Icc a b) : (cosineMode a b hab m c).secondDerivMap x =
      (-(((m : ℝ) * π / (b - a)) ^ 2 * Real.cos ((m : ℝ) * π * ((x : ℝ) - a) / (b - a)))) • c :=
  rfl

/-- Second-derivative eigenvalue identity `ϕ'' = -(m π / (b - a))² ϕ` for cosine modes. -/
theorem secondDerivMap_cosineMode (hab : a < b) (m : ℕ) (c : E) :
    (cosineMode a b hab m c).secondDerivMap =
      (-(((m : ℝ) * π / (b - a)) ^ 2)) • (cosineMode a b hab m c).toContinuousMap := by
  ext x; simp [smul_smul]

/-- Left homogeneous Neumann boundary condition `ϕ'(a) = 0` for `cosineMode`. -/
theorem derivMap_cosineMode_left (hab : a < b) (m : ℕ) (c : E) :
    (cosineMode a b hab m c).derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0 := by simp

/-- Right homogeneous Neumann boundary condition `ϕ'(b) = 0` for `cosineMode`. -/
theorem derivMap_cosineMode_right (hab : a < b) (m : ℕ) (c : E) :
    (cosineMode a b hab m c).derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0 := by
  simp [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne'), Real.sin_nat_mul_pi]

/-- Vanishing of the Neumann boundary trace on `cosineMode`. -/
theorem neumannBCL_cosineMode (hab : a < b) (m : ℕ) (c : E) :
    neumannBCL hab.le (cosineMode a b hab m c) = (0, 0) := by
  rw [neumannBCL_apply, derivMap_cosineMode_left, derivMap_cosineMode_right]

@[simp] theorem cosineMode_zero (hab : a < b) (m : ℕ) : cosineMode a b hab m (0 : E) = 0 := by
  ext x <;> simp

theorem cosineMode_add (hab : a < b) (m : ℕ) (c₁ c₂ : E) :
    cosineMode a b hab m (c₁ + c₂) = cosineMode a b hab m c₁ + cosineMode a b hab m c₂ := by
  ext x <;> simp [smul_add]

theorem cosineMode_smul (hab : a < b) (m : ℕ) (r : ℝ) (c : E) :
    cosineMode a b hab m (r • c) = r • cosineMode a b hab m c := by
  ext x <;> simp [smul_comm _ r c]

private lemma hasDerivWithinAt_uIcc (hab : a < b) (u : C2Interval a b E) :
    ∀ x ∈ [[a, b]], HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc a b hab.le s))
      (u.derivMap (Set.projIcc a b hab.le x)) [[a, b]] x := fun x hx ↦ by
  rw [Set.uIcc_of_le hab.le] at hx ⊢
  simpa only [Set.projIcc_of_mem hab.le hx] using u.hasDerivWithinAt hab hx

private lemma hasDerivWithinAt_deriv_uIcc (hab : a < b) (u : C2Interval a b E) :
    ∀ x ∈ [[a, b]], HasDerivWithinAt (fun s : ℝ ↦ u.derivMap (Set.projIcc a b hab.le s))
      (u.secondDerivMap (Set.projIcc a b hab.le x)) [[a, b]] x := fun x hx ↦ by
  rw [Set.uIcc_of_le hab.le] at hx ⊢
  simpa only [Set.projIcc_of_mem hab.le hx] using u.hasDerivWithinAt_deriv hab hx

/-- Integrating `cos (m π (x - a) / (b - a)) • u''(x)` twice by parts over `[a, b]`. -/
theorem integral_cos_mul_secondDeriv (hab : a < b) (u : C2Interval a b E) (m : ℕ) :
    ∫ x in a..b, Real.cos ((m : ℝ) * π * (x - a) / (b - a)) •
        u.secondDerivMap (Set.projIcc a b hab.le x) =
      (-1 : ℝ) ^ m • u.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ -
        u.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ -
        (((m : ℝ) * π / (b - a)) ^ 2) •
          ∫ x in a..b, Real.cos ((m : ℝ) * π * (x - a) / (b - a)) •
            u (Set.projIcc a b hab.le x) := by
  let φ : ℝ → ℝ := fun x ↦ Real.cos ((m : ℝ) * π * (x - a) / (b - a))
  let φ' : ℝ → ℝ :=
    fun x ↦ -(((m : ℝ) * π / (b - a)) * Real.sin ((m : ℝ) * π * (x - a) / (b - a)))
  let φ'' : ℝ → ℝ :=
    fun x ↦ -(((m : ℝ) * π / (b - a)) ^ 2 * Real.cos ((m : ℝ) * π * (x - a) / (b - a)))
  have hibp1 := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (fun x _ ↦ (hasDerivAt_cos_phase a b m x).hasDerivWithinAt) (hasDerivWithinAt_deriv_uIcc hab u)
    (Continuous.intervalIntegrable (by fun_prop) a b)
    ((u.secondDerivMap.continuous.comp continuous_projIcc).intervalIntegrable a b)
  have hibp2 := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (fun x _ ↦ (hasDerivAt_sin_phase a b m x).hasDerivWithinAt) (hasDerivWithinAt_uIcc hab u)
    (Continuous.intervalIntegrable (by fun_prop) a b)
    ((u.derivMap.continuous.comp continuous_projIcc).intervalIntegrable a b)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hφb : φ b = (-1 : ℝ) ^ m := by simp [φ, mul_div_cancel_right₀ _ hba, Real.cos_nat_mul_pi]
  have hφa : φ a = 1 := by simp [φ]
  have hφ'b : φ' b = 0 := by simp [φ', mul_div_cancel_right₀ _ hba, Real.sin_nat_mul_pi]
  have hφ'a : φ' a = 0 := by simp [φ']
  have hInt2 : ∫ x in a..b, φ'' x • u (Set.projIcc a b hab.le x) =
      -(((m : ℝ) * π / (b - a)) ^ 2) • ∫ x in a..b, φ x • u (Set.projIcc a b hab.le x) := by
    rw [intervalIntegral.integral_congr
      (g := fun x ↦ (-(((m : ℝ) * π / (b - a)) ^ 2)) • (φ x • u (Set.projIcc a b hab.le x)))
      (fun x _ ↦ by dsimp only [φ'', φ]; rw [smul_smul, neg_mul]),
      intervalIntegral.integral_smul]
  change ∫ x in a..b, φ x • u.secondDerivMap (Set.projIcc a b hab.le x) = _
  change ∫ x in a..b, φ x • u.secondDerivMap (Set.projIcc a b hab.le x) =
      φ b • u.derivMap (Set.projIcc a b hab.le b) -
        φ a • u.derivMap (Set.projIcc a b hab.le a) -
        ∫ x in a..b, φ' x • u.derivMap (Set.projIcc a b hab.le x) at hibp1
  change ∫ x in a..b, φ' x • u.derivMap (Set.projIcc a b hab.le x) =
      φ' b • u (Set.projIcc a b hab.le b) - φ' a • u (Set.projIcc a b hab.le a) -
        ∫ x in a..b, φ'' x • u (Set.projIcc a b hab.le x) at hibp2
  rw [hibp1, hibp2, hφb, hφa, hφ'b, hφ'a, Set.projIcc_left, Set.projIcc_right, hInt2]
  simp [φ]

/-- Two-fold integration by parts for scalar `C2Interval a b ℝ` functions. -/
theorem integral_secondDeriv_mul (hab : a < b) (w v : C2Interval a b ℝ) :
    ∫ x in a..b, w.secondDerivMap (Set.projIcc a b hab.le x) * v (Set.projIcc a b hab.le x) =
      (w.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ * v ⟨b, Set.right_mem_Icc.mpr hab.le⟩ -
        w.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ * v ⟨a, Set.left_mem_Icc.mpr hab.le⟩) -
      (w ⟨b, Set.right_mem_Icc.mpr hab.le⟩ * v.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ -
        w ⟨a, Set.left_mem_Icc.mpr hab.le⟩ * v.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩) +
      ∫ x in a..b, w (Set.projIcc a b hab.le x) * v.secondDerivMap (Set.projIcc a b hab.le x) := by
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (hasDerivWithinAt_uIcc hab v) (hasDerivWithinAt_deriv_uIcc hab w)
    ((v.derivMap.continuous.comp continuous_projIcc).intervalIntegrable a b)
    ((w.secondDerivMap.continuous.comp continuous_projIcc).intervalIntegrable a b)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (hasDerivWithinAt_uIcc hab w) (hasDerivWithinAt_deriv_uIcc hab v)
    ((w.derivMap.continuous.comp continuous_projIcc).intervalIntegrable a b)
    ((v.secondDerivMap.continuous.comp continuous_projIcc).intervalIntegrable a b)
  rw [intervalIntegral.integral_congr (fun _ _ ↦ mul_comm _ _), hibp1,
    intervalIntegral.integral_congr (fun _ _ ↦ mul_comm _ _), hibp2]
  simp only [Set.projIcc_left, Set.projIcc_right]; ring

private lemma projCoord_integral_eq {n : ℕ} (i : Fin n) (f g : C(Set.Icc a b, Fin n → ℝ))
    (hrel : ∀ x y : Set.Icc a b,
      f y - f x = ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ else 0)
    (x y : Set.Icc a b) :
    f y i - f x i = ∫ t in (x : ℝ)..(y : ℝ), if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ i else 0 := by
  have h := congrFun (hrel x y) i
  have hint := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
    |>.intervalIntegral_comp_comm (intervalIntegrable_extFn g x y)
  simp only [ContinuousLinearMap.proj_apply] at hint
  rw [← hint, intervalIntegral.integral_congr
    (g := fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then g ⟨t, ht⟩ i else 0)
    (fun t _ ↦ by by_cases ht : t ∈ Set.Icc a b <;> simp [ht])] at h
  exact h

private def projCoordL {n : ℕ} (i : Fin n) : C2Interval a b (Fin n → ℝ) →L[ℝ] C2Interval a b ℝ :=
  let L : C2Interval a b (Fin n → ℝ) →ₗ[ℝ] C2Interval a b ℝ :=
    { toFun := fun u ↦
        { toContinuousMap := ⟨fun x ↦ u x i, (continuous_apply i).comp u.toContinuousMap.continuous⟩
          derivMap := ⟨fun x ↦ u.derivMap x i, (continuous_apply i).comp u.derivMap.continuous⟩
          secondDerivMap :=
            ⟨fun x ↦ u.secondDerivMap x i, (continuous_apply i).comp u.secondDerivMap.continuous⟩
          sub_eq_integral_deriv' := fun x y ↦ by
            exact projCoord_integral_eq i u.toContinuousMap u.derivMap u.sub_eq_integral_deriv' x y
          deriv_sub_eq_integral_secondDeriv' := fun x y ↦ by
            exact projCoord_integral_eq i u.derivMap u.secondDerivMap
              u.deriv_sub_eq_integral_secondDeriv' x y }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous L 1 fun u ↦ by
    rw [one_mul, norm_le_iff]
    refine ⟨(ContinuousMap.norm_le _ (norm_nonneg u)).2 fun x ↦
        (norm_le_pi_norm (u x) i).trans (u.norm_apply_le x),
      (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun x ↦
        (norm_le_pi_norm (u.derivMap x) i).trans (u.norm_derivMap_apply_le x),
      (ContinuousMap.norm_le _ (norm_nonneg u)).2 fun x ↦
        (norm_le_pi_norm (u.secondDerivMap x) i).trans (u.norm_secondDerivMap_apply_le x)⟩

/-- Symmetry of the diagonal second-order differential operator under homogeneous Neumann boundary
conditions with respect to the `ℝ^n` dot product integrated over `[a, b]`. -/
theorem integral_dotProduct_secondDeriv {n : ℕ} (hab : a < b)
    (D : Fin n → ℝ) (w v : C2Interval a b (Fin n → ℝ))
    (hwa : w.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0)
    (hwb : w.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0)
    (hva : v.derivMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0)
    (hvb : v.derivMap ⟨b, Set.right_mem_Icc.mpr hab.le⟩ = 0) :
    ∫ x in a..b,
        dotProduct (fun i ↦ D i * w.secondDerivMap (Set.projIcc a b hab.le x) i)
          (v (Set.projIcc a b hab.le x)) =
      ∫ x in a..b,
        dotProduct (w (Set.projIcc a b hab.le x))
          (fun i ↦ D i * v.secondDerivMap (Set.projIcc a b hab.le x) i) := by
  have hint_w : ∀ i : Fin n, IntervalIntegrable
      (fun x : ℝ ↦
        D i * w.secondDerivMap (Set.projIcc a b hab.le x) i * v (Set.projIcc a b hab.le x) i)
      volume a b := fun i ↦ Continuous.intervalIntegrable (by fun_prop) a b
  have hint_v : ∀ i : Fin n, IntervalIntegrable
      (fun x : ℝ ↦
        w (Set.projIcc a b hab.le x) i * (D i * v.secondDerivMap (Set.projIcc a b hab.le x) i))
      volume a b := fun i ↦ Continuous.intervalIntegrable (by fun_prop) a b
  simp only [dotProduct]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hint_w i),
    intervalIntegral.integral_finsetSum (fun i _ ↦ hint_v i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_secondDeriv_mul hab (projCoordL i w) (projCoordL i v)
  have hp_w : ∀ x, projCoordL i w x = w x i := fun _ ↦ rfl
  have hp_v : ∀ x, projCoordL i v x = v x i := fun _ ↦ rfl
  have hp_dw : ∀ x, (projCoordL i w).derivMap x = w.derivMap x i := fun _ ↦ rfl
  have hp_dv : ∀ x, (projCoordL i v).derivMap x = v.derivMap x i := fun _ ↦ rfl
  have hp_ddw : ∀ x, (projCoordL i w).secondDerivMap x = w.secondDerivMap x i := fun _ ↦ rfl
  have hp_ddv : ∀ x, (projCoordL i v).secondDerivMap x = v.secondDerivMap x i := fun _ ↦ rfl
  simp only [hp_w, hp_v, hp_dw, hp_dv, hp_ddw, hp_ddv, hwa, hwb, hva, hvb, Pi.zero_apply,
    zero_mul, mul_zero, sub_self, zero_add] at hibp
  have hscaled := congrArg (D i * ·) hibp
  simp only [← intervalIntegral.integral_const_mul] at hscaled
  rw [intervalIntegral.integral_congr fun x _ ↦ mul_assoc (D i) _ _, hscaled]
  exact intervalIntegral.integral_congr fun x _ ↦ mul_left_comm (D i) _ _

end ModesAndIBP

/-! ### 5. Non-Vacuity and Boundary-Condition Separation Witnesses -/

section Witnesses

/-- Fundamental cosine mode `x ↦ cos(π x)` on `[0, 1]`, witnessing nonzero elements of
`C2Interval 0 1 ℝ` in the kernel of `neumannBCL`. -/
def witnessCosineMode : C2Interval 0 1 ℝ := cosineMode 0 1 zero_lt_one 1 (1 : ℝ)

/-- Defining formula for `ODE.C2Interval.witnessCosineMode`. -/
theorem witnessCosineMode_def : witnessCosineMode = cosineMode 0 1 zero_lt_one 1 (1 : ℝ) := rfl

/-- `ODE.C2Interval.witnessCosineMode` is nonzero in `C2Interval 0 1 ℝ`. -/
theorem witnessCosineMode_ne_zero : witnessCosineMode ≠ 0 := by
  intro h
  have hval := congrArg (fun u : C2Interval 0 1 ℝ ↦ u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) h
  rw [witnessCosineMode_def, cosineMode_apply, zero_apply] at hval; simp at hval

/-- `ODE.C2Interval.witnessCosineMode` satisfies homogeneous Neumann boundary conditions. -/
theorem neumannBCL_witnessCosineMode : neumannBCL zero_le_one witnessCosineMode = (0, 0) :=
  neumannBCL_cosineMode zero_lt_one 1 (1 : ℝ)

/-- Linear function `x ↦ x` on `[0, 1]`, witnessing non-vanishing Neumann boundary trace. -/
def witnessLinear : C2Interval 0 1 ℝ :=
  mkOfHasDerivWithinAt (f := id) (f' := fun _ ↦ (1 : ℝ)) (f'' := fun _ ↦ (0 : ℝ))
    (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) continuousOn_const

/-- Defining formula for `ODE.C2Interval.witnessLinear`. -/
theorem witnessLinear_def (x : Set.Icc (0 : ℝ) 1) : witnessLinear x = (x : ℝ) := rfl

@[simp, grind =] theorem witnessLinear_apply (x : Set.Icc (0 : ℝ) 1) :
    witnessLinear x = (x : ℝ) := rfl

@[simp, grind =] theorem derivMap_witnessLinear_apply (x : Set.Icc (0 : ℝ) 1) :
    witnessLinear.derivMap x = 1 := rfl

@[simp, grind =] theorem secondDerivMap_witnessLinear_apply (x : Set.Icc (0 : ℝ) 1) :
    witnessLinear.secondDerivMap x = 0 := rfl

/-- `ODE.C2Interval.witnessLinear` has nonzero Neumann boundary trace `(1, 1)`. -/
theorem neumannBCL_witnessLinear : neumannBCL zero_le_one witnessLinear = (1, 1) := by simp

/-- `ODE.C2Interval.witnessLinear` does not satisfy homogeneous Neumann boundary conditions. -/
theorem neumannBCL_witnessLinear_ne_zero : neumannBCL zero_le_one witnessLinear ≠ 0 := by simp

/-- `ODE.C2Interval.witnessLinear` is nonzero in `C2Interval 0 1 ℝ`. -/
theorem witnessLinear_ne_zero : witnessLinear ≠ 0 := by
  intro h
  have hval := congrArg (fun u : C2Interval 0 1 ℝ ↦ u ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) h
  rw [witnessLinear_apply, zero_apply] at hval; norm_num at hval

end Witnesses

end C2Interval

end ODE
