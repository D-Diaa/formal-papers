/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Parabolic Weak Maximum Principle and Semilinear Comparison

This module develops the classical maximum principle, a priori supremum estimates, and semilinear
comparison theory for second-order linear and semilinear parabolic operators in non-divergence form
on a space-time cylinder `Ω × (0, T]` with parabolic boundary
`Γ_T = (closure Ω × {0}) ∪ (frontier Ω × [0, T])`.

All theorems are proved under standard Lean axioms directly from `Mathlib` and `TauCeti` on
finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`.

## Main definitions

* `PDE.MaxPrinciple.parabolicCylinder`, `openParabolicCylinder`, `closedParabolicCylinder`,
  `parabolicBoundary`: space-time cylinders and the parabolic boundary.
* `PDE.MaxPrinciple.NondivParabolicOp`: uniformly parabolic second-order non-divergence operator
  `∂_t u - (∑ i j, aᵢⱼ ∂ᵢ∂ⱼ u + ⟨b, ∇ u⟩ + c u)` with bounded drift and reaction coefficient `c`
  bounded above by `cBound ≥ 0` (arbitrary sign allowed).
* `PDE.MaxPrinciple.IsLocallyOneSidedLipschitzOn`: local one-sided Lipschitz condition in the
  dependent variable for semilinear reaction terms `f(x, t, u)`.

## Main results

* `PDE.MaxPrinciple.parabolic_exp_shift_deriv_le_of_isLocalMax` and
  `PDE.MaxPrinciple.parabolic_exp_shift_deriv_neg_of_isLocalMax`: pointwise time-derivative
  obstruction for the exponential shift `v(x, t) = exp(-M t) u(x, t) - ε t` at a spatial maximum.
* `PDE.MaxPrinciple.parabolic_weak_max_principle_pointwise`, `parabolic_weak_max_principle`,
  `parabolic_weak_max_principle_sSup`, `parabolic_weak_max_principle_of_c_nonpos`,
  `parabolic_weak_max_principle_of_c_eq_zero`, `parabolic_weak_min_principle`: weak maximum and
  minimum principles for subsolutions and supersolutions.
* `PDE.MaxPrinciple.parabolic_apriori_sup_bound`, `parabolic_continuous_dependence`,
  `parabolic_comparison_principle`, `parabolic_ibvp_uniqueness`: linear a priori `L^∞` estimate,
  continuous dependence on initial-boundary data and forcing, linear comparison, and uniqueness.
* `PDE.MaxPrinciple.parabolic_nonlinear_comparison`, `parabolic_nonlinear_uniqueness`,
  `parabolic_invariant_region`, `parabolic_invariant_region_of_c_eq_zero`: semilinear comparison,
  uniqueness, and invariant-interval principles, instantiated for Fisher--KPP, Allen--Cahn, and
  an explicit polynomial caloric function.
-/

public section

namespace PDE.MaxPrinciple

open Set Filter Topology Matrix
open scoped RealInnerProductSpace

section Cylinder

variable {ι : Type*}

/-- The parabolic cylinder `Ω × (0, T]`. -/
def parabolicCylinder (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) : Set (EuclideanSpace ℝ ι × ℝ) :=
  Ω ×ˢ Ioc 0 T

/-- The open parabolic cylinder `Ω × (0, T)`. -/
def openParabolicCylinder (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) : Set (EuclideanSpace ℝ ι × ℝ) :=
  Ω ×ˢ Ioo 0 T

/-- The closed parabolic cylinder `closure Ω × [0, T]`. -/
def closedParabolicCylinder (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    Set (EuclideanSpace ℝ ι × ℝ) :=
  closure Ω ×ˢ Icc 0 T

/-- The parabolic boundary `(closure Ω × {0}) ∪ (frontier Ω × [0, T])`. -/
def parabolicBoundary (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) : Set (EuclideanSpace ℝ ι × ℝ) :=
  (closure Ω ×ˢ {0}) ∪ (frontier Ω ×ˢ Icc 0 T)

/-- Definitional unfolding of `parabolicCylinder`. -/
theorem parabolicCylinder_def (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    parabolicCylinder Ω T = Ω ×ˢ Ioc 0 T := by rfl

/-- Definitional unfolding of `openParabolicCylinder`. -/
theorem openParabolicCylinder_def (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    openParabolicCylinder Ω T = Ω ×ˢ Ioo 0 T := by rfl

/-- Definitional unfolding of `closedParabolicCylinder`. -/
theorem closedParabolicCylinder_def (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    closedParabolicCylinder Ω T = closure Ω ×ˢ Icc 0 T := by rfl

/-- Definitional unfolding of `parabolicBoundary`. -/
theorem parabolicBoundary_def (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    parabolicBoundary Ω T = (closure Ω ×ˢ {0}) ∪ (frontier Ω ×ˢ Icc 0 T) := by rfl

/-- Membership characterization for `parabolicCylinder`. -/
@[simp]
theorem mem_parabolicCylinder {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    {p : EuclideanSpace ℝ ι × ℝ} :
    p ∈ parabolicCylinder Ω T ↔ p.1 ∈ Ω ∧ p.2 ∈ Ioc 0 T := by rfl

/-- Membership characterization for `openParabolicCylinder`. -/
@[simp]
theorem mem_openParabolicCylinder {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    {p : EuclideanSpace ℝ ι × ℝ} :
    p ∈ openParabolicCylinder Ω T ↔ p.1 ∈ Ω ∧ p.2 ∈ Ioo 0 T := by rfl

/-- Membership characterization for `closedParabolicCylinder`. -/
@[simp]
theorem mem_closedParabolicCylinder {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    {p : EuclideanSpace ℝ ι × ℝ} :
    p ∈ closedParabolicCylinder Ω T ↔ p.1 ∈ closure Ω ∧ p.2 ∈ Icc 0 T := by rfl

/-- Membership characterization for `parabolicBoundary`. -/
@[simp]
theorem mem_parabolicBoundary {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    {p : EuclideanSpace ℝ ι × ℝ} :
    p ∈ parabolicBoundary Ω T ↔
      (p.1 ∈ closure Ω ∧ p.2 = 0) ∨ (p.1 ∈ frontier Ω ∧ p.2 ∈ Icc 0 T) := by
  simp [parabolicBoundary_def]

/-- The open parabolic cylinder is contained in the half-open parabolic cylinder. -/
theorem openParabolicCylinder_subset_parabolicCylinder (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    openParabolicCylinder Ω T ⊆ parabolicCylinder Ω T :=
  prod_mono Subset.rfl Ioo_subset_Ioc_self

/-- The parabolic cylinder is contained in the closed parabolic cylinder. -/
theorem parabolicCylinder_subset_closedParabolicCylinder (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    parabolicCylinder Ω T ⊆ closedParabolicCylinder Ω T :=
  prod_mono subset_closure Ioc_subset_Icc_self

/-- The open parabolic cylinder is contained in the closed parabolic cylinder. -/
theorem openParabolicCylinder_subset_closedParabolicCylinder (Ω : Set (EuclideanSpace ℝ ι))
    (T : ℝ) :
    openParabolicCylinder Ω T ⊆ closedParabolicCylinder Ω T :=
  (openParabolicCylinder_subset_parabolicCylinder Ω T).trans
    (parabolicCylinder_subset_closedParabolicCylinder Ω T)

/-- For `0 ≤ T`, the parabolic boundary is contained in the closed parabolic cylinder. -/
theorem parabolicBoundary_subset_closedParabolicCylinder {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hT : 0 ≤ T) :
    parabolicBoundary Ω T ⊆ closedParabolicCylinder Ω T := by
  intro p hp
  rcases mem_parabolicBoundary.mp hp with ⟨hx, ht⟩ | ⟨hx, ht⟩
  · exact ⟨hx, by simpa [ht] using hT⟩
  · exact ⟨hx.1, ht⟩

/-- For an open spatial domain `Ω` and `0 ≤ T`, the closed parabolic cylinder is the union of the
parabolic cylinder and the parabolic boundary. -/
theorem closedParabolicCylinder_eq_union {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ : IsOpen Ω) (hT : 0 ≤ T) :
    closedParabolicCylinder Ω T = parabolicCylinder Ω T ∪ parabolicBoundary Ω T := by
  apply Subset.antisymm
  · rintro ⟨x, t⟩ ⟨hx, ht0, htT⟩
    by_cases ht : t = 0
    · exact Or.inr (mem_parabolicBoundary.mpr (Or.inl ⟨hx, ht⟩))
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl ⟨hxΩ, ht_pos, htT⟩
      · exact Or.inr (mem_parabolicBoundary.mpr
          (Or.inr ⟨⟨hx, by rwa [hΩ.interior_eq]⟩, ht0, htT⟩))
  · exact union_subset (parabolicCylinder_subset_closedParabolicCylinder Ω T)
      (parabolicBoundary_subset_closedParabolicCylinder hT)

/-- The closed parabolic cylinder is closed in space-time. -/
theorem isClosed_closedParabolicCylinder (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    IsClosed (closedParabolicCylinder Ω T) :=
  isClosed_closure.prod isClosed_Icc

/-- The parabolic boundary is closed in space-time. -/
theorem isClosed_parabolicBoundary (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) :
    IsClosed (parabolicBoundary Ω T) :=
  (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)

/-- For a bounded spatial domain `Ω`, the closed parabolic cylinder is compact. -/
theorem isCompact_closedParabolicCylinder [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) :
    IsCompact (closedParabolicCylinder Ω T) := by
  have := Fintype.ofFinite ι
  exact hΩ.isCompact_closure.prod isCompact_Icc

/-- For a bounded spatial domain `Ω`, the parabolic boundary is compact. -/
theorem isCompact_parabolicBoundary [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) :
    IsCompact (parabolicBoundary Ω T) := by
  have := Fintype.ofFinite ι
  exact (hΩ.isCompact_closure.prod isCompact_singleton).union
    ((isCompact_closedParabolicCylinder hΩ).of_isClosed_subset
      (isClosed_frontier.prod isClosed_Icc) (prod_mono frontier_subset_closure Subset.rfl))

/-- For a nonempty spatial domain `Ω`, the parabolic boundary is nonempty. -/
theorem parabolicBoundary_nonempty {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ : Ω.Nonempty) :
    (parabolicBoundary Ω T).Nonempty := by
  rcases hΩ with ⟨x, hx⟩
  exact ⟨(x, 0), mem_parabolicBoundary.mpr (Or.inl ⟨subset_closure hx, rfl⟩)⟩

/-- For a nonempty spatial domain `Ω` and `0 ≤ T`, the closed parabolic cylinder is nonempty. -/
theorem closedParabolicCylinder_nonempty {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ : Ω.Nonempty) (hT : 0 ≤ T) :
    (closedParabolicCylinder Ω T).Nonempty :=
  (parabolicBoundary_nonempty hΩ).mono (parabolicBoundary_subset_closedParabolicCylinder hT)

end Cylinder

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A uniformly parabolic linear second-order operator in non-divergence form on `Ω × (0, T)`,
acting on `u(x, t)` as
`∂_t u(x, t) - (∑ i j, a(x, t)_{i, j} ∂_i ∂_j u(x, t) + ⟨b(x, t), ∇ u(x, t)⟩ + c(x, t) u(x, t))`.
The zero-order coefficient `c` may take either sign and is only required to be bounded above by
`cBound ≥ 0`. -/
structure NondivParabolicOp (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) where
  /-- Diffusion matrix field `a(x, t)`. -/
  a : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ
  /-- Drift vector field `b(x, t)`. -/
  b : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι
  /-- Zero-order reaction coefficient `c(x, t)`. -/
  c : EuclideanSpace ℝ ι → ℝ → ℝ
  /-- Lower uniform ellipticity constant `λ > 0`. -/
  lam : ℝ
  /-- Upper uniform ellipticity constant `Λ ≥ λ`. -/
  Lam : ℝ
  /-- Uniform bound `B ≥ 0` on the drift norm `‖b(x, t)‖`. -/
  B : ℝ
  /-- Nonnegative upper bound `cBound ≥ 0` on the reaction coefficient `c(x, t)`. -/
  cBound : ℝ
  /-- Symmetry of the diffusion matrix on `Ω × (0, T)`. -/
  isSymm_a : ∀ ⦃x t⦄, x ∈ Ω → t ∈ Ioo 0 T → (a x t).IsSymm
  /-- Uniform ellipticity on `Ω` at each time slice `t ∈ (0, T)`. -/
  uniformlyElliptic :
    ∀ ⦃t⦄, t ∈ Ioo 0 T → TauCeti.PDE.UniformlyEllipticOn Ω (fun x ↦ a x t) lam Lam
  /-- Positivity of the lower ellipticity constant. -/
  lam_pos : 0 < lam
  /-- Ordering between lower and upper ellipticity constants. -/
  lam_le_Lam : lam ≤ Lam
  /-- Uniform drift bound on `Ω × (0, T)`. -/
  drift_bound : ∀ ⦃x t⦄, x ∈ Ω → t ∈ Ioo 0 T → ‖b x t‖ ≤ B
  /-- Nonnegativity of the drift bound. -/
  B_nonneg : 0 ≤ B
  /-- Upper bound on the zero-order coefficient on `Ω × (0, T)`. -/
  c_le_bound : ∀ ⦃x t⦄, x ∈ Ω → t ∈ Ioo 0 T → c x t ≤ cBound
  /-- Nonnegativity of the upper bound on `c`. -/
  cBound_nonneg : 0 ≤ cBound

namespace NondivParabolicOp

variable {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}

/-- The spatial elliptic part of `P` applied to `u` at `(x, t)`:
`∑ i j, a(x, t)_{i, j} ∂_i ∂_j u(x, t) + fderiv (u(·, t)) x (b(x, t)) + c(x, t) u(x, t)`. -/
noncomputable def spatialApply (P : NondivParabolicOp Ω T)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, P.a x t i j * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ (fun y ↦ u y t) x (P.b x t) + P.c x t * u x t

/-- The parabolic operator `P` applied to `u` at `(x, t)`:
`∂_t u(x, t) - P.spatialApply u x t`. -/
noncomputable def apply (P : NondivParabolicOp Ω T)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - P.spatialApply u x t

/-- Definitional expansion of `NondivParabolicOp.spatialApply`. -/
theorem spatialApply_def (P : NondivParabolicOp Ω T)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.spatialApply u x t =
      (∑ i, ∑ j, P.a x t i j * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ u y t) x (P.b x t) + P.c x t * u x t := by rfl

/-- Definitional expansion of `NondivParabolicOp.apply`. -/
theorem apply_def (P : NondivParabolicOp Ω T)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply u x t = deriv (fun s ↦ u x s) t - P.spatialApply u x t := by rfl

/-- Coordinate-sum expansion of `NondivParabolicOp.apply`. -/
theorem apply_eq_coord_sum (P : NondivParabolicOp Ω T)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply u x t =
      deriv (fun s ↦ u x s) t -
        (∑ i, ∑ j, P.a x t i j * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        fderiv ℝ (fun y ↦ u y t) x (P.b x t) - P.c x t * u x t := by
  rw [apply_def, spatialApply_def]; ring

/-- The spatial part annihilates the identically zero function. -/
@[simp]
theorem spatialApply_zero (P : NondivParabolicOp Ω T) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.spatialApply (fun _ _ ↦ 0) x t = 0 := by
  have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) = 0 := by ext y v; simp
  simp [spatialApply_def, hf]

/-- The parabolic operator annihilates the identically zero function. -/
@[simp]
theorem apply_zero (P : NondivParabolicOp Ω T) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply (fun _ _ ↦ 0) x t = 0 := by
  simp [apply_def]

/-- Action of the spatial part on a space-time constant function. -/
@[simp]
theorem spatialApply_const (P : NondivParabolicOp Ω T) (k : ℝ)
    (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.spatialApply (fun _ _ ↦ k) x t = P.c x t * k := by
  have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ k) = 0 := by ext y v; simp
  simp [spatialApply_def, hf]

/-- Action of the parabolic operator on a space-time constant function. -/
@[simp]
theorem apply_const (P : NondivParabolicOp Ω T) (k : ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply (fun _ _ ↦ k) x t = -(P.c x t * k) := by
  simp [apply_def]

/-- Action of the spatial part on a function depending only on time. -/
@[simp]
theorem spatialApply_timeOnly (P : NondivParabolicOp Ω T) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.spatialApply (fun _ s ↦ φ s) x t = P.c x t * φ t :=
  P.spatialApply_const (φ t) x t

/-- Action of the parabolic operator on a function depending only on time. -/
theorem apply_timeOnly (P : NondivParabolicOp Ω T) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply (fun _ s ↦ φ s) x t = deriv φ t - P.c x t * φ t := by
  rw [apply_def, spatialApply_timeOnly]

/-- The parabolic operator commutes with negation. -/
theorem apply_neg (P : NondivParabolicOp Ω T)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply (fun y s ↦ -u y s) x t = -P.apply u x t := by
  rw [apply_def, apply_def, spatialApply_def, spatialApply_def]
  have h1 : (fun s ↦ -u x s) = -(fun s ↦ u x s) := rfl
  have h2 : (fun y ↦ -u y t) = -(fun y ↦ u y t) := rfl
  rw [h1, deriv.neg', h2]
  have h3 := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg (P.a x t) (fun y ↦ u y t) x (P.b x t)
  linarith

/-- The parabolic operator commutes with multiplication by a scalar constant. -/
theorem apply_smul (P : NondivParabolicOp Ω T) (r : ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    P.apply (fun y s ↦ r * u y s) x t = r * P.apply u x t := by
  rw [apply_def, apply_def, spatialApply_def, spatialApply_def, deriv_const_mul_field]
  have h2 := TauCeti.PDE.sum_mul_fderiv_fderiv_const_mul (P.a x t) (fun y ↦ u y t) r x
  have h1 : fderiv ℝ (fun y ↦ r * u y t) x (P.b x t) =
      r * fderiv ℝ (fun y ↦ u y t) x (P.b x t) := by
    change fderiv ℝ (r • fun y ↦ u y t) x (P.b x t) = _
    rw [fderiv_const_smul_field]; rfl
  rw [h2, h1]; ring

/-- Additivity of the parabolic operator on functions that are spatially `C²` and temporally
differentiable at `(x, t)`. -/
theorem apply_add (P : NondivParabolicOp Ω T)
    {u v : EuclideanSpace ℝ ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι} {t : ℝ}
    (hu_space : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hv_space : ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    P.apply (fun y s ↦ u y s + v y s) x t = P.apply u x t + P.apply v x t := by
  rw [apply_def, apply_def, apply_def, spatialApply_def, spatialApply_def, spatialApply_def,
    deriv_fun_add hu_time hv_time]
  have hlin := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := P.a x t)
    hu_space hv_space 1 (P.b x t)
  have hfun : (fun y ↦ u y t) + (1 : ℝ) • (fun y ↦ v y t) = fun y ↦ u y t + v y t := by
    ext y; simp
  rw [hfun, one_mul] at hlin
  linarith

/-- Subtractivity of the parabolic operator on functions that are spatially `C²` and temporally
differentiable at `(x, t)`. -/
theorem apply_sub (P : NondivParabolicOp Ω T)
    {u v : EuclideanSpace ℝ ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι} {t : ℝ}
    (hu_space : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hv_space : ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    P.apply (fun y s ↦ u y s - v y s) x t = P.apply u x t - P.apply v x t := by
  have heq : (fun y s ↦ u y s - v y s) = (fun y s ↦ u y s + -v y s) := by ext y s; ring
  rw [heq, P.apply_add hu_space hv_space.neg hu_time hv_time.neg, P.apply_neg]; ring

/-- The canonical heat operator `∂_t - Δ` on `Ω × (0, T)`. -/
def heatOp (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) : NondivParabolicOp Ω T where
  a _ _ := 1
  b _ _ := 0
  c _ _ := 0
  lam := 1
  Lam := 1
  B := 0
  cBound := 0
  isSymm_a _ _ _ _ := Matrix.isSymm_one
  uniformlyElliptic _ _ := TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω
  lam_pos := zero_lt_one
  lam_le_Lam := le_rfl
  drift_bound _ _ _ _ := by simp
  B_nonneg := le_rfl
  c_le_bound _ _ _ _ := le_rfl
  cBound_nonneg := le_rfl

/-- Diffusion matrix of `heatOp` is the identity matrix. -/
@[simp]
theorem heatOp_a (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    (heatOp Ω T).a x t = 1 := by rfl

/-- Drift vector of `heatOp` is zero. -/
@[simp]
theorem heatOp_b (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    (heatOp Ω T).b x t = 0 := by rfl

/-- Reaction coefficient of `heatOp` is zero. -/
@[simp]
theorem heatOp_c (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    (heatOp Ω T).c x t = 0 := by rfl

/-- Upper reaction bound of `heatOp` is zero. -/
@[simp]
theorem heatOp_cBound (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) : (heatOp Ω T).cBound = 0 := by rfl

/-- The heat operator acts as `∂_t u - ∑ i, ∂_i ∂_i u`. -/
theorem heatOp_apply (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    (heatOp Ω T).apply u x t =
      deriv (fun s ↦ u x s) t -
        ∑ i, fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [apply_def, spatialApply_def]
  simp [Matrix.one_apply]

/-- A non-trivial variable-coefficient reaction-diffusion operator with space-time varying diffusion
`a(x, t) = (1 + sin²(‖x‖² + t)) I`, time-varying drift `b(x, t) = cos(t) b₀`, and nonnegative
space-time decaying reaction `c(x, t) = c₀ / (1 + ‖x‖² + t²)`. -/
noncomputable def reactionDiffusionOp (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ)
    (b₀ : EuclideanSpace ℝ ι) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) : NondivParabolicOp Ω T where
  a x t := (1 + Real.sin (‖x‖ ^ 2 + t) ^ 2) • (1 : Matrix ι ι ℝ)
  b _ t := Real.cos t • b₀
  c x t := c₀ / (1 + ‖x‖ ^ 2 + t ^ 2)
  lam := 1
  Lam := 2
  B := ‖b₀‖
  cBound := c₀
  isSymm_a _ _ _ _ := by simp [Matrix.IsSymm]
  uniformlyElliptic t _ := by
    refine TauCeti.PDE.uniformlyEllipticOn_smul_one Ω (fun x ↦ 1 + Real.sin (‖x‖ ^ 2 + t) ^ 2)
      zero_lt_one (by norm_num) fun x _ ↦ ?_
    have h1 : 0 ≤ Real.sin (‖x‖ ^ 2 + t) ^ 2 := sq_nonneg _
    have h2 : Real.sin (‖x‖ ^ 2 + t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    exact ⟨by linarith, by linarith⟩
  lam_pos := zero_lt_one
  lam_le_Lam := by norm_num
  drift_bound _ t _ _ := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [Real.abs_cos_le_one t, norm_nonneg b₀]
  B_nonneg := norm_nonneg b₀
  c_le_bound x t _ _ := div_le_self hc₀ (by nlinarith [sq_nonneg ‖x‖, sq_nonneg t])
  cBound_nonneg := hc₀

/-- At any space-time point, `reactionDiffusionOp` has strictly positive reaction whenever
`0 < c₀`. -/
theorem reactionDiffusionOp_c_pos (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ)
    (b₀ : EuclideanSpace ℝ ι) {c₀ : ℝ} (hc₀ : 0 < c₀) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    0 < (reactionDiffusionOp Ω T b₀ c₀ hc₀.le).c x t :=
  div_pos hc₀ (by positivity)

/-- At `t = 0`, the drift of `reactionDiffusionOp` equals `b₀`. -/
@[simp]
theorem reactionDiffusionOp_b_zero (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ)
    (b₀ : EuclideanSpace ℝ ι) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (x : EuclideanSpace ℝ ι) :
    (reactionDiffusionOp Ω T b₀ c₀ hc₀).b x 0 = b₀ := by
  simp [reactionDiffusionOp]

end NondivParabolicOp

end Operator

section WeakMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise exponential-shift inequality allowing linear growth `P.apply u ≤ K * u`. -/
private theorem parabolic_exp_shift_deriv_le_of_isLocalMax_aux
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ} (P : NondivParabolicOp Ω T)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι} {t M K ε : ℝ}
    (hxt : (x, t) ∈ openParabolicCylinder Ω T) (hcM : P.c x t ≤ M)
    (hu_space : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : P.apply u x t ≤ K * u x t) (hu_nonneg : 0 ≤ u x t)
    (hmax : IsLocalMax (fun y ↦ Real.exp (-(M + K) * t) * u y t - ε * t) x) :
    deriv (fun s ↦ Real.exp (-(M + K) * s) * u x s - ε * s) t ≤ -ε := by
  have hexp_pos : 0 < Real.exp (-(M + K) * t) := Real.exp_pos _
  have hmax_u : IsLocalMax (fun y ↦ u y t) x := by
    filter_upwards [hmax] with y hy
    exact le_of_mul_le_mul_left (by linarith) hexp_pos
  have hgrad : fderiv ℝ (fun y ↦ u y t) x (P.b x t) = 0 := by
    rw [hmax_u.fderiv_eq_zero]; rfl
  have hhess : ∑ i, ∑ j, P.a x t i j * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
    TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
      ((P.uniformlyElliptic hxt.2).quadraticForm_nonneg hxt.1) hu_space hmax_u
  have hspatial : P.spatialApply u x t ≤ P.c x t * u x t := by
    rw [NondivParabolicOp.spatialApply_def, hgrad, add_zero]; linarith
  have hdt : deriv (fun s ↦ u x s) t ≤ (M + K) * u x t := by
    rw [NondivParabolicOp.apply_def] at hsub
    have hcu : P.c x t * u x t ≤ M * u x t := mul_le_mul_of_nonneg_right hcM hu_nonneg
    linarith
  have hlin_exp : HasDerivAt (fun s : ℝ ↦ -(M + K) * s) (-(M + K)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(M + K))
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (-(M + K) * s))
      (Real.exp (-(M + K) * t) * (-(M + K))) t := hlin_exp.exp
  have hd_prod := hd_exp.mul hu_time.hasDerivAt
  have hd_lin : HasDerivAt (fun s ↦ ε * s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
  have hd_v : HasDerivAt (fun s ↦ Real.exp (-(M + K) * s) * u x s - ε * s)
      (Real.exp (-(M + K) * t) * (deriv (fun s ↦ u x s) t - (M + K) * u x t) - ε) t := by
    convert hd_prod.sub hd_lin using 1; ring
  rw [hd_v.deriv]
  have hnonpos : Real.exp (-(M + K) * t) * (deriv (fun s ↦ u x s) t - (M + K) * u x t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
  linarith

/-- Pointwise exponential-shift time-derivative upper bound: for a subsolution `P u ≤ 0` with
`P.c x t ≤ M` and `0 ≤ u x t`, at any spatial local maximum `x` of
`v(y, t) = exp(-M t) u(y, t) - ε t`, the time derivative satisfies `∂_t v(x, t) ≤ -ε`. -/
theorem parabolic_exp_shift_deriv_le_of_isLocalMax
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ} (P : NondivParabolicOp Ω T)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι} {t M ε : ℝ}
    (hxt : (x, t) ∈ openParabolicCylinder Ω T) (hcM : P.c x t ≤ M)
    (hu_space : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : P.apply u x t ≤ 0) (hu_nonneg : 0 ≤ u x t)
    (hmax : IsLocalMax (fun y ↦ Real.exp (-M * t) * u y t - ε * t) x) :
    deriv (fun s ↦ Real.exp (-M * s) * u x s - ε * s) t ≤ -ε := by
  have h := parabolic_exp_shift_deriv_le_of_isLocalMax_aux P hxt hcM hu_space hu_time (K := 0)
    (by simpa using hsub) hu_nonneg (by simpa using hmax)
  simpa using h

/-- Strict exponential-shift time-derivative obstruction: if `0 < ε`, `P.c x t ≤ M`, `0 ≤ u x t`,
`P.apply u x t ≤ 0`, and `x` is a spatial local maximum of `v(y, t) = exp(-M t) u(y, t) - ε t`,
then `∂_t v(x, t) < 0`. -/
theorem parabolic_exp_shift_deriv_neg_of_isLocalMax
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ} (P : NondivParabolicOp Ω T)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι} {t M ε : ℝ}
    (hxt : (x, t) ∈ openParabolicCylinder Ω T) (hε : 0 < ε) (hcM : P.c x t ≤ M)
    (hu_space : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hu_time : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : P.apply u x t ≤ 0) (hu_nonneg : 0 ≤ u x t)
    (hmax : IsLocalMax (fun y ↦ Real.exp (-M * t) * u y t - ε * t) x) :
    deriv (fun s ↦ Real.exp (-M * s) * u x s - ε * s) t < 0 :=
  (parabolic_exp_shift_deriv_le_of_isLocalMax P hxt hcM hu_space hu_time hsub hu_nonneg
    hmax).trans_lt (neg_lt_zero.mpr hε)

/-- Core maximum principle allowing a linear growth term `P.apply u ≤ K * u` on `{u > 0}` and an
arbitrary nonnegative upper bound `M` on `P.c`. -/
private theorem parabolic_weak_max_principle_core
    {Ω : Set (EuclideanSpace ℝ ι)} {T M K m : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hM_nonneg : 0 ≤ M) (hK_nonneg : 0 ≤ K) (hm_nonneg : 0 ≤ m)
    (hcM : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.c x t ≤ M)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → 0 < u x t → P.apply u x t ≤ K * u x t)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ≤ m) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ≤ Real.exp ((M + K) * t) * m := by
  have hstep : ∀ {τ : ℝ}, τ ∈ Ioo 0 T →
      ∀ ⦃x t⦄, (x, t) ∈ closure Ω ×ˢ Icc 0 τ → u x t ≤ Real.exp ((M + K) * t) * m := by
    intro τ hτ x t hxt
    have hK_sub : closure Ω ×ˢ Icc 0 τ ⊆ closedParabolicCylinder Ω T :=
      prod_mono Subset.rfl (Icc_subset_Icc_right hτ.2.le)
    have hK_compact : IsCompact (closure Ω ×ˢ Icc 0 τ) :=
      hΩ_bdd.isCompact_closure.prod isCompact_Icc
    have h_eps : ∀ ε : ℝ, 0 < ε → Real.exp (-(M + K) * t) * u x t - ε * t ≤ m := by
      intro ε hε
      let v : EuclideanSpace ℝ ι × ℝ → ℝ :=
        fun p ↦ Real.exp (-(M + K) * p.2) * u p.1 p.2 - ε * p.2
      have hv_cont : ContinuousOn v (closure Ω ×ˢ Icc 0 τ) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
          (hu_cont.mono hK_sub)).sub (continuous_const.mul continuous_snd).continuousOn)
      obtain ⟨⟨x₀, t₀⟩, hp₀_mem, hp₀_max⟩ := hK_compact.exists_isMaxOn ⟨(x, t), hxt⟩ hv_cont
      suffices hv₀_le : v (x₀, t₀) ≤ m from (hp₀_max hxt).trans hv₀_le
      by_cases hbd : (x₀, t₀) ∈ parabolicBoundary Ω T
      · have hu₀ : u x₀ t₀ ≤ m := hbdry hbd
        have hexp_le : Real.exp (-(M + K) * t₀) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [hp₀_mem.2.1]
        have h1 := mul_le_mul_of_nonneg_left hu₀ (Real.exp_pos (-(M + K) * t₀)).le
        have h2 := mul_le_mul_of_nonneg_right hexp_le hm_nonneg
        have h3 : 0 ≤ ε * t₀ := mul_nonneg hε.le hp₀_mem.2.1
        dsimp only [v]; linarith
      · by_contra hgt
        push Not at hgt
        have ht₀_ne : t₀ ≠ 0 := fun ht0 ↦
          hbd (mem_parabolicBoundary.mpr (Or.inl ⟨hp₀_mem.1, ht0⟩))
        have ht₀_pos : 0 < t₀ := lt_of_le_of_ne hp₀_mem.2.1 (Ne.symm ht₀_ne)
        have ht₀_lt : t₀ < T := lt_of_le_of_lt hp₀_mem.2.2 hτ.2
        have hx₀_mem : x₀ ∈ Ω := by
          by_contra hx₀_not
          exact hbd (mem_parabolicBoundary.mpr
            (Or.inr ⟨⟨hp₀_mem.1, by rwa [hΩ_open.interior_eq]⟩, hp₀_mem.2.1, ht₀_lt.le⟩))
        have hp₀_open : (x₀, t₀) ∈ openParabolicCylinder Ω T := ⟨hx₀_mem, ht₀_pos, ht₀_lt⟩
        have hu₀_pos : 0 < u x₀ t₀ := by
          have hprod_pos : 0 < Real.exp (-(M + K) * t₀) * u x₀ t₀ := by
            have hεt : 0 ≤ ε * t₀ := mul_nonneg hε.le ht₀_pos.le
            dsimp only [v] at hgt; linarith
          exact pos_of_mul_pos_right hprod_pos (Real.exp_pos _).le
        have hmax_space : IsLocalMax (fun y ↦ Real.exp (-(M + K) * t₀) * u y t₀ - ε * t₀) x₀ := by
          rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
          refine ⟨Ω, hΩ_open.mem_nhds hx₀_mem, fun y hy ↦ ?_⟩
          exact hp₀_max (show (y, t₀) ∈ closure Ω ×ˢ Icc 0 τ from ⟨subset_closure hy, hp₀_mem.2⟩)
        have hmax_time : IsLocalMaxOn
            (fun s ↦ Real.exp (-(M + K) * s) * u x₀ s - ε * s) (Iic t₀) t₀ := by
          rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, eventually_iff_exists_mem]
          refine ⟨Ioo 0 (t₀ + 1), Ioo_mem_nhds ht₀_pos (by linarith), fun s hs hs_le ↦ ?_⟩
          exact hp₀_max (show (x₀, s) ∈ closure Ω ×ˢ Icc 0 τ from
            ⟨hp₀_mem.1, hs.1.le, hs_le.trans hp₀_mem.2.2⟩)
        have hdiff_v : DifferentiableAt ℝ
            (fun s ↦ Real.exp (-(M + K) * s) * u x₀ s - ε * s) t₀ :=
          (((differentiableAt_id.const_mul (-(M + K))).exp).mul (hu_time hp₀_open)).sub
            (differentiableAt_id.const_mul ε)
        have hderiv_nonneg := hmax_time.hasDerivWithinAt_Iic_nonneg
          hdiff_v.hasDerivAt.hasDerivWithinAt
        have hderiv_le := parabolic_exp_shift_deriv_le_of_isLocalMax_aux P hp₀_open (hcM hp₀_open)
          (hu_space hp₀_open) (hu_time hp₀_open) (hsub hp₀_open hu₀_pos) hu₀_pos.le hmax_space
        linarith
    have hshift : Real.exp (-(M + K) * t) * u x t ≤ m := by
      by_contra hlt
      push Not at hlt
      set δ := Real.exp (-(M + K) * t) * u x t - m
      have hδ : 0 < δ := sub_pos.mpr hlt
      have ht_nonneg : 0 ≤ t := hxt.2.1
      have hbound := h_eps (δ / (2 * (t + 1))) (by positivity)
      have hsmall : δ / (2 * (t + 1)) * t < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hshift (Real.exp_pos ((M + K) * t)).le
    have hsum : (M + K) * t + -(M + K) * t = 0 := by ring
    have hcancel : Real.exp ((M + K) * t) * (Real.exp (-(M + K) * t) * u x t) = u x t := by
      rw [← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
  intro x t hxt
  rcases hT.eq_or_lt with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm hxt.2.2 hxt.2.1
    simpa [ht0] using hbdry (mem_parabolicBoundary.mpr (Or.inl ⟨hxt.1, ht0⟩))
  · by_cases htT : t < T
    · obtain ⟨τ, htτ, hτT⟩ := exists_between (max_lt hT_pos htT)
      exact hstep ⟨lt_of_le_of_lt (le_max_left _ _) htτ, hτT⟩
        ⟨hxt.1, hxt.2.1, (le_max_right _ _).trans htτ.le⟩
    · have ht_eq : t = T := le_antisymm hxt.2.2 (le_of_not_gt htT)
      rw [ht_eq]
      let g : ℝ → ℝ := fun s ↦ u x s - Real.exp ((M + K) * s) * m
      have hg_cont : ContinuousOn g (Icc 0 T) :=
        (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hxt.1, hs⟩).sub
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousOn
      have hne : (𝓝[Ico 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT_pos.ne]
        exact ⟨hT_pos.le, le_rfl⟩
      have htend : Tendsto g (𝓝[Ico 0 T] T) (𝓝 (g T)) :=
        (hg_cont T ⟨hT_pos.le, le_rfl⟩).mono Ico_subset_Icc_self
      have hev : ∀ᶠ s in 𝓝[Ico 0 T] T, g s ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        obtain ⟨τ, hsτ, hτT⟩ := exists_between (max_lt hT_pos hs.2)
        have hle := hstep ⟨lt_of_le_of_lt (le_max_left _ _) hsτ, hτT⟩ (x := x) (t := s)
          ⟨hxt.1, hs.1, (le_max_right _ _).trans hsτ.le⟩
        dsimp only [g]; linarith
      have hleT : g T ≤ 0 := le_of_tendsto htend hev
      dsimp only [g] at hleT; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Helper bounding `u` on `parabolicBoundary Ω T` by the nonnegative supremum of `max u 0`. -/
private theorem sSup_max_zero_parabolicBoundary_props [Finite ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hT : 0 ≤ T)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T)) :
    0 ≤ sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0) '' parabolicBoundary Ω T) ∧
      ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T →
        u x t ≤ sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0) ''
          parabolicBoundary Ω T) := by
  set S := (fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0) '' parabolicBoundary Ω T
  have hcont_pos : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0)
      (parabolicBoundary Ω T) :=
    (hu_cont.mono (parabolicBoundary_subset_closedParabolicCylinder hT)).sup continuousOn_const
  have hS_bdd : BddAbove S :=
    ((isCompact_parabolicBoundary hΩ_bdd).image_of_continuousOn hcont_pos).bddAbove
  have hS_ne : S.Nonempty := (parabolicBoundary_nonempty hΩ_ne).image _
  refine ⟨?_, fun x t hxt ↦ (le_max_left (u x t) 0).trans (le_csSup hS_bdd ⟨(x, t), hxt, rfl⟩)⟩
  rcases hS_ne with ⟨_, ⟨p, hp, rfl⟩⟩
  exact (le_max_right (u p.1 p.2) 0).trans (le_csSup hS_bdd ⟨p, hp, rfl⟩)

/-- **Pointwise parabolic weak maximum principle**: if `u` is continuous on the closed parabolic
cylinder, `C²` in space and differentiable in time on the open parabolic cylinder, satisfies
`P u ≤ 0` on `Ω × (0, T)`, and `u ≤ m` (with `0 ≤ m`) on the parabolic boundary `Γ_T`, then
`u(x, t) ≤ exp(P.cBound * t) * m` throughout `closure Ω × [0, T]`. -/
theorem parabolic_weak_max_principle_pointwise
    {Ω : Set (EuclideanSpace ℝ ι)} {T m : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hm : 0 ≤ m) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t ≤ 0)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ≤ m) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ≤ Real.exp (P.cBound * t) * m := by
  simpa using parabolic_weak_max_principle_core hΩ_open hΩ_bdd hT P P.cBound_nonneg le_rfl hm
    (fun _ _ hxt ↦ P.c_le_bound hxt.1 hxt.2) hu_cont hu_space hu_time
    (fun _ _ hxt _ ↦ by simpa using hsub hxt) hbdry

/-- **Parabolic weak maximum principle** (pointwise form with parabolic-boundary supremum): for a
nonempty bounded open spatial domain `Ω`, any subsolution `P u ≤ 0` satisfies
`u(x, t) ≤ exp(P.cBound * t) * sup_{Γ_T} u⁺` on `closure Ω × [0, T]`. -/
theorem parabolic_weak_max_principle
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t ≤ 0) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T →
      u x t ≤ Real.exp (P.cBound * t) *
        sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0) '' parabolicBoundary Ω T) := by
  obtain ⟨hm_nonneg, hbdry⟩ := sSup_max_zero_parabolicBoundary_props hΩ_bdd hΩ_ne hT hu_cont
  exact parabolic_weak_max_principle_pointwise hΩ_open hΩ_bdd hT P hm_nonneg
    hu_cont hu_space hu_time hsub hbdry

/-- **Parabolic weak maximum principle** (supremum form):
`sup_{Q̄_T} u ≤ exp(P.cBound * T) * sup_{Γ_T} u⁺`. -/
theorem parabolic_weak_max_principle_sSup
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t ≤ 0) :
    sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) '' closedParabolicCylinder Ω T) ≤
      Real.exp (P.cBound * T) *
        sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0) '' parabolicBoundary Ω T) := by
  obtain ⟨hm_nonneg, _⟩ := sSup_max_zero_parabolicBoundary_props hΩ_bdd hΩ_ne hT hu_cont
  refine csSup_le ((closedParabolicCylinder_nonempty hΩ_ne hT).image _) ?_
  rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
  have hpt := parabolic_weak_max_principle hΩ_open hΩ_bdd hΩ_ne hT P
    hu_cont hu_space hu_time hsub hxt
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt.2.2 P.cBound_nonneg)
  exact hpt.trans (mul_le_mul_of_nonneg_right hexp hm_nonneg)

/-- **Parabolic weak maximum principle for nonpositive reaction (`c ≤ 0`)**:
when `P.c ≤ 0` on `Ω × (0, T)`, there is no exponential growth factor and
`sup_{Q̄_T} u ≤ sup_{Γ_T} u⁺`. -/
theorem parabolic_weak_max_principle_of_c_nonpos
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hc : ∀ ⦃x t⦄, x ∈ Ω → t ∈ Ioo 0 T → P.c x t ≤ 0)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t ≤ 0) :
    sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) '' closedParabolicCylinder Ω T) ≤
      sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ max (u p.1 p.2) 0) '' parabolicBoundary Ω T) := by
  obtain ⟨hm_nonneg, hbdry⟩ := sSup_max_zero_parabolicBoundary_props hΩ_bdd hΩ_ne hT hu_cont
  have hpt := parabolic_weak_max_principle_core hΩ_open hΩ_bdd hT P le_rfl le_rfl hm_nonneg
    (fun _ _ hxt ↦ hc hxt.1 hxt.2) hu_cont hu_space hu_time
    (fun _ _ hxt _ ↦ by simpa using hsub hxt) hbdry
  refine csSup_le ((closedParabolicCylinder_nonempty hΩ_ne hT).image _) ?_
  rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
  simpa using hpt hxt

/-- **Parabolic weak maximum principle for zero reaction (`c = 0`)**:
when `P.c = 0` on `Ω × (0, T)`, a subsolution attains its maximum on the parabolic boundary,
without any positive-part truncation: `sup_{Q̄_T} u = sup_{Γ_T} u`. -/
theorem parabolic_weak_max_principle_of_c_eq_zero
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hc : ∀ ⦃x t⦄, x ∈ Ω → t ∈ Ioo 0 T → P.c x t = 0)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsub : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t ≤ 0) :
    sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) '' closedParabolicCylinder Ω T) =
      sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) '' parabolicBoundary Ω T) := by
  set m := sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) '' parabolicBoundary Ω T)
  have hB_bdd : BddAbove ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) '' parabolicBoundary Ω T) :=
    ((isCompact_parabolicBoundary hΩ_bdd).image_of_continuousOn
      (hu_cont.mono (parabolicBoundary_subset_closedParabolicCylinder hT))).bddAbove
  have hQ_bdd : BddAbove ((fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2) ''
      closedParabolicCylinder Ω T) :=
    ((isCompact_closedParabolicCylinder hΩ_bdd).image_of_continuousOn hu_cont).bddAbove
  apply le_antisymm
  · have hpt := parabolic_weak_max_principle_core hΩ_open hΩ_bdd hT P le_rfl le_rfl le_rfl
      (fun _ _ hxt ↦ (hc hxt.1 hxt.2).le) (u := fun y s ↦ u y s - m)
      (hu_cont.sub continuousOn_const) (fun _ _ hxt ↦ (hu_space hxt).sub contDiffAt_const)
      (fun _ _ hxt ↦ (hu_time hxt).sub (differentiableAt_const m))
      (fun x t hxt _ ↦ by
        rw [P.apply_sub (hu_space hxt) contDiffAt_const (hu_time hxt) (differentiableAt_const m),
          P.apply_const, hc hxt.1 hxt.2]
        simpa using hsub hxt)
      (fun x t hxt ↦ sub_nonpos.mpr (le_csSup hB_bdd ⟨(x, t), hxt, rfl⟩))
    refine csSup_le ((closedParabolicCylinder_nonempty hΩ_ne hT).image _) ?_
    rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
    have hle := hpt hxt
    simp only [add_zero, zero_mul, Real.exp_zero, mul_zero, sub_nonpos] at hle
    exact hle
  · exact csSup_le_csSup hQ_bdd ((parabolicBoundary_nonempty hΩ_ne).image _)
      (image_mono (parabolicBoundary_subset_closedParabolicCylinder hT))

/-- **Parabolic weak minimum principle**: dual lower bound for supersolutions `0 ≤ P u` on
`Ω × (0, T)`. -/
theorem parabolic_weak_min_principle
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hsup : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → 0 ≤ P.apply u x t) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T →
      Real.exp (P.cBound * t) *
        sInf ((fun p : EuclideanSpace ℝ ι × ℝ ↦ min (u p.1 p.2) 0) '' parabolicBoundary Ω T) ≤
        u x t := by
  have hneg := parabolic_weak_max_principle hΩ_open hΩ_bdd hΩ_ne hT P
    (u := fun y s ↦ -u y s) hu_cont.neg (fun _ _ hxt ↦ (hu_space hxt).neg)
    (fun _ _ hxt ↦ (hu_time hxt).neg)
    (fun _ _ hxt ↦ by rw [P.apply_neg]; exact neg_nonpos.mpr (hsup hxt))
  open scoped Pointwise in
  have himg : ((fun p : EuclideanSpace ℝ ι × ℝ ↦ max (-u p.1 p.2) 0) '' parabolicBoundary Ω T) =
      -((fun p : EuclideanSpace ℝ ι × ℝ ↦ min (u p.1 p.2) 0) '' parabolicBoundary Ω T) := by
    ext r
    simp only [mem_image, Set.mem_neg]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [max_def, min_def]; split_ifs <;> linarith
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨p, hp, ?_⟩
      rw [min_def] at hpeq; rw [max_def]; split_ifs at hpeq ⊢ <;> linarith
  intro x t hxt
  have hle := hneg hxt
  open scoped Pointwise in
  rw [himg, Real.sSup_neg] at hle
  linarith

end WeakMaximumPrinciple

section LinearEstimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A priori `L^∞` estimate for linear parabolic equations**: if `|P u| ≤ F` on `Ω × (0, T)` and
`|u| ≤ M` on the parabolic boundary `Γ_T`, then `|u(x, t)| ≤ exp(P.cBound * t) * (M + t * F)` on
`closure Ω × [0, T]`. -/
theorem parabolic_apriori_sup_bound
    {Ω : Set (EuclideanSpace ℝ ι)} {T M F : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hM : 0 ≤ M) (hF : 0 ≤ F) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → |P.apply u x t| ≤ F)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → |u x t| ≤ M) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T →
      |u x t| ≤ Real.exp (P.cBound * t) * (M + t * F) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (P.cBound * s) * (M + s * F)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (P.cBound * φ t + Real.exp (P.cBound * t) * F) t := by
    intro t
    have hlin_c : HasDerivAt (fun s : ℝ ↦ P.cBound * s) P.cBound t := by
      simpa using (hasDerivAt_id t).const_mul P.cBound
    have h1 : HasDerivAt (fun s ↦ Real.exp (P.cBound * s))
        (Real.exp (P.cBound * t) * P.cBound) t := hlin_c.exp
    have hlin : HasDerivAt (fun s : ℝ ↦ s * F) F t := by
      simpa using (hasDerivAt_id t).mul_const F
    have h2 : HasDerivAt (fun s : ℝ ↦ M + s * F) F t := hlin.const_add M
    convert h1.mul h2 using 1; dsimp only [φ]; ring
  have hφ_pde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      F ≤ P.apply (fun _ s ↦ φ s) x t := by
    intro x t hxt
    rw [P.apply_timeOnly, (hφ_deriv t).deriv]
    have hφ_nonneg : 0 ≤ φ t := mul_nonneg (Real.exp_pos _).le (by nlinarith [hxt.2.1])
    have hc_diff : 0 ≤ (P.cBound - P.c x t) * φ t :=
      mul_nonneg (sub_nonneg.mpr (P.c_le_bound hxt.1 hxt.2)) hφ_nonneg
    have hexp_ge : 1 ≤ Real.exp (P.cBound * t) :=
      Real.one_le_exp (mul_nonneg P.cBound_nonneg hxt.2.1.le)
    nlinarith
  have hupper : ∀ (v : EuclideanSpace ℝ ι → ℝ → ℝ),
      ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ v p.1 p.2) (closedParabolicCylinder Ω T) →
      (∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ v y t) x) →
      (∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → DifferentiableAt ℝ (fun s ↦ v x s) t) →
      (∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply v x t ≤ F) →
      (∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → v x t ≤ M) →
      ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → v x t ≤ φ t := by
    intro v hv_cont hv_space hv_time hv_pde hv_bdry x t hxt
    have hφ_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ φ p.2)
        (closedParabolicCylinder Ω T) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add (continuous_id.mul continuous_const))).comp
        continuous_snd).continuousOn
    have hw_le := parabolic_weak_max_principle_pointwise hΩ_open hΩ_bdd hT P le_rfl
      (u := fun y s ↦ v y s - φ s) (hv_cont.sub hφ_cont)
      (fun _ _ h ↦ (hv_space h).sub contDiffAt_const)
      (fun _ _ h ↦ (hv_time h).sub (hφ_deriv _).differentiableAt)
      (fun x' t' h ↦ by
        rw [P.apply_sub (v := fun _ s ↦ φ s) (hv_space h) contDiffAt_const
          (hv_time h) (hφ_deriv t').differentiableAt]
        linarith [hv_pde h, hφ_pde h])
      (fun x' t' h ↦ by
        have ht'_nonneg : 0 ≤ t' := (parabolicBoundary_subset_closedParabolicCylinder hT h).2.1
        have hexp_ge : 1 ≤ Real.exp (P.cBound * t') :=
          Real.one_le_exp (mul_nonneg P.cBound_nonneg ht'_nonneg)
        have hM_le : M ≤ φ t' := by dsimp only [φ]; nlinarith [mul_nonneg ht'_nonneg hF]
        linarith [hv_bdry h])
      hxt
    linarith
  have hpos := hupper u hu_cont hu_space hu_time
    (fun _ _ h ↦ (abs_le.mp (hpde h)).2) (fun _ _ h ↦ (abs_le.mp (hbdry h)).2)
  have hneg := hupper (fun y s ↦ -u y s) hu_cont.neg (fun _ _ h ↦ (hu_space h).neg)
    (fun _ _ h ↦ (hu_time h).neg)
    (fun _ _ h ↦ by rw [P.apply_neg]; linarith [(abs_le.mp (hpde h)).1])
    (fun _ _ h ↦ by linarith [(abs_le.mp (hbdry h)).1])
  exact fun _ _ hxt ↦ abs_le.mpr ⟨by linarith [hneg hxt], hpos hxt⟩

/-- **Continuous dependence on initial-boundary data and forcing** for linear parabolic equations.
-/
theorem parabolic_continuous_dependence
    {Ω : Set (EuclideanSpace ℝ ι)} {T M F : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hM : 0 ≤ M) (hF : 0 ≤ F) {u v : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hv_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ v p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → |P.apply u x t - P.apply v x t| ≤ F)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → |u x t - v x t| ≤ M) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T →
      |u x t - v x t| ≤ Real.exp (P.cBound * t) * (M + t * F) :=
  parabolic_apriori_sup_bound hΩ_open hΩ_bdd hT P hM hF
    (u := fun y s ↦ u y s - v y s) (hu_cont.sub hv_cont)
    (fun _ _ h ↦ (hu_space h).sub (hv_space h)) (fun _ _ h ↦ (hu_time h).sub (hv_time h))
    (fun _ _ h ↦ by
      rw [P.apply_sub (hu_space h) (hv_space h) (hu_time h) (hv_time h)]
      exact hpde h)
    hbdry

/-- **Linear parabolic comparison principle**: if `P u ≤ P v` on `Ω × (0, T)` and `u ≤ v` on the
parabolic boundary `Γ_T`, then `u ≤ v` on `closure Ω × [0, T]`. -/
theorem parabolic_comparison_principle
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {u v : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hv_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ v p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t ≤ P.apply v x t)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ≤ v x t) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ≤ v x t := by
  have hle := parabolic_weak_max_principle_pointwise hΩ_open hΩ_bdd hT P le_rfl
    (u := fun y s ↦ u y s - v y s) (hu_cont.sub hv_cont)
    (fun _ _ h ↦ (hu_space h).sub (hv_space h)) (fun _ _ h ↦ (hu_time h).sub (hv_time h))
    (fun _ _ h ↦ by
      rw [P.apply_sub (hu_space h) (hv_space h) (hu_time h) (hv_time h)]
      linarith [hpde h])
    (fun _ _ h ↦ sub_nonpos.mpr (hbdry h))
  intro x t hxt
  have h0 := hle hxt
  simp only [mul_zero, sub_nonpos] at h0
  exact h0

/-- **Uniqueness for linear parabolic initial-boundary value problems**: if `P u = P v` on
`Ω × (0, T)` and `u = v` on `Γ_T`, then `u = v` on `closure Ω × [0, T]`. -/
theorem parabolic_ibvp_uniqueness
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {u v : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hv_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ v p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t = P.apply v x t)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t = v x t) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t = v x t := fun _ _ hxt ↦
  le_antisymm
    (parabolic_comparison_principle hΩ_open hΩ_bdd hT P hu_cont hv_cont
      hu_space hv_space hu_time hv_time (fun _ _ h ↦ (hpde h).le) (fun _ _ h ↦ (hbdry h).le) hxt)
    (parabolic_comparison_principle hΩ_open hΩ_bdd hT P hv_cont hu_cont
      hv_space hu_space hv_time hu_time (fun _ _ h ↦ (hpde h).ge) (fun _ _ h ↦ (hbdry h).ge) hxt)

end LinearEstimates

section SemilinearComparison

variable {ι : Type*}

/-- A reaction nonlinearity `f(x, t, r)` is locally one-sided Lipschitz in `r` uniformly over a
space-time set `S` if for every `R ≥ 0` there exists `K ≥ 0` such that
`f(x, t, r₂) - f(x, t, r₁) ≤ K (r₂ - r₁)` whenever `(x, t) ∈ S`, `|r₁| ≤ R`, `|r₂| ≤ R`, and
`r₁ ≤ r₂`. -/
def IsLocallyOneSidedLipschitzOn (f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ ι × ℝ)) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
    ∀ ⦃x t⦄, (x, t) ∈ S → ∀ ⦃r₁ r₂ : ℝ⦄,
      |r₁| ≤ R → |r₂| ≤ R → r₁ ≤ r₂ → f x t r₂ - f x t r₁ ≤ K * (r₂ - r₁)

/-- Characterization of `IsLocallyOneSidedLipschitzOn`. -/
theorem isLocallyOneSidedLipschitzOn_iff {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ ι × ℝ)} :
    IsLocallyOneSidedLipschitzOn f S ↔
      ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
        ∀ ⦃x t⦄, (x, t) ∈ S → ∀ ⦃r₁ r₂ : ℝ⦄,
          |r₁| ≤ R → |r₂| ≤ R → r₁ ≤ r₂ → f x t r₂ - f x t r₁ ≤ K * (r₂ - r₁) := by rfl

/-- A reaction term independent of the unknown `r` is locally one-sided Lipschitz with constant
`0`. -/
theorem isLocallyOneSidedLipschitzOn_const (g : EuclideanSpace ℝ ι → ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ ι × ℝ)) :
    IsLocallyOneSidedLipschitzOn (fun x t _ ↦ g x t) S :=
  fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- The conjugate reflection `r ↦ -f(x, t, -r)` (corresponding to negating the unknown `u ↦ -u`)
preserves the local one-sided Lipschitz condition. -/
theorem isLocallyOneSidedLipschitzOn_neg {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ ι × ℝ)} (hf : IsLocallyOneSidedLipschitzOn f S) :
    IsLocallyOneSidedLipschitzOn (fun x t r ↦ -f x t (-r)) S := by
  intro R hR
  obtain ⟨K, hK, hbound⟩ := hf R hR
  refine ⟨K, hK, fun x t hxt r₁ r₂ hr₁ hr₂ hle ↦ ?_⟩
  have h := hbound hxt (r₁ := -r₂) (r₂ := -r₁) (by simpa using hr₂) (by simpa using hr₁)
    (neg_le_neg hle)
  linarith

/-- Sum of two locally one-sided Lipschitz reaction terms is locally one-sided Lipschitz. -/
theorem isLocallyOneSidedLipschitzOn_add {f g : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ ι × ℝ)}
    (hf : IsLocallyOneSidedLipschitzOn f S) (hg : IsLocallyOneSidedLipschitzOn g S) :
    IsLocallyOneSidedLipschitzOn (fun x t r ↦ f x t r + g x t r) S := by
  intro R hR
  obtain ⟨Kf, hKf, hbf⟩ := hf R hR
  obtain ⟨Kg, hKg, hbg⟩ := hg R hR
  exact ⟨Kf + Kg, add_nonneg hKf hKg, fun _ _ hxt _ _ hr₁ hr₂ hle ↦ by
    linarith [hbf hxt hr₁ hr₂ hle, hbg hxt hr₁ hr₂ hle]⟩

/-- Any reaction term that is uniformly locally Lipschitz on `[-R, R]` over `S` is locally
one-sided Lipschitz on `S`. -/
theorem isLocallyOneSidedLipschitzOn_of_lipschitzOnWith {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ ι × ℝ)}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ K : NNReal,
      ∀ ⦃x t⦄, (x, t) ∈ S → LipschitzOnWith K (f x t) (Icc (-R) R)) :
    IsLocallyOneSidedLipschitzOn f S := by
  intro R hR
  obtain ⟨K, hK⟩ := hf R hR
  refine ⟨K, K.coe_nonneg, fun x t hxt r₁ r₂ hr₁ hr₂ hle ↦ ?_⟩
  have hdist := (hK hxt).dist_le_mul r₂ (abs_le.mp hr₂) r₁ (abs_le.mp hr₁)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  exact (le_abs_self _).trans hdist

/-- The Fisher--KPP logistic reaction `f(x, t, r) = r (1 - r)` is locally one-sided Lipschitz on
any space-time set. -/
theorem isLocallyOneSidedLipschitzOn_fisherKPP (S : Set (EuclideanSpace ℝ ι × ℝ)) :
    IsLocallyOneSidedLipschitzOn (fun _ _ r ↦ r * (1 - r)) S := by
  intro R hR
  refine ⟨1 + 2 * R, by linarith, fun _ _ _ r₁ r₂ hr₁ hr₂ hle ↦ ?_⟩
  have h1 : -r₁ ≤ R := by linarith [(abs_le.mp hr₁).1]
  have h2 : -r₂ ≤ R := by linarith [(abs_le.mp hr₂).1]
  have hdiff : r₂ * (1 - r₂) - r₁ * (1 - r₁) = (1 - r₁ - r₂) * (r₂ - r₁) := by ring
  rw [hdiff]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)

/-- The Allen--Cahn bistable cubic reaction `f(x, t, r) = r - r³` is globally (hence locally)
one-sided Lipschitz with constant `1` on any space-time set. -/
theorem isLocallyOneSidedLipschitzOn_allenCahn (S : Set (EuclideanSpace ℝ ι × ℝ)) :
    IsLocallyOneSidedLipschitzOn (fun _ _ r ↦ r - r ^ 3) S := by
  intro _ _
  refine ⟨1, zero_le_one, fun _ _ _ r₁ r₂ _ _ hle ↦ ?_⟩
  have hquad : 0 ≤ r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by
    nlinarith [sq_nonneg (2 * r₁ + r₂), sq_nonneg r₂]
  have hdiff : (r₂ - r₂ ^ 3) - (r₁ - r₁ ^ 3) =
      (1 - (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) * (r₂ - r₁) := by ring
  rw [hdiff]; nlinarith [sub_nonneg.mpr hle]

variable [Fintype ι] [DecidableEq ι]

/-- **Semilinear parabolic comparison principle**: for a uniformly parabolic operator `P` and a
locally one-sided Lipschitz reaction `f` on `Ω × (0, T)`, if `P u - f(x, t, u) ≤ P v - f(x, t, v)`
on `Ω × (0, T)` and `u ≤ v` on the parabolic boundary `Γ_T`, then `u ≤ v` on `closure Ω × [0, T]`.
-/
theorem parabolic_nonlinear_comparison
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    (hf : IsLocallyOneSidedLipschitzOn f (openParabolicCylinder Ω T))
    {u v : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hv_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ v p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      P.apply u x t - f x t (u x t) ≤ P.apply v x t - f x t (v x t))
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ≤ v x t) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ≤ v x t := by
  have hmax_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ max |u p.1 p.2| |v p.1 p.2|)
      (closedParabolicCylinder Ω T) :=
    hu_cont.abs.sup hv_cont.abs
  obtain ⟨R₀, hR₀⟩ :=
    ((isCompact_closedParabolicCylinder hΩ_bdd).image_of_continuousOn hmax_cont).bddAbove
  set R := max R₀ 0
  have hR_u : ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → |u x t| ≤ R := fun x t hxt ↦
    ((le_max_left _ _).trans (hR₀ ⟨(x, t), hxt, rfl⟩)).trans (le_max_left R₀ 0)
  have hR_v : ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → |v x t| ≤ R := fun x t hxt ↦
    ((le_max_right _ _).trans (hR₀ ⟨(x, t), hxt, rfl⟩)).trans (le_max_left R₀ 0)
  obtain ⟨K, hK_nonneg, hK⟩ := hf R (le_max_right R₀ 0)
  have hle := parabolic_weak_max_principle_core hΩ_open hΩ_bdd hT P
    P.cBound_nonneg hK_nonneg le_rfl (fun _ _ hxt ↦ P.c_le_bound hxt.1 hxt.2)
    (u := fun y s ↦ u y s - v y s) (hu_cont.sub hv_cont)
    (fun _ _ h ↦ (hu_space h).sub (hv_space h)) (fun _ _ h ↦ (hu_time h).sub (hv_time h))
    (fun x t hxt hpos ↦ by
      have hxt_cl := openParabolicCylinder_subset_closedParabolicCylinder Ω T hxt
      have hf_diff := hK hxt (hR_v hxt_cl) (hR_u hxt_cl) (by linarith)
      rw [P.apply_sub (hu_space hxt) (hv_space hxt) (hu_time hxt) (hv_time hxt)]
      linarith [hpde hxt])
    (fun _ _ h ↦ sub_nonpos.mpr (hbdry h))
  intro x t hxt
  have h0 := hle hxt
  simp only [mul_zero, sub_nonpos] at h0
  exact h0

/-- **Uniqueness for semilinear parabolic initial-boundary value problems**: if `f` is locally
one-sided Lipschitz on `Ω × (0, T)`, `P u = f(x, t, u)` and `P v = f(x, t, v)` on `Ω × (0, T)`,
and `u = v` on `Γ_T`, then `u = v` on `closure Ω × [0, T]`. -/
theorem parabolic_nonlinear_uniqueness
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    (hf : IsLocallyOneSidedLipschitzOn f (openParabolicCylinder Ω T))
    {u v : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hv_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ v p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hv_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hv_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hpde_u : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t = f x t (u x t))
    (hpde_v : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply v x t = f x t (v x t))
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t = v x t) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t = v x t := fun _ _ hxt ↦
  le_antisymm
    (parabolic_nonlinear_comparison hΩ_open hΩ_bdd hT P hf hu_cont hv_cont
      hu_space hv_space hu_time hv_time
      (fun _ _ h ↦ by rw [hpde_u h, hpde_v h, sub_self, sub_self])
      (fun _ _ h ↦ (hbdry h).le) hxt)
    (parabolic_nonlinear_comparison hΩ_open hΩ_bdd hT P hf hv_cont hu_cont
      hv_space hu_space hv_time hu_time
      (fun _ _ h ↦ by rw [hpde_u h, hpde_v h, sub_self, sub_self])
      (fun _ _ h ↦ (hbdry h).ge) hxt)

/-- **Parabolic invariant-interval principle**: if the inward-pointing conditions
`0 ≤ P.c(x, t) m + f(x, t, m)` and `P.c(x, t) M + f(x, t, M) ≤ 0` hold on `Ω × (0, T)`, and `u`
solves `P u = f(x, t, u)` with `u ∈ [m, M]` on the parabolic boundary `Γ_T`, then `u ∈ [m, M]`
throughout `closure Ω × [0, T]`. -/
theorem parabolic_invariant_region
    {Ω : Set (EuclideanSpace ℝ ι)} {T m M : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    (hf : IsLocallyOneSidedLipschitzOn f (openParabolicCylinder Ω T))
    (hm : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → 0 ≤ P.c x t * m + f x t m)
    (hM : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.c x t * M + f x t M ≤ 0)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t = f x t (u x t))
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ∈ Icc m M) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ∈ Icc m M := by
  have hlower := parabolic_nonlinear_comparison hΩ_open hΩ_bdd hT P hf
    (u := fun _ _ ↦ m) (v := u) continuousOn_const hu_cont
    (fun _ _ _ ↦ contDiffAt_const) hu_space (fun _ _ _ ↦ differentiableAt_const m) hu_time
    (fun x t h ↦ by rw [P.apply_const, hpde h]; linarith [hm h]) (fun _ _ h ↦ (hbdry h).1)
  have hupper := parabolic_nonlinear_comparison hΩ_open hΩ_bdd hT P hf
    (u := u) (v := fun _ _ ↦ M) hu_cont continuousOn_const
    hu_space (fun _ _ _ ↦ contDiffAt_const) hu_time (fun _ _ _ ↦ differentiableAt_const M)
    (fun x t h ↦ by rw [P.apply_const, hpde h]; linarith [hM h]) (fun _ _ h ↦ (hbdry h).2)
  exact fun _ _ hxt ↦ ⟨hlower hxt, hupper hxt⟩

/-- **Invariant-interval principle for zero linear reaction (`c = 0`)**:
the inward-pointing conditions simplify to `0 ≤ f(x, t, m)` and `f(x, t, M) ≤ 0`. -/
theorem parabolic_invariant_region_of_c_eq_zero
    {Ω : Set (EuclideanSpace ℝ ι)} {T m M : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    (P : NondivParabolicOp Ω T) (hc : ∀ ⦃x t⦄, x ∈ Ω → t ∈ Ioo 0 T → P.c x t = 0)
    {f : EuclideanSpace ℝ ι → ℝ → ℝ → ℝ}
    (hf : IsLocallyOneSidedLipschitzOn f (openParabolicCylinder Ω T))
    (hm : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → 0 ≤ f x t m)
    (hM : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → f x t M ≤ 0)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → P.apply u x t = f x t (u x t))
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ∈ Icc m M) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ∈ Icc m M :=
  parabolic_invariant_region hΩ_open hΩ_bdd hT P hf
    (fun _ _ h ↦ by rw [hc h.1 h.2, zero_mul, zero_add]; exact hm h)
    (fun _ _ h ↦ by rw [hc h.1 h.2, zero_mul, zero_add]; exact hM h)
    hu_cont hu_space hu_time hpde hbdry

end SemilinearComparison

section Witnesses

variable {ι : Type*} [Fintype ι]

/-- **Fisher--KPP invariant region `[0, 1]`**: any classical solution of `∂_t u - Δ u = u (1 - u)`
on a bounded open cylinder with `u ∈ [0, 1]` on the parabolic boundary remains in `[0, 1]`
throughout `closure Ω × [0, T]`. -/
theorem fisherKPP_invariant_unit_interval [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 ≤ T)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × ℝ ↦ u p.1 p.2)
      (closedParabolicCylinder Ω T))
    (hu_space : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hpde : ∀ ⦃x t⦄, (x, t) ∈ openParabolicCylinder Ω T →
      (NondivParabolicOp.heatOp Ω T).apply u x t = u x t * (1 - u x t))
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ parabolicBoundary Ω T → u x t ∈ Icc (0 : ℝ) 1) :
    ∀ ⦃x t⦄, (x, t) ∈ closedParabolicCylinder Ω T → u x t ∈ Icc (0 : ℝ) 1 :=
  parabolic_invariant_region_of_c_eq_zero hΩ_open hΩ_bdd hT (NondivParabolicOp.heatOp Ω T)
    (fun _ _ _ _ ↦ NondivParabolicOp.heatOp_c Ω T _ _) (isLocallyOneSidedLipschitzOn_fisherKPP _)
    (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) hu_cont hu_space hu_time hpde hbdry

/-- Explicit caloric polynomial `u(x, t) = ‖x‖² + 2 d t`, where `d = Fintype.card ι`, solving the
heat equation `∂_t u - Δ u = 0` everywhere on `EuclideanSpace ℝ ι × ℝ`. -/
theorem heatOp_apply_norm_sq_add_two_card_mul [DecidableEq ι]
    (Ω : Set (EuclideanSpace ℝ ι)) (T : ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    (NondivParabolicOp.heatOp Ω T).apply
      (fun y s ↦ ‖y‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * s) x t = 0 := by
  rw [NondivParabolicOp.apply_def, NondivParabolicOp.spatialApply_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (Fintype.card ι : ℝ) * s)
      (2 * (Fintype.card ι : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * (Fintype.card ι : ℝ))
  have hd_time : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * s)
      (2 * (Fintype.card ι : ℝ)) t := hlin.const_add (‖x‖ ^ 2)
  rw [hd_time.deriv]
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * t) =
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) := by
    ext y v
    rw [fderiv_add_const]
  rw [hf1]
  have hnorm := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_norm_sq (A := (1 : Matrix ι ι ℝ))
    (x := x) (v := 0)
  simp only [NondivParabolicOp.heatOp_a, NondivParabolicOp.heatOp_b, NondivParabolicOp.heatOp_c,
    map_zero, add_zero, zero_mul, Matrix.trace_one, inner_zero_right, mul_zero] at hnorm ⊢
  linarith

/-- Non-vacuity and sharpness witness on the unit ball: the caloric polynomial
`u(x, t) = ‖x‖² + 2 d t` satisfies all hypotheses of `parabolic_weak_max_principle_of_c_eq_zero` on
`Metric.ball 0 1 × (0, 1)` and achieves the same supremum on the closed parabolic cylinder and on
the parabolic boundary. -/
theorem heatOp_caloric_polynomial_sSup_eq :
    sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ ‖p.1‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * p.2) ''
        closedParabolicCylinder (Metric.ball (0 : EuclideanSpace ℝ ι) 1) 1) =
      sSup ((fun p : EuclideanSpace ℝ ι × ℝ ↦ ‖p.1‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * p.2) ''
        parabolicBoundary (Metric.ball (0 : EuclideanSpace ℝ ι) 1) 1) := by
  classical
  let Ω : Set (EuclideanSpace ℝ ι) := Metric.ball 0 1
  refine parabolic_weak_max_principle_of_c_eq_zero Metric.isOpen_ball Metric.isBounded_ball
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ zero_le_one (NondivParabolicOp.heatOp Ω 1)
    (fun _ _ _ _ ↦ NondivParabolicOp.heatOp_c Ω 1 _ _)
    (u := fun y s ↦ ‖y‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * s) ?_ ?_ ?_ ?_
  · exact (((continuous_norm.pow 2).comp continuous_fst).add
      (continuous_const.mul continuous_snd)).continuousOn
  · intro x t _
    exact ((contDiff_norm_sq ℝ).contDiffAt).add contDiffAt_const
  · intro x t _
    exact (differentiableAt_const _).add (differentiableAt_id.const_mul _)
  · intro x t _
    exact (heatOp_apply_norm_sq_add_two_card_mul Ω 1 x t).le

end Witnesses

end PDE.MaxPrinciple
