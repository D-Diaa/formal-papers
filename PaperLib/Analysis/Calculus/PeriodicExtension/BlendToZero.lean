/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Blend-to-Zero Operators, Smooth Step Functions, and Trigonometric B-Functions

This module develops the one-dimensional blending infrastructure for smooth periodic extensions:
functions with flat ends of order `n`, (symmetric) smooth step functions, leftward blend-to-zero
operators, `C^n`-transition functions, and two-sided Hermite blends, together with two canonical
families of symmetric smooth step functions (`Real.smoothTransition` for every order `n`, and the
finite-harmonic trigonometric B-functions `trigStepFun m` of order `2 * m + 1`).

## Main declarations

* `PaperLib.PeriodicExtension.HasFlatEndsOn`, `PaperLib.PeriodicExtension.IsSmoothStepFun`,
  `PaperLib.PeriodicExtension.IsSymmetricSmoothStepFun`: flat-ended functions and (symmetric)
  smooth step functions on `[0, 1]`.
* `PaperLib.PeriodicExtension.IsLeftwardBlendToZeroOp`,
  `PaperLib.PeriodicExtension.IsContDiffTransitionOn`: abstract leftward blend-to-zero operators
  and `C^n`-transition functions on `[a₀, b₀]`.
* `PaperLib.PeriodicExtension.unitRescale`, `PaperLib.PeriodicExtension.leftwardBlendOp`,
  `PaperLib.PeriodicExtension.leftwardBlendOpLinearMap`,
  `PaperLib.PeriodicExtension.blendTransition`, `PaperLib.PeriodicExtension.twoSidedBlend`:
  affine rescaling, step-induced linear blend-to-zero operators, direct convex transitions, and
  two-sided Hermite blends.
* `PaperLib.PeriodicExtension.iteratedDerivWithin_comp_unitRescale`: chain rule for iterated
  derivatives under `unitRescale`.
* `PaperLib.PeriodicExtension.isLeftwardBlendToZeroOp_leftwardBlendOp`,
  `PaperLib.PeriodicExtension.isLeftwardBlendToZeroOp_leftwardBlendOp_self`: step-induced
  blend-to-zero operator theorem and exact-order specialization.
* `PaperLib.PeriodicExtension.quadStepFun`,
  `PaperLib.PeriodicExtension.isSymmetricSmoothStepFun_quadStepFun`,
  `PaperLib.PeriodicExtension.not_contDiffOn_two_quadStepFun`,
  `PaperLib.PeriodicExtension.not_isLeftwardBlendToZeroOp_quadStepFun`: sharpness counterexample
  for the `C^q` regularity requirement when `n = 1 < 2 = q`.
* `PaperLib.PeriodicExtension.isContDiffTransitionOn_of_blendOp`,
  `PaperLib.PeriodicExtension.isContDiffTransitionOn_blendTransition`: `C^n`-transition
  construction from blend-to-zero operators and from smooth step functions.
* `PaperLib.PeriodicExtension.contDiffOn_twoSidedBlend`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_twoSidedBlend_endpoints`: regularity and
  endpoint derivatives of two-sided Hermite blends.
* `PaperLib.PeriodicExtension.isSymmetricSmoothStepFun_smoothTransition`:
  `Real.smoothTransition` is a symmetric smooth step function of every order `n : ℕ`.
* `PaperLib.PeriodicExtension.trigStepCoeff`, `PaperLib.PeriodicExtension.trigStepNorm`,
  `PaperLib.PeriodicExtension.trigStepFun`, `PaperLib.PeriodicExtension.sin_pow_odd_eq_sum`,
  `PaperLib.PeriodicExtension.neg_one_pow_mul_trigStepNorm_pos`,
  `PaperLib.PeriodicExtension.trigStepNorm_ne_zero`,
  `PaperLib.PeriodicExtension.hasDerivAt_trigStepFun`,
  `PaperLib.PeriodicExtension.contDiff_trigStepFun`,
  `PaperLib.PeriodicExtension.isSymmetricSmoothStepFun_trigStepFun`: explicit trigonometric
  B-functions of odd order `2 * m + 1`.
* `PaperLib.PeriodicExtension.not_isSmoothStepFun_id`: negative non-vacuity witness showing the
  identity function fails `IsSmoothStepFun 1`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff BigOperators Pointwise

namespace PaperLib.PeriodicExtension

/-! ### 1. Core Predicates and Operators -/

section CoreDefs

/-- A function `σ : ℝ → ℝ` has flat ends of order `n` on `[a, b]` if it is `C^n` on `[a, b]`
and its derivatives within `[a, b]` of orders `1 ≤ k ≤ n` vanish at both endpoints `a` and `b`. -/
def HasFlatEndsOn (n : ℕ) (a b : ℝ) (σ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n σ (Set.Icc a b) ∧
    ∀ k, 1 ≤ k → k ≤ n →
      iteratedDerivWithin k σ (Set.Icc a b) a = 0 ∧
        iteratedDerivWithin k σ (Set.Icc a b) b = 0

@[grind =]
theorem hasFlatEndsOn_iff (n : ℕ) (a b : ℝ) (σ : ℝ → ℝ) :
    HasFlatEndsOn n a b σ ↔
      ContDiffOn ℝ n σ (Set.Icc a b) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          iteratedDerivWithin k σ (Set.Icc a b) a = 0 ∧
            iteratedDerivWithin k σ (Set.Icc a b) b = 0 :=
  Iff.rfl

/-- Flat ends of order `n` descend to any lower order `m ≤ n`. -/
theorem HasFlatEndsOn.of_le {m n : ℕ} {a b : ℝ} {σ : ℝ → ℝ}
    (h : HasFlatEndsOn n a b σ) (hmn : m ≤ n) : HasFlatEndsOn m a b σ :=
  ⟨h.1.of_le (by exact_mod_cast hmn), fun k hk1 hkm ↦ h.2 k hk1 (hkm.trans hmn)⟩

/-- A smooth step function of order `n` on `[0, 1]` is a strictly increasing function on `[0, 1]`
with flat ends of order `n`, `σ 0 = 0`, and `σ 1 = 1`. -/
def IsSmoothStepFun (n : ℕ) (σ : ℝ → ℝ) : Prop :=
  HasFlatEndsOn n 0 1 σ ∧ StrictMonoOn σ (Set.Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = 1

@[grind =]
theorem isSmoothStepFun_iff (n : ℕ) (σ : ℝ → ℝ) :
    IsSmoothStepFun n σ ↔
      HasFlatEndsOn n 0 1 σ ∧ StrictMonoOn σ (Set.Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = 1 :=
  Iff.rfl

/-- A smooth step function of order `n` is also a smooth step function of any lower order
`m ≤ n`. -/
theorem IsSmoothStepFun.of_le {m n : ℕ} {σ : ℝ → ℝ}
    (h : IsSmoothStepFun n σ) (hmn : m ≤ n) : IsSmoothStepFun m σ :=
  ⟨h.1.of_le hmn, h.2⟩

/-- A smooth step function maps `[0, 1]` into `[0, 1]`. -/
theorem IsSmoothStepFun.mem_Icc {n : ℕ} {σ : ℝ → ℝ} (h : IsSmoothStepFun n σ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : σ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono : MonotoneOn σ (Set.Icc (0 : ℝ) 1) := h.2.1.monotoneOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨h.2.2.1 ▸ hmono h0 hx hx.1, h.2.2.2 ▸ hmono hx h1 hx.2⟩

/-- A symmetric smooth step function of order `n` is a smooth step function on `[0, 1]` satisfying
point symmetry `σ x + σ (1 - x) = 1` about `(1 / 2, 1 / 2)` for all `x ∈ [0, 1]`. -/
def IsSymmetricSmoothStepFun (n : ℕ) (σ : ℝ → ℝ) : Prop :=
  IsSmoothStepFun n σ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, σ x + σ (1 - x) = 1

@[grind =]
theorem isSymmetricSmoothStepFun_iff (n : ℕ) (σ : ℝ → ℝ) :
    IsSymmetricSmoothStepFun n σ ↔
      IsSmoothStepFun n σ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, σ x + σ (1 - x) = 1 :=
  Iff.rfl

/-- A symmetric smooth step function of order `n` is symmetric of any lower order `m ≤ n`. -/
theorem IsSymmetricSmoothStepFun.of_le {m n : ℕ} {σ : ℝ → ℝ}
    (h : IsSymmetricSmoothStepFun n σ) (hmn : m ≤ n) : IsSymmetricSmoothStepFun m σ :=
  ⟨h.1.of_le hmn, h.2⟩

/-- Reflection identity `σ (1 - x) = 1 - σ x` for a symmetric smooth step function on `[0, 1]`. -/
theorem IsSymmetricSmoothStepFun.one_sub_eq {n : ℕ} {σ : ℝ → ℝ}
    (h : IsSymmetricSmoothStepFun n σ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    σ (1 - x) = 1 - σ x := by
  linarith [h.2 x hx]

/-- Midpoint evaluation `σ (1 / 2) = 1 / 2` for a symmetric smooth step function. -/
theorem IsSymmetricSmoothStepFun.half {n : ℕ} {σ : ℝ → ℝ}
    (h : IsSymmetricSmoothStepFun n σ) : σ (1 / 2) = 1 / 2 := by
  have hsym := h.2 (1 / 2) (by constructor <;> norm_num)
  norm_num at hsym
  linarith

/-- An operator `B : (ℝ → ℝ) → (ℝ → ℝ)` is a leftward blend-to-zero operator of order `n` on
`C^q([a₀, b₀])` if it maps `C^q([a₀, b₀])` into `C^q([a₀, b₀])`, annihilates all derivatives of
order `k ≤ n` at `a₀`, and preserves all derivatives of order `k ≤ n` at `b₀`. -/
def IsLeftwardBlendToZeroOp (n q : ℕ) (a₀ b₀ : ℝ) (B : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ φ, ContDiffOn ℝ q φ (Set.Icc a₀ b₀) →
    ContDiffOn ℝ q (B φ) (Set.Icc a₀ b₀) ∧
      ∀ k ≤ n,
        iteratedDerivWithin k (B φ) (Set.Icc a₀ b₀) a₀ = 0 ∧
          iteratedDerivWithin k (B φ) (Set.Icc a₀ b₀) b₀ =
            iteratedDerivWithin k φ (Set.Icc a₀ b₀) b₀

@[grind =]
theorem isLeftwardBlendToZeroOp_iff (n q : ℕ) (a₀ b₀ : ℝ) (B : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsLeftwardBlendToZeroOp n q a₀ b₀ B ↔
      ∀ φ, ContDiffOn ℝ q φ (Set.Icc a₀ b₀) →
        ContDiffOn ℝ q (B φ) (Set.Icc a₀ b₀) ∧
          ∀ k ≤ n,
            iteratedDerivWithin k (B φ) (Set.Icc a₀ b₀) a₀ = 0 ∧
              iteratedDerivWithin k (B φ) (Set.Icc a₀ b₀) b₀ =
                iteratedDerivWithin k φ (Set.Icc a₀ b₀) b₀ :=
  Iff.rfl

/-- A function `h₀ : ℝ → ℝ` is a `C^n`-transition function from `f` to `g` on `[a₀, b₀]` if
`h₀` is `C^n` on `[a₀, b₀]` and matches all derivatives of order `k ≤ n` with `f` at `a₀` and
with `g` at `b₀`. -/
def IsContDiffTransitionOn (n : ℕ) (a₀ b₀ : ℝ) (f g h₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n h₀ (Set.Icc a₀ b₀) ∧
    ∀ k ≤ n,
      iteratedDerivWithin k h₀ (Set.Icc a₀ b₀) a₀ = iteratedDerivWithin k f (Set.Icc a₀ b₀) a₀ ∧
        iteratedDerivWithin k h₀ (Set.Icc a₀ b₀) b₀ = iteratedDerivWithin k g (Set.Icc a₀ b₀) b₀

@[grind =]
theorem isContDiffTransitionOn_iff (n : ℕ) (a₀ b₀ : ℝ) (f g h₀ : ℝ → ℝ) :
    IsContDiffTransitionOn n a₀ b₀ f g h₀ ↔
      ContDiffOn ℝ n h₀ (Set.Icc a₀ b₀) ∧
        ∀ k ≤ n,
          iteratedDerivWithin k h₀ (Set.Icc a₀ b₀) a₀ =
            iteratedDerivWithin k f (Set.Icc a₀ b₀) a₀ ∧
            iteratedDerivWithin k h₀ (Set.Icc a₀ b₀) b₀ =
              iteratedDerivWithin k g (Set.Icc a₀ b₀) b₀ :=
  Iff.rfl

/-- Affine rescaling mapping `[a₀, b₀]` onto `[0, 1]`. -/
def unitRescale (a₀ b₀ x : ℝ) : ℝ :=
  (x - a₀) / (b₀ - a₀)

theorem unitRescale_def (a₀ b₀ : ℝ) :
    unitRescale a₀ b₀ = fun x ↦ (x - a₀) / (b₀ - a₀) := by
  rfl

@[simp, grind =]
theorem unitRescale_apply (a₀ b₀ x : ℝ) :
    unitRescale a₀ b₀ x = (x - a₀) / (b₀ - a₀) := by
  rfl

/-- Endpoint value `unitRescale a₀ b₀ a₀ = 0`. -/
theorem unitRescale_left (a₀ b₀ : ℝ) : unitRescale a₀ b₀ a₀ = 0 := by
  simp only [unitRescale_apply, sub_self, zero_div]

/-- Endpoint value `unitRescale a₀ b₀ b₀ = 1` when `a₀ ≠ b₀`. -/
theorem unitRescale_right {a₀ b₀ : ℝ} (h : a₀ ≠ b₀) : unitRescale a₀ b₀ b₀ = 1 := by
  simp only [unitRescale_apply, div_self (sub_ne_zero.mpr h.symm)]

/-- `unitRescale a₀ b₀` maps `[a₀, b₀]` into `[0, 1]` whenever `a₀ < b₀`. -/
theorem mapsTo_unitRescale_Icc {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    Set.MapsTo (unitRescale a₀ b₀) (Set.Icc a₀ b₀) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hpos : 0 < b₀ - a₀ := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 a₀)⟩

/-- Leftward blend-to-zero operator induced by a step function `σ` on `[a₀, b₀]`. -/
def leftwardBlendOp (a₀ b₀ : ℝ) (σ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ (unitRescale a₀ b₀ x) * φ x

theorem leftwardBlendOp_def (a₀ b₀ : ℝ) (σ φ : ℝ → ℝ) :
    leftwardBlendOp a₀ b₀ σ φ = fun x ↦ σ (unitRescale a₀ b₀ x) * φ x := by
  rfl

@[simp, grind =]
theorem leftwardBlendOp_apply (a₀ b₀ : ℝ) (σ φ : ℝ → ℝ) (x : ℝ) :
    leftwardBlendOp a₀ b₀ σ φ x = σ (unitRescale a₀ b₀ x) * φ x := by
  rfl

/-- Additivity of `leftwardBlendOp a₀ b₀ σ`. -/
theorem leftwardBlendOp_add (a₀ b₀ : ℝ) (σ φ ψ : ℝ → ℝ) :
    leftwardBlendOp a₀ b₀ σ (φ + ψ) =
      leftwardBlendOp a₀ b₀ σ φ + leftwardBlendOp a₀ b₀ σ ψ := by
  ext x
  simp [mul_add]

/-- Scalar homogeneity of `leftwardBlendOp a₀ b₀ σ`. -/
theorem leftwardBlendOp_smul (a₀ b₀ : ℝ) (σ : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    leftwardBlendOp a₀ b₀ σ (c • φ) = c • leftwardBlendOp a₀ b₀ σ φ := by
  ext x
  simp [mul_left_comm]

/-- Annihilation of zero by `leftwardBlendOp a₀ b₀ σ`. -/
@[simp]
theorem leftwardBlendOp_zero (a₀ b₀ : ℝ) (σ : ℝ → ℝ) :
    leftwardBlendOp a₀ b₀ σ 0 = 0 := by
  ext x
  simp

/-- `leftwardBlendOp a₀ b₀ σ` bundled as an `ℝ`-linear map `(ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)`. -/
def leftwardBlendOpLinearMap (a₀ b₀ : ℝ) (σ : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := leftwardBlendOp a₀ b₀ σ
  map_add' := leftwardBlendOp_add a₀ b₀ σ
  map_smul' := leftwardBlendOp_smul a₀ b₀ σ

@[simp, grind =]
theorem leftwardBlendOpLinearMap_apply (a₀ b₀ : ℝ) (σ φ : ℝ → ℝ) :
    leftwardBlendOpLinearMap a₀ b₀ σ φ = leftwardBlendOp a₀ b₀ σ φ := by
  rfl

/-- Direct convex transition from `f` to `g` on `[a₀, b₀]` using a step function `σ`. -/
def blendTransition (a₀ b₀ : ℝ) (σ f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - σ (unitRescale a₀ b₀ x)) * f x + σ (unitRescale a₀ b₀ x) * g x

theorem blendTransition_def (a₀ b₀ : ℝ) (σ f g : ℝ → ℝ) :
    blendTransition a₀ b₀ σ f g =
      fun x ↦ (1 - σ (unitRescale a₀ b₀ x)) * f x + σ (unitRescale a₀ b₀ x) * g x := by
  rfl

@[simp, grind =]
theorem blendTransition_apply (a₀ b₀ : ℝ) (σ f g : ℝ → ℝ) (x : ℝ) :
    blendTransition a₀ b₀ σ f g x =
      (1 - σ (unitRescale a₀ b₀ x)) * f x + σ (unitRescale a₀ b₀ x) * g x := by
  rfl

/-- Decomposition of `blendTransition` into `(f - B f) + B g`. -/
theorem blendTransition_eq_sub_add (a₀ b₀ : ℝ) (σ f g : ℝ → ℝ) :
    blendTransition a₀ b₀ σ f g =
      (f - leftwardBlendOp a₀ b₀ σ f) + leftwardBlendOp a₀ b₀ σ g := by
  ext x
  simp only [blendTransition_apply, Pi.add_apply, Pi.sub_apply, leftwardBlendOp_apply]
  ring

/-- Two-sided Hermite blend on `[b, b + ℓ]` transitioning from `fR` at `b` to the shifted left
profile `x ↦ fL (x + a - b - ℓ)` at `b + ℓ`. -/
def twoSidedBlend (a b ℓ : ℝ) (σ fL fR : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - σ ((x - b) / ℓ)) * fR x + σ ((x - b) / ℓ) * fL (x + a - b - ℓ)

theorem twoSidedBlend_def (a b ℓ : ℝ) (σ fL fR : ℝ → ℝ) :
    twoSidedBlend a b ℓ σ fL fR =
      fun x ↦ (1 - σ ((x - b) / ℓ)) * fR x + σ ((x - b) / ℓ) * fL (x + a - b - ℓ) := by
  rfl

@[simp, grind =]
theorem twoSidedBlend_apply (a b ℓ : ℝ) (σ fL fR : ℝ → ℝ) (x : ℝ) :
    twoSidedBlend a b ℓ σ fL fR x =
      (1 - σ ((x - b) / ℓ)) * fR x + σ ((x - b) / ℓ) * fL (x + a - b - ℓ) := by
  rfl

end CoreDefs

/-! ### 2. Affine Chain Rule, Step-Induced Blend-to-Zero Operators, and Transitions -/

section BlendingTheorems

/-- Iterated derivative of a composition with `unitRescale a₀ b₀` on `[a₀, b₀]`. -/
theorem iteratedDerivWithin_comp_unitRescale {a₀ b₀ : ℝ} (hab : a₀ < b₀) {k : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ k σ (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc a₀ b₀) :
    iteratedDerivWithin k (fun t ↦ σ (unitRescale a₀ b₀ t)) (Set.Icc a₀ b₀) x =
      (b₀ - a₀)⁻¹ ^ k * iteratedDerivWithin k σ (Set.Icc (0 : ℝ) 1) (unitRescale a₀ b₀ x) := by
  have hmaps := mapsTo_unitRescale_Icc hab
  have huniq := uniqueDiffOn_Icc hab
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hσ' : ContDiffOn ℝ k σ (Set.Icc (0 : ℝ) 1) := hσ.of_le (by exact_mod_cast Nat.le_succ k)
    have hEq : Set.EqOn
        (iteratedDerivWithin k (fun t ↦ σ (unitRescale a₀ b₀ t)) (Set.Icc a₀ b₀))
        (fun t ↦ (b₀ - a₀)⁻¹ ^ k *
          iteratedDerivWithin k σ (Set.Icc (0 : ℝ) 1) (unitRescale a₀ b₀ t))
        (Set.Icc a₀ b₀) := fun t ht ↦ ih hσ' ht
    have hdiff_σ := hσ.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k)
      uniqueDiffOn_Icc_zero_one _ (hmaps hx)
    have hlin_x : HasDerivAt (unitRescale a₀ b₀) (b₀ - a₀)⁻¹ x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - a₀) / (b₀ - a₀)) (1 / (b₀ - a₀)) x :=
        ((hasDerivAt_id x).sub_const a₀).div_const (b₀ - a₀)
      simpa only [unitRescale_def, one_div] using h1
    have hcomp_deriv : HasDerivWithinAt
        (fun t ↦ iteratedDerivWithin k σ (Set.Icc (0 : ℝ) 1) (unitRescale a₀ b₀ t))
        (derivWithin (iteratedDerivWithin k σ (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (unitRescale a₀ b₀ x) * (b₀ - a₀)⁻¹)
        (Set.Icc a₀ b₀) x :=
      hdiff_σ.hasDerivWithinAt.comp x hlin_x.hasDerivWithinAt hmaps
    have hmul_deriv := hcomp_deriv.const_mul ((b₀ - a₀)⁻¹ ^ k)
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (ih hσ' hx),
      hmul_deriv.derivWithin (huniq x hx), iteratedDerivWithin_succ, pow_succ]
    ring

/-- A smooth step function `σ` of order `n` that is `C^q` on `[0, 1]` (`n ≤ q`) induces a leftward
blend-to-zero operator of order `n` on `C^q([a₀, b₀])`. -/
theorem isLeftwardBlendToZeroOp_leftwardBlendOp {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {n q : ℕ} (hnq : n ≤ q) {σ : ℝ → ℝ}
    (hstep : IsSmoothStepFun n σ) (hσq : ContDiffOn ℝ q σ (Set.Icc (0 : ℝ) 1)) :
    IsLeftwardBlendToZeroOp n q a₀ b₀ (leftwardBlendOp a₀ b₀ σ) := by
  intro φ hφ
  have hres : ContDiffOn ℝ q (unitRescale a₀ b₀) (Set.Icc a₀ b₀) :=
    ((contDiff_id.sub contDiff_const).div_const (b₀ - a₀)).contDiffOn
  have hw : ContDiffOn ℝ q (fun x ↦ σ (unitRescale a₀ b₀ x)) (Set.Icc a₀ b₀) :=
    hσq.comp hres (mapsTo_unitRescale_Icc hab)
  refine ⟨hw.mul hφ, fun k hkn ↦ ?_⟩
  have hkq : k ≤ q := hkn.trans hnq
  have huniq := uniqueDiffOn_Icc hab
  have ha₀ : a₀ ∈ Set.Icc a₀ b₀ := ⟨le_rfl, hab.le⟩
  have hb₀ : b₀ ∈ Set.Icc a₀ b₀ := ⟨hab.le, le_rfl⟩
  have hw_k : ContDiffOn ℝ k (fun x ↦ σ (unitRescale a₀ b₀ x)) (Set.Icc a₀ b₀) :=
    hw.of_le (by exact_mod_cast hkq)
  have hφ_k : ContDiffOn ℝ k φ (Set.Icc a₀ b₀) := hφ.of_le (by exact_mod_cast hkq)
  have hσ_k : ∀ i ≤ k, ContDiffOn ℝ i σ (Set.Icc (0 : ℝ) 1) :=
    fun i hik ↦ hσq.of_le (by exact_mod_cast (hik.trans hkq))
  have hmul_eq : leftwardBlendOp a₀ b₀ σ φ = (fun x ↦ σ (unitRescale a₀ b₀ x)) * φ := rfl
  constructor
  · rw [hmul_eq, iteratedDerivWithin_mul ha₀ huniq (hw_k a₀ ha₀) (hφ_k a₀ ha₀)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedDerivWithin_comp_unitRescale hab (hσ_k i hik) ha₀, unitRescale_left]
    have hzero : iteratedDerivWithin i σ (Set.Icc (0 : ℝ) 1) 0 = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simpa using hstep.2.2.1
      · exact (hstep.1.2 i hipos (hik.trans hkn)).1
    simp [hzero]
  · rw [hmul_eq, iteratedDerivWithin_mul hb₀ huniq (hw_k b₀ hb₀) (hφ_k b₀ hb₀)]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDerivWithin_zero,
        unitRescale_right hab.ne, hstep.2.2.2, one_mul, Nat.sub_zero]
    · intro i hi hi0
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [iteratedDerivWithin_comp_unitRescale hab (hσ_k i hik) hb₀,
        unitRescale_right hab.ne, (hstep.1.2 i (Nat.pos_of_ne_zero hi0) (hik.trans hkn)).2]
      simp
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0

/-- Exact-order (`q = n`) specialization of `isLeftwardBlendToZeroOp_leftwardBlendOp`, requiring
only `IsSmoothStepFun n σ`. -/
theorem isLeftwardBlendToZeroOp_leftwardBlendOp_self {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {n : ℕ} {σ : ℝ → ℝ} (hstep : IsSmoothStepFun n σ) :
    IsLeftwardBlendToZeroOp n n a₀ b₀ (leftwardBlendOp a₀ b₀ σ) :=
  isLeftwardBlendToZeroOp_leftwardBlendOp hab le_rfl hstep hstep.1.1

/-- Piecewise quadratic spline step function on `[0, 1]`, witnessing sharpness of the `C^q`
hypothesis in `isLeftwardBlendToZeroOp_leftwardBlendOp` when `n = 1 < 2 = q`. -/
def quadStepFun (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 2 * x ^ 2 else 1 - 2 * (1 - x) ^ 2

theorem quadStepFun_def :
    quadStepFun = fun x ↦ if x ≤ 1 / 2 then 2 * x ^ 2 else 1 - 2 * (1 - x) ^ 2 := by
  rfl

@[simp, grind =]
theorem quadStepFun_apply (x : ℝ) :
    quadStepFun x = if x ≤ 1 / 2 then 2 * x ^ 2 else 1 - 2 * (1 - x) ^ 2 := by
  rfl

private def quadStepDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 4 * x else 4 * (1 - x)

private theorem hasDerivAt_quadStepFun (x : ℝ) :
    HasDerivAt quadStepFun (quadStepDeriv x) x := by
  have hd1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * y) y := fun y ↦ by
    convert ((hasDerivAt_pow 2 y).const_mul (2 : ℝ)) using 1; ring
  have hd2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - 2 * (1 - t) ^ 2) (4 * (1 - y)) y := fun y ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 1
    refine (((hsub.fun_pow 2).const_mul (2 : ℝ)).const_sub 1).congr_deriv ?_
    ring
  rcases lt_trichotomy x (1 / 2 : ℝ) with hx | rfl | hx
  · rw [quadStepDeriv, ite_eq_left hx.le]
    refine (hd1 x).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    rw [quadStepFun_apply, ite_eq_left ht.le]
  · have hleft : HasDerivWithinAt quadStepFun 2 (Set.Iic (1 / 2 : ℝ)) (1 / 2) := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 2 * t ^ 2) 2 (Set.Iic (1 / 2 : ℝ)) (1 / 2) := by
        convert (hd1 (1 / 2)).hasDerivWithinAt using 1
        norm_num
      exact hd.congr (fun t ht ↦ by rw [quadStepFun_apply, ite_eq_left (Set.mem_Iic.mp ht)])
        (by rw [quadStepFun_apply, ite_eq_left le_rfl])
    have hright : HasDerivWithinAt quadStepFun 2 (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 - 2 * (1 - t) ^ 2) 2
          (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
        convert (hd2 (1 / 2)).hasDerivWithinAt using 1
        norm_num
      refine hd.congr (fun t ht ↦ ?_) (by rw [quadStepFun_apply, ite_eq_left le_rfl]; norm_num)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
      · rw [quadStepFun_apply, ite_eq_left le_rfl]; norm_num
      · rw [quadStepFun_apply, ite_eq_right (not_le.mpr hlt)]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    rw [quadStepDeriv, ite_eq_left le_rfl, show (4 : ℝ) * (1 / 2) = 2 by norm_num]
    exact hunion.hasDerivAt Filter.univ_mem
  · rw [quadStepDeriv, ite_eq_right (not_le.mpr hx)]
    refine (hd2 x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [quadStepFun_apply, ite_eq_right (not_le.mpr ht)]

private theorem continuous_quadStepDeriv : Continuous quadStepDeriv := by
  have heq : quadStepDeriv = fun x : ℝ ↦ min (4 * x) (4 * (1 - x)) := by
    ext x; simp only [quadStepDeriv]; split_ifs <;> [exact (min_eq_left (by linarith)).symm;
      exact (min_eq_right (by linarith)).symm]
  rw [heq]
  exact (continuous_const.mul continuous_id).min
    (continuous_const.mul (continuous_const.sub continuous_id))

/-- `quadStepFun` is a symmetric smooth step function of order `1`. -/
theorem isSymmetricSmoothStepFun_quadStepFun : IsSymmetricSmoothStepFun 1 quadStepFun := by
  have hdiff : Differentiable ℝ quadStepFun := fun x ↦ (hasDerivAt_quadStepFun x).differentiableAt
  have hderiv : deriv quadStepFun = quadStepDeriv :=
    funext fun x ↦ (hasDerivAt_quadStepFun x).deriv
  have hc1 : ContDiff ℝ 1 quadStepFun :=
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv ▸ continuous_quadStepDeriv⟩
  refine ⟨⟨⟨hc1.contDiffOn, ?_⟩, ?_, by simp [quadStepFun], by simp [quadStepFun]; norm_num⟩, ?_⟩
  · intro k hk1 hkle
    obtain rfl : k = 1 := le_antisymm hkle hk1
    constructor
    · rw [iteratedDerivWithin_one, (hasDerivAt_quadStepFun 0).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)]
      simp [quadStepDeriv]
    · rw [iteratedDerivWithin_one, (hasDerivAt_quadStepFun 1).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one, le_rfl⟩)]
      simp [quadStepDeriv]; norm_num
  · refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hderiv, quadStepDeriv]
    split_ifs <;> linarith [hx.1, hx.2]
  · intro x _
    simp only [quadStepFun]
    split_ifs with h1 h2 h3
    · have hx : x = 1 / 2 := by linarith
      subst hx; norm_num
    · ring
    · ring
    · linarith

/-- `quadStepFun` is not `C^2` on `[0, 1]`: its first derivative has left slope `4` and right
slope `-4` at `x = 1 / 2`. -/
theorem not_contDiffOn_two_quadStepFun : ¬ ContDiffOn ℝ 2 quadStepFun (Set.Icc (0 : ℝ) 1) := by
  intro hc2
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdiff1 : DifferentiableWithinAt ℝ (derivWithin quadStepFun (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1) (1 / 2) := by
    simpa [iteratedDerivWithin_one] using hc2.differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) uniqueDiffOn_Icc_zero_one (1 / 2) hmem
  have hEq : Set.EqOn quadStepDeriv (derivWithin quadStepFun (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1) := fun x hx ↦
    ((hasDerivAt_quadStepFun x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one x hx)).symm
  set d : ℝ := derivWithin quadStepDeriv (Set.Icc (0 : ℝ) 1) (1 / 2)
  have hd : HasDerivWithinAt quadStepDeriv d (Set.Icc (0 : ℝ) 1) (1 / 2) :=
    (hdiff1.congr hEq (hEq hmem)).hasDerivWithinAt
  have hleft : HasDerivWithinAt quadStepDeriv 4 (Set.Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    (by simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (4 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 4 * t) 4 (1 / 2)).hasDerivWithinAt.congr
      (fun t ht ↦ by rw [quadStepDeriv, ite_eq_left ht.2])
      (by rw [quadStepDeriv, ite_eq_left le_rfl])
  have hright : HasDerivWithinAt quadStepDeriv (-4) (Set.Icc (1 / 2 : ℝ) 1) (1 / 2) := by
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * (1 - t)) (-4) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).const_mul (4 : ℝ)
    refine h4.hasDerivWithinAt.congr (fun t ht ↦ ?_)
      (by rw [quadStepDeriv, ite_eq_left le_rfl]; norm_num)
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rw [quadStepDeriv, ite_eq_left le_rfl]; norm_num
    · rw [quadStepDeriv, ite_eq_right (not_le.mpr hlt)]
  have huniqL := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) ⟨by norm_num, le_rfl⟩
  have huniqR := uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) ⟨le_rfl, by norm_num⟩
  have h4 : d = 4 :=
    ((hd.mono (Set.Icc_subset_Icc_right (by norm_num))).derivWithin huniqL).symm.trans
      (hleft.derivWithin huniqL)
  have hm4 : d = -4 :=
    ((hd.mono (Set.Icc_subset_Icc_left (by norm_num))).derivWithin huniqR).symm.trans
      (hright.derivWithin huniqR)
  linarith

/-- Sharpness counterexample: `leftwardBlendOp 0 1 quadStepFun` is not a leftward blend-to-zero
operator on `C^2([0, 1])` despite `quadStepFun` being a smooth step function of order `1`. -/
theorem not_isLeftwardBlendToZeroOp_quadStepFun :
    ¬ IsLeftwardBlendToZeroOp 1 2 0 1 (leftwardBlendOp 0 1 quadStepFun) := by
  intro hB
  have hc2 := (hB (fun _ ↦ 1) contDiffOn_const).1
  have heq : leftwardBlendOp 0 1 quadStepFun (fun _ ↦ 1) = quadStepFun := by
    ext x; simp [leftwardBlendOp, unitRescale]
  exact not_contDiffOn_two_quadStepFun (heq ▸ hc2)

/-- Every leftward blend-to-zero operator `B` of order `n` on `C^q([a₀, b₀])` (`n ≤ q`) produces a
`C^n`-transition function `(f - B f) + B g` from `f` to `g` on `[a₀, b₀]`. -/
theorem isContDiffTransitionOn_of_blendOp {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {n q : ℕ} (hnq : n ≤ q) {B : (ℝ → ℝ) → (ℝ → ℝ)}
    (hB : IsLeftwardBlendToZeroOp n q a₀ b₀ B)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ q f (Set.Icc a₀ b₀))
    (hg : ContDiffOn ℝ q g (Set.Icc a₀ b₀)) :
    IsContDiffTransitionOn n a₀ b₀ f g ((f - B f) + B g) := by
  have hBf := hB f hf
  have hBg := hB g hg
  have huniq := uniqueDiffOn_Icc hab
  have ha₀ : a₀ ∈ Set.Icc a₀ b₀ := ⟨le_rfl, hab.le⟩
  have hb₀ : b₀ ∈ Set.Icc a₀ b₀ := ⟨hab.le, le_rfl⟩
  have hsub_q := hf.sub hBf.1
  refine ⟨(hsub_q.add hBg.1).of_le (by exact_mod_cast hnq), fun k hkn ↦ ?_⟩
  have hkq : k ≤ q := hkn.trans hnq
  have hf_k : ContDiffOn ℝ k f (Set.Icc a₀ b₀) := hf.of_le (by exact_mod_cast hkq)
  have hBf_k : ContDiffOn ℝ k (B f) (Set.Icc a₀ b₀) := hBf.1.of_le (by exact_mod_cast hkq)
  have hBg_k : ContDiffOn ℝ k (B g) (Set.Icc a₀ b₀) := hBg.1.of_le (by exact_mod_cast hkq)
  have hsub_k : ContDiffOn ℝ k (f - B f) (Set.Icc a₀ b₀) := hsub_q.of_le (by exact_mod_cast hkq)
  constructor
  · rw [iteratedDerivWithin_add ha₀ huniq (hsub_k a₀ ha₀) (hBg_k a₀ ha₀),
      iteratedDerivWithin_sub ha₀ huniq (hf_k a₀ ha₀) (hBf_k a₀ ha₀),
      (hBf.2 k hkn).1, (hBg.2 k hkn).1]
    ring
  · rw [iteratedDerivWithin_add hb₀ huniq (hsub_k b₀ hb₀) (hBg_k b₀ hb₀),
      iteratedDerivWithin_sub hb₀ huniq (hf_k b₀ hb₀) (hBf_k b₀ hb₀),
      (hBf.2 k hkn).2, (hBg.2 k hkn).2]
    ring

/-- Direct transition theorem for `blendTransition a₀ b₀ σ f g`. -/
theorem isContDiffTransitionOn_blendTransition {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {n : ℕ} {σ f g : ℝ → ℝ}
    (hstep : IsSmoothStepFun n σ)
    (hf : ContDiffOn ℝ n f (Set.Icc a₀ b₀))
    (hg : ContDiffOn ℝ n g (Set.Icc a₀ b₀)) :
    IsContDiffTransitionOn n a₀ b₀ f g (blendTransition a₀ b₀ σ f g) := by
  rw [blendTransition_eq_sub_add]
  exact isContDiffTransitionOn_of_blendOp hab le_rfl
    (isLeftwardBlendToZeroOp_leftwardBlendOp_self hab hstep) hf hg

private theorem twoSidedBlend_eq_blendTransition (a b ℓ : ℝ) (σ fL fR : ℝ → ℝ) :
    twoSidedBlend a b ℓ σ fL fR =
      blendTransition b (b + ℓ) σ fR (fun x ↦ fL (x + (a - b - ℓ))) := by
  ext x
  simp only [twoSidedBlend_apply, blendTransition_apply, unitRescale_apply,
    show b + ℓ - b = ℓ by ring, show x + a - b - ℓ = x + (a - b - ℓ) by ring]

private theorem contDiffOn_shift_left {a b ℓ : ℝ} {n : ℕ} {fL : ℝ → ℝ}
    (hfL : ContDiffOn ℝ n fL (Set.Icc (a - ℓ) a)) :
    ContDiffOn ℝ n (fun x : ℝ ↦ fL (x + (a - b - ℓ))) (Set.Icc b (b + ℓ)) :=
  hfL.comp (contDiff_id.add contDiff_const).contDiffOn
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Regularity of the two-sided Hermite blend `twoSidedBlend a b ℓ σ fL fR` on `[b, b + ℓ]`. -/
theorem contDiffOn_twoSidedBlend {a b ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} {σ fL fR : ℝ → ℝ}
    (hstep : IsSmoothStepFun n σ)
    (hfL : ContDiffOn ℝ n fL (Set.Icc (a - ℓ) a))
    (hfR : ContDiffOn ℝ n fR (Set.Icc b (b + ℓ))) :
    ContDiffOn ℝ n (twoSidedBlend a b ℓ σ fL fR) (Set.Icc b (b + ℓ)) := by
  rw [twoSidedBlend_eq_blendTransition]
  exact (isContDiffTransitionOn_blendTransition (by linarith) hstep hfR
    (contDiffOn_shift_left hfL)).1

/-- Endpoint derivatives of `twoSidedBlend a b ℓ σ fL fR` on `[b, b + ℓ]`: for all `k ≤ n`, it
matches `fR` at `b` and `fL` at `a`. -/
theorem iteratedDerivWithin_twoSidedBlend_endpoints {a b ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ}
    {σ fL fR : ℝ → ℝ} (hstep : IsSmoothStepFun n σ)
    (hfL : ContDiffOn ℝ n fL (Set.Icc (a - ℓ) a))
    (hfR : ContDiffOn ℝ n fR (Set.Icc b (b + ℓ)))
    {k : ℕ} (hk : k ≤ n) :
    iteratedDerivWithin k (twoSidedBlend a b ℓ σ fL fR) (Set.Icc b (b + ℓ)) b =
        iteratedDerivWithin k fR (Set.Icc b (b + ℓ)) b ∧
      iteratedDerivWithin k (twoSidedBlend a b ℓ σ fL fR) (Set.Icc b (b + ℓ)) (b + ℓ) =
        iteratedDerivWithin k fL (Set.Icc (a - ℓ) a) a := by
  rw [twoSidedBlend_eq_blendTransition]
  have htr := (isContDiffTransitionOn_blendTransition (by linarith) hstep hfR
    (contDiffOn_shift_left hfL)).2 k hk
  refine ⟨htr.1, htr.2.trans ?_⟩
  have hshift := congrFun (iteratedDerivWithin_comp_add_const (n := k) (f := fL)
    (s := Set.Icc b (b + ℓ)) (a - b - ℓ)) (b + ℓ)
  have hset : (a - b - ℓ) +ᵥ Set.Icc b (b + ℓ) = Set.Icc (a - ℓ) a := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨hx1, hx2⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - (a - b - ℓ), ⟨by linarith [hy1], by linarith [hy2]⟩, by ring⟩⟩
  simpa only [hset, show (b + ℓ) + (a - b - ℓ) = a by ring] using hshift

end BlendingTheorems

/-! ### 3. Concrete Symmetric Smooth Step Function Families -/

section ConcreteStepFunctions

/-- `Real.smoothTransition` is a symmetric smooth step function of every order `n : ℕ`. -/
theorem isSymmetricSmoothStepFun_smoothTransition (n : ℕ) :
    IsSymmetricSmoothStepFun n Real.smoothTransition := by
  refine ⟨⟨⟨Real.smoothTransition.contDiff.contDiffOn, ?_⟩,
    Real.strictMonoOn_smoothTransition_Icc, Real.smoothTransition.zero,
    Real.smoothTransition.one⟩, fun x _ ↦ Real.smoothTransition_add_symm x⟩
  intro k hk1 _
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk1
  have hcont : Continuous (iteratedDeriv k Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv k (by simp)
  constructor
  · rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      Real.smoothTransition.contDiffAt ⟨le_rfl, zero_le_one⟩]
    refine tendsto_nhds_unique (l := 𝓝[<] (0 : ℝ))
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hs] with u hu
      exact Real.smoothTransition.zero_of_nonpos hu.le
    rw [(hev.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const, ite_eq_right hk0]
  · rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      Real.smoothTransition.contDiffAt ⟨zero_le_one, le_rfl⟩]
    refine tendsto_nhds_unique (l := 𝓝[>] (1 : ℝ))
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hs] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    rw [(hev.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const, ite_eq_right hk0]

/-- Harmonic coefficient `a_{m, j} = (-1)^(m - j) * C(2m + 1, m - j) / (2j + 1)` of the
trigonometric B-function of odd order `2 * m + 1`. -/
def trigStepCoeff (m j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℝ) / (2 * j + 1 : ℝ)

theorem trigStepCoeff_def (m : ℕ) :
    trigStepCoeff m = fun j ↦
      (-1 : ℝ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℝ) / (2 * j + 1 : ℝ) := by
  rfl

@[simp, grind =]
theorem trigStepCoeff_apply (m j : ℕ) :
    trigStepCoeff m j =
      (-1 : ℝ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℝ) / (2 * j + 1 : ℝ) := by
  rfl

/-- Normalization constant `a_m = ∑_{j = 0}^m a_{m, j}` of the trigonometric B-function of order
`2 * m + 1`. -/
def trigStepNorm (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), trigStepCoeff m j

theorem trigStepNorm_def :
    trigStepNorm = fun m ↦ ∑ j ∈ Finset.range (m + 1), trigStepCoeff m j := by
  rfl

@[simp, grind =]
theorem trigStepNorm_apply (m : ℕ) :
    trigStepNorm m = ∑ j ∈ Finset.range (m + 1), trigStepCoeff m j := by
  rfl

/-- Trigonometric B-function `T_{2m + 1}` on `ℝ`, a symmetric smooth step function of odd order
`2 * m + 1` on `[0, 1]`. -/
def trigStepFun (m : ℕ) (x : ℝ) : ℝ :=
  1 / 2 - (1 / (2 * trigStepNorm m)) *
    ∑ j ∈ Finset.range (m + 1), trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * x)

theorem trigStepFun_def (m : ℕ) :
    trigStepFun m = fun x ↦
      1 / 2 - (1 / (2 * trigStepNorm m)) *
        ∑ j ∈ Finset.range (m + 1),
          trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =]
theorem trigStepFun_apply (m : ℕ) (x : ℝ) :
    trigStepFun m x =
      1 / 2 - (1 / (2 * trigStepNorm m)) *
        ∑ j ∈ Finset.range (m + 1),
          trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * x) := by
  rfl

private theorem cos_odd_mul_pi (j : ℕ) : Real.cos ((2 * j + 1 : ℝ) * Real.pi) = -1 := by
  have h := Real.cos_nat_mul_pi (2 * j + 1)
  rw [show ((2 * j + 1 : ℕ) : ℝ) = (2 * j + 1 : ℝ) by push_cast; ring] at h
  rw [h, pow_succ, pow_mul]; norm_num

/-- Sine-power expansion identity:
`∑_{j=0}^m (-1)^(m-j) * C(2m+1, m-j) * sin((2j+1) * θ) = (-1)^m * 2^(2m) * sin(θ)^(2m+1)`. -/
theorem sin_pow_odd_eq_sum (m : ℕ) (θ : ℝ) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℝ) *
        Real.sin ((2 * j + 1 : ℝ) * θ) =
      (-1 : ℝ) ^ m * 2 ^ (2 * m) * Real.sin θ ^ (2 * m + 1) := by
  have hcast :
      ((∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℝ) *
          Real.sin ((2 * j + 1 : ℝ) * θ) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ m * 2 ^ (2 * m) * Real.sin θ ^ (2 * m + 1) : ℝ) : ℂ) := by
    set u : ℂ := Complex.exp (θ * Complex.I)
    set v : ℂ := Complex.exp (-(θ * Complex.I))
    have huv : u * v = 1 := by simp only [u, v, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hpow_uv : ∀ k : ℕ, u ^ k - v ^ k = 2 * Complex.I * (Real.sin (k * θ) : ℂ) := fun k ↦ by
      rw [Complex.ofReal_sin, Complex.sin]
      simp only [u, v, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * (θ * Complex.I) = ↑((k : ℝ) * θ) * Complex.I := by push_cast; ring
      have harg' : (k : ℂ) * -(θ * Complex.I) = -(↑((k : ℝ) * θ) * Complex.I) := by push_cast; ring
      rw [harg, harg']
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hbin : (u - v) ^ (2 * m + 1) =
        ∑ k ∈ Finset.range (2 * m + 2),
          (-1 : ℂ) ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℂ) *
            u ^ k * v ^ (2 * m + 1 - k) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    have hsplit :
        ∑ k ∈ Finset.range (2 * m + 2),
          (-1 : ℂ) ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℂ) *
            u ^ k * v ^ (2 * m + 1 - k) =
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℂ) *
            (u ^ (2 * j + 1) - v ^ (2 * j + 1)) := by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add,
        ← Finset.sum_range_reflect (fun k ↦ (-1 : ℂ) ^ (2 * m + 1 - k) *
          (Nat.choose (2 * m + 1) k : ℂ) * u ^ k * v ^ (2 * m + 1 - k)) (m + 1),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hch : Nat.choose (2 * m + 1) (m + 1 + j) = Nat.choose (2 * m + 1) (m - j) := by
        have h := Nat.choose_symm (show m - j ≤ 2 * m + 1 by omega)
        rwa [show 2 * m + 1 - (m - j) = m + 1 + j by omega] at h
      have hpneg : (-1 : ℂ) ^ ((m - j) + (2 * j + 1)) = -(-1 : ℂ) ^ (m - j) := by
        rw [pow_add, pow_succ, pow_mul]; norm_num
      have huv_pow : ∀ r : ℕ, u ^ r * v ^ r = 1 := fun r ↦ by rw [← mul_pow, huv, one_pow]
      rw [show m + 1 - 1 - j = m - j by omega,
        show 2 * m + 1 - (m - j) = (m - j) + (2 * j + 1) by omega,
        show 2 * m + 1 - (m + 1 + j) = m - j by omega, hch,
        show m + 1 + j = (m - j) + (2 * j + 1) by omega, hpneg,
        pow_add v (m - j), pow_add u (m - j)]
      have hA : u ^ (m - j) * (v ^ (m - j) * v ^ (2 * j + 1)) = v ^ (2 * j + 1) := by
        rw [← mul_assoc, huv_pow, one_mul]
      have hB : (u ^ (m - j) * u ^ (2 * j + 1)) * v ^ (m - j) = u ^ (2 * j + 1) := by
        rw [mul_right_comm, huv_pow, one_mul]
      linear_combination
        (-(-1 : ℂ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℂ)) * hA +
        ((-1 : ℂ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℂ)) * hB
    have hlhs :
        (u - v) ^ (2 * m + 1) =
          2 * Complex.I * ((-1 : ℂ) ^ m * 2 ^ (2 * m) * (Real.sin θ : ℂ) ^ (2 * m + 1)) := by
      have h1 : u - v = 2 * Complex.I * (Real.sin θ : ℂ) := by simpa using hpow_uv 1
      have h2 : (2 * Complex.I : ℂ) ^ (2 * m) = (-1 : ℂ) ^ m * 2 ^ (2 * m) := by
        rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; ring
      rw [h1, mul_pow, pow_succ (2 * Complex.I), h2]; ring
    have hrhs :
        (u - v) ^ (2 * m + 1) =
          2 * Complex.I * ∑ j ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℂ) *
              (Real.sin ((2 * j + 1 : ℝ) * θ) : ℂ) := by
      rw [hbin, hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := hpow_uv (2 * j + 1)
      rw [show ((2 * j + 1 : ℕ) : ℝ) * θ = (2 * j + 1 : ℝ) * θ by push_cast; ring] at h
      rw [h]; ring
    simpa [Complex.ofReal_sum] using mul_left_cancel₀ h2I (hrhs.symm.trans hlhs)
  exact Complex.ofReal_injective hcast

private def trigAntideriv (m : ℕ) (x : ℝ) : ℝ :=
  -∑ j ∈ Finset.range (m + 1),
    trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * x)

private theorem hasDerivAt_trigAntideriv (m : ℕ) (x : ℝ) :
    HasDerivAt (trigAntideriv m)
      (Real.pi * (-1 : ℝ) ^ m * 2 ^ (2 * m) * Real.sin (Real.pi * x) ^ (2 * m + 1)) x := by
  have hterm : ∀ j ∈ Finset.range (m + 1),
      HasDerivAt (fun t : ℝ ↦ trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * t))
        (-(Real.pi * ((-1 : ℝ) ^ (m - j) * (Nat.choose (2 * m + 1) (m - j) : ℝ) *
          Real.sin ((2 * j + 1 : ℝ) * (Real.pi * x))))) x := fun j _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * j + 1 : ℝ) * Real.pi * t)
        ((2 * j + 1 : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((2 * j + 1 : ℝ) * Real.pi)
    refine (hlin.cos.const_mul (trigStepCoeff m j)).congr_deriv ?_
    have h2j : (2 * j + 1 : ℝ) ≠ 0 := by positivity
    rw [trigStepCoeff_apply, mul_assoc]
    field_simp [h2j]
  refine (HasDerivAt.fun_sum hterm).neg.congr_deriv ?_
  rw [Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, sin_pow_odd_eq_sum m (Real.pi * x)]
  ring

/-- Strict positivity of `(-1)^m * trigStepNorm m` for every `m : ℕ`. -/
theorem neg_one_pow_mul_trigStepNorm_pos (m : ℕ) :
    0 < (-1 : ℝ) ^ m * trigStepNorm m := by
  set F : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ m * trigAntideriv m x
  have hFderiv : ∀ x : ℝ, HasDerivAt F
      (Real.pi * 2 ^ (2 * m) * Real.sin (Real.pi * x) ^ (2 * m + 1)) x := fun x ↦ by
    refine ((hasDerivAt_trigAntideriv m x).const_mul ((-1 : ℝ) ^ m)).congr_deriv ?_
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
    linear_combination
      (Real.pi * 2 ^ (2 * m) * Real.sin (Real.pi * x) ^ (2 * m + 1)) * hsq
  have hFmono : StrictMonoOn F (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
      (continuous_iff_continuousAt.mpr fun x ↦ (hFderiv x).continuousAt).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hFderiv x).deriv]
    have hsin : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (by nlinarith [Real.pi_pos, hx.2])
    positivity
  have hlt := hFmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hF0 : F 0 = -((-1 : ℝ) ^ m * trigStepNorm m) := by simp [F, trigAntideriv, trigStepNorm]
  have hF1 : F 1 = (-1 : ℝ) ^ m * trigStepNorm m := by
    simp only [F, trigAntideriv, trigStepNorm, mul_one, cos_odd_mul_pi, mul_neg_one,
      Finset.sum_neg_distrib, neg_neg]
  linarith

/-- Nonvanishing of the trigonometric B-function normalization constant `trigStepNorm m`. -/
theorem trigStepNorm_ne_zero (m : ℕ) : trigStepNorm m ≠ 0 := by
  intro h
  have hpos := neg_one_pow_mul_trigStepNorm_pos m
  rw [h, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Left endpoint evaluation `trigStepFun m 0 = 0`. -/
theorem trigStepFun_zero (m : ℕ) : trigStepFun m 0 = 0 := by
  have hnorm := trigStepNorm_ne_zero m
  simp only [trigStepFun_apply, mul_zero, Real.cos_zero, mul_one, ← trigStepNorm_apply]
  field_simp [hnorm]; ring

/-- Right endpoint evaluation `trigStepFun m 1 = 1`. -/
theorem trigStepFun_one (m : ℕ) : trigStepFun m 1 = 1 := by
  have hnorm := trigStepNorm_ne_zero m
  simp only [trigStepFun_apply, mul_one, cos_odd_mul_pi, mul_neg_one, Finset.sum_neg_distrib,
    ← trigStepNorm_apply]
  field_simp [hnorm]; ring

/-- Exact derivative formula for the trigonometric B-function `trigStepFun m`. -/
theorem hasDerivAt_trigStepFun (m : ℕ) (x : ℝ) :
    HasDerivAt (trigStepFun m)
      (Real.pi * 2 ^ (2 * m) / (2 * (-1 : ℝ) ^ m * trigStepNorm m) *
        Real.sin (Real.pi * x) ^ (2 * m + 1)) x := by
  have heq : trigStepFun m = fun t ↦ 1 / 2 + (1 / (2 * trigStepNorm m)) * trigAntideriv m t := by
    ext t; simp only [trigStepFun_apply, trigAntideriv]; ring
  rw [heq]
  refine (((hasDerivAt_trigAntideriv m x).const_mul (1 / (2 * trigStepNorm m))).const_add
    (1 / 2)).congr_deriv ?_
  have hnorm : trigStepNorm m ≠ 0 := trigStepNorm_ne_zero m
  have hsign : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
  field_simp [hnorm, hsign]
  rw [hsq, one_mul]

/-- Every trigonometric B-function `trigStepFun m` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_trigStepFun (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (trigStepFun m) :=
  contDiff_const.sub <| contDiff_const.mul <| ContDiff.sum fun _ _ ↦
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private theorem iteratedDeriv_sin_pow_factor (n r : ℕ) (hr : r ≤ n) :
    ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
      ∀ x : ℝ, iteratedDeriv r (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ n) x =
        Real.sin (Real.pi * x) ^ (n - r) * q x := by
  induction r with
  | zero => exact ⟨fun _ ↦ 1, contDiff_const, fun x ↦ by simp⟩
  | succ r ih =>
    obtain ⟨q, hq, hEq⟩ := ih (Nat.le_of_succ_le hr)
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    refine ⟨fun x ↦ ((n - r : ℕ) : ℝ) * Real.pi * Real.cos (Real.pi * x) * q x +
        Real.sin (Real.pi * x) * deriv q x, ?_, fun x ↦ ?_⟩
    · have hdq : ContDiff ℝ (⊤ : ℕ∞) (deriv q) :=
        contDiffOn_univ.mp (hq.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
      exact ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
        hq).add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul hdq)
    · rw [iteratedDeriv_succ, funext hEq]
      have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
          (Real.cos (Real.pi * x) * Real.pi) x := by
        simpa using ((hasDerivAt_id x).const_mul Real.pi).sin
      have hpow_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ (n - r))
          (((n - r : ℕ) : ℝ) * Real.sin (Real.pi * x) ^ (n - (r + 1)) *
            (Real.cos (Real.pi * x) * Real.pi)) x := by
        refine (hsin_d.fun_pow (n - r)).congr_deriv ?_
        rw [show n - r - 1 = n - (r + 1) by omega]
      rw [(hpow_d.fun_mul (hq.differentiable (by simp) x).hasDerivAt).deriv, hsub, pow_succ]
      ring

/-- For every `m : ℕ`, the trigonometric B-function `trigStepFun m` is a symmetric smooth step
function of order `2 * m + 1`. -/
theorem isSymmetricSmoothStepFun_trigStepFun (m : ℕ) :
    IsSymmetricSmoothStepFun (2 * m + 1) (trigStepFun m) := by
  have hcinf := contDiff_trigStepFun m
  have hc_ord : ContDiff ℝ (2 * m + 1 : ℕ) (trigStepFun m) :=
    hcinf.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * m + 1 : ℕ) : ℕ∞) ≤ ⊤))
  refine ⟨⟨⟨hc_ord.contDiffOn, ?_⟩, ?_, trigStepFun_zero m, trigStepFun_one m⟩, ?_⟩
  · intro k hk1 hkle
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    obtain ⟨q, _, hqEq⟩ := iteratedDeriv_sin_pow_factor (2 * m + 1) r (by omega)
    have hderiv_eq : deriv (trigStepFun m) =
        fun t ↦ (Real.pi * 2 ^ (2 * m) / (2 * (-1 : ℝ) ^ m * trigStepNorm m)) *
          Real.sin (Real.pi * t) ^ (2 * m + 1) :=
      funext fun t ↦ (hasDerivAt_trigStepFun m t).deriv
    have hid : ∀ x : ℝ, iteratedDeriv (r + 1) (trigStepFun m) x =
        (Real.pi * 2 ^ (2 * m) / (2 * (-1 : ℝ) ^ m * trigStepNorm m)) *
          (Real.sin (Real.pi * x) ^ (2 * m + 1 - r) * q x) := fun x ↦ by
      rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_field, hqEq x]
    have hpow_pos : 2 * m + 1 - r ≠ 0 := by omega
    have hck : ContDiff ℝ (r + 1 : ℕ) (trigStepFun m) := hc_ord.of_le (by exact_mod_cast hkle)
    constructor
    · rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hck.contDiffAt
        ⟨le_rfl, zero_le_one⟩, hid 0]
      simp [zero_pow hpow_pos]
    · rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hck.contDiffAt
        ⟨zero_le_one, le_rfl⟩, hid 1]
      simp [zero_pow hpow_pos]
  · refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hcinf.continuous.continuousOn ?_
    have hpos_den : 0 < 2 * (-1 : ℝ) ^ m * trigStepNorm m := by
      linarith [neg_one_pow_mul_trigStepNorm_pos m]
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_trigStepFun m x).deriv]
    have hsin : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (by nlinarith [Real.pi_pos, hx.2])
    positivity
  · intro x _
    simp only [trigStepFun_apply]
    have hsum :
        ∑ j ∈ Finset.range (m + 1),
          trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * (1 - x)) =
        -(∑ j ∈ Finset.range (m + 1),
          trigStepCoeff m j * Real.cos ((2 * j + 1 : ℝ) * Real.pi * x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : (2 * j + 1 : ℝ) * Real.pi * (1 - x) =
          -((2 * j + 1 : ℝ) * Real.pi * x) + ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_pi, Real.cos_neg, pow_succ, pow_mul]; norm_num
    rw [hsum]; ring

/-- Negative non-vacuity witness: the identity function `x ↦ x` is not a smooth step function of
order `1` because its first derivative at `0` equals `1 ≠ 0`. -/
theorem not_isSmoothStepFun_id : ¬ IsSmoothStepFun 1 (fun x : ℝ ↦ x) := by
  intro h
  have hzero : iteratedDerivWithin 1 (fun x : ℝ ↦ x) (Set.Icc (0 : ℝ) 1) 0 = 0 :=
    (h.1.2 1 le_rfl le_rfl).1
  have hone : iteratedDerivWithin 1 (fun x : ℝ ↦ x) (Set.Icc (0 : ℝ) 1) 0 = 1 := by
    rw [iteratedDerivWithin_one]
    exact derivWithin_id (0 : ℝ) (Set.Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)
  linarith

end ConcreteStepFunctions

end PaperLib.PeriodicExtension
