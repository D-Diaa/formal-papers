/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.RapidSeq
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Schwartz–Bruhat Space on Elementary Locally Compact Abelian Lie Groups

This module defines the canonical elementary locally compact abelian Lie group
`ElementaryLieGroup m n r F := EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F`
(for `m n r : ℕ` and a finite type `F`) and its Schwartz–Bruhat space
`ElementarySchwartz m n r F` of complex-valued smooth functions whose mixed derivatives in the
`ℝ^m × 𝕋^n` directions decay faster than every polynomial weight `(1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂`
uniformly on `ℝ^m × 𝕋^n × ℤ^r × F`.

Taking partial Fourier coefficients along the torus factor `UnitAddTorus (Fin n)` establishes a
canonical topological linear isomorphism
`ElementarySchwartz m n r F ≃L[ℂ] (F → RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))`,
from which completeness and the Fréchet space structure of `ElementarySchwartz m n r F` follow
directly.

## Main declarations

- `ElementaryLieGroup`: canonical elementary locally compact abelian Lie group
  `EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F`.
- `ElementarySchwartz`: Schwartz–Bruhat space on `ElementaryLieGroup m n r F`, with `FunLike`,
  `AddCommGroup`, `Module ℂ`, `Module ℝ`, and `IsScalarTower ℝ ℂ` instances.
- `ElementarySchwartz.seminorm`, `ElementarySchwartz.seminorm_le_iff`,
  `ElementarySchwartz.pow_mul_iteratedFDeriv_le_seminorm`, `ElementarySchwartz.seminorm_mono`,
  `ElementarySchwartz.seminormFamily`, `ElementarySchwartz.withSeminorms`: defining weighted
  sup-seminorms and locally convex Fréchet topology.
- `ElementarySchwartz.partialFourierCLE`: canonical continuous linear equivalence
  `ElementarySchwartz m n r F ≃L[ℂ] (F → RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))`
  given by partial Fourier coefficients along `UnitAddTorus (Fin n)`.
- `ElementarySchwartz.instCompleteSpace`, `ElementarySchwartz.instIsFrechetSpace`: completeness
  and Fréchet structure of `ElementarySchwartz m n r F`.
- `ElementarySchwartz.ofProd`: pure-tensor construction from `𝓢(EuclideanSpace ℝ (Fin m), ℂ)`,
  `TauCeti.UnitAddTorus.smoothFunctions (Fin n)`, `LocallyConvex.RapidSeq r`, and `F → ℂ`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ContDiff NNReal Real SchwartzMap Uniformity

/-- The canonical elementary locally compact abelian Lie group
`ℝ^m × 𝕋^n × ℤ^r × F`, modeled as
`EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F`. -/
abbrev ElementaryLieGroup (m n r : ℕ) (F : Type*) :=
  EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n) × (Fin r → ℤ) × F

/-- The Schwartz–Bruhat space `𝓢(ℝ^m × 𝕋^n × ℤ^r × F)` of complex-valued functions on
`ElementaryLieGroup m n r F` whose lift to each connected component `ℝ^m × ℝ^n` is `C^∞` and
whose mixed iterated Fréchet derivatives satisfy rapid polynomial decay in `(x, z) ∈ ℝ^m × ℤ^r`
uniformly over `y ∈ ℝ^n` and `a ∈ F`. -/
structure ElementarySchwartz (m n r : ℕ) (F : Type*) [Fintype F] where
  /-- The underlying function on `ElementaryLieGroup m n r F`. -/
  toFun : ElementaryLieGroup m n r F → ℂ
  /-- Smoothness of the lift on every connected component `(z, a) ∈ ℤ^r × F`. -/
  smooth' : ∀ (z : Fin r → ℤ) (a : F),
    ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
      toFun (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a))
  /-- Rapid polynomial decay of all mixed derivatives uniformly in `(x, y, z, a)`. -/
  decay' : ∀ (k₁ k₂ d : ℕ), ∃ C : ℝ,
    ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ) (z : Fin r → ℤ) (a : F),
      (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
        ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          toFun (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ C

namespace ElementarySchwartz

/-! ### Private helper lemmas -/

private theorem one_add_norm_pos {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    0 < 1 + ‖x‖ := by linarith [norm_nonneg x]

private theorem one_le_one_add_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]

private theorem norm_append_int {r₁ r₂ : ℕ} (z₁ : Fin r₁ → ℤ) (z₂ : Fin r₂ → ℤ) :
    ‖Fin.append z₁ z₂‖ = max ‖z₁‖ ‖z₂‖ := by
  simp only [Pi.norm_def, ← NNReal.coe_max]; congr 1
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (max_le ?_ ?_)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]
      exact le_max_of_le_left (Finset.le_sup (f := fun i ↦ ‖z₁ i‖₊) (Finset.mem_univ i))
    · rw [Fin.append_right]
      exact le_max_of_le_right (Finset.le_sup (f := fun j ↦ ‖z₂ j‖₊) (Finset.mem_univ j))
  · refine Finset.sup_le fun i _ ↦ ?_
    simpa only [Fin.append_left] using
      Finset.le_sup (f := fun k ↦ ‖Fin.append z₁ z₂ k‖₊) (Finset.mem_univ (Fin.castAdd r₂ i))
  · refine Finset.sup_le fun j _ ↦ ?_
    simpa only [Fin.append_right] using
      Finset.le_sup (f := fun k ↦ ‖Fin.append z₁ z₂ k‖₊) (Finset.mem_univ (Fin.natAdd r₁ j))

private theorem one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) :=
  (add_pow_le zero_le_one ha k).trans <| by
    rw [one_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)) (by positivity)

/-! ### Algebraic structure and `FunLike` API -/

section Algebra

variable {m n r : ℕ} {F : Type*} [Fintype F]

/-- Coercion of an element of `ElementarySchwartz m n r F` to a function on
`ElementaryLieGroup m n r F`. -/
instance instFunLike :
    FunLike (ElementarySchwartz m n r F) (ElementaryLieGroup m n r F) ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : ElementarySchwartz m n r F}
    (h : ∀ p : ElementaryLieGroup m n r F, f p = g p) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (f : ElementaryLieGroup m n r F → ℂ) (hs) (hd) :
    ⇑(⟨f, hs, hd⟩ : ElementarySchwartz m n r F) = f := rfl

/-- The lifted function `(x, y) ↦ f (x, toTorus y, z, a)` on `ℝ^m × ℝ^n` is `C^∞` for every
`(z, a) ∈ ℤ^r × F`. -/
theorem smooth (f : ElementarySchwartz m n r F) (z : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
      f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) := f.smooth' z a

/-- Rapid polynomial decay bound for an element of `ElementarySchwartz m n r F`. -/
theorem decay (f : ElementarySchwartz m n r F) (k₁ k₂ d : ℕ) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ) (z : Fin r → ℤ) (a : F),
      (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
        ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ C := f.decay' k₁ k₂ d

/-- Zero function in `ElementarySchwartz m n r F`. -/
instance instZero : Zero (ElementarySchwartz m n r F) :=
  ⟨⟨0, fun _ _ ↦ contDiff_const, fun _ _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩⟩⟩

/-- Inhabited instance via `0`. -/
instance instInhabited : Inhabited (ElementarySchwartz m n r F) := ⟨0⟩

/-- Pointwise addition on `ElementarySchwartz m n r F`. -/
instance instAdd : Add (ElementarySchwartz m n r F) :=
  ⟨fun f g ↦ ⟨fun p ↦ f p + g p, fun z a ↦ (f.smooth z a).add (g.smooth z a), fun k₁ k₂ d ↦ by
    obtain ⟨C₁, hC₁⟩ := f.decay k₁ k₂ d; obtain ⟨C₂, hC₂⟩ := g.decay k₁ k₂ d
    refine ⟨C₁ + C₂, fun x y z a ↦ ?_⟩
    have hadd := iteratedFDeriv_add_apply (i := d)
      ((f.smooth z a).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth z a).contDiffAt.of_le (mod_cast le_top)) (x := (x, y))
    change (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
      ‖iteratedFDeriv ℝ d ((fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) +
        fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        g (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ C₁ + C₂
    rw [hadd]
    calc _ ≤ (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
            (‖iteratedFDeriv ℝ d _ (x, y)‖ + ‖iteratedFDeriv ℝ d _ (x, y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = _ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ x y z a) (hC₂ x y z a)⟩⟩

/-- Pointwise negation on `ElementarySchwartz m n r F`. -/
instance instNeg : Neg (ElementarySchwartz m n r F) :=
  ⟨fun f ↦ ⟨fun p ↦ -f p, fun z a ↦ (f.smooth z a).neg, fun k₁ k₂ d ↦ by
    obtain ⟨C, hC⟩ := f.decay k₁ k₂ d
    refine ⟨C, fun x y z a ↦ ?_⟩
    change (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
      ‖iteratedFDeriv ℝ d (-fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ C
    rw [iteratedFDeriv_neg_apply, norm_neg]; exact hC x y z a⟩⟩

/-- Pointwise subtraction on `ElementarySchwartz m n r F`. -/
instance instSub : Sub (ElementarySchwartz m n r F) :=
  ⟨fun f g ↦ ⟨fun p ↦ f p - g p, fun z a ↦ (f.smooth z a).sub (g.smooth z a), fun k₁ k₂ d ↦ by
    obtain ⟨C₁, hC₁⟩ := f.decay k₁ k₂ d; obtain ⟨C₂, hC₂⟩ := g.decay k₁ k₂ d
    refine ⟨C₁ + C₂, fun x y z a ↦ ?_⟩
    have hsub := iteratedFDeriv_sub_apply (i := d)
      ((f.smooth z a).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth z a).contDiffAt.of_le (mod_cast le_top)) (x := (x, y))
    change (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
      ‖iteratedFDeriv ℝ d ((fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) -
        fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        g (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ C₁ + C₂
    rw [hsub]
    calc _ ≤ (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
            (‖iteratedFDeriv ℝ d _ (x, y)‖ + ‖iteratedFDeriv ℝ d _ (x, y)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = _ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ x y z a) (hC₂ x y z a)⟩⟩

/-- Pointwise `ℂ`-scalar multiplication on `ElementarySchwartz m n r F`. -/
instance instSMul : SMul ℂ (ElementarySchwartz m n r F) :=
  ⟨fun c f ↦ ⟨fun p ↦ c • f p, fun z a ↦ (f.smooth z a).const_smul c, fun k₁ k₂ d ↦ by
    obtain ⟨C, hC⟩ := f.decay k₁ k₂ d
    refine ⟨‖c‖ * C, fun x y z a ↦ ?_⟩
    rw [iteratedFDeriv_const_smul_apply' (a := c) (i := d)
      ((f.smooth z a).contDiffAt.of_le (mod_cast le_top)) (x := (x, y)), norm_smul]
    calc (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ * (‖c‖ * ‖iteratedFDeriv ℝ d _ (x, y)‖)
        = ‖c‖ * ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ * ‖iteratedFDeriv ℝ d _ (x, y)‖) := by ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC x y z a) (norm_nonneg c)⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `ElementarySchwartz m n r F` via `ℝ → ℂ`. -/
instance instSMulReal : SMul ℝ (ElementarySchwartz m n r F) := ⟨fun c f ↦ (c : ℂ) • f⟩

/-- Pointwise `ℕ`-scalar multiplication on `ElementarySchwartz m n r F`. -/
instance instNSMul : SMul ℕ (ElementarySchwartz m n r F) :=
  ⟨fun k f ↦ ⟨fun p ↦ k • f p,
    fun z a ↦ by
      have h : (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          k • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) =
          fun xy ↦ (k : ℂ) • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a) :=
        funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℂ k _).symm
      rw [h]; exact (f.smooth z a).const_smul (k : ℂ),
    fun k₁ k₂ d ↦ by
      obtain ⟨C, hC⟩ := ((k : ℂ) • f).decay k₁ k₂ d
      refine ⟨C, fun x y z a ↦ ?_⟩
      have h : (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          k • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) =
          fun xy ↦ ((k : ℂ) • f) (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a) :=
        funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℂ k _).symm
      rw [h]; exact hC x y z a⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `ElementarySchwartz m n r F`. -/
instance instZSMul : SMul ℤ (ElementarySchwartz m n r F) :=
  ⟨fun k f ↦ ⟨fun p ↦ k • f p,
    fun z a ↦ by
      have h : (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          k • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) =
          fun xy ↦ (k : ℂ) • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a) :=
        funext fun _ ↦ (Int.cast_smul_eq_zsmul ℂ k _).symm
      rw [h]; exact (f.smooth z a).const_smul (k : ℂ),
    fun k₁ k₂ d ↦ by
      obtain ⟨C, hC⟩ := ((k : ℂ) • f).decay k₁ k₂ d
      refine ⟨C, fun x y z a ↦ ?_⟩
      have h : (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          k • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) =
          fun xy ↦ ((k : ℂ) • f) (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a) :=
        funext fun _ ↦ (Int.cast_smul_eq_zsmul ℂ k _).symm
      rw [h]; exact hC x y z a⟩⟩

instance : IsZeroApply (ElementarySchwartz m n r F) where

instance : IsAddApply (ElementarySchwartz m n r F) where

instance : IsNegApply (ElementarySchwartz m n r F) where

instance : IsSubApply (ElementarySchwartz m n r F) where

instance : IsSMulApply ℂ (ElementarySchwartz m n r F) where

instance : IsSMulApply ℕ (ElementarySchwartz m n r F) where

instance : IsSMulApply ℤ (ElementarySchwartz m n r F) where

@[simp, grind =]
theorem coe_zero (p : ElementaryLieGroup m n r F) :
    (0 : ElementarySchwartz m n r F) p = 0 := rfl

@[simp, grind =]
theorem coe_add (f g : ElementarySchwartz m n r F) (p : ElementaryLieGroup m n r F) :
    (f + g) p = f p + g p := rfl

@[simp, grind =]
theorem coe_neg (f : ElementarySchwartz m n r F) (p : ElementaryLieGroup m n r F) :
    (-f) p = -f p := rfl

@[simp, grind =]
theorem coe_sub (f g : ElementarySchwartz m n r F) (p : ElementaryLieGroup m n r F) :
    (f - g) p = f p - g p := rfl

@[simp, grind =]
theorem coe_smul (c : ℂ) (f : ElementarySchwartz m n r F) (p : ElementaryLieGroup m n r F) :
    (c • f) p = c • f p := rfl

/-- Additive commutative group structure on `ElementarySchwartz m n r F`. -/
instance instAddCommGroup : AddCommGroup (ElementarySchwartz m n r F) :=
  fast_instance% FunLike.addCommGroup

/-- `ℂ`-module structure on `ElementarySchwartz m n r F`. -/
instance instModule : Module ℂ (ElementarySchwartz m n r F) :=
  fast_instance% FunLike.module

/-- `ℝ`-module structure on `ElementarySchwartz m n r F` via restriction of scalars from `ℂ`. -/
instance instModuleReal : Module ℝ (ElementarySchwartz m n r F) where
  one_smul f := ext fun p ↦ by change ((1 : ℝ) : ℂ) • f p = f p; simp
  mul_smul c₁ c₂ f := ext fun p ↦ by
    change ((c₁ * c₂ : ℝ) : ℂ) • f p = (c₁ : ℂ) • ((c₂ : ℂ) • f p)
    rw [Complex.ofReal_mul, mul_smul]
  smul_zero c := ext fun p ↦ by change (c : ℂ) • (0 : ℂ) = 0; simp
  smul_add c f g := ext fun p ↦ by
    change (c : ℂ) • (f p + g p) = (c : ℂ) • f p + (c : ℂ) • g p; exact smul_add _ _ _
  add_smul c₁ c₂ f := ext fun p ↦ by
    change ((c₁ + c₂ : ℝ) : ℂ) • f p = (c₁ : ℂ) • f p + (c₂ : ℂ) • f p
    rw [Complex.ofReal_add, add_smul]
  zero_smul f := ext fun p ↦ by change ((0 : ℝ) : ℂ) • f p = 0; simp

/-- Scalar tower `ℝ → ℂ → ElementarySchwartz m n r F`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ ℂ (ElementarySchwartz m n r F) :=
  ⟨fun c₁ c₂ f ↦ ext fun p ↦ by
    change ((c₁ • c₂ : ℂ)) • f p = (c₁ : ℂ) • (c₂ • f p); rw [Complex.real_smul, mul_smul]⟩

end Algebra

/-! ### Seminorms and locally convex topology -/

section SeminormsAndTopology

variable {m n r : ℕ} {F : Type*} [Fintype F]

private lemma bddAbove_weighted (k₁ k₂ d : ℕ) (f : ElementarySchwartz m n r F) :
    BddAbove (Set.range (fun q : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) × (Fin r → ℤ) × F ↦
      (1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2.2.1‖) ^ k₂ *
        ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), q.2.2.1, q.2.2.2)) (q.1, q.2.1)‖) ∪ {0}) := by
  obtain ⟨C, hC⟩ := f.decay k₁ k₂ d
  refine ⟨max C 0, ?_⟩
  rintro _ (⟨⟨x, y, z, a⟩, rfl⟩ | rfl)
  · exact (hC x y z a).trans (le_max_left C 0)
  · exact le_max_right C 0

/-- Weighted sup-seminorm on `ElementarySchwartz m n r F`:
`f ↦ sup_{(x, y, z, a)} (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ * ‖D^d (lift f z a) (x, y)‖`
(taking the supremum with `0` so that the empty `F` case is also handled cleanly). -/
noncomputable def seminorm (k₁ k₂ d : ℕ) : Seminorm ℂ (ElementarySchwartz m n r F) where
  toFun f := sSup (Set.range (fun q : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) × (Fin r → ℤ) × F ↦
      (1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2.2.1‖) ^ k₂ *
        ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), q.2.2.1, q.2.2.2)) (q.1, q.2.1)‖) ∪ {0})
  map_zero' := by
    refine le_antisymm (csSup_le (Set.union_nonempty.2 (.inr (Set.singleton_nonempty 0))) ?_)
      (le_csSup (bddAbove_weighted k₁ k₂ d 0) (.inr rfl))
    rintro _ (⟨⟨x, y, z, a⟩, rfl⟩ | rfl); · simp
    · exact le_rfl
  add_le' f g := by
    refine csSup_le (Set.union_nonempty.2 (.inr (Set.singleton_nonempty 0))) ?_
    rintro _ (⟨⟨x, y, z, a⟩, rfl⟩ | rfl)
    · have hadd := iteratedFDeriv_add_apply (i := d)
        ((f.smooth z a).contDiffAt.of_le (mod_cast le_top))
        ((g.smooth z a).contDiffAt.of_le (mod_cast le_top)) (x := (x, y))
      have hle : (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
            ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
              (f + g) (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤
          (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
            ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
              f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ +
          (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
            ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
              g (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ := by
        change (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
            ‖iteratedFDeriv ℝ d ((fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
              f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) +
              fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
              g (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ _
        rw [hadd]
        calc _ ≤ (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
                (‖iteratedFDeriv ℝ d _ (x, y)‖ + ‖iteratedFDeriv ℝ d _ (x, y)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ = _ := mul_add _ _ _
      exact hle.trans (add_le_add
        (le_csSup (bddAbove_weighted k₁ k₂ d f) (.inl ⟨(x, y, z, a), rfl⟩))
        (le_csSup (bddAbove_weighted k₁ k₂ d g) (.inl ⟨(x, y, z, a), rfl⟩)))
    · exact add_nonneg (le_csSup (bddAbove_weighted k₁ k₂ d f) (.inr rfl))
        (le_csSup (bddAbove_weighted k₁ k₂ d g) (.inr rfl))
  neg' f := by
    congr 2; apply congrArg Set.range; funext ⟨x, y, z, a⟩
    change (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
      ‖iteratedFDeriv ℝ d (-fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ = _
    rw [iteratedFDeriv_neg_apply, norm_neg]
  smul' c f := by
    have hval : ∀ q : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) × (Fin r → ℤ) × F,
        (1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2.2.1‖) ^ k₂ *
          ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
            (c • f) (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), q.2.2.1, q.2.2.2)) (q.1, q.2.1)‖ =
        ‖c‖ * ((1 + ‖q.1‖) ^ k₁ * (1 + ‖q.2.2.1‖) ^ k₂ *
          ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
            f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), q.2.2.1, q.2.2.2)) (q.1, q.2.1)‖) := by
      rintro ⟨x, y, z, a⟩
      have hsm := iteratedFDeriv_const_smul_apply' (a := c) (i := d)
        ((f.smooth z a).contDiffAt.of_le (mod_cast le_top)) (x := (x, y))
      rw [show (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          (c • f) (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) =
          fun xy ↦ c • f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a) from rfl, hsm, norm_smul]
      ring
    refine le_antisymm (csSup_le (Set.union_nonempty.2 (.inr (Set.singleton_nonempty 0))) ?_) ?_
    · rintro _ (⟨q, rfl⟩ | rfl)
      · dsimp only; rw [hval]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_weighted k₁ k₂ d f) (.inl ⟨q, rfl⟩)) (norm_nonneg c)
      · exact mul_nonneg (norm_nonneg c) (le_csSup (bddAbove_weighted k₁ k₂ d f) (.inr rfl))
    · by_cases hc : ‖c‖ = 0
      · rw [hc, zero_mul]; exact le_csSup (bddAbove_weighted k₁ k₂ d (c • f)) (.inr rfl)
      · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
        rw [← le_div_iff₀' hcpos]
        refine csSup_le (Set.union_nonempty.2 (.inr (Set.singleton_nonempty 0))) ?_
        rintro _ (⟨q, rfl⟩ | rfl)
        · dsimp only; rw [le_div_iff₀' hcpos, ← hval]
          exact le_csSup (bddAbove_weighted k₁ k₂ d (c • f)) (.inl ⟨q, rfl⟩)
        · exact div_nonneg (le_csSup (bddAbove_weighted k₁ k₂ d (c • f)) (.inr rfl)) hcpos.le

/-- Pointwise weighted derivative bound by `ElementarySchwartz.seminorm`. -/
theorem pow_mul_iteratedFDeriv_le_seminorm (k₁ k₂ d : ℕ) (f : ElementarySchwartz m n r F)
    (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ) (z : Fin r → ℤ) (a : F) :
    (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
      ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤
      seminorm k₁ k₂ d f :=
  le_csSup (bddAbove_weighted k₁ k₂ d f) (.inl ⟨(x, y, z, a), rfl⟩)

/-- Upper-bound characterization of `ElementarySchwartz.seminorm` for nonnegative bounds `C`. -/
theorem seminorm_le_iff (k₁ k₂ d : ℕ) (f : ElementarySchwartz m n r F) {C : ℝ} (hC : 0 ≤ C) :
    seminorm k₁ k₂ d f ≤ C ↔
      ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ) (z : Fin r → ℤ) (a : F),
        (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
          ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
            f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)‖ ≤ C := by
  refine ⟨fun h x y z a ↦ (pow_mul_iteratedFDeriv_le_seminorm k₁ k₂ d f x y z a).trans h,
    fun h ↦ csSup_le (Set.union_nonempty.2 (.inr (Set.singleton_nonempty 0))) ?_⟩
  rintro _ (⟨⟨x, y, z, a⟩, rfl⟩ | rfl); exacts [h x y z a, hC]

/-- Monotonicity of `ElementarySchwartz.seminorm` in the polynomial weight exponents `k₁` and
`k₂`. -/
theorem seminorm_mono {k₁ k₁' k₂ k₂' d : ℕ} (h₁ : k₁ ≤ k₁') (h₂ : k₂ ≤ k₂') :
    seminorm (m := m) (n := n) (r := r) (F := F) k₁ k₂ d ≤ seminorm k₁' k₂' d := fun f ↦
  (seminorm_le_iff k₁ k₂ d f (apply_nonneg _ f)).2 fun x y z a ↦
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (one_le_one_add_norm x) h₁)
        (pow_le_pow_right₀ (one_le_one_add_norm z) h₂) (by positivity) (by positivity))
      (norm_nonneg _)).trans (pow_mul_iteratedFDeriv_le_seminorm k₁' k₂' d f x y z a)

variable (m n r F) in
/-- The countable defining family of weighted derivative seminorms on
`ElementarySchwartz m n r F`. -/
noncomputable def seminormFamily :
    SeminormFamily ℂ (ElementarySchwartz m n r F) (ℕ × ℕ × ℕ) :=
  fun k ↦ seminorm k.1 k.2.1 k.2.2

@[simp]
theorem seminormFamily_apply (k : ℕ × ℕ × ℕ) (f : ElementarySchwartz m n r F) :
    seminormFamily m n r F k f = seminorm k.1 k.2.1 k.2.2 f := rfl

/-- The locally convex topology on `ElementarySchwartz m n r F` generated by `seminormFamily`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ElementarySchwartz m n r F) :=
  (seminormFamily m n r F).moduleFilterBasis.topology

/-- The topology of `ElementarySchwartz m n r F` is generated by `seminormFamily m n r F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily m n r F) := ⟨rfl⟩

/-- `ElementarySchwartz m n r F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (ElementarySchwartz m n r F) :=
  withSeminorms.isTopologicalAddGroup

/-- Translation-invariant uniformity on `ElementarySchwartz m n r F`. -/
noncomputable instance instUniformSpace : UniformSpace (ElementarySchwartz m n r F) :=
  IsTopologicalAddGroup.rightUniformSpace (ElementarySchwartz m n r F)

/-- `ElementarySchwartz m n r F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (ElementarySchwartz m n r F) :=
  isUniformAddGroup_of_addCommGroup

/-- Joint continuity of `ℂ`-scalar multiplication on `ElementarySchwartz m n r F`. -/
noncomputable instance instContinuousSMul : ContinuousSMul ℂ (ElementarySchwartz m n r F) :=
  withSeminorms.continuousSMul

/-- Joint continuity of `ℝ`-scalar multiplication on `ElementarySchwartz m n r F`. -/
noncomputable instance instContinuousSMulReal : ContinuousSMul ℝ (ElementarySchwartz m n r F) :=
  IsScalarTower.continuousSMul ℂ

/-- `ElementarySchwartz m n r F` is polynormable over `ℂ`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace ℂ (ElementarySchwartz m n r F) :=
  withSeminorms.toPolynormableSpace

/-- `ElementarySchwartz m n r F` is locally convex over `ℝ`. -/
noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ElementarySchwartz m n r F) :=
  withSeminorms.toLocallyConvexSpace

/-- Every defining seminorm `ElementarySchwartz.seminorm k₁ k₂ d` is continuous. -/
@[fun_prop]
theorem continuous_seminorm (k₁ k₂ d : ℕ) :
    Continuous (seminorm (m := m) (n := n) (r := r) (F := F) k₁ k₂ d) :=
  withSeminorms.continuous_seminorm (k₁, k₂, d)

/-- `ElementarySchwartz m n r F` is Hausdorff. -/
instance instT2Space : T2Space (ElementarySchwartz m n r F) := by
  have : T1Space (ElementarySchwartz m n r F) := withSeminorms.T1_of_separating fun f hf ↦ by
    have hne : ∃ p : ElementaryLieGroup m n r F, f p ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (ext fun p ↦ by simpa using hall p)
    obtain ⟨⟨x, θ, z, a⟩, hp⟩ := hne
    obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe θ
    refine ⟨(0, 0, 0), fun h0 ↦ hp ?_⟩
    have hle := pow_mul_iteratedFDeriv_le_seminorm 0 0 0 f x y z a
    rw [pow_zero, pow_zero, one_mul, one_mul, norm_iteratedFDeriv_zero] at hle
    dsimp only at hle
    have hy' : (fun i : Fin n ↦ (y i : UnitAddCircle)) = θ := hy
    rw [hy', show seminorm 0 0 0 f = 0 from h0] at hle
    exact norm_le_zero_iff.1 hle
  infer_instance

end SeminormsAndTopology

end ElementarySchwartz

end

public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ContDiff NNReal Real SchwartzMap Uniformity

namespace ElementarySchwartz

/-! ### Partial Fourier transform along `UnitAddTorus (Fin n)` -/

section PartialFourier

variable {m n r : ℕ} {F : Type*} [Fintype F]

private noncomputable def rsvSeminorm (m n r k₁ i K : ℕ) :
    Seminorm ℂ (LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :=
  LocallyConvex.RapidSeqValued.seminorm
    ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ).continuous_seminorm (k₁, i)) K

private noncomputable def piRsvFamily (m n r : ℕ) (F : Type*) :
    SeminormFamily ℂ
      (F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
      (F × (ℕ × ℕ) × ℕ) :=
  fun idx ↦ (rsvSeminorm m n r idx.2.1.1 idx.2.1.2 idx.2.2).comp
    (LinearMap.proj (R := ℂ)
      (φ := fun _ : F ↦
        LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) idx.1)

private theorem withSeminorms_piRsvFamily (m n r : ℕ) (F : Type*) :
    WithSeminorms (piRsvFamily m n r F) := by
  have hraw := withSeminorms_pi (𝕜 := ℂ)
    (E := fun _ : F ↦ LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (fun _ ↦ LocallyConvex.RapidSeqValued.withSeminorms_of_withSeminorms
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ))
  exact hraw.congr_equiv (Equiv.sigmaEquivProd F ((ℕ × ℕ) × ℕ)).symm

private theorem norm_iteratedFDeriv_prod_right_iteratedFDeriv_prod_left_le
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : P × E → G} (hg : ContDiff ℝ ∞ g) (d j : ℕ) (p : P) (e : E) :
    ‖iteratedFDeriv ℝ j (fun y : E ↦ iteratedFDeriv ℝ d (fun x : P ↦ g (x, y)) p) e‖ ≤
      ‖iteratedFDeriv ℝ (j + d) g (p, e)‖ := by
  let L : ((P × E) [×d]→L[ℝ] G) →L[ℝ] (P [×d]→L[ℝ] G) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin d ↦ ContinuousLinearMap.inl ℝ P E)
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    rw [one_mul]; exact M.norm_compContinuous_linearIsometry_le fun _ ↦ LinearIsometry.inl ℝ P E
  have hfun : (fun y : E ↦ iteratedFDeriv ℝ d (fun x : P ↦ g (x, y)) p) =
      L ∘ (fun y : E ↦ iteratedFDeriv ℝ d g (p, y)) :=
    funext fun y ↦ hg.contDiffAt.iteratedFDeriv_prod_left d (mod_cast le_top)
  have hD_cd : ContDiff ℝ ∞ (iteratedFDeriv ℝ d g) := hg.iteratedFDeriv_right (m := ∞) (by simp)
  have hslice_cd : ContDiff ℝ ∞ (fun y : E ↦ iteratedFDeriv ℝ d g (p, y)) :=
    hD_cd.comp (contDiff_const.prodMk contDiff_id)
  rw [hfun, L.iteratedFDeriv_comp_left hslice_cd.contDiffAt (mod_cast le_top)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ j (fun y : E ↦ iteratedFDeriv ℝ d g (p, y)) e‖
      ≤ 1 * ‖iteratedFDeriv ℝ j (fun y : E ↦ iteratedFDeriv ℝ d g (p, y)) e‖ :=
        mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j (fun y : E ↦ iteratedFDeriv ℝ d g (p, y)) e‖ := one_mul _
    _ ≤ ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ d g) (p, e)‖ :=
        hD_cd.contDiffAt.norm_iteratedFDeriv_prod_right_le j (mod_cast le_top)
    _ = ‖iteratedFDeriv ℝ (j + d) g (p, e)‖ :=
        TauCeti.norm_iteratedFDeriv_iteratedFDeriv g j d (p, e)

private theorem contDiff_partialFourier_aux (f : ElementarySchwartz m n r F)
    (l : Fin n → ℤ) (z : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦
      UnitAddTorus.mFourierCoeff (fun θ ↦ f (x, θ, z, a)) l) ∧
    ∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin m)),
      iteratedFDeriv ℝ d (fun x' : EuclideanSpace ℝ (Fin m) ↦
        UnitAddTorus.mFourierCoeff (fun θ ↦ f (x', θ, z, a)) l) x =
      UnitAddTorus.mFourierCoeff
        (fun θ ↦ iteratedFDeriv ℝ d (fun x' ↦ f (x', θ, z, a)) x) l := by
  let g : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin m) → ℂ :=
    fun θ x ↦ UnitAddTorus.mFourier (-l) θ • f (x, θ, z, a)
  have hlift_cd := f.smooth z a
  have hslice_cd : ∀ θ : UnitAddTorus (Fin n), ContDiff ℝ ∞ (fun x ↦ f (x, θ, z, a)) := fun θ ↦ by
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ
    exact hlift_cd.comp (contDiff_id.prodMk contDiff_const)
  have hjets_f : ∀ k : ℕ, Continuous (fun p : UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      iteratedFDeriv ℝ k (fun x ↦ f (x, p.1, z, a)) p.2) := fun k ↦ by
    have hq : Topology.IsQuotientMap
        (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin m) ↦
          ((fun i ↦ (p.1 i : UnitAddCircle)), p.2)) :=
      (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.prodMap IsOpenQuotientMap.id).isQuotientMap
    rw [hq.continuous_iff]
    have heq : ((fun p : UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        iteratedFDeriv ℝ k (fun x ↦ f (x, p.1, z, a)) p.2) ∘
        fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin m) ↦
          ((fun i ↦ (p.1 i : UnitAddCircle)), p.2)) =
        (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin m) ↦
          (iteratedFDeriv ℝ k (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
            f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (p.2, p.1)).compContinuousLinearMap
            (fun _ ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (Fin n → ℝ))) :=
      funext fun ⟨y, x⟩ ↦ hlift_cd.contDiffAt.iteratedFDeriv_prod_left k (mod_cast le_top)
    rw [heq]
    let compInl :
        ((EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)) [×k]→L[ℝ] ℂ) →L[ℝ]
          ((EuclideanSpace ℝ (Fin m)) [×k]→L[ℝ] ℂ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (Fin n → ℝ))
    exact compInl.continuous.comp
      ((hlift_cd.continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_swap)
  have hg_cd : ∀ θ : UnitAddTorus (Fin n), ContDiffOn ℝ ∞ (g θ) Set.univ := fun θ ↦
    ((hslice_cd θ).const_smul (UnitAddTorus.mFourier (-l) θ)).contDiffOn
  have hg_jets : ∀ k : ℕ, ContinuousOn (fun p : UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      iteratedFDeriv ℝ k (g p.1) p.2) (Set.univ ×ˢ Set.univ) := fun k ↦ by
    rw [Set.univ_prod_univ, continuousOn_univ]
    have heq : (fun p : UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        iteratedFDeriv ℝ k (g p.1) p.2) =
        fun p ↦ UnitAddTorus.mFourier (-l) p.1 •
          iteratedFDeriv ℝ k (fun x ↦ f (x, p.1, z, a)) p.2 :=
      funext fun ⟨θ, x⟩ ↦ iteratedFDeriv_const_smul_apply' (a := UnitAddTorus.mFourier (-l) θ)
        ((hslice_cd θ).contDiffAt.of_le (mod_cast le_top))
    rw [heq]
    exact ((UnitAddTorus.mFourier (-l)).continuous.comp continuous_fst).smul (hjets_f k)
  have hfun_eq : (fun x : EuclideanSpace ℝ (Fin m) ↦
      UnitAddTorus.mFourierCoeff (fun θ ↦ f (x, θ, z, a)) l) =
      fun x ↦ ∫ θ : UnitAddTorus (Fin n), g θ x :=
    funext fun x ↦ TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume _ l
  rw [hfun_eq]
  refine ⟨contDiffOn_univ.1
      (TauCeti.contDiffOn_integral_of_continuous_jets isOpen_univ hg_cd hg_jets),
    fun d x ↦ ?_⟩
  rw [TauCeti.iteratedFDeriv_integral_of_continuous_jets
      isOpen_univ hg_cd hg_jets d (Set.mem_univ x),
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (.of_forall fun θ ↦
    iteratedFDeriv_const_smul_apply' (a := UnitAddTorus.mFourier (-l) θ)
      ((hslice_cd θ).contDiffAt.of_le (mod_cast le_top)))

private theorem partialFourier_decay_bound (f : ElementarySchwartz m n r F)
    (k₁ k₂ j d : ℕ) (x : EuclideanSpace ℝ (Fin m)) (l : Fin n → ℤ) (z : Fin r → ℤ) (a : F) :
    (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ j *
      ‖iteratedFDeriv ℝ d (fun x' : EuclideanSpace ℝ (Fin m) ↦
        UnitAddTorus.mFourierCoeff (fun θ ↦ f (x', θ, z, a)) l) x‖ ≤
      2 ^ (j + 1) * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (j + d) f) := by
  rw [(contDiff_partialFourier_aux f l z a).2 d x]
  let H : UnitAddTorus (Fin n) →
      ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin m)) ℂ :=
    fun θ ↦ iteratedFDeriv ℝ d (fun x' ↦ f (x', θ, z, a)) x
  have hH_cd : ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦ H (fun i ↦ (y i : UnitAddCircle))) := by
    have heq : (fun y : Fin n → ℝ ↦ H (fun i ↦ (y i : UnitAddCircle))) =
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin d ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (Fin n → ℝ))) ∘
        (fun y : Fin n → ℝ ↦ iteratedFDeriv ℝ d
          (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
            f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a)) (x, y)) :=
      funext fun y ↦ (f.smooth z a).contDiffAt.iteratedFDeriv_prod_left d (mod_cast le_top)
    rw [heq]
    have hD_cd : ContDiff ℝ ∞ (iteratedFDeriv ℝ d
        (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          f (xy.1, fun i ↦ (xy.2 i : UnitAddCircle), z, a))) :=
      (f.smooth z a).iteratedFDeriv_right (m := ∞) (by simp)
    exact (ContinuousLinearMap.contDiff _).comp (hD_cd.comp (contDiff_const.prodMk contDiff_id))
  have hwxz_pos : 0 < (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ := by positivity
  have h0 : ‖UnitAddTorus.mFourierCoeff H l‖ ≤
      seminorm k₁ k₂ d f / ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) := by
    refine TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun θ ↦ ?_) l
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ
    rw [le_div_iff₀' hwxz_pos]
    have h := norm_iteratedFDeriv_prod_right_iteratedFDeriv_prod_left_le (f.smooth z a) d 0 x y
    rw [norm_iteratedFDeriv_zero, Nat.zero_add] at h
    exact (mul_le_mul_of_nonneg_left h hwxz_pos.le).trans
      (pow_mul_iteratedFDeriv_le_seminorm k₁ k₂ d f x y z a)
  have hj : ‖l‖ ^ j * ‖UnitAddTorus.mFourierCoeff H l‖ ≤
      seminorm k₁ k₂ (j + d) f / ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) := by
    have hpi : ‖l‖ ^ j ≤ (2 * π * ‖l‖) ^ j :=
      pow_le_pow_left₀ (norm_nonneg l) (by nlinarith [Real.two_le_pi, norm_nonneg l]) j
    refine (mul_le_mul_of_nonneg_right hpi (norm_nonneg _)).trans ?_
    refine TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le
      (hH_cd.of_le (mod_cast le_top)) (fun y ↦ ?_) l
    rw [le_div_iff₀' hwxz_pos]
    exact (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_prod_right_iteratedFDeriv_prod_left_le (f.smooth z a) d j x y)
      hwxz_pos.le).trans (pow_mul_iteratedFDeriv_le_seminorm k₁ k₂ (j + d) f x y z a)
  have h1l : (1 + ‖l‖) ^ j * ‖UnitAddTorus.mFourierCoeff H l‖ ≤
      2 ^ (j + 1) * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (j + d) f) /
        ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) := by
    have hsum_nn : 0 ≤ seminorm k₁ k₂ d f + seminorm k₁ k₂ (j + d) f :=
      add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    have hpow : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ j)
    calc (1 + ‖l‖) ^ j * ‖UnitAddTorus.mFourierCoeff H l‖
        ≤ 2 ^ j * (1 + ‖l‖ ^ j) * ‖UnitAddTorus.mFourierCoeff H l‖ :=
          mul_le_mul_of_nonneg_right (one_add_pow_le (norm_nonneg l) j) (norm_nonneg _)
      _ = 2 ^ j * (‖UnitAddTorus.mFourierCoeff H l‖ +
            ‖l‖ ^ j * ‖UnitAddTorus.mFourierCoeff H l‖) := by ring
      _ ≤ 2 ^ j * (seminorm k₁ k₂ d f / ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) +
            seminorm k₁ k₂ (j + d) f / ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂)) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hj) (by positivity)
      _ = 2 ^ j * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (j + d) f) /
            ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) := by rw [← add_div, ← mul_div_assoc]
      _ ≤ 2 ^ (j + 1) * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (j + d) f) /
            ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hsum_nn) hwxz_pos.le
  have hmul := (le_div_iff₀' hwxz_pos).1 h1l
  linarith [mul_assoc ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) ((1 + ‖l‖) ^ j)
    ‖UnitAddTorus.mFourierCoeff H l‖]

private noncomputable def partialFourierSlice (f : ElementarySchwartz m n r F)
    (l : Fin n → ℤ) (z : Fin r → ℤ) (a : F) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) where
  toFun x := UnitAddTorus.mFourierCoeff (fun θ ↦ f (x, θ, z, a)) l
  smooth' := (contDiff_partialFourier_aux f l z a).1
  decay' k d := by
    refine ⟨2 * (seminorm k 0 d f + seminorm k 0 d f), fun x ↦ ?_⟩
    have h := partialFourier_decay_bound f k 0 0 d x l z a
    simp only [pow_zero, mul_one, zero_add, pow_one] at h
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (by linarith [norm_nonneg x]) k) (norm_nonneg _)).trans h

private theorem partialFourierSlice_seminorm_bound (f : ElementarySchwartz m n r F)
    (k₁ k₂ d : ℕ) (w : Fin (n + r) → ℤ) (a : F) :
    (1 + ‖w‖) ^ k₂ *
      SchwartzMap.seminorm ℂ k₁ d
        (partialFourierSlice f (fun i ↦ w (Fin.castAdd r i)) (fun j ↦ w (Fin.natAdd n j)) a) ≤
      2 ^ (k₂ + 1) * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (k₂ + d) f) := by
  let l : Fin n → ℤ := fun i ↦ w (Fin.castAdd r i)
  let z : Fin r → ℤ := fun j ↦ w (Fin.natAdd n j)
  have hw_eq : Fin.append l z = w := by
    ext idx; exact Fin.addCases (fun i ↦ by simp [l]) (fun j ↦ by simp [z]) idx
  have hnorm_w : 1 + ‖w‖ ≤ (1 + ‖z‖) * (1 + ‖l‖) := by
    have hmax : ‖w‖ = max ‖l‖ ‖z‖ := by conv_lhs => rw [← hw_eq]; exact norm_append_int l z
    rw [hmax]; have h1 := norm_nonneg l; have h2 := norm_nonneg z
    rcases max_cases ‖l‖ ‖z‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have hpos : 0 < (1 + ‖w‖) ^ k₂ := pow_pos (one_add_norm_pos w) k₂
  rw [← le_div_iff₀' hpos]
  refine SchwartzMap.seminorm_le_bound ℂ k₁ d _ (by positivity) fun x ↦ ?_
  rw [le_div_iff₀' hpos]
  have hle_x : ‖x‖ ^ k₁ ≤ (1 + ‖x‖) ^ k₁ :=
    pow_le_pow_left₀ (norm_nonneg x) (by linarith [norm_nonneg x]) k₁
  have hle_w : (1 + ‖w‖) ^ k₂ ≤ (1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ k₂ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (one_add_norm_pos w).le hnorm_w k₂
  calc (1 + ‖w‖) ^ k₂ * (‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ d (partialFourierSlice f l z a) x‖)
      = ‖x‖ ^ k₁ * (1 + ‖w‖) ^ k₂ * ‖iteratedFDeriv ℝ d (partialFourierSlice f l z a) x‖ := by ring
    _ ≤ (1 + ‖x‖) ^ k₁ * ((1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ k₂) *
          ‖iteratedFDeriv ℝ d (partialFourierSlice f l z a) x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hle_x hle_w (by positivity) (by positivity)) (norm_nonneg _)
    _ = (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ k₂ *
          ‖iteratedFDeriv ℝ d (partialFourierSlice f l z a) x‖ := by ring
    _ ≤ 2 ^ (k₂ + 1) * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (k₂ + d) f) :=
        partialFourier_decay_bound f k₁ k₂ k₂ d x l z a

private noncomputable def partialFourierForwardFun (f : ElementarySchwartz m n r F) (a : F) :
    LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ) where
  toFun w := partialFourierSlice f (fun i ↦ w (Fin.castAdd r i)) (fun j ↦ w (Fin.natAdd n j)) a
  decay' p hp k := by
    obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ) p hp
    let term : ℕ × ℕ → ℝ :=
      fun kd ↦ 2 ^ (k + 1) * (seminorm kd.1 k kd.2 f + seminorm kd.1 k (k + kd.2) f)
    have hterm_nn : ∀ kd : ℕ × ℕ, 0 ≤ term kd := fun kd ↦
      mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    refine ⟨(C : ℝ) * ∑ kd ∈ s, term kd, fun w ↦ ?_⟩
    have hpos : 0 < (1 + ‖w‖) ^ k := pow_pos (one_add_norm_pos w) k
    have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin m)) ℂ))
        (partialFourierSlice f (fun i ↦ w (Fin.castAdd r i)) (fun j ↦ w (Fin.natAdd n j)) a) ≤
        (∑ kd ∈ s, term kd) / (1 + ‖w‖) ^ k := by
      refine Seminorm.finset_sup_apply_le
        (div_nonneg (Finset.sum_nonneg fun kd _ ↦ hterm_nn kd) hpos.le) fun kd hkd ↦ ?_
      rw [le_div_iff₀' hpos, SchwartzMap.schwartzSeminormFamily_apply]
      exact (partialFourierSlice_seminorm_bound f kd.1 k kd.2 w a).trans
        (Finset.single_le_sum (fun kd' _ ↦ hterm_nn kd') hkd)
    calc (1 + ‖w‖) ^ k * p (partialFourierSlice f _ _ a)
        ≤ (1 + ‖w‖) ^ k * ((C : ℝ) * (s.sup (schwartzSeminormFamily ℂ _ ℂ)) _) :=
          mul_le_mul_of_nonneg_left (hs _) hpos.le
      _ ≤ (1 + ‖w‖) ^ k * ((C : ℝ) * ((∑ kd ∈ s, term kd) / (1 + ‖w‖) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup C.coe_nonneg) hpos.le
      _ = (C : ℝ) * ∑ kd ∈ s, term kd := by field_simp [hpos.ne']

private noncomputable def partialFourierForwardLM :
    ElementarySchwartz m n r F →ₗ[ℂ]
      (F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) where
  toFun := partialFourierForwardFun
  map_add' f g := funext fun a ↦ LocallyConvex.RapidSeqValued.ext fun w ↦ by
    ext x
    change UnitAddTorus.mFourierCoeff
        ((fun θ ↦ f (x, θ, _, a)) + fun θ ↦ g (x, θ, _, a)) _ = _
    have hf_sm : (fun θ ↦ f (x, θ, fun j ↦ w (Fin.natAdd n j), a)) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
      rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
      exact (f.smooth _ a).comp (contDiff_const.prodMk contDiff_id)
    have hg_sm : (fun θ ↦ g (x, θ, fun j ↦ w (Fin.natAdd n j), a)) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
      rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
      exact (g.smooth _ a).comp (contDiff_const.prodMk contDiff_id)
    exact UnitAddTorus.mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hf_sm)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hg_sm) _
  map_smul' c f := funext fun a ↦ LocallyConvex.RapidSeqValued.ext fun w ↦ by
    ext x
    change UnitAddTorus.mFourierCoeff (c • fun θ ↦ f (x, θ, _, a)) _ = _
    exact UnitAddTorus.mFourierCoeff_smul c _ _

private theorem continuous_partialFourierForwardLM :
    Continuous (partialFourierForwardLM (m := m) (n := n) (r := r) (F := F)) := by
  classical
  refine WithSeminorms.continuous_of_isBounded withSeminorms
    (withSeminorms_piRsvFamily m n r F) partialFourierForwardLM fun ⟨a, ⟨k₁, d⟩, k₂⟩ ↦ ?_
  let s : Finset (ℕ × ℕ × ℕ) := {(k₁, k₂, d), (k₁, k₂, k₂ + d)}
  let C : ℝ≥0 := ⟨2 ^ (k₂ + 2), by positivity⟩
  refine ⟨s, C, fun f ↦ ?_⟩
  change rsvSeminorm m n r k₁ d k₂ (partialFourierForwardFun f a) ≤
    (C : ℝ) * (s.sup (seminormFamily m n r F)) f
  rw [rsvSeminorm, LocallyConvex.RapidSeqValued.seminorm_le_iff]
  intro w
  have hm1 : (k₁, k₂, d) ∈ s := by simp [s]
  have hm2 : (k₁, k₂, k₂ + d) ∈ s := by simp [s]
  have hle1 : seminorm k₁ k₂ d f ≤ (s.sup (seminormFamily m n r F)) f :=
    Finset.le_sup (f := seminormFamily m n r F) hm1 f
  have hle2 : seminorm k₁ k₂ (k₂ + d) f ≤ (s.sup (seminormFamily m n r F)) f :=
    Finset.le_sup (f := seminormFamily m n r F) hm2 f
  calc (1 + ‖w‖) ^ k₂ * SchwartzMap.seminorm ℂ k₁ d (partialFourierForwardFun f a w)
      ≤ 2 ^ (k₂ + 1) * (seminorm k₁ k₂ d f + seminorm k₁ k₂ (k₂ + d) f) :=
        partialFourierSlice_seminorm_bound f k₁ k₂ d w a
    _ ≤ 2 ^ (k₂ + 1) * ((s.sup (seminormFamily m n r F)) f + (s.sup (seminormFamily m n r F)) f) :=
        mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (by positivity)
    _ = (C : ℝ) * (s.sup (seminormFamily m n r F)) f := by
        change _ = (2 ^ (k₂ + 2) : ℝ) * (s.sup (seminormFamily m n r F)) f; ring

/-! #### Shared Leibniz estimate and inverse partial Fourier synthesis -/

private theorem weighted_iteratedFDeriv_mul_le
    (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) {h : (Fin n → ℝ) → ℂ} (hh : ContDiff ℝ ∞ h)
    {M : ℝ} (k₁ d : ℕ) (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ)
    (hM : ∀ j ≤ d, ‖iteratedFDeriv ℝ j h y‖ ≤ M) :
    (1 + ‖x‖) ^ k₁ *
      ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        g xy.1 * h xy.2) (x, y)‖ ≤
      2 ^ k₁ * M * ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
        (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ k₁ i g) := by
  have hg_cd : ContDiff ℝ ∞ (⇑g ∘ (Prod.fst : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) → _)) :=
    (g.smooth ⊤).comp contDiff_fst
  have hh_cd : ContDiff ℝ ∞ (h ∘ (Prod.snd : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) → _)) :=
    hh.comp contDiff_snd
  have hleib := norm_iteratedFDeriv_mul_le hg_cd hh_cd (x, y) (n := d) (mod_cast le_top)
  have hwx : 0 ≤ (1 + ‖x‖) ^ k₁ := by positivity
  calc (1 + ‖x‖) ^ k₁ * ‖iteratedFDeriv ℝ d _ (x, y)‖
      ≤ (1 + ‖x‖) ^ k₁ * ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (⇑g ∘ Prod.fst) (x, y)‖ *
          ‖iteratedFDeriv ℝ (d - i) (h ∘ Prod.snd) (x, y)‖ :=
        mul_le_mul_of_nonneg_left hleib hwx
    _ = ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          ((1 + ‖x‖) ^ k₁ * ‖iteratedFDeriv ℝ i (⇑g ∘ Prod.fst) (x, y)‖) *
          ‖iteratedFDeriv ℝ (d - i) (h ∘ Prod.snd) (x, y)‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          (2 ^ k₁ * (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ k₁ i g)) * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (1 + ‖x‖) ^ k₁ * ‖iteratedFDeriv ℝ i (⇑g ∘ Prod.fst) (x, y)‖ ≤
            2 ^ k₁ * (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ k₁ i g) := by
          refine (mul_le_mul_of_nonneg_left
            (TauCeti.norm_iteratedFDeriv_comp_fst_le (x, y)) hwx).trans ?_
          have h0 := g.norm_iteratedFDeriv_le_seminorm ℂ i x
          have hk := g.le_seminorm ℂ k₁ i x
          calc (1 + ‖x‖) ^ k₁ * ‖iteratedFDeriv ℝ i g x‖
              ≤ 2 ^ k₁ * (1 + ‖x‖ ^ k₁) * ‖iteratedFDeriv ℝ i g x‖ :=
                mul_le_mul_of_nonneg_right (one_add_pow_le (norm_nonneg x) k₁) (norm_nonneg _)
            _ = 2 ^ k₁ * (‖iteratedFDeriv ℝ i g x‖ + ‖x‖ ^ k₁ * ‖iteratedFDeriv ℝ i g x‖) := by ring
            _ ≤ 2 ^ k₁ * (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ k₁ i g) :=
                mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)
        have h2 : ‖iteratedFDeriv ℝ (d - i) (h ∘ Prod.snd) (x, y)‖ ≤ M :=
          (TauCeti.norm_iteratedFDeriv_comp_snd_le (x, y)).trans (hM (d - i) (Nat.sub_le d i))
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
          (norm_nonneg _) (by positivity)
    _ = 2 ^ k₁ * M * ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ k₁ i g) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype F] in
private theorem backward_term_weighted_bound
    (u : F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (k₁ k₂ d : ℕ) (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ)
    (l : Fin n → ℤ) (z : Fin r → ℤ) (a : F) :
    (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
      ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        u a (Fin.append l z) xy.1 * UnitAddTorus.mFourier l (fun i ↦ (xy.2 i : UnitAddCircle)))
        (x, y)‖ ≤
      (2 ^ k₁ * (1 + 2 * π * n) ^ d *
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          (rsvSeminorm m n r 0 i (k₂ + d + (n + 1)) (u a) +
           rsvSeminorm m n r k₁ i (k₂ + d + (n + 1)) (u a))) *
        ((1 + ‖l‖) ^ (n + 1))⁻¹ := by
  let g := u a (Fin.append l z)
  let K : ℕ := k₂ + d + (n + 1)
  have h1l : 1 + ‖l‖ ≤ 1 + ‖Fin.append l z‖ := by
    rw [norm_append_int]; linarith [le_max_left ‖l‖ ‖z‖]
  have h1z : 1 + ‖z‖ ≤ 1 + ‖Fin.append l z‖ := by
    rw [norm_append_int]; linarith [le_max_right ‖l‖ ‖z‖]
  have hpow_lz : (1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ d * (1 + ‖l‖) ^ (n + 1) ≤
      (1 + ‖Fin.append l z‖) ^ K := by
    calc (1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ d * (1 + ‖l‖) ^ (n + 1)
        ≤ (1 + ‖Fin.append l z‖) ^ k₂ * (1 + ‖Fin.append l z‖) ^ d *
            (1 + ‖Fin.append l z‖) ^ (n + 1) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (one_add_norm_pos z).le h1z k₂)
            (pow_le_pow_left₀ (one_add_norm_pos l).le h1l d) (by positivity) (by positivity))
            (pow_le_pow_left₀ (one_add_norm_pos l).le h1l (n + 1)) (by positivity) (by positivity)
      _ = (1 + ‖Fin.append l z‖) ^ K := by dsimp only [K]; rw [← pow_add, ← pow_add]
  have hpos_l : 0 < (1 + ‖l‖) ^ (n + 1) := pow_pos (one_add_norm_pos l) (n + 1)
  rw [← div_eq_mul_inv, le_div_iff₀ hpos_l]
  have hm_cd : ContDiff ℝ ∞ (fun y' : Fin n → ℝ ↦
      UnitAddTorus.mFourier l (fun i ↦ (y' i : UnitAddCircle))) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions l)
  have hm_bd : ∀ j ≤ d, ‖iteratedFDeriv ℝ j (fun y' : Fin n → ℝ ↦
      UnitAddTorus.mFourier l (fun i ↦ (y' i : UnitAddCircle))) y‖ ≤
      (1 + 2 * π * n) ^ d * (1 + ‖l‖) ^ d := fun j hj ↦ by
    have hmf := TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_le l j y
    rw [Fintype.card_fin] at hmf
    have hn0 : (0 : ℝ) ≤ 2 * π * n := by positivity
    have hl0 : 0 ≤ ‖l‖ := norm_nonneg l
    have hbase : 2 * π * n * ‖l‖ ≤ (1 + 2 * π * n) * (1 + ‖l‖) := by nlinarith
    have h1le : 1 ≤ (1 + 2 * π * n) * (1 + ‖l‖) := by nlinarith
    exact hmf.trans ((pow_le_pow_left₀ (by positivity) hbase j).trans
      ((pow_le_pow_right₀ h1le hj).trans_eq (mul_pow _ _ d)))
  have hbase := weighted_iteratedFDeriv_mul_le g hm_cd k₁ d x y hm_bd
  set D : ℝ := ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
    g xy.1 * UnitAddTorus.mFourier l (fun i ↦ (xy.2 i : UnitAddCircle))) (x, y)‖
  set Sg : ℝ := ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
    (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ k₁ i g)
  have hSg_nn : 0 ≤ Sg := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  calc (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ * D * (1 + ‖l‖) ^ (n + 1)
      = ((1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ (n + 1)) * ((1 + ‖x‖) ^ k₁ * D) := by ring
    _ ≤ ((1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ (n + 1)) *
          (2 ^ k₁ * ((1 + 2 * π * n) ^ d * (1 + ‖l‖) ^ d) * Sg) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = 2 ^ k₁ * (1 + 2 * π * n) ^ d *
          ((1 + ‖z‖) ^ k₂ * (1 + ‖l‖) ^ d * (1 + ‖l‖) ^ (n + 1)) * Sg := by ring
    _ ≤ 2 ^ k₁ * (1 + 2 * π * n) ^ d * (1 + ‖Fin.append l z‖) ^ K * Sg :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_lz (by positivity)) hSg_nn
    _ = 2 ^ k₁ * (1 + 2 * π * n) ^ d *
          ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            ((1 + ‖Fin.append l z‖) ^ K * SchwartzMap.seminorm ℂ 0 i g +
             (1 + ‖Fin.append l z‖) ^ K * SchwartzMap.seminorm ℂ k₁ i g) := by
        dsimp only [Sg]; rw [mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 2 ^ k₁ * (1 + 2 * π * n) ^ d *
          ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            (rsvSeminorm m n r 0 i K (u a) + rsvSeminorm m n r k₁ i K (u a)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add
          (LocallyConvex.RapidSeqValued.pow_mul_seminorm_le_seminorm
            ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ).continuous_seminorm (0, i))
            K (u a) (Fin.append l z))
          (LocallyConvex.RapidSeqValued.pow_mul_seminorm_le_seminorm
            ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ).continuous_seminorm (k₁, i))
            K (u a) (Fin.append l z))) (Nat.cast_nonneg _)

private theorem summable_inv_one_add_norm_fin (n : ℕ) :
    Summable fun l : Fin n → ℤ ↦ ((1 + ‖l‖) ^ (n + 1))⁻¹ := by
  simpa only [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)

omit [Fintype F] in
private theorem partialFourierBackward_smooth_and_bound
    (u : F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (z : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
      ∑' l : Fin n → ℤ,
        u a (Fin.append l z) xy.1 * UnitAddTorus.mFourier l (fun i ↦ (xy.2 i : UnitAddCircle))) ∧
    ∀ (k₁ k₂ d : ℕ) (x : EuclideanSpace ℝ (Fin m)) (y : Fin n → ℝ),
      (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
        ‖iteratedFDeriv ℝ d (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
          ∑' l : Fin n → ℤ,
            u a (Fin.append l z) xy.1 *
              UnitAddTorus.mFourier l (fun i ↦ (xy.2 i : UnitAddCircle))) (x, y)‖ ≤
        (2 ^ k₁ * (1 + 2 * π * n) ^ d *
          ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            (rsvSeminorm m n r 0 i (k₂ + d + (n + 1)) (u a) +
             rsvSeminorm m n r k₁ i (k₂ + d + (n + 1)) (u a))) *
          ∑' l : Fin n → ℤ, ((1 + ‖l‖) ^ (n + 1))⁻¹ := by
  let term : (Fin n → ℤ) → EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) → ℂ :=
    fun l xy ↦ u a (Fin.append l z) xy.1 *
      UnitAddTorus.mFourier l (fun i ↦ (xy.2 i : UnitAddCircle))
  have hterm_cd : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (term l) := fun l ↦
    (((u a (Fin.append l z)).smooth ⊤).comp contDiff_fst).mul
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions l)).comp contDiff_snd)
  let M : ℕ → ℕ → ℕ → ℝ := fun k₁ k₂ d ↦
    2 ^ k₁ * (1 + 2 * π * n) ^ d *
      ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
        (rsvSeminorm m n r 0 i (k₂ + d + (n + 1)) (u a) +
         rsvSeminorm m n r k₁ i (k₂ + d + (n + 1)) (u a))
  have hterm_bd : ∀ (k : ℕ) (l : Fin n → ℤ) (xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)),
      ‖iteratedFDeriv ℝ k (term l) xy‖ ≤ M 0 0 k * ((1 + ‖l‖) ^ (n + 1))⁻¹ := fun k l xy ↦ by
    have h := backward_term_weighted_bound u 0 0 k xy.1 xy.2 l z a
    simpa only [M, pow_zero, one_mul, Prod.mk.eta] using h
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      Summable fun l : Fin n → ℤ ↦ M 0 0 k * ((1 + ‖l‖) ^ (n + 1))⁻¹ := fun k _ ↦
    (summable_inv_one_add_norm_fin n).mul_left (M 0 0 k)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun xy ↦ ∑' l, term l xy) :=
    contDiff_tsum hterm_cd hv_sum (fun k l xy _ ↦ hterm_bd k l xy)
  refine ⟨hcd, fun k₁ k₂ d x y ↦ ?_⟩
  rw [iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hterm_cd hv_sum
    (fun k l xy _ ↦ hterm_bd k l xy) (k := d) le_top (x, y)]
  have hhw : 0 < (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ := by positivity
  rw [← le_div_iff₀' hhw]
  have hsum_norm : Summable fun l : Fin n → ℤ ↦
      M k₁ k₂ d / ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) * ((1 + ‖l‖) ^ (n + 1))⁻¹ :=
    (summable_inv_one_add_norm_fin n).mul_left _
  have hpt : ∀ l : Fin n → ℤ, ‖iteratedFDeriv ℝ d (term l) (x, y)‖ ≤
      M k₁ k₂ d / ((1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂) * ((1 + ‖l‖) ^ (n + 1))⁻¹ := fun l ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀' hhw]
    exact backward_term_weighted_bound u k₁ k₂ d x y l z a
  have hsum_d : Summable fun l : Fin n → ℤ ↦ ‖iteratedFDeriv ℝ d (term l) (x, y)‖ :=
    hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  exact ((norm_tsum_le_tsum_norm hsum_d).trans
    (hsum_d.tsum_le_tsum hpt hsum_norm)).trans_eq (by rw [tsum_mul_left, div_mul_eq_mul_div])

private noncomputable def partialFourierBackwardFun
    (u : F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ElementarySchwartz m n r F where
  toFun p := ∑' l : Fin n → ℤ, u p.2.2.2 (Fin.append l p.2.2.1) p.1 * UnitAddTorus.mFourier l p.2.1
  smooth' z a := (partialFourierBackward_smooth_and_bound u z a).1
  decay' k₁ k₂ d := by
    let S : ℝ := ∑' l : Fin n → ℤ, ((1 + ‖l‖) ^ (n + 1))⁻¹
    let M : F → ℝ := fun a ↦
      (2 ^ k₁ * (1 + 2 * π * n) ^ d *
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          (rsvSeminorm m n r 0 i (k₂ + d + (n + 1)) (u a) +
           rsvSeminorm m n r k₁ i (k₂ + d + (n + 1)) (u a))) * S
    have hM_nn : ∀ a : F, 0 ≤ M a := fun a ↦
      mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))))
        (tsum_nonneg fun l ↦ inv_nonneg.2 (pow_nonneg (one_add_norm_pos l).le _))
    refine ⟨∑ a : F, M a, fun x y z a ↦ ?_⟩
    exact ((partialFourierBackward_smooth_and_bound u z a).2 k₁ k₂ d x y).trans
      (Finset.single_le_sum (fun a' _ ↦ hM_nn a') (Finset.mem_univ a))

omit [Fintype F] in
private theorem summable_backward_pointwise
    (u : F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (x : EuclideanSpace ℝ (Fin m)) (z : Fin r → ℤ) (a : F) :
    Summable fun l : Fin n → ℤ ↦ ‖u a (Fin.append l z) x‖ := by
  have hbound : ∀ l : Fin n → ℤ,
      ‖u a (Fin.append l z) x‖ ≤
        rsvSeminorm m n r 0 0 (n + 1) (u a) * ((1 + ‖l‖) ^ (n + 1))⁻¹ := fun l ↦ by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (one_add_norm_pos l) (n + 1))]
    have h1l : 1 + ‖l‖ ≤ 1 + ‖Fin.append l z‖ := by
      rw [norm_append_int]; linarith [le_max_left ‖l‖ ‖z‖]
    calc ‖u a (Fin.append l z) x‖ * (1 + ‖l‖) ^ (n + 1)
        = (1 + ‖l‖) ^ (n + 1) * ‖u a (Fin.append l z) x‖ := mul_comm _ _
      _ ≤ (1 + ‖Fin.append l z‖) ^ (n + 1) *
            SchwartzMap.seminorm ℂ 0 0 (u a (Fin.append l z)) :=
          mul_le_mul (pow_le_pow_left₀ (one_add_norm_pos l).le h1l (n + 1))
            ((u a (Fin.append l z)).norm_le_seminorm ℂ x) (norm_nonneg _) (by positivity)
      _ ≤ rsvSeminorm m n r 0 0 (n + 1) (u a) :=
          LocallyConvex.RapidSeqValued.pow_mul_seminorm_le_seminorm
            ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ).continuous_seminorm (0, 0))
            (n + 1) (u a) (Fin.append l z)
  exact ((summable_inv_one_add_norm_fin n).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hbound

private noncomputable def partialFourierBackwardLM :
    (F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) →ₗ[ℂ]
      ElementarySchwartz m n r F where
  toFun := partialFourierBackwardFun
  map_add' u v := ext fun ⟨x, θ, z, a⟩ ↦ by
    change ∑' l : Fin n → ℤ, (u a (Fin.append l z) x + v a (Fin.append l z) x) *
        UnitAddTorus.mFourier l θ =
      (∑' l : Fin n → ℤ, u a (Fin.append l z) x * UnitAddTorus.mFourier l θ) +
      (∑' l : Fin n → ℤ, v a (Fin.append l z) x * UnitAddTorus.mFourier l θ)
    have hsu : Summable fun l : Fin n → ℤ ↦ u a (Fin.append l z) x * UnitAddTorus.mFourier l θ :=
      Summable.of_norm <| by
        simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using
          summable_backward_pointwise u x z a
    have hsv : Summable fun l : Fin n → ℤ ↦ v a (Fin.append l z) x * UnitAddTorus.mFourier l θ :=
      Summable.of_norm <| by
        simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using
          summable_backward_pointwise v x z a
    simp_rw [add_mul]; exact hsu.tsum_add hsv
  map_smul' c u := ext fun ⟨x, θ, z, a⟩ ↦ by
    change ∑' l : Fin n → ℤ, (c * u a (Fin.append l z) x) * UnitAddTorus.mFourier l θ =
      c * ∑' l : Fin n → ℤ, u a (Fin.append l z) x * UnitAddTorus.mFourier l θ
    simp_rw [mul_assoc]; exact tsum_mul_left

private theorem continuous_partialFourierBackwardLM :
    Continuous (partialFourierBackwardLM (m := m) (n := n) (r := r) (F := F)) := by
  classical
  refine WithSeminorms.continuous_of_isBounded (withSeminorms_piRsvFamily m n r F)
    withSeminorms partialFourierBackwardLM fun ⟨k₁, k₂, d⟩ ↦ ?_
  let K : ℕ := k₂ + d + (n + 1)
  let s : Finset (F × (ℕ × ℕ) × ℕ) :=
    Finset.univ.biUnion fun a : F ↦
      (Finset.range (d + 1)).biUnion fun i ↦ {(a, (0, i), K), (a, (k₁, i), K)}
  let S : ℝ := ∑' l : Fin n → ℤ, ((1 + ‖l‖) ^ (n + 1))⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun l ↦ inv_nonneg.2 (pow_nonneg (one_add_norm_pos l).le _)
  let Cval : ℝ := 2 ^ k₁ * (1 + 2 * π * n) ^ d * (2 * (2 : ℝ) ^ d) * S
  let C : ℝ≥0 := ⟨Cval, by positivity⟩
  refine ⟨s, C, fun u ↦ ?_⟩
  change seminorm k₁ k₂ d (partialFourierBackwardFun u) ≤
    (C : ℝ) * (s.sup (piRsvFamily m n r F)) u
  refine (seminorm_le_iff k₁ k₂ d _ (mul_nonneg C.coe_nonneg (apply_nonneg _ _))).2 fun x y z a ↦ ?_
  refine ((partialFourierBackward_smooth_and_bound u z a).2 k₁ k₂ d x y).trans ?_
  have hsum_le : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
      (rsvSeminorm m n r 0 i K (u a) + rsvSeminorm m n r k₁ i K (u a)) ≤
      (2 * (2 : ℝ) ^ d) * (s.sup (piRsvFamily m n r F)) u := by
    have hterm : ∀ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
        (rsvSeminorm m n r 0 i K (u a) + rsvSeminorm m n r k₁ i K (u a)) ≤
        (d.choose i : ℝ) * (2 * (s.sup (piRsvFamily m n r F)) u) := fun i hi ↦ by
      have hm1 : (a, (0, i), K) ∈ s := by
        simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨a, i, hi, Or.inl rfl⟩
      have hm2 : (a, (k₁, i), K) ∈ s := by
        simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨a, i, hi, Or.inr rfl⟩
      have h1 : rsvSeminorm m n r 0 i K (u a) ≤ (s.sup (piRsvFamily m n r F)) u :=
        Finset.le_sup (f := piRsvFamily m n r F) hm1 u
      have h2 : rsvSeminorm m n r k₁ i K (u a) ≤ (s.sup (piRsvFamily m n r F)) u :=
        Finset.le_sup (f := piRsvFamily m n r F) hm2 u
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    calc ∑ i ∈ Finset.range (d + 1), _
        ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * (2 * (s.sup (piRsvFamily m n r F)) u) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) * (2 * (s.sup (piRsvFamily m n r F)) u) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ d * (2 * (s.sup (piRsvFamily m n r F)) u) := by
          have hch : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) = (2 : ℝ) ^ d := by
            exact_mod_cast Nat.sum_range_choose d
          rw [hch]
      _ = (2 * (2 : ℝ) ^ d) * (s.sup (piRsvFamily m n r F)) u := by ring
  calc (2 ^ k₁ * (1 + 2 * π * n) ^ d * ∑ i ∈ Finset.range (d + 1), _) * S
      ≤ (2 ^ k₁ * (1 + 2 * π * n) ^ d *
          ((2 * (2 : ℝ) ^ d) * (s.sup (piRsvFamily m n r F)) u)) * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hS
    _ = (C : ℝ) * (s.sup (piRsvFamily m n r F)) u := by
        change _ = Cval * (s.sup (piRsvFamily m n r F)) u; dsimp only [Cval]; ring

/-- Canonical topological linear isomorphism
`ElementarySchwartz m n r F ≃L[ℂ] (F → RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))`
given by taking partial Fourier coefficients along the torus factor `UnitAddTorus (Fin n)` and
grouping the dual frequency `l : Fin n → ℤ` with the discrete lattice coordinate `z : Fin r → ℤ`
via `Fin.append l z`. -/
noncomputable def partialFourierCLE :
    ElementarySchwartz m n r F ≃L[ℂ]
      (F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) where
  toLinearMap := partialFourierForwardLM
  invFun := partialFourierBackwardLM
  left_inv f := ext fun ⟨x, θ, z, a⟩ ↦ by
    change ∑' l : Fin n → ℤ,
      UnitAddTorus.mFourierCoeff
          (fun θ' ↦ f (x, θ', fun j ↦ Fin.append l z (Fin.natAdd n j), a))
          (fun i ↦ Fin.append l z (Fin.castAdd r i)) *
        UnitAddTorus.mFourier l θ = f (x, θ, z, a)
    simp only [Fin.append_left, Fin.append_right]
    have hf_sm : (fun θ' ↦ f (x, θ', z, a)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
      rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
      exact (f.smooth z a).comp (contDiff_const.prodMk contDiff_id)
    have hhas := Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hf_sm) θ
    simpa only [Pi.smul_apply, smul_eq_mul] using hhas.tsum_eq
  right_inv u := funext fun a ↦ LocallyConvex.RapidSeqValued.ext fun w ↦ by
    ext x
    let l₀ : Fin n → ℤ := fun i ↦ w (Fin.castAdd r i)
    let z : Fin r → ℤ := fun j ↦ w (Fin.natAdd n j)
    have hw_eq : Fin.append l₀ z = w := by
      ext idx; exact Fin.addCases (fun i ↦ by simp [l₀]) (fun j ↦ by simp [z]) idx
    change UnitAddTorus.mFourierCoeff
      (fun θ ↦ ∑' l : Fin n → ℤ, u a (Fin.append l z) x * UnitAddTorus.mFourier l θ) l₀ = u a w x
    have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
      (c := fun l : Fin n → ℤ ↦ u a (Fin.append l z) x)
      (summable_backward_pointwise u x z a) l₀
    simpa only [smul_eq_mul, hw_eq] using hcoeff
  continuous_toFun := continuous_partialFourierForwardLM
  continuous_invFun := continuous_partialFourierBackwardLM

@[simp]
theorem partialFourierCLE_apply (f : ElementarySchwartz m n r F) (a : F)
    (l : Fin n → ℤ) (z : Fin r → ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    partialFourierCLE f a (Fin.append l z) x =
      UnitAddTorus.mFourierCoeff (fun θ ↦ f (x, θ, z, a)) l := by
  change UnitAddTorus.mFourierCoeff
    (fun θ ↦ f (x, θ, fun j ↦ Fin.append l z (Fin.natAdd n j), a))
    (fun i ↦ Fin.append l z (Fin.castAdd r i)) = _
  simp only [Fin.append_left, Fin.append_right]

@[simp]
theorem partialFourierCLE_symm_apply
    (u : F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (x : EuclideanSpace ℝ (Fin m)) (θ : UnitAddTorus (Fin n)) (z : Fin r → ℤ) (a : F) :
    partialFourierCLE.symm u (x, θ, z, a) =
      ∑' l : Fin n → ℤ, u a (Fin.append l z) x * UnitAddTorus.mFourier l θ := by rfl

end PartialFourier

/-! ### Completeness and Fréchet structure -/

section CompletenessAndFrechet

variable {m n r : ℕ} {F : Type*} [Fintype F]

/-- `ElementarySchwartz m n r F` is a complete uniform space, transported from
`F → LocallyConvex.RapidSeqValued (n + r) 𝓢(EuclideanSpace ℝ (Fin m), ℂ)` via
`partialFourierCLE`. -/
instance instCompleteSpace : CompleteSpace (ElementarySchwartz m n r F) := by
  let e := partialFourierCLE (m := m) (n := n) (r := r) (F := F)
  have huc : UniformContinuous e :=
    uniformContinuous_of_continuousAt_zero e.toAddMonoidHom e.continuous.continuousAt
  refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map huc)
  refine ⟨e.symm y, ?_⟩
  change Tendsto (fun x ↦ x) l (𝓝 (e.symm y))
  have hconv : Tendsto (e.symm ∘ e) l (𝓝 (e.symm y)) := (e.symm.continuous.tendsto y).comp hy
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hconv

/-- `ElementarySchwartz m n r F` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (ElementarySchwartz m n r F) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

end CompletenessAndFrechet

/-! ### Pure-tensor product construction -/

section PureTensor

variable {m n r : ℕ} {F : Type*} [Fintype F]

/-- Pure-tensor element of `ElementarySchwartz m n r F` formed from a Schwartz function on `ℝ^m`,
a smooth function on `UnitAddTorus (Fin n)`, a rapidly decreasing sequence on `Fin r → ℤ`, and a
function on the finite type `F`:
`(x, θ, z, γ) ↦ f₁ x * f₂ θ * a z * c γ`. -/
noncomputable def ofProd
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (a : LocallyConvex.RapidSeq r) (c : F → ℂ) :
    ElementarySchwartz m n r F where
  toFun p := f₁ p.1 * (f₂ : UnitAddTorus (Fin n) → ℂ) p.2.1 * a p.2.2.1 * c p.2.2.2
  smooth' z γ := by
    dsimp only
    have h1 : ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦ f₁ xy.1) :=
      (f₁.smooth ⊤).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        (f₂ : UnitAddTorus (Fin n) → ℂ) (fun i ↦ (xy.2 i : UnitAddCircle))) :=
      (TauCeti.UnitAddTorus.mem_smoothFunctions.1 f₂.2).comp contDiff_snd
    exact ((h1.mul h2).mul contDiff_const).mul contDiff_const
  decay' k₁ k₂ d := by
    obtain ⟨M₂, hM₂⟩ := TauCeti.UnitAddTorus.exists_derivBound f₂.2 d
    let C_F : ℝ := ∑ γ : F, ‖c γ‖
    let C_1 : ℝ := 2 ^ k₁ * M₂ * ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
      (SchwartzMap.seminorm ℂ 0 i f₁ + SchwartzMap.seminorm ℂ k₁ i f₁)
    refine ⟨C_1 * LocallyConvex.RapidSeq.seminorm k₂ a * C_F, fun x y z γ ↦ ?_⟩
    dsimp only
    have hf₂_cd : ContDiff ℝ ∞ (fun y' : Fin n → ℝ ↦
        (f₂ : UnitAddTorus (Fin n) → ℂ) (fun i ↦ (y' i : UnitAddCircle))) :=
      TauCeti.UnitAddTorus.mem_smoothFunctions.1 f₂.2
    have hconst_eq : (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f₁ xy.1 * (f₂ : UnitAddTorus (Fin n) → ℂ) (fun i ↦ (xy.2 i : UnitAddCircle)) *
          a z * c γ) =
        fun xy ↦ (a z * c γ) •
          (f₁ xy.1 * (f₂ : UnitAddTorus (Fin n) → ℂ) (fun i ↦ (xy.2 i : UnitAddCircle))) := by
      funext xy; simp only [smul_eq_mul]; ring
    have hprod_cd : ContDiff ℝ ∞ (fun xy : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) ↦
        f₁ xy.1 * (f₂ : UnitAddTorus (Fin n) → ℂ) (fun i ↦ (xy.2 i : UnitAddCircle))) :=
      ((f₁.smooth ⊤).comp contDiff_fst).mul (hf₂_cd.comp contDiff_snd)
    rw [hconst_eq, iteratedFDeriv_const_smul_apply'
      (hprod_cd.contDiffAt.of_le (mod_cast le_top)), norm_smul, norm_mul]
    have hprod_le := weighted_iteratedFDeriv_mul_le f₁ hf₂_cd k₁ d x y
      (fun j hj ↦ hM₂.norm_iteratedFDeriv_le hj y)
    have hC1_nn : 0 ≤ C_1 := mul_nonneg (mul_nonneg (by positivity) hM₂.nonneg)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
    calc (1 + ‖x‖) ^ k₁ * (1 + ‖z‖) ^ k₂ *
          (‖a z‖ * ‖c γ‖ * ‖iteratedFDeriv ℝ d _ (x, y)‖)
        = ((1 + ‖x‖) ^ k₁ * ‖iteratedFDeriv ℝ d _ (x, y)‖) *
            ((1 + ‖z‖) ^ k₂ * ‖a z‖) * ‖c γ‖ := by ring
      _ ≤ C_1 * LocallyConvex.RapidSeq.seminorm k₂ a * C_F :=
          mul_le_mul (mul_le_mul hprod_le
            (LocallyConvex.RapidSeq.pow_mul_norm_le_seminorm k₂ a z) (by positivity) hC1_nn)
            (Finset.single_le_sum (fun γ' _ ↦ norm_nonneg (c γ')) (Finset.mem_univ γ))
            (norm_nonneg _) (mul_nonneg hC1_nn (apply_nonneg _ _))

@[simp]
theorem ofProd_apply
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (a : LocallyConvex.RapidSeq r) (c : F → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (θ : UnitAddTorus (Fin n)) (z : Fin r → ℤ) (γ : F) :
    ofProd f₁ f₂ a c (x, θ, z, γ) = f₁ x * (f₂ : UnitAddTorus (Fin n) → ℂ) θ * a z * c γ := by rfl

@[simp]
theorem partialFourierCLE_ofProd
    (f₁ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (f₂ : TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (a : LocallyConvex.RapidSeq r) (c : F → ℂ)
    (γ : F) (l : Fin n → ℤ) (z : Fin r → ℤ) :
    partialFourierCLE (ofProd f₁ f₂ a c) γ (Fin.append l z) =
      (UnitAddTorus.mFourierCoeff (f₂ : UnitAddTorus (Fin n) → ℂ) l * a z * c γ) • f₁ := by
  ext x
  rw [partialFourierCLE_apply]
  have heq : (fun θ : UnitAddTorus (Fin n) ↦ ofProd f₁ f₂ a c (x, θ, z, γ)) =
      (f₁ x * a z * c γ) • (f₂ : UnitAddTorus (Fin n) → ℂ) := by
    funext θ; simp only [ofProd_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, UnitAddTorus.mFourierCoeff_smul]
  simp only [smul_apply, smul_eq_mul]; ring

end PureTensor

end ElementarySchwartz
