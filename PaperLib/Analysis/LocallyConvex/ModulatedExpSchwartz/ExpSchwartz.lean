/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Frechet

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Exponentially Rapidly Decreasing Smooth Functions and Twisted Periodization

This module develops the Fréchet space `PaperLib.LocallyConvex.ExpSchwartzMap E F` of smooth
functions `f : E → F` whose derivatives of all orders decay faster than `exp (-k * ‖x‖)` for
every `k : ℕ`, together with its canonical maps and the one-dimensional difference operator and
twisted periodization on `ExpSchwartzMap ℝ ℂ`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.LocallyConvex.ExpSchwartzMap`: smooth functions with exponential decay of all
  derivatives.
- `PaperLib.LocallyConvex.ExpSchwartzMap.seminorm`, `withSeminorms`, `instCompleteSpace`,
  `isFrechetSpace`: exponential seminorm family, uniform completeness, and Fréchet space structure.
- `PaperLib.LocallyConvex.ExpSchwartzMap.translateCLM`, `ofSupportedInCLM`,
  `isClosedEmbedding_ofSupportedInCLM`, `toSchwartzCLM`: translation automorphisms, closed
  embeddings of compactly supported smooth functions, and inclusion into Schwartz space.
- `PaperLib.LocallyConvex.ExpSchwartzMap.diffOpCLM`, `diffOpCLM_injective`, `periodize`,
  `summable_periodize`, `periodizeEvalCLM`, `contDiff_periodize`, `periodize_add_period`,
  `periodize_add_zsmul`, `mem_range_diffOpCLM_iff`, `isClosed_range_diffOpCLM`,
  `exists_supportedIn_sub_mem_range_diffOpCLM`: difference operator, twisted periodization,
  closed-range characterization, and compactly supported representatives modulo the range.
- `PaperLib.LocallyConvex.ExpSchwartzMap.gaussian`, `gaussian_ne_zero`,
  `exists_periodize_ne_zero`: concrete nonvanishing witnesses.

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in Mathematics,
  Springer-Verlag, Berlin (2003), doi:10.1007/978-3-642-61497-2.
- R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Graduate Texts in
  Mathematics **2**, Clarendon Press, Oxford (1997), doi:10.1093/oso/9780198514855.001.0001.
- R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. (2005), doi:10.1215/s0012-7094-04-12734-4.
- A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. (1964),
  doi:10.1007/bf02391012.
-/

public section

open Filter Set Topology
open scoped BigOperators BoundedContinuousFunction Distributions NNReal SchwartzMap Uniformity

namespace PaperLib.LocallyConvex

/-! ### Exponentially rapidly decreasing smooth functions -/

/-- A smooth function `E → F` is exponentially rapidly decreasing if every iterated Fréchet
derivative decays faster than `exp (-k * ‖x‖)` for every `k : ℕ`. -/
structure ExpSchwartzMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying function `E → F`. -/
  toFun : E → F
  /-- Every exponentially rapidly decreasing function is smooth. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- Every iterated Fréchet derivative decays faster than `exp (-k * ‖x‖)`. -/
  decay' : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : E,
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n toFun x‖ ≤ C

namespace ExpSchwartzMap

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coercion from `ExpSchwartzMap E F` to functions `E → F`. -/
@[macro_inline]
instance instFunLike : FunLike (ExpSchwartzMap E F) E F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise evaluation of a constructed `ExpSchwartzMap`. -/
@[simp]
theorem coe_mk (f : E → F) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hd : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : E,
      Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ C) (x : E) :
    (⟨f, hs, hd⟩ : ExpSchwartzMap E F) x = f x := by rfl

/-- Extensionality for exponentially rapidly decreasing smooth functions. -/
@[ext]
theorem ext {f g : ExpSchwartzMap E F} (h : ∀ x : E, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every function in `ExpSchwartzMap E F` is `C^n` for any `n : ℕ∞`. -/
@[fun_prop]
theorem smooth (f : ExpSchwartzMap E F) (n : ℕ∞) : ContDiff ℝ n f :=
  f.smooth'.of_le (mod_cast le_top)

/-- Every function in `ExpSchwartzMap E F` is `C^n` at any point. -/
@[fun_prop]
theorem contDiffAt (f : ExpSchwartzMap E F) (n : ℕ∞) {x : E} : ContDiffAt ℝ n f x :=
  (f.smooth n).contDiffAt

/-- Every function in `ExpSchwartzMap E F` is continuous. -/
@[continuity, fun_prop]
protected theorem continuous (f : ExpSchwartzMap E F) : Continuous f :=
  (f.smooth 0).continuous

/-- `ExpSchwartzMap E F` embeds into continuous maps `E → F`. -/
instance instContinuousMapClass : ContinuousMapClass (ExpSchwartzMap E F) E F where
  map_continuous := ExpSchwartzMap.continuous

/-- Every function in `ExpSchwartzMap E F` admits a strictly positive exponential decay bound for
each weight order `k` and derivative order `n`. -/
theorem decay (f : ExpSchwartzMap E F) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' k n
  exact ⟨max C 1, by positivity, fun x ↦ (hC x).trans (le_max_left _ _)⟩

private theorem decay_add_le_aux (k n : ℕ) (f g : ExpSchwartzMap E F) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n ((f : E → F) + (g : E → F)) x‖ ≤
      Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ +
        Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n g x‖ := by
  rw [← mul_add]; gcongr
  rw [iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt]
  exact norm_add_le _ _

private theorem decay_neg_aux (k n : ℕ) (f : ExpSchwartzMap E F) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n (-f : E → F) x‖ =
      Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ := by
  rw [iteratedFDeriv_neg_apply, norm_neg]

private theorem decay_smul_aux {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (k n : ℕ) (f : ExpSchwartzMap E F) (c : 𝕜) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n (c • (f : E → F)) x‖ =
      ‖c‖ * (Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖) := by
  rw [iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, norm_smul]; ring

/-! ### Algebraic structure -/

/-- Scalar multiplication on `ExpSchwartzMap E F` by a normed field acting on `F`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    SMul 𝕜 (ExpSchwartzMap E F) :=
  ⟨fun c f ↦
    { toFun := c • (f : E → F)
      smooth' := (f.smooth ⊤).const_smul c
      decay' := fun k n ↦ let ⟨C, hC⟩ := f.decay' k n; ⟨‖c‖ * C, fun x ↦ by
        rw [decay_smul_aux]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩ }⟩

/-- Evaluation of scalar multiplication on `ExpSchwartzMap E F` is pointwise. -/
instance instIsSMulApply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    IsSMulApply 𝕜 (ExpSchwartzMap E F) where

/-- Scalar tower compatibility on `ExpSchwartzMap E F`. -/
instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F] [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] :
    IsScalarTower 𝕜 𝕜' (ExpSchwartzMap E F) :=
  FunLike.isScalarTower

/-- Commuting scalar actions on `ExpSchwartzMap E F`. -/
instance instSMulCommClass {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F] [SMulCommClass 𝕜 𝕜' F] :
    SMulCommClass 𝕜 𝕜' (ExpSchwartzMap E F) :=
  FunLike.smulCommClass

/-- Natural scalar multiplication on `ExpSchwartzMap E F`. -/
instance instNSMul : SMul ℕ (ExpSchwartzMap E F) :=
  ⟨fun c f ↦
    { toFun := c • (f : E → F)
      smooth' := (f.smooth ⊤).const_smul c
      decay' := fun k n ↦ let ⟨C, hC⟩ := f.decay' k n; ⟨‖(c : ℝ)‖ * C, fun x ↦ by
        rw [← Nat.cast_smul_eq_nsmul ℝ, decay_smul_aux]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩ }⟩

/-- Evaluation of natural scalar multiplication on `ExpSchwartzMap E F` is pointwise. -/
instance instIsNSMulApply : IsSMulApply ℕ (ExpSchwartzMap E F) where

/-- Integer scalar multiplication on `ExpSchwartzMap E F`. -/
instance instZSMul : SMul ℤ (ExpSchwartzMap E F) :=
  ⟨fun c f ↦
    { toFun := c • (f : E → F)
      smooth' := (f.smooth ⊤).const_smul c
      decay' := fun k n ↦ let ⟨C, hC⟩ := f.decay' k n; ⟨‖(c : ℝ)‖ * C, fun x ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ, decay_smul_aux]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩ }⟩

/-- Evaluation of integer scalar multiplication on `ExpSchwartzMap E F` is pointwise. -/
instance instIsZSMulApply : IsSMulApply ℤ (ExpSchwartzMap E F) where

/-- The zero function in `ExpSchwartzMap E F`. -/
instance instZero : Zero (ExpSchwartzMap E F) :=
  ⟨{ toFun := fun _ ↦ 0, smooth' := contDiff_const, decay' := fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩ }⟩

/-- `ExpSchwartzMap E F` is inhabited by `0`. -/
instance instInhabited : Inhabited (ExpSchwartzMap E F) := ⟨0⟩

/-- Evaluation of `0 : ExpSchwartzMap E F` is pointwise zero. -/
instance instIsZeroApply : IsZeroApply (ExpSchwartzMap E F) where

/-- Negation on `ExpSchwartzMap E F`. -/
instance instNeg : Neg (ExpSchwartzMap E F) :=
  ⟨fun f ↦
    { toFun := -f
      smooth' := (f.smooth ⊤).neg
      decay' := fun k n ↦ let ⟨C, hC⟩ := f.decay' k n; ⟨C, fun x ↦ by
        rw [decay_neg_aux]; exact hC x⟩ }⟩

/-- Evaluation of negation on `ExpSchwartzMap E F` is pointwise. -/
instance instIsNegApply : IsNegApply (ExpSchwartzMap E F) where

/-- Addition on `ExpSchwartzMap E F`. -/
instance instAdd : Add (ExpSchwartzMap E F) :=
  ⟨fun f g ↦
    { toFun := f + g
      smooth' := (f.smooth ⊤).add (g.smooth ⊤)
      decay' := fun k n ↦ let ⟨C₁, hC₁⟩ := f.decay' k n; let ⟨C₂, hC₂⟩ := g.decay' k n
        ⟨C₁ + C₂, fun x ↦ by
          exact (decay_add_le_aux k n f g x).trans (add_le_add (hC₁ x) (hC₂ x))⟩ }⟩

/-- Evaluation of addition on `ExpSchwartzMap E F` is pointwise. -/
instance instIsAddApply : IsAddApply (ExpSchwartzMap E F) where

/-- Subtraction on `ExpSchwartzMap E F`. -/
instance instSub : Sub (ExpSchwartzMap E F) :=
  ⟨fun f g ↦
    { toFun := f - g
      smooth' := (f.smooth ⊤).sub (g.smooth ⊤)
      decay' := fun k n ↦ let ⟨C₁, hC₁⟩ := f.decay' k n; let ⟨C₂, hC₂⟩ := g.decay' k n
        ⟨C₁ + C₂, fun x ↦ by
          rw [sub_eq_add_neg]
          refine (decay_add_le_aux k n f (-g) x).trans ?_
          rw [show Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n (⇑(-g)) x‖ =
            Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n g x‖ from decay_neg_aux k n g x]
          exact add_le_add (hC₁ x) (hC₂ x)⟩ }⟩

/-- Evaluation of subtraction on `ExpSchwartzMap E F` is pointwise. -/
instance instIsSubApply : IsSubApply (ExpSchwartzMap E F) where

/-- Additive commutative group structure on `ExpSchwartzMap E F`. -/
instance instAddCommGroup : AddCommGroup (ExpSchwartzMap E F) :=
  fast_instance% FunLike.addCommGroup

/-- `𝕜`-module structure on `ExpSchwartzMap E F` for any normed field `𝕜` acting compatibly on
`F`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    Module 𝕜 (ExpSchwartzMap E F) :=
  fast_instance% FunLike.module

/-! ### Seminorms and Fréchet topology -/

private noncomputable def seminormAux (k n : ℕ) (f : ExpSchwartzMap E F) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ ∀ x : E, Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ c }

private theorem seminormAux_nonneg (k n : ℕ) (f : ExpSchwartzMap E F) :
    0 ≤ seminormAux k n f :=
  let ⟨M, hMp, hMb⟩ := f.decay k n
  le_csInf ⟨M, hMp.le, hMb⟩ fun _ ⟨hc, _⟩ ↦ hc

private theorem le_seminormAux (k n : ℕ) (f : ExpSchwartzMap E F) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ seminormAux k n f :=
  let ⟨M, hMp, hMb⟩ := f.decay k n
  le_csInf ⟨M, hMp.le, hMb⟩ fun _ ⟨_, h⟩ ↦ h x

private theorem seminormAux_le_bound (k n : ℕ) (f : ExpSchwartzMap E F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : E, Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    seminormAux k n f ≤ M :=
  csInf_le ⟨0, fun _ ⟨hc, _⟩ ↦ hc⟩ ⟨hM0, hM⟩

private theorem seminormAux_zero (k n : ℕ) : seminormAux k n (0 : ExpSchwartzMap E F) = 0 :=
  le_antisymm (seminormAux_le_bound k n 0 le_rfl fun _ ↦ by simp [FunLike.coe_zero])
    (seminormAux_nonneg k n 0)

private theorem seminormAux_add_le (k n : ℕ) (f g : ExpSchwartzMap E F) :
    seminormAux k n (f + g) ≤ seminormAux k n f + seminormAux k n g :=
  seminormAux_le_bound k n (f + g)
    (add_nonneg (seminormAux_nonneg k n f) (seminormAux_nonneg k n g))
    fun x ↦ (decay_add_le_aux k n f g x).trans
      (add_le_add (le_seminormAux k n f x) (le_seminormAux k n g x))

private theorem seminormAux_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (k n : ℕ) (c : 𝕜) (f : ExpSchwartzMap E F) :
    seminormAux k n (c • f) ≤ ‖c‖ * seminormAux k n f :=
  seminormAux_le_bound k n (c • f) (mul_nonneg (norm_nonneg c) (seminormAux_nonneg k n f))
    fun x ↦ by
      change Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n (c • (f : E → F)) x‖ ≤ _
      rw [decay_smul_aux]; exact mul_le_mul_of_nonneg_left (le_seminormAux k n f x) (norm_nonneg c)

/-- The `(k, n)`-seminorm on `ExpSchwartzMap E F`, given by the least nonnegative upper bound on
`exp (k * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖`. -/
noncomputable def seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (k n : ℕ) : Seminorm 𝕜 (ExpSchwartzMap E F) :=
  Seminorm.ofSMulLE (seminormAux k n) (seminormAux_zero k n) (seminormAux_add_le k n)
    (seminormAux_smul_le k n)

/-- The seminorm value is independent of the scalar field `𝕜`. -/
theorem seminorm_apply_eq_real (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (k n : ℕ) (f : ExpSchwartzMap E F) :
    ExpSchwartzMap.seminorm 𝕜 k n f = ExpSchwartzMap.seminorm ℝ k n f := by rfl

/-- The `(k, n)`-seminorm dominates `exp (k * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖` pointwise. -/
theorem le_seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (k n : ℕ) (f : ExpSchwartzMap E F) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ ExpSchwartzMap.seminorm 𝕜 k n f :=
  le_seminormAux k n f x

/-- Any uniform nonnegative upper bound on `exp (k * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖` bounds the
`(k, n)`-seminorm of `f`. -/
theorem seminorm_le_bound (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (k n : ℕ) (f : ExpSchwartzMap E F) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ x : E, Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    ExpSchwartzMap.seminorm 𝕜 k n f ≤ M :=
  seminormAux_le_bound k n f hMp hM

/-- Pointwise evaluation is bounded by the `(0, 0)`-seminorm. -/
theorem norm_apply_le_seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (f : ExpSchwartzMap E F) (x : E) :
    ‖f x‖ ≤ ExpSchwartzMap.seminorm 𝕜 0 0 f := by
  simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, norm_iteratedFDeriv_zero] using
    le_seminorm 𝕜 0 0 f x

/-- The generating family of exponential seminorms on `ExpSchwartzMap E F`. -/
@[expose]
noncomputable def seminormFamily (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : SeminormFamily 𝕜 (ExpSchwartzMap E F) (ℕ × ℕ) :=
  fun kn ↦ ExpSchwartzMap.seminorm 𝕜 kn.1 kn.2

/-- Evaluation formula for `ExpSchwartzMap.seminormFamily`. -/
@[simp]
theorem seminormFamily_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (kn : ℕ × ℕ) :
    seminormFamily (E := E) (F := F) 𝕜 kn = ExpSchwartzMap.seminorm 𝕜 kn.1 kn.2 := by rfl

/-- Uniform space structure on `ExpSchwartzMap E F` generated by the family of exponential
seminorms. -/
noncomputable instance instUniformSpace : UniformSpace (ExpSchwartzMap E F) :=
  fast_instance% (seminormFamily (E := E) (F := F) ℝ).addGroupFilterBasis.uniformSpace

/-- `ExpSchwartzMap E F` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ExpSchwartzMap E F) :=
  (seminormFamily (E := E) (F := F) ℝ).addGroupFilterBasis.isUniformAddGroup

/-- The topology on `ExpSchwartzMap E F` is generated by the family of `𝕜`-seminorms
`ExpSchwartzMap.seminorm 𝕜 kn.1 kn.2`. -/
theorem withSeminorms (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    WithSeminorms (fun kn : ℕ × ℕ ↦ ExpSchwartzMap.seminorm (E := E) (F := F) 𝕜 kn.1 kn.2) := by
  have hℝ : WithSeminorms (seminormFamily (E := E) (F := F) ℝ) := ⟨rfl⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hℝ ⊢; exact hℝ

/-- Scalar multiplication by `𝕜` on `ExpSchwartzMap E F` is jointly continuous. -/
instance instContinuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    ContinuousSMul 𝕜 (ExpSchwartzMap E F) := by
  have h := withSeminorms (E := E) (F := F) 𝕜
  change WithSeminorms (seminormFamily (E := E) (F := F) 𝕜) at h
  rw [h.withSeminorms_eq]
  exact (seminormFamily (E := E) (F := F) 𝕜).moduleFilterBasis.continuousSMul

/-- `ExpSchwartzMap E F` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ExpSchwartzMap E F) :=
  (withSeminorms (E := E) (F := F) ℝ).toLocallyConvexSpace

/-- `ExpSchwartzMap E F` is first-countable since its topology is generated by countably many
seminorms. -/
instance instFirstCountableTopology : FirstCountableTopology (ExpSchwartzMap E F) :=
  (withSeminorms (E := E) (F := F) ℝ).firstCountableTopology

/-- Pointwise evaluation `f ↦ f x` is continuous on `ExpSchwartzMap E F`. -/
theorem continuous_eval (x : E) : Continuous (fun f : ExpSchwartzMap E F ↦ f x) := by
  let ev : ExpSchwartzMap E F →ₗ[ℝ] F :=
    { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine WithSeminorms.continuous_normedSpace_rng F (withSeminorms (E := E) (F := F) ℝ) ev
    ⟨{(0, 0)}, 1, fun f ↦ by simpa [ev] using norm_apply_le_seminorm ℝ f x⟩

/-- `ExpSchwartzMap E F` is Hausdorff. -/
instance instT2Space : T2Space (ExpSchwartzMap E F) :=
  T2Space.of_injective_continuous (f := fun (φ : ExpSchwartzMap E F) (x : E) ↦ φ x)
    (fun _ _ h ↦ ext fun x ↦ congrFun h x) (continuous_pi fun x ↦ continuous_eval x)

/-! ### Completeness and Fréchet structure -/

private noncomputable def weightedDerivBCF (k n : ℕ) (f : ExpSchwartzMap E F) :
    E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n f x,
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).smul
        ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top))⟩
    (2 * ExpSchwartzMap.seminorm ℝ k n f) fun x y ↦ by
      rw [dist_eq_norm]
      change ‖Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n f x -
          Real.exp ((k : ℝ) * ‖y‖) • iteratedFDeriv ℝ n f y‖ ≤ _
      have hpt (z : E) : ‖Real.exp ((k : ℝ) * ‖z‖) • iteratedFDeriv ℝ n f z‖ ≤
          ExpSchwartzMap.seminorm ℝ k n f := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact f.le_seminorm ℝ k n z
      exact (norm_sub_le _ _).trans (by linarith [hpt x, hpt y])

private theorem norm_weightedDerivBCF (k n : ℕ) (f : ExpSchwartzMap E F) :
    ‖weightedDerivBCF k n f‖ = ExpSchwartzMap.seminorm ℝ k n f := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro x
    change ‖Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n f x‖ ≤ ExpSchwartzMap.seminorm ℝ k n f
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact f.le_seminorm ℝ k n x
  · refine f.seminorm_le_bound ℝ k n (norm_nonneg (weightedDerivBCF k n f)) fun x ↦ ?_
    simpa [weightedDerivBCF, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using
      (weightedDerivBCF k n f).norm_coe_le_norm x

private noncomputable def weightedDerivPiLM :
    ExpSchwartzMap E F →ₗ[ℝ]
      ∀ kn : ℕ × ℕ, E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ E) F where
  toFun f kn := weightedDerivBCF kn.1 kn.2 f
  map_add' f g := funext fun ⟨k, n⟩ ↦ by
    ext x v
    have hadd := iteratedFDeriv_add_apply ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth ⊤).contDiffAt.of_le (mod_cast le_top)) (x := x) (i := n)
    change (Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n (⇑f + ⇑g) x) v =
      (Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n f x) v +
        (Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n g x) v
    rw [hadd, smul_add, add_apply]
  map_smul' c f := funext fun ⟨k, n⟩ ↦ by
    ext x v
    have hsmul := iteratedFDeriv_const_smul_apply
      ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)) (a := c) (x := x) (i := n)
    change (Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n (c • ⇑f) x) v =
      c • (Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n f x) v
    rw [hsmul, smul_comm, smul_apply]

private theorem isUniformInducing_weightedDerivPiLM :
    IsUniformInducing (weightedDerivPiLM (E := E) (F := F)) := by
  have hpi := (withSeminorms_pi (𝕜 := ℝ)
    (E := fun kn : ℕ × ℕ ↦ E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ E) F)
    (p := fun kn (_ : PUnit) ↦ normSeminorm ℝ _)
    fun kn ↦ norm_withSeminorms ℝ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm
  have hind := withSeminorms (E := E) (F := F) ℝ
  have hnhds : 𝓝 (0 : ExpSchwartzMap E F) =
      (𝓝 (0 : ∀ kn : ℕ × ℕ, E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin kn.2 ↦ E) F)).comap
        weightedDerivPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hind,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun ⟨k, n⟩ ↦ ?_
    rw [Filter.comap_comap]; congr 1; ext f; exact (norm_weightedDerivBCF k n f).symm
  rw [isUniformInducing_iff_uniformSpace]; apply UniformSpace.ext
  change Filter.comap (Prod.map weightedDerivPiLM weightedDerivPiLM) (𝓤 _) = 𝓤 (ExpSchwartzMap E F)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1; funext ⟨f, g⟩; exact (map_sub weightedDerivPiLM g f).symm

/-- `ExpSchwartzMap E F` is a complete uniform space whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (ExpSchwartzMap E F) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_weightedDerivPiLM (E := E) (F := F)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (k n : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzMap E F ↦ ⇑(weightedDerivBCF k n f)) (g (k, n)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (k, n))
  have hderiv (n : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzMap E F ↦ iteratedFDeriv ℝ n f) (g (0, n)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext x v; change (Real.exp (((0 : ℕ) : ℝ) * ‖x‖) • iteratedFDeriv ℝ n f x) v = _; simp)).1
      (hunif 0 n)
  let h : E → F := fun x ↦ (g (0, 0) x).curry0
  have hlim (x : E) : Tendsto (fun f : ExpSchwartzMap E F ↦ f x) l (𝓝 (h x)) := by
    simpa [Function.comp_def, h] using
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp ((hderiv 0).tendsto_at x)
  have hp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) h fun x n ↦ g (0, n) x :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.smooth (⊤ : ℕ∞)).ftaylorSeries)
      (fun m _ ↦ (hderiv m).tendstoLocallyUniformly) hlim
  have hweight (k n : ℕ) (x : E) :
      Real.exp ((k : ℝ) * ‖x‖) • iteratedFDeriv ℝ n h x = g (k, n) x := by
    rw [← hp.eq_iteratedFDeriv (mod_cast le_top) x]
    exact tendsto_nhds_unique (((hderiv n).tendsto_at x).const_smul (Real.exp ((k : ℝ) * ‖x‖)))
      ((hunif k n).tendsto_at x)
  let f₀ : ExpSchwartzMap E F :=
    { toFun := h, smooth' := hp.contDiff
      decay' := fun k n ↦ ⟨‖g (k, n)‖, fun x ↦ by
        have hle := (g (k, n)).norm_coe_le_norm x
        rwa [← hweight k n x, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hle⟩ }
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2
    ((funext fun ⟨k, n⟩ ↦ by ext x : 1; exact hweight k n x : weightedDerivPiLM f₀ = g) ▸ hg)⟩

/-- `ExpSchwartzMap E F` is a Fréchet space over any nontrivially normed field `𝕜` acting
compatibly on a Banach space `F`. -/
theorem isFrechetSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] [CompleteSpace F] :
    IsFrechetSpace 𝕜 (ExpSchwartzMap E F) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms 𝕜)

end Basic

/-! ### Canonical continuous linear maps and embeddings -/

section CanonicalMaps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem translate_decay_bound (f : ExpSchwartzMap E F) (a : E) (k n : ℕ) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n (fun y ↦ f (y - a)) x‖ ≤
      Real.exp ((k : ℝ) * ‖a‖) * ExpSchwartzMap.seminorm ℝ k n f := by
  rw [iteratedFDeriv_comp_sub n a x]
  have hnorm : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa [sub_add_cancel] using norm_add_le (x - a) a
  have hexp : Real.exp ((k : ℝ) * ‖x‖) ≤
      Real.exp ((k : ℝ) * ‖a‖) * Real.exp ((k : ℝ) * ‖x - a‖) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact ((mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (f.le_seminorm ℝ k n (x - a)) (Real.exp_pos _).le)

private noncomputable def translateLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (a : E) : ExpSchwartzMap E F →ₗ[𝕜] ExpSchwartzMap E F where
  toFun f :=
    { toFun := fun x ↦ f (x - a)
      smooth' := f.smooth'.comp (contDiff_id.sub contDiff_const)
      decay' := fun k n ↦ ⟨Real.exp ((k : ℝ) * ‖a‖) * ExpSchwartzMap.seminorm ℝ k n f,
        translate_decay_bound f a k n⟩ }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

private theorem continuous_translateLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (a : E) : Continuous (translateLM (E := E) (F := F) 𝕜 a) := by
  refine WithSeminorms.continuous_of_isBounded (withSeminorms 𝕜) (withSeminorms 𝕜)
    (translateLM 𝕜 a) (.of_real fun ⟨k, n⟩ ↦ ⟨{(k, n)}, Real.exp ((k : ℝ) * ‖a‖), fun f ↦ ?_⟩)
  simpa only [Seminorm.comp_apply, Finset.sup_singleton, seminorm_apply_eq_real] using
    seminorm_le_bound 𝕜 k n (translateLM 𝕜 a f)
      (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (translate_decay_bound f a k n)

/-- Translation by `a : E` as a continuous `𝕜`-linear automorphism `f ↦ (x ↦ f (x - a))` of
`ExpSchwartzMap E F`. -/
noncomputable def translateCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (a : E) : ExpSchwartzMap E F ≃L[𝕜] ExpSchwartzMap E F where
  toLinearMap := translateLM 𝕜 a
  invFun f := translateLM 𝕜 (-a) f
  left_inv f := by ext x; change f (x - (-a) - a) = f x; simp
  right_inv f := by ext x; change f (x - a - (-a)) = f x; simp
  continuous_toFun := continuous_translateLM 𝕜 a
  continuous_invFun := continuous_translateLM 𝕜 (-a)

/-- Evaluation formula for `translateCLM`. -/
@[simp]
theorem translateCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (a : E) (f : ExpSchwartzMap E F) (x : E) :
    translateCLM 𝕜 a f x = f (x - a) := by rfl

/-- Evaluation formula for the inverse of `translateCLM`. -/
@[simp]
theorem translateCLM_symm_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (a : E) (f : ExpSchwartzMap E F) (x : E) :
    (translateCLM 𝕜 a).symm f x = f (x + a) := by
  change f (x - (-a)) = f (x + a); rw [sub_neg_eq_add]

private theorem ofSupportedIn_decay_bound (K : TopologicalSpace.Compacts E) {R : ℝ}
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) (f : 𝓓^{⊤}_{K}(E, F)) (k n : ℕ) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ ≤
      Real.exp ((k : ℝ) * R) * N[ℝ]_{K, n} f := by
  by_cases hx : x ∈ (K : Set E)
  · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR x hx) (Nat.cast_nonneg k)))
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
      (norm_nonneg _) (Real.exp_pos _).le
  · rw [f.iteratedFDeriv_zero_on_compl hx, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)

/-- Canonical continuous `𝕜`-linear inclusion of compactly supported smooth functions
`𝓓^{⊤}_{K}(E, F)` into `ExpSchwartzMap E F`. -/
noncomputable def ofSupportedInCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (K : TopologicalSpace.Compacts E) :
    𝓓^{⊤}_{K}(E, F) →L[𝕜] ExpSchwartzMap E F where
  toFun f :=
    { toFun := f
      smooth' := f.contDiff
      decay' := fun k n ↦ by
        obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
        have hR' : ∀ x ∈ (K : Set E), ‖x‖ ≤ R := fun x hx ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        exact ⟨_, ofSupportedIn_decay_bound K hR' f k n⟩ }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  cont := by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    have hR' : ∀ x ∈ (K : Set E), ‖x‖ ≤ R := fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    let L : 𝓓^{⊤}_{K}(E, F) →ₗ[𝕜] ExpSchwartzMap E F :=
      { toFun := fun f ↦
          { toFun := f, smooth' := f.contDiff
            decay' := fun k n ↦ ⟨_, ofSupportedIn_decay_bound K hR' f k n⟩ }
        map_add' := fun _ _ ↦ by ext x; rfl
        map_smul' := fun _ _ ↦ by ext x; rfl }
    refine WithSeminorms.continuous_of_isBounded
      (ContDiffMapSupportedIn.withSeminorms 𝕜 E F ⊤ K) (withSeminorms 𝕜) L
      (.of_real fun ⟨k, n⟩ ↦ ⟨{n}, Real.exp ((k : ℝ) * R), fun f ↦ ?_⟩)
    have hsem : N[ℝ]_{K, n} f = N[𝕜]_{K, n} f := rfl
    simpa only [Seminorm.comp_apply, Finset.sup_singleton, hsem] using
      seminorm_le_bound 𝕜 k n (L f) (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _))
        (ofSupportedIn_decay_bound K hR' f k n)

/-- Pointwise evaluation formula for `ofSupportedInCLM`. -/
@[simp]
theorem ofSupportedInCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (K : TopologicalSpace.Compacts E) (f : 𝓓^{⊤}_{K}(E, F)) (x : E) :
    ofSupportedInCLM 𝕜 K f x = f x := by rfl

/-- The inclusion `ofSupportedInCLM` of compactly supported smooth functions into
`ExpSchwartzMap E F` is injective. -/
theorem ofSupportedInCLM_injective (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (K : TopologicalSpace.Compacts E) :
    Function.Injective (ofSupportedInCLM (F := F) 𝕜 K) := fun _ _ h ↦
  ContDiffMapSupportedIn.ext fun x ↦ by
    simpa only [ofSupportedInCLM_apply] using DFunLike.congr_fun h x

/-- The inclusion `ofSupportedInCLM 𝕜 K : 𝓓^{⊤}_{K}(E, F) →L[𝕜] ExpSchwartzMap E F` is a closed
topological embedding. -/
theorem isClosedEmbedding_ofSupportedInCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (K : TopologicalSpace.Compacts E) :
    IsClosedEmbedding (ofSupportedInCLM (F := F) 𝕜 K) := by
  let ι := ofSupportedInCLM (F := F) 𝕜 K
  have hcoe (f : 𝓓^{⊤}_{K}(E, F)) : (ι f : E → F) = f := funext (ofSupportedInCLM_apply 𝕜 K f)
  have hsemi (n : ℕ) (f : 𝓓^{⊤}_{K}(E, F)) :
      ExpSchwartzMap.seminorm ℝ 0 n (ι f) = N[ℝ]_{K, n} f := by
    apply le_antisymm
    · refine seminorm_le_bound ℝ 0 n (ι f) (apply_nonneg _ _) fun x ↦ ?_
      rw [hcoe f]
      simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using
        ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top (f := f) (x := x) ℝ
    · rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (apply_nonneg _ _)]
      intro x _; have h := le_seminorm ℝ 0 n (ι f) x; rw [hcoe f] at h
      simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using h
  have hind : IsInducing ι := by
    change IsInducing (ι.toLinearMap.toAddMonoidHom)
    rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
    refine le_antisymm ((Filter.tendsto_iff_comap).1 <|
      (ι.continuous.continuousAt (x := 0)).tendsto.congr' (Eventually.of_forall fun _ ↦ rfl)
        |>.trans (by rw [map_zero])) ?_
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1
          (ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K),
        (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 (withSeminorms (E := E) (F := F) ℝ),
        Filter.comap_iInf]
    refine le_iInf fun n ↦ (iInf_le _ (0, n)).trans_eq ?_
    rw [Filter.comap_comap]; congr 1; exact funext (hsemi n)
  have hrange : Set.range ι = ⋂ x ∈ (K : Set E)ᶜ, { f : ExpSchwartzMap E F | f x = 0 } := by
    ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨g, hg⟩ x hx ↦ by rw [← hg, ofSupportedInCLM_apply]; exact g.zero_on_compl hx,
      fun hf ↦ ⟨⟨f, f.smooth', hf⟩, by ext x; exact ofSupportedInCLM_apply 𝕜 K _ x⟩⟩
  refine ⟨⟨hind, ofSupportedInCLM_injective 𝕜 K⟩, ?_⟩
  rw [hrange]
  exact isClosed_biInter fun x _ ↦ isClosed_eq (continuous_eval x) continuous_const

private theorem toSchwartz_decay_bound (f : ExpSchwartzMap E F) (k n : ℕ) (x : E) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤
      (k.factorial : ℝ) * ExpSchwartzMap.seminorm ℝ 1 n f := by
  have hpow : ‖x‖ ^ k ≤ (k.factorial : ℝ) * Real.exp ((1 : ℕ) * ‖x‖) := by
    simpa [mul_comm] using (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k)
  exact ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (f.le_seminorm ℝ 1 n x) (Nat.cast_nonneg _))

/-- Canonical continuous `𝕜`-linear inclusion `ExpSchwartzMap E F →L[𝕜] 𝓢(E, F)` into Schwartz
space. -/
noncomputable def toSchwartzCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : ExpSchwartzMap E F →L[𝕜] 𝓢(E, F) where
  toFun f :=
    { toFun := f, smooth' := f.smooth'
      decay' := fun k n ↦ ⟨_, toSchwartz_decay_bound f k n⟩ }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  cont := by
    let L : ExpSchwartzMap E F →ₗ[𝕜] 𝓢(E, F) :=
      { toFun := fun f ↦
          { toFun := f, smooth' := f.smooth'
            decay' := fun k n ↦ ⟨_, toSchwartz_decay_bound f k n⟩ }
        map_add' := fun _ _ ↦ by ext x; rfl
        map_smul' := fun _ _ ↦ by ext x; rfl }
    refine WithSeminorms.continuous_of_isBounded (withSeminorms 𝕜)
      (schwartz_withSeminorms 𝕜 E F) L
      (.of_real fun ⟨k, n⟩ ↦ ⟨{(1, n)}, (k.factorial : ℝ), fun f ↦ ?_⟩)
    simpa only [Seminorm.comp_apply, Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply,
      seminorm_apply_eq_real] using
      SchwartzMap.seminorm_le_bound 𝕜 k n (L f) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
        (toSchwartz_decay_bound f k n)

/-- Pointwise evaluation formula for `toSchwartzCLM`. -/
@[simp]
theorem toSchwartzCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (f : ExpSchwartzMap E F) (x : E) :
    toSchwartzCLM 𝕜 f x = f x := by rfl

end CanonicalMaps

/-! ### Difference operator and twisted periodization on `ExpSchwartzMap ℝ ℂ` -/

section DifferenceAndPeriodization

/-- The difference operator `φ ↦ (x ↦ φ x - ω * φ (x + b))` as a continuous `ℂ`-linear endomorphism
of `ExpSchwartzMap ℝ ℂ`. -/
noncomputable def diffOpCLM (b : ℝ) (ω : ℂ) :
    ExpSchwartzMap ℝ ℂ →L[ℂ] ExpSchwartzMap ℝ ℂ :=
  ContinuousLinearMap.id ℂ (ExpSchwartzMap ℝ ℂ) -
    ω • (translateCLM ℂ b).symm.toContinuousLinearMap

/-- Pointwise evaluation formula for `diffOpCLM`. -/
@[simp]
theorem diffOpCLM_apply (b : ℝ) (ω : ℂ) (φ : ExpSchwartzMap ℝ ℂ) (x : ℝ) :
    diffOpCLM b ω φ x = φ x - ω * φ (x + b) := by
  simp [diffOpCLM]

private theorem exists_decay_weight {b : ℝ} (hb : 0 < b) (ω : ℂ) :
    ∃ k₀ : ℕ, Real.log (max ‖ω‖ ‖ω‖⁻¹) + 1 ≤ (k₀ : ℝ) * b := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge ((Real.log (max ‖ω‖ ‖ω‖⁻¹) + 1) / b)
  exact ⟨k₀, (div_le_iff₀ hb).mp hk₀⟩

private theorem norm_zpow_le_exp_log_max {ω : ℂ} (hω : ω ≠ 0) (n : ℤ) :
    ‖ω ^ n‖ ≤ Real.exp ((n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹)) := by
  have hωpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le hωpos (le_max_left _ _)), norm_zpow]
  cases n with
  | ofNat m =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] using
      pow_le_pow_left₀ hωpos.le (le_max_left _ _) m
  | negSucc m =>
    simp only [zpow_negSucc, Int.natAbs_negSucc]
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hωpos.le) (le_max_right _ _) (m + 1)

private theorem summable_exp_neg_one_nat : Summable fun n : ℕ ↦ (Real.exp (-1)) ^ n :=
  summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)

private theorem summable_exp_neg_one_natAbs :
    Summable fun n : ℤ ↦ (Real.exp (-1)) ^ n.natAbs :=
  Summable.of_nat_of_neg_add_one
    (by simpa only [Int.natAbs_natCast] using summable_exp_neg_one_nat)
    (((summable_nat_add_iff 1).mpr summable_exp_neg_one_nat).congr fun n ↦ by
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega])

private theorem iteratedFDeriv_mul_shift (c : ℂ) (a : ℝ) (φ : ExpSchwartzMap ℝ ℂ) (m : ℕ)
    (x : ℝ) :
    iteratedFDeriv ℝ m (fun y : ℝ ↦ c * φ (y + a)) x =
      c • iteratedFDeriv ℝ m φ (x + a) := by
  have hcont : ContDiffAt ℝ m (fun y : ℝ ↦ φ (y + a)) x :=
    ((φ.smooth ⊤).comp (contDiff_id.add contDiff_const)).contDiffAt.of_le (mod_cast le_top)
  rw [show (fun y : ℝ ↦ c * φ (y + a)) = c • (fun y : ℝ ↦ φ (y + a)) from rfl,
    iteratedFDeriv_const_smul_apply hcont, iteratedFDeriv_comp_add_right]

private theorem norm_shift_term_le {b : ℝ} {ω : ℂ} (hω : ω ≠ 0)
    (φ : ExpSchwartzMap ℝ ℂ) (k m : ℕ) (n : ℤ) (x C : ℝ)
    (hC : C + (n.natAbs : ℝ) * (Real.log (max ‖ω‖ ‖ω‖⁻¹) + 1) ≤
      (k : ℝ) * |x + (n : ℝ) * b|) :
    Real.exp C * ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ ω ^ n * φ (y + (n : ℝ) * b)) x‖ ≤
      (Real.exp (-1)) ^ n.natAbs * ExpSchwartzMap.seminorm ℂ k m φ := by
  rw [iteratedFDeriv_mul_shift, norm_smul]
  have hle : Real.exp ((k : ℝ) * |x + (n : ℝ) * b|) *
      ‖iteratedFDeriv ℝ m φ (x + (n : ℝ) * b)‖ ≤ ExpSchwartzMap.seminorm ℂ k m φ := by
    simpa only [Real.norm_eq_abs] using φ.le_seminorm ℂ k m (x + (n : ℝ) * b)
  have hexp : Real.exp C * Real.exp ((n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹)) ≤
      (Real.exp (-1)) ^ n.natAbs * Real.exp ((k : ℝ) * |x + (n : ℝ) * b|) := by
    have hmul := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith : C + (n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹) +
        (n.natAbs : ℝ) ≤ (k : ℝ) * |x + (n : ℝ) * b|))
      (pow_nonneg (Real.exp_pos (-1)).le n.natAbs)
    have hcancel : (Real.exp (-1)) ^ n.natAbs * Real.exp (n.natAbs : ℝ) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; convert Real.exp_zero using 2; ring
    rw [Real.exp_add, Real.exp_add] at hmul
    calc
      Real.exp C * Real.exp ((n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹))
          = (Real.exp (-1)) ^ n.natAbs * (Real.exp C *
              Real.exp ((n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹)) *
              Real.exp (n.natAbs : ℝ)) := by
            calc
              _ = ((Real.exp (-1)) ^ n.natAbs * Real.exp (n.natAbs : ℝ)) *
                    (Real.exp C * Real.exp ((n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹))) := by
                  rw [hcancel, one_mul]
              _ = _ := by ring
      _ ≤ (Real.exp (-1)) ^ n.natAbs * Real.exp ((k : ℝ) * |x + (n : ℝ) * b|) := hmul
  calc
    Real.exp C * (‖ω ^ n‖ * ‖iteratedFDeriv ℝ m φ (x + (n : ℝ) * b)‖)
        ≤ (Real.exp C * Real.exp ((n.natAbs : ℝ) * Real.log (max ‖ω‖ ‖ω‖⁻¹))) *
            ‖iteratedFDeriv ℝ m φ (x + (n : ℝ) * b)‖ := by
          rw [mul_assoc]; gcongr; exact norm_zpow_le_exp_log_max hω n
    _ ≤ ((Real.exp (-1)) ^ n.natAbs * Real.exp ((k : ℝ) * |x + (n : ℝ) * b|)) *
          ‖iteratedFDeriv ℝ m φ (x + (n : ℝ) * b)‖ := by gcongr
    _ = (Real.exp (-1)) ^ n.natAbs *
          (Real.exp ((k : ℝ) * |x + (n : ℝ) * b|) * ‖iteratedFDeriv ℝ m φ (x + (n : ℝ) * b)‖) := by
          ring
    _ ≤ (Real.exp (-1)) ^ n.natAbs * ExpSchwartzMap.seminorm ℂ k m φ := by gcongr

private theorem norm_periodize_term_le {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0)
    {k₀ : ℕ} (hk₀ : Real.log (max ‖ω‖ ‖ω‖⁻¹) + 1 ≤ (k₀ : ℝ) * b)
    (φ : ExpSchwartzMap ℝ ℂ) (m : ℕ) (n : ℤ) (x : ℝ) :
    ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ ω ^ n * φ (y + (n : ℝ) * b)) x‖ ≤
      Real.exp ((k₀ : ℝ) * |x|) * (Real.exp (-1)) ^ n.natAbs *
        ExpSchwartzMap.seminorm ℂ k₀ m φ := by
  have habs : (n.natAbs : ℝ) * b - |x| ≤ |x + (n : ℝ) * b| := by
    have h1 : (n.natAbs : ℝ) * b = |(x + (n : ℝ) * b) - x| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hb, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
    linarith only [h1, abs_sub (x + (n : ℝ) * b) x]
  have hbase := norm_shift_term_le hω φ k₀ m n x (-((k₀ : ℝ) * |x|)) (by
    have h1 := mul_le_mul_of_nonneg_left hk₀ (Nat.cast_nonneg (α := ℝ) n.natAbs)
    have h2 := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg (α := ℝ) k₀)
    calc -((k₀ : ℝ) * |x|) + (n.natAbs : ℝ) * (Real.log (max ‖ω‖ ‖ω‖⁻¹) + 1)
        ≤ -((k₀ : ℝ) * |x|) + (n.natAbs : ℝ) * ((k₀ : ℝ) * b) := by gcongr
      _ = (k₀ : ℝ) * ((n.natAbs : ℝ) * b - |x|) := by ring
      _ ≤ (k₀ : ℝ) * |x + (n : ℝ) * b| := h2)
  have hmul := mul_le_mul_of_nonneg_left hbase (Real.exp_pos ((k₀ : ℝ) * |x|)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul.trans_eq (by ring)

/-- For `b > 0` and `ω ≠ 0`, the difference operator `diffOpCLM b ω` is injective on
`ExpSchwartzMap ℝ ℂ`. -/
theorem diffOpCLM_injective {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) :
    Function.Injective (diffOpCLM b ω) := by
  change Function.Injective (diffOpCLM b ω).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro φ hφ
  have hstep : ∀ x : ℝ, φ x = ω * φ (x + b) := fun x ↦ sub_eq_zero.mp <| by
    simpa [diffOpCLM_apply] using DFunLike.congr_fun hφ x
  have hiter : ∀ (m : ℕ) (x : ℝ), φ x = ω ^ m * φ (x + (m : ℝ) * b) := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [ih x, hstep (x + (m : ℝ) * b)]; push_cast; ring_nf
  obtain ⟨k₀, hk₀⟩ := exists_decay_weight hb ω
  ext x
  have hbound (m : ℕ) : ‖φ x‖ ≤ Real.exp ((k₀ : ℝ) * |x|) *
      ExpSchwartzMap.seminorm ℂ k₀ 0 φ * (Real.exp (-1)) ^ m := by
    have h := norm_periodize_term_le hb hω hk₀ φ 0 (m : ℤ) x
    simp only [norm_iteratedFDeriv_zero, zpow_natCast, Int.cast_natCast, Int.natAbs_natCast] at h
    rw [hiter m x]; exact h.trans_eq (by ring)
  have htend : Tendsto (fun m : ℕ ↦ Real.exp ((k₀ : ℝ) * |x|) *
      ExpSchwartzMap.seminorm ℂ k₀ 0 φ * (Real.exp (-1)) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (by simp)).const_mul _
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' htend hbound) (norm_nonneg _))

/-- The twisted periodization `x ↦ ∑' n : ℤ, ω ^ n * φ (x + n * b)` of
`φ : ExpSchwartzMap ℝ ℂ`. -/
@[expose]
noncomputable def periodize (b : ℝ) (ω : ℂ) (φ : ExpSchwartzMap ℝ ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, ω ^ n * φ (x + (n : ℝ) * b)

/-- Defining series formula for `ExpSchwartzMap.periodize`. -/
theorem periodize_apply (b : ℝ) (ω : ℂ) (φ : ExpSchwartzMap ℝ ℂ) (x : ℝ) :
    periodize b ω φ x = ∑' n : ℤ, ω ^ n * φ (x + (n : ℝ) * b) := by rfl

/-- For `b > 0` and `ω ≠ 0`, the twisted periodization series `∑' n : ℤ, ω ^ n * φ (x + n * b)`
converges absolutely for every `φ : ExpSchwartzMap ℝ ℂ` and `x : ℝ`. -/
theorem summable_periodize {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0)
    (φ : ExpSchwartzMap ℝ ℂ) (x : ℝ) :
    Summable fun n : ℤ ↦ ω ^ n * φ (x + (n : ℝ) * b) := by
  obtain ⟨k₀, hk₀⟩ := exists_decay_weight hb ω
  refine .of_norm_bounded (summable_exp_neg_one_natAbs.mul_left
    (Real.exp ((k₀ : ℝ) * |x|) * ExpSchwartzMap.seminorm ℂ k₀ 0 φ)) fun n ↦ ?_
  have h := norm_periodize_term_le hb hω hk₀ φ 0 n x
  rw [norm_iteratedFDeriv_zero] at h; exact h.trans_eq (by ring)

/-- Pointwise evaluation `φ ↦ periodize b ω φ x` as a continuous `ℂ`-linear functional on
`ExpSchwartzMap ℝ ℂ`. -/
noncomputable def periodizeEvalCLM {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) (x : ℝ) :
    ExpSchwartzMap ℝ ℂ →L[ℂ] ℂ := by
  let L : ExpSchwartzMap ℝ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ periodize b ω φ x
      map_add' := fun φ ψ ↦ by
        simp only [periodize, add_apply, mul_add]
        exact (summable_periodize hb hω φ x).tsum_add (summable_periodize hb hω ψ x)
      map_smul' := fun c φ ↦ by
        simp only [periodize, smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun n : ℤ ↦ ω ^ n * (c * φ (x + (n : ℝ) * b))) =
            fun n : ℤ ↦ c * (ω ^ n * φ (x + (n : ℝ) * b)) from funext fun n ↦ by ring,
          tsum_mul_left] }
  refine { toLinearMap := L, cont := ?_ }
  obtain ⟨k₀, hk₀⟩ := exists_decay_weight hb ω
  let C : ℝ := Real.exp ((k₀ : ℝ) * |x|) * ∑' n : ℤ, (Real.exp (-1)) ^ n.natAbs
  refine WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms ℂ) L
    ⟨{(k₀, 0)}, ⟨C, mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ by positivity)⟩,
      fun φ ↦ ?_⟩
  simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, L, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hnorm_sum := (summable_periodize hb hω φ x).norm
  calc
    ‖periodize b ω φ x‖ ≤ ∑' n : ℤ, ‖ω ^ n * φ (x + (n : ℝ) * b)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℤ, Real.exp ((k₀ : ℝ) * |x|) * (Real.exp (-1)) ^ n.natAbs *
          ExpSchwartzMap.seminorm ℂ k₀ 0 φ :=
      hnorm_sum.tsum_le_tsum (fun n ↦ by
        simpa only [norm_iteratedFDeriv_zero] using norm_periodize_term_le hb hω hk₀ φ 0 n x)
        ((summable_exp_neg_one_natAbs.mul_left
          (Real.exp ((k₀ : ℝ) * |x|))).mul_right (ExpSchwartzMap.seminorm ℂ k₀ 0 φ))
    _ = C * ExpSchwartzMap.seminorm ℂ k₀ 0 φ := by simp only [C, tsum_mul_right, tsum_mul_left]

/-- Pointwise evaluation formula for `periodizeEvalCLM`. -/
@[simp]
theorem periodizeEvalCLM_apply {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) (x : ℝ)
    (φ : ExpSchwartzMap ℝ ℂ) : periodizeEvalCLM hb hω x φ = periodize b ω φ x := by rfl

private theorem contDiffAt_and_iteratedFDeriv_tsum_shift {ι : Type*} {b : ℝ} (hb : 0 < b)
    {ω : ℂ} (hω : ω ≠ 0) (φ : ExpSchwartzMap ℝ ℂ) (idx : ι → ℤ)
    (hidx : Summable fun i : ι ↦ (Real.exp (-1)) ^ (idx i).natAbs) (x₀ : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ ∑' i, ω ^ idx i * φ (x + (idx i : ℝ) * b)) x₀ ∧
      ∀ m : ℕ, iteratedFDeriv ℝ m (fun x ↦ ∑' i, ω ^ idx i * φ (x + (idx i : ℝ) * b)) x₀ =
        ∑' i, iteratedFDeriv ℝ m (fun y ↦ ω ^ idx i * φ (y + (idx i : ℝ) * b)) x₀ := by
  obtain ⟨k₀, hk₀⟩ := exists_decay_weight hb ω
  let f : ι → ℝ → ℂ := fun i y ↦ ω ^ idx i * φ (y + (idx i : ℝ) * b)
  let u : ℕ → ι → ℝ := fun m i ↦
    Real.exp ((k₀ : ℝ) * (|x₀| + 2)) * (Real.exp (-1)) ^ (idx i).natAbs *
      ExpSchwartzMap.seminorm ℂ k₀ m φ
  have hf (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (f i) :=
    contDiff_const.mul ((φ.smooth ⊤).comp (contDiff_id.add contDiff_const))
  have hu (m : ℕ) : Summable (u m) := (hidx.mul_left _).mul_right _
  have hu_nn (m : ℕ) (i : ι) : 0 ≤ u m i :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (apply_nonneg _ _)
  have hbound (m : ℕ) (i : ι) (x : ℝ) (hx : x ∈ Metric.closedBall x₀ 2) :
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤ u m i := by
    refine (norm_periodize_term_le hb hω hk₀ φ m (idx i) x).trans ?_
    have hdist : |x - x₀| ≤ 2 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hexp : Real.exp ((k₀ : ℝ) * |x|) ≤ Real.exp ((k₀ : ℝ) * (|x₀| + 2)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub x x₀]) (Nat.cast_nonneg k₀))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (by positivity)) (apply_nonneg _ _)
  let χ : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : ι → ℝ → ℂ := fun i x ↦ (χ x : ℝ) • f i x
  have hg_smooth (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (g i) := χ.contDiff.smul (hf i)
  have hχ_bdd (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ j (χ : ℝ → ℝ) x‖ ≤ B := by
    obtain ⟨C, hC⟩ := ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
      (mod_cast le_top)).bounded_above_of_compact_support (χ.hasCompactSupport.iteratedFDeriv j)
    exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  choose B hB_nn hB using hχ_bdd
  let v : ℕ → ι → ℝ := fun m i ↦
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * B j * u (m - j) i
  have hv_sum (m : ℕ) : Summable (v m) := summable_sum fun j _ ↦ (hu (m - j)).mul_left _
  have hv_bound (m : ℕ) (i : ι) (x : ℝ) : ‖iteratedFDeriv ℝ m (g i) x‖ ≤ v m i := by
    by_cases hx : x ∈ Metric.closedBall x₀ 2
    · refine (norm_iteratedFDeriv_smul_le (χ.contDiff (n := (⊤ : ℕ∞))) (hf i) x
        (mod_cast le_top)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have h1 := mul_le_mul (hB j x) (hbound (m - j) i x hx) (norm_nonneg _) (hB_nn j)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (m.choose j))
      linarith
    · have hzero_χ : (χ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (by rwa [χ.tsupport_eq])
      have hzero_g : g i =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℂ)) := hzero_χ.mono fun y hy ↦ by simp [g, hy]
      have hder0 : iteratedFDeriv ℝ m (g i) x = 0 := by
        rw [(hzero_g.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
      rw [hder0, norm_zero]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn j)) (hu_nn (m - j) i)
  have hg_tsum : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' i, g i x) :=
    contDiff_tsum hg_smooth (fun m _ ↦ hv_sum m) (fun m i x _ ↦ hv_bound m i x)
  have heq_term (i : ι) : g i =ᶠ[𝓝 x₀] f i := χ.eventuallyEq_one.mono fun y hy ↦ by simp [g, hy]
  have heq_sum : (fun x ↦ ∑' i, g i x) =ᶠ[𝓝 x₀] (fun x ↦ ∑' i, f i x) :=
    χ.eventuallyEq_one.mono fun y hy ↦ tsum_congr fun i ↦ by simp [g, hy]
  refine ⟨hg_tsum.contDiffAt.congr_of_eventuallyEq heq_sum.symm, fun m ↦ ?_⟩
  rw [(heq_sum.symm.iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_tsum_apply hg_smooth (fun k _ ↦ hv_sum k) (fun k i x _ ↦ hv_bound k i x)
      (mod_cast le_top) x₀]
  exact tsum_congr fun i ↦ ((heq_term i).iteratedFDeriv ℝ m).eq_of_nhds

/-- For `b > 0` and `ω ≠ 0`, the twisted periodization `periodize b ω φ` is smooth on `ℝ`. -/
theorem contDiff_periodize {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) (φ : ExpSchwartzMap ℝ ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize b ω φ) :=
  contDiff_iff_contDiffAt.mpr fun x₀ ↦
    (contDiffAt_and_iteratedFDeriv_tsum_shift hb hω φ id summable_exp_neg_one_natAbs x₀).1

/-- Integer-shift twisted periodicity identity for `periodize`. -/
theorem periodize_add_zsmul {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0)
    (φ : ExpSchwartzMap ℝ ℂ) (x : ℝ) (n : ℤ) :
    periodize b ω φ (x + (n : ℝ) * b) = ω ^ (-n) * periodize b ω φ x := by
  have hsum := (((Equiv.addRight n).hasSum_iff.mpr (summable_periodize hb hω φ x).hasSum).mul_left
    (ω ^ (-n)))
  refine HasSum.tsum_eq (hsum.congr_fun fun k ↦ ?_)
  have hpow : ω ^ (-n) * ω ^ (k + n) = ω ^ k := by rw [← zpow_add₀ hω]; congr 1; omega
  have harg : x + (n : ℝ) * b + (k : ℝ) * b = x + ((k + n : ℤ) : ℝ) * b := by push_cast; ring
  change ω ^ k * φ (x + (n : ℝ) * b + (k : ℝ) * b) =
    ω ^ (-n) * (ω ^ (k + n) * φ (x + ((k + n : ℤ) : ℝ) * b))
  rw [← mul_assoc, hpow, harg]

/-- One-period twisted periodicity identity `periodize b ω φ (x + b) = ω⁻¹ * periodize b ω φ x`. -/
theorem periodize_add_period {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0)
    (φ : ExpSchwartzMap ℝ ℂ) (x : ℝ) :
    periodize b ω φ (x + b) = ω⁻¹ * periodize b ω φ x := by
  simpa only [Int.cast_one, one_mul, zpow_neg_one] using periodize_add_zsmul hb hω φ x 1

private theorem exp_mul_norm_tsum_le {ι E : Type*} [NormedAddCommGroup E]
    {f : ι → E} {u : ι → ℝ} (hu : Summable u) {c : ℝ}
    (hf : ∀ i, Real.exp c * ‖f i‖ ≤ u i) : Real.exp c * ‖∑' i, f i‖ ≤ ∑' i, u i := by
  have hnorm : Summable fun i ↦ ‖f i‖ := .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hf i) (Real.exp_pos (-c)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1)
    (hu.mul_left (Real.exp (-c)))
  calc
    Real.exp c * ‖∑' i, f i‖ ≤ Real.exp c * ∑' i, ‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) (Real.exp_pos c).le
    _ = ∑' i, Real.exp c * ‖f i‖ := tsum_mul_left.symm
    _ ≤ ∑' i, u i := (hnorm.mul_left _).tsum_le_tsum hf hu

/-- Range characterization of `diffOpCLM b ω`: `φ ∈ range (diffOpCLM b ω)` if and only if its
twisted periodization `periodize b ω φ` vanishes identically on `ℝ`. -/
theorem mem_range_diffOpCLM_iff {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0)
    (φ : ExpSchwartzMap ℝ ℂ) :
    φ ∈ LinearMap.range (diffOpCLM b ω).toLinearMap ↔ ∀ x : ℝ, periodize b ω φ x = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ x; change periodize b ω (diffOpCLM b ω ψ) x = 0
    have hsum2 : Summable fun n : ℤ ↦ ω ^ n * (ω * ψ (x + (n : ℝ) * b + b)) :=
      ((summable_periodize hb hω ψ (x + b)).mul_left ω).congr fun n ↦ by
        rw [show x + b + (n : ℝ) * b = x + (n : ℝ) * b + b by ring]; ring
    have hdiff : periodize b ω (diffOpCLM b ω ψ) x =
        periodize b ω ψ x - ω * periodize b ω ψ (x + b) := by
      unfold periodize
      rw [show (fun n : ℤ ↦ ω ^ n * (diffOpCLM b ω ψ) (x + (n : ℝ) * b)) =
          fun n : ℤ ↦ ω ^ n * ψ (x + (n : ℝ) * b) - ω ^ n * (ω * ψ (x + (n : ℝ) * b + b)) from
          funext fun n ↦ by simp [diffOpCLM_apply, mul_sub],
        (summable_periodize hb hω ψ x).tsum_sub hsum2]
      congr 1; rw [← tsum_mul_left]; congr 1; funext n
      rw [show x + b + (n : ℝ) * b = x + (n : ℝ) * b + b by ring]; ring
    rw [hdiff, periodize_add_period hb hω ψ x, ← mul_assoc, mul_inv_cancel₀ hω, one_mul, sub_self]
  · intro hper; obtain ⟨k₀, hk₀⟩ := exists_decay_weight hb ω
    let idxPos : ℕ → ℤ := fun n ↦ (n : ℤ)
    let idxNeg : ℕ → ℤ := fun n ↦ -((n : ℤ) + 1)
    let fpos : ℕ → ℝ → ℂ := fun n y ↦ ω ^ idxPos n * φ (y + (idxPos n : ℝ) * b)
    let fneg : ℕ → ℝ → ℂ := fun n y ↦ ω ^ idxNeg n * φ (y + (idxNeg n : ℝ) * b)
    let ψpos : ℝ → ℂ := fun x ↦ ∑' n : ℕ, fpos n x
    have hna (n : ℕ) : (idxNeg n).natAbs = n + 1 := by simp only [idxNeg]; omega
    have hgeom_shift : Summable fun n : ℕ ↦ (Real.exp (-1)) ^ (idxNeg n).natAbs :=
      ((summable_nat_add_iff 1).mpr summable_exp_neg_one_nat).congr fun n ↦ by rw [hna n]
    have hsum_pos (x : ℝ) : Summable fun n : ℕ ↦ fpos n x :=
      (summable_periodize hb hω φ x).comp_injective Nat.cast_injective
    have hsum_neg (x : ℝ) : Summable fun n : ℕ ↦ fneg n x :=
      (summable_periodize hb hω φ x).comp_injective fun m k hmk ↦ by
        simp only [idxNeg] at hmk; omega
    have hpos_eq_neg : ψpos = fun x ↦ -(∑' n : ℕ, fneg n x) := funext fun x ↦
      eq_neg_of_add_eq_zero_left ((tsum_of_nat_of_neg_add_one (hsum_pos x) (hsum_neg x)).symm.trans
        (hper x))
    have hlocal_pos := contDiffAt_and_iteratedFDeriv_tsum_shift hb hω φ idxPos
      (by simpa only [idxPos, Int.natAbs_natCast] using summable_exp_neg_one_nat)
    have hlocal_neg := contDiffAt_and_iteratedFDeriv_tsum_shift hb hω φ idxNeg hgeom_shift
    have hψ_decay (r m : ℕ) :
        ∃ C : ℝ, ∀ x : ℝ, Real.exp ((r : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ m ψpos x‖ ≤ C := by
      refine ⟨(∑' n : ℕ, (Real.exp (-1)) ^ n) * ExpSchwartzMap.seminorm ℂ (r + k₀) m φ,
        fun x ↦ ?_⟩
      simp only [Real.norm_eq_abs]
      have hhalf (n : ℤ) (hsign : |x| + (n.natAbs : ℝ) * b ≤ |x + (n : ℝ) * b|) :
          Real.exp ((r : ℝ) * |x|) *
              ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ ω ^ n * φ (y + (n : ℝ) * b)) x‖ ≤
            (Real.exp (-1)) ^ n.natAbs * ExpSchwartzMap.seminorm ℂ (r + k₀) m φ :=
        norm_shift_term_le hω φ (r + k₀) m n x ((r : ℝ) * |x|) (by
          push_cast
          have h1 := mul_le_mul_of_nonneg_left hk₀ (Nat.cast_nonneg (α := ℝ) n.natAbs)
          have h2 := mul_le_mul_of_nonneg_left hsign (by positivity : (0 : ℝ) ≤ (r : ℝ) + k₀)
          have h3 : 0 ≤ (k₀ : ℝ) * |x| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg x)
          have h4 : 0 ≤ (r : ℝ) * ((n.natAbs : ℝ) * b) := by positivity
          linarith)
      rcases le_total 0 x with hx | hx
      · rw [(hlocal_pos x).2 m, ← tsum_mul_right]
        refine exp_mul_norm_tsum_le (summable_exp_neg_one_nat.mul_right _) fun n ↦ ?_
        simpa only [idxPos, Int.natAbs_natCast] using hhalf (idxPos n) (by
          simp only [idxPos, Int.natAbs_natCast, Int.cast_natCast]
          rw [abs_of_nonneg hx, abs_of_nonneg (by positivity)])
      · rw [hpos_eq_neg]
        change Real.exp ((r : ℝ) * |x|) *
            ‖iteratedFDeriv ℝ m (-(fun y ↦ ∑' n : ℕ, fneg n y)) x‖ ≤ _
        rw [iteratedFDeriv_neg_apply, norm_neg, (hlocal_neg x).2 m]
        have hbound := exp_mul_norm_tsum_le (hgeom_shift.mul_right
            (ExpSchwartzMap.seminorm ℂ (r + k₀) m φ)) fun n ↦ hhalf (idxNeg n) (by
          rw [hna n, abs_of_nonpos hx, show x + (idxNeg n : ℝ) * b = x - ((n + 1 : ℕ) : ℝ) * b by
            simp only [idxNeg]; push_cast; ring,
            abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)])]; linarith)
        have hle_tail : ∑' n : ℕ, (Real.exp (-1)) ^ (idxNeg n).natAbs ≤
            ∑' n : ℕ, (Real.exp (-1)) ^ n := by
          rw [summable_exp_neg_one_nat.tsum_eq_zero_add, tsum_congr fun n ↦ by rw [hna n]]
          linarith [pow_zero (Real.exp (-1))]
        exact hbound.trans (by
          rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hle_tail (apply_nonneg _ _))
    refine ⟨⟨ψpos, contDiff_iff_contDiffAt.mpr fun x₀ ↦ (hlocal_pos x₀).1, hψ_decay⟩, ?_⟩
    ext x; change diffOpCLM b ω ⟨ψpos, _, hψ_decay⟩ x = φ x; rw [diffOpCLM_apply]
    change ψpos x - ω * ψpos (x + b) = φ x
    have hshift : ω * ψpos (x + b) = ∑' n : ℕ, fpos (n + 1) x := by
      simp only [ψpos, ← tsum_mul_left]; congr 1; funext n; simp only [fpos, idxPos]
      have harg : x + b + ((n : ℤ) : ℝ) * b = x + (((n + 1 : ℕ) : ℤ) : ℝ) * b := by
        push_cast; ring
      have hpow : ω * ω ^ (n : ℤ) = ω ^ ((n + 1 : ℕ) : ℤ) := by
        push_cast; rw [zpow_add_one₀ hω, mul_comm]
      rw [← mul_assoc, hpow, harg]
    dsimp only [ψpos]; rw [(hsum_pos x).tsum_eq_zero_add, hshift]; simp [fpos, idxPos]

/-- For `b > 0` and `ω ≠ 0`, the range of `diffOpCLM b ω` is a closed subspace of
`ExpSchwartzMap ℝ ℂ`. -/
theorem isClosed_range_diffOpCLM {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) :
    IsClosed (LinearMap.range (diffOpCLM b ω).toLinearMap : Set (ExpSchwartzMap ℝ ℂ)) := by
  have heq : (LinearMap.range (diffOpCLM b ω).toLinearMap : Set (ExpSchwartzMap ℝ ℂ)) =
      ⋂ x : ℝ, { φ : ExpSchwartzMap ℝ ℂ | periodizeEvalCLM hb hω x φ = 0 } := by
    ext φ; simp [mem_range_diffOpCLM_iff hb hω]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_eq (periodizeEvalCLM hb hω x).continuous continuous_const

private theorem bump_zero_outside {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (t : ℝ)
    (ht : t ∉ Set.Icc (-r₂) r₂) : (⟨r₁, r₂, hr₁, hr⟩ : ContDiffBump (0 : ℝ)) t = 0 :=
  ContDiffBump.zero_of_le_dist _ (by
    rw [Real.dist_eq, sub_zero]; by_contra hlt; push Not at hlt
    exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)

/-- For `0 < b` and `b / 2 < b'`, every `φ : ExpSchwartzMap ℝ ℂ` differs from a smooth function
supported in `[-b', b']` by an element of the range of `diffOpCLM b ω`. -/
theorem exists_supportedIn_sub_mem_range_diffOpCLM {b b' : ℝ} (hb : 0 < b) (hb' : b / 2 < b')
    {ω : ℂ} (hω : ω ≠ 0) (φ : ExpSchwartzMap ℝ ℂ) :
    ∃ g : 𝓓^{⊤}_{⟨Set.Icc (-b') b', isCompact_Icc⟩}(ℝ, ℂ),
      φ - ofSupportedInCLM ℂ _ g ∈ LinearMap.range (diffOpCLM b ω).toLinearMap := by
  let χ : ContDiffBump (0 : ℝ) := ⟨b / 2, b', half_pos hb, hb'⟩
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℤ, χ (x + (n : ℝ) * b)
  have hS_fin (x₀ : ℝ) : ∃ N : ℕ, ∀ x ∈ Metric.closedBall x₀ 1,
      ∀ n : ℤ, n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → χ (x + (n : ℝ) * b) = 0 := by
    refine ⟨Nat.ceil ((b' + |x₀| + 1) / b), fun x hx n hn ↦ χ.zero_of_le_dist ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hdist : |x - x₀| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hxabs : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
    have hn_gt : ((Nat.ceil ((b' + |x₀| + 1) / b) : ℕ) : ℝ) < (n.natAbs : ℝ) :=
      mod_cast (show Nat.ceil ((b' + |x₀| + 1) / b) < n.natAbs by
        simp only [Finset.mem_Icc, not_and, not_le] at hn
        by_cases hneg : -(Nat.ceil ((b' + |x₀| + 1) / b) : ℤ) ≤ n
        · have := hn hneg; omega
        · omega)
    have hnb : b' + |x₀| + 1 < (n.natAbs : ℝ) * b :=
      (div_lt_iff₀ hb).mp ((Nat.le_ceil _).trans_lt hn_gt)
    have h1 : (n.natAbs : ℝ) * b = |(x + (n : ℝ) * b) - x| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hb, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
    linarith [abs_sub (x + (n : ℝ) * b) x]
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S := contDiff_iff_contDiffAt.mpr fun x₀ ↦ by
    obtain ⟨N, hN⟩ := hS_fin x₀
    have heq : S =ᶠ[𝓝 x₀] fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), χ (x + (n : ℝ) * b) := by
      filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      exact tsum_eq_sum fun n hn ↦ hN x hx n hn
    exact (ContDiff.sum fun n _ ↦ χ.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq heq
  have hS_pos (x : ℝ) : 1 ≤ S x := by
    obtain ⟨N, hN⟩ := hS_fin x
    have hmem : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
    have hfin : S x = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), χ (x + (n : ℝ) * b) :=
      tsum_eq_sum fun n hn ↦ hN x hmem n hn
    let m : ℤ := ⌊x / b + 1 / 2⌋
    have hdist_n₀ : |x + ((-m : ℤ) : ℝ) * b| ≤ b / 2 := by
      rw [show x + ((-m : ℤ) : ℝ) * b = (x / b - (m : ℝ)) * b by
        simp only [Int.cast_neg]; field_simp [hb.ne']; ring, abs_mul, abs_of_pos hb]
      have habs_le : |x / b - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [Int.floor_le (x / b + 1 / 2)],
         by linarith [Int.lt_floor_add_one (x / b + 1 / 2)]⟩
      nlinarith
    have hχ_one : χ (x + ((-m : ℤ) : ℝ) * b) = 1 :=
      χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hdist_n₀)
    have hn₀_mem : -m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      by_contra hnot; linarith [hN x hmem (-m) hnot]
    rw [hfin, ← hχ_one]
    exact Finset.single_le_sum (f := fun n : ℤ ↦ χ (x + (n : ℝ) * b)) (fun _ _ ↦ χ.nonneg) hn₀_mem
  have hS_per (x : ℝ) (n : ℤ) : S (x + (n : ℝ) * b) = S x := by
    unfold S
    rw [show (fun k : ℤ ↦ χ (x + (n : ℝ) * b + (k : ℝ) * b)) =
        fun k : ℤ ↦ χ (x + ((k + n : ℤ) : ℝ) * b) from funext fun k ↦ by congr 1; push_cast; ring]
    exact (Equiv.addRight n).tsum_eq fun m : ℤ ↦ χ (x + (m : ℝ) * b)
  let η : ℝ → ℝ := fun x ↦ χ x / S x
  have hη_sum (x : ℝ) : ∑' n : ℤ, η (x + (n : ℝ) * b) = 1 := by
    rw [show (fun n : ℤ ↦ η (x + (n : ℝ) * b)) = fun n : ℤ ↦ χ (x + (n : ℝ) * b) * (S x)⁻¹ from
        funext fun n ↦ by simp only [η, hS_per x n, div_eq_mul_inv], tsum_mul_right]
    exact mul_inv_cancel₀ (by linarith [hS_pos x])
  let g : 𝓓^{⊤}_{⟨Set.Icc (-b') b', isCompact_Icc⟩}(ℝ, ℂ) :=
    { toFun := fun x ↦ (η x : ℂ) * periodize b ω φ x
      contDiff' := (Complex.ofRealCLM.contDiff.comp (χ.contDiff.div hS_smooth fun x ↦ by
        linarith [hS_pos x])).mul (contDiff_periodize hb hω φ)
      zero_on_compl' := fun x hx ↦ by
        have hχ0 : χ x = 0 := bump_zero_outside (half_pos hb) hb' x hx
        simp [η, hχ0] }
  refine ⟨g, (mem_range_diffOpCLM_iff hb hω _).mpr fun x ↦ ?_⟩
  have hlin : periodize b ω (φ - ofSupportedInCLM ℂ _ g) x =
      periodize b ω φ x - periodize b ω (ofSupportedInCLM ℂ _ g) x := by
    simpa only [periodizeEvalCLM_apply] using map_sub (periodizeEvalCLM hb hω x) φ _
  rw [hlin, sub_eq_zero]; symm
  have hterm (n : ℤ) : ω ^ n * (ofSupportedInCLM ℂ _ g) (x + (n : ℝ) * b) =
      (η (x + (n : ℝ) * b) : ℂ) * periodize b ω φ x := by
    rw [ofSupportedInCLM_apply]
    change ω ^ n * ((η (x + (n : ℝ) * b) : ℂ) * periodize b ω φ (x + (n : ℝ) * b)) = _
    rw [periodize_add_zsmul hb hω φ x n]
    have hcancel : ω ^ n * ω ^ (-n) = 1 := by rw [← zpow_add₀ hω, add_neg_cancel, zpow_zero]
    calc
      ω ^ n * ((η (x + (n : ℝ) * b) : ℂ) * (ω ^ (-n) * periodize b ω φ x)) =
          (η (x + (n : ℝ) * b) : ℂ) * ((ω ^ n * ω ^ (-n)) * periodize b ω φ x) := by ring
      _ = (η (x + (n : ℝ) * b) : ℂ) * periodize b ω φ x := by rw [hcancel, one_mul]
  change ∑' n : ℤ, ω ^ n * (ofSupportedInCLM ℂ _ g) (x + (n : ℝ) * b) = periodize b ω φ x
  simp_rw [hterm, tsum_mul_right]
  obtain ⟨N, hN⟩ := hS_fin x
  have hmem : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have hsum_η : (∑' n : ℤ, η (x + (n : ℝ) * b)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), η (x + (n : ℝ) * b) :=
    tsum_eq_sum fun n hn ↦ by simp [η, hN x hmem n hn]
  have hsum_ηC : (∑' n : ℤ, (η (x + (n : ℝ) * b) : ℂ)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (η (x + (n : ℝ) * b) : ℂ) :=
    tsum_eq_sum fun n hn ↦ by simp [η, hN x hmem n hn]
  rw [hsum_ηC, ← Complex.ofReal_sum, ← hsum_η, hη_sum x, Complex.ofReal_one, one_mul]

end DifferenceAndPeriodization

/-! ### Concrete witnesses in `ExpSchwartzMap ℝ ℂ` -/

section Witnesses

private theorem exists_poly_iteratedDeriv_exp_neg_sq (n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x = p.eval x * Real.exp (-x ^ 2) := by
  induction n with
  | zero => exact ⟨1, fun x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative - Polynomial.C 2 * Polynomial.X * p, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) =
        fun y ↦ p.eval y * Real.exp (-y ^ 2) from funext hp]
    have hderiv : HasDerivAt (fun y : ℝ ↦ p.eval y * Real.exp (-y ^ 2))
        (p.derivative.eval x * Real.exp (-x ^ 2) +
          p.eval x * (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1)))) x :=
      (p.hasDerivAt x).mul (HasDerivAt.exp ((hasDerivAt_pow 2 x).neg))
    rw [hderiv.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

private theorem gaussian_decay_bound (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ,
      Real.exp ((k : ℝ) * ‖x‖) *
        ‖iteratedFDeriv ℝ n (fun y : ℝ ↦ ((Real.exp (-y ^ 2) : ℝ) : ℂ)) x‖ ≤ C := by
  obtain ⟨p, hp⟩ := exists_poly_iteratedDeriv_exp_neg_sq n
  let C₁ : ℝ := ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * (j.factorial : ℝ)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C₁ * Real.exp (((k : ℝ) + 1) ^ 2 / 4), fun x ↦ ?_⟩
  have hsmooth_r : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.exp (-y ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  have hnorm_eq : ‖iteratedFDeriv ℝ n (fun y : ℝ ↦ ((Real.exp (-y ^ 2) : ℝ) : ℂ)) x‖ =
      |p.eval x| * Real.exp (-x ^ 2) := by
    have h1 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hsmooth_r.contDiffAt (x := x)) (mod_cast le_top : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ fun y : ℝ ↦ Real.exp (-y ^ 2)) x‖ = _
    rw [h1, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp x, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  have hpoly : |p.eval x| ≤ C₁ * Real.exp |x| := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_pow]
    have hpow := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp
      (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) j)
    have h1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg (p.coeff j)); linarith
  have hexp_sq : Real.exp ((k : ℝ) * |x|) * Real.exp |x| * Real.exp (-x ^ 2) ≤
      Real.exp (((k : ℝ) + 1) ^ 2 / 4) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, show x ^ 2 = |x| ^ 2 from (sq_abs x).symm]
    nlinarith [sq_nonneg (|x| - ((k : ℝ) + 1) / 2)]
  rw [Real.norm_eq_abs, hnorm_eq]
  calc
    Real.exp ((k : ℝ) * |x|) * (|p.eval x| * Real.exp (-x ^ 2))
        ≤ Real.exp ((k : ℝ) * |x|) * ((C₁ * Real.exp |x|) * Real.exp (-x ^ 2)) := by gcongr
    _ = C₁ * (Real.exp ((k : ℝ) * |x|) * Real.exp |x| * Real.exp (-x ^ 2)) := by ring
    _ ≤ C₁ * Real.exp (((k : ℝ) + 1) ^ 2 / 4) := mul_le_mul_of_nonneg_left hexp_sq hC₁

/-- The Gaussian function `x ↦ exp (-x ^ 2)` as an element of `ExpSchwartzMap ℝ ℂ`. -/
noncomputable def gaussian : ExpSchwartzMap ℝ ℂ where
  toFun x := ((Real.exp (-x ^ 2) : ℝ) : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  decay' := gaussian_decay_bound

/-- Evaluation formula for `gaussian`. -/
@[simp]
theorem gaussian_apply (x : ℝ) : gaussian x = ((Real.exp (-x ^ 2) : ℝ) : ℂ) := by rfl

/-- The Gaussian witness `gaussian` is nowhere vanishing on `ℝ`. -/
theorem gaussian_ne_zero (x : ℝ) : gaussian x ≠ 0 := by
  rw [gaussian_apply]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- For every `b > 0` and `ω ≠ 0`, there exists `φ : ExpSchwartzMap ℝ ℂ` whose twisted
periodization does not vanish at `0`. -/
theorem exists_periodize_ne_zero {b : ℝ} (hb : 0 < b) {ω : ℂ} (hω : ω ≠ 0) :
    ∃ φ : ExpSchwartzMap ℝ ℂ, periodize b ω φ 0 ≠ 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨b / 4, b / 2, by positivity, by linarith⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.Icc (-(b / 2)) (b / 2), isCompact_Icc⟩
  let g : 𝓓^{⊤}_{K}(ℝ, ℂ) :=
    { toFun := fun x ↦ (χ x : ℂ)
      contDiff' := Complex.ofRealCLM.contDiff.comp χ.contDiff
      zero_on_compl' := fun x hx ↦ by
        simp only [Pi.zero_apply, Complex.ofReal_eq_zero]
        exact bump_zero_outside (by positivity) (by linarith) x hx }
  refine ⟨ofSupportedInCLM ℂ K g, ?_⟩
  rw [← periodizeEvalCLM_apply hb hω 0]
  have hsingle : periodizeEvalCLM hb hω 0 (ofSupportedInCLM ℂ K g) = 1 := by
    rw [periodizeEvalCLM_apply]; unfold periodize
    rw [tsum_eq_single (0 : ℤ)]
    · have h0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      rw [ofSupportedInCLM_apply]
      change ω ^ (0 : ℤ) * (χ (0 + ((0 : ℤ) : ℝ) * b) : ℂ) = 1
      simp [h0]
    · intro n hn
      have hnb : b / 2 ≤ |(n : ℝ) * b| := by
        rw [abs_mul, abs_of_pos hb, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hn1 : (1 : ℝ) ≤ (n.natAbs : ℝ) :=
          mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hn)
        nlinarith
      have hχ0 : χ ((n : ℝ) * b) = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hnb)
      rw [ofSupportedInCLM_apply]
      change ω ^ n * (χ (0 + (n : ℝ) * b) : ℂ) = 0
      rw [zero_add, hχ0]; simp
  rw [hsingle]; exact one_ne_zero

end Witnesses

end ExpSchwartzMap

end PaperLib.LocallyConvex
