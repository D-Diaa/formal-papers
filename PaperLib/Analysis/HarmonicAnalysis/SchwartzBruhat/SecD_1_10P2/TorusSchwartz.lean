/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial

/-!
# Smooth (Schwartz–Bruhat) Functions on the `n`-Torus

This module develops the locally convex space `SchwartzBruhat.TorusSchwartz n` of smooth
complex-valued functions on the `n`-dimensional unit torus
`UnitAddTorus (Fin n) = (ℝ / ℤ)^n`, equipped with its canonical family of `C^∞` supremum
seminorms and its equivalent families of `L^q` Sobolev seminorms for all `1 ≤ q < ∞`.

## Main declarations

* `SchwartzBruhat.torusPartialDeriv`: multi-index partial derivative `∂^μ` on
  `UnitAddTorus (Fin n)`, defined by iterating coordinate directional derivatives.
* `SchwartzBruhat.mFourierCoeff_torusPartialDeriv`: exact Fourier symbol identity
  `mFourierCoeff (∂^μ f) ξ = (∏ i, (2πi ξ_i)^{μ_i}) * mFourierCoeff f ξ`.
* `SchwartzBruhat.torusPartialDeriv_torusPartialDeriv`: additive composition
  `∂^μ (∂^ν f) = ∂^{μ + ν} f` on smooth functions.
* `SchwartzBruhat.TorusSchwartz`: the complex vector space of smooth functions on
  `UnitAddTorus (Fin n)`, equipped with `torusSupSeminorm`, its canonical locally convex
  Hausdorff topology (`withSeminorms_torusSupSeminorm`), and the continuous linear partial
  derivative operators `torusPartialDerivCLM`.
* `SchwartzBruhat.torusLpSeminorm` and `SchwartzBruhat.torusLpSeminorm_eq_integral_rpow`: the
  `L^q`-seminorms `‖∂^μ f‖_{L^q(𝕋^n)}` for `1 ≤ q`.
* `SchwartzBruhat.norm_mFourierCoeff_le_integral_norm` and
  `SchwartzBruhat.pow_mul_norm_mFourierCoeff_le_integral_torusPartialDeriv`: `L^1` decay bounds
  for Fourier coefficients via high-order partial derivatives.
* `SchwartzBruhat.summable_sobolev_mFourierCoeff` and
  `SchwartzBruhat.exists_tsum_sobolev_mFourierCoeff_le`: Sobolev `H^s` norm control by `L^1`
  norms of order-`N` partial derivatives when `2 N - 2 s ≥ n + 1`.
* `SchwartzBruhat.exists_norm_le_integral_torusPartialDeriv`: pointwise supremum bound by `L^1`
  norms of `f` and its `(n + 1)`-st coordinate partials.
* `SchwartzBruhat.exists_rpow_iSup_torusPartialDeriv_le_sum_integral`: `q`-th power supremum
  bound by a finite linear combination of `L^q` integrals of partial derivatives.
* `SchwartzBruhat.torusLpSeminorm_le_torusSupSeminorm` and
  `SchwartzBruhat.withSeminorms_torusLpSeminorm`: equivalence of the `L^q` and `L^∞` seminorm
  families generating the canonical topology on `TorusSchwartz n`.
* `SchwartzBruhat.nontrivial_torusSchwartz`, `SchwartzBruhat.torusSupSeminorm_mFourierElem`,
  and `SchwartzBruhat.torusLpSeminorm_mFourierElem`: exact mode evaluations and non-vacuity.

## Source correspondence

* Formalizes the smooth torus space `C^∞(𝕋^n) = S(𝕋^n)` and its `L^q` / `L^∞` seminorm
  equivalence, including the `L^1` Fourier-decay, Sobolev `H^s`, pointwise supremum, and
  `q`-th power `L^q` domination estimates.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real ENNReal NNReal

namespace SchwartzBruhat

/-! ### Multi-index partial derivatives on the `n`-torus -/

private lemma fin_foldl_induction {α : Type*} {n : ℕ} (motive : Fin (n + 1) → α → Prop)
    (step : α → Fin n → α) (init : α)
    (h0 : motive 0 init)
    (hstep : ∀ (i : Fin n) (a : α), motive i.castSucc a → motive i.succ (step a i)) :
    motive (Fin.last n) (Fin.foldl n step init) := by
  induction n with
  | zero =>
    rw [Fin.foldl_zero]
    exact h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    have hprev := ih (fun k a ↦ motive k.castSucc a) (fun a i ↦ step a i.castSucc)
      (by rw [Fin.castSucc_zero]; exact h0)
      (fun i a ha ↦ by rw [← Fin.succ_castSucc]; exact hstep i.castSucc a ha)
    rw [← Fin.succ_last]
    exact hstep (Fin.last n) _ hprev

/-- The multi-index partial derivative `∂^μ f` on `UnitAddTorus (Fin n)`, obtained by iterating
the coordinate directional derivative along `Pi.single i 1` `μ i` times for each `i : Fin n`. -/
def torusPartialDeriv {n : ℕ} (μ : Fin n → ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    UnitAddTorus (Fin n) → ℂ :=
  Fin.foldl n
    (fun g i ↦ (fun h ↦ UnitAddTorus.lineDeriv h (Pi.single i (1 : ℝ)))^[μ i] g) f

private lemma iterate_lineDeriv_mem_smoothFunctions {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (w : Fin n → ℝ) (k : ℕ) :
    (fun h ↦ UnitAddTorus.lineDeriv h w)^[k] f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact UnitAddTorus.lineDeriv_mem_smoothFunctions ih w

private lemma mFourierCoeff_iterate_lineDeriv_single {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (i : Fin n) (k : ℕ)
    (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff
      ((fun h ↦ UnitAddTorus.lineDeriv h (Pi.single i (1 : ℝ)))^[k] f) ξ =
      (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ k * UnitAddTorus.mFourierCoeff f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      UnitAddTorus.mFourierCoeff_lineDeriv
        (iterate_lineDeriv_mem_smoothFunctions hf (Pi.single i (1 : ℝ)) k)
        (Pi.single i (1 : ℝ)) ξ, ih]
    have hsum :
        ∑ j : Fin n, (ξ j : ℂ) * (((Pi.single i (1 : ℝ) : Fin n → ℝ) j : ℝ) : ℂ) = (ξ i : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, pow_succ']
    ring

/-- The zero multi-index partial derivative is the identity. -/
@[simp]
theorem torusPartialDeriv_zero {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    torusPartialDeriv (0 : Fin n → ℕ) f = f := by
  unfold torusPartialDeriv
  refine fin_foldl_induction (motive := fun _ g ↦ g = f) _ _ rfl ?_
  intro i g hg
  simp [hg]

/-- Multi-index partial derivatives preserve smoothness on `UnitAddTorus (Fin n)`. -/
theorem torusPartialDeriv_mem_smoothFunctions {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (μ : Fin n → ℕ) :
    torusPartialDeriv μ f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  unfold torusPartialDeriv
  refine fin_foldl_induction
    (motive := fun _ g ↦ g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) _ _ hf ?_
  intro i g hg
  exact iterate_lineDeriv_mem_smoothFunctions hg (Pi.single i (1 : ℝ)) (μ i)

/-- **Exact Fourier symbol formula for multi-index partial derivatives on the `n`-torus.** -/
theorem mFourierCoeff_torusPartialDeriv {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (μ : Fin n → ℕ) (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPartialDeriv μ f) ξ =
      (∏ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ μ i) *
        UnitAddTorus.mFourierCoeff f ξ := by
  unfold torusPartialDeriv
  have hmain :
      (Fin.foldl n
        (fun g i ↦ (fun h ↦ UnitAddTorus.lineDeriv h (Pi.single i (1 : ℝ)))^[μ i] g) f) ∈
          TauCeti.UnitAddTorus.smoothFunctions (Fin n) ∧
      UnitAddTorus.mFourierCoeff
        (Fin.foldl n
          (fun g i ↦ (fun h ↦ UnitAddTorus.lineDeriv h (Pi.single i (1 : ℝ)))^[μ i] g) f) ξ =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < (Fin.last n).val),
          (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ μ j) *
          UnitAddTorus.mFourierCoeff f ξ := by
    refine fin_foldl_induction
      (motive := fun k g ↦
        g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) ∧
        UnitAddTorus.mFourierCoeff g ξ =
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
            (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ μ j) *
            UnitAddTorus.mFourierCoeff f ξ)
      _ _ ?_ ?_
    · refine ⟨hf, ?_⟩
      have hemp : Finset.univ.filter (fun j : Fin n ↦ j.val < (0 : Fin (n + 1)).val) = ∅ := by
        ext j
        simp
      rw [hemp, Finset.prod_empty, one_mul]
    · intro i g ⟨hgs, hgc⟩
      refine ⟨iterate_lineDeriv_mem_smoothFunctions hgs (Pi.single i (1 : ℝ)) (μ i), ?_⟩
      rw [mFourierCoeff_iterate_lineDeriv_single hgs i (μ i) ξ, hgc, ← mul_assoc]
      have hfilt :
          Finset.univ.filter (fun j : Fin n ↦ j.val < i.succ.val) =
            insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.castSucc.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
        tauto
      have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < i.castSucc.val) := by
        simp [Fin.val_castSucc]
      rw [hfilt, Finset.prod_insert hnotmem]
  have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val < (Fin.last n).val) = Finset.univ := by
    ext j
    simp
  rw [huniv] at hmain
  exact hmain.2

private lemma mFourierCoeff_zero_fun {n : ℕ} (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin n) → ℂ) ξ = 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp

/-- Any multi-index partial derivative of the zero function vanishes. -/
@[simp]
theorem torusPartialDeriv_zero_fun {n : ℕ} (μ : Fin n → ℕ) :
    torusPartialDeriv μ (0 : UnitAddTorus (Fin n) → ℂ) = 0 := by
  have h0 : (0 : UnitAddTorus (Fin n) → ℂ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    Submodule.zero_mem _
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions h0 μ) h0 fun ξ ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv h0 μ ξ, mFourierCoeff_zero_fun, mul_zero]

/-- Multi-index partial derivatives are additive on smooth functions. -/
theorem torusPartialDeriv_add {n : ℕ} {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (μ : Fin n → ℕ) :
    torusPartialDeriv μ (f + g) = torusPartialDeriv μ f + torusPartialDeriv μ g := by
  have hfg := Submodule.add_mem _ hf hg
  have hμf := torusPartialDeriv_mem_smoothFunctions hf μ
  have hμg := torusPartialDeriv_mem_smoothFunctions hg μ
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions hfg μ) (Submodule.add_mem _ hμf hμg) fun ξ ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv hfg μ ξ,
    UnitAddTorus.mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hf)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hg) ξ,
    UnitAddTorus.mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hμf)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hμg) ξ,
    mFourierCoeff_torusPartialDeriv hf μ ξ, mFourierCoeff_torusPartialDeriv hg μ ξ, mul_add]

/-- Multi-index partial derivatives commute with complex scalar multiplication on smooth
functions. -/
theorem torusPartialDeriv_smul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (c : ℂ) (μ : Fin n → ℕ) :
    torusPartialDeriv μ (c • f) = c • torusPartialDeriv μ f := by
  have hcf := Submodule.smul_mem _ c hf
  have hμf := torusPartialDeriv_mem_smoothFunctions hf μ
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions hcf μ) (Submodule.smul_mem _ c hμf) fun ξ ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv hcf μ ξ, UnitAddTorus.mFourierCoeff_smul,
    UnitAddTorus.mFourierCoeff_smul, mFourierCoeff_torusPartialDeriv hf μ ξ,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Multi-index partial derivatives compose additively on smooth functions. -/
theorem torusPartialDeriv_torusPartialDeriv {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (μ ν : Fin n → ℕ) :
    torusPartialDeriv μ (torusPartialDeriv ν f) = torusPartialDeriv (μ + ν) f := by
  have hνf := torusPartialDeriv_mem_smoothFunctions hf ν
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions hνf μ)
    (torusPartialDeriv_mem_smoothFunctions hf (μ + ν)) fun ξ ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv hνf μ ξ, mFourierCoeff_torusPartialDeriv hf ν ξ,
    mFourierCoeff_torusPartialDeriv hf (μ + ν) ξ, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, pow_add]

/-- Action of a multi-index partial derivative on a Fourier monomial `UnitAddTorus.mFourier ξ`. -/
theorem torusPartialDeriv_mFourier {n : ℕ} (μ : Fin n → ℕ) (ξ : Fin n → ℤ) :
    torusPartialDeriv μ (UnitAddTorus.mFourier ξ) =
      (∏ i : Fin n, (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ μ i) •
        ⇑(UnitAddTorus.mFourier ξ) := by
  classical
  have hξ := TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions hξ μ) (Submodule.smul_mem _ _ hξ) fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv hξ μ η, UnitAddTorus.mFourierCoeff_smul,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, smul_eq_mul]
  by_cases h : η = ξ
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-! ### The space `TorusSchwartz n` of smooth functions on the `n`-torus -/

/-- The space of smooth complex-valued functions on the `n`-dimensional unit torus
`UnitAddTorus (Fin n)`. -/
structure TorusSchwartz (n : ℕ) where
  /-- The underlying function on the `n`-torus. -/
  toFun : UnitAddTorus (Fin n) → ℂ
  /-- Smoothness of the lift to `Fin n → ℝ`. -/
  smooth' : toFun ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)

namespace TorusSchwartz

variable {n : ℕ}

/-- `FunLike` coercion of `TorusSchwartz n` to functions on `UnitAddTorus (Fin n)`. -/
instance instFunLike : FunLike (TorusSchwartz n) (UnitAddTorus (Fin n)) ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : TorusSchwartz n} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Every element of `TorusSchwartz n` belongs to `TauCeti.UnitAddTorus.smoothFunctions`. -/
theorem smooth (f : TorusSchwartz n) :
    (f : UnitAddTorus (Fin n) → ℂ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
  f.smooth'

/-- Every element of `TorusSchwartz n` is continuous on the torus. -/
protected theorem continuous (f : TorusSchwartz n) : Continuous f :=
  TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions f.smooth'

/-- Every element of `TorusSchwartz n` is integrable on the torus. -/
protected theorem integrable (f : TorusSchwartz n) : Integrable f :=
  TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions f.smooth'

/-- Zero smooth function on the torus. -/
instance instZero : Zero (TorusSchwartz n) :=
  ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Default inhabitant `0` of `TorusSchwartz n`. -/
instance instInhabited : Inhabited (TorusSchwartz n) :=
  ⟨0⟩

/-- Pointwise evaluation of `0 : TorusSchwartz n`. -/
instance instIsZeroApply : IsZeroApply (TorusSchwartz n) where

/-- Pointwise addition of smooth functions on the torus. -/
instance instAdd : Add (TorusSchwartz n) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, Submodule.add_mem _ f.smooth' g.smooth'⟩⟩

/-- Pointwise evaluation of `f + g`. -/
instance instIsAddApply : IsAddApply (TorusSchwartz n) where

/-- Pointwise negation of smooth functions on the torus. -/
instance instNeg : Neg (TorusSchwartz n) :=
  ⟨fun f ↦ ⟨-f.toFun, Submodule.neg_mem _ f.smooth'⟩⟩

/-- Pointwise evaluation of `-f`. -/
instance instIsNegApply : IsNegApply (TorusSchwartz n) where

/-- Pointwise subtraction of smooth functions on the torus. -/
instance instSub : Sub (TorusSchwartz n) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, Submodule.sub_mem _ f.smooth' g.smooth'⟩⟩

/-- Pointwise evaluation of `f - g`. -/
instance instIsSubApply : IsSubApply (TorusSchwartz n) where

/-- Natural-number scalar multiplication on `TorusSchwartz n`. -/
instance instNSMul : SMul ℕ (TorusSchwartz n) :=
  ⟨fun k f ↦ ⟨k • f.toFun, by
    simpa [← Nat.cast_smul_eq_nsmul ℂ] using Submodule.smul_mem _ (k : ℂ) f.smooth'⟩⟩

/-- Pointwise evaluation of `ℕ`-scalar multiplication. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (TorusSchwartz n) where

/-- Integer scalar multiplication on `TorusSchwartz n`. -/
instance instZSMul : SMul ℤ (TorusSchwartz n) :=
  ⟨fun k f ↦ ⟨k • f.toFun, by
    simpa [← Int.cast_smul_eq_zsmul ℂ] using Submodule.smul_mem _ (k : ℂ) f.smooth'⟩⟩

/-- Pointwise evaluation of `ℤ`-scalar multiplication. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (TorusSchwartz n) where

/-- Complex scalar multiplication on `TorusSchwartz n`. -/
instance instSMulComplex : SMul ℂ (TorusSchwartz n) :=
  ⟨fun c f ↦ ⟨c • f.toFun, Submodule.smul_mem _ c f.smooth'⟩⟩

/-- Pointwise evaluation of `ℂ`-scalar multiplication. -/
instance instIsSMulApplyComplex : IsSMulApply ℂ (TorusSchwartz n) where

/-- Real scalar multiplication on `TorusSchwartz n`. -/
instance instSMulReal : SMul ℝ (TorusSchwartz n) :=
  ⟨fun r f ↦ ⟨r • f.toFun, by
    have h : r • f.toFun = (r : ℂ) • f.toFun := by
      funext z
      simp [Complex.real_smul]
    rw [h]
    exact Submodule.smul_mem _ (r : ℂ) f.smooth'⟩⟩

/-- Pointwise evaluation of `ℝ`-scalar multiplication. -/
instance instIsSMulApplyReal : IsSMulApply ℝ (TorusSchwartz n) where

/-- Additive commutative group structure on `TorusSchwartz n`. -/
instance instAddCommGroup : AddCommGroup (TorusSchwartz n) :=
  FunLike.addCommGroup

/-- Complex vector space structure on `TorusSchwartz n`. -/
instance instModuleComplex : Module ℂ (TorusSchwartz n) :=
  FunLike.module

/-- Real vector space structure on `TorusSchwartz n`. -/
instance instModuleReal : Module ℝ (TorusSchwartz n) :=
  FunLike.module

/-- Compatibility of real and complex scalar multiplication on `TorusSchwartz n`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (TorusSchwartz n) :=
  FunLike.isScalarTower

end TorusSchwartz

/-- The multi-index partial derivative `∂^μ` as a `ℂ`-linear endomorphism of `TorusSchwartz n`. -/
def torusPartialDerivLM {n : ℕ} (μ : Fin n → ℕ) : TorusSchwartz n →ₗ[ℂ] TorusSchwartz n where
  toFun f := ⟨torusPartialDeriv μ f, torusPartialDeriv_mem_smoothFunctions f.smooth' μ⟩
  map_add' f g := by
    ext z
    exact congrFun (torusPartialDeriv_add f.smooth' g.smooth' μ) z
  map_smul' c f := by
    ext z
    exact congrFun (torusPartialDeriv_smul f.smooth' c μ) z

@[simp]
theorem coe_torusPartialDerivLM {n : ℕ} (μ : Fin n → ℕ) (f : TorusSchwartz n) :
    (torusPartialDerivLM μ f : UnitAddTorus (Fin n) → ℂ) = torusPartialDeriv μ f := by
  rfl

/-- The Fourier monomial `UnitAddTorus.mFourier ξ` as an element of `TorusSchwartz n`. -/
def mFourierElem {n : ℕ} (ξ : Fin n → ℤ) : TorusSchwartz n :=
  ⟨UnitAddTorus.mFourier ξ, TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ⟩

@[simp]
theorem coe_mFourierElem {n : ℕ} (ξ : Fin n → ℤ) :
    (mFourierElem ξ : UnitAddTorus (Fin n) → ℂ) = UnitAddTorus.mFourier ξ := by
  rfl

/-! ### Sup-seminorms, canonical topology, and `L^q`-seminorms -/

private lemma bddAbove_range_norm_torusPartialDeriv {n : ℕ} (μ : Fin n → ℕ)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) :
    BddAbove (Set.range fun z : UnitAddTorus (Fin n) ↦ ‖torusPartialDeriv μ f z‖) := by
  have hc : Continuous (fun z : UnitAddTorus (Fin n) ↦ ‖torusPartialDeriv μ f z‖) :=
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (torusPartialDeriv_mem_smoothFunctions hf μ)).norm
  simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hc.continuousOn

/-- The `C^∞` supremum seminorm `f ↦ sup_{z ∈ 𝕋^n} ‖∂^μ f(z)‖` on `TorusSchwartz n`. -/
def torusSupSeminorm (n : ℕ) (μ : Fin n → ℕ) : Seminorm ℂ (TorusSchwartz n) :=
  Seminorm.ofSMulLE
    (fun f : TorusSchwartz n ↦ ⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖)
    (by
      change ⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ (0 : UnitAddTorus (Fin n) → ℂ) z‖ = 0
      simp)
    (fun f g ↦ by
      refine ciSup_le fun z ↦ ?_
      have hadd : torusPartialDeriv μ (f + g : TorusSchwartz n) z =
          torusPartialDeriv μ f z + torusPartialDeriv μ g z :=
        congrFun (torusPartialDeriv_add f.smooth' g.smooth' μ) z
      rw [hadd]
      exact (norm_add_le _ _).trans <| add_le_add
        (le_ciSup (bddAbove_range_norm_torusPartialDeriv μ f.smooth') z)
        (le_ciSup (bddAbove_range_norm_torusPartialDeriv μ g.smooth') z))
    (fun c f ↦ by
      refine ciSup_le fun z ↦ ?_
      have hsmul : torusPartialDeriv μ (c • f : TorusSchwartz n) z =
          c • torusPartialDeriv μ f z :=
        congrFun (torusPartialDeriv_smul f.smooth' c μ) z
      rw [hsmul, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_range_norm_torusPartialDeriv μ f.smooth') z) (norm_nonneg c))

theorem torusSupSeminorm_apply (n : ℕ) (μ : Fin n → ℕ) (f : TorusSchwartz n) :
    torusSupSeminorm n μ f = ⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ := by
  rfl

/-- Pointwise domination of `‖∂^μ f(z)‖` by `torusSupSeminorm n μ f`. -/
theorem norm_torusPartialDeriv_le_torusSupSeminorm (n : ℕ) (μ : Fin n → ℕ) (f : TorusSchwartz n)
    (z : UnitAddTorus (Fin n)) :
    ‖torusPartialDeriv μ f z‖ ≤ torusSupSeminorm n μ f :=
  le_ciSup (bddAbove_range_norm_torusPartialDeriv μ f.smooth') z

/-- Upper bound criterion for `torusSupSeminorm n μ f`. -/
theorem torusSupSeminorm_le_bound (n : ℕ) (μ : Fin n → ℕ) (f : TorusSchwartz n) {M : ℝ}
    (hM : ∀ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ ≤ M) :
    torusSupSeminorm n μ f ≤ M :=
  ciSup_le hM

namespace TorusSchwartz

variable {n : ℕ}

/-- The canonical `C^∞` locally convex topology on `TorusSchwartz n`, generated by
`torusSupSeminorm n`. -/
instance instTopologicalSpace : TopologicalSpace (TorusSchwartz n) :=
  (SeminormFamily.moduleFilterBasis (torusSupSeminorm n)).topology'

/-- `TorusSchwartz n` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TorusSchwartz n) :=
  (SeminormFamily.addGroupFilterBasis (torusSupSeminorm n)).isTopologicalAddGroup

/-- The canonical uniform structure on `TorusSchwartz n`, generated by `torusSupSeminorm n`. -/
instance instUniformSpace : UniformSpace (TorusSchwartz n) :=
  fast_instance% (SeminormFamily.addGroupFilterBasis (torusSupSeminorm n)).uniformSpace

/-- `TorusSchwartz n` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (TorusSchwartz n) :=
  (SeminormFamily.addGroupFilterBasis (torusSupSeminorm n)).isUniformAddGroup

end TorusSchwartz

/-- The canonical topology on `TorusSchwartz n` is generated by `torusSupSeminorm n`. -/
theorem withSeminorms_torusSupSeminorm (n : ℕ) : WithSeminorms (torusSupSeminorm n) := by
  exact ⟨rfl⟩

namespace TorusSchwartz

variable {n : ℕ}

/-- Complex scalar multiplication on `TorusSchwartz n` is continuous. -/
instance instContinuousSMul : ContinuousSMul ℂ (TorusSchwartz n) :=
  (withSeminorms_torusSupSeminorm n).continuousSMul

/-- `TorusSchwartz n` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (TorusSchwartz n) :=
  (withSeminorms_torusSupSeminorm n).toLocallyConvexSpace

/-- `TorusSchwartz n` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (TorusSchwartz n) := by
  have : T1Space (TorusSchwartz n) :=
    (withSeminorms_torusSupSeminorm n).T1_of_separating fun f hf ↦ by
      have hex : ∃ z : UnitAddTorus (Fin n), f z ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (TorusSchwartz.ext h)
      obtain ⟨z, hz⟩ := hex
      refine ⟨0, ne_of_gt ?_⟩
      have hpos : 0 < ‖f z‖ := norm_pos_iff.2 hz
      have hle : ‖f z‖ ≤ torusSupSeminorm n 0 f := by
        simpa only [torusPartialDeriv_zero] using
          norm_torusPartialDeriv_le_torusSupSeminorm n 0 f z
      exact hpos.trans_le hle
  infer_instance

end TorusSchwartz

/-- The multi-index partial derivative `∂^μ` as a continuous `ℂ`-linear endomorphism of
`TorusSchwartz n`. -/
def torusPartialDerivCLM {n : ℕ} (μ : Fin n → ℕ) : TorusSchwartz n →L[ℂ] TorusSchwartz n where
  toLinearMap := torusPartialDerivLM μ
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms_torusSupSeminorm n)
      (withSeminorms_torusSupSeminorm n) (torusPartialDerivLM μ) fun ν ↦ ?_
    refine ⟨{ν + μ}, 1, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton, torusSupSeminorm_apply,
      coe_torusPartialDerivLM]
    rw [torusPartialDeriv_torusPartialDeriv f.smooth ν μ]

@[simp]
theorem coe_torusPartialDerivCLM {n : ℕ} (μ : Fin n → ℕ) (f : TorusSchwartz n) :
    (torusPartialDerivCLM μ f : UnitAddTorus (Fin n) → ℂ) = torusPartialDeriv μ f := by
  rfl

private lemma memLp_torusPartialDeriv {n : ℕ} {q : ℝ} (μ : Fin n → ℕ)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) :
    MemLp (torusPartialDeriv μ f) (ENNReal.ofReal q) volume := by
  have hc : Continuous (torusPartialDeriv μ f) :=
    TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (torusPartialDeriv_mem_smoothFunctions hf μ)
  obtain ⟨M, hM⟩ := bddAbove_range_norm_torusPartialDeriv μ hf
  exact MemLp.of_bound hc.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z ↦ hM ⟨z, rfl⟩)

/-- The `L^q` seminorm `f ↦ ‖∂^μ f‖_{L^q(𝕋^n)}` on `TorusSchwartz n` for `1 ≤ q`. -/
def torusLpSeminorm (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (μ : Fin n → ℕ) :
    Seminorm ℂ (TorusSchwartz n) :=
  Seminorm.ofSMulLE
    (fun f : TorusSchwartz n ↦
      ENNReal.toReal (MeasureTheory.eLpNorm (torusPartialDeriv μ f) (ENNReal.ofReal q) volume))
    (by
      change ENNReal.toReal
        (MeasureTheory.eLpNorm (torusPartialDeriv μ (0 : UnitAddTorus (Fin n) → ℂ))
          (ENNReal.ofReal q) volume) = 0
      simp)
    (fun f g ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        simpa using ENNReal.ofReal_le_ofReal hq
      have hadd : torusPartialDeriv μ (f + g : TorusSchwartz n) =
          torusPartialDeriv μ f + torusPartialDeriv μ g :=
        torusPartialDeriv_add f.smooth' g.smooth' μ
      change lpNorm (torusPartialDeriv μ (f + g : TorusSchwartz n)) (ENNReal.ofReal q) volume ≤
        lpNorm (torusPartialDeriv μ f) (ENNReal.ofReal q) volume +
        lpNorm (torusPartialDeriv μ g) (ENNReal.ofReal q) volume
      rw [hadd]
      exact lpNorm_add_le (memLp_torusPartialDeriv μ f.smooth') h1)
    (fun c f ↦ by
      have hsmul : torusPartialDeriv μ (c • f : TorusSchwartz n) =
          c • torusPartialDeriv μ f :=
        torusPartialDeriv_smul f.smooth' c μ
      change lpNorm (torusPartialDeriv μ (c • f : TorusSchwartz n)) (ENNReal.ofReal q) volume ≤
        ‖c‖ * lpNorm (torusPartialDeriv μ f) (ENNReal.ofReal q) volume
      rw [hsmul, lpNorm_const_smul]
      exact le_rfl)

theorem torusLpSeminorm_apply (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (μ : Fin n → ℕ)
    (f : TorusSchwartz n) :
    torusLpSeminorm n hq μ f =
      ENNReal.toReal (MeasureTheory.eLpNorm (torusPartialDeriv μ f) (ENNReal.ofReal q) volume) := by
  rfl

/-- Integral representation of `torusLpSeminorm`:
`torusLpSeminorm n hq μ f = (∫ z, ‖∂^μ f(z)‖ ^ q) ^ q⁻¹`. -/
theorem torusLpSeminorm_eq_integral_rpow (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (μ : Fin n → ℕ)
    (f : TorusSchwartz n) :
    torusLpSeminorm n hq μ f =
      (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ ^ q) ^ q⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hptop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (torusPartialDeriv μ f) volume :=
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (torusPartialDeriv_mem_smoothFunctions f.smooth' μ)).aestronglyMeasurable
  change lpNorm (torusPartialDeriv μ f) (ENNReal.ofReal q) volume = _
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hm, ENNReal.toReal_ofReal hq0.le]

/-- On the probability torus `UnitAddTorus (Fin n)`, every `L^q` seminorm (`1 ≤ q`) is bounded
above by the corresponding supremum seminorm. -/
theorem torusLpSeminorm_le_torusSupSeminorm (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (μ : Fin n → ℕ)
    (f : TorusSchwartz n) :
    torusLpSeminorm n hq μ f ≤ torusSupSeminorm n μ f := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hM0 : 0 ≤ torusSupSeminorm n μ f := apply_nonneg _ _
  rw [torusLpSeminorm_eq_integral_rpow]
  have hint_l : Integrable (fun z : UnitAddTorus (Fin n) ↦ ‖torusPartialDeriv μ f z‖ ^ q) := by
    have hc : Continuous (fun z : UnitAddTorus (Fin n) ↦ ‖torusPartialDeriv μ f z‖ ^ q) :=
      ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (torusPartialDeriv_mem_smoothFunctions f.smooth' μ)).norm).rpow_const
        fun _ ↦ Or.inr hq0.le
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle : ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ ^ q ≤
      (torusSupSeminorm n μ f) ^ q := by
    calc ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ ^ q
        ≤ ∫ _z : UnitAddTorus (Fin n), (torusSupSeminorm n μ f) ^ q :=
          integral_mono hint_l (integrable_const _) fun z ↦
            Real.rpow_le_rpow (norm_nonneg _)
              (norm_torusPartialDeriv_le_torusSupSeminorm n μ f z) hq0.le
      _ = (torusSupSeminorm n μ f) ^ q := by simp [probReal_univ]
  calc (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ ^ q) ^ q⁻¹
      ≤ ((torusSupSeminorm n μ f) ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
          (inv_nonneg.2 hq0.le)
    _ = torusSupSeminorm n μ f := Real.rpow_rpow_inv hM0 hq0.ne'

/-! ### Fourier `L^1` decay, Sobolev `H^s` bounds, and `L^q`–`L^∞` equivalence -/

/-- `L^1` bound on Fourier coefficients on `UnitAddTorus (Fin n)`. -/
theorem norm_mFourierCoeff_le_integral_norm {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ)
    (ξ : Fin n → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ ∫ z, ‖f z‖ := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with z
  rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]

/-- High-order derivative `L^1` decay estimate for Fourier coefficients of smooth functions on
`UnitAddTorus (Fin n)`. -/
theorem pow_mul_norm_mFourierCoeff_le_integral_torusPartialDeriv {n : ℕ}
    {f : UnitAddTorus (Fin n) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (N : ℕ) (ξ : Fin n → ℤ) (i : Fin n) :
    (2 * Real.pi * |(ξ i : ℝ)|) ^ N * ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤
      ∫ z, ‖torusPartialDeriv (Pi.single i N) f z‖ := by
  have hcoeff := mFourierCoeff_torusPartialDeriv hf (Pi.single i N) ξ
  have hprod :
      (∏ j : Fin n, (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ (Pi.single i N : Fin n → ℕ) j) =
        (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ N := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hprod] at hcoeff
  have hbound := norm_mFourierCoeff_le_integral_norm (torusPartialDeriv (Pi.single i N) f) ξ
  rw [hcoeff, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_intCast] at hbound
  exact hbound

private lemma exists_coord_abs_eq_norm {n : ℕ} [NeZero n] (ξ : Fin n → ℤ) :
    ∃ i : Fin n, ‖ξ‖ = |(ξ i : ℝ)| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i : Fin n ↦ ‖ξ i‖₊
  refine ⟨i, ?_⟩
  rw [← coe_nnNorm, Pi.nnNorm_def, hi, coe_nnNorm, Int.norm_eq_abs]

private lemma one_le_norm_of_ne_zero {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    (1 : ℝ) ≤ ‖ξ‖ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ξ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (funext h)
  have h1 : (1 : ℝ) ≤ |(ξ i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 : |(ξ i : ℝ)| ≤ ‖ξ‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ i
  exact h1.trans h2

private lemma one_add_sq_rpow_le {r s : ℝ} (hr : 1 ≤ r) :
    (1 + r ^ 2) ^ s ≤ 2 ^ max s 0 * r ^ (2 * s) := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs]
    calc (1 + r ^ 2) ^ s
        ≤ (2 * r ^ 2) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ = 2 ^ s * (r ^ 2) ^ s := Real.mul_rpow (by positivity) (by positivity)
      _ = 2 ^ s * r ^ (2 * s) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le, Nat.cast_ofNat]
  · rw [max_eq_right hs, Real.rpow_zero, one_mul]
    calc (1 + r ^ 2) ^ s
        ≤ (r ^ 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs
      _ = r ^ (2 * s) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le, Nat.cast_ofNat]

private lemma sobolev_term_le_rpow_of_ne_zero {n : ℕ} [NeZero n]
    {f : UnitAddTorus (Fin n) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (s : ℝ) (N : ℕ) {ξ : Fin n → ℤ} (hξ0 : ξ ≠ 0) :
    (1 + ‖ξ‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
      ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) *
        ∑ j : Fin n, (∫ z, ‖torusPartialDeriv (Pi.single j N) f z‖) ^ 2) *
          ‖ξ‖ ^ (2 * s - 2 * (N : ℝ)) := by
  set S_L1 : ℝ := ∑ j : Fin n, (∫ z, ‖torusPartialDeriv (Pi.single j N) f z‖) ^ 2
  have h1 : (1 : ℝ) ≤ ‖ξ‖ := one_le_norm_of_ne_zero hξ0
  have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one h1
  obtain ⟨i, hi⟩ := exists_coord_abs_eq_norm ξ
  have hdec := pow_mul_norm_mFourierCoeff_le_integral_torusPartialDeriv hf N ξ i
  rw [← hi] at hdec
  have hsq : (2 * Real.pi * ‖ξ‖) ^ (2 * N) * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤ S_L1 := by
    have hsq1 : ((2 * Real.pi * ‖ξ‖) ^ N * ‖UnitAddTorus.mFourierCoeff f ξ‖) ^ 2 ≤
        (∫ z, ‖torusPartialDeriv (Pi.single i N) f z‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdec 2
    have hsq2 : (∫ z, ‖torusPartialDeriv (Pi.single i N) f z‖) ^ 2 ≤ S_L1 :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ (∫ z, ‖torusPartialDeriv (Pi.single j N) f z‖) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    calc (2 * Real.pi * ‖ξ‖) ^ (2 * N) * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2
        = ((2 * Real.pi * ‖ξ‖) ^ N) ^ 2 * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 := by
          rw [← pow_mul, mul_comm N 2]
      _ = ((2 * Real.pi * ‖ξ‖) ^ N * ‖UnitAddTorus.mFourierCoeff f ξ‖) ^ 2 := (mul_pow ..).symm
      _ ≤ S_L1 := hsq1.trans hsq2
  have hcoeff_sq : ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
      S_L1 / ((2 * Real.pi) ^ (2 * N) * ‖ξ‖ ^ (2 * N)) := by
    rw [le_div_iff₀ (by positivity), mul_comm _ (_ * _), ← mul_pow]
    exact hsq
  calc (1 + ‖ξ‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2
      ≤ (2 ^ max s 0 * ‖ξ‖ ^ (2 * s)) *
          (S_L1 / ((2 * Real.pi) ^ (2 * N) * ‖ξ‖ ^ (2 * N))) :=
        mul_le_mul (one_add_sq_rpow_le h1) hcoeff_sq (sq_nonneg _) (by positivity)
    _ = ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_L1) *
          (‖ξ‖ ^ (2 * s) / ‖ξ‖ ^ (2 * N)) := by ring
    _ = ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_L1) *
          ‖ξ‖ ^ (2 * s - 2 * (N : ℝ)) := by
        rw [← Real.rpow_natCast ‖ξ‖ (2 * N), Nat.cast_mul, Nat.cast_ofNat,
          ← Real.rpow_sub hpos]

private lemma summable_sobolev_of_order {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (s : ℝ) (N : ℕ)
    (hN : (n : ℝ) + 1 ≤ 2 * (N : ℝ) - 2 * s) :
    Summable fun ξ : Fin n → ℤ ↦
      (1 + ‖ξ‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Summable.of_finite
  · have : NeZero n := ⟨hn.ne'⟩
    set K : ℝ := (2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) *
      ∑ j : Fin n, (∫ z, ‖torusPartialDeriv (Pi.single j N) f z‖) ^ 2
    have hsum_rpow : Summable fun ξ : Fin n → ℤ ↦ ‖ξ‖ ^ (2 * s - 2 * (N : ℝ)) := by
      refine TauCeti.summable_pi_int_norm_rpow (2 * s - 2 * (N : ℝ)) ?_
      simp only [Fintype.card_fin]
      linarith
    refine Summable.of_norm_bounded_eventually (hsum_rpow.mul_left K) ?_
    filter_upwards [(Set.finite_singleton (0 : Fin n → ℤ)).compl_mem_cofinite] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact sobolev_term_le_rpow_of_ne_zero hf s N (by simpa using hξ)

/-- For every `s : ℝ` and smooth function `f` on `UnitAddTorus (Fin n)`, the Sobolev `H^s`
Fourier series `∑' ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖mFourierCoeff f ξ‖ ^ 2` is summable. -/
theorem summable_sobolev_mFourierCoeff {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (s : ℝ) :
    Summable fun ξ : Fin n → ℤ ↦
      (1 + ‖ξ‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 := by
  let N : ℕ := ⌈max s 0⌉₊ + n + 1
  have hN : (n : ℝ) + 1 ≤ 2 * (N : ℝ) - 2 * s := by
    have hceil : max s 0 ≤ (⌈max s 0⌉₊ : ℝ) := Nat.le_ceil _
    have hs : s ≤ (⌈max s 0⌉₊ : ℝ) := (le_max_left s 0).trans hceil
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  exact summable_sobolev_of_order hf s N hN

/-- **Sobolev `H^s` norm bound by `L^1` norms of order-`N` partial derivatives.**
Whenever `2 * N - 2 * s ≥ n + 1`, there exists `C > 0` (depending only on `n`, `s`, `N`) such
that every smooth function `f` on `UnitAddTorus (Fin n)` satisfies the `H^s`–`W^{N,1}` bound. -/
theorem exists_tsum_sobolev_mFourierCoeff_le (n : ℕ) (s : ℝ) (N : ℕ)
    (hN : (n : ℝ) + 1 ≤ 2 * (N : ℝ) - 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n),
      ∑' ξ : Fin n → ℤ, (1 + ‖ξ‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
        (∫ z, ‖f z‖) ^ 2 +
          C * ∑ i : Fin n, (∫ z, ‖torusPartialDeriv (Pi.single i N) f z‖) ^ 2 := by
  have hsum_rpow : Summable fun ξ : Fin n → ℤ ↦ ‖ξ‖ ^ (2 * s - 2 * (N : ℝ)) := by
    refine TauCeti.summable_pi_int_norm_rpow (2 * s - 2 * (N : ℝ)) ?_
    simp only [Fintype.card_fin]
    linarith
  set S_rpow : ℝ := ∑' ξ : Fin n → ℤ, ‖ξ‖ ^ (2 * s - 2 * (N : ℝ))
  have hS_rpow_nonneg : 0 ≤ S_rpow := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set C : ℝ := (2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_rpow + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htsum :
        ∑' ξ : Fin 0 → ℤ, (1 + ‖ξ‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 =
          ‖UnitAddTorus.mFourierCoeff f 0‖ ^ 2 := by
      rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun ξ hξ ↦ absurd (Subsingleton.elim ξ 0) hξ)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, one_mul]
    rw [htsum, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_mFourierCoeff_le_integral_norm f 0) 2
  · have : NeZero n := ⟨hn.ne'⟩
    set S_L1 : ℝ := ∑ i : Fin n, (∫ z, ‖torusPartialDeriv (Pi.single i N) f z‖) ^ 2
    have hS_L1_nonneg : 0 ≤ S_L1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_f := summable_sobolev_of_order hf s N hN
    have hsplit := (hsum_f.sum_add_tsum_subtype_compl ({0} : Finset (Fin n → ℤ))).symm
    rw [Finset.sum_singleton] at hsplit
    rw [hsplit]
    have hzero : (1 + ‖(0 : Fin n → ℤ)‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f 0‖ ^ 2 ≤
        (∫ z, ‖f z‖) ^ 2 := by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mFourierCoeff_le_integral_norm f 0) 2
    have htail :
        ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
          (1 + ‖(ξ : Fin n → ℤ)‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
        C * S_L1 := by
      have hpt : ∀ ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
          (1 + ‖(ξ : Fin n → ℤ)‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
          ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_L1) *
            ‖(ξ : Fin n → ℤ)‖ ^ (2 * s - 2 * (N : ℝ)) :=
        fun ⟨ξ, hξ⟩ ↦ sobolev_term_le_rpow_of_ne_zero hf s N (by simpa using hξ)
      have hsub_le :
          (∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
            ‖(ξ : Fin n → ℤ)‖ ^ (2 * s - 2 * (N : ℝ))) ≤ S_rpow := by
        have hsp := (hsum_rpow.sum_add_tsum_subtype_compl ({0} : Finset (Fin n → ℤ))).symm
        rw [Finset.sum_singleton] at hsp
        have h0_nn : 0 ≤ ‖(0 : Fin n → ℤ)‖ ^ (2 * s - 2 * (N : ℝ)) :=
          Real.rpow_nonneg (norm_nonneg _) _
        linarith
      calc ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
            (1 + ‖(ξ : Fin n → ℤ)‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2
          ≤ ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
              ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_L1) *
                ‖(ξ : Fin n → ℤ)‖ ^ (2 * s - 2 * (N : ℝ)) :=
            Summable.tsum_le_tsum hpt (hsum_f.subtype _) ((hsum_rpow.subtype _).mul_left _)
        _ = ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_L1) *
              ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
                ‖(ξ : Fin n → ℤ)‖ ^ (2 * s - 2 * (N : ℝ)) := tsum_mul_left
        _ ≤ ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_L1) * S_rpow :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = ((2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_rpow) * S_L1 := by ring
        _ ≤ C * S_L1 := by
            have hle : (2 ^ max s 0 / (2 * Real.pi) ^ (2 * N)) * S_rpow ≤ C := by
              simp only [C, le_add_iff_nonneg_right, zero_le_one]
            exact mul_le_mul_of_nonneg_right hle hS_L1_nonneg
    exact add_le_add hzero htail

/-- **Pointwise `L^∞` bound by `L^1` norms of partial derivatives.**
There exists `C > 0` (depending only on `n`) such that for every smooth function `f` on
`UnitAddTorus (Fin n)` and every point `z`, `‖f z‖` is bounded by `‖f‖_{L^1}` plus `C` times
the sum of `‖∂_i^{n+1} f‖_{L^1}`. -/
theorem exists_norm_le_integral_torusPartialDeriv (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n),
      ∀ z : UnitAddTorus (Fin n),
        ‖f z‖ ≤ (∫ w, ‖f w‖) +
          C * ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (Pi.single i (n + 1)) f w‖ := by
  have hsum_rpow : Summable fun ξ : Fin n → ℤ ↦ ‖ξ‖ ^ (-((n + 1 : ℕ) : ℝ)) := by
    refine TauCeti.summable_pi_int_norm_rpow (-((n + 1 : ℕ) : ℝ)) ?_
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith
  set S_rpow : ℝ := ∑' ξ : Fin n → ℤ, ‖ξ‖ ^ (-((n + 1 : ℕ) : ℝ))
  have hS_rpow_nn : 0 ≤ S_rpow := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set C : ℝ := ((2 * Real.pi) ^ (n + 1))⁻¹ * S_rpow + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f hf z ↦ ?_⟩
  have hsum_coeff : Summable fun ξ : Fin n → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f ξ‖ := by
    simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf le_rfl 0
  have hhasSum :
      HasSum (fun ξ : Fin n → ℤ ↦ UnitAddTorus.mFourierCoeff f ξ • UnitAddTorus.mFourier ξ z)
        (f z) :=
    Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hf) z
  have hnorm_le_tsum : ‖f z‖ ≤ ∑' ξ : Fin n → ℤ, ‖UnitAddTorus.mFourierCoeff f ξ‖ := by
    rw [← hhasSum.tsum_eq]
    have hsum_term :
        Summable fun ξ : Fin n → ℤ ↦
          ‖UnitAddTorus.mFourierCoeff f ξ • UnitAddTorus.mFourier ξ z‖ := by
      refine hsum_coeff.congr fun ξ ↦ ?_
      rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]
    refine (norm_tsum_le_tsum_norm hsum_term).trans_eq ?_
    congr 1 with ξ
    rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]
  refine hnorm_le_tsum.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun ξ hξ ↦ absurd (Subsingleton.elim ξ 0) hξ)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact norm_mFourierCoeff_le_integral_norm f 0
  · have : NeZero n := ⟨hn.ne'⟩
    set S_L1 : ℝ := ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (Pi.single i (n + 1)) f w‖
    have hS_L1_nn : 0 ≤ S_L1 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    have hsplit := (hsum_coeff.sum_add_tsum_subtype_compl ({0} : Finset (Fin n → ℤ))).symm
    rw [Finset.sum_singleton] at hsplit
    rw [hsplit]
    have hzero : ‖UnitAddTorus.mFourierCoeff f 0‖ ≤ ∫ w, ‖f w‖ :=
      norm_mFourierCoeff_le_integral_norm f 0
    have htail :
        ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
          ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ C * S_L1 := by
      have hpt : ∀ ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
          ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤
          (((2 * Real.pi) ^ (n + 1))⁻¹ * S_L1) *
            ‖(ξ : Fin n → ℤ)‖ ^ (-((n + 1 : ℕ) : ℝ)) := by
        rintro ⟨ξ, hξ⟩
        have hξ0 : ξ ≠ 0 := by simpa using hξ
        have h1 : (1 : ℝ) ≤ ‖ξ‖ := one_le_norm_of_ne_zero hξ0
        have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one h1
        obtain ⟨i, hi⟩ := exists_coord_abs_eq_norm ξ
        have hdec := pow_mul_norm_mFourierCoeff_le_integral_torusPartialDeriv hf (n + 1) ξ i
        rw [← hi] at hdec
        have hle_sum : ∫ w, ‖torusPartialDeriv (Pi.single i (n + 1)) f w‖ ≤ S_L1 :=
          Finset.single_le_sum
            (f := fun j : Fin n ↦ ∫ w, ‖torusPartialDeriv (Pi.single j (n + 1)) f w‖)
            (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have hprod_le : (2 * Real.pi) ^ (n + 1) * ‖ξ‖ ^ (n + 1) *
            ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ S_L1 := by
          rw [← mul_pow]
          exact hdec.trans hle_sum
        rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
        have hdiv : ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤
            S_L1 / ((2 * Real.pi) ^ (n + 1) * ‖ξ‖ ^ (n + 1)) := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hprod_le
        calc ‖UnitAddTorus.mFourierCoeff f ξ‖
            ≤ S_L1 / ((2 * Real.pi) ^ (n + 1) * ‖ξ‖ ^ (n + 1)) := hdiv
          _ = (((2 * Real.pi) ^ (n + 1))⁻¹ * S_L1) * (‖ξ‖ ^ (n + 1))⁻¹ := by ring
      have hsub_le :
          (∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
            ‖(ξ : Fin n → ℤ)‖ ^ (-((n + 1 : ℕ) : ℝ))) ≤ S_rpow := by
        have hsp := (hsum_rpow.sum_add_tsum_subtype_compl ({0} : Finset (Fin n → ℤ))).symm
        rw [Finset.sum_singleton] at hsp
        have h0_nn : 0 ≤ ‖(0 : Fin n → ℤ)‖ ^ (-((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_nonneg (norm_nonneg _) _
        linarith
      calc ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
            ‖UnitAddTorus.mFourierCoeff f ξ‖
          ≤ ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
              (((2 * Real.pi) ^ (n + 1))⁻¹ * S_L1) *
                ‖(ξ : Fin n → ℤ)‖ ^ (-((n + 1 : ℕ) : ℝ)) :=
            Summable.tsum_le_tsum hpt (hsum_coeff.subtype _) ((hsum_rpow.subtype _).mul_left _)
        _ = (((2 * Real.pi) ^ (n + 1))⁻¹ * S_L1) *
              ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ ({0} : Finset (Fin n → ℤ))},
                ‖(ξ : Fin n → ℤ)‖ ^ (-((n + 1 : ℕ) : ℝ)) := tsum_mul_left
        _ ≤ (((2 * Real.pi) ^ (n + 1))⁻¹ * S_L1) * S_rpow :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (((2 * Real.pi) ^ (n + 1))⁻¹ * S_rpow) * S_L1 := by ring
        _ ≤ C * S_L1 := by
            have hle : ((2 * Real.pi) ^ (n + 1))⁻¹ * S_rpow ≤ C := by
              simp only [C, le_add_iff_nonneg_right, zero_le_one]
            exact mul_le_mul_of_nonneg_right hle hS_L1_nn
    exact add_le_add hzero htail

private lemma integral_norm_le_integral_rpow_inv {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {g : UnitAddTorus (Fin n) → ℂ} (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) :
    ∫ z : UnitAddTorus (Fin n), ‖g z‖ ≤
      (∫ z : UnitAddTorus (Fin n), ‖g z‖ ^ q) ^ q⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have hmem : MemLp g (ENNReal.ofReal q) volume := by
    simpa only [torusPartialDeriv_zero] using memLp_torusPartialDeriv (q := q) 0 hg
  have hle : eLpNorm g 1 volume ≤ eLpNorm g (ENNReal.ofReal q) volume :=
    eLpNorm_le_eLpNorm_of_exponent_le hp1
  have hreal : lpNorm g 1 volume ≤ lpNorm g (ENNReal.ofReal q) volume :=
    ENNReal.toReal_mono hmem.eLpNorm_ne_top hle
  have hm : AEStronglyMeasurable g volume :=
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg).aestronglyMeasurable
  rw [lpNorm_one_eq_integral_norm hm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq0.le] at hreal
  exact hreal

private lemma sum_rpow_le_card_rpow_mul_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ s, a i) ^ q ≤ (s.card : ℝ) ^ q * ∑ i ∈ s, a i ^ q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hq0.ne']
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s a hs
    have hsum_le : ∑ i ∈ s, a i ≤ (s.card : ℝ) * a m := by
      calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, a m := Finset.sum_le_sum hmax
        _ = (s.card : ℝ) * a m := by simp
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
    calc (∑ i ∈ s, a i) ^ q
        ≤ ((s.card : ℝ) * a m) ^ q := Real.rpow_le_rpow hsum_nn hsum_le hq0.le
      _ = (s.card : ℝ) ^ q * a m ^ q := Real.mul_rpow (Nat.cast_nonneg _) (ha m hm)
      _ ≤ (s.card : ℝ) ^ q * ∑ i ∈ s, a i ^ q :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (ha i hi) _) hm)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma exists_iSup_torusPartialDeriv_le_sum_rpow (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (μ : Fin n → ℕ) :
    ∃ (S : Finset (Fin n → ℕ)) (K : ℝ), 0 < K ∧
      ∀ f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n),
        (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖) ≤
          K * ∑ μ' ∈ S, (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹ := by
  classical
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_le_integral_torusPartialDeriv n
  let step : Fin n → (Fin n → ℕ) := fun i ↦ μ + Pi.single i (n + 1)
  have hstep_inj : Function.Injective step := fun i j hij ↦ by
    have hsub : Pi.single i (n + 1) = (Pi.single j (n + 1) : Fin n → ℕ) :=
      add_left_cancel hij
    by_contra hne
    have hval := congrFun hsub i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  have hμ_notmem : μ ∉ Finset.univ.image step := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hval := congrFun hi i
    simp [step, Pi.single_eq_same] at hval
  let S : Finset (Fin n → ℕ) := insert μ (Finset.univ.image step)
  let K : ℝ := max 1 C₀
  refine ⟨S, K, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀), fun f hf ↦ ?_⟩
  have hμf := torusPartialDeriv_mem_smoothFunctions hf μ
  refine ciSup_le fun z ↦ ?_
  have hpt := hC₀ (torusPartialDeriv μ f) hμf z
  have hrewrite :
      ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (Pi.single i (n + 1)) (torusPartialDeriv μ f) w‖ =
        ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (step i) f w‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [torusPartialDeriv_torusPartialDeriv hf (Pi.single i (n + 1)) μ, add_comm]
  rw [hrewrite] at hpt
  have hsum_S :
      (∫ w, ‖torusPartialDeriv μ f w‖) + ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (step i) f w‖ =
        ∑ μ' ∈ S, ∫ w, ‖torusPartialDeriv μ' f w‖ := by
    simp only [S]
    rw [Finset.sum_insert hμ_notmem, Finset.sum_image (fun i _ j _ h ↦ hstep_inj h)]
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (step i) f w‖ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hint0_nn : 0 ≤ ∫ w, ‖torusPartialDeriv μ f w‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hK_le :
      (∫ w, ‖torusPartialDeriv μ f w‖) +
          C₀ * ∑ i : Fin n, ∫ w, ‖torusPartialDeriv (step i) f w‖ ≤
        K * ∑ μ' ∈ S, ∫ w, ‖torusPartialDeriv μ' f w‖ := by
    rw [← hsum_S, mul_add]
    exact add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 C₀) hint0_nn)
      (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) hsum_nn)
  have hLq :
      ∑ μ' ∈ S, ∫ w, ‖torusPartialDeriv μ' f w‖ ≤
        ∑ μ' ∈ S, (∫ w, ‖torusPartialDeriv μ' f w‖ ^ q) ^ q⁻¹ :=
    Finset.sum_le_sum fun μ' _ ↦
      integral_norm_le_integral_rpow_inv hq (torusPartialDeriv_mem_smoothFunctions hf μ')
  exact hpt.trans <| hK_le.trans <|
    mul_le_mul_of_nonneg_left hLq (le_trans zero_le_one (le_max_left 1 C₀))

/-- **`q`-th power `L^∞`–`L^q` domination on the `n`-torus.**
For every `1 ≤ q` and multi-index `μ`, there exist a finite set `S` of multi-indices and
strictly positive constants `C μ'` such that `(sup_z ‖∂^μ f(z)‖)^q` is bounded by
`∑ μ' ∈ S, C μ' * ∫ z, ‖∂^{μ'} f(z)‖^q` for all smooth functions `f`. -/
theorem exists_rpow_iSup_torusPartialDeriv_le_sum_integral (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    (μ : Fin n → ℕ) :
    ∃ (S : Finset (Fin n → ℕ)) (C : (Fin n → ℕ) → ℝ),
      (∀ μ' ∈ S, 0 < C μ') ∧
      ∀ f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n),
        (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖) ^ q ≤
          ∑ μ' ∈ S, C μ' * ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨S, K, hK_pos, hK⟩ := exists_iSup_torusPartialDeriv_le_sum_rpow n hq μ
  let Cval : ℝ := K ^ q * (max (S.card : ℝ) 1) ^ q
  have hCval_pos : 0 < Cval := by
    have hmax_pos : (0 : ℝ) < max (S.card : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact mul_pos (Real.rpow_pos_of_pos hK_pos q) (Real.rpow_pos_of_pos hmax_pos q)
  refine ⟨S, fun _ ↦ Cval, fun _ _ ↦ hCval_pos, fun f hf ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖ :=
    le_ciSup_of_le (bddAbove_range_norm_torusPartialDeriv μ hf) 0 (norm_nonneg _)
  have ha_nn : ∀ μ' ∈ S,
      0 ≤ (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹ :=
    fun _ _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hsum_nn : 0 ≤ ∑ μ' ∈ S,
      (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹ :=
    Finset.sum_nonneg ha_nn
  have hpow1 : (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖) ^ q ≤
      K ^ q * (∑ μ' ∈ S,
        (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹) ^ q := by
    rw [← Real.mul_rpow hK_pos.le hsum_nn]
    exact Real.rpow_le_rpow hsup_nn (hK f hf) hq0.le
  have hpow2 :
      (∑ μ' ∈ S, (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹) ^ q ≤
        (max (S.card : ℝ) 1) ^ q *
          ∑ μ' ∈ S, ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q := by
    have h1 := sum_rpow_le_card_rpow_mul_sum_rpow S
      (fun μ' ↦ (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹) ha_nn hq
    have h2 : ∑ μ' ∈ S,
        ((∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹) ^ q =
          ∑ μ' ∈ S, ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q := by
      refine Finset.sum_congr rfl fun μ' _ ↦ ?_
      exact Real.rpow_inv_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq0.ne'
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) hq0.le
    · exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖) ^ q
      ≤ K ^ q * ((max (S.card : ℝ) 1) ^ q *
          ∑ μ' ∈ S, ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) :=
        hpow1.trans (mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hK_pos.le _))
    _ = Cval * ∑ μ' ∈ S, ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q := by
        simp only [Cval, mul_assoc]
    _ = ∑ μ' ∈ S, Cval * ∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q :=
        Finset.mul_sum ..

/-- **Seminorm equivalence on `TorusSchwartz n`:** for every `1 ≤ q`, the family of `L^q`
partial-derivative seminorms `torusLpSeminorm n hq` generates the canonical `C^∞` topology on
`TorusSchwartz n`. -/
theorem withSeminorms_torusLpSeminorm (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    WithSeminorms (torusLpSeminorm n hq) := by
  refine (withSeminorms_torusSupSeminorm n).congr ?_ ?_
  · intro μ
    refine ⟨{μ}, 1, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, one_smul, Finset.sup_singleton]
    exact torusLpSeminorm_le_torusSupSeminorm n hq μ f
  · refine Seminorm.IsBounded.of_real fun μ ↦ ?_
    obtain ⟨S, K, hK_pos, hK⟩ := exists_iSup_torusPartialDeriv_le_sum_rpow n hq μ
    refine ⟨S, K * (S.card : ℝ), fun f ↦ ?_⟩
    simp only [LinearMap.id_apply, torusSupSeminorm_apply]
    calc (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ f z‖)
        ≤ K * ∑ μ' ∈ S,
            (∫ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' f z‖ ^ q) ^ q⁻¹ := hK f f.smooth'
      _ = K * ∑ μ' ∈ S, torusLpSeminorm n hq μ' f := by
          congr 1
          refine Finset.sum_congr rfl fun μ' _ ↦ ?_
          exact (torusLpSeminorm_eq_integral_rpow n hq μ' f).symm
      _ ≤ K * ∑ _μ' ∈ S, (S.sup (torusLpSeminorm n hq)) f := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ' hμ' ↦ ?_) hK_pos.le
          exact Seminorm.le_def.1 (Finset.le_sup (f := torusLpSeminorm n hq) hμ') f
      _ = K * (S.card : ℝ) * (S.sup (torusLpSeminorm n hq)) f := by
          simp [mul_assoc]

/-! ### Non-vacuity and exact evaluations on Fourier monomials -/

/-- `TorusSchwartz n` is nontrivial for every dimension `n : ℕ`. -/
theorem nontrivial_torusSchwartz (n : ℕ) : Nontrivial (TorusSchwartz n) := by
  refine ⟨⟨mFourierElem (0 : Fin n → ℤ), 0, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun h (0 : UnitAddTorus (Fin n))
  simp [coe_mFourierElem, UnitAddTorus.mFourier_zero] at h0

private lemma norm_torusPartialDeriv_mFourier (n : ℕ) (μ : Fin n → ℕ) (ξ : Fin n → ℤ)
    (z : UnitAddTorus (Fin n)) :
    ‖torusPartialDeriv μ (UnitAddTorus.mFourier ξ) z‖ =
      ∏ i : Fin n, (2 * Real.pi * |(ξ i : ℝ)|) ^ μ i := by
  rw [torusPartialDeriv_mFourier, Pi.smul_apply, norm_smul, UnitAddTorus.norm_mFourier_apply,
    mul_one, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]

/-- Exact evaluation of `torusSupSeminorm` on a Fourier monomial `mFourierElem ξ`. -/
theorem torusSupSeminorm_mFourierElem (n : ℕ) (μ : Fin n → ℕ) (ξ : Fin n → ℤ) :
    torusSupSeminorm n μ (mFourierElem ξ) =
      ∏ i : Fin n, (2 * Real.pi * |(ξ i : ℝ)|) ^ μ i := by
  rw [torusSupSeminorm_apply]
  simp_rw [coe_mFourierElem, norm_torusPartialDeriv_mFourier]
  exact ciSup_const

/-- Exact evaluation of `torusLpSeminorm` on a Fourier monomial `mFourierElem ξ`. -/
theorem torusLpSeminorm_mFourierElem (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (μ : Fin n → ℕ)
    (ξ : Fin n → ℤ) :
    torusLpSeminorm n hq μ (mFourierElem ξ) =
      ∏ i : Fin n, (2 * Real.pi * |(ξ i : ℝ)|) ^ μ i := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hc_nn : 0 ≤ ∏ i : Fin n, (2 * Real.pi * |(ξ i : ℝ)|) ^ μ i :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [torusLpSeminorm_eq_integral_rpow]
  simp_rw [coe_mFourierElem, norm_torusPartialDeriv_mFourier]
  simp only [integral_const, probReal_univ, one_smul]
  exact Real.rpow_rpow_inv hc_nn hq0.ne'

end SchwartzBruhat
