/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Smooth Periodic Functions, Bilateral Rapid Decay, Periodization, and Euler Derivatives

This module establishes the Fréchet-space theory of smooth $L$-periodic complex-valued functions
$C^\infty(\mathrm{AddCircle}\;L, \mathbb{C})$ (`SmoothPeriodic L`), its topological linear
isomorphism with the bilateral rapidly decreasing Köthe sequence space $s(\mathbb{Z}) =
\lambda_1(A, \mathbb{Z})$, smooth $L$-periodic partitions of unity on $\mathbb{R}$, the
one-dimensional exponentially decaying Schwartz space $S_E(\mathbb{R})$ (`ExpSchwartzReal`) with
surjective continuous linear periodization and Fourier integral identity, and the Euler derivative
$t\partial_t$ acting on multiplicative characters on $\mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$.

## Main declarations

- `rapidDecayIntMatrix`, `isKotheMatrix_rapidDecayIntMatrix`,
  `instValidParamsRapidDecayIntMatrixOne`, `summable_inv_one_add_int_sq`: the bilateral rapidly
  decreasing Köthe matrix $(1 + |m|)^k$ on $\mathbb{Z}$ and inverse-square summability.
- `SmoothPeriodic`, `SmoothPeriodic.toContinuousMap`, `derivSeminorm`,
  `withSeminorms_derivSeminorm`, `fourierElem`, `iteratedDeriv_fourierElem`,
  `derivSeminorm_fourierElem`, `norm_fourierCoeff_mul_pow_le`: $C^\infty(\mathrm{AddCircle}\;L,
  \mathbb{C})$ equipped with its supremum-of-derivatives Fréchet topology and rapid decay of
  Fourier coefficients.
- `smoothPeriodicFourierCLE`, `SmoothPeriodic.instT2Space`, `SmoothPeriodic.instCompleteSpace`,
  `SmoothPeriodic.instIsFrechetSpace`, `hasSum_fourierElem_smoothPeriodic`,
  `summable_norm_fourierCoeff_mul_seminorm`: the topological linear isomorphism
  `SmoothPeriodic L ≃L[ℂ] KotheSeqSpace ℂ rapidDecayIntMatrix 1`, Fréchet completeness, and
  unconditional and absolute Fourier Schauder basis expansion.
- `exists_smooth_compactSupport_periodSum_eq_one`: smooth compactly supported $L$-periodic
  partition of unity on $\mathbb{R}$.
- `ExpSchwartzReal`, `expSeminorm`, `withSeminorms_expSeminorm`,
  `ExpSchwartzReal.ofCompactSupport`, `periodizeReal`, `periodizeRealSection`,
  `periodizeReal_periodizeRealSection`, `periodizeReal_surjective`, `fourierCoeff_periodizeReal`:
  one-dimensional exponentially decaying Schwartz functions, continuous linear periodization with
  continuous linear section, and exact Fourier integral formula.
- `eulerDeriv`, `iteratedEulerDeriv`, `iteratedEulerDeriv_comp_log`, `eulerSupSeminorm`,
  `eulerSupSeminorm_def`, `posRealExpChar`, `iteratedEulerDeriv_posRealExpChar`,
  `eulerSupSeminorm_posRealExpChar`, `pow_mul_eulerSupSeminorm_zero_le_posRealExpChar`: Euler
  differential operator $t\partial_t$, logarithmic intertwining, and exact seminorm evaluation on
  multiplicative characters on $\mathbb{R}_{>0}$.
-/
open Filter Set Topology MeasureTheory
open scoped BigOperators ContDiff NNReal Real
@[expose] public section
namespace LocallyConvex.PeriodicSchauder
/-! ### Rapidly decreasing bilateral Köthe matrix on `ℤ` -/
section RapidDecayMatrix

/-- The bilateral rapidly decreasing Köthe weight matrix `m k ↦ (1 + |m|) ^ k` on `ℤ`. -/
def rapidDecayIntMatrix (m : ℤ) (k : ℕ) : ℝ :=
  (1 + (m.natAbs : ℝ)) ^ k

@[simp, grind =]
theorem rapidDecayIntMatrix_apply (m : ℤ) (k : ℕ) :
    rapidDecayIntMatrix m k = (1 + (m.natAbs : ℝ)) ^ k := rfl

/-- `rapidDecayIntMatrix` satisfies the Köthe matrix axioms on `ℤ`. -/
theorem isKotheMatrix_rapidDecayIntMatrix :
    KotheSeqSpace.IsKotheMatrix rapidDecayIntMatrix :=
  ⟨fun _ k ↦ pow_nonneg (by positivity) k,
    fun m _ _ hkl ↦ pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]) hkl,
    fun _ ↦ ⟨0, by simp [rapidDecayIntMatrix]⟩⟩

/-- Canonical `ValidParams` instance for `rapidDecayIntMatrix` at exponent `p = 1`. -/
instance instValidParamsRapidDecayIntMatrixOne :
    KotheSeqSpace.ValidParams rapidDecayIntMatrix 1 :=
  ⟨isKotheMatrix_rapidDecayIntMatrix, Or.inr le_rfl⟩

/-- The bilateral inverse-square weight `m ↦ ((1 + |m|) ^ 2)⁻¹` is summable over `ℤ`. -/
theorem summable_inv_one_add_int_sq :
    Summable (fun m : ℤ ↦ ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
        one_div]; ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- Elementary power bound `(1 + a) ^ r ≤ 2 ^ r * (1 + a ^ r)` for `0 ≤ a`. -/
private lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (r : ℕ) :
    (1 + a) ^ r ≤ (2 : ℝ) ^ r * (1 + a ^ r) := by
  by_cases h : a ≤ 1
  · calc (1 + a) ^ r ≤ (1 + 1) ^ r := by gcongr
      _ = (2 : ℝ) ^ r * 1 := by ring
      _ ≤ (2 : ℝ) ^ r * (1 + a ^ r) := by gcongr; linarith [pow_nonneg ha r]
  · push Not at h
    calc (1 + a) ^ r ≤ (a + a) ^ r := by gcongr
      _ = (2 : ℝ) ^ r * a ^ r := by rw [← two_mul, mul_pow]
      _ ≤ (2 : ℝ) ^ r * (1 + a ^ r) := by gcongr; linarith

/-- Explicit `ℓ¹`-sum formula for `KotheSeqSpace.seminorm ℂ rapidDecayIntMatrix 1`. -/
private lemma kotheSeminorm_eq_tsum (k : ℕ) (c : KotheSeqSpace ℂ rapidDecayIntMatrix 1) :
    KotheSeqSpace.seminorm ℂ rapidDecayIntMatrix 1 k c =
      ∑' m : ℤ, ‖c m‖ * rapidDecayIntMatrix m k := by
  rw [KotheSeqSpace.seminorm_eq_tsum le_rfl]; simp

/-- Summability of `m ↦ ‖c m‖ * (1 + |m|) ^ k` for `c : KotheSeqSpace ℂ rapidDecayIntMatrix 1`. -/
private lemma kotheSeq_summable (c : KotheSeqSpace ℂ rapidDecayIntMatrix 1) (k : ℕ) :
    Summable (fun m : ℤ ↦ ‖c m‖ * rapidDecayIntMatrix m k) := by
  simpa using (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem k

/-- Equality `(m.natAbs : ℝ) = |(m : ℝ)|` for `m : ℤ`. -/
private lemma natAbs_cast_eq_abs_cast (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

end RapidDecayMatrix

/-! ### Smooth periodic functions `SmoothPeriodic L` -/

section SmoothPeriodicSpace

/-- Smooth `L`-periodic complex-valued functions $C^\infty(\mathrm{AddCircle}\;L, \mathbb{C})$,
represented as functions on `AddCircle L` whose lift to `ℝ` is infinitely differentiable. -/
@[ext]
structure SmoothPeriodic (L : ℝ) where
  /-- The underlying function on `AddCircle L`. -/
  toFun : AddCircle L → ℂ
  /-- Smoothness (`C^∞`) of the periodic lift `u ↦ toFun (u : AddCircle L)` on `ℝ`. -/
  smooth_lift : ContDiff ℝ ∞ (fun u : ℝ ↦ toFun (u : AddCircle L))

namespace SmoothPeriodic

/-- Coercion of a `SmoothPeriodic L` function to `AddCircle L → ℂ`. -/
instance instCoeFun {L : ℝ} : CoeFun (SmoothPeriodic L) (fun _ ↦ AddCircle L → ℂ) :=
  ⟨SmoothPeriodic.toFun⟩

@[simp] theorem coe_mk {L : ℝ} (f : AddCircle L → ℂ)
    (hf : ContDiff ℝ ∞ (fun u : ℝ ↦ f (u : AddCircle L))) : ⇑(SmoothPeriodic.mk f hf) = f := rfl

/-- Pointwise extensionality for `SmoothPeriodic L`. -/
theorem ext_of_forall {L : ℝ} {f g : SmoothPeriodic L} (h : ∀ x : AddCircle L, f x = g x) :
    f = g := SmoothPeriodic.ext (funext h)

/-- Zero element of `SmoothPeriodic L`. -/
instance instZero {L : ℝ} : Zero (SmoothPeriodic L) := ⟨⟨0, contDiff_const⟩⟩

/-- Pointwise addition on `SmoothPeriodic L`. -/
instance instAdd {L : ℝ} : Add (SmoothPeriodic L) :=
  ⟨fun f g ↦ ⟨f + g, f.smooth_lift.add g.smooth_lift⟩⟩

/-- Pointwise negation on `SmoothPeriodic L`. -/
instance instNeg {L : ℝ} : Neg (SmoothPeriodic L) := ⟨fun f ↦ ⟨-f, f.smooth_lift.neg⟩⟩

/-- Pointwise subtraction on `SmoothPeriodic L`. -/
instance instSub {L : ℝ} : Sub (SmoothPeriodic L) :=
  ⟨fun f g ↦ ⟨f - g, f.smooth_lift.sub g.smooth_lift⟩⟩

/-- Complex scalar multiplication on `SmoothPeriodic L`. -/
instance instSMulComplex {L : ℝ} : SMul ℂ (SmoothPeriodic L) :=
  ⟨fun c f ↦ ⟨c • f.toFun, f.smooth_lift.const_smul c⟩⟩

/-- Real scalar multiplication on `SmoothPeriodic L`. -/
noncomputable instance instSMulReal {L : ℝ} : SMul ℝ (SmoothPeriodic L) :=
  ⟨fun c f ↦ ⟨c • f.toFun, f.smooth_lift.const_smul c⟩⟩

@[simp] theorem coe_zero {L : ℝ} (x : AddCircle L) : (0 : SmoothPeriodic L) x = 0 := rfl

@[simp] theorem coe_add {L : ℝ} (f g : SmoothPeriodic L) (x : AddCircle L) :
    (f + g) x = f x + g x := rfl

@[simp] theorem coe_neg {L : ℝ} (f : SmoothPeriodic L) (x : AddCircle L) : (-f) x = -f x := rfl

@[simp] theorem coe_sub {L : ℝ} (f g : SmoothPeriodic L) (x : AddCircle L) :
    (f - g) x = f x - g x := rfl

@[simp] theorem coe_smul_complex {L : ℝ} (c : ℂ) (f : SmoothPeriodic L) (x : AddCircle L) :
    (c • f) x = c * f x := rfl

@[simp] theorem coe_smul_real {L : ℝ} (c : ℝ) (f : SmoothPeriodic L) (x : AddCircle L) :
    (c • f) x = (c : ℂ) * f x := Complex.real_smul

/-- Additive commutative group structure on `SmoothPeriodic L`. -/
instance instAddCommGroup {L : ℝ} : AddCommGroup (SmoothPeriodic L) where
  add_assoc _ _ _ := SmoothPeriodic.ext (add_assoc _ _ _)
  zero_add _ := SmoothPeriodic.ext (zero_add _)
  add_zero _ := SmoothPeriodic.ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := SmoothPeriodic.ext (neg_add_cancel _)
  add_comm _ _ := SmoothPeriodic.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SmoothPeriodic.ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `SmoothPeriodic L`. -/
instance instModuleComplex {L : ℝ} : Module ℂ (SmoothPeriodic L) where
  one_smul _ := ext_of_forall fun _ ↦ one_mul _
  mul_smul _ _ _ := ext_of_forall fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext_of_forall fun _ ↦ mul_zero _
  smul_add _ _ _ := ext_of_forall fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext_of_forall fun _ ↦ add_mul _ _ _
  zero_smul _ := ext_of_forall fun _ ↦ zero_mul _

/-- Real vector space structure on `SmoothPeriodic L`. -/
noncomputable instance instModuleReal {L : ℝ} : Module ℝ (SmoothPeriodic L) where
  one_smul _ := ext_of_forall fun _ ↦ by simp
  mul_smul _ _ _ := ext_of_forall fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext_of_forall fun _ ↦ by simp
  smul_add _ _ _ := ext_of_forall fun _ ↦ by simp
  add_smul _ _ _ := ext_of_forall fun _ ↦ by simp [add_mul]
  zero_smul _ := ext_of_forall fun _ ↦ by simp

/-- Compatibility of real and complex scalar multiplication on `SmoothPeriodic L`. -/
instance instIsScalarTower {L : ℝ} : IsScalarTower ℝ ℂ (SmoothPeriodic L) where
  smul_assoc _ _ _ := ext_of_forall fun _ ↦ by simp [mul_assoc]

/-- Underlying continuous map `AddCircle L → ℂ` of a smooth periodic function. -/
def toContinuousMap {L : ℝ} (f : SmoothPeriodic L) : C(AddCircle L, ℂ) :=
  ⟨f.toFun, continuous_coinduced_dom.mpr f.smooth_lift.continuous⟩

@[simp] theorem toContinuousMap_apply {L : ℝ} (f : SmoothPeriodic L) (x : AddCircle L) :
    f.toContinuousMap x = f x := rfl

/-- The lift `u ↦ f (u : AddCircle L)` is `L`-periodic. -/
theorem periodic_lift {L : ℝ} (f : SmoothPeriodic L) :
    Function.Periodic (fun u : ℝ ↦ f (u : AddCircle L)) L := fun _ ↦ by simp

/-- Any `k`-th iterated derivative of the lift of `f : SmoothPeriodic L` has bounded norm on `ℝ`. -/
theorem bddAbove_norm_iteratedDeriv {L : ℝ} [hL : Fact (0 < L)] (f : SmoothPeriodic L) (k : ℕ) :
    BddAbove (Set.range fun u : ℝ ↦ ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖) := by
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖) :=
    (f.smooth_lift.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := L) |>.bddAbove_image hcont.continuousOn
  refine ⟨M, ?_⟩; rintro _ ⟨u, rfl⟩
  obtain ⟨t, ht, htu⟩ := (f.periodic_lift.iteratedDeriv k).exists_mem_Ico₀ hL.out u
  dsimp only; rw [htu]; exact hM ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩

end SmoothPeriodic

/-- The `k`-th supremum-of-derivatives seminorm on `SmoothPeriodic L`:
`f ↦ ⨆ u : ℝ, ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖`. -/
noncomputable def derivSeminorm (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    Seminorm ℂ (SmoothPeriodic L) where
  toFun f := ⨆ u : ℝ, ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖
  map_zero' := by simp
  add_le' f g := ciSup_le fun u ↦ by
    have hadd : iteratedDeriv k (fun t : ℝ ↦ (f + g) (t : AddCircle L)) u =
        iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u +
          iteratedDeriv k (fun t : ℝ ↦ g (t : AddCircle L)) u :=
      iteratedDeriv_add
        ((f.smooth_lift.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        ((g.smooth_lift.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add
      (le_ciSup (f.bddAbove_norm_iteratedDeriv k) u)
      (le_ciSup (g.bddAbove_norm_iteratedDeriv k) u))
  neg' f := congr_arg sSup (Set.ext fun y ↦ by
    simp only [Set.mem_range]
    refine exists_congr fun u ↦ ?_
    have hneg : iteratedDeriv k (fun t : ℝ ↦ (-f) (t : AddCircle L)) u =
        -iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u := iteratedDeriv_neg _ _ _
    rw [hneg, norm_neg])
  smul' c f := by
    have hsmul : ∀ u : ℝ,
        ‖iteratedDeriv k (fun t : ℝ ↦ (c • f) (t : AddCircle L)) u‖ =
          ‖c‖ * ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖ := fun u ↦ by
      have h : (fun t : ℝ ↦ (c • f) (t : AddCircle L)) =
          c • (fun t : ℝ ↦ f (t : AddCircle L)) := rfl
      rw [h, iteratedDeriv_const_smul_field, norm_smul]
    simp_rw [hsmul, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Evaluation of `derivSeminorm L k` on `f : SmoothPeriodic L`. -/
theorem derivSeminorm_apply {L : ℝ} [Fact (0 < L)] (k : ℕ) (f : SmoothPeriodic L) :
    derivSeminorm L k f =
      ⨆ u : ℝ, ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖ := rfl

/-- Pointwise derivative norm bound by `derivSeminorm L k f`. -/
theorem norm_iteratedDeriv_le_derivSeminorm {L : ℝ} [Fact (0 < L)] (f : SmoothPeriodic L)
    (k : ℕ) (u : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ f (t : AddCircle L)) u‖ ≤ derivSeminorm L k f :=
  le_ciSup (f.bddAbove_norm_iteratedDeriv k) u

namespace SmoothPeriodic

/-- Uniform structure on `SmoothPeriodic L` induced by `derivSeminorm L`. -/
noncomputable instance instUniformSpace (L : ℝ) [Fact (0 < L)] :
    UniformSpace (SmoothPeriodic L) :=
  (SeminormFamily.moduleFilterBasis (derivSeminorm L)).toAddGroupFilterBasis.uniformSpace

/-- `SmoothPeriodic L` is a uniform additive group. -/
instance instIsUniformAddGroup (L : ℝ) [Fact (0 < L)] :
    IsUniformAddGroup (SmoothPeriodic L) :=
  (SeminormFamily.moduleFilterBasis (derivSeminorm L)).toAddGroupFilterBasis.isUniformAddGroup

end SmoothPeriodic

/-- The topology on `SmoothPeriodic L` is generated by the seminorm family `derivSeminorm L`. -/
theorem withSeminorms_derivSeminorm (L : ℝ) [Fact (0 < L)] :
    WithSeminorms (derivSeminorm L) := ⟨rfl⟩

namespace SmoothPeriodic

/-- Complex scalar multiplication is continuous on `SmoothPeriodic L`. -/
instance instContinuousSMulComplex (L : ℝ) [Fact (0 < L)] :
    ContinuousSMul ℂ (SmoothPeriodic L) :=
  (withSeminorms_derivSeminorm L).continuousSMul

/-- Real scalar multiplication is continuous on `SmoothPeriodic L`. -/
instance instContinuousSMulReal (L : ℝ) [Fact (0 < L)] :
    ContinuousSMul ℝ (SmoothPeriodic L) :=
  IsScalarTower.continuousSMul ℂ

/-- `SmoothPeriodic L` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace (L : ℝ) [Fact (0 < L)] :
    LocallyConvexSpace ℝ (SmoothPeriodic L) :=
  (withSeminorms_derivSeminorm L).toLocallyConvexSpace

end SmoothPeriodic

/-! ### Fourier monomials and rapid decay of Fourier coefficients -/

/-- The `k`-th iterated derivative of `u ↦ Complex.exp (c * u)` equals `c ^ k * exp (c * u)`. -/
private lemma iteratedDeriv_exp_const_mul (c : ℂ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) u =
      c ^ k * Complex.exp (c * (u : ℂ)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
      fun t : ℝ ↦ c ^ k * Complex.exp (c * (t : ℂ)) from funext ih]
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    rw [(hd1.cexp.const_mul (c ^ k)).deriv, pow_succ]
    ring

/-- The complex exponential `t ↦ Complex.exp (c * t)` is `C^∞` on `ℝ`. -/
private lemma contDiff_exp_const_mul (c : ℂ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The `m`-th Fourier character `fourier m` as an element of `SmoothPeriodic L`. -/
noncomputable def fourierElem (L : ℝ) (m : ℤ) : SmoothPeriodic L where
  toFun := fourier m
  smooth_lift := by
    have hEq : (fun u : ℝ ↦ (fourier m (u : AddCircle L) : ℂ)) =
        fun u : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * m / L) * (u : ℂ)) :=
      funext fun u ↦ by rw [fourier_coe_apply]; congr 1; ring
    rw [hEq]
    exact contDiff_exp_const_mul _

@[simp]
theorem fourierElem_apply (L : ℝ) (m : ℤ) (x : AddCircle L) :
    fourierElem L m x = fourier m x := rfl

/-- Exact iterated derivative of the `m`-th Fourier character `fourierElem L m`. -/
theorem iteratedDeriv_fourierElem (L : ℝ) (m : ℤ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ fourierElem L m (t : AddCircle L)) u =
      (2 * Real.pi * Complex.I * m / L) ^ k * fourier m (u : AddCircle L) := by
  have hEq : (fun t : ℝ ↦ fourierElem L m (t : AddCircle L)) =
      fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * m / L) * (t : ℂ)) :=
    funext fun t ↦ by rw [fourierElem_apply, fourier_coe_apply]; congr 1; ring
  rw [hEq, iteratedDeriv_exp_const_mul, fourier_coe_apply]
  congr 2; ring

/-- Norm of the frequency factor `2 * π * I * m / L`. -/
private lemma norm_two_pi_I_mul_div {L : ℝ} (hL : 0 < L) (m : ℤ) :
    ‖(2 * Real.pi * Complex.I * m / L : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| / L := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hL.le]

/-- Exact formula for `derivSeminorm L k` on the `m`-th Fourier character `fourierElem L m`. -/
theorem derivSeminorm_fourierElem (L : ℝ) [hL : Fact (0 < L)] (k : ℕ) (m : ℤ) :
    derivSeminorm L k (fourierElem L m) = (2 * Real.pi * |(m : ℝ)| / L) ^ k := by
  rw [derivSeminorm_apply]
  have hnorm : ∀ u : ℝ, ‖iteratedDeriv k (fun t : ℝ ↦ fourierElem L m (t : AddCircle L)) u‖ =
      (2 * Real.pi * |(m : ℝ)| / L) ^ k := fun u ↦ by
    rw [iteratedDeriv_fourierElem, norm_mul, norm_pow, norm_two_pi_I_mul_div hL.out m,
      fourier_apply, Circle.norm_coe, mul_one]
  simp_rw [hnorm]
  exact ciSup_const

/-- Rapid decay bound for Fourier coefficients of `f : SmoothPeriodic L`:
`(2 * π * |m| / L) ^ k * ‖fourierCoeff f m‖ ≤ derivSeminorm L k f`. -/
theorem norm_fourierCoeff_mul_pow_le {L : ℝ} [hL : Fact (0 < L)] (f : SmoothPeriodic L)
    (k : ℕ) (m : ℤ) :
    (2 * Real.pi * |(m : ℝ)| / L) ^ k * ‖fourierCoeff (f : AddCircle L → ℂ) m‖ ≤
      derivSeminorm L k f := by
  have h1 := TauCeti.fourierCoeffOn_iteratedDeriv (T := L) (f := fun t : ℝ ↦ f (t : AddCircle L))
    (f.smooth_lift.of_le (WithTop.coe_le_coe.mpr le_top)) f.periodic_lift 0 m (j := k) le_rfl
  rw [← TauCeti.fourierCoeff_eq_fourierCoeffOn 0 (f : AddCircle L → ℂ) m] at h1
  have h2 := TauCeti.norm_fourierCoeffOn_le (lt_add_of_pos_right 0 hL.out)
    (fun u _ ↦ norm_iteratedDeriv_le_derivSeminorm f k u) m
  rwa [h1, norm_mul, norm_pow, norm_two_pi_I_mul_div hL.out m] at h2

/-! ### Köthe sequence isomorphism, Fréchet structure, and Fourier Schauder basis -/

/-- Weighted Fourier coefficient estimate for `f : SmoothPeriodic L`. -/
private lemma norm_fourierCoeff_mul_rapidDecay_le {L : ℝ} [hL : Fact (0 < L)]
    (f : SmoothPeriodic L) (k : ℕ) (m : ℤ) :
    ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * rapidDecayIntMatrix m k ≤
      ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ *
        ((2 : ℝ) ^ (k + 2) * (1 + (L / (2 * Real.pi)) ^ (k + 2)) *
          (({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f)) := by
  have hLpos : 0 < L := hL.out
  have hpos : (0 : ℝ) < 1 + (m.natAbs : ℝ) := by positivity
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h0 : ‖fourierCoeff (f : AddCircle L → ℂ) m‖ ≤ derivSeminorm L 0 f := by
    simpa using norm_fourierCoeff_mul_pow_le f 0 m
  have hr : ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * |(m : ℝ)| ^ (k + 2) ≤
      (L / (2 * Real.pi)) ^ (k + 2) * derivSeminorm L (k + 2) f := by
    have hmul : (L / (2 * Real.pi)) ^ (k + 2) *
        ((2 * Real.pi * |(m : ℝ)| / L) ^ (k + 2) * ‖fourierCoeff (f : AddCircle L → ℂ) m‖) =
        ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * |(m : ℝ)| ^ (k + 2) := by
      rw [← mul_assoc, ← mul_pow]
      have hc : L / (2 * Real.pi) * (2 * Real.pi * |(m : ℝ)| / L) = |(m : ℝ)| := by
        field_simp [hLpos.ne', h2pi.ne']
      rw [hc, mul_comm]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_mul_pow_le f (k + 2) m) (by positivity)
  have hsup0 : derivSeminorm L 0 f ≤ ({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f :=
    Seminorm.le_finset_sup_apply (by simp)
  have hsup2 : derivSeminorm L (k + 2) f ≤ ({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f :=
    Seminorm.le_finset_sup_apply (by simp)
  have hpow : (1 + (m.natAbs : ℝ)) ^ k =
      ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ * (1 + (m.natAbs : ℝ)) ^ (k + 2) := by
    rw [pow_add, mul_comm ((1 + (m.natAbs : ℝ)) ^ k),
      inv_mul_cancel_left₀ (pow_ne_zero 2 hpos.ne')]
  have hsum_le : ‖fourierCoeff (f : AddCircle L → ℂ) m‖ +
      ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * |(m : ℝ)| ^ (k + 2) ≤
      ({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f +
        (L / (2 * Real.pi)) ^ (k + 2) * (({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f) :=
    add_le_add (h0.trans hsup0) (hr.trans (mul_le_mul_of_nonneg_left hsup2 (by positivity)))
  rw [rapidDecayIntMatrix_apply, hpow]
  calc ‖fourierCoeff (f : AddCircle L → ℂ) m‖ *
        (((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ * (1 + (m.natAbs : ℝ)) ^ (k + 2))
      = ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ *
          (‖fourierCoeff (f : AddCircle L → ℂ) m‖ * (1 + (m.natAbs : ℝ)) ^ (k + 2)) := by ring
    _ ≤ ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ *
          (‖fourierCoeff (f : AddCircle L → ℂ) m‖ *
            ((2 : ℝ) ^ (k + 2) * (1 + |(m : ℝ)| ^ (k + 2)))) := by
        gcongr; rw [← natAbs_cast_eq_abs_cast]; exact one_add_pow_le (Nat.cast_nonneg _) (k + 2)
    _ = ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ *
          ((2 : ℝ) ^ (k + 2) *
            (‖fourierCoeff (f : AddCircle L → ℂ) m‖ +
              ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * |(m : ℝ)| ^ (k + 2))) := by ring
    _ ≤ ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ *
          ((2 : ℝ) ^ (k + 2) * (({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f +
            (L / (2 * Real.pi)) ^ (k + 2) *
              (({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          (by positivity)
    _ = ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ *
          ((2 : ℝ) ^ (k + 2) * (1 + (L / (2 * Real.pi)) ^ (k + 2)) *
            (({0, k + 2} : Finset ℕ).sup (derivSeminorm L) f)) := by ring

/-- Termwise derivative bound for Fourier synthesis of `c` in `s(ℤ)`. -/
private lemma norm_iteratedFDeriv_fourier_term_le {L : ℝ} (hL : 0 < L)
    (c : KotheSeqSpace ℂ rapidDecayIntMatrix 1) (j : ℕ) (m : ℤ) (u : ℝ) :
    ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ c m * fourier m (t : AddCircle L)) u‖ ≤
      (2 * Real.pi / L) ^ j * (‖c m‖ * rapidDecayIntMatrix m j) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hEq : (fun t : ℝ ↦ c m * fourier m (t : AddCircle L)) =
      c m • (fun t : ℝ ↦ fourierElem L m (t : AddCircle L)) := rfl
  rw [hEq, iteratedDeriv_const_smul_field, iteratedDeriv_fourierElem, norm_smul, norm_mul,
    norm_pow, norm_two_pi_I_mul_div hL m, fourier_apply, Circle.norm_coe, mul_one]
  have habs : |(m : ℝ)| ≤ 1 + (m.natAbs : ℝ) := by linarith [natAbs_cast_eq_abs_cast m]
  calc ‖c m‖ * (2 * Real.pi * |(m : ℝ)| / L) ^ j
      = (2 * Real.pi / L) ^ j * (‖c m‖ * |(m : ℝ)| ^ j) := by
        rw [mul_div_right_comm, mul_pow]; ring
    _ ≤ (2 * Real.pi / L) ^ j * (‖c m‖ * rapidDecayIntMatrix m j) := by
        rw [rapidDecayIntMatrix_apply]; gcongr

end SmoothPeriodicSpace

end LocallyConvex.PeriodicSchauder

end

public section

namespace LocallyConvex.PeriodicSchauder

section SmoothPeriodicCLE

/-- Topological linear isomorphism `SmoothPeriodic L ≃L[ℂ] KotheSeqSpace ℂ rapidDecayIntMatrix 1`
given by sending a smooth periodic function to its bilateral sequence of Fourier coefficients. -/
noncomputable def smoothPeriodicFourierCLE (L : ℝ) [hL : Fact (0 < L)] :
    SmoothPeriodic L ≃L[ℂ] KotheSeqSpace ℂ rapidDecayIntMatrix 1 :=
  let toKothe : SmoothPeriodic L →ₗ[ℂ] KotheSeqSpace ℂ rapidDecayIntMatrix 1 :=
    { toFun := fun f ↦
        { toFun := fourierCoeff (f : AddCircle L → ℂ)
          mem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr fun k ↦ by
            simp only [Real.rpow_one]
            exact (summable_inv_one_add_int_sq.mul_right _).of_nonneg_of_le
              (fun m ↦ mul_nonneg (norm_nonneg _) (isKotheMatrix_rapidDecayIntMatrix.nonneg m k))
              (norm_fourierCoeff_mul_rapidDecay_le f k) }
      map_add' := fun f g ↦ KotheSeqSpace.ext_of_forall fun m ↦
        congrFun (fourierCoeff.add
          (f.toContinuousMap.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (g.toContinuousMap.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))) m
      map_smul' := fun c f ↦ KotheSeqSpace.ext_of_forall fun m ↦
        fourierCoeff.const_smul (⇑f) c m }
  let fromKothe : KotheSeqSpace ℂ rapidDecayIntMatrix 1 →ₗ[ℂ] SmoothPeriodic L :=
    { toFun := fun c ↦
        { toFun := fun x ↦ ∑' m : ℤ, c m * fourier m x
          smooth_lift := contDiff_tsum (N := (⊤ : ℕ∞))
            (v := fun k m ↦ (2 * Real.pi / L) ^ k * (‖c m‖ * rapidDecayIntMatrix m k))
            (fun m ↦ contDiff_const.mul (fourierElem L m).smooth_lift)
            (fun k _ ↦ (kotheSeq_summable c k).mul_left _)
            (fun k m u _ ↦ norm_iteratedFDeriv_fourier_term_le hL.out c k m u) }
      map_add' := fun c d ↦ SmoothPeriodic.ext_of_forall fun x ↦ by
        have hsum : ∀ a : KotheSeqSpace ℂ rapidDecayIntMatrix 1,
            Summable (fun m : ℤ ↦ a m * fourier m x) := fun a ↦
          .of_norm_bounded (by simpa using kotheSeq_summable a 0) fun m ↦ by
            rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
        change ∑' m : ℤ, (c m + d m) * fourier m x =
          (∑' m : ℤ, c m * fourier m x) + ∑' m : ℤ, d m * fourier m x
        simp_rw [add_mul]
        exact (hsum c).tsum_add (hsum d)
      map_smul' := fun a c ↦ SmoothPeriodic.ext_of_forall fun x ↦ by
        change ∑' m : ℤ, (a * c m) * fourier m x = a * ∑' m : ℤ, c m * fourier m x
        simp_rw [mul_assoc, tsum_mul_left] }
  have hleft : fromKothe.comp toKothe = LinearMap.id := by
    ext f x
    have hcoe : (⇑f.toContinuousMap : AddCircle L → ℂ) = ⇑f := rfl
    have hsum : Summable (fourierCoeff f.toContinuousMap) :=
      .of_norm (by rw [hcoe]; simpa [toKothe] using kotheSeq_summable (toKothe f) 0)
    have hpt := (has_pointwise_sum_fourier_series_of_summable hsum x).tsum_eq
    rw [hcoe] at hpt
    simpa [fromKothe, toKothe, smul_eq_mul] using hpt
  have hright : toKothe.comp fromKothe = LinearMap.id := by
    ext c n
    change fourierCoeff (fun x : AddCircle L ↦ ∑' m : ℤ, c m * fourier m x) n = c n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    have hnorm_sum : Summable (fun m : ℤ ↦ ‖c m‖) := by simpa using kotheSeq_summable c 0
    have hterm : ∀ t : ℝ,
        fourier (-n) (t : AddCircle L) • (∑' m : ℤ, c m * fourier m (t : AddCircle L)) =
          ∑' m : ℤ, fourier (-n) (t : AddCircle L) * (c m * fourier m (t : AddCircle L)) :=
      fun t ↦ by rw [smul_eq_mul, ← tsum_mul_left]
    simp_rw [hterm]
    let g : ℤ → C(ℝ, ℂ) := fun m ↦
      ⟨fun t ↦ fourier (-n) (t : AddCircle L) * (c m * fourier m (t : AddCircle L)),
        ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' L)).mul
          (continuous_const.mul ((fourier m).continuous.comp (AddCircle.continuous_mk' L)))⟩
    have hg_sum : Summable (fun m : ℤ ↦
        ‖(g m).restrict (⟨uIcc (0 : ℝ) L, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) :=
      hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ by
          change ‖fourier (-n) ((t : ℝ) : AddCircle L) *
            (c m * fourier m ((t : ℝ) : AddCircle L))‖ ≤ ‖c m‖
          rw [norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
            one_mul, mul_one]
    have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hg_sum
    have h1L : (1 / L : ℝ) • ∫ t in (0 : ℝ)..L, ∑' m : ℤ, g m t =
        ((1 / L : ℝ) : ℂ) * ∑' m : ℤ, ∫ t in (0 : ℝ)..L, g m t := by
      rw [← hswap, Complex.real_smul]
    change (1 / L : ℝ) • ∫ t in (0 : ℝ)..L, ∑' m : ℤ, g m t = c n
    rw [h1L, ← tsum_mul_left]
    have heval : ∀ m : ℤ, ((1 / L : ℝ) : ℂ) * ∫ t in (0 : ℝ)..L, g m t =
        (Pi.single m (c m) : ℤ → ℂ) n := fun m ↦ by
      have hcoeff : fourierCoeff (fun x : AddCircle L ↦ c m * fourier m x) n =
          (Pi.single m (c m) : ℤ → ℂ) n := by
        have h1 : fourierCoeff (fun x : AddCircle L ↦ c m * fourier m x) n =
            c m * fourierCoeff (fourier m) n := fourierCoeff.const_smul (fourier m) (c m) n
        rw [h1, fourierCoeff_fourier]; simp [Pi.single_apply]
      rw [← hcoeff, fourierCoeff_eq_intervalIntegral _ n 0, zero_add, Complex.real_smul]; rfl
    simp_rw [heval]
    rw [tsum_eq_single n (fun m hm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hm)])]
    simp
  { toLinearEquiv := LinearEquiv.ofLinearMap toKothe fromKothe hright hleft
    continuous_toFun :=
      (withSeminorms_derivSeminorm L).continuous_of_isBounded
        (KotheSeqSpace.withSeminorms ℂ rapidDecayIntMatrix 1) toKothe fun k ↦ by
        let C : ℝ := (∑' m : ℤ, ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹) *
          ((2 : ℝ) ^ (k + 2) * (1 + (L / (2 * Real.pi)) ^ (k + 2)))
        refine ⟨{0, k + 2}, C.toNNReal, fun f ↦ ?_⟩
        simp only [Seminorm.comp_apply, FunLike.coe_smul, NNReal.smul_def]
        rw [kotheSeminorm_eq_tsum]
        have hle := (kotheSeq_summable (toKothe f) k).tsum_le_tsum
          (norm_fourierCoeff_mul_rapidDecay_le f k) (summable_inv_one_add_int_sq.mul_right _)
        rw [tsum_mul_right, ← mul_assoc] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (apply_nonneg _ _))
    continuous_invFun :=
      (KotheSeqSpace.withSeminorms ℂ rapidDecayIntMatrix 1).continuous_of_isBounded
        (withSeminorms_derivSeminorm L) fromKothe fun k ↦
        ⟨{k}, ((2 * Real.pi / L) ^ k).toNNReal, fun c ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def]
          have hbound : derivSeminorm L k (fromKothe c) ≤
              (2 * Real.pi / L) ^ k * KotheSeqSpace.seminorm ℂ rapidDecayIntMatrix 1 k c := by
            rw [derivSeminorm_apply, kotheSeminorm_eq_tsum, ← tsum_mul_left]
            refine ciSup_le fun u ↦ ?_
            rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            have htsum := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (k := k)
              (f := fun m : ℤ ↦ fun t : ℝ ↦ c m * fourier m (t : AddCircle L))
              (v := fun j m ↦ (2 * Real.pi / L) ^ j * (‖c m‖ * rapidDecayIntMatrix m j))
              (fun m ↦ contDiff_const.mul (fourierElem L m).smooth_lift)
              (fun j _ ↦ (kotheSeq_summable c j).mul_left _)
              (fun j m t _ ↦ norm_iteratedFDeriv_fourier_term_le hL.out c j m t) le_top u
            change ‖iteratedFDeriv ℝ k
              (fun t : ℝ ↦ ∑' m : ℤ, c m * fourier m (t : AddCircle L)) u‖ ≤ _
            rw [htsum]
            have hsn : Summable (fun m : ℤ ↦
                ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ c m * fourier m (t : AddCircle L)) u‖) :=
              ((kotheSeq_summable c k).mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
                (fun m ↦ norm_iteratedFDeriv_fourier_term_le hL.out c k m u)
            exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum
              (fun m ↦ norm_iteratedFDeriv_fourier_term_le hL.out c k m u)
              ((kotheSeq_summable c k).mul_left _))
          exact hbound.trans
            (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (apply_nonneg _ _))⟩ }

@[simp]
theorem smoothPeriodicFourierCLE_apply {L : ℝ} [Fact (0 < L)] (f : SmoothPeriodic L) (m : ℤ) :
    smoothPeriodicFourierCLE L f m = fourierCoeff (f : AddCircle L → ℂ) m := by
  rfl

@[simp]
theorem smoothPeriodicFourierCLE_symm_apply {L : ℝ} [Fact (0 < L)]
    (c : KotheSeqSpace ℂ rapidDecayIntMatrix 1) (x : AddCircle L) :
    (smoothPeriodicFourierCLE L).symm c x = ∑' m : ℤ, c m * fourier m x := by
  rfl

/-- `smoothPeriodicFourierCLE L` sends the `m`-th Fourier character to
`KotheSeqSpace.single m 1`. -/
theorem smoothPeriodicFourierCLE_fourierElem {L : ℝ} [Fact (0 < L)] (m : ℤ) :
    smoothPeriodicFourierCLE L (fourierElem L m) = KotheSeqSpace.single m 1 := by
  refine KotheSeqSpace.ext_of_forall fun n ↦ ?_
  rw [smoothPeriodicFourierCLE_apply, KotheSeqSpace.single_apply]
  change fourierCoeff (fourier m) n = if n = m then 1 else 0
  rw [fourierCoeff_fourier, Pi.single_apply]

/-- The inverse of `smoothPeriodicFourierCLE L` sends `KotheSeqSpace.single m 1` to
`fourierElem L m`. -/
theorem smoothPeriodicFourierCLE_symm_single_one {L : ℝ} [Fact (0 < L)] (m : ℤ) :
    (smoothPeriodicFourierCLE L).symm (KotheSeqSpace.single m 1) = fourierElem L m := by
  rw [← smoothPeriodicFourierCLE_fourierElem (L := L) m, ContinuousLinearEquiv.symm_apply_apply]

namespace SmoothPeriodic

/-- `SmoothPeriodic L` is Hausdorff (`T2Space`). -/
instance instT2Space (L : ℝ) [Fact (0 < L)] : T2Space (SmoothPeriodic L) :=
  (smoothPeriodicFourierCLE L).toHomeomorph.isEmbedding.t2Space

/-- `SmoothPeriodic L` is complete (`CompleteSpace`). -/
instance instCompleteSpace (L : ℝ) [Fact (0 < L)] : CompleteSpace (SmoothPeriodic L) := by
  let e := smoothPeriodicFourierCLE L
  let u : SmoothPeriodic L ≃ᵤ KotheSeqSpace ℂ rapidDecayIntMatrix 1 :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun :=
        uniformContinuous_of_continuousAt_zero e.toAddEquiv.toAddMonoidHom
          e.continuous.continuousAt
      uniformContinuous_invFun :=
        uniformContinuous_of_continuousAt_zero e.symm.toAddEquiv.toAddMonoidHom
          e.symm.continuous.continuousAt }
  exact u.completeSpace_iff.mpr inferInstance

/-- `SmoothPeriodic L` is a complex Fréchet space. -/
instance instIsFrechetSpace (L : ℝ) [Fact (0 < L)] : IsFrechetSpace ℂ (SmoothPeriodic L) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms_derivSeminorm L)

end SmoothPeriodic

/-- **Unconditional Fourier Schauder basis**: every `f : SmoothPeriodic L` is the unconditional
sum of its Fourier series in the Fréchet topology of `SmoothPeriodic L`. -/
theorem hasSum_fourierElem_smoothPeriodic {L : ℝ} [Fact (0 < L)] (f : SmoothPeriodic L) :
    HasSum (fun m : ℤ ↦ fourierCoeff (f : AddCircle L → ℂ) m • fourierElem L m) f := by
  have h := (smoothPeriodicFourierCLE L).symm.toContinuousLinearMap.hasSum
    (KotheSeqSpace.hasSum_smul_single_one (smoothPeriodicFourierCLE L f))
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  refine h.congr_fun fun m ↦ ?_
  rw [map_smul, smoothPeriodicFourierCLE_apply, smoothPeriodicFourierCLE_symm_single_one]

/-- **Absolute Fourier Schauder basis**: for every continuous seminorm `q` on `SmoothPeriodic L`,
the series `∑' m : ℤ, ‖fourierCoeff f m‖ * q (fourierElem L m)` is summable. -/
theorem summable_norm_fourierCoeff_mul_seminorm {L : ℝ} [hL : Fact (0 < L)]
    (f : SmoothPeriodic L) {q : Seminorm ℂ (SmoothPeriodic L)} (hq : Continuous q) :
    Summable (fun m : ℤ ↦ ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * q (fourierElem L m)) := by
  have hLpos : 0 < L := hL.out
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (withSeminorms_derivSeminorm L) q hq
  let K : ℕ := s.sup id
  let M : ℝ := max 1 (2 * Real.pi / L)
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hbound : ∀ m : ℤ,
      ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * q (fourierElem L m) ≤
        ((C : ℝ) * M ^ K) * (‖smoothPeriodicFourierCLE L f m‖ * rapidDecayIntMatrix m K) :=
    fun m ↦ by
      have hsup : s.sup (derivSeminorm L) (fourierElem L m) ≤
          M ^ K * rapidDecayIntMatrix m K := by
        refine Seminorm.finset_sup_apply_le
          (mul_nonneg (pow_nonneg hM0 K) (isKotheMatrix_rapidDecayIntMatrix.nonneg m K))
          fun k hk ↦ ?_
        rw [derivSeminorm_fourierElem L k m, mul_div_right_comm, mul_pow]
        have hkK : k ≤ K := Finset.le_sup (f := id) hk
        have habs : |(m : ℝ)| ≤ 1 + (m.natAbs : ℝ) := by linarith [natAbs_cast_eq_abs_cast m]
        have h1 : (2 * Real.pi / L) ^ k ≤ M ^ K :=
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
            (pow_le_pow_right₀ (le_max_left _ _) hkK)
        have h2 : |(m : ℝ)| ^ k ≤ rapidDecayIntMatrix m K :=
          (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]) hkK)
        exact mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) k) (pow_nonneg hM0 K)
      have hqm : q (fourierElem L m) ≤ (C : ℝ) * (M ^ K * rapidDecayIntMatrix m K) := by
        have hqle := Seminorm.le_def.mp hC (fourierElem L m)
        simp only [FunLike.coe_smul, Pi.smul_apply, NNReal.smul_def, smul_eq_mul] at hqle
        exact hqle.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
      calc ‖fourierCoeff (f : AddCircle L → ℂ) m‖ * q (fourierElem L m)
          ≤ ‖fourierCoeff (f : AddCircle L → ℂ) m‖ *
              ((C : ℝ) * (M ^ K * rapidDecayIntMatrix m K)) :=
            mul_le_mul_of_nonneg_left hqm (norm_nonneg _)
        _ = ((C : ℝ) * M ^ K) *
              (‖smoothPeriodicFourierCLE L f m‖ * rapidDecayIntMatrix m K) := by
            rw [smoothPeriodicFourierCLE_apply]; ring
  exact ((kotheSeq_summable (smoothPeriodicFourierCLE L f) K).mul_left _).of_nonneg_of_le
    (fun m ↦ mul_nonneg (norm_nonneg _) (apply_nonneg q _)) hbound

end SmoothPeriodicCLE
end LocallyConvex.PeriodicSchauder
end
@[expose] public section
namespace LocallyConvex.PeriodicSchauder
/-! ### Smooth `L`-periodic partition of unity on `ℝ` -/
section PeriodicPartitionOfUnity
/-- Existence of a smooth, nonnegative, compactly supported `L`-periodic partition of unity on `ℝ`
whose period translates form a locally finite family summing identically to `1`. -/
theorem exists_smooth_compactSupport_periodSum_eq_one {L : ℝ} (hL : 0 < L) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ u, 0 ≤ η u) ∧
      (∀ u, ∑' k : ℤ, η (u + k * L) = 1) ∧
      (∀ K : Set ℝ, IsCompact K → {k : ℤ | ∃ u ∈ K, η (u + k * L) ≠ 0}.Finite) := by
  let b : ContDiffBump (0 : ℝ) := ⟨L / 2, L, by linarith, by linarith⟩
  have hb_fin : ∀ K : Set ℝ, IsCompact K → {k : ℤ | ∃ u ∈ K, b (u + k * L) ≠ 0}.Finite := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let M : ℤ := ⌈(|R| + L) / L⌉
    refine (Set.finite_Icc (-M) M).subset fun k ⟨u, huK, hbu⟩ ↦ ?_
    have hu_le : |u| ≤ |R| := by
      have hmem := hR huK
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      exact hmem.trans (le_abs_self R)
    have hball : |u + k * L| < L := by
      have hmem : u + k * L ∈ Function.support b := hbu
      rwa [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    have hkL : |(k : ℝ)| * L < |R| + L := by
      have htri : |(k : ℝ) * L| ≤ |u + k * L| + |u| := by
        have h := abs_sub_le (u + (k : ℝ) * L) 0 u
        simpa [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using h
      rw [abs_mul, abs_of_pos hL] at htri
      linarith
    have hk_le : |(k : ℝ)| ≤ (M : ℝ) := ((lt_div_iff₀ hL).mpr hkL).le.trans (Int.le_ceil _)
    rw [abs_le] at hk_le
    exact ⟨by exact_mod_cast hk_le.1, by exact_mod_cast hk_le.2⟩
  let S : ℝ → ℝ := fun u ↦ ∑' k : ℤ, b (u + k * L)
  have hS_smooth : ContDiff ℝ ∞ S := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hF := hb_fin (Set.Icc (x - 1) (x + 1)) isCompact_Icc
    have hEq : S =ᶠ[𝓝 x] fun u ↦ ∑ k ∈ hF.toFinset, b (u + k * L) := by
      filter_upwards [Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with u hu
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      exact hk (hF.mem_toFinset.mpr ⟨u, ⟨hu.1.le, hu.2.le⟩, hne⟩)
    exact (ContDiff.sum fun k _ ↦
      b.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq hEq
  have hS_ge_one : ∀ u : ℝ, 1 ≤ S u := fun u ↦ by
    have hfin : (Function.support fun k : ℤ ↦ b (u + k * L)).Finite :=
      (hb_fin {u} isCompact_singleton).subset fun k hk ↦ ⟨u, rfl, hk⟩
    have hsum : Summable (fun k : ℤ ↦ b (u + k * L)) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ by
        by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
    let k₀ : ℤ := -round (u / L)
    have hdist : |u + k₀ * L| ≤ L / 2 := by
      have hround := abs_sub_round (u / L)
      have hcalc : u + (k₀ : ℝ) * L = L * (u / L - round (u / L)) := by
        simp only [k₀, Int.cast_neg]; field_simp [hL.ne']; ring
      rw [hcalc, abs_mul, abs_of_pos hL]
      nlinarith
    have hb1 : b (u + k₀ * L) = 1 :=
      b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    calc (1 : ℝ) = b (u + k₀ * L) := hb1.symm
      _ ≤ ∑' k : ℤ, b (u + k * L) := hsum.le_tsum k₀ (fun _ _ ↦ b.nonneg)
  have hS_per : ∀ (u : ℝ) (m : ℤ), S (u + m * L) = S u := fun u m ↦ by
    have hshift : ∀ k : ℤ, b (u + m * L + k * L) = b (u + ((k + m : ℤ) : ℝ) * L) := fun k ↦ by
      push_cast; ring_nf
    simp only [S, hshift]
    exact Equiv.tsum_eq (Equiv.addRight m) (fun k : ℤ ↦ b (u + k * L))
  refine ⟨fun u ↦ b u / S u,
    b.contDiff.div hS_smooth fun u ↦ (zero_lt_one.trans_le (hS_ge_one u)).ne', ?_,
    fun u ↦ div_nonneg b.nonneg (zero_le_one.trans (hS_ge_one u)), ?_, ?_⟩
  · change HasCompactSupport (⇑b * fun u ↦ (S u)⁻¹)
    exact b.hasCompactSupport.mul_right
  · intro u
    simp_rw [hS_per u, div_eq_inv_mul, tsum_mul_left]
    exact inv_mul_cancel₀ (zero_lt_one.trans_le (hS_ge_one u)).ne'
  · intro K hK
    exact (hb_fin K hK).subset fun k ⟨u, huK, hne⟩ ↦ ⟨u, huK, fun h0 ↦ hne (by simp [h0])⟩
end PeriodicPartitionOfUnity
/-! ### 1D exponentially decaying Schwartz space `ExpSchwartzReal` and periodization -/
section ExpSchwartzAndPeriodization

/-- One-dimensional exponentially decaying Schwartz functions $S_E(\mathbb{R})$: smooth functions
`ℝ → ℂ` all of whose derivatives decay faster than `exp (-N * |u|)` for every `N : ℕ`. -/
@[ext]
structure ExpSchwartzReal where
  /-- The underlying smooth function `ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Smoothness (`C^∞`) of the underlying function. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Exponential decay of every derivative at every exponential rate `N : ℕ`. -/
  expDecay : ∀ N k : ℕ, ∃ C : ℝ, ∀ u : ℝ,
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k toFun u‖ ≤ C

namespace ExpSchwartzReal

/-- Coercion of `ExpSchwartzReal` to `ℝ → ℂ`. -/
instance instCoeFun : CoeFun ExpSchwartzReal (fun _ ↦ ℝ → ℂ) := ⟨ExpSchwartzReal.toFun⟩

@[simp] theorem coe_mk (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f)
    (hd : ∀ N k : ℕ, ∃ C : ℝ, ∀ u : ℝ, Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖ ≤ C) :
    ⇑(ExpSchwartzReal.mk f hs hd) = f := rfl

/-- Pointwise extensionality for `ExpSchwartzReal`. -/
theorem ext_of_forall {f g : ExpSchwartzReal} (h : ∀ u : ℝ, f u = g u) : f = g :=
  ExpSchwartzReal.ext (funext h)

/-- Zero element of `ExpSchwartzReal`. -/
instance instZero : Zero ExpSchwartzReal := ⟨⟨0, contDiff_const, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩⟩

/-- Pointwise addition on `ExpSchwartzReal`. -/
instance instAdd : Add ExpSchwartzReal :=
  ⟨fun f g ↦ ⟨f + g, f.smooth.add g.smooth, fun N k ↦ by
    obtain ⟨C₁, hC₁⟩ := f.expDecay N k; obtain ⟨C₂, hC₂⟩ := g.expDecay N k
    refine ⟨C₁ + C₂, fun u ↦ ?_⟩
    rw [show iteratedDeriv k (f + g : ℝ → ℂ) u = iteratedDeriv k f u + iteratedDeriv k g u from
      iteratedDeriv_add ((f.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        ((g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
    calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u + iteratedDeriv k g u‖
        ≤ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖ +
            Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g u‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
      _ ≤ C₁ + C₂ := add_le_add (hC₁ u) (hC₂ u)⟩⟩

/-- Pointwise negation on `ExpSchwartzReal`. -/
instance instNeg : Neg ExpSchwartzReal :=
  ⟨fun f ↦ ⟨-f, f.smooth.neg, fun N k ↦ by
    obtain ⟨C, hC⟩ := f.expDecay N k
    refine ⟨C, fun u ↦ ?_⟩
    rw [show iteratedDeriv k (-f : ℝ → ℂ) u = -iteratedDeriv k f u from iteratedDeriv_neg _ _ _,
      norm_neg]
    exact hC u⟩⟩

/-- Pointwise subtraction on `ExpSchwartzReal`. -/
instance instSub : Sub ExpSchwartzReal :=
  ⟨fun f g ↦ ⟨f - g, f.smooth.sub g.smooth, fun N k ↦ by
    obtain ⟨C₁, hC₁⟩ := f.expDecay N k; obtain ⟨C₂, hC₂⟩ := g.expDecay N k
    refine ⟨C₁ + C₂, fun u ↦ ?_⟩
    rw [show iteratedDeriv k (f - g : ℝ → ℂ) u = iteratedDeriv k f u - iteratedDeriv k g u from
      iteratedDeriv_sub ((f.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        ((g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
    calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u - iteratedDeriv k g u‖
        ≤ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖ +
            Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g u‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)
      _ ≤ C₁ + C₂ := add_le_add (hC₁ u) (hC₂ u)⟩⟩

/-- Complex scalar multiplication on `ExpSchwartzReal`. -/
instance instSMulComplex : SMul ℂ ExpSchwartzReal :=
  ⟨fun c f ↦ ⟨c • f.toFun, f.smooth.const_smul c, fun N k ↦ by
    obtain ⟨C, hC⟩ := f.expDecay N k
    refine ⟨‖c‖ * C, fun u ↦ ?_⟩
    rw [iteratedDeriv_const_smul_field, norm_smul, ← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg c)⟩⟩

/-- Real scalar multiplication on `ExpSchwartzReal`. -/
noncomputable instance instSMulReal : SMul ℝ ExpSchwartzReal :=
  ⟨fun c f ↦ ⟨c • f.toFun, f.smooth.const_smul c, fun N k ↦ by
    obtain ⟨C, hC⟩ := f.expDecay N k
    refine ⟨‖c‖ * C, fun u ↦ ?_⟩
    rw [iteratedDeriv_const_smul_field, norm_smul, ← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg c)⟩⟩

@[simp] theorem coe_zero (u : ℝ) : (0 : ExpSchwartzReal) u = 0 := rfl

@[simp] theorem coe_add (f g : ExpSchwartzReal) (u : ℝ) : (f + g) u = f u + g u := rfl

@[simp] theorem coe_neg (f : ExpSchwartzReal) (u : ℝ) : (-f) u = -f u := rfl

@[simp] theorem coe_sub (f g : ExpSchwartzReal) (u : ℝ) : (f - g) u = f u - g u := rfl

@[simp] theorem coe_smul_complex (c : ℂ) (f : ExpSchwartzReal) (u : ℝ) : (c • f) u = c * f u := rfl

@[simp] theorem coe_smul_real (c : ℝ) (f : ExpSchwartzReal) (u : ℝ) :
    (c • f) u = (c : ℂ) * f u := Complex.real_smul

/-- Additive commutative group structure on `ExpSchwartzReal`. -/
instance instAddCommGroup : AddCommGroup ExpSchwartzReal where
  add_assoc _ _ _ := ExpSchwartzReal.ext (add_assoc _ _ _)
  zero_add _ := ExpSchwartzReal.ext (zero_add _)
  add_zero _ := ExpSchwartzReal.ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ExpSchwartzReal.ext (neg_add_cancel _)
  add_comm _ _ := ExpSchwartzReal.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ExpSchwartzReal.ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `ExpSchwartzReal`. -/
instance instModuleComplex : Module ℂ ExpSchwartzReal where
  one_smul _ := ext_of_forall fun _ ↦ one_mul _
  mul_smul _ _ _ := ext_of_forall fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext_of_forall fun _ ↦ mul_zero _
  smul_add _ _ _ := ext_of_forall fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext_of_forall fun _ ↦ add_mul _ _ _
  zero_smul _ := ext_of_forall fun _ ↦ zero_mul _

/-- Real vector space structure on `ExpSchwartzReal`. -/
noncomputable instance instModuleReal : Module ℝ ExpSchwartzReal where
  one_smul _ := ext_of_forall fun _ ↦ by simp
  mul_smul _ _ _ := ext_of_forall fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext_of_forall fun _ ↦ by simp
  smul_add _ _ _ := ext_of_forall fun _ ↦ by simp
  add_smul _ _ _ := ext_of_forall fun _ ↦ by simp [add_mul]
  zero_smul _ := ext_of_forall fun _ ↦ by simp

/-- Compatibility of real and complex scalar multiplication on `ExpSchwartzReal`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ ExpSchwartzReal where
  smul_assoc _ _ _ := ext_of_forall fun _ ↦ by simp [mul_assoc]

/-- Every weighted derivative `u ↦ exp (N * |u|) * ‖iteratedDeriv k f u‖` is bounded above. -/
theorem bddAbove_exp_mul_norm_iteratedDeriv (f : ExpSchwartzReal) (N k : ℕ) :
    BddAbove (Set.range fun u : ℝ ↦ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖) := by
  obtain ⟨C, hC⟩ := f.expDecay N k; exact ⟨C, by rintro _ ⟨u, rfl⟩; exact hC u⟩

/-- Every smooth compactly supported function `ℝ → ℂ` belongs to `ExpSchwartzReal`. -/
def ofCompactSupport {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ExpSchwartzReal where
  toFun := f; smooth := hs
  expDecay N k := by
    have hcont : Continuous (fun u : ℝ ↦ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (hs.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M, hM⟩ := hc.bddAbove_image hcont.continuousOn
    refine ⟨max M 0, fun u ↦ ?_⟩
    by_cases hu : u ∈ tsupport f
    · exact (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)
    · have hzero : f =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hu] with v hv
        exact image_eq_zero_of_notMem_tsupport hv
      have hdk : iteratedDeriv k f u = 0 := by rw [hzero.iteratedDeriv_eq k]; simp
      rw [hdk, norm_zero, mul_zero]; exact le_max_right _ _

@[simp] theorem ofCompactSupport_apply {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (u : ℝ) : ofCompactSupport hs hc u = f u := rfl

end ExpSchwartzReal

/-- The `(N, k)`-th exponentially weighted derivative seminorm on `ExpSchwartzReal`:
`f ↦ ⨆ u : ℝ, Real.exp (N * |u|) * ‖iteratedDeriv k f u‖`. -/
noncomputable def expSeminorm (N k : ℕ) : Seminorm ℂ ExpSchwartzReal where
  toFun f := ⨆ u : ℝ, Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖
  map_zero' := by
    have hz : (0 : ExpSchwartzReal).toFun = 0 := rfl; simp [hz]
  add_le' f g := ciSup_le fun u ↦ by
    have hadd : iteratedDeriv k (⇑(f + g)) u = iteratedDeriv k f u + iteratedDeriv k g u :=
      iteratedDeriv_add ((f.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        ((g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [hadd]
    calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u + iteratedDeriv k g u‖
        ≤ Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖ +
            Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k g u‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
      _ ≤ _ := add_le_add (le_ciSup (f.bddAbove_exp_mul_norm_iteratedDeriv N k) u)
          (le_ciSup (g.bddAbove_exp_mul_norm_iteratedDeriv N k) u)
  neg' f := congr_arg sSup (Set.ext fun y ↦ by
    simp only [Set.mem_range]; refine exists_congr fun u ↦ ?_
    have hneg : iteratedDeriv k (⇑(-f)) u = -iteratedDeriv k f u := iteratedDeriv_neg _ _ _
    rw [hneg, norm_neg])
  smul' c f := by
    have hsmul : ∀ u : ℝ, Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (⇑(c • f)) u‖ =
        ‖c‖ * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖) := fun u ↦ by
      have h : (⇑(c • f) : ℝ → ℂ) = c • (⇑f : ℝ → ℂ) := rfl
      rw [h, iteratedDeriv_const_smul_field, norm_smul]; ring
    simp_rw [hsmul, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Evaluation of `expSeminorm N k` on `f : ExpSchwartzReal`. -/
theorem expSeminorm_apply (N k : ℕ) (f : ExpSchwartzReal) :
    expSeminorm N k f = ⨆ u : ℝ, Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖ := rfl

/-- Pointwise exponentially weighted derivative bound by `expSeminorm N k f`. -/
theorem exp_mul_norm_iteratedDeriv_le_expSeminorm (f : ExpSchwartzReal) (N k : ℕ) (u : ℝ) :
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f u‖ ≤ expSeminorm N k f :=
  le_ciSup (f.bddAbove_exp_mul_norm_iteratedDeriv N k) u

namespace ExpSchwartzReal

/-- Uniform structure on `ExpSchwartzReal` induced by `expSeminorm`. -/
noncomputable instance instUniformSpace : UniformSpace ExpSchwartzReal :=
  (SeminormFamily.moduleFilterBasis
    (fun nk : ℕ × ℕ ↦ expSeminorm nk.1 nk.2)).toAddGroupFilterBasis.uniformSpace

/-- `ExpSchwartzReal` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup ExpSchwartzReal :=
  (SeminormFamily.moduleFilterBasis
    (fun nk : ℕ × ℕ ↦ expSeminorm nk.1 nk.2)).toAddGroupFilterBasis.isUniformAddGroup

end ExpSchwartzReal

/-- The topology on `ExpSchwartzReal` is generated by `(N, k) ↦ expSeminorm N k`. -/
theorem withSeminorms_expSeminorm :
    WithSeminorms (fun nk : ℕ × ℕ ↦ expSeminorm nk.1 nk.2) := ⟨rfl⟩

namespace ExpSchwartzReal

/-- Complex scalar multiplication is continuous on `ExpSchwartzReal`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ ExpSchwartzReal :=
  withSeminorms_expSeminorm.continuousSMul

/-- Real scalar multiplication is continuous on `ExpSchwartzReal`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ ExpSchwartzReal :=
  IsScalarTower.continuousSMul ℂ

/-- `ExpSchwartzReal` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ ExpSchwartzReal :=
  withSeminorms_expSeminorm.toLocallyConvexSpace

end ExpSchwartzReal

/-! ### 1D periodization, continuous section, and Fourier integral identity -/

/-- Bilateral geometric decay series `n ↦ (Real.exp (-1)) ^ n.natAbs` is summable over `ℤ`. -/
private lemma summable_exp_neg_one_pow_natAbs :
    Summable (fun n : ℤ ↦ (Real.exp (-1)) ^ n.natAbs) := by
  have hnat : Summable (fun n : ℕ ↦ (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- Exponential shift decay estimate for derivatives of `f : ExpSchwartzReal` on `|u| ≤ R`. -/
private lemma norm_iteratedDeriv_shift_le {L : ℝ} (hL : 0 < L) (f : ExpSchwartzReal) (k : ℕ)
    {R : ℝ} {u : ℝ} (hu : |u| ≤ R) (n : ℤ) :
    ‖iteratedDeriv k f (u + n * L)‖ ≤
      (expSeminorm (⌈L⁻¹⌉₊ + 1) k f * Real.exp (((⌈L⁻¹⌉₊ + 1 : ℕ) : ℝ) * R)) *
        (Real.exp (-1)) ^ n.natAbs := by
  let N : ℕ := ⌈L⁻¹⌉₊ + 1
  have hNL : (1 : ℝ) ≤ (N : ℝ) * L := by
    have hceil : L⁻¹ ≤ (N : ℝ) := by
      have h1 : L⁻¹ ≤ (⌈L⁻¹⌉₊ : ℝ) := Nat.le_ceil L⁻¹
      have h2 : (⌈L⁻¹⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    calc (1 : ℝ) = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
      _ ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right hceil hL.le
  have htri : (n.natAbs : ℝ) * L - R ≤ |u + n * L| := by
    have h1 : |(n : ℝ) * L| ≤ |u + n * L| + |u| := by
      have h := abs_sub_le (u + (n : ℝ) * L) 0 u
      simpa [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using h
    have habs : |(n : ℝ) * L| = (n.natAbs : ℝ) * L := by
      rw [abs_mul, abs_of_pos hL, ← natAbs_cast_eq_abs_cast]
    linarith
  have hexp_le : Real.exp (-(N : ℝ) * |u + n * L|) ≤
      Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ n.natAbs := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (n.natAbs : ℝ) ≤ (N : ℝ) * ((n.natAbs : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_right hNL (Nat.cast_nonneg (α := ℝ) n.natAbs)
      linarith
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hdiv : ‖iteratedDeriv k f (u + n * L)‖ ≤
      expSeminorm N k f * Real.exp (-(N : ℝ) * |u + n * L|) := by
    have h1 : ‖iteratedDeriv k f (u + n * L)‖ =
        Real.exp (-(N : ℝ) * |u + n * L|) *
          (Real.exp ((N : ℝ) * |u + n * L|) * ‖iteratedDeriv k f (u + n * L)‖) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1, mul_comm (expSeminorm N k f)]
    exact mul_le_mul_of_nonneg_left
      (exp_mul_norm_iteratedDeriv_le_expSeminorm f N k (u + n * L)) (Real.exp_nonneg _)
  calc ‖iteratedDeriv k f (u + n * L)‖
      ≤ expSeminorm N k f * Real.exp (-(N : ℝ) * |u + n * L|) := hdiv
    _ ≤ expSeminorm N k f * (Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ n.natAbs) :=
        mul_le_mul_of_nonneg_left hexp_le (apply_nonneg _ _)
    _ = (expSeminorm N k f * Real.exp ((N : ℝ) * R)) * (Real.exp (-1)) ^ n.natAbs := by ring

/-- Pointwise termwise differentiation of the periodized series of derivatives of `f`. -/
private lemma hasDerivAt_tsum_iteratedDeriv_shift {L : ℝ} (hL : 0 < L) (f : ExpSchwartzReal)
    (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (x + n * L))
      (∑' n : ℤ, iteratedDeriv (k + 1) f (u + n * L)) u := by
  let R : ℝ := |u| + 1
  have hu_mem : u ∈ Set.Ioo (u - 1) (u + 1) := ⟨by linarith, by linarith⟩
  have hbound : ∀ (n : ℤ) (y : ℝ), y ∈ Set.Ioo (u - 1) (u + 1) →
      ‖iteratedDeriv (k + 1) f (y + n * L)‖ ≤
        (expSeminorm (⌈L⁻¹⌉₊ + 1) (k + 1) f * Real.exp (((⌈L⁻¹⌉₊ + 1 : ℕ) : ℝ) * R)) *
          (Real.exp (-1)) ^ n.natAbs := fun n y hy ↦ by
    have hyR : |y| ≤ R := by
      have : |y - u| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc |y| = |(y - u) + u| := by ring_nf
        _ ≤ |y - u| + |u| := abs_add_le _ _
        _ ≤ R := by linarith
    exact norm_iteratedDeriv_shift_le hL f (k + 1) hyR n
  have hsum0 : Summable (fun n : ℤ ↦ iteratedDeriv k f (u + n * L)) :=
    .of_norm_bounded (summable_exp_neg_one_pow_natAbs.mul_left _)
      (fun n ↦ norm_iteratedDeriv_shift_le hL f k (le_rfl : |u| ≤ |u|) n)
  refine hasDerivAt_tsum_of_isPreconnected (y₀ := u)
    (summable_exp_neg_one_pow_natAbs.mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ ?_) hbound hu_mem hsum0 hu_mem
  have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (y + n * L)) (y + n * L) := by
    rw [iteratedDeriv_succ]
    exact ((f.smooth.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (y + n * L)).hasDerivAt
  have hcomp := hd.scomp y ((hasDerivAt_id' y).add_const (n * L : ℝ))
  simpa [Function.comp_def] using hcomp

/-- Smoothness (`C^∞`) and exact termwise iterated derivatives of `x ↦ ∑' n : ℤ, f (x + n * L)`. -/
private lemma contDiff_and_iteratedDeriv_tsum_shift {L : ℝ} (hL : 0 < L) (f : ExpSchwartzReal) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∑' n : ℤ, f (x + n * L)) ∧
      ∀ k : ℕ, iteratedDeriv k (fun x : ℝ ↦ ∑' n : ℤ, f (x + n * L)) =
        fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (x + n * L) := by
  have hderiv : ∀ k : ℕ, deriv (fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (x + n * L)) =
      fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv (k + 1) f (x + n * L) :=
    fun k ↦ funext fun u ↦ (hasDerivAt_tsum_iteratedDeriv_shift hL f k u).deriv
  have hdiff : ∀ k : ℕ, Differentiable ℝ (fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (x + n * L)) :=
    fun k u ↦ (hasDerivAt_tsum_iteratedDeriv_shift hL f k u).differentiableAt
  have hcd_nat : ∀ (m k : ℕ),
      ContDiff ℝ m (fun x : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (x + n * L)) := by
    intro m
    induction m with
    | zero => intro k; exact contDiff_zero.mpr (hdiff k).continuous
    | succ m ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hdiff k, by simp, by rw [hderiv k]; exact ih (k + 1)⟩
  refine ⟨contDiff_infty.mpr fun m ↦ by simpa using hcd_nat m 0, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, hderiv k]

end ExpSchwartzAndPeriodization

end LocallyConvex.PeriodicSchauder

end

public section

namespace LocallyConvex.PeriodicSchauder

section PeriodizationOperators

/-- Continuous linear periodization operator `ExpSchwartzReal →L[ℂ] SmoothPeriodic L`,
defined on lifts by `(periodizeReal L f) (u : AddCircle L) = ∑' k : ℤ, f (u + k * L)`. -/
noncomputable def periodizeReal (L : ℝ) [hL : Fact (0 < L)] :
    ExpSchwartzReal →L[ℂ] SmoothPeriodic L :=
  have hper : ∀ f : ExpSchwartzReal,
      Function.Periodic (fun u : ℝ ↦ ∑' n : ℤ, f (u + n * L)) L := fun f u ↦ by
    have hshift : ∀ n : ℤ, f (u + L + n * L) = f (u + ((n + 1 : ℤ) : ℝ) * L) := fun n ↦ by
      push_cast; ring_nf
    simp only [hshift]
    exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n : ℤ ↦ f (u + n * L))
  let perLM : ExpSchwartzReal →ₗ[ℂ] SmoothPeriodic L :=
    { toFun := fun f ↦
        { toFun := (hper f).lift
          smooth_lift := by
            have hEq : (fun u : ℝ ↦ (hper f).lift (u : AddCircle L)) =
                fun u : ℝ ↦ ∑' n : ℤ, f (u + n * L) :=
              funext fun u ↦ Function.Periodic.lift_coe (hper f) u
            rw [hEq]
            exact (contDiff_and_iteratedDeriv_tsum_shift hL.out f).1 }
      map_add' := fun f g ↦ SmoothPeriodic.ext_of_forall
        (QuotientAddGroup.mk_surjective.forall.mpr fun u ↦ by
          have hsum : ∀ h : ExpSchwartzReal, Summable (fun n : ℤ ↦ h (u + n * L)) := fun h ↦
            .of_norm_bounded (summable_exp_neg_one_pow_natAbs.mul_left _) fun n ↦ by
              simpa using norm_iteratedDeriv_shift_le hL.out h 0 (le_rfl : |u| ≤ |u|) n
          change (hper (f + g)).lift (u : AddCircle L) =
            (hper f).lift (u : AddCircle L) + (hper g).lift (u : AddCircle L)
          simp only [Function.Periodic.lift_coe, ExpSchwartzReal.coe_add]
          exact (hsum f).tsum_add (hsum g))
      map_smul' := fun c f ↦ SmoothPeriodic.ext_of_forall
        (QuotientAddGroup.mk_surjective.forall.mpr fun u ↦ by
          change (hper (c • f)).lift (u : AddCircle L) = c * (hper f).lift (u : AddCircle L)
          simp only [Function.Periodic.lift_coe, ExpSchwartzReal.coe_smul_complex, tsum_mul_left]) }
  { __ := perLM
    cont :=
      withSeminorms_expSeminorm.continuous_of_isBounded (withSeminorms_derivSeminorm L)
        perLM fun k ↦ by
        let N : ℕ := ⌈L⁻¹⌉₊ + 1
        let C : ℝ := Real.exp ((N : ℝ) * L) * ∑' n : ℤ, (Real.exp (-1)) ^ n.natAbs
        refine ⟨{(N, k)}, C.toNNReal, fun f ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def]
        rw [derivSeminorm_apply]
        refine ciSup_le fun u ↦ ?_
        obtain ⟨t, ht, htu⟩ := ((perLM f).periodic_lift.iteratedDeriv k).exists_mem_Ico₀ hL.out u
        rw [htu]
        have hlift : (fun x : ℝ ↦ (perLM f) (x : AddCircle L)) =
            fun x : ℝ ↦ ∑' n : ℤ, f (x + n * L) :=
          funext fun x ↦ Function.Periodic.lift_coe (hper f) x
        rw [hlift, (contDiff_and_iteratedDeriv_tsum_shift hL.out f).2 k]
        have ht_abs : |t| ≤ L := by rw [abs_of_nonneg ht.1]; exact ht.2.le
        have hterm := fun n : ℤ ↦ norm_iteratedDeriv_shift_le hL.out f k ht_abs n
        have hsn : Summable (fun n : ℤ ↦ ‖iteratedDeriv k f (t + n * L)‖) :=
          (summable_exp_neg_one_pow_natAbs.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
        calc ‖∑' n : ℤ, iteratedDeriv k f (t + n * L)‖
            ≤ ∑' n : ℤ, ‖iteratedDeriv k f (t + n * L)‖ := norm_tsum_le_tsum_norm hsn
          _ ≤ ∑' n : ℤ, (expSeminorm N k f * Real.exp ((N : ℝ) * L)) *
                (Real.exp (-1)) ^ n.natAbs :=
              hsn.tsum_le_tsum hterm (summable_exp_neg_one_pow_natAbs.mul_left _)
          _ = C * expSeminorm N k f := by rw [tsum_mul_left]; ring
          _ ≤ (C.toNNReal : ℝ) * expSeminorm N k f :=
              mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (apply_nonneg _ _) }

@[simp]
theorem periodizeReal_apply_coe {L : ℝ} [Fact (0 < L)] (f : ExpSchwartzReal) (u : ℝ) :
    periodizeReal L f (u : AddCircle L) = ∑' k : ℤ, f (u + k * L) := by
  dsimp [periodizeReal]
  exact Function.Periodic.lift_coe _ u

/-- Continuous linear right inverse (section) of `periodizeReal L`, built by multiplying a smooth
periodic function by a smooth compactly supported `L`-periodic partition of unity. -/
noncomputable def periodizeRealSection (L : ℝ) [hL : Fact (0 < L)] :
    SmoothPeriodic L →L[ℂ] ExpSchwartzReal :=
  let hη := exists_smooth_compactSupport_periodSum_eq_one hL.out
  let η : ℝ → ℝ := hη.choose
  have hη_smooth : ContDiff ℝ ∞ η := hη.choose_spec.1
  have hη_supp : HasCompactSupport η := hη.choose_spec.2.1
  let ηC : ExpSchwartzReal :=
    ExpSchwartzReal.ofCompactSupport (Complex.ofRealCLM.contDiff.comp hη_smooth)
      (hη_supp.comp_left Complex.ofReal_zero)
  let secLM : SmoothPeriodic L →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun g ↦
        ExpSchwartzReal.ofCompactSupport
          (ηC.smooth.mul g.smooth_lift)
          ((hη_supp.comp_left Complex.ofReal_zero).mul_right)
      map_add' := fun g₁ g₂ ↦ ExpSchwartzReal.ext_of_forall fun u ↦ by
        change (η u : ℂ) * (g₁ (u : AddCircle L) + g₂ (u : AddCircle L)) =
          (η u : ℂ) * g₁ (u : AddCircle L) + (η u : ℂ) * g₂ (u : AddCircle L); ring
      map_smul' := fun c g ↦ ExpSchwartzReal.ext_of_forall fun u ↦ by
        change (η u : ℂ) * (c * g (u : AddCircle L)) = c * ((η u : ℂ) * g (u : AddCircle L)); ring }
  { __ := secLM
    cont :=
      (withSeminorms_derivSeminorm L).continuous_of_isBounded withSeminorms_expSeminorm
        secLM fun ⟨N, k⟩ ↦ by
        let C : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * expSeminorm N i ηC
        refine ⟨Finset.range (k + 1), C.toNNReal, fun g ↦ ?_⟩
        simp only [Seminorm.comp_apply, FunLike.coe_smul, NNReal.smul_def]
        rw [expSeminorm_apply]
        refine ciSup_le fun u ↦ ?_
        have hleib : iteratedDeriv k (fun t : ℝ ↦ (η t : ℂ) * g (t : AddCircle L)) u =
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i ηC u *
              iteratedDeriv (k - i) (fun t : ℝ ↦ g (t : AddCircle L)) u := by
          change iteratedDeriv k (ηC.toFun * fun t : ℝ ↦ g (t : AddCircle L)) u = _
          exact iteratedDeriv_mul
            ((ηC.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
            ((g.smooth_lift.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        change Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv k (fun t : ℝ ↦ (η t : ℂ) * g (t : AddCircle L)) u‖ ≤ _
        rw [hleib]
        calc Real.exp ((N : ℝ) * |u|) *
              ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i ηC u *
                iteratedDeriv (k - i) (fun t : ℝ ↦ g (t : AddCircle L)) u‖
            ≤ Real.exp ((N : ℝ) * |u|) *
                ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : ℂ) * iteratedDeriv i ηC u *
                  iteratedDeriv (k - i) (fun t : ℝ ↦ g (t : AddCircle L)) u‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
          _ = ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv i ηC u‖) *
                  ‖iteratedDeriv (k - i) (fun t : ℝ ↦ g (t : AddCircle L)) u‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast]; ring
          _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * expSeminorm N i ηC *
                ((Finset.range (k + 1)).sup (derivSeminorm L) g) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hmem : k - i ∈ Finset.range (k + 1) := by
                simp only [Finset.mem_range] at hi ⊢; omega
              have hgi : ‖iteratedDeriv (k - i) (fun t : ℝ ↦ g (t : AddCircle L)) u‖ ≤
                  (Finset.range (k + 1)).sup (derivSeminorm L) g :=
                (norm_iteratedDeriv_le_derivSeminorm g (k - i) u).trans
                  (Seminorm.le_finset_sup_apply hmem)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (exp_mul_norm_iteratedDeriv_le_expSeminorm ηC N i u)
                  (Nat.cast_nonneg _))
                hgi (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
          _ = C * ((Finset.range (k + 1)).sup (derivSeminorm L) g) := by rw [← Finset.sum_mul]
          _ ≤ (C.toNNReal : ℝ) * ((Finset.range (k + 1)).sup (derivSeminorm L) g) :=
              mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (apply_nonneg _ _) }

/-- `periodizeRealSection L` is a right inverse to `periodizeReal L`. -/
theorem periodizeReal_periodizeRealSection (L : ℝ) [hL : Fact (0 < L)] (g : SmoothPeriodic L) :
    periodizeReal L (periodizeRealSection L g) = g :=
  SmoothPeriodic.ext_of_forall (QuotientAddGroup.mk_surjective.forall.mpr fun u ↦ by
    rw [periodizeReal_apply_coe]
    let hη := exists_smooth_compactSupport_periodSum_eq_one hL.out
    have hη_sum : ∑' k : ℤ, hη.choose (u + k * L) = 1 := hη.choose_spec.2.2.2.1 u
    have hper : ∀ k : ℤ, ((u + k * L : ℝ) : AddCircle L) = (u : AddCircle L) := fun k ↦ by
      simp
    change ∑' k : ℤ, (hη.choose (u + k * L) : ℂ) * g ((u + k * L : ℝ) : AddCircle L) =
      g (u : AddCircle L)
    simp_rw [hper, tsum_mul_right, ← Complex.ofReal_tsum, hη_sum, Complex.ofReal_one, one_mul])

/-- The periodization map `periodizeReal L : ExpSchwartzReal →L[ℂ] SmoothPeriodic L` is
surjective. -/
theorem periodizeReal_surjective (L : ℝ) [Fact (0 < L)] :
    Function.Surjective (periodizeReal L) :=
  fun g ↦ ⟨periodizeRealSection L g, periodizeReal_periodizeRealSection L g⟩

/-- Exact Fourier integral formula for the `m`-th Fourier coefficient of `periodizeReal L f`:
`fourierCoeff (periodizeReal L f) m = L⁻¹ * ∫ u : ℝ, f u * exp (-2πi m u / L)`. -/
theorem fourierCoeff_periodizeReal {L : ℝ} [hL : Fact (0 < L)] (f : ExpSchwartzReal) (m : ℤ) :
    fourierCoeff (periodizeReal L f : AddCircle L → ℂ) m =
      (L : ℂ)⁻¹ * ∫ u : ℝ, f u * Complex.exp (-2 * Real.pi * Complex.I * m * u / L) := by
  rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
  have hterm : ∀ x : ℝ,
      fourier (-m) (x : AddCircle L) • periodizeReal L f (x : AddCircle L) =
        ∑' n : ℤ, fourier (-m) (x : AddCircle L) * f (x + n * L) := fun x ↦ by
    rw [periodizeReal_apply_coe, smul_eq_mul, ← tsum_mul_left]
  simp_rw [hterm]
  let B : ℝ := expSeminorm (⌈L⁻¹⌉₊ + 1) 0 f * Real.exp (((⌈L⁻¹⌉₊ + 1 : ℕ) : ℝ) * L)
  have hB0 : 0 ≤ B := mul_nonneg (apply_nonneg _ _) (Real.exp_nonneg _)
  let g : ℤ → C(ℝ, ℂ) := fun n ↦
    ⟨fun x ↦ fourier (-m) (x : AddCircle L) * f (x + n * L),
      ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' L)).mul
        (f.smooth.continuous.comp (continuous_id.add continuous_const))⟩
  have hg_sum : Summable (fun n : ℤ ↦
      ‖(g n).restrict (⟨uIcc (0 : ℝ) L, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    refine (summable_exp_neg_one_pow_natAbs.mul_left B).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg hB0 (pow_nonneg (Real.exp_nonneg _) _))]
    rintro ⟨x, hx⟩
    have hx' : x ∈ Icc (0 : ℝ) L := by rwa [← uIcc_of_le hL.out.le]
    have hx_abs : |x| ≤ L := by rw [abs_of_nonneg hx'.1]; exact hx'.2
    change ‖fourier (-m) (x : AddCircle L) * f (x + n * L)‖ ≤ _
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    simpa [B] using norm_iteratedDeriv_shift_le hL.out f 0 hx_abs n
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hg_sum
  change (1 / L : ℝ) • ∫ x in (0 : ℝ)..L, ∑' n : ℤ, g n x = _
  rw [← hswap]
  let φ : C(ℝ, ℂ) :=
    ⟨fun y ↦ fourier (-m) (y : AddCircle L) * f y,
      ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' L)).mul f.smooth.continuous⟩
  let h : C(ℝ, ℂ) := φ.comp ⟨fun t : ℝ ↦ L * t, continuous_const.mul continuous_id⟩
  have hper_e : ∀ (x : ℝ) (n : ℤ),
      fourier (-m) ((x + n * L : ℝ) : AddCircle L) = fourier (-m) (x : AddCircle L) := fun x n ↦ by
    have : ((x + n * L : ℝ) : AddCircle L) = (x : AddCircle L) := by simp
    rw [this]
  have hpiece : ∀ n : ℤ, ∫ x in (0 : ℝ)..L, g n x = L • ∫ t in (0 : ℝ)..1, h (t + n) := fun n ↦ by
    have hEq : (fun t : ℝ ↦ h (t + n)) = fun t : ℝ ↦ g n (L * t) := funext fun t ↦ by
      change fourier (-m) ((L * (t + n) : ℝ) : AddCircle L) * f (L * (t + n)) =
        fourier (-m) ((L * t : ℝ) : AddCircle L) * f (L * t + n * L)
      rw [mul_add, mul_comm L (n : ℝ), hper_e (L * t) n]
    rw [hEq, intervalIntegral.integral_comp_mul_left (g n) hL.out.ne', mul_zero, mul_one,
      smul_smul, mul_inv_cancel₀ hL.out.ne', one_smul]
  simp_rw [hpiece]
  have hh_sum : Summable (fun n : ℤ ↦ ‖(h.comp (ContinuousMap.addRight (n : ℝ))).restrict
      (⟨Icc (0 : ℝ) 1, isCompact_Icc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    refine (summable_exp_neg_one_pow_natAbs.mul_left B).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg hB0 (pow_nonneg (Real.exp_nonneg _) _))]
    rintro ⟨t, ht⟩
    change ‖fourier (-m) ((L * (t + n) : ℝ) : AddCircle L) * f (L * (t + n))‖ ≤ _
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    have hLt_abs : |L * t| ≤ L := by
      rw [abs_mul, abs_of_pos hL.out, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right hL.out.le ht.2
    rw [show L * (t + n) = L * t + n * L by ring]
    simpa [B] using norm_iteratedDeriv_shift_le hL.out f 0 hLt_abs n
  have hh_int : Integrable (fun t : ℝ ↦ h t) := Real.integrable_of_summable_norm_Icc hh_sum
  have htsum_eq : ∑' n : ℤ, L • ∫ t in (0 : ℝ)..1, h (t + n) = L • ∫ t : ℝ, h t := by
    simp_rw [Complex.real_smul, tsum_mul_left]
    rw [hh_int.hasSum_intervalIntegral_comp_add_int.tsum_eq]
  rw [htsum_eq]
  have hchange : ∫ t : ℝ, h t = L⁻¹ • ∫ u : ℝ, φ u := by
    simpa [h, abs_of_pos hL.out] using Measure.integral_comp_mul_left (fun u : ℝ ↦ φ u) L
  rw [hchange, smul_smul, one_div, inv_mul_cancel₀ hL.out.ne', one_smul, Complex.real_smul,
    Complex.ofReal_inv]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [φ, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [mul_comm]; congr 2; push_cast; ring

end PeriodizationOperators

end LocallyConvex.PeriodicSchauder

end

@[expose] public section

namespace LocallyConvex.PeriodicSchauder

/-! ### Euler derivative `t ∂_t` and multiplicative characters on `ℝ_{>0}` -/

section EulerDerivative

/-- The Euler differential operator `(t ∂_t f) t = t * deriv f t` on `ℝ → ℂ`. -/
noncomputable def eulerDeriv (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * deriv f t

/-- The `k`-fold iterated Euler differential operator `(t ∂_t)^k` on `ℝ → ℂ`. -/
noncomputable def iteratedEulerDeriv : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | k + 1, f => eulerDeriv (iteratedEulerDeriv k f)

@[simp] theorem iteratedEulerDeriv_zero (f : ℝ → ℂ) : iteratedEulerDeriv 0 f = f := rfl

@[simp] theorem iteratedEulerDeriv_succ (k : ℕ) (f : ℝ → ℂ) :
    iteratedEulerDeriv (k + 1) f = eulerDeriv (iteratedEulerDeriv k f) := rfl

/-- Logarithmic intertwining: `(t ∂_t)^k (g ∘ log) t = (∂^k g) (log t)` for smooth `g` and
`0 < t`. -/
theorem iteratedEulerDeriv_comp_log (k : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {t : ℝ}
    (ht : 0 < t) :
    iteratedEulerDeriv k (fun x ↦ g (Real.log x)) t = iteratedDeriv k g (Real.log t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedEulerDeriv_succ, eulerDeriv]
    have heq : iteratedEulerDeriv k (fun x ↦ g (Real.log x)) =ᶠ[𝓝 t]
        fun x ↦ iteratedDeriv k g (Real.log x) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact ih hx
    rw [heq.deriv_eq]
    have hd_g : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (Real.log t))
        (Real.log t) := by
      rw [iteratedDeriv_succ]
      exact ((hg.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (Real.log t)).hasDerivAt
    have hd_comp := hd_g.scomp t (Real.hasDerivAt_log ht.ne')
    change (t : ℂ) * deriv (iteratedDeriv k g ∘ Real.log) t = iteratedDeriv (k + 1) g (Real.log t)
    rw [hd_comp.deriv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]

/-- The `k`-th Euler supremum seminorm on positive reals:
`⨆ t : ℝ≥0ˣ, ‖iteratedEulerDeriv k f t‖`. -/
noncomputable def eulerSupSeminorm (k : ℕ) (f : ℝ → ℂ) : ℝ :=
  ⨆ t : ℝ≥0ˣ, ‖iteratedEulerDeriv k f ((t : ℝ≥0) : ℝ)‖

/-- Definitional unfolding of `eulerSupSeminorm`. -/
theorem eulerSupSeminorm_def (k : ℕ) (f : ℝ → ℂ) :
    eulerSupSeminorm k f = ⨆ t : ℝ≥0ˣ, ‖iteratedEulerDeriv k f ((t : ℝ≥0) : ℝ)‖ :=
  rfl

/-- Multiplicative character on the positive real line associated to base `γ` and frequency `m`:
`t ↦ exp (-(2πi m / log γ) * log t)`. -/
noncomputable def posRealExpChar (γ : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * m / Real.log γ) * Real.log t)

/-- Exact action of the `k`-fold Euler derivative on `posRealExpChar γ m` for `0 < t`. -/
theorem iteratedEulerDeriv_posRealExpChar (γ : ℝ) (k : ℕ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    iteratedEulerDeriv k (posRealExpChar γ m) t =
      (-(2 * Real.pi * Complex.I * m / Real.log γ)) ^ k * posRealExpChar γ m t := by
  let c : ℂ := -(2 * Real.pi * Complex.I * m / Real.log γ)
  have hEq : posRealExpChar γ m = fun x ↦ Complex.exp (c * (Real.log x : ℂ)) := rfl
  rw [hEq, iteratedEulerDeriv_comp_log k (contDiff_exp_const_mul c) ht,
    iteratedDeriv_exp_const_mul c k (Real.log t)]

/-- Exact evaluation of `eulerSupSeminorm k` on `posRealExpChar γ m` for `1 < γ`. -/
theorem eulerSupSeminorm_posRealExpChar {γ : ℝ} (hγ : 1 < γ) (k : ℕ) (m : ℤ) :
    eulerSupSeminorm k (posRealExpChar γ m) = (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ k := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  rw [eulerSupSeminorm]
  have hconst : ∀ t : ℝ≥0ˣ,
      ‖iteratedEulerDeriv k (posRealExpChar γ m) ((t : ℝ≥0) : ℝ)‖ =
        (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ k := fun t ↦ by
    have ht : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt
    rw [iteratedEulerDeriv_posRealExpChar γ k m ht, norm_mul, norm_pow, norm_neg,
      norm_two_pi_I_mul_div hlog m]
    have hnorm_char : ‖posRealExpChar γ m ((t : ℝ≥0) : ℝ)‖ = 1 := by
      rw [posRealExpChar, Complex.norm_exp]
      have hEq : -(2 * Real.pi * Complex.I * m / Real.log γ) *
          (Real.log ((t : ℝ≥0) : ℝ) : ℂ) =
          ((-(2 * Real.pi * (m : ℝ) / Real.log γ) * Real.log ((t : ℝ≥0) : ℝ) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [hEq, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
    rw [hnorm_char, mul_one]
  simp_rw [hconst]
  exact ciSup_const

/-- Frequency-power lower bound on `eulerSupSeminorm` for `posRealExpChar γ m` when `1 < γ`. -/
theorem pow_mul_eulerSupSeminorm_zero_le_posRealExpChar {γ : ℝ} (hγ : 1 < γ) (k : ℕ) (m : ℤ) :
    (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ k * eulerSupSeminorm 0 (posRealExpChar γ m) ≤
      eulerSupSeminorm k (posRealExpChar γ m) := by
  rw [eulerSupSeminorm_posRealExpChar hγ 0 m, eulerSupSeminorm_posRealExpChar hγ k m,
    pow_zero, mul_one]

end EulerDerivative

end LocallyConvex.PeriodicSchauder
