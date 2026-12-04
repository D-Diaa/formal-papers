/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.SenHodgeTate.SenOperatorTheory
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hodge–Tate Period Rings, Tate's Comparison Theorem, and Sen's Criterion

Classical textbook Hodge–Tate theory and Sen's criterion over char-0 fields (Tate 1967,
Sen 1980/1981, Fontaine 1982, Brinon–Conrad) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): `TateVanishingPeriodRing`, unconditional `laurentPeriodRing`
and `ratZPeriodRing`, Tate's comparison maps and injectivity, `IsHodgeTateRep`, Sen's 5-way
criterion, weight formulas, closure properties, and sharp positive/negative witnesses over `ℚ`.

## References

* J. T. Tate, *`p`-divisible groups*, Proc. Conf. Local Fields (1967), 158–183.
* S. Sen, *Continuous cohomology and `p`-adic Galois representations*, Invent. Math. **62** (1980).
* J.-M. Fontaine, *Sur certains types de représentations `p`-adiques...*, Ann. of Math. **115**
  (1982), 529–577.
* O. Brinon and B. Conrad, *CMI Summer School Notes on `p`-adic Hodge Theory* (2009), Ch. 2, 14–15.
-/

public noncomputable section

open scoped BigOperators DirectSum LaurentPolynomial TensorProduct
open Polynomial

namespace PaperLib.NumberTheory.LocalField.SenHodgeTate

/-! ### 1. Tate-Vanishing Period Rings and Unconditional Laurent Realization -/

section PeriodRings

/-- A **Tate-vanishing Hodge–Tate period ring** `(B₀, B)` over a field `K` for a group `Γ`
(Tate 1967, Fontaine 1982): a base period field `B₀` (e.g. `ℂ_p`) and a graded period
`B₀`-algebra `B = B₀[t, t⁻¹]` with `K`-algebra `Γ`-actions, cyclotomic character `χ : Γ →* Kˣ`,
invertible period `t ∈ Bˣ` with `γ · t = χ(γ) · t`, `B₀`-basis `{t^i}_{i ∈ ℤ}` of `B`, and
Tate's vanishing `(B₀(i))^Γ = 0` (`i ≠ 0`) with `B₀^Γ = K`. -/
structure TateVanishingPeriodRing
    (K : Type*) [Field K] (Γ : Type*) [Group Γ]
    (B₀ : Type*) [Field B₀] [Algebra K B₀]
    (B : Type*) [CommRing B] [Algebra K B] [Algebra B₀ B] [IsScalarTower K B₀ B] where
  /-- The cyclotomic character `χ : Γ →* Kˣ`. -/
  chi : Γ →* Kˣ
  /-- The `K`-algebra action of `Γ` on the base period field `B₀`. -/
  actBase : Γ →* (B₀ ≃ₐ[K] B₀)
  /-- The `K`-algebra action of `Γ` on the graded period ring `B`. -/
  act : Γ →* (B ≃ₐ[K] B)
  /-- Compatibility of `act` and `actBase` along `algebraMap B₀ B`. -/
  act_algebraMap : ∀ (γ : Γ) (x : B₀),
    act γ (algebraMap B₀ B x) = algebraMap B₀ B (actBase γ x)
  /-- The invertible period element `t ∈ Bˣ`. -/
  period : Bˣ
  /-- Cyclotomic scaling law `γ · t = χ(γ) · t`. -/
  act_period : ∀ γ : Γ, act γ (period : B) = (chi γ : K) • (period : B)
  /-- The `B₀`-basis `{t^i}_{i ∈ ℤ}` of the graded period ring `B`. -/
  periodPowersBasis : Module.Basis ℤ B₀ B
  /-- Basis elements are the integer powers of `t`. -/
  periodPowersBasis_apply : ∀ i : ℤ, periodPowersBasis i = ((period ^ i : Bˣ) : B)
  /-- Weight-`0` Tate invariants: `B₀^Γ = K`. -/
  invariants_zero : ∀ x : B₀, (∀ γ : Γ, actBase γ x = x) → x ∈ Set.range (algebraMap K B₀)
  /-- Tate's vanishing theorem: `(B₀(i))^Γ = 0` for every non-zero integer `i`. -/
  invariants_twist_eq_zero : ∀ (i : ℤ), i ≠ 0 → ∀ x : B₀,
    (∀ γ : Γ, actBase γ x = ((chi γ ^ i : Kˣ) : K) • x) → x = 0

variable {K : Type*} [Field K] {Γ : Type*} [Group Γ]
variable {B₀ : Type*} [Field B₀] [Algebra K B₀]
variable {B : Type*} [CommRing B] [Algebra K B] [Algebra B₀ B] [IsScalarTower K B₀ B]

private theorem basis_repr_sum {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (x : M) :
    ∑ i ∈ (b.repr x).support, b.repr x i • b i = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x

/-- Semilinearity of `R.act γ` with respect to `B₀`-scalar multiplication. -/
theorem TateVanishingPeriodRing.act_smul_base (R : TateVanishingPeriodRing K Γ B₀ B)
    (γ : Γ) (x : B₀) (b : B) : R.act γ (x • b) = R.actBase γ x • R.act γ b := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, R.act_algebraMap]

/-- The `Γ`-action scales `t^i` by `χ(γ)^i` for every integer `i : ℤ`. -/
theorem TateVanishingPeriodRing.act_period_zpow (R : TateVanishingPeriodRing K Γ B₀ B)
    (γ : Γ) (i : ℤ) :
    R.act γ ((R.period ^ i : Bˣ) : B) = ((R.chi γ ^ i : Kˣ) : K) • ((R.period ^ i : Bˣ) : B) := by
  let f := Units.map (R.act γ).toRingHom.toMonoidHom
  let g := Units.map (algebraMap K B).toMonoidHom
  have h1 : f R.period = g (R.chi γ) * R.period := Units.ext <| by
    change R.act γ (R.period : B) = algebraMap K B (R.chi γ : K) * (R.period : B)
    rw [R.act_period, Algebra.smul_def]
  rw [Algebra.smul_def]
  exact congrArg Units.val (show f (R.period ^ i) = g (R.chi γ ^ i) * R.period ^ i by
    rw [map_zpow, h1, mul_zpow, ← map_zpow])

/-- Action of `R.act γ` on the `periodPowersBasis` coordinates of `b : B`. -/
theorem TateVanishingPeriodRing.repr_act_apply (R : TateVanishingPeriodRing K Γ B₀ B)
    (γ : Γ) (b : B) (i : ℤ) :
    R.periodPowersBasis.repr (R.act γ b) i =
      ((R.chi γ ^ i : Kˣ) : K) • R.actBase γ (R.periodPowersBasis.repr b i) := by
  have hb : R.act γ b = ∑ j ∈ (R.periodPowersBasis.repr b).support,
      (((R.chi γ ^ j : Kˣ) : K) • R.actBase γ (R.periodPowersBasis.repr b j)) •
        R.periodPowersBasis j := by
    conv_lhs => rw [← basis_repr_sum R.periodPowersBasis b]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [R.act_smul_base, R.periodPowersBasis_apply j, R.act_period_zpow γ j,
      ← IsScalarTower.algebraMap_smul B₀ ((R.chi γ ^ j : Kˣ) : K), smul_comm,
      ← smul_assoc, Algebra.smul_def, ← Algebra.smul_def, IsScalarTower.algebraMap_smul]
  rw [hb, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  have hterm : ∀ j, Finsupp.applyAddHom i (R.periodPowersBasis.repr
        ((((R.chi γ ^ j : Kˣ) : K) • R.actBase γ (R.periodPowersBasis.repr b j)) •
          R.periodPowersBasis j)) =
      if j = i then ((R.chi γ ^ j : Kˣ) : K) • R.actBase γ (R.periodPowersBasis.repr b j)
      else 0 := fun j ↦ by
    rw [Finsupp.applyAddHom_apply, map_smul, R.periodPowersBasis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]; split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hi, map_zero, smul_zero]

/-- **Full-ring invariants `B^Γ = K`**: every `Γ`-invariant element of `B` lies in `K`. -/
theorem TateVanishingPeriodRing.invariants_periodRing_eq_base
    (R : TateVanishingPeriodRing K Γ B₀ B) (b : B) (hb : ∀ γ : Γ, R.act γ b = b) :
    b ∈ Set.range (algebraMap K B) := by
  have hzero : ∀ i : ℤ, i ≠ 0 → R.periodPowersBasis.repr b i = 0 := fun i hi ↦
    R.invariants_twist_eq_zero (-i) (neg_ne_zero.mpr hi) _ fun γ ↦ by
      have hmul := congrArg (fun x : B₀ ↦ ((R.chi γ ^ (-i) : Kˣ) : K) • x)
        (hb γ ▸ (R.repr_act_apply γ b i).symm)
      rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul] at hmul; exact hmul
  obtain ⟨c, hc⟩ := R.invariants_zero (R.periodPowersBasis.repr b 0) fun γ ↦ by
    simpa [hb γ] using (R.repr_act_apply γ b 0).symm
  refine ⟨c, ?_⟩
  rw [← basis_repr_sum R.periodPowersBasis b, Finset.sum_eq_single 0
    (fun i _ hi ↦ by rw [hzero i hi, zero_smul])
    (fun h0 ↦ by rw [Finsupp.notMem_support_iff.mp h0, zero_smul]),
    ← hc, R.periodPowersBasis_apply 0, zpow_zero, Units.val_one, Algebra.smul_def, mul_one,
    ← IsScalarTower.algebraMap_apply K B₀ B]

/-- **Graded Tate vanishing**: for `i ≠ 0`, `B₀ · t^i` has no non-zero `Γ`-invariants. -/
theorem TateVanishingPeriodRing.graded_invariants_eq_zero (R : TateVanishingPeriodRing K Γ B₀ B)
    {i : ℤ} (hi : i ≠ 0) (x : B₀)
    (hx : ∀ γ : Γ, R.act γ (x • ((R.period ^ i : Bˣ) : B)) = x • ((R.period ^ i : Bˣ) : B)) :
    x = 0 := by
  obtain ⟨c, hc⟩ := R.invariants_periodRing_eq_base _ hx
  have hcoord := congrArg (fun z ↦ R.periodPowersBasis.repr z i) hc.symm
  rw [← R.periodPowersBasis_apply i, map_smul, R.periodPowersBasis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, show algebraMap K B c =
      algebraMap K B₀ c • R.periodPowersBasis 0 by
    rw [R.periodPowersBasis_apply 0, zpow_zero, Units.val_one, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply K B₀ B], map_smul, R.periodPowersBasis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_of_ne hi, smul_zero] at hcoord; exact hcoord

/-- Every Tate-vanishing period ring has an infinite-order cyclotomic character `χ`. -/
theorem TateVanishingPeriodRing.chi_infinite_order (R : TateVanishingPeriodRing K Γ B₀ B) :
    ∀ n : ℤ, n ≠ 0 → ∃ γ : Γ, R.chi γ ^ n ≠ 1 := fun n hn ↦ by
  by_contra h; push Not at h
  exact one_ne_zero <| R.invariants_twist_eq_zero n hn (1 : B₀) fun γ ↦ by
    rw [map_one, h γ, Units.val_one, one_smul]

end PeriodRings

section LaurentPeriodRing

/-- The `K`-algebra scaling endomorphism `T^n ↦ c^n · T^n` on `LaurentPolynomial K`. -/
@[expose] def laurentScaleHom (K : Type*) [Field K] (c : Kˣ) :
    LaurentPolynomial K →ₐ[K] LaurentPolynomial K :=
  AddMonoidAlgebra.lift K (LaurentPolynomial K) ℤ
    { toFun := fun n ↦ ((c ^ Multiplicative.toAdd n : Kˣ) : K) •
        LaurentPolynomial.T (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun m n ↦ by
        simp only [toAdd_mul, zpow_add, Units.val_mul, LaurentPolynomial.T_add,
          smul_mul_smul_comm] }

/-- Evaluation of `laurentScaleHom K c` on `T n`. -/
@[simp] theorem laurentScaleHom_T (K : Type*) [Field K] (c : Kˣ) (n : ℤ) :
    laurentScaleHom K c (LaurentPolynomial.T n) = ((c ^ n : Kˣ) : K) • LaurentPolynomial.T n := by
  change AddMonoidAlgebra.lift K (LaurentPolynomial K) ℤ _ (AddMonoidAlgebra.single n (1 : K)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

/-- Two `K`-algebra endomorphisms of `LaurentPolynomial K` agreeing on all `T n` are equal. -/
theorem laurentAlgHom_ext {K : Type*} [Field K]
    {φ₁ φ₂ : LaurentPolynomial K →ₐ[K] LaurentPolynomial K}
    (h : ∀ n : ℤ, φ₁ (LaurentPolynomial.T n) = φ₂ (LaurentPolynomial.T n)) : φ₁ = φ₂ := by
  apply AlgHom.ext; intro p
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n _ => rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, h n]

/-- Monoid homomorphism `Kˣ →* (K[T, T⁻¹] ≃ₐ[K] K[T, T⁻¹])` acting by `T^n ↦ c^n · T^n`. -/
@[expose] def laurentScaleEquiv (K : Type*) [Field K] :
    Kˣ →* (LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K) where
  toFun c := AlgEquiv.ofAlgHom (laurentScaleHom K c) (laurentScaleHom K c⁻¹)
    (laurentAlgHom_ext fun n ↦ by simp [smul_smul, inv_mul_cancel₀ (zpow_ne_zero n c.ne_zero)])
    (laurentAlgHom_ext fun n ↦ by simp [smul_smul, mul_inv_cancel₀ (zpow_ne_zero n c.ne_zero)])
  map_one' := AlgEquiv.ext fun p ↦ AlgHom.congr_fun
    (laurentAlgHom_ext (φ₁ := laurentScaleHom K 1) (φ₂ := AlgHom.id K _) fun n ↦ by simp) p
  map_mul' c₁ c₂ := AlgEquiv.ext fun p ↦ AlgHom.congr_fun
    (laurentAlgHom_ext (φ₁ := laurentScaleHom K (c₁ * c₂))
      (φ₂ := (laurentScaleHom K c₁).comp (laurentScaleHom K c₂)) fun n ↦ by
        simp [mul_zpow, smul_smul, mul_comm]) p

/-- Multiplicative homomorphism `n ↦ T^n` into `(LaurentPolynomial K)ˣ`. -/
@[expose] def laurentUnitTHom (K : Type*) [Field K] :
    Multiplicative ℤ →* (LaurentPolynomial K)ˣ where
  toFun n := ⟨LaurentPolynomial.T (Multiplicative.toAdd n),
    LaurentPolynomial.T (-Multiplicative.toAdd n),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  map_one' := Units.ext LaurentPolynomial.T_zero
  map_mul' _ _ := Units.ext (LaurentPolynomial.T_add _ _)

/-- **Unconditional Laurent period ring**: for any field `K` and infinite-order character
`χ : Γ →* Kˣ`, the pair `(K, K[T, T⁻¹])` is a `TateVanishingPeriodRing` with `γ · T = χ(γ) · T`.
This witnesses that `TateVanishingPeriodRing` is unconditionally non-vacuous. -/
@[expose] def laurentPeriodRing (K : Type*) [Field K] (Γ : Type*) [Group Γ] (χ : Γ →* Kˣ)
    (hχ : ∀ n : ℤ, n ≠ 0 → ∃ γ : Γ, χ γ ^ n ≠ 1) :
    TateVanishingPeriodRing K Γ K (LaurentPolynomial K) where
  chi := χ
  actBase := 1
  act := (laurentScaleEquiv K).comp χ
  act_algebraMap γ x := by
    change laurentScaleHom K (χ γ) (algebraMap K (LaurentPolynomial K) x) = _
    rw [AlgHom.commutes]; rfl
  period := laurentUnitTHom K (Multiplicative.ofAdd 1)
  act_period γ := by
    change laurentScaleHom K (χ γ) (LaurentPolynomial.T 1) = _
    rw [laurentScaleHom_T, zpow_one]; rfl
  periodPowersBasis := AddMonoidAlgebra.basis ℤ K
  periodPowersBasis_apply i := by
    have hpow : (laurentUnitTHom K (Multiplicative.ofAdd 1)) ^ i =
        laurentUnitTHom K (Multiplicative.ofAdd i) := by
      rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
    rw [hpow, AddMonoidAlgebra.basis_apply]; rfl
  invariants_zero x _ := ⟨x, rfl⟩
  invariants_twist_eq_zero i hi x hx := by
    obtain ⟨γ, hγ⟩ := hχ i hi
    have h1 := hx γ; simp only [MonoidHom.one_apply, AlgEquiv.one_apply, smul_eq_mul] at h1
    have hsub : (((χ γ ^ i : Kˣ) : K) - 1) * x = 0 := by linear_combination h1.symm
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h0 ↦ hγ (Units.ext h0))

/-- Cyclotomic doubling character `k ↦ 2^k` on `Multiplicative ℤ` over `ℚ`. -/
@[expose] def ratDoublingChi : Multiplicative ℤ →* ℚˣ :=
  zpowersHom ℚˣ (Units.mk0 2 (by norm_num))

/-- The doubling character `k ↦ 2^k` on `Multiplicative ℤ` has infinite order. -/
theorem ratDoublingChi_infinite_order :
    ∀ n : ℤ, n ≠ 0 → ∃ γ : Multiplicative ℤ, ratDoublingChi γ ^ n ≠ 1 := fun n hn ↦ by
  refine ⟨Multiplicative.ofAdd 1, fun h ↦ hn ?_⟩
  have hval : (2 : ℚ) ^ n = 1 := by
    simpa [ratDoublingChi, zpowersHom_apply] using congrArg Units.val h
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · linarith [one_lt_zpow₀ (a := (2 : ℚ)) (by norm_num) (neg_pos.mpr hlt),
      show (2 : ℚ) ^ (-n) = 1 by rw [zpow_neg, hval, inv_one]]
  · rfl
  · linarith [one_lt_zpow₀ (a := (2 : ℚ)) (by norm_num) hgt]

/-- **Assumption-free concrete period ring over `ℚ`**: `(ℚ, ℚ[T, T⁻¹])` with `Γ = Multiplicative ℤ`
and `χ(k) = 2^k`. -/
@[expose] def ratZPeriodRing :
    TateVanishingPeriodRing ℚ (Multiplicative ℤ) ℚ (LaurentPolynomial ℚ) :=
  laurentPeriodRing ℚ (Multiplicative ℤ) ratDoublingChi ratDoublingChi_infinite_order

end LaurentPeriodRing

/-! ### 2. Tate's Hodge–Tate Comparison Map and Fundamental Injectivity Theorem -/

section TateComparison

/-- Canonical `K`-linear inclusion `B₀ ⊗_K V →ₗ[K] B ⊗_K V` induced by `algebraMap B₀ B`. -/
@[expose] def baseToPeriodRing {K : Type*} [Field K] (B₀ B V : Type*) [Field B₀] [Algebra K B₀]
    [CommRing B] [Algebra K B] [Algebra B₀ B] [IsScalarTower K B₀ B]
    [AddCommGroup V] [Module K V] : (B₀ ⊗[K] V) →ₗ[K] (B ⊗[K] V) :=
  TensorProduct.map (IsScalarTower.toAlgHom K B₀ B).toLinearMap LinearMap.id

variable {K : Type*} [Field K] {Γ : Type*} [Group Γ]
variable {B₀ : Type*} [Field B₀] [Algebra K B₀]
variable {B : Type*} [CommRing B] [Algebra K B] [Algebra B₀ B] [IsScalarTower K B₀ B]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Semilinear diagonal `Γ`-action on `B₀ ⊗[K] V`: `γ · (b₀ ⊗ v) = (actBase γ b₀) ⊗ (ρ γ v)`. -/
@[expose] def baseChangeAct (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    Γ →* Module.End K (B₀ ⊗[K] V) where
  toFun γ := TensorProduct.map (R.actBase γ).toLinearMap (ρ γ)
  map_one' := TensorProduct.ext' fun _ _ ↦ by simp
  map_mul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [mul_apply_eq_comp]

/-- Semilinearity of `baseChangeAct R ρ γ` over `B₀`. -/
theorem baseChangeAct_smul (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V)
    (γ : Γ) (a : B₀) (x : B₀ ⊗[K] V) :
    baseChangeAct R ρ γ (a • x) = R.actBase γ a • baseChangeAct R ρ γ x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [baseChangeAct, TensorProduct.smul_tmul']
  | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Semilinear diagonal `Γ`-action on `B ⊗[K] V`: `γ · (b ⊗ v) = (act γ b) ⊗ (ρ γ v)`. -/
@[expose] def periodRingAct (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    Γ →* Module.End K (B ⊗[K] V) where
  toFun γ := TensorProduct.map (R.act γ).toLinearMap (ρ γ)
  map_one' := TensorProduct.ext' fun _ _ ↦ by simp
  map_mul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [mul_apply_eq_comp]

/-- Semilinearity of `periodRingAct R ρ γ` over `B`. -/
theorem periodRingAct_smul (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V)
    (γ : Γ) (a : B) (x : B ⊗[K] V) :
    periodRingAct R ρ γ (a • x) = R.act γ a • periodRingAct R ρ γ x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [periodRingAct, TensorProduct.smul_tmul']
  | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The **`i`-th Hodge–Tate graded piece** `D_HT^i(V) = (B₀(-i) ⊗_K V)^Γ ≤ B₀ ⊗_K V`:
elements on which `γ` acts by `χ(γ)^i`. -/
@[expose] def hodgeTatePiece (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V)
    (i : ℤ) : Submodule K (B₀ ⊗[K] V) where
  carrier := {x | ∀ γ : Γ, baseChangeAct R ρ γ x = ((R.chi γ ^ i : Kˣ) : K) • x}
  zero_mem' _ := by simp
  add_mem' hx hy γ := by rw [map_add, hx γ, hy γ, smul_add]
  smul_mem' _ _ hx γ := by rw [map_smul, hx γ, smul_comm]

/-- Compatibility of `baseToPeriodRing` with `B₀`-scalar multiplication. -/
theorem baseToPeriodRing_smul (a : B₀) (x : B₀ ⊗[K] V) :
    baseToPeriodRing B₀ B V (a • x) = algebraMap B₀ B a • baseToPeriodRing B₀ B V x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [baseToPeriodRing, TensorProduct.smul_tmul', Algebra.smul_def]
  | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Compatibility of `baseToPeriodRing` with the `Γ`-actions. -/
theorem periodRingAct_baseToPeriodRing (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) (γ : Γ) (x : B₀ ⊗[K] V) :
    periodRingAct R ρ γ (baseToPeriodRing B₀ B V x) =
      baseToPeriodRing B₀ B V (baseChangeAct R ρ γ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [periodRingAct, baseChangeAct, baseToPeriodRing, R.act_algebraMap]
  | add _ _ hx hy => simp [map_add, hx, hy]

/-- The **`B₀`-linear Hodge–Tate comparison map**
`α₀ : ⨁_{i ∈ ℤ} (B₀ ⊗_K D_HT^i(V)) →ₗ[B₀] B₀ ⊗_K V`, sending `b₀ ⊗ x ↦ b₀ • x`. -/
@[expose] def hodgeTateBaseComparison (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) :
    (⨁ i : ℤ, B₀ ⊗[K] hodgeTatePiece R ρ i) →ₗ[B₀] (B₀ ⊗[K] V) :=
  DirectSum.toModule B₀ ℤ (B₀ ⊗[K] V) fun i ↦
    TensorProduct.AlgebraTensorModule.lift
      ({ toFun := fun b₀ ↦ b₀ • (hodgeTatePiece R ρ i).subtype
         map_add' := fun a b ↦ LinearMap.ext fun x ↦ add_smul a b (x : B₀ ⊗[K] V)
         map_smul' := fun a b ↦ LinearMap.ext fun x ↦ mul_smul a b (x : B₀ ⊗[K] V) } :
        B₀ →ₗ[B₀] (hodgeTatePiece R ρ i →ₗ[K] B₀ ⊗[K] V))

/-- Action of `hodgeTateBaseComparison` on a direct summand `b₀ ⊗ₜ x`. -/
@[simp] theorem hodgeTateBaseComparison_lof_tmul (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) (i : ℤ) (b₀ : B₀) (x : hodgeTatePiece R ρ i) :
    hodgeTateBaseComparison R ρ (DirectSum.lof B₀ ℤ _ i (b₀ ⊗ₜ[K] x)) = b₀ • (x : B₀ ⊗[K] V) := by
  simp [hodgeTateBaseComparison]

/-- The **`B`-linear Hodge–Tate comparison map**
`α : ⨁_{i ∈ ℤ} (B ⊗_K D_HT^i(V)) →ₗ[B] B ⊗_K V`, sending `b ⊗ x ↦ (b · t^{-i}) • ι(x)`. -/
@[expose] def hodgeTateComparison (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) :
    (⨁ i : ℤ, B ⊗[K] hodgeTatePiece R ρ i) →ₗ[B] (B ⊗[K] V) :=
  DirectSum.toModule B ℤ (B ⊗[K] V) fun i ↦
    TensorProduct.AlgebraTensorModule.lift
      ({ toFun := fun b ↦
           ((Algebra.lsmul K B (B ⊗[K] V) (b * ((R.period ^ (-i) : Bˣ) : B))).restrictScalars
             K).comp ((baseToPeriodRing B₀ B V).comp (hodgeTatePiece R ρ i).subtype)
         map_add' := fun a b ↦ LinearMap.ext fun x ↦ by simp [add_mul]
         map_smul' := fun a b ↦ LinearMap.ext fun x ↦ by simp [smul_eq_mul, mul_assoc] } :
        B →ₗ[B] (hodgeTatePiece R ρ i →ₗ[K] B ⊗[K] V))

/-- Action of `hodgeTateComparison` on a direct summand `b ⊗ₜ x`. -/
@[simp] theorem hodgeTateComparison_lof_tmul (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) (i : ℤ) (b : B) (x : hodgeTatePiece R ρ i) :
    hodgeTateComparison R ρ (DirectSum.lof B ℤ _ i (b ⊗ₜ[K] x)) =
      (b * ((R.period ^ (-i) : Bˣ) : B)) • baseToPeriodRing B₀ B V x := by
  simp [hodgeTateComparison, Algebra.lsmul_coe, mul_smul]

/-- `Γ`-equivariance of `hodgeTateComparison`: `t^{-i}` converts the `χ^i`-eigenaction on
`hodgeTatePiece R ρ i` into `Γ`-invariance, intertwining `R.act γ ⊗ id` with `periodRingAct`. -/
theorem hodgeTateComparison_equivariant (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) (γ : Γ) (i : ℤ) (b : B) (x : hodgeTatePiece R ρ i) :
    periodRingAct R ρ γ (hodgeTateComparison R ρ (DirectSum.lof B ℤ _ i (b ⊗ₜ[K] x))) =
      hodgeTateComparison R ρ (DirectSum.lof B ℤ _ i ((R.act γ b) ⊗ₜ[K] x)) := by
  rw [hodgeTateComparison_lof_tmul, hodgeTateComparison_lof_tmul, periodRingAct_smul,
    periodRingAct_baseToPeriodRing, x.2 γ, map_smul, map_mul, R.act_period_zpow γ (-i),
    mul_smul_comm, smul_assoc, smul_comm ((R.chi γ ^ (-i) : Kˣ) : K) (R.act γ b * _),
    smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- **Tate's Linear Independence Lemma**: any family of elements in `B₀ ⊗_K V` lying in
`hodgeTatePiece R ρ (w j)` that is `K`-linearly independent within each weight fiber is
`B₀`-linearly independent over `B₀`. -/
theorem linearIndependent_of_hodgeTatePiece (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) {ι : Type*} (w : ι → ℤ) (v : ι → B₀ ⊗[K] V)
    (hw : ∀ j, v j ∈ hodgeTatePiece R ρ (w j))
    (hK : ∀ i : ℤ, LinearIndependent K (fun j : {j : ι // w j = i} ↦ v j.1)) :
    LinearIndependent B₀ v := by
  classical
  rw [linearIndependent_iff']
  have hmin : ∀ (n : ℕ) (s : Finset ι) (c : ι → B₀), s.card = n →
      (∀ j ∈ s, c j ≠ 0) → (∑ j ∈ s, c j • v j) = 0 → s = ∅ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s c hcard hcne hsum; by_contra hne
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hc0 := hcne j₀ hj₀
      let a : ι → B₀ := fun j ↦ (c j₀)⁻¹ * c j
      have ha0 : a j₀ = 1 := inv_mul_cancel₀ hc0
      have hasum : ∑ j ∈ s, a j • v j = 0 := by
        simpa [Finset.smul_sum, smul_smul, a] using congrArg ((c j₀)⁻¹ • ·) hsum
      have hact : ∀ (γ : Γ) (j : ι), j ∈ s →
          R.actBase γ (a j) = ((R.chi γ ^ (w j₀ - w j) : Kˣ) : K) • a j := fun γ ↦ by
        let d : ι → B₀ := fun j ↦
          ((R.chi γ ^ (w j - w j₀) : Kˣ) : K) • R.actBase γ (a j) - a j
        have hd_sum : ∑ j ∈ s.erase j₀, d j • v j = 0 := by
          have h1 : ∑ j ∈ s, (((R.chi γ ^ (w j - w j₀) : Kˣ) : K) • R.actBase γ (a j)) • v j =
              0 := by
            have hact0 := congrArg (fun x ↦ ((R.chi γ ^ (-w j₀) : Kˣ) : K) •
              baseChangeAct R ρ γ x) hasum
            simp only [map_sum, map_zero, smul_zero, Finset.smul_sum] at hact0
            rw [← hact0]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [baseChangeAct_smul, hw j γ,
              ← IsScalarTower.algebraMap_smul B₀ ((R.chi γ ^ w j : Kˣ) : K),
              ← IsScalarTower.algebraMap_smul B₀ ((R.chi γ ^ (-w j₀) : Kˣ) : K),
              ← IsScalarTower.algebraMap_smul B₀ ((R.chi γ ^ (w j - w j₀) : Kˣ) : K),
              smul_smul, smul_smul, smul_eq_mul]; congr 1
            rw [show algebraMap K B₀ ((R.chi γ ^ (w j - w j₀) : Kˣ) : K) =
              algebraMap K B₀ ((R.chi γ ^ (-w j₀) : Kˣ) : K) *
                algebraMap K B₀ ((R.chi γ ^ w j : Kˣ) : K) by
              rw [← map_mul, ← Units.val_mul, ← zpow_add, sub_eq_add_neg, add_comm]]; ring
          have hsub : ∑ j ∈ s, d j • v j = 0 := by
            rw [show ∑ j ∈ s, d j • v j =
                (∑ j ∈ s, (((R.chi γ ^ (w j - w j₀) : Kˣ) : K) • R.actBase γ (a j)) • v j) -
                ∑ j ∈ s, a j • v j by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact sub_smul (((R.chi γ ^ (w j - w j₀) : Kˣ) : K) • R.actBase γ (a j)) (a j) (v j),
              h1, hasum, sub_self]
          rwa [← Finset.add_sum_erase s _ hj₀, show d j₀ = 0 by simp [d, ha0], zero_smul,
            zero_add] at hsub
        let t := (s.erase j₀).filter fun j ↦ d j ≠ 0
        have ht_empty : t = ∅ := ih t.card
          (lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _))
            (hcard ▸ Finset.card_erase_lt_of_mem hj₀)) t d rfl
          (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (hd_sum ▸ Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnt ↦ by
            rw [not_not.mp fun h' ↦ hnt (Finset.mem_filter.mpr ⟨hj, h'⟩), zero_smul])
        intro j hj
        have hdj : d j = 0 := by
          by_cases hjj0 : j = j₀
          · subst hjj0; simp [d, ha0]
          · by_contra h'
            exact Finset.notMem_empty j (ht_empty ▸
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjj0, hj⟩, h'⟩)
        have hmul := congrArg (fun x : B₀ ↦ ((R.chi γ ^ (w j₀ - w j) : Kˣ) : K) • x)
          (sub_eq_zero.mp hdj)
        simp only [smul_smul, ← Units.val_mul, ← zpow_add] at hmul
        rwa [show w j₀ - w j + (w j - w j₀) = 0 by ring, zpow_zero, Units.val_one, one_smul] at hmul
      have hw_eq : ∀ j ∈ s, w j = w j₀ := fun j hj ↦ by
        by_contra h'
        exact mul_ne_zero (inv_ne_zero hc0) (hcne j hj)
          (R.invariants_twist_eq_zero (w j₀ - w j) (sub_ne_zero.mpr (Ne.symm h')) (a j)
            fun γ ↦ hact γ j hj)
      choose k hk using (fun j hj ↦ R.invariants_zero (a j) fun γ ↦ by
        simpa [hw_eq j hj] using hact γ j hj)
      let emb : {j // j ∈ s} ↪ {j : ι // w j = w j₀} :=
        ⟨fun j ↦ ⟨j.1, hw_eq j.1 j.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {j : ι // w j = w j₀} → ι) h)⟩
      let k' : {j : ι // w j = w j₀} → K := fun j ↦ if hj : j.1 ∈ s then k j.1 hj else 0
      have hKsum : ∑ j ∈ s.attach.map emb, k' j • v j.1 = 0 := by
        rw [Finset.sum_map, ← hasum, ← Finset.sum_attach s]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (if hj : j.1 ∈ s then k j.1 hj else 0) • v j.1 = a j.1 • v j.1
        rw [dite_eq_left j.2, ← IsScalarTower.algebraMap_smul B₀, hk j.1 j.2]
      have hkz := (linearIndependent_iff'.mp (hK (w j₀))) (s.attach.map emb) k' hKsum ⟨j₀, rfl⟩
        (Finset.mem_map.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach _ _, rfl⟩)
      have hk1 : algebraMap K B₀ (k' ⟨j₀, rfl⟩) = 1 := by
        change algebraMap K B₀ (if hj : j₀ ∈ s then k j₀ hj else 0) = 1
        rw [dite_eq_left hj₀, hk j₀ hj₀, ha0]
      rw [hkz, map_zero] at hk1; exact zero_ne_one hk1
  intro s g hsum j hj; by_contra hgj
  let t := s.filter fun i ↦ g i ≠ 0
  have ht : t = ∅ := hmin t.card t g rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2) <|
    hsum ▸ Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnt ↦ by
      rw [not_not.mp fun h' ↦ hnt (Finset.mem_filter.mpr ⟨hi, h'⟩), zero_smul]
  exact Finset.notMem_empty j (ht ▸ Finset.mem_filter.mpr ⟨hj, hgj⟩)

private theorem linearIndependent_submodule_val {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (p : Submodule R M) (b : Module.Basis ι R p) :
    LinearIndependent R (fun α : ι ↦ (b α : M)) :=
  b.linearIndependent.map' p.subtype (Submodule.ker_subtype p)

private theorem hodgeTateBaseComparison_injective_of_bases (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) {ι : ℤ → Type*}
    (e : ∀ i : ℤ, Module.Basis (ι i) K (hodgeTatePiece R ρ i)) :
    Function.Injective (hodgeTateBaseComparison R ρ) := by
  classical
  have hli : LinearIndependent B₀ (fun p : Σ i : ℤ, ι i ↦ (e p.1 p.2 : B₀ ⊗[K] V)) := by
    refine linearIndependent_of_hodgeTatePiece R ρ (ι := Σ i : ℤ, ι i) (fun p ↦ p.1)
      (fun p ↦ (e p.1 p.2 : B₀ ⊗[K] V)) (fun p ↦ (e p.1 p.2).2) fun i ↦ ?_
    let f : {p : Σ j : ℤ, ι j // p.1 = i} → ι i := fun p ↦ p.2 ▸ p.1.2
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨_, _⟩, rfl⟩ ⟨⟨_, _⟩, h2⟩ heq; cases h2
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
    rw [show (fun p : {p : Σ j : ℤ, ι j // p.1 = i} ↦ (e p.1.1 p.1.2 : B₀ ⊗[K] V)) =
      (fun α ↦ (e i α : B₀ ⊗[K] V)) ∘ f by funext ⟨⟨_, _⟩, hj⟩; cases hj; rfl]
    exact (linearIndependent_submodule_val (hodgeTatePiece R ρ i) (e i)).comp f hf_inj
  intro z₁ z₂ h; apply sub_eq_zero.mp
  have hz : hodgeTateBaseComparison R ρ (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  generalize z₁ - z₂ = z at hz ⊢
  let S : Finset (Σ i : ℤ, ι i) :=
    z.support.sigma fun i ↦ (((e i).baseChange B₀).repr (z i)).support
  let c : (Σ i : ℤ, ι i) → B₀ := fun p ↦ ((e p.1).baseChange B₀).repr (z p.1) p.2
  have hsum_eq : hodgeTateBaseComparison R ρ z = ∑ p ∈ S, c p • (e p.1 p.2 : B₀ ⊗[K] V) := by
    conv_lhs => rw [← DFinsupp.sum_single (f := z), DFinsupp.sum]
    rw [map_sum, Finset.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← basis_repr_sum ((e i).baseChange B₀) (z i)]
    change hodgeTateBaseComparison R ρ (DirectSum.lof B₀ ℤ _ i _) = _
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, map_smul, Module.Basis.baseChange_apply, hodgeTateBaseComparison_lof_tmul,
      one_smul]
  rw [hsum_eq] at hz; ext i; change z i = 0
  by_cases hi : i ∈ z.support
  · rw [← basis_repr_sum ((e i).baseChange B₀) (z i)]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hc0 : ((e i).baseChange B₀).repr (z i) α = 0 :=
      (linearIndependent_iff'.mp hli) S c hz ⟨i, α⟩ (Finset.mem_sigma.mpr ⟨hi, hα⟩)
    rw [hc0, zero_smul]
  · exact DFinsupp.notMem_support_iff.mp hi

/-- **Tate's Fundamental Injectivity Theorem (base field `B₀`)**: the `B₀`-linear comparison map
`hodgeTateBaseComparison R ρ` is always injective. -/
theorem hodgeTateBaseComparison_injective (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) : Function.Injective (hodgeTateBaseComparison R ρ) :=
  hodgeTateBaseComparison_injective_of_bases R ρ fun i ↦
    Module.Basis.ofVectorSpace K (hodgeTatePiece R ρ i)

private def periodProj (R : TateVanishingPeriodRing K Γ B₀ B) (k : ℤ) : B →ₗ[K] B₀ :=
  ((Finsupp.lapply k).comp R.periodPowersBasis.repr.toLinearMap).restrictScalars K

private theorem periodProj_mul_period_zpow (R : TateVanishingPeriodRing K Γ B₀ B)
    (k i : ℤ) (b : B) :
    periodProj R k (b * ((R.period ^ (-i) : Bˣ) : B)) = periodProj R (k + i) b := by
  conv_lhs => rw [← basis_repr_sum R.periodPowersBasis b]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ m, periodProj R k
      ((R.periodPowersBasis.repr b m • R.periodPowersBasis m) * ((R.period ^ (-i) : Bˣ) : B)) =
      if m = k + i then R.periodPowersBasis.repr b m else 0 := fun m ↦ by
    rw [smul_mul_assoc, R.periodPowersBasis_apply m, ← Units.val_mul, ← zpow_add, ← sub_eq_add_neg,
      ← R.periodPowersBasis_apply (m - i)]
    change R.periodPowersBasis.repr
      (R.periodPowersBasis.repr b m • R.periodPowersBasis (m - i)) k = _
    rw [map_smul, R.periodPowersBasis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hm : m = k + i
    · subst hm; simp
    · have hne : m - i ≠ k := fun h ↦ hm (by omega)
      rw [ite_eq_right hne, ite_eq_right hm, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hk).symm

private def shiftSlice (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) (k : ℤ) :
    (⨁ i : ℤ, B ⊗[K] hodgeTatePiece R ρ i) →ₗ[K] (⨁ i : ℤ, B₀ ⊗[K] hodgeTatePiece R ρ i) :=
  DirectSum.toModule K ℤ _ fun i ↦
    (DirectSum.lof K ℤ (fun j ↦ B₀ ⊗[K] hodgeTatePiece R ρ j) i).comp
      (TensorProduct.map (periodProj R (k + i)) LinearMap.id)

private theorem periodProj_hodgeTateComparison (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) (k : ℤ) (z : ⨁ i : ℤ, B ⊗[K] hodgeTatePiece R ρ i) :
    TensorProduct.map (periodProj R k) LinearMap.id (hodgeTateComparison R ρ z) =
      hodgeTateBaseComparison R ρ (shiftSlice R ρ k z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    induction y using TensorProduct.inductionOn with
    | tmul b x =>
      have hr : shiftSlice R ρ k (DirectSum.of _ i (b ⊗ₜ[K] x)) =
          DirectSum.lof B₀ ℤ _ i (periodProj R (k + i) b ⊗ₜ[K] x) := by
        change shiftSlice R ρ k (DirectSum.lof K ℤ _ i (b ⊗ₜ[K] x)) = _
        rw [shiftSlice, DirectSum.toModule_lof]; rfl
      rw [hr]; change TensorProduct.map (periodProj R k) LinearMap.id
        (hodgeTateComparison R ρ (DirectSum.lof B ℤ _ i (b ⊗ₜ[K] x))) = _
      rw [hodgeTateComparison_lof_tmul, hodgeTateBaseComparison_lof_tmul]
      generalize (x : B₀ ⊗[K] V) = u
      induction u using TensorProduct.inductionOn with
      | tmul b₀ v =>
        change TensorProduct.map (periodProj R k) LinearMap.id
          (((b * ((R.period ^ (-i) : Bˣ) : B)) * algebraMap B₀ B b₀) ⊗ₜ[K] v) =
          (periodProj R (k + i) b * b₀) ⊗ₜ[K] v
        rw [TensorProduct.map_tmul, LinearMap.id_apply, mul_comm _ (algebraMap B₀ B b₀),
          ← Algebra.smul_def, show periodProj R k (b₀ • (b * ((R.period ^ (-i) : Bˣ) : B))) =
            b₀ * periodProj R k (b * ((R.period ^ (-i) : Bˣ) : B)) by
              change R.periodPowersBasis.repr (b₀ • _) k = _
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl,
          periodProj_mul_period_zpow, mul_comm]
      | add _ _ hu₁ hu₂ => rw [map_add, smul_add, map_add, smul_add, hu₁, hu₂]
    | add _ _ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | add _ _ hz₁ hz₂ => simp [map_add, hz₁, hz₂]

/-- **Tate's Fundamental Injectivity Theorem (graded period ring `B = B₀[t, t⁻¹]`)**: the
`B`-linear comparison map `hodgeTateComparison R ρ` is always injective. -/
theorem hodgeTateComparison_injective (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) : Function.Injective (hodgeTateComparison R ρ) := by
  intro z₁ z₂ h; apply sub_eq_zero.mp
  have hz : hodgeTateComparison R ρ (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  generalize z₁ - z₂ = z at hz ⊢
  have hslice : ∀ k : ℤ, shiftSlice R ρ k z = 0 := fun k ↦
    hodgeTateBaseComparison_injective R ρ <| by
      rw [← periodProj_hodgeTateComparison, hz, map_zero, map_zero]
  ext i; change z i = 0
  have hproj : ∀ m : ℤ, TensorProduct.map (periodProj R m) LinearMap.id (z i) = 0 := fun m ↦ by
    have h := congrArg (fun u : ⨁ j : ℤ, B₀ ⊗[K] hodgeTatePiece R ρ j ↦ u i) (hslice (m - i))
    have hcomp : ∀ u : ⨁ j : ℤ, B ⊗[K] hodgeTatePiece R ρ j,
        (shiftSlice R ρ (m - i) u) i = TensorProduct.map (periodProj R m) LinearMap.id (u i) := by
      intro u; induction u using DirectSum.induction_on with
      | zero => simp
      | of j y =>
        rw [show shiftSlice R ρ (m - i) (DirectSum.of _ j y) =
            DirectSum.of _ j (TensorProduct.map (periodProj R (m - i + j)) LinearMap.id y) by
            change shiftSlice R ρ (m - i) (DirectSum.lof K ℤ _ j y) = _
            rw [shiftSlice, DirectSum.toModule_lof]; rfl]
        by_cases hji : j = i
        · subst hji; simp [DirectSum.of_eq_same]
        · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)]
      | add _ _ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
    rwa [hcomp z] at h
  let e := Module.Basis.ofVectorSpace K (hodgeTatePiece R ρ i)
  rw [← basis_repr_sum (e.baseChange B) (z i)]; refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hcoef : (e.baseChange B).repr (z i) α = 0 := by
    apply R.periodPowersBasis.repr.injective; ext m
    have hpm : ((e.baseChange B₀).repr (TensorProduct.map (periodProj R m) LinearMap.id (z i))) α =
        R.periodPowersBasis.repr ((e.baseChange B).repr (z i) α) m := by
      generalize z i = y; induction y using TensorProduct.inductionOn with
      | tmul b x =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, Module.Basis.baseChange_repr_tmul,
          Module.Basis.baseChange_repr_tmul]
        change e.repr x α • R.periodPowersBasis.repr b m =
          R.periodPowersBasis.repr (e.repr x α • b) m
        rw [← IsScalarTower.algebraMap_smul B₀ (e.repr x α) b, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
      | add _ _ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    rw [← hpm, hproj m, map_zero, Finsupp.zero_apply, map_zero, Finsupp.zero_apply]
  rw [hcoef, zero_smul]

private theorem finiteDimensional_baseChange {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] : FiniteDimensional B₀ (B₀ ⊗[K] W) :=
  Module.Finite.of_basis ((Module.finBasis K W).baseChange B₀)

private theorem finrank_baseChange_eq {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] : Module.finrank B₀ (B₀ ⊗[K] W) = Module.finrank K W := by
  rw [Module.finrank_eq_card_basis ((Module.finBasis K W).baseChange B₀), Fintype.card_fin]

private theorem lmk_injective (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V)
    (s : Finset ℤ) :
    Function.Injective
      (DirectSum.lmk B₀ ℤ (fun j ↦ B₀ ⊗[K] hodgeTatePiece R ρ j) s) := by
  classical
  intro x y h; funext i
  have hi := congrArg (fun z : ⨁ j : ℤ, B₀ ⊗[K] hodgeTatePiece R ρ j ↦ z i.1) h
  rw [DirectSum.lmk, DFinsupp.lmk_apply, DFinsupp.lmk_apply] at hi
  simpa [i.2] using hi

/-- For finite-dimensional `V`, every `hodgeTatePiece R ρ i` is finite-dimensional and
`∑_{i ∈ s} dim_K(D_HT^i(V)) ≤ dim_K V`. -/
theorem sum_finrank_hodgeTatePiece_le [FiniteDimensional K V]
    (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) (s : Finset ℤ) :
    (∀ i, FiniteDimensional K (hodgeTatePiece R ρ i)) ∧
      ∑ i ∈ s, Module.finrank K (hodgeTatePiece R ρ i) ≤ Module.finrank K V := by
  classical
  have _ : FiniteDimensional B₀ (B₀ ⊗[K] V) := finiteDimensional_baseChange (K := K) (B₀ := B₀)
  have hfin_piece : ∀ i : ℤ, FiniteDimensional K (hodgeTatePiece R ρ i) := fun i ↦ by
    have _ : FiniteDimensional B₀ (B₀ ⊗[K] hodgeTatePiece R ρ i) :=
      Module.Finite.of_injective ((hodgeTateBaseComparison R ρ).comp
          (DirectSum.lof B₀ ℤ (fun j ↦ B₀ ⊗[K] hodgeTatePiece R ρ j) i))
        ((hodgeTateBaseComparison_injective R ρ).comp (DFinsupp.single_injective (i := i)))
    let e := Module.Basis.ofVectorSpace K (hodgeTatePiece R ρ i)
    have _ : Finite (Module.Basis.ofVectorSpaceIndex K (hodgeTatePiece R ρ i)) :=
      Module.Finite.finite_basis (e.baseChange B₀)
    exact Module.Finite.of_basis e
  refine ⟨hfin_piece, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective (f := (hodgeTateBaseComparison R ρ).comp
      (DirectSum.lmk B₀ ℤ (fun j ↦ B₀ ⊗[K] hodgeTatePiece R ρ j) s))
    ((hodgeTateBaseComparison_injective R ρ).comp (lmk_injective R ρ s))
  rw [Module.finrank_pi_fintype, finrank_baseChange_eq (K := K) (B₀ := B₀)] at hle
  rw [← Finset.sum_attach s]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans_le hle
  have _ := hfin_piece i.1
  exact finrank_baseChange_eq (K := K) (B₀ := B₀) (W := hodgeTatePiece R ρ i.1)

/-- The `i`-th **Hodge–Tate number** `h_i(V) = dim_K(D_HT^i(V))` of a `Γ`-representation. -/
@[expose] def hodgeTateNum (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V)
    (i : ℤ) : ℕ := Module.finrank K (hodgeTatePiece R ρ i)

/-- **Finiteness of Hodge–Tate support**: finitely many `hodgeTatePiece R ρ i` are non-zero. -/
theorem hodgeTateSupport_finite [FiniteDimensional K V]
    (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    Set.Finite {i : ℤ | hodgeTatePiece R ρ i ≠ ⊥} := by
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K V + 1)
  have ⟨hfin, hle⟩ := sum_finrank_hodgeTatePiece_le R ρ s
  have hcard_le : s.card ≤ ∑ i ∈ s, Module.finrank K (hodgeTatePiece R ρ i) := by
    simpa using Finset.sum_le_sum (f := fun _ ↦ (1 : ℕ)) fun i hi ↦ by
      have _ := hfin i
      exact Nat.pos_of_ne_zero fun h0 ↦ hs_sub hi (Submodule.finrank_eq_zero.mp h0)
  omega

/-- Finite support `Finset ℤ` of non-zero Hodge–Tate pieces of `ρ`. -/
@[expose] def hodgeTateSupport [FiniteDimensional K V] (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) : Finset ℤ := (hodgeTateSupport_finite R ρ).toFinset

/-- **Tate's dimension inequality**: `∑_i h_i(V) ≤ dim_K V`. -/
theorem sum_hodgeTateNum_le_finrank [FiniteDimensional K V]
    (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    ∑ i ∈ hodgeTateSupport R ρ, hodgeTateNum R ρ i ≤ Module.finrank K V :=
  (sum_finrank_hodgeTatePiece_le R ρ (hodgeTateSupport R ρ)).2

/-- `ρ` is **Hodge–Tate** (with respect to `R`) if `∑_i dim_K(D_HT^i(V)) = dim_K V`. -/
@[expose] def IsHodgeTateRep [FiniteDimensional K V] (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) : Prop :=
  ∑ i ∈ hodgeTateSupport R ρ, hodgeTateNum R ρ i = Module.finrank K V

/-- The **Hodge–Tate weight multiset** of a finite-dimensional `Γ`-representation. -/
@[expose] def hodgeTateRepWeights [FiniteDimensional K V] (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) : Multiset ℤ :=
  ∑ i ∈ hodgeTateSupport R ρ, Multiset.replicate (hodgeTateNum R ρ i) i

/-- Multiplicity of `i` in `hodgeTateRepWeights R ρ` equals `hodgeTateNum R ρ i`. -/
theorem count_hodgeTateRepWeights [FiniteDimensional K V] (R : TateVanishingPeriodRing K Γ B₀ B)
    (ρ : Γ →* Module.End K V) (i : ℤ) :
    Multiset.count i (hodgeTateRepWeights R ρ) = hodgeTateNum R ρ i := by
  classical
  rw [hodgeTateRepWeights, show Multiset.count i _ = Multiset.countAddMonoidHom i _ from rfl,
    map_sum]
  simp only [Multiset.coe_countAddMonoidHom, Multiset.count_replicate, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [hodgeTateNum, not_not.mp fun hne ↦ hi ((hodgeTateSupport_finite R ρ).mem_toFinset.mpr hne),
      finrank_bot]

/-- `IsHodgeTateRep R ρ` iff `hodgeTateBaseComparison R ρ` is bijective. -/
theorem isHodgeTateRep_iff_bijective_baseComparison [FiniteDimensional K V]
    (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    IsHodgeTateRep R ρ ↔ Function.Bijective (hodgeTateBaseComparison R ρ) := by
  classical
  have _ : FiniteDimensional B₀ (B₀ ⊗[K] V) := finiteDimensional_baseChange (K := K) (B₀ := B₀)
  have hfin_piece := (sum_finrank_hodgeTatePiece_le R ρ (hodgeTateSupport R ρ)).1
  have hzero_out : ∀ i ∉ hodgeTateSupport R ρ, ∀ z : B₀ ⊗[K] hodgeTatePiece R ρ i, z = 0 :=
    fun i hi z ↦ by
      have hbot : hodgeTatePiece R ρ i = ⊥ :=
        not_not.mp fun hne ↦ hi ((hodgeTateSupport_finite R ρ).mem_toFinset.mpr hne)
      induction z using TensorProduct.inductionOn with
      | tmul _ u =>
        rw [show u = 0 from Subtype.ext (show (u : B₀ ⊗[K] V) ∈ (⊥ : Submodule K _) from
          hbot ▸ u.2), TensorProduct.tmul_zero]
      | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  let equivSum : (∀ i : hodgeTateSupport R ρ, B₀ ⊗[K] hodgeTatePiece R ρ i.1) ≃ₗ[B₀]
      (⨁ i : ℤ, B₀ ⊗[K] hodgeTatePiece R ρ i) :=
    LinearEquiv.ofBijective (DirectSum.lmk B₀ ℤ _ (hodgeTateSupport R ρ))
      ⟨lmk_injective R ρ _, fun z ↦ ⟨fun i ↦ z i.1, by
        ext i; by_cases hi : i ∈ hodgeTateSupport R ρ
        · rw [DirectSum.lmk, DFinsupp.lmk_apply]; simp [hi]
        · exact (hzero_out i hi _).trans (hzero_out i hi _).symm⟩⟩
  let f := (hodgeTateBaseComparison R ρ).comp equivSum.toLinearMap
  have _ : ∀ i : hodgeTateSupport R ρ, FiniteDimensional B₀ (B₀ ⊗[K] hodgeTatePiece R ρ i.1) :=
    fun i ↦ by
      have _ := hfin_piece i.1
      exact finiteDimensional_baseChange (K := K) (B₀ := B₀) (W := hodgeTatePiece R ρ i.1)
  have hrank_dom : Module.finrank B₀
      (∀ i : hodgeTateSupport R ρ, B₀ ⊗[K] hodgeTatePiece R ρ i.1) =
      ∑ i ∈ hodgeTateSupport R ρ, hodgeTateNum R ρ i := by
    rw [Module.finrank_pi_fintype, ← Finset.sum_attach (hodgeTateSupport R ρ)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have _ := hfin_piece i.1
      exact finrank_baseChange_eq (K := K) (B₀ := B₀) (W := hodgeTatePiece R ρ i.1)
  have hfinj : Function.Injective f :=
    (hodgeTateBaseComparison_injective R ρ).comp equivSum.injective
  rw [show Function.Bijective (hodgeTateBaseComparison R ρ) ↔ Function.Bijective f from
      ⟨fun hb ↦ hb.comp equivSum.bijective, fun hb ↦
        ⟨hodgeTateBaseComparison_injective R ρ, fun y ↦ let ⟨x, hx⟩ := hb.2 y; ⟨equivSum x, hx⟩⟩⟩,
    IsHodgeTateRep, ← hrank_dom, ← finrank_baseChange_eq (K := K) (B₀ := B₀) (W := V)]
  exact ⟨fun hr ↦ ⟨hfinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hfinj⟩,
    fun hb ↦ (LinearEquiv.ofBijective f hb).finrank_eq⟩

/-- **Tate's Equivalence**: `IsHodgeTateRep R ρ` is equivalent to bijectivity (and equivalently
surjectivity) of the full `B`-linear comparison map `hodgeTateComparison R ρ`. -/
theorem isHodgeTateRep_iff_bijective_comparison [FiniteDimensional K V]
    (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    IsHodgeTateRep R ρ ↔ Function.Bijective (hodgeTateComparison R ρ) := by
  rw [isHodgeTateRep_iff_bijective_baseComparison]
  refine ⟨fun hbij ↦ ⟨hodgeTateComparison_injective R ρ, fun y ↦ ?_⟩,
    fun hbij ↦ ⟨hodgeTateBaseComparison_injective R ρ, fun y ↦ ?_⟩⟩
  · induction y using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      obtain ⟨z₁, hz₁⟩ := h₁; obtain ⟨z₂, hz₂⟩ := h₂; exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
    | tmul b v =>
      rw [← basis_repr_sum R.periodPowersBasis b, TensorProduct.sum_tmul]
      have hterm : ∀ m : ℤ, ∃ z, hodgeTateComparison R ρ z =
          (R.periodPowersBasis.repr b m • R.periodPowersBasis m) ⊗ₜ[K] v := fun m ↦ by
        obtain ⟨u, hu⟩ := hbij.2 (R.periodPowersBasis.repr b m ⊗ₜ[K] v)
        let liftM : (⨁ i : ℤ, B₀ ⊗[K] hodgeTatePiece R ρ i) →ₗ[K]
            (⨁ i : ℤ, B ⊗[K] hodgeTatePiece R ρ i) :=
          DirectSum.toModule K ℤ _ fun i ↦ (DirectSum.lof K ℤ _ i).comp (TensorProduct.map
            ((Algebra.lsmul K K B ((R.period ^ (m + i) : Bˣ) : B)).comp
              (IsScalarTower.toAlgHom K B₀ B).toLinearMap) LinearMap.id)
        refine ⟨liftM u, ?_⟩
        have hcalc : ∀ w, hodgeTateComparison R ρ (liftM w) = ((R.period ^ m : Bˣ) : B) •
            baseToPeriodRing B₀ B V (hodgeTateBaseComparison R ρ w) := fun w ↦ by
          induction w using DirectSum.induction_on with
          | zero => simp
          | of i t =>
            induction t using TensorProduct.inductionOn with
            | tmul a x =>
              rw [show liftM (DirectSum.of _ i (a ⊗ₜ[K] x)) = DirectSum.lof B ℤ _ i
                    ((((R.period ^ (m + i) : Bˣ) : B) * algebraMap B₀ B a) ⊗ₜ[K] x) by
                  change liftM (DirectSum.lof K ℤ _ i (a ⊗ₜ[K] x)) = _
                  rw [DirectSum.toModule_lof]; rfl]
              change _ = ((R.period ^ m : Bˣ) : B) • baseToPeriodRing B₀ B V
                (hodgeTateBaseComparison R ρ (DirectSum.lof B₀ ℤ _ i (a ⊗ₜ[K] x)))
              rw [hodgeTateComparison_lof_tmul, hodgeTateBaseComparison_lof_tmul,
                baseToPeriodRing_smul, smul_smul,
                mul_comm ((R.period ^ (m + i) : Bˣ) : B) (algebraMap B₀ B a), mul_assoc,
                ← Units.val_mul, ← zpow_add, add_neg_cancel_right, mul_comm (algebraMap B₀ B a)]
            | add _ _ ht₁ ht₂ => simp [map_add, smul_add, ht₁, ht₂]
          | add _ _ hw₁ hw₂ => simp [map_add, smul_add, hw₁, hw₂]
        rw [hcalc u, hu, R.periodPowersBasis_apply m]
        change ((R.period ^ m : Bˣ) : B) •
            (algebraMap B₀ B (R.periodPowersBasis.repr b m) ⊗ₜ[K] v) =
          (R.periodPowersBasis.repr b m • ((R.period ^ m : Bˣ) : B)) ⊗ₜ[K] v
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, ← Algebra.smul_def]
      choose z hz using hterm
      exact ⟨∑ m ∈ (R.periodPowersBasis.repr b).support, z m, by
        rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ hz m⟩
  · obtain ⟨z, hz⟩ := hbij.2 (baseToPeriodRing B₀ B V y)
    refine ⟨shiftSlice R ρ 0 z, ?_⟩
    rw [← periodProj_hodgeTateComparison, hz]; clear hz z
    induction y using TensorProduct.inductionOn with
    | tmul a v =>
      change (periodProj R 0 (algebraMap B₀ B a)) ⊗ₜ[K] v = a ⊗ₜ[K] v
      rw [show periodProj R 0 (algebraMap B₀ B a) = a by
        change R.periodPowersBasis.repr (algebraMap B₀ B a) 0 = a
        rw [show algebraMap B₀ B a = a • R.periodPowersBasis 0 by
            rw [R.periodPowersBasis_apply 0, zpow_zero, Units.val_one, Algebra.smul_def, mul_one]]
        simp [smul_eq_mul]]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Surjectivity of `hodgeTateComparison R ρ` is equivalent to `IsHodgeTateRep R ρ`. -/
theorem isHodgeTateRep_iff_surjective_comparison [FiniteDimensional K V]
    (R : TateVanishingPeriodRing K Γ B₀ B) (ρ : Γ →* Module.End K V) :
    IsHodgeTateRep R ρ ↔ Function.Surjective (hodgeTateComparison R ρ) :=
  (isHodgeTateRep_iff_bijective_comparison R ρ).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨hodgeTateComparison_injective R ρ, h⟩⟩

end TateComparison

/-! ### 3. Sen's Criterion for Hodge–Tate Modules (`[CharZero K]`) -/

section SenCriterion

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- A Sen module `M` is **Hodge–Tate** if `V = ⨆ i : ℤ, ker(Θ - i · id)`. -/
@[expose] def SenModule.IsHodgeTate (M : SenModule K V) : Prop :=
  (⨆ i : ℤ, M.senEigenspace (i : K)) = ⊤

/-- The `i`-th **Sen Hodge–Tate number** `dim_K ker(Θ - i · id)` of a Sen module. -/
@[expose] def SenModule.senHodgeTateNum (M : SenModule K V) (i : ℤ) : ℕ :=
  Module.finrank K (M.senEigenspace (i : K))

/-- Over a char-0 field, a finite-dimensional Sen module has finitely many integer eigenvalues. -/
theorem SenModule.senHodgeTateSupport_finite [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) : Set.Finite {i : ℤ | M.senEigenspace (i : K) ≠ ⊥} :=
  (Module.End.finite_hasEigenvalue M.op).preimage Int.cast_injective.injOn

/-- The **Hodge–Tate weight multiset** `hodgeTateWeights M : Multiset ℤ`. -/
@[expose] def SenModule.hodgeTateWeights [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) : Multiset ℤ :=
  ∑ i ∈ M.senHodgeTateSupport_finite.toFinset, Multiset.replicate (M.senHodgeTateNum i) i

/-- Multiplicity of `i : ℤ` in `M.hodgeTateWeights` is `dim_K ker(Θ - i · id)`. -/
theorem SenModule.count_hodgeTateWeights [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) (i : ℤ) :
    Multiset.count i M.hodgeTateWeights = M.senHodgeTateNum i := by
  classical
  rw [SenModule.hodgeTateWeights,
    show Multiset.count i _ = Multiset.countAddMonoidHom i _ from rfl, map_sum]
  simp only [Multiset.coe_countAddMonoidHom, Multiset.count_replicate, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [SenModule.senHodgeTateNum, not_not.mp fun hne ↦
      hi (M.senHodgeTateSupport_finite.mem_toFinset.mpr hne), finrank_bot]

/-- Over char 0, `IsHodgeTate` is equivalent to internal direct sum of integer eigenspaces. -/
theorem SenModule.isHodgeTate_iff_isInternal [CharZero K] (M : SenModule K V) :
    M.IsHodgeTate ↔ DirectSum.IsInternal (fun i : ℤ ↦ M.senEigenspace (i : K)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, SenModule.IsHodgeTate]
  exact ⟨fun h ↦ ⟨(Module.End.eigenspaces_iSupIndep M.op).comp Int.cast_injective, h⟩, fun h ↦ h.2⟩

private theorem card_hodgeTateWeights_eq_finrank_iSup [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) :
    M.hodgeTateWeights.card =
      Module.finrank K (⨆ i : ℤ, M.senEigenspace (i : K) : Submodule K V) := by
  classical
  set s := M.senHodgeTateSupport_finite.toFinset
  have hind : iSupIndep (fun i : ℤ ↦ M.senEigenspace (i : K)) :=
    (Module.End.eigenspaces_iSupIndep M.op).comp Int.cast_injective
  have hfin_sum : ∀ t : Finset ℤ,
      ∑ i ∈ t, Module.finrank K (M.senEigenspace (i : K)) =
        Module.finrank K (⨆ i ∈ t, M.senEigenspace (i : K) : Submodule K V) := fun t ↦ by
    induction t using Finset.induction with
    | empty => rw [Finset.sum_empty, show (⨆ i ∈ (∅ : Finset ℤ), M.senEigenspace (i : K)) = ⊥ by
        simp, finrank_bot]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.iSup_insert, ih]
      have hdisj : Disjoint (M.senEigenspace (a : K)) (⨆ i ∈ t, M.senEigenspace (i : K)) := by
        simpa using hind.disjoint_biSup (x := a) (y := (t : Set ℤ)) (by simpa using ha)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (M.senEigenspace (a : K))
        (⨆ i ∈ t, M.senEigenspace (i : K))
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd; exact hadd.symm
  have hsup_eq : (⨆ i ∈ s, M.senEigenspace (i : K)) = ⨆ i : ℤ, M.senEigenspace (i : K) :=
    le_antisymm (iSup_le fun i ↦ iSup_le fun _ ↦ le_iSup (fun j : ℤ ↦ M.senEigenspace (j : K)) i)
      (iSup_le fun i ↦ by
        by_cases hi : i ∈ s
        · exact le_iSup₂ (f := fun j (_ : j ∈ s) ↦ M.senEigenspace (j : K)) i hi
        · rw [not_not.mp fun hne ↦ hi (M.senHodgeTateSupport_finite.mem_toFinset.mpr hne)]
          exact bot_le)
  rw [show M.hodgeTateWeights.card = ∑ i ∈ s, Module.finrank K (M.senEigenspace (i : K)) by
    simp [SenModule.hodgeTateWeights, SenModule.senHodgeTateNum, s], hfin_sum s, hsup_eq]

/-- Total number of Hodge–Tate weights is always bounded by `dim_K V`. -/
theorem SenModule.card_hodgeTateWeights_le [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) : M.hodgeTateWeights.card ≤ Module.finrank K V := by
  rw [card_hodgeTateWeights_eq_finrank_iSup]; exact Submodule.finrank_le _

/-- **Sen's Criterion (diagonalizability form)**: a Sen module `M` is Hodge–Tate iff `M` is
diagonalizable and every eigenvalue of `Θ` lies in `ℤ`. -/
theorem SenModule.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues (M : SenModule K V) :
    M.IsHodgeTate ↔
      M.IsSenDiagonalizable ∧ ∀ μ : K, M.op.HasEigenvalue μ → ∃ i : ℤ, (i : K) = μ := by
  refine ⟨fun hHT ↦ ⟨?_, fun μ hμ ↦ ?_⟩, fun ⟨hdiag, hint⟩ ↦ ?_⟩
  · rw [M.isSenDiagonalizable_iff, eq_top_iff, ← hHT]
    exact iSup_le fun i ↦ le_iSup (fun μ : K ↦ M.senEigenspace μ) (i : K)
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hμ; by_contra hnot
    have hdisj : Disjoint (M.senEigenspace μ) (⨆ i : ℤ, M.senEigenspace (i : K)) :=
      (Module.End.eigenspaces_iSupIndep M.op μ).mono_right (iSup_le fun i ↦
        le_iSup₂ (f := fun ν _ ↦ M.senEigenspace ν) (i : K) fun heq ↦ hnot ⟨i, heq⟩)
    rw [hHT, disjoint_top] at hdisj
    exact hv0 (by have : v ∈ M.senEigenspace μ := hv; rwa [hdisj] at this)
  · rw [SenModule.IsHodgeTate, eq_top_iff, ← M.isSenDiagonalizable_iff.mp hdiag]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : M.op.HasEigenvalue μ
    · obtain ⟨i, rfl⟩ := hint μ hμ; exact le_iSup (fun j : ℤ ↦ M.senEigenspace (j : K)) i
    · rw [not_not.mp ((M.hasEigenvalue_iff_senEigenspace_ne_bot μ).not.mp hμ)]; exact bot_le

/-- **Sen's Criterion (textbook semisimple + split integer form)**: `M` is Hodge–Tate iff
`Θ` is semisimple, `P_Θ` splits over `K`, and every eigenvalue lies in `ℤ`. -/
theorem SenModule.isHodgeTate_iff_isSenSemisimple_and_splits_int [FiniteDimensional K V]
    (M : SenModule K V) :
    M.IsHodgeTate ↔ M.IsSenSemisimple ∧ M.senPoly.Splits ∧
      ∀ μ : K, M.op.HasEigenvalue μ → ∃ i : ℤ, (i : K) = μ := by
  rw [M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues,
    M.isSenDiagonalizable_iff_isSenSemisimple_and_splits, and_assoc]

/-- **Sen's Criterion (squarefree integer polynomial form)**: over a char-0 field `K`, `M` is
Hodge–Tate iff `Θ` is annihilated by `∏ i ∈ S, (X - C (i : K))` for some `S : Finset ℤ`. -/
theorem SenModule.isHodgeTate_iff_exists_int_squarefree_annihilator [CharZero K]
    [FiniteDimensional K V] (M : SenModule K V) :
    M.IsHodgeTate ↔ ∃ S : Finset ℤ, Polynomial.aeval M.op (∏ i ∈ S, (X - C (i : K))) = 0 := by
  classical
  refine ⟨fun hHT ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · set S : Finset ℤ := M.senHodgeTateSupport_finite.toFinset
    have hle : ⊤ ≤ LinearMap.ker (Polynomial.aeval M.op (∏ i ∈ S, (X - C (i : K)))) := by
      rw [← hHT]; refine iSup_le fun i x hx ↦ ?_; rw [LinearMap.mem_ker]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hiS : i ∈ S := M.senHodgeTateSupport_finite.mem_toFinset.mpr fun hbot ↦
          hx0 (by rwa [hbot] at hx)
        have hc : Commute (Polynomial.aeval M.op (X - C (i : K)))
            (Polynomial.aeval M.op (∏ j ∈ S.erase i, (X - C (j : K)))) :=
          (Commute.all _ _).map (Polynomial.aeval M.op)
        rw [← Finset.mul_prod_erase _ _ hiS, map_mul, hc.eq, mul_apply_eq_comp,
          show Polynomial.aeval M.op (X - C (i : K)) x = 0 by
            simp [(M.mem_senEigenspace_iff (i : K) x).mp hx, Int.cast_smul_eq_zsmul], map_zero]
    exact ⟨S, LinearMap.ext fun v ↦ LinearMap.mem_ker.mp (hle Submodule.mem_top)⟩
  · rw [M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues]
    refine ⟨M.isSenDiagonalizable_iff_exists_squarefree_split_annihilator.mpr
      ⟨S.image (Int.cast : ℤ → K), by
        rwa [Finset.prod_image fun _ _ _ _ h ↦ Int.cast_injective h]⟩, fun μ hμ ↦ ?_⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hμ
    have heval : Polynomial.eval μ (∏ i ∈ S, (X - C (i : K))) = 0 := by
      have h0 := LinearMap.congr_fun hS v
      rw [Module.End.aeval_apply_of_mem_apply_eq_smul ((M.mem_senEigenspace_iff μ v).mp hv),
        LinearMap.zero_apply, smul_eq_zero] at h0
      exact h0.resolve_right hv0
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
    obtain ⟨i, _, hi⟩ := heval; exact ⟨i, (sub_eq_zero.mp (by simpa using hi)).symm⟩

/-- **Sen's Criterion (dimension count)**: `M.IsHodgeTate ↔ M.hodgeTateWeights.card = dim V`. -/
theorem SenModule.isHodgeTate_iff_card_hodgeTateWeights_eq [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) : M.IsHodgeTate ↔ M.hodgeTateWeights.card = Module.finrank K V := by
  rw [card_hodgeTateWeights_eq_finrank_iSup, SenModule.IsHodgeTate]
  exact ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq h⟩

/-- Sen polynomial factors over Hodge–Tate weights: `P_Θ(X) = ∏_{w ∈ weights M} (X - C (w : K))`. -/
theorem SenModule.IsHodgeTate.senPoly_eq_prod_hodgeTateWeights [CharZero K] [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsHodgeTate) :
    M.senPoly = (M.hodgeTateWeights.map fun w : ℤ ↦ (X - C (w : K))).prod := by
  classical
  obtain ⟨hdiag, hint⟩ := M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues.mp h
  set s := M.senHodgeTateSupport_finite.toFinset
  have hpoly := hdiag.senPoly_eq_prod_pow_finrank (s := s.image (Int.cast : ℤ → K)) fun μ hμ ↦ by
    obtain ⟨i, rfl⟩ := hint μ hμ
    exact Finset.mem_image.mpr ⟨i, M.senHodgeTateSupport_finite.mem_toFinset.mpr hμ, rfl⟩
  rw [hpoly, Finset.prod_image fun _ _ _ _ heq ↦ Int.cast_injective heq, SenModule.hodgeTateWeights,
    show (∑ i ∈ s, Multiset.replicate (M.senHodgeTateNum i) i).map (fun w : ℤ ↦ X - C (w : K)) =
      ∑ i ∈ s, Multiset.replicate (M.senHodgeTateNum i) (X - C (i : K)) by
        rw [show Multiset.map (fun w : ℤ ↦ X - C (w : K)) _ =
          Multiset.mapAddMonoidHom (fun w : ℤ ↦ X - C (w : K)) _ from rfl, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Multiset.map_replicate _ _ _, Multiset.prod_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Multiset.prod_replicate, SenModule.senHodgeTateNum]

/-- For a Hodge–Tate Sen module, the roots of `P_Θ` are the cast Hodge–Tate weights. -/
theorem SenModule.IsHodgeTate.roots_senPoly [CharZero K] [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsHodgeTate) :
    M.senPoly.roots = M.hodgeTateWeights.map (Int.cast : ℤ → K) := by
  rw [h.senPoly_eq_prod_hodgeTateWeights]
  have hmap : (M.hodgeTateWeights.map fun w : ℤ ↦ X - C (w : K)) =
      (M.hodgeTateWeights.map (Int.cast : ℤ → K)).map fun a : K ↦ X - C a := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Trace–weight sum identity**: `senTrace M` equals the sum of the Hodge–Tate weights. -/
theorem SenModule.IsHodgeTate.senTrace_eq_sum_hodgeTateWeights [CharZero K] [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsHodgeTate) :
    M.senTrace = (M.hodgeTateWeights.map (Int.cast : ℤ → K)).sum := by
  rw [M.senTrace_eq_sum_roots_of_splits
    (M.isHodgeTate_iff_isSenSemisimple_and_splits_int.mp h).2.1, h.roots_senPoly]

/-- **Determinant–weight product identity**: `senDet M` equals the product of the weights. -/
theorem SenModule.IsHodgeTate.senDet_eq_prod_hodgeTateWeights [CharZero K] [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsHodgeTate) :
    M.senDet = (M.hodgeTateWeights.map (Int.cast : ℤ → K)).prod := by
  rw [M.senDet_eq_prod_roots_of_splits
    (M.isHodgeTate_iff_isSenSemisimple_and_splits_int.mp h).2.1, h.roots_senPoly]

/-- `SenEquiv` preserves `IsHodgeTate`. -/
theorem SenEquiv.isHodgeTate_iff [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W} (e : SenEquiv M N) :
    M.IsHodgeTate ↔ N.IsHodgeTate := by
  rw [M.isHodgeTate_iff_isSenSemisimple_and_splits_int,
    N.isHodgeTate_iff_isSenSemisimple_and_splits_int, e.isSenSemisimple_iff, e.senPoly_eq]
  simp only [SenModule.hasEigenvalue_iff_isRoot_senPoly, e.senPoly_eq]

/-- `SenEquiv` preserves the Hodge–Tate weight multiset. -/
theorem SenEquiv.hodgeTateWeights_eq [CharZero K] [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W} (e : SenEquiv M N) :
    N.hodgeTateWeights = M.hodgeTateWeights :=
  Multiset.ext.mpr fun i ↦ by
    rw [N.count_hodgeTateWeights, M.count_hodgeTateWeights, SenModule.senHodgeTateNum,
      SenModule.senHodgeTateNum, e.finrank_senEigenspace_eq]

private theorem exists_int_eigenvector_basis [FiniteDimensional K V]
    {M : SenModule K V} (h : M.IsHodgeTate) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (w : Fin (Module.finrank K V) → ℤ),
      ∀ i, M.op (b i) = (w i : K) • b i := by
  obtain ⟨hdiag, hint⟩ := M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues.mp h
  obtain ⟨b, lam, hb⟩ := hdiag.exists_eigenvector_basis
  choose w hw using fun i ↦ hint (lam i) <|
    (M.hasEigenvalue_iff_senEigenspace_ne_bot (lam i)).mpr fun hbot ↦ b.ne_zero i <| by
      have hbi : b i ∈ M.senEigenspace (lam i) := (M.mem_senEigenspace_iff _ _).mpr (hb i)
      rwa [hbot] at hbi
  exact ⟨b, w, fun i ↦ by rw [hw i, hb i]⟩

/-- **Bridge between Tate's period-ring theory and Sen's operator theory**: if a `Γ`-representation
`ρ` is realized by a Sen module `M` along `R.chi` (`IsCyclotomicAction R.chi ρ M`), then `M` is
Hodge–Tate, `ρ` is Hodge–Tate for `R`, and their weight multisets coincide. -/
theorem isHodgeTateRep_of_isCyclotomicAction [CharZero K] [FiniteDimensional K V]
    {Γ : Type*} [Group Γ] {B₀ : Type*} [Field B₀] [Algebra K B₀]
    {B : Type*} [CommRing B] [Algebra K B] [Algebra B₀ B] [IsScalarTower K B₀ B]
    (R : TateVanishingPeriodRing K Γ B₀ B) {ρ : Γ →* Module.End K V} {M : SenModule K V}
    (hact : IsCyclotomicAction R.chi ρ M) :
    M.IsHodgeTate ∧ IsHodgeTateRep R ρ ∧ hodgeTateRepWeights R ρ = M.hodgeTateWeights := by
  classical
  have hMHT : M.IsHodgeTate := hact.1
  obtain ⟨b, w, hb⟩ := exists_int_eigenvector_basis hMHT
  have hρb : ∀ (k : Fin (Module.finrank K V)) (γ : Γ),
      ρ γ (b k) = ((R.chi γ ^ w k : Kˣ) : K) • b k := fun k γ ↦
    hact.2 (w k) (b k) ((M.mem_senEigenspace_iff _ _).mpr (hb k)) γ
  have hpiece_eq : ∀ i : ℤ, hodgeTatePiece R ρ i =
      (M.senEigenspace (i : K)).map (TensorProduct.mk K B₀ V 1) := fun i ↦ by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨v, hv, hvx⟩ γ ↦ ?_⟩
    · let bB₀ := b.baseChange B₀
      have hcoord : ∀ (k : Fin (Module.finrank K V)) (γ : Γ),
          R.actBase γ (bB₀.repr x k) = ((R.chi γ ^ (i - w k) : Kˣ) : K) • bB₀.repr x k := by
        intro k γ
        have hactx : baseChangeAct R ρ γ x = ∑ j : Fin (Module.finrank K V),
            (((R.chi γ ^ w j : Kˣ) : K) • R.actBase γ (bB₀.repr x j)) • bB₀ j := by
          conv_lhs => rw [← bB₀.sum_repr x]
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [baseChangeAct_smul, Module.Basis.baseChange_apply]
          change R.actBase γ (bB₀.repr x j) • (R.actBase γ 1 ⊗ₜ[K] ρ γ (b j)) = _
          rw [map_one, hρb j γ, TensorProduct.tmul_smul,
            ← IsScalarTower.algebraMap_smul B₀ ((R.chi γ ^ w j : Kˣ) : K), smul_comm,
            ← smul_assoc, Algebra.smul_def, ← Algebra.smul_def, IsScalarTower.algebraMap_smul]
        have h1 := congrArg (fun u ↦ bB₀.repr u k) ((hx γ).symm.trans hactx)
        rw [show bB₀.repr (((R.chi γ ^ i : Kˣ) : K) • x) k =
          ((R.chi γ ^ i : Kˣ) : K) • bB₀.repr x k by
            rw [← IsScalarTower.algebraMap_smul B₀, map_smul, Finsupp.smul_apply,
              IsScalarTower.algebraMap_smul]] at h1
        conv_rhs at h1 => rw [map_sum, ← Finsupp.applyAddHom_apply, map_sum]
        have hterm : ∀ j, Finsupp.applyAddHom k (bB₀.repr ((((R.chi γ ^ w j : Kˣ) : K) •
            R.actBase γ (bB₀.repr x j)) • bB₀ j)) =
            if j = k then ((R.chi γ ^ w j : Kˣ) : K) • R.actBase γ (bB₀.repr x j) else 0 :=
          fun j ↦ by
            rw [Finsupp.applyAddHom_apply, map_smul, bB₀.repr_self, Finsupp.smul_apply,
              Finsupp.single_apply]; split_ifs <;> simp
        simp_rw [hterm] at h1; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
        have hmul := congrArg (fun z : B₀ ↦ ((R.chi γ ^ (-w k) : Kˣ) : K) • z) h1
        simp only [smul_smul, ← Units.val_mul, ← zpow_add] at hmul
        rw [neg_add_cancel, zpow_zero, Units.val_one, one_smul, ← sub_eq_neg_add] at hmul
        exact hmul.symm
      have hzero : ∀ k, w k ≠ i → bB₀.repr x k = 0 := fun k hk ↦
        R.invariants_twist_eq_zero (i - w k) (sub_ne_zero.mpr hk.symm) _ (hcoord k)
      choose c hc using fun k ↦ (by
        by_cases hk : w k = i
        · exact R.invariants_zero _ fun γ ↦ by simpa [hk] using hcoord k γ
        · exact ⟨0, by rw [map_zero, hzero k hk]⟩ : ∃ c : K, algebraMap K B₀ c = bB₀.repr x k)
      refine ⟨∑ k : Fin (Module.finrank K V), c k • b k, Submodule.sum_mem _ fun k _ ↦ ?_, ?_⟩
      · by_cases hk : w k = i
        · exact Submodule.smul_mem _ _ ((M.mem_senEigenspace_iff _ _).mpr (by rw [← hk, hb k]))
        · have hc0 : c k = 0 := (algebraMap K B₀).injective (by rw [hc k, hzero k hk, map_zero])
          rw [hc0, zero_smul]; exact Submodule.zero_mem _
      · rw [← bB₀.sum_repr x, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Module.Basis.baseChange_apply]
        change (1 : B₀) ⊗ₜ[K] (c k • b k) = bB₀.repr x k • ((1 : B₀) ⊗ₜ[K] b k)
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul B₀, hc k]
    · rw [← hvx]; change R.actBase γ 1 ⊗ₜ[K] ρ γ v = ((R.chi γ ^ i : Kˣ) : K) • ((1 : B₀) ⊗ₜ[K] v)
      rw [map_one, hact.2 i v hv γ, TensorProduct.tmul_smul]
  have hinj : Function.Injective (TensorProduct.mk K B₀ V 1) := fun v₁ v₂ h ↦ by
    have heq := congrArg (b.baseChange B₀).repr
      (show (1 : B₀) ⊗ₜ[K] (v₁ - v₂) = 0 by rw [TensorProduct.tmul_sub, sub_eq_zero]; exact h)
    apply b.repr.injective; ext k
    have hk := congrArg (fun f : _ →₀ B₀ ↦ f k) heq
    rwa [Module.Basis.baseChange_repr_tmul, map_zero, Finsupp.zero_apply, Algebra.smul_def,
      mul_one, map_eq_zero_iff (algebraMap K B₀) (algebraMap K B₀).injective, map_sub,
      Finsupp.sub_apply, sub_eq_zero] at hk
  have hweights : hodgeTateRepWeights R ρ = M.hodgeTateWeights := Multiset.ext.mpr fun i ↦ by
    rw [count_hodgeTateRepWeights, M.count_hodgeTateWeights, hodgeTateNum, hpiece_eq i,
      SenModule.senHodgeTateNum,
      (Submodule.equivMapOfInjective (TensorProduct.mk K B₀ V 1) hinj _).finrank_eq]
  refine ⟨hMHT, ?_, hweights⟩
  rw [IsHodgeTateRep, show ∑ i ∈ hodgeTateSupport R ρ, hodgeTateNum R ρ i =
      (hodgeTateRepWeights R ρ).card by simp [hodgeTateRepWeights], hweights]
  exact M.isHodgeTate_iff_card_hodgeTateWeights_eq.mp hMHT

end SenCriterion

/-! ### 4. Closure Properties and Weight-Multiset Formulas -/

section Closure

variable {K : Type*} [Field K]
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Every `Θ`-invariant submodule of a Hodge–Tate Sen module is Hodge–Tate. -/
theorem SenModule.IsHodgeTate.restrict [FiniteDimensional K V] {M : SenModule K V}
    (h : M.IsHodgeTate) (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) :
    (M.restrict p hp).IsHodgeTate := by
  obtain ⟨hdiag, hint⟩ := M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues.mp h
  rw [(M.restrict p hp).isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues]
  refine ⟨hdiag.restrict p hp, fun μ hμ ↦ hint μ ?_⟩
  rw [SenModule.hasEigenvalue_iff_isRoot_senPoly, Polynomial.IsRoot.def,
    M.senPoly_eq_restrict_mul_quotient p hp, Polynomial.eval_mul,
    (SenModule.hasEigenvalue_iff_isRoot_senPoly _ μ).mp hμ, zero_mul]

/-- Every quotient of a Hodge–Tate Sen module by a `Θ`-invariant submodule is Hodge–Tate. -/
theorem SenModule.IsHodgeTate.quotient [FiniteDimensional K V] {M : SenModule K V}
    (h : M.IsHodgeTate) (p : Submodule K V) (hp : ∀ x ∈ p, M.op x ∈ p) :
    (M.quotient p hp).IsHodgeTate := by
  obtain ⟨hdiag, hint⟩ := M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues.mp h
  rw [(M.quotient p hp).isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues]
  refine ⟨hdiag.quotient p hp, fun μ hμ ↦ hint μ ?_⟩
  rw [SenModule.hasEigenvalue_iff_isRoot_senPoly, Polynomial.IsRoot.def,
    M.senPoly_eq_restrict_mul_quotient p hp, Polynomial.eval_mul,
    (SenModule.hasEigenvalue_iff_isRoot_senPoly _ μ).mp hμ, mul_zero]

/-- **Short exact sequence closure and additivity of Hodge–Tate weights**: if
`0 → M_U → M_V → M_Q → 0` is a short exact sequence of finite-dimensional Sen modules and `M_V`
is Hodge–Tate, then `M_U` and `M_Q` are Hodge–Tate and
`M_V.hodgeTateWeights = M_U.hodgeTateWeights + M_Q.hodgeTateWeights`. -/
theorem SenModule.IsHodgeTate.shortExact [CharZero K] [FiniteDimensional K U]
    [FiniteDimensional K V] [FiniteDimensional K W] {M_U : SenModule K U} {M_V : SenModule K V}
    {M_Q : SenModule K W} {f : SenHom M_U M_V} {g : SenHom M_V M_Q}
    (hex : SenModule.IsShortExact f g) (hV : M_V.IsHodgeTate) :
    M_U.IsHodgeTate ∧ M_Q.IsHodgeTate ∧
      M_V.hodgeTateWeights = M_U.hodgeTateWeights + M_Q.hodgeTateWeights := by
  rcases hex with ⟨hf_inj, hg_surj, hexact⟩
  have hinv : ∀ x ∈ LinearMap.range f.toLinearMap, M_V.op x ∈ LinearMap.range f.toLinearMap := by
    rintro _ ⟨u, rfl⟩; exact ⟨M_U.op u, f.map_op u⟩
  have hU : M_U.IsHodgeTate :=
    (SenEquiv.mk (M := M_U) (N := M_V.restrict _ hinv)
      (LinearEquiv.ofInjective f.toLinearMap hf_inj)
      (LinearMap.ext fun u ↦ Subtype.ext (f.map_op u))).isHodgeTate_iff.mpr (hV.restrict _ hinv)
  have hQ : M_Q.IsHodgeTate :=
    (SenEquiv.mk (M := M_V.quotient _ hinv) (N := M_Q)
      ((Submodule.quotEquivOfEq _ _ hexact).trans (g.toLinearMap.quotKerEquivOfSurjective hg_surj))
      (by ext v; exact g.map_op v)).isHodgeTate_iff.mp (hV.quotient _ hinv)
  refine ⟨hU, hQ, Multiset.map_injective (Int.cast_injective (α := K)) ?_⟩
  rw [← hV.roots_senPoly, SenModule.senPoly_of_shortExact ⟨hf_inj, hg_surj, hexact⟩,
    Polynomial.roots_mul (mul_ne_zero M_U.senPoly_monic.ne_zero M_Q.senPoly_monic.ne_zero),
    hU.roots_senPoly, hQ.roots_senPoly, Multiset.map_add]

/-- Direct sum closure: `(M.prod N).IsHodgeTate ↔ M.IsHodgeTate ∧ N.IsHodgeTate`. -/
theorem SenModule.isHodgeTate_prod_iff [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) :
    (M.prod N).IsHodgeTate ↔ M.IsHodgeTate ∧ N.IsHodgeTate := by
  rw [SenModule.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues,
    SenModule.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues,
    SenModule.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues,
    M.isSenDiagonalizable_prod_iff N]
  simp only [SenModule.hasEigenvalue_iff_isRoot_senPoly, M.senPoly_prod N, Polynomial.IsRoot.def,
    Polynomial.eval_mul, mul_eq_zero]
  exact ⟨fun ⟨⟨hM, hN⟩, h⟩ ↦ ⟨⟨hM, fun μ hμ ↦ h μ (Or.inl hμ)⟩, ⟨hN, fun μ hμ ↦ h μ (Or.inr hμ)⟩⟩,
    fun ⟨⟨hM, h1⟩, ⟨hN, h2⟩⟩ ↦ ⟨⟨hM, hN⟩, fun μ hμ ↦ hμ.elim (h1 μ) (h2 μ)⟩⟩

/-- Direct sum weight formula: `weights(V ⊕ W) = weights(V) + weights(W)`. -/
theorem SenModule.hodgeTateWeights_prod [CharZero K] [FiniteDimensional K V] [FiniteDimensional K W]
    (M : SenModule K V) (N : SenModule K W) :
    (M.prod N).hodgeTateWeights = M.hodgeTateWeights + N.hodgeTateWeights :=
  Multiset.ext.mpr fun i ↦ by
    rw [Multiset.count_add, (M.prod N).count_hodgeTateWeights, M.count_hodgeTateWeights,
      N.count_hodgeTateWeights, SenModule.senHodgeTateNum, SenModule.senHodgeTateNum,
      SenModule.senHodgeTateNum, M.finrank_senEigenspace_prod N]

/-- Tate twist closure: `(M.tateTwist m).IsHodgeTate ↔ M.IsHodgeTate`. -/
theorem SenModule.isHodgeTate_tateTwist_iff (M : SenModule K V) (m : ℤ) :
    (M.tateTwist m).IsHodgeTate ↔ M.IsHodgeTate := by
  have hsup : (⨆ i : ℤ, (M.tateTwist m).senEigenspace (i : K)) =
      ⨆ i : ℤ, M.senEigenspace (i : K) :=
    le_antisymm (iSup_le fun i ↦ by
      rw [M.senEigenspace_tateTwist, ← Int.cast_sub]
      exact le_iSup (fun j : ℤ ↦ M.senEigenspace (j : K)) (i - m))
      (iSup_le fun i ↦ by
        have h : M.senEigenspace (i : K) = (M.tateTwist m).senEigenspace ((i + m : ℤ) : K) := by
          rw [M.senEigenspace_tateTwist]; push_cast; rw [add_sub_cancel_right]
        rw [h]; exact le_iSup (fun j : ℤ ↦ (M.tateTwist m).senEigenspace (j : K)) (i + m))
  rw [SenModule.IsHodgeTate, SenModule.IsHodgeTate, hsup]

/-- Tate twist weight shift: `weights(V(m)) = (weights V).map (· + m)`. -/
theorem SenModule.hodgeTateWeights_tateTwist [CharZero K] [FiniteDimensional K V]
    (M : SenModule K V) (m : ℤ) :
    (M.tateTwist m).hodgeTateWeights = M.hodgeTateWeights.map (· + m) :=
  Multiset.ext.mpr fun i ↦ by
    have hmap := Multiset.count_map_eq_count' (· + m) M.hodgeTateWeights
      (fun _ _ h ↦ add_right_cancel h) (i - m)
    rw [sub_add_cancel] at hmap
    rw [hmap, (M.tateTwist m).count_hodgeTateWeights, M.count_hodgeTateWeights,
      SenModule.senHodgeTateNum, SenModule.senHodgeTateNum, M.senEigenspace_tateTwist, Int.cast_sub]

/-- Dual closure: `M.dual.IsHodgeTate ↔ M.IsHodgeTate`. -/
theorem SenModule.isHodgeTate_dual_iff [FiniteDimensional K V] (M : SenModule K V) :
    M.dual.IsHodgeTate ↔ M.IsHodgeTate := by
  have heig : ∀ μ : K, M.dual.op.HasEigenvalue (-μ) ↔ M.op.HasEigenvalue μ := fun μ ↦ by
    simp only [SenModule.hasEigenvalue_iff_senEigenspace_ne_bot, ne_eq,
      ← Submodule.finrank_eq_zero (R := K), M.finrank_senEigenspace_dual]
  rw [M.dual.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues,
    M.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues, M.isSenDiagonalizable_dual_iff]
  refine and_congr_right fun _ ↦ ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h (-μ) ((heig μ).mpr hμ); exact ⟨-i, by rw [Int.cast_neg, hi, neg_neg]⟩
  · obtain ⟨i, hi⟩ := h (-μ) ((heig (-μ)).mp (by rwa [neg_neg]))
    exact ⟨-i, by rw [Int.cast_neg, hi, neg_neg]⟩

/-- Dual weight negation: `weights(V*) = (weights V).map (-·)`. -/
theorem SenModule.hodgeTateWeights_dual [CharZero K] [FiniteDimensional K V] (M : SenModule K V) :
    M.dual.hodgeTateWeights = M.hodgeTateWeights.map (-·) :=
  Multiset.ext.mpr fun i ↦ by
    have hmap := Multiset.count_map_eq_count' (-·) M.hodgeTateWeights neg_injective (-i)
    rw [neg_neg] at hmap
    rw [hmap, M.dual.count_hodgeTateWeights, M.count_hodgeTateWeights, SenModule.senHodgeTateNum,
      SenModule.senHodgeTateNum]
    have hd := M.finrank_senEigenspace_dual ((-i : ℤ) : K)
    rw [Int.cast_neg, neg_neg, ← Int.cast_neg] at hd; exact hd

/-- Tensor product closure: tensor product of Hodge–Tate Sen modules is Hodge–Tate. -/
theorem SenModule.IsHodgeTate.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W} (hM : M.IsHodgeTate) (hN : N.IsHodgeTate) :
    (M.tensor N).IsHodgeTate := by
  obtain ⟨bV, wV, hbV⟩ := exists_int_eigenvector_basis hM
  obtain ⟨bW, wW, hbW⟩ := exists_int_eigenvector_basis hN
  rw [SenModule.IsHodgeTate, eq_top_iff, ← (bV.tensorProduct bW).span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (wV i + wW j) ?_
  rw [Module.Basis.tensorProduct_apply, Int.cast_add]
  exact M.tmul_mem_senEigenspace N ((M.mem_senEigenspace_iff _ _).mpr (hbV i))
    ((N.mem_senEigenspace_iff _ _).mpr (hbW j))

private theorem hodgeTateWeights_of_int_eigenvector_basis [CharZero K] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] {M : SenModule K V} (h : M.IsHodgeTate) (b : Module.Basis ι K V)
    (w : ι → ℤ) (hb : ∀ i, M.op (b i) = (w i : K) • b i) :
    M.hodgeTateWeights = Finset.univ.val.map w := by
  apply Multiset.map_injective (Int.cast_injective (α := K))
  rw [← h.roots_senPoly, M.senPoly_of_eigenvector_basis b (fun i ↦ (w i : K)) hb,
    Finset.prod_eq_multiset_prod,
    show (Finset.univ.val.map fun i ↦ X - C (w i : K)) =
      (Finset.univ.val.map fun i ↦ (w i : K)).map (fun a : K ↦ X - C a) by
        rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]; rfl

/-- **Tensor product weight convolution**:
`weights(V ⊗ W) = (weights V).bind (fun a ↦ (weights W).map (a + ·))`. -/
theorem SenModule.IsHodgeTate.hodgeTateWeights_tensor [CharZero K] [FiniteDimensional K V]
    [FiniteDimensional K W] {M : SenModule K V} {N : SenModule K W}
    (hM : M.IsHodgeTate) (hN : N.IsHodgeTate) :
    (M.tensor N).hodgeTateWeights =
      M.hodgeTateWeights.bind (fun a ↦ N.hodgeTateWeights.map (a + ·)) := by
  obtain ⟨bV, wV, hbV⟩ := exists_int_eigenvector_basis hM
  obtain ⟨bW, wW, hbW⟩ := exists_int_eigenvector_basis hN
  rw [hodgeTateWeights_of_int_eigenvector_basis (hM.tensor hN) (bV.tensorProduct bW)
      (fun ij ↦ wV ij.1 + wW ij.2) fun ⟨i, j⟩ ↦ by
        rw [Module.Basis.tensorProduct_apply, SenModule.tensor_op_tmul, hbV i, hbW j,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, Int.cast_add],
    hodgeTateWeights_of_int_eigenvector_basis hM bV wV hbV,
    hodgeTateWeights_of_int_eigenvector_basis hN bW wW hbW, Multiset.bind_map,
    show (Finset.univ : Finset (Fin (Module.finrank K V) × Fin (Module.finrank K W))).val =
      (Finset.univ : Finset (Fin (Module.finrank K V))).val ×ˢ
        (Finset.univ : Finset (Fin (Module.finrank K W))).val by
      rw [← Finset.product_val, Finset.univ_product_univ]]
  change ((Finset.univ : Finset (Fin (Module.finrank K V))).val.bind fun a ↦
      (Finset.univ : Finset (Fin (Module.finrank K W))).val.map (Prod.mk a)).map
      (fun ij ↦ wV ij.1 + wW ij.2) = _
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun i _ ↦ by rw [Multiset.map_map, Multiset.map_map]; rfl

/-- Internal Hom closure: `M.IsHodgeTate → N.IsHodgeTate → (M.hom N).IsHodgeTate`. -/
theorem SenModule.IsHodgeTate.hom [FiniteDimensional K V] [FiniteDimensional K W]
    {M : SenModule K V} {N : SenModule K W} (hM : M.IsHodgeTate) (hN : N.IsHodgeTate) :
    (M.hom N).IsHodgeTate :=
  (M.dualTensorHomSenEquiv N).isHodgeTate_iff.mp ((M.isHodgeTate_dual_iff.mpr hM).tensor hN)

/-- Internal Hom weight formula:
`weights(Hom(V, W)) = (weights V).map (-·) |>.bind (fun a ↦ (weights W).map (a + ·))`. -/
theorem SenModule.IsHodgeTate.hodgeTateWeights_hom [CharZero K] [FiniteDimensional K V]
    [FiniteDimensional K W] {M : SenModule K V} {N : SenModule K W}
    (hM : M.IsHodgeTate) (hN : N.IsHodgeTate) :
    (M.hom N).hodgeTateWeights =
      (M.hodgeTateWeights.map (-·)).bind (fun a ↦ N.hodgeTateWeights.map (a + ·)) := by
  rw [(M.dualTensorHomSenEquiv N).hodgeTateWeights_eq,
    (M.isHodgeTate_dual_iff.mpr hM).hodgeTateWeights_tensor hN, M.hodgeTateWeights_dual]

end Closure

/-! ### 5. Concrete Sharp Witnesses and Counterexamples over `ℚ` -/

section Witnesses

variable {K : Type*} [Field K]

/-- Every Tate twist module `K(m)` is Hodge–Tate. -/
theorem SenModule.isHodgeTate_tateModule (m : ℤ) : (SenModule.tateModule K m).IsHodgeTate := by
  rw [SenModule.IsHodgeTate, eq_top_iff]; intro x _
  exact Submodule.mem_iSup_of_mem m ((SenModule.mem_senEigenspace_iff _ _ _).mpr
    (by simp [SenModule.tateModule_op_apply]))

/-- The Hodge–Tate weight multiset of `K(m)` is `{m}`. -/
theorem SenModule.hodgeTateWeights_tateModule [CharZero K] (m : ℤ) :
    (SenModule.tateModule K m).hodgeTateWeights = {m} := by
  apply Multiset.map_injective (Int.cast_injective (α := K))
  rw [← (SenModule.isHodgeTate_tateModule (K := K) m).roots_senPoly,
    SenModule.senPoly_tateModule, Polynomial.roots_X_sub_C, Multiset.map_singleton]

/-- Every diagonal Sen module with integer entries `w : Fin n → ℤ` is Hodge–Tate. -/
theorem SenModule.isHodgeTate_diagonal_int {n : ℕ} (w : Fin n → ℤ) :
    (SenModule.diagonal K fun i ↦ (w i : K)).IsHodgeTate := by
  rw [SenModule.isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues]
  refine ⟨SenModule.isSenDiagonalizable_diagonal K _, fun μ hμ ↦ ?_⟩
  rw [SenModule.hasEigenvalue_iff_isRoot_senPoly, SenModule.senPoly_diagonal,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ; exact ⟨w i, (sub_eq_zero.mp (by simpa using hi)).symm⟩

/-- Hodge–Tate weights of `SenModule.diagonal K (fun i ↦ (w i : K))` are `Finset.univ.val.map w`. -/
theorem SenModule.hodgeTateWeights_diagonal_int [CharZero K] {n : ℕ} (w : Fin n → ℤ) :
    (SenModule.diagonal K fun i ↦ (w i : K)).hodgeTateWeights = Finset.univ.val.map w := by
  apply Multiset.map_injective (Int.cast_injective (α := K))
  rw [← (SenModule.isHodgeTate_diagonal_int (K := K) w).roots_senPoly,
    SenModule.senPoly_diagonal, Finset.prod_eq_multiset_prod,
    show (Finset.univ.val.map fun i ↦ X - C (w i : K)) =
      (Finset.univ.val.map fun i ↦ (w i : K)).map (fun a : K ↦ X - C a) by
        rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]; rfl

/-- Diagonal cyclotomic representation `γ ↦ diag(2^{k · w_i})` of `Multiplicative ℤ` on `ℚ^n`. -/
@[expose] def ratDiagCyclotomicRep {n : ℕ} (w : Fin n → ℤ) :
    Multiplicative ℤ →* Module.End ℚ (Fin n → ℚ) where
  toFun γ := Matrix.toLin' (Matrix.diagonal fun i ↦ ((ratDoublingChi γ ^ w i : ℚˣ) : ℚ))
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by simp
  map_mul' _ _ := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp [mul_apply_eq_comp, Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_zpow, mul_assoc]

/-- `ratDiagCyclotomicRep w` is Hodge–Tate for `ratZPeriodRing` with weights `w`. -/
theorem isHodgeTateRep_ratDiagCyclotomicRep {n : ℕ} (w : Fin n → ℤ) :
    IsHodgeTateRep ratZPeriodRing (ratDiagCyclotomicRep w) ∧
      hodgeTateRepWeights ratZPeriodRing (ratDiagCyclotomicRep w) = Finset.univ.val.map w := by
  have hact : IsCyclotomicAction ratZPeriodRing.chi (ratDiagCyclotomicRep w)
      (SenModule.diagonal ℚ fun i ↦ (w i : ℚ)) := by
    refine ⟨SenModule.isHodgeTate_diagonal_int (K := ℚ) w, fun j v hv γ ↦ ?_⟩
    rw [SenModule.mem_senEigenspace_iff] at hv; ext i
    have hvi : (w i : ℚ) * v i = (j : ℚ) * v i := by
      simpa [SenModule.diagonal_op_apply] using congrFun hv i
    simp only [ratDiagCyclotomicRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply,
      Matrix.mulVec_diagonal, ratZPeriodRing, laurentPeriodRing, Pi.smul_apply, smul_eq_mul]
    by_cases hv0 : v i = 0
    · simp [hv0]
    · rw [Int.cast_injective (mul_right_cancel₀ hv0 hvi)]
  have ⟨_, hrep, hweights⟩ := isHodgeTateRep_of_isCyclotomicAction ratZPeriodRing hact
  exact ⟨hrep, hweights.trans (SenModule.hodgeTateWeights_diagonal_int w)⟩

/-- Elliptic-curve Hodge–Tate weights `{0, 1}` over `ℚ` (period ring and Sen's criterion). -/
theorem isHodgeTate_diagonal_zero_one :
    (SenModule.diagonal ℚ ![(0 : ℚ), 1]).IsHodgeTate ∧
      (SenModule.diagonal ℚ ![(0 : ℚ), 1]).hodgeTateWeights = {0, 1} ∧
      IsHodgeTateRep ratZPeriodRing (ratDiagCyclotomicRep ![0, 1]) ∧
      hodgeTateRepWeights ratZPeriodRing (ratDiagCyclotomicRep ![0, 1]) = {0, 1} := by
  have h1 := SenModule.isHodgeTate_diagonal_int (K := ℚ) ![(0 : ℤ), 1]
  have h2 := SenModule.hodgeTateWeights_diagonal_int (K := ℚ) ![(0 : ℤ), 1]
  have ⟨h3, h4⟩ := isHodgeTateRep_ratDiagCyclotomicRep ![(0 : ℤ), 1]
  rw [show (fun i : Fin 2 ↦ ((![(0 : ℤ), 1] i : ℤ) : ℚ)) = ![(0 : ℚ), 1] by
    ext i; fin_cases i <;> rfl] at h1 h2
  exact ⟨h1, h2.trans (by decide), h3, h4.trans (by decide)⟩

/-- Regular 3-dimensional Hodge–Tate weights `{0, 1, 2}` and `{-1, 0, 1}` over `ℚ`. -/
theorem isHodgeTate_diagonal_regular_three :
    (SenModule.diagonal ℚ ![(0 : ℚ), 1, 2]).IsHodgeTate ∧
      (SenModule.diagonal ℚ ![(0 : ℚ), 1, 2]).hodgeTateWeights = {0, 1, 2} ∧
      (SenModule.diagonal ℚ ![(-1 : ℚ), 0, 1]).IsHodgeTate ∧
      (SenModule.diagonal ℚ ![(-1 : ℚ), 0, 1]).hodgeTateWeights = {-1, 0, 1} := by
  have h1 := SenModule.isHodgeTate_diagonal_int (K := ℚ) ![(0 : ℤ), 1, 2]
  have h2 := SenModule.hodgeTateWeights_diagonal_int (K := ℚ) ![(0 : ℤ), 1, 2]
  have h3 := SenModule.isHodgeTate_diagonal_int (K := ℚ) ![(-1 : ℤ), 0, 1]
  have h4 := SenModule.hodgeTateWeights_diagonal_int (K := ℚ) ![(-1 : ℤ), 0, 1]
  rw [show (fun i : Fin 3 ↦ ((![(0 : ℤ), 1, 2] i : ℤ) : ℚ)) = ![(0 : ℚ), 1, 2] by
    ext i; fin_cases i <;> rfl] at h1 h2
  rw [show (fun i : Fin 3 ↦ ((![(-1 : ℤ), 0, 1] i : ℤ) : ℚ)) = ![(-1 : ℚ), 0, 1] by
    ext i; fin_cases i <;> rfl] at h3 h4
  exact ⟨h1, h2.trans (by decide), h3, h4.trans (by decide)⟩

/-- **Sharp counterexample (non-integer eigenvalue `1/2`)**: diagonalizable yet not Hodge–Tate. -/
theorem counterexample_halfEigenvalue_not_isHodgeTate :
    (SenModule.diagonal ℚ ![(1 / 2 : ℚ)]).IsSenDiagonalizable ∧
      ¬ (SenModule.diagonal ℚ ![(1 / 2 : ℚ)]).IsHodgeTate := by
  refine ⟨SenModule.isSenDiagonalizable_diagonal ℚ _, fun hHT ↦ ?_⟩
  obtain ⟨_, hint⟩ :=
    (SenModule.diagonal ℚ ![(1 / 2 : ℚ)]).isHodgeTate_iff_isSenDiagonalizable_and_int_eigenvalues.mp
      hHT
  obtain ⟨i, hi⟩ := hint (1 / 2 : ℚ) <| by
    rw [SenModule.hasEigenvalue_iff_isRoot_senPoly, SenModule.senPoly_diagonal]
    simp [Polynomial.IsRoot.def]
  have h2 : (2 * i : ℤ) = 1 := by
    apply Int.cast_injective (α := ℚ); push_cast; rw [hi]; norm_num
  omega

/-- **Sharp counterexample (2D nilpotent Jordan block)**: `P_Θ = X²` has only integer root `0`,
yet strictly not Hodge–Tate (semisimplicity cannot be dropped from Sen's criterion). -/
theorem counterexample_jordanBlock2_not_isHodgeTate :
    (SenModule.jordanBlock2 ℚ).senPoly = X ^ 2 ∧
      (∀ μ : ℚ, (SenModule.jordanBlock2 ℚ).op.HasEigenvalue μ → ∃ i : ℤ, (i : ℚ) = μ) ∧
      ¬ (SenModule.jordanBlock2 ℚ).IsHodgeTate := by
  refine ⟨SenModule.senPoly_jordanBlock2 ℚ, fun μ hμ ↦ ?_, fun hHT ↦ ?_⟩
  · rw [SenModule.hasEigenvalue_iff_isRoot_senPoly, SenModule.senPoly_jordanBlock2,
      Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X, sq_eq_zero_iff] at hμ
    exact ⟨0, by simp [hμ]⟩
  · exact SenModule.jordanBlock2_not_isSenSemisimple ℚ
      ((SenModule.jordanBlock2 ℚ).isHodgeTate_iff_isSenSemisimple_and_splits_int.mp hHT).1

end Witnesses

end PaperLib.NumberTheory.LocalField.SenHodgeTate
