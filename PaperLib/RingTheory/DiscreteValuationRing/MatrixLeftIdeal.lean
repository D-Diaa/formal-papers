/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.HermiteNormalForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.Exact
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Quotient Dimension, Enumeration, and Local Euler Factor of Matrix Left Ideals

Building on the Morita row-submodule correspondence, upper-triangular Hermite normal form
classification, and reduced-norm valuation order (`Matrix.fullMatrixLeftIdealEquivHNF` and
`Matrix.fullMatrixLeftIdealNormOrd`), this module establishes the short exact sequence,
$k$-vector-space dimension, and cardinality formulas for uniformizer-power quotients
$R / (\varpi^n)$ over a discrete valuation ring, proves dimension and index formulas for
$M_2(R) / I$ and enumerates full left ideals of given norm order, and evaluates the local Euler
factor $((1 - t)(1 - q t))^{-1}$ with a specialization to $M_2(\mathbb{Z}_3)$, proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.IsDiscreteValuationRing.spanPowSuccIncl`,
  `PaperLib.IsDiscreteValuationRing.spanPowSuccProj`,
  `PaperLib.IsDiscreteValuationRing.residueFieldLinearEquivQuotientSpan`: short exact sequence
  maps for uniformizer-power quotients and canonical $R$-linear residue-field isomorphism.
- `PaperLib.Matrix.sndAxisLinearMap`, `PaperLib.Matrix.hnfQuotientFstProj`,
  `PaperLib.Matrix.hnfQuotientSndIncl`: Hermite normal form row quotient exact sequence maps.
- `PaperLib.Matrix.fullMatrixLeftIdealNormOrdEqEquiv`: canonical bijection between full left
  ideals of $M_2(R)$ of prescribed norm order and pairs $(b, z)$.

## Main results

- `PaperLib.IsDiscreteValuationRing.finiteDimensional_quotient_span_pow`,
  `PaperLib.IsDiscreteValuationRing.finrank_quotient_span_pow`,
  `PaperLib.IsDiscreteValuationRing.finite_quotient_span_pow`,
  `PaperLib.IsDiscreteValuationRing.natCard_quotient_span_pow`: finiteness, dimension, and
  cardinality of $R / (\varpi^n)$.
- `PaperLib.Matrix.finiteDimensional_quotient_restrictScalars_of_isFullMatrixLeftIdeal`,
  `PaperLib.Matrix.finrank_quotient_restrictScalars_of_isFullMatrixLeftIdeal`,
  `PaperLib.Matrix.finite_quotient_restrictScalars_of_isFullMatrixLeftIdeal`,
  `PaperLib.Matrix.natCard_quotient_restrictScalars_of_isFullMatrixLeftIdeal`,
  `PaperLib.Matrix.finite_fullMatrixLeftIdeal_normOrd_eq`,
  `PaperLib.Matrix.natCard_fullMatrixLeftIdeal_normOrd_eq`: finiteness, dimension, index, and
  enumeration formulas for full left ideals of $M_2(R)$.
- `PaperLib.Matrix.hasSum_localEulerFactor`, `PaperLib.Matrix.summable_localEulerFactor`,
  `PaperLib.Matrix.tsum_localEulerFactor`, `PaperLib.Matrix.tsum_localEulerFactor_of_lt_inv`,
  `PaperLib.Matrix.tsum_natCard_fullMatrixLeftIdeal_normOrd_eq`: local matrix-order Euler factor
  identities.
- `PaperLib.PadicInt.natCard_fullMatrixLeftIdeal_normOrd_one_three`,
  `PaperLib.PadicInt.natCard_quotient_of_normOrd_one_three`: concrete enumeration on
  $M_2(\mathbb{Z}_3)$.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Hermann, Paris No. VIII, Ch. I, §§4--7 & Ch. III,
  MR354618.
* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Publications of the Mathematical Society of Japan 11, Chapter 3 (§§3.2--3.3), MR314766.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. VI, §3 & Ch. VII, §4, ISBN 3-540-19371-5.

## Tags

discrete valuation ring, matrix left ideal, Hermite normal form, local Euler factor, padic integers
-/

public section

namespace PaperLib

section ExactHelpers

private lemma exact_restrictScalars {k R A B C : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup A] [Module R A] [Module k A] [IsScalarTower k R A]
    [AddCommGroup B] [Module R B] [Module k B] [IsScalarTower k R B]
    [AddCommGroup C] [Module R C] [Module k C] [IsScalarTower k R C]
    {ι : A →ₗ[R] B} {π : B →ₗ[R] C} (h : LinearMap.range ι = LinearMap.ker π) :
    Function.Exact (ι.restrictScalars k) (π.restrictScalars k) :=
  LinearMap.exact_iff.mpr (Submodule.ext fun x ↦ (SetLike.ext_iff.mp h x).symm)

private lemma natCard_eq_mul_of_exact {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {ι : A →ₗ[R] B} {π : B →ₗ[R] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : Function.Exact ι π) :
    Nat.card B = Nat.card A * Nat.card C := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker π),
    Nat.card_congr (hexact.linearEquivOfInjective hι).symm.toEquiv,
    Nat.card_congr (π.quotKerEquivOfSurjective hπ).toEquiv]

private lemma finite_of_exact {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {ι : A →ₗ[R] B} {π : B →ₗ[R] C}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : Function.Exact ι π)
    [Finite A] [Finite C] : Finite B := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_eq_mul_of_exact hι hπ hexact]
  exact mul_ne_zero (Nat.pos_iff_ne_zero.mp Nat.card_pos) (Nat.pos_iff_ne_zero.mp Nat.card_pos)

end ExactHelpers

section CommRingQuotients

variable {R : Type*} [CommRing R]

namespace IsDiscreteValuationRing

/-- For any $\varpi \in R$, the quotient $R / (\varpi^0) = R / (1)$ is a subsingleton. -/
scoped instance instSubsingletonQuotientSpanPowZero (ϖ : R) :
    Subsingleton (R ⧸ Ideal.span {ϖ ^ 0}) :=
  Submodule.Quotient.subsingleton_iff.mpr (by simp)

/-- The $R$-linear map $R / (\varpi) \to R / (\varpi^{n+1})$ given by multiplying by $\varpi^n$.
-/
@[expose]
def spanPowSuccIncl (ϖ : R) (n : ℕ) :
    (R ⧸ Ideal.span {ϖ}) →ₗ[R] (R ⧸ Ideal.span {ϖ ^ (n + 1)}) :=
  Submodule.liftQ (Ideal.span {ϖ})
    ((Ideal.span {ϖ ^ (n + 1)}).mkQ.comp (LinearMap.mulLeft R (ϖ ^ n))) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mulLeft_apply]
      rcases Ideal.mem_span_singleton.mp hx with ⟨q, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩

/-- Definitional unfolding of `PaperLib.IsDiscreteValuationRing.spanPowSuccIncl`. -/
lemma spanPowSuccIncl_def (ϖ : R) (n : ℕ) :
    spanPowSuccIncl ϖ n = Submodule.liftQ (Ideal.span {ϖ})
      ((Ideal.span {ϖ ^ (n + 1)}).mkQ.comp (LinearMap.mulLeft R (ϖ ^ n))) fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mulLeft_apply]
        rcases Ideal.mem_span_singleton.mp hx with ⟨q, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩ := rfl

/-- Evaluation of `PaperLib.IsDiscreteValuationRing.spanPowSuccIncl` on a quotient class. -/
@[simp, grind =] lemma spanPowSuccIncl_mk (ϖ : R) (n : ℕ) (x : R) :
    spanPowSuccIncl ϖ n (Ideal.Quotient.mk (Ideal.span {ϖ}) x) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ (n + 1)}) (ϖ ^ n * x) := rfl

/-- The canonical $R$-linear reduction map $R / (\varpi^{n+1}) \to R / (\varpi^n)$. -/
@[expose]
def spanPowSuccProj (ϖ : R) (n : ℕ) :
    (R ⧸ Ideal.span {ϖ ^ (n + 1)}) →ₗ[R] (R ⧸ Ideal.span {ϖ ^ n}) :=
  Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨ϖ, pow_succ ϖ n⟩)

/-- Definitional unfolding of `PaperLib.IsDiscreteValuationRing.spanPowSuccProj`. -/
lemma spanPowSuccProj_def (ϖ : R) (n : ℕ) :
    spanPowSuccProj ϖ n =
      Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr ⟨ϖ, pow_succ ϖ n⟩) := rfl

/-- Evaluation of `PaperLib.IsDiscreteValuationRing.spanPowSuccProj` on a quotient class. -/
@[simp, grind =] lemma spanPowSuccProj_mk (ϖ : R) (n : ℕ) (x : R) :
    spanPowSuccProj ϖ n (Ideal.Quotient.mk (Ideal.span {ϖ ^ (n + 1)}) x) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) x := rfl

/-- The canonical reduction map $R / (\varpi^{n+1}) \to R / (\varpi^n)$ is surjective. -/
theorem spanPowSuccProj_surjective (ϖ : R) (n : ℕ) : Function.Surjective (spanPowSuccProj ϖ n) :=
  fun y ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- Image of `PaperLib.IsDiscreteValuationRing.spanPowSuccIncl` equals the kernel of
`PaperLib.IsDiscreteValuationRing.spanPowSuccProj`. -/
theorem range_spanPowSuccIncl_eq_ker_spanPowSuccProj (ϖ : R) (n : ℕ) :
    LinearMap.range (spanPowSuccIncl ϖ n) = LinearMap.ker (spanPowSuccProj ϖ n) := by
  ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, spanPowSuccProj_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨Ideal.Quotient.mk _ q, hq ▸ rfl⟩⟩
  rintro ⟨z, hz⟩; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [spanPowSuccIncl_mk, Ideal.Quotient.eq] at hz
  rcases Ideal.mem_span_singleton.mp hz with ⟨t, ht⟩
  exact ⟨q - ϖ * t, by linear_combination -ht⟩

end IsDiscreteValuationRing

namespace Matrix

/-- The $R$-linear second-axis embedding $y \mapsto (0, y)$ into $R^2$. -/
@[expose]
def sndAxisLinearMap : R →ₗ[R] (Fin 2 → R) where
  toFun y := ![0, y]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `PaperLib.Matrix.sndAxisLinearMap`. -/
lemma sndAxisLinearMap_def : (sndAxisLinearMap : R → (Fin 2 → R)) = fun y ↦ ![0, y] := rfl

/-- Evaluation of `PaperLib.Matrix.sndAxisLinearMap`. -/
@[simp, grind =] lemma sndAxisLinearMap_apply (y : R) : sndAxisLinearMap y = ![0, y] := rfl

/-- First-coordinate $R$-linear map $R^2 / W_\varpi(a, b, z) \to R / (\varpi^a)$. -/
@[expose]
def hnfQuotientFstProj (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    ((Fin 2 → R) ⧸ _root_.Matrix.hnfRowSubmodule ϖ a b z) →ₗ[R] (R ⧸ Ideal.span {ϖ ^ a}) :=
  Submodule.liftQ (_root_.Matrix.hnfRowSubmodule ϖ a b z)
    ((Ideal.span {ϖ ^ a}).mkQ.comp (LinearMap.proj (R := R) (0 : Fin 2))) fun v hv ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← _root_.Matrix.fstProjIdeal_hnfRowSubmodule ϖ a b z,
        _root_.Matrix.fstProjIdeal_def]
      exact ⟨v, hv, rfl⟩

/-- Definitional unfolding of `PaperLib.Matrix.hnfQuotientFstProj`. -/
lemma hnfQuotientFstProj_def (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    hnfQuotientFstProj ϖ a b z = Submodule.liftQ (_root_.Matrix.hnfRowSubmodule ϖ a b z)
      ((Ideal.span {ϖ ^ a}).mkQ.comp (LinearMap.proj (R := R) (0 : Fin 2))) fun v hv ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, ← _root_.Matrix.fstProjIdeal_hnfRowSubmodule ϖ a b z,
          _root_.Matrix.fstProjIdeal_def]
        exact ⟨v, hv, rfl⟩ := rfl

/-- Evaluation of `PaperLib.Matrix.hnfQuotientFstProj` on a quotient class. -/
@[simp, grind =] lemma hnfQuotientFstProj_mk (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b})
    (v : Fin 2 → R) : hnfQuotientFstProj ϖ a b z (Submodule.Quotient.mk v) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ a}) (v 0) := rfl

/-- The first-coordinate projection $R^2 / W_\varpi(a, b, z) \to R / (\varpi^a)$ is surjective. -/
theorem hnfQuotientFstProj_surjective (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    Function.Surjective (hnfQuotientFstProj ϖ a b z) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Submodule.Quotient.mk ![x, 0], rfl⟩

end Matrix

end CommRingQuotients

section DomainQuotients

variable {R : Type*} [CommRing R] [IsDomain R]

namespace IsDiscreteValuationRing

/-- Over a domain $R$ with $\varpi \neq 0$, `PaperLib.IsDiscreteValuationRing.spanPowSuccIncl`
is injective. -/
theorem spanPowSuccIncl_injective {ϖ : R} (hϖ : ϖ ≠ 0) (n : ℕ) :
    Function.Injective (spanPowSuccIncl ϖ n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.mem_ker, spanPowSuccIncl_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
  rcases Ideal.mem_span_singleton.mp hy with ⟨q, hq⟩
  have hmul : ϖ ^ n * x = ϖ ^ n * (ϖ * q) := by linear_combination hq
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ (pow_ne_zero n hϖ) hmul⟩)

end IsDiscreteValuationRing

namespace Matrix

/-- Second-axis $R$-linear map $R / (\varpi^b) \to R^2 / W_\varpi(a, b, z)$ over a domain $R$. -/
@[expose]
def hnfQuotientSndIncl {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    (R ⧸ Ideal.span {ϖ ^ b}) →ₗ[R] ((Fin 2 → R) ⧸ _root_.Matrix.hnfRowSubmodule ϖ a b z) :=
  Submodule.liftQ (Ideal.span {ϖ ^ b})
    ((_root_.Matrix.hnfRowSubmodule ϖ a b z).mkQ.comp sndAxisLinearMap) fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, sndAxisLinearMap_apply, ← _root_.Matrix.mem_sndAxisIdeal_iff,
        _root_.Matrix.sndAxisIdeal_hnfRowSubmodule hϖ]
      exact hy

/-- Definitional unfolding of `PaperLib.Matrix.hnfQuotientSndIncl`. -/
lemma hnfQuotientSndIncl_def {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    hnfQuotientSndIncl hϖ a b z = Submodule.liftQ (Ideal.span {ϖ ^ b})
      ((_root_.Matrix.hnfRowSubmodule ϖ a b z).mkQ.comp sndAxisLinearMap) fun y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, sndAxisLinearMap_apply,
          ← _root_.Matrix.mem_sndAxisIdeal_iff, _root_.Matrix.sndAxisIdeal_hnfRowSubmodule hϖ]
        exact hy := rfl

/-- Evaluation of `PaperLib.Matrix.hnfQuotientSndIncl` on a quotient class. -/
@[simp, grind =] lemma hnfQuotientSndIncl_mk {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) (y : R) :
    hnfQuotientSndIncl hϖ a b z (Ideal.Quotient.mk (Ideal.span {ϖ ^ b}) y) =
      Submodule.Quotient.mk ![0, y] := rfl

/-- Over an integral domain $R$ with $\varpi \neq 0$, `PaperLib.Matrix.hnfQuotientSndIncl` is
injective. -/
theorem hnfQuotientSndIncl_injective {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    Function.Injective (hnfQuotientSndIncl hϖ a b z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [LinearMap.mem_ker, hnfQuotientSndIncl_mk, Submodule.Quotient.mk_eq_zero,
    ← _root_.Matrix.mem_sndAxisIdeal_iff, _root_.Matrix.sndAxisIdeal_hnfRowSubmodule hϖ] at hw
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hw

/-- For $\varpi \neq 0$, the image of `PaperLib.Matrix.hnfQuotientSndIncl` is the kernel of
`PaperLib.Matrix.hnfQuotientFstProj`. -/
theorem range_hnfQuotientSndIncl_eq_ker_hnfQuotientFstProj {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) :
    LinearMap.range (hnfQuotientSndIncl hϖ a b z) = LinearMap.ker (hnfQuotientFstProj ϖ a b z) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  ext w; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp only [LinearMap.mem_range, LinearMap.mem_ker, hnfQuotientFstProj_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨u, hu⟩; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hnfQuotientSndIncl_mk, Submodule.Quotient.eq] at hu
    have hv0 : (0 - v) 0 ∈
        _root_.Matrix.fstProjIdeal
          (_root_.Matrix.hnfRowSubmodule ϖ a b (Ideal.Quotient.mk _ r)) := by
      rw [_root_.Matrix.fstProjIdeal_def]; exact ⟨![0, y] - v, hu, rfl⟩
    rw [_root_.Matrix.fstProjIdeal_hnfRowSubmodule] at hv0
    simpa using (Ideal.span {ϖ ^ a}).neg_mem hv0
  · intro hv0; rcases Ideal.mem_span_singleton.mp hv0 with ⟨q, hq⟩
    refine ⟨Ideal.Quotient.mk _ (v 1 - q * r), ?_⟩
    rw [hnfQuotientSndIncl_mk, Submodule.Quotient.eq, _root_.Matrix.hnfRowSubmodule_mk]
    have hvec : ![0, v 1 - q * r] - v = (-q) • ![ϖ ^ a, r] := by
      ext j; fin_cases j
      · simp [hq]; ring
      · simp
    exact hvec ▸ Submodule.smul_mem _ (-q) (Submodule.subset_span (by simp))

end Matrix

end DomainQuotients

section DVRQuotients

variable {R : Type*} [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]

namespace IsDiscreteValuationRing

/-- Canonical $R$-linear isomorphism $\kappa(R) \simeq_R R / (\varpi)$ for an irreducible
uniformizer $\varpi \in R$. -/
@[expose]
def residueFieldLinearEquivQuotientSpan {ϖ : R} (hϖ : Irreducible ϖ) :
    IsLocalRing.ResidueField R ≃ₗ[R] (R ⧸ Ideal.span {ϖ}) :=
  Submodule.quotEquivOfEq _ _ hϖ.maximalIdeal_eq

/-- Definitional unfolding of
`PaperLib.IsDiscreteValuationRing.residueFieldLinearEquivQuotientSpan`. -/
lemma residueFieldLinearEquivQuotientSpan_def {ϖ : R} (hϖ : Irreducible ϖ) :
    residueFieldLinearEquivQuotientSpan hϖ = Submodule.quotEquivOfEq _ _ hϖ.maximalIdeal_eq := rfl

/-- Forward evaluation of `PaperLib.IsDiscreteValuationRing.residueFieldLinearEquivQuotientSpan`
on residue classes. -/
@[simp, grind =] theorem residueFieldLinearEquivQuotientSpan_residue {ϖ : R} (hϖ : Irreducible ϖ)
    (x : R) : residueFieldLinearEquivQuotientSpan hϖ (IsLocalRing.residue R x) =
      Ideal.Quotient.mk (Ideal.span {ϖ}) x := rfl

/-- Inverse evaluation of `PaperLib.IsDiscreteValuationRing.residueFieldLinearEquivQuotientSpan`
on quotient classes. -/
@[simp, grind =] theorem residueFieldLinearEquivQuotientSpan_symm_mk {ϖ : R} (hϖ : Irreducible ϖ)
    (x : R) : (residueFieldLinearEquivQuotientSpan hϖ).symm (Ideal.Quotient.mk (Ideal.span {ϖ}) x) =
      IsLocalRing.residue R x := rfl

/-- If $\kappa(R)$ is finite-dimensional over $k$, so is $R / (\varpi^n)$. -/
theorem finiteDimensional_quotient_span_pow (k : Type*) [Field k] [Algebra k R]
    [FiniteDimensional k (IsLocalRing.ResidueField R)] {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    FiniteDimensional k (R ⧸ Ideal.span {ϖ ^ n}) := by
  have : FiniteDimensional k (R ⧸ Ideal.span {ϖ}) :=
    Module.Finite.equiv ((residueFieldLinearEquivQuotientSpan hϖ).restrictScalars k)
  induction n with
  | zero => infer_instance
  | succ n _ =>
    exact TauCeti.finiteDimensional_of_exact
      (exact_restrictScalars (range_spanPowSuccIncl_eq_ker_spanPowSuccProj ϖ n))

/-- If $\kappa(R)$ is finite-dimensional over $k$, then
$\dim_k (R / (\varpi^n)) = n \cdot \dim_k \kappa(R)$. -/
theorem finrank_quotient_span_pow (k : Type*) [Field k] [Algebra k R]
    [FiniteDimensional k (IsLocalRing.ResidueField R)] {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    Module.finrank k (R ⧸ Ideal.span {ϖ ^ n}) =
      n * Module.finrank k (IsLocalRing.ResidueField R) := by
  have : FiniteDimensional k (R ⧸ Ideal.span {ϖ}) :=
    Module.Finite.equiv ((residueFieldLinearEquivQuotientSpan hϖ).restrictScalars k)
  have hfin1 : Module.finrank k (R ⧸ Ideal.span {ϖ}) =
      Module.finrank k (IsLocalRing.ResidueField R) :=
    LinearEquiv.finrank_eq ((residueFieldLinearEquivQuotientSpan hϖ).restrictScalars k).symm
  induction n with
  | zero => rw [zero_mul, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    have := finiteDimensional_quotient_span_pow k hϖ n
    have hfin := finiteDimensional_quotient_span_pow k hϖ (n + 1)
    have hex : Function.Exact ((spanPowSuccIncl ϖ n).restrictScalars k)
        ((spanPowSuccProj ϖ n).restrictScalars k) :=
      exact_restrictScalars (range_spanPowSuccIncl_eq_ker_spanPowSuccProj ϖ n)
    rw [hex.finrank_eq_add (spanPowSuccIncl_injective hϖ.ne_zero n)
        (spanPowSuccProj_surjective ϖ n),
      hfin1, ih]
    ring

/-- When $\kappa(R)$ is finite and $\varpi \in R$ is irreducible, $R / (\varpi^n)$ is finite. -/
theorem finite_quotient_span_pow [Finite (IsLocalRing.ResidueField R)] {ϖ : R}
    (hϖ : Irreducible ϖ) (n : ℕ) : Finite (R ⧸ Ideal.span {ϖ ^ n}) :=
  Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr
    (pow_ne_zero n hϖ.ne_zero))

/-- For an irreducible uniformizer $\varpi \in R$, $\#(R / (\varpi^n)) = (\#\kappa(R))^n$. -/
theorem natCard_quotient_span_pow {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    Nat.card (R ⧸ Ideal.span {ϖ ^ n}) = Nat.card (IsLocalRing.ResidueField R) ^ n := by
  have hpow : Ideal.span {ϖ ^ n} = (IsLocalRing.maximalIdeal R) ^ n := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [Nat.card_congr (Ideal.quotEquivOfEq hpow).toEquiv,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

end IsDiscreteValuationRing

namespace Matrix

local notation "M₂(" R ")" => _root_.Matrix (Fin 2) (Fin 2) R

private lemma exists_hnfRowSubmodule_of_isFullMatrixLeftIdeal
    {I : Submodule M₂(R) M₂(R)} (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) :
    ∃ (ϖ : R) (_ : Irreducible ϖ) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}),
      _root_.Matrix.leftIdealToRowSubmodule I = _root_.Matrix.hnfRowSubmodule ϖ a b z ∧
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = a + b := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  rcases hp : _root_.Matrix.fullMatrixLeftIdealEquivHNF hϖ ⟨I, hI⟩ with ⟨a, b, z⟩
  refine ⟨ϖ, hϖ, a, b, z, ?_, ?_⟩
  · simpa only [_root_.Matrix.leftIdealOrderIsoRowSubmodule_apply] using
      _root_.Matrix.leftIdealOrderIsoRowSubmodule_eq_hnfRowSubmodule_of_equivHNF hϖ hI hp
  · rw [_root_.Matrix.fullMatrixLeftIdealNormOrd_eq_add_equivHNF hϖ hI, hp]

private lemma finiteDimensional_quotient_leftIdealToRowSubmodule (k : Type*) [Field k]
    [Algebra k R] [FiniteDimensional k (IsLocalRing.ResidueField R)]
    {I : Submodule M₂(R) M₂(R)} (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) :
    FiniteDimensional k ((Fin 2 → R) ⧸ _root_.Matrix.leftIdealToRowSubmodule I) := by
  rcases exists_hnfRowSubmodule_of_isFullMatrixLeftIdeal hI with ⟨ϖ, hϖ, a, b, z, hW, -⟩
  have := IsDiscreteValuationRing.finiteDimensional_quotient_span_pow k hϖ b
  have := IsDiscreteValuationRing.finiteDimensional_quotient_span_pow k hϖ a
  rw [hW]
  exact TauCeti.finiteDimensional_of_exact
    (exact_restrictScalars
      (range_hnfQuotientSndIncl_eq_ker_hnfQuotientFstProj hϖ.ne_zero a b z))

private lemma finrank_quotient_leftIdealToRowSubmodule (k : Type*) [Field k]
    [Algebra k R] [FiniteDimensional k (IsLocalRing.ResidueField R)]
    {I : Submodule M₂(R) M₂(R)} (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) :
    Module.finrank k ((Fin 2 → R) ⧸ _root_.Matrix.leftIdealToRowSubmodule I) =
      _root_.Matrix.fullMatrixLeftIdealNormOrd hI *
        Module.finrank k (IsLocalRing.ResidueField R) := by
  rcases exists_hnfRowSubmodule_of_isFullMatrixLeftIdeal hI with ⟨ϖ, hϖ, a, b, z, hW, hord⟩
  have := IsDiscreteValuationRing.finiteDimensional_quotient_span_pow k hϖ b
  have := IsDiscreteValuationRing.finiteDimensional_quotient_span_pow k hϖ a
  have hex : Function.Exact ((hnfQuotientSndIncl hϖ.ne_zero a b z).restrictScalars k)
      ((hnfQuotientFstProj ϖ a b z).restrictScalars k) :=
    exact_restrictScalars (range_hnfQuotientSndIncl_eq_ker_hnfQuotientFstProj hϖ.ne_zero a b z)
  have hfin := TauCeti.finiteDimensional_of_exact hex
  rw [hW, hex.finrank_eq_add (hnfQuotientSndIncl_injective hϖ.ne_zero a b z)
      (hnfQuotientFstProj_surjective ϖ a b z),
    IsDiscreteValuationRing.finrank_quotient_span_pow k hϖ b,
    IsDiscreteValuationRing.finrank_quotient_span_pow k hϖ a, hord]
  ring

/-- If $\kappa(R)$ is finite-dimensional over $k$, then $M_2(R) / I$ is finite-dimensional over $k$
for every full left ideal $I \le M_2(R)$. -/
theorem finiteDimensional_quotient_restrictScalars_of_isFullMatrixLeftIdeal (k : Type*) [Field k]
    [Algebra k R] [FiniteDimensional k (IsLocalRing.ResidueField R)]
    {I : Submodule M₂(R) M₂(R)} (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) :
    FiniteDimensional k (M₂(R) ⧸ I.restrictScalars k) := by
  have := finiteDimensional_quotient_leftIdealToRowSubmodule k hI
  have : FiniteDimensional k (M₂(R) ⧸ I) :=
    Module.Finite.equiv ((_root_.Matrix.quotientLeftIdealLinearEquiv I).restrictScalars k).symm
  exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I).symm

/-- If $\kappa(R)$ is finite-dimensional over $k$, then
$\dim_k(M_2(R) / I) = 2 \, v_R(I) \dim_k \kappa(R)$ for every full left ideal $I \le M_2(R)$. -/
theorem finrank_quotient_restrictScalars_of_isFullMatrixLeftIdeal (k : Type*) [Field k]
    [Algebra k R] [FiniteDimensional k (IsLocalRing.ResidueField R)]
    {I : Submodule M₂(R) M₂(R)} (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) :
    Module.finrank k (M₂(R) ⧸ I.restrictScalars k) =
      2 * _root_.Matrix.fullMatrixLeftIdealNormOrd hI *
        Module.finrank k (IsLocalRing.ResidueField R) := by
  have := finiteDimensional_quotient_leftIdealToRowSubmodule k hI
  rw [LinearEquiv.finrank_eq (Submodule.Quotient.restrictScalarsEquiv k I),
    LinearEquiv.finrank_eq ((_root_.Matrix.quotientLeftIdealLinearEquiv I).restrictScalars k),
    Module.finrank_prod, finrank_quotient_leftIdealToRowSubmodule k hI]
  ring

/-- When $\kappa(R)$ is finite, $M_2(R) / I$ is finite for every full left ideal $I \le M_2(R)$. -/
theorem finite_quotient_restrictScalars_of_isFullMatrixLeftIdeal
    [Finite (IsLocalRing.ResidueField R)] {I : Submodule M₂(R) M₂(R)}
    (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) : Finite (M₂(R) ⧸ I.restrictScalars R) := by
  rcases exists_hnfRowSubmodule_of_isFullMatrixLeftIdeal hI with ⟨ϖ, hϖ, a, b, z, hW, -⟩
  have := IsDiscreteValuationRing.finite_quotient_span_pow hϖ b
  have := IsDiscreteValuationRing.finite_quotient_span_pow hϖ a
  have : Finite ((Fin 2 → R) ⧸ _root_.Matrix.leftIdealToRowSubmodule I) := by
    rw [hW]
    exact finite_of_exact (hnfQuotientSndIncl_injective hϖ.ne_zero a b z)
      (hnfQuotientFstProj_surjective ϖ a b z)
      (LinearMap.exact_iff.mpr
        (range_hnfQuotientSndIncl_eq_ker_hnfQuotientFstProj hϖ.ne_zero a b z).symm)
  exact Finite.of_equiv _ (((Submodule.Quotient.restrictScalarsEquiv R I).trans
    (_root_.Matrix.quotientLeftIdealLinearEquiv I)).symm.toEquiv)

/-- Over a discrete valuation ring $R$, $\#(M_2(R) / I) = (\#\kappa(R))^{2 v_R(I)}$ for every full
left ideal $I \le M_2(R)$. -/
theorem natCard_quotient_restrictScalars_of_isFullMatrixLeftIdeal
    {I : Submodule M₂(R) M₂(R)} (hI : _root_.Matrix.IsFullMatrixLeftIdeal I) :
    Nat.card (M₂(R) ⧸ I.restrictScalars R) =
      Nat.card (IsLocalRing.ResidueField R) ^
        (2 * _root_.Matrix.fullMatrixLeftIdealNormOrd hI) := by
  rcases exists_hnfRowSubmodule_of_isFullMatrixLeftIdeal hI with ⟨ϖ, hϖ, a, b, z, hW, hord⟩
  have heq := Nat.card_congr
    ((Submodule.Quotient.restrictScalarsEquiv R I).trans
      (_root_.Matrix.quotientLeftIdealLinearEquiv I)).toEquiv
  have hrow : Nat.card ((Fin 2 → R) ⧸ _root_.Matrix.hnfRowSubmodule ϖ a b z) =
      Nat.card (IsLocalRing.ResidueField R) ^ (a + b) := by
    rw [natCard_eq_mul_of_exact (hnfQuotientSndIncl_injective hϖ.ne_zero a b z)
        (hnfQuotientFstProj_surjective ϖ a b z)
        (LinearMap.exact_iff.mpr
          (range_hnfQuotientSndIncl_eq_ker_hnfQuotientFstProj hϖ.ne_zero a b z).symm),
      IsDiscreteValuationRing.natCard_quotient_span_pow hϖ b,
      IsDiscreteValuationRing.natCard_quotient_span_pow hϖ a, ← pow_add, add_comm]
  rw [heq, Nat.card_prod, hW, hrow, ← pow_add, hord, two_mul]

/-- Canonical bijection between full left ideals of $M_2(R)$ of reduced-norm valuation order $m$
and pairs $(b, z)$ with $b \in \mathrm{Fin}(m + 1)$ and $z \in R / (\varpi^b)$. -/
@[expose]
noncomputable def fullMatrixLeftIdealNormOrdEqEquiv {ϖ : R} (hϖ : Irreducible ϖ) (m : ℕ) :
    {I : Submodule M₂(R) M₂(R) //
      ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} ≃
      Σ b : Fin (m + 1), (R ⧸ Ideal.span {ϖ ^ (b : ℕ)}) :=
  let e₁ : {I : Submodule M₂(R) M₂(R) //
      ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} ≃
      {I : {I : Submodule M₂(R) M₂(R) // _root_.Matrix.IsFullMatrixLeftIdeal I} //
        _root_.Matrix.fullMatrixLeftIdealNormOrd I.2 = m} :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let e₂ := Equiv.subtypeEquiv (_root_.Matrix.fullMatrixLeftIdealEquivHNF hϖ) fun I ↦ by
    rw [_root_.Matrix.fullMatrixLeftIdealNormOrd_eq_add_equivHNF hϖ I.2]
  let e₃ : {p : Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b}) // p.1 + p.2.1 = m} ≃
      Σ b : Fin (m + 1), (R ⧸ Ideal.span {ϖ ^ (b : ℕ)}) :=
    { toFun := fun p ↦
        ⟨⟨p.1.2.1, Nat.lt_succ_of_le ((Nat.le_add_left p.1.2.1 p.1.1).trans p.2.le)⟩, p.1.2.2⟩
      invFun := fun q ↦
        ⟨⟨m - (q.1 : ℕ), (q.1 : ℕ), q.2⟩, Nat.sub_add_cancel (Nat.le_of_lt_succ q.1.2)⟩
      left_inv := fun ⟨⟨a, b, _⟩, hab⟩ ↦ by
        dsimp only at hab; have ha : m - b = a := by omega
        exact Subtype.ext (Sigma.ext ha (heq_of_eq rfl))
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  e₁.trans (e₂.trans e₃)

/-- Definitional unfolding of `PaperLib.Matrix.fullMatrixLeftIdealNormOrdEqEquiv`. -/
lemma fullMatrixLeftIdealNormOrdEqEquiv_def {ϖ : R} (hϖ : Irreducible ϖ) (m : ℕ) :
    (fullMatrixLeftIdealNormOrdEqEquiv hϖ m :
      {I : Submodule M₂(R) M₂(R) //
        ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
          _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} →
        Σ b : Fin (m + 1), (R ⧸ Ideal.span {ϖ ^ (b : ℕ)})) =
      fun x ↦ ⟨⟨(_root_.Matrix.fullMatrixLeftIdealEquivHNF hϖ ⟨x.1, x.2.choose⟩).2.1, by
          have h := _root_.Matrix.fullMatrixLeftIdealNormOrd_eq_add_equivHNF hϖ x.2.choose
          have := x.2.choose_spec; omega⟩,
        (_root_.Matrix.fullMatrixLeftIdealEquivHNF hϖ ⟨x.1, x.2.choose⟩).2.2⟩ := rfl

/-- Forward evaluation of `PaperLib.Matrix.fullMatrixLeftIdealNormOrdEqEquiv`. -/
@[simp, grind =] theorem fullMatrixLeftIdealNormOrdEqEquiv_apply {ϖ : R} (hϖ : Irreducible ϖ)
    (m : ℕ) (x : {I : Submodule M₂(R) M₂(R) //
      ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m}) :
    fullMatrixLeftIdealNormOrdEqEquiv hϖ m x =
      ⟨⟨(_root_.Matrix.fullMatrixLeftIdealEquivHNF hϖ ⟨x.1, x.2.choose⟩).2.1, by
          have h := _root_.Matrix.fullMatrixLeftIdealNormOrd_eq_add_equivHNF hϖ x.2.choose
          have := x.2.choose_spec; omega⟩,
        (_root_.Matrix.fullMatrixLeftIdealEquivHNF hϖ ⟨x.1, x.2.choose⟩).2.2⟩ := rfl

/-- Inverse evaluation of `PaperLib.Matrix.fullMatrixLeftIdealNormOrdEqEquiv` as an
upper-triangular Hermite normal form left ideal. -/
@[simp, grind =] theorem fullMatrixLeftIdealNormOrdEqEquiv_symm_apply {ϖ : R} (hϖ : Irreducible ϖ)
    (m : ℕ) (q : Σ b : Fin (m + 1), (R ⧸ Ideal.span {ϖ ^ (b : ℕ)})) :
    ((fullMatrixLeftIdealNormOrdEqEquiv hϖ m).symm q : Submodule M₂(R) M₂(R)) =
      _root_.Matrix.hnfLeftIdeal ϖ (m - (q.1 : ℕ)) (q.1 : ℕ) q.2 := rfl

/-- When $\kappa(R)$ is finite, full left ideals of $M_2(R)$ of norm order $m$ are finite. -/
theorem finite_fullMatrixLeftIdeal_normOrd_eq [Finite (IsLocalRing.ResidueField R)] (m : ℕ) :
    Finite {I : Submodule M₂(R) M₂(R) //
      ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have : ∀ b : Fin (m + 1), Finite (R ⧸ Ideal.span {ϖ ^ (b : ℕ)}) :=
    fun b ↦ IsDiscreteValuationRing.finite_quotient_span_pow hϖ (b : ℕ)
  exact Finite.of_equiv _ (fullMatrixLeftIdealNormOrdEqEquiv hϖ m).symm

/-- Over a discrete valuation ring $R$ with finite residue field of cardinality $q$, the number of
full left ideals of $M_2(R)$ of reduced-norm valuation order $m$ is $\sum_{b=0}^m q^b$. -/
theorem natCard_fullMatrixLeftIdeal_normOrd_eq [Finite (IsLocalRing.ResidueField R)] (m : ℕ) :
    Nat.card {I : Submodule M₂(R) M₂(R) //
      ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} =
      ∑ b ∈ Finset.range (m + 1), Nat.card (IsLocalRing.ResidueField R) ^ b := by
  classical
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have : ∀ b : Fin (m + 1), Finite (R ⧸ Ideal.span {ϖ ^ (b : ℕ)}) :=
    fun b ↦ IsDiscreteValuationRing.finite_quotient_span_pow hϖ (b : ℕ)
  let : ∀ b : Fin (m + 1), Fintype (R ⧸ Ideal.span {ϖ ^ (b : ℕ)}) :=
    fun b ↦ Fintype.ofFinite (R ⧸ Ideal.span {ϖ ^ (b : ℕ)})
  rw [Nat.card_congr (fullMatrixLeftIdealNormOrdEqEquiv hϖ m), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, IsDiscreteValuationRing.natCard_quotient_span_pow hϖ]
  exact Fin.sum_univ_eq_sum_range (fun b ↦ Nat.card (IsLocalRing.ResidueField R) ^ b) (m + 1)

end Matrix

end DVRQuotients

namespace Matrix

local notation "M₂(" R ")" => _root_.Matrix (Fin 2) (Fin 2) R

/-- For $q \in \mathbb{N}$ and $|t| < 1$, $|q t| < 1$, the series
$\sum_{m=0}^\infty (\sum_{b=0}^m q^b) t^m$ has sum $((1 - t)(1 - q t))^{-1}$. -/
theorem hasSum_localEulerFactor (q : ℕ) {t : ℝ} (ht : |t| < 1) (hqt : |(q : ℝ) * t| < 1) :
    HasSum (fun m : ℕ ↦ (∑ b ∈ Finset.range (m + 1), (q : ℝ) ^ b) * t ^ m)
      (((1 - t) * (1 - (q : ℝ) * t))⁻¹) := by
  have hf : Summable (fun b : ℕ ↦ ‖(((q : ℝ) * t) ^ b : ℝ)‖) := by
    simp_rw [Real.norm_eq_abs, abs_pow]; exact summable_geometric_of_abs_lt_one (by rwa [abs_abs])
  have hg : Summable (fun a : ℕ ↦ ‖(t ^ a : ℝ)‖) := by
    simp_rw [Real.norm_eq_abs, abs_pow]; exact summable_geometric_of_abs_lt_one (by rwa [abs_abs])
  have hprod := hasSum_sum_range_mul_of_summable_norm hf hg
  rw [tsum_geometric_of_abs_lt_one hqt, tsum_geometric_of_abs_lt_one ht, ← mul_inv,
    mul_comm (1 - (q : ℝ) * t) (1 - t)] at hprod
  refine hprod.congr_fun fun m ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_range_succ_iff] at hb
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hb]

/-- For $|t| < 1$ and $|q t| < 1$, $m \mapsto (\sum_{b=0}^m q^b) t^m$ is summable. -/
theorem summable_localEulerFactor (q : ℕ) {t : ℝ} (ht : |t| < 1) (hqt : |(q : ℝ) * t| < 1) :
    Summable (fun m : ℕ ↦ (∑ b ∈ Finset.range (m + 1), (q : ℝ) ^ b) * t ^ m) :=
  (hasSum_localEulerFactor q ht hqt).summable

/-- Under $|t| < 1$ and $|q t| < 1$, the local Euler series sums to $((1 - t)(1 - q t))^{-1}$. -/
theorem tsum_localEulerFactor (q : ℕ) {t : ℝ} (ht : |t| < 1) (hqt : |(q : ℝ) * t| < 1) :
    (∑' m : ℕ, (∑ b ∈ Finset.range (m + 1), (q : ℝ) ^ b) * t ^ m) =
      ((1 - t) * (1 - (q : ℝ) * t))⁻¹ :=
  (hasSum_localEulerFactor q ht hqt).tsum_eq

/-- For $2 \le q$ and $0 \le t < q^{-1}$, the local Euler series is $((1 - t)(1 - q t))^{-1}$. -/
theorem tsum_localEulerFactor_of_lt_inv {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (q : ℝ)⁻¹) :
    (∑' m : ℕ, (∑ b ∈ Finset.range (m + 1), (q : ℝ) ^ b) * t ^ m) =
      ((1 - t) * (1 - (q : ℝ) * t))⁻¹ := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqt : |(q : ℝ) * t| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hq_pos.le ht0)]
    exact (mul_lt_mul_of_pos_left ht hq_pos).trans_eq (mul_inv_cancel₀ hq_pos.ne')
  have ht1 : |t| < 1 := by
    rw [abs_of_nonneg ht0]
    have hinv_le : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
    linarith
  exact tsum_localEulerFactor q ht1 hqt

/-- Over a discrete valuation ring $R$ with finite residue field of cardinality $q$, for $|t| < 1$
and $|q t| < 1$, the generating series of full left ideals of $M_2(R)$ equals
$((1 - t)(1 - q t))^{-1}$. -/
theorem tsum_natCard_fullMatrixLeftIdeal_normOrd_eq {R : Type*} [CommRing R] [IsDomain R]
    [_root_.IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)] {t : ℝ}
    (ht : |t| < 1) (hqt : |(Nat.card (IsLocalRing.ResidueField R) : ℝ) * t| < 1) :
    (∑' m : ℕ, (Nat.card {I : Submodule M₂(R) M₂(R) //
        ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
          _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} : ℝ) * t ^ m) =
      ((1 - t) * (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ) * t))⁻¹ := by
  have hcongr : ∀ m : ℕ, (Nat.card {I : Submodule M₂(R) M₂(R) //
        ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
          _root_.Matrix.fullMatrixLeftIdealNormOrd hI = m} : ℝ) =
      ∑ b ∈ Finset.range (m + 1), (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ b := by
    intro m; rw [natCard_fullMatrixLeftIdeal_normOrd_eq m]; push_cast; rfl
  simp_rw [hcongr]
  exact tsum_localEulerFactor (Nat.card (IsLocalRing.ResidueField R)) ht hqt

end Matrix

namespace PadicInt

local notation "M₂(" R ")" => _root_.Matrix (Fin 2) (Fin 2) R

/-- In $M_2(\mathbb{Z}_3)$, there are $4$ full left ideals of reduced-norm valuation order $1$. -/
theorem natCard_fullMatrixLeftIdeal_normOrd_one_three :
    Nat.card {I : Submodule M₂(ℤ_[3]) M₂(ℤ_[3]) //
      ∃ hI : _root_.Matrix.IsFullMatrixLeftIdeal I,
        _root_.Matrix.fullMatrixLeftIdealNormOrd hI = 1} = 4 := by
  rw [_root_.PaperLib.Matrix.natCard_fullMatrixLeftIdeal_normOrd_eq 1,
    _root_.PadicInt.card_residueField 3]
  norm_num [Finset.sum_range_succ]

/-- Every full left ideal $I \le M_2(\mathbb{Z}_3)$ with $v_{\mathbb{Z}_3}(I) = 1$ satisfies
$\#(M_2(\mathbb{Z}_3) / I) = 9$. -/
theorem natCard_quotient_of_normOrd_one_three {I : Submodule M₂(ℤ_[3]) M₂(ℤ_[3])}
    (hI : _root_.Matrix.IsFullMatrixLeftIdeal I)
    (hm : _root_.Matrix.fullMatrixLeftIdealNormOrd hI = 1) :
    Nat.card (M₂(ℤ_[3]) ⧸ I.restrictScalars ℤ_[3]) = 9 := by
  rw [_root_.PaperLib.Matrix.natCard_quotient_restrictScalars_of_isFullMatrixLeftIdeal hI,
    _root_.PadicInt.card_residueField 3, hm]
  norm_num

end PadicInt

end PaperLib
