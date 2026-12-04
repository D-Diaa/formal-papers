module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Valuation.LocalSubring
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferential
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateCuspMorphism
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateDifferentialPullback
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.RingTheory.Derivation.Algebraic
public import TauCeti.RingTheory.Derivation.FormallyEtale
public import TauCeti.RingTheory.LaurentSeries.Derivative

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Laurent Constant Fields, Horizontal Derivations, and Tate Cusp Places

This module develops the formal Laurent-series constant-field infrastructure, transcendental
constant-extension transfer, and smooth-curve Hensel residue-disc lifting required for the
Coleman–Edixhoven weight-two obstruction under standard Lean axioms:

1. **Formal Laurent constant fields and unique horizontal derivation** (Section 1):
   * `FormalLaurentMod ℓ := AlgebraicClosure (LaurentSeries (AlgebraicClosure (ZMod ℓ)))`, a
     perfect algebraically closed `ZMod ℓ`-field containing `𝔽̄_ℓ` and the transcendental parameter
     `q := X`, on which `coeffFrobeniusEquiv` sends `q ↦ q^ℓ` while stabilizing `𝔽̄_ℓ` and fixing
     `ZMod ℓ` pointwise.
   * `FormalLaurentCharZero L := AlgebraicClosure (LaurentSeries L)` for any characteristic-`0`
     field `L`, together with the unique extension `extendDerivationToAlgClosure` of derivations
     along separable algebraic extensions (instantiating `formalLaurentCharZeroDeriv L` extending
     `d/dq`), vanishing on every element algebraic over `L`, and the injective power-series
     embedding `powerSeriesToFormalLaurentCharZero L : L⟦X⟧ →+* FormalLaurentCharZero L`.
2. **Constant-field extension places and formal Tate curve cusp places** (Section 2):
   * For any degree-one place `P₀` of a function field `F / k` and any (possibly transcendental)
     constant extension `K / k`, `constExtPlace` constructs the canonical constant place of
     `FractionRing (K ⊗[k] F)` over `P₀`, preserving degree `1` and Frobenius invariance over
     `ZMod ℓ`, and embedding `Place 𝔽̄_ℓ F̄` injectively into `Place K_mod (Frac (K_mod ⊗ F_mod))`.
   * From `TateCuspMorphism.formalTateCurveToYOne`, constructs the formal Tate curve places
     `(Q_q, Q_s, Q_inf)` over `FormalLaurentMod ℓ` satisfying `hQq`, `hQs`, `hQinf`, `hshift`, and
     `hinf`.
3. **Transcendental constant-extension transfer** (in `FormalTubeLifting`):
   * Generalizes
     `ModularDifferential.coleman_edixhoven_weight_two_of_smooth_kaehler_and_castelnuovo_corrZero`
     from `eK : 𝔽̄_ℓ ≃ₐ K_mod` to arbitrary algebraically closed extensions of `𝔽̄_ℓ`
     (specifically `FormalLaurentMod ℓ`) with `2g` constant `𝔽̄_ℓ`-places, a general
     `CoeffRingAtPrime f ℓ`-algebra `W` with `¬ IsUnit (ℓ : W)`, and `FormalLaurentCharZero L`.
4. **Smooth-curve Hensel residue-disc formal charts and tube lifting** (Section 4):
   * Over an `I`-adically complete ring `W` (`[IsAdicComplete I W]`), lifts any smooth `W ⧸ I`-point
     `P : A →ₐ[R] W ⧸ I` with a local étale coordinate `x ∈ A` on `D(g)` to a constant `W`-point
     `P_lift : A →ₐ[R] W` (`derK (ι (P_lift x)) = 0`) and a unique formal neighborhood chart
     `ψ_P : A →ₐ[R] W⟦X⟧` sending `x ↦ C (P_lift x) + X` (`exists_hensel_formal_chart_of_smooth`).
   * Proves by uniqueness of formally unramified lifting (`Algebra.FormallyUnramified.ext_of_iInf`)
     that any `W⟦X⟧`-point `φ_Q : A →ₐ[R] W⟦X⟧` in the residue disc of `P` with
     `φ_Q x = C (P_lift x) + Δ` (`HasSubst Δ`, `constantCoeff Δ ∈ I`, e.g., `Δ = ℓ • V_Q`) factors
     uniquely as `φ_Q = (PowerSeries.substAlgHom hΔ).comp ψ_P`
     (`exists_residue_disc_subst_of_smooth`), yielding the exact Kähler pullback formula required
     by `coleman_edixhoven_weight_two_of_laurent_kaehler`.

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Chs. 2 and 4.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Chs. 1 and 3.
* A. Grothendieck, *Éléments de géométrie algébrique (EGA IV₄)*, Publ. Math. IHÉS **32** (1967),
  §17.
-/

public section

open AlgebraicGeometry CategoryTheory HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField KaehlerDifferential LaurentSeries MatrixGroups
  ModularForm NumberField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting

universe u v

/-! ### 1. Formal Laurent Constant Fields and Unique Horizontal Derivation -/

section FormalLaurentConstantFields

/-- Characteristic-`ℓ` formal Laurent constant field
`AlgebraicClosure (LaurentSeries (AlgebraicClosure (ZMod ℓ)))`, a perfect algebraically closed
`ZMod ℓ`-field containing `𝔽̄_ℓ` and the transcendental parameter `q := X`. -/
abbrev FormalLaurentMod (ℓ : ℕ) [Fact ℓ.Prime] : Type :=
  AlgebraicClosure (LaurentSeries (AlgebraicClosure (ZMod ℓ)))

/-- Coefficientwise scalar tower `k → K → LaurentSeries K`. -/
@[expose] scoped instance instIsScalarTowerLaurentSeries (k K : Type*) [CommSemiring k]
    [CommSemiring K] [Algebra k K] : IsScalarTower k K (LaurentSeries K) :=
  IsScalarTower.mk fun a b f ↦ by ext n; simp [smul_assoc]

/-- Algebra-action scalar tower `k → K → LaurentSeries K`. -/
@[expose] scoped instance instIsScalarTowerLaurentSeriesAlgebra (k K : Type*) [CommSemiring k]
    [CommSemiring K] [Algebra k K] :
    @IsScalarTower k K (LaurentSeries K) _ Algebra.toSMul Algebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq k K (LaurentSeries K) _ _ _ _ _ _ fun c ↦ by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
    simp

/-- Characteristic-zero instance on `LaurentSeries L` (yielding `CharZero (FormalLaurentCharZero L)`
via `AlgebraicClosure`). -/
@[expose] scoped instance instCharZeroLaurentSeries (L : Type u) [Field L] [CharZero L] :
    CharZero (LaurentSeries L) :=
  charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective

/-- The formal Tate parameter `q = X` inside `FormalLaurentMod ℓ`. -/
noncomputable def formalLaurentModParam (ℓ : ℕ) [Fact ℓ.Prime] : FormalLaurentMod ℓ :=
  algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
    (HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure (ZMod ℓ)))

private theorem hahnSeries_single_one_ne_zero (k : Type*) [Field k] :
    (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k) ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : LaurentSeries k ↦ f.coeff 1) h0
  simp at hc

private theorem hahnSeries_single_one_pow (k : Type*) [CommRing k] (n : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k) ^ n =
      HahnSeries.single (n : ℤ) (1 : k) := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ n ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
    congr 1

/-- The formal parameter `X` in `LaurentSeries k` is transcendental over `k`. -/
theorem transcendental_hahnSeries_single_one (k : Type*) [Field k] :
    Transcendental k (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k) := by
  have hcoeff : ∀ (P : k[X]) (n : ℕ),
      (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : k) : LaurentSeries k) P).coeff
        (n : ℤ) = P.coeff n := by
    intro P n
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, ihp, ihq]
    | monomial m a =>
      rw [Polynomial.aeval_monomial, TauCeti.laurentSeries_algebraMap_mul_eq_smul,
        hahnSeries_single_one_pow, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      by_cases h : n = m <;> simp [h]
  intro halg
  obtain ⟨P, hP0, hPeval⟩ := halg
  apply hP0
  ext n
  rw [Polynomial.coeff_zero, ← hcoeff P n, hPeval, HahnSeries.coeff_zero]

/-- `formalLaurentModParam ℓ` is nonzero. -/
theorem formalLaurentModParam_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    formalLaurentModParam ℓ ≠ 0 :=
  (_root_.map_ne_zero _).mpr (hahnSeries_single_one_ne_zero (AlgebraicClosure (ZMod ℓ)))

/-- The formal parameter `q = formalLaurentModParam ℓ` is transcendental over `𝔽̄_ℓ`. -/
theorem transcendental_formalLaurentModParam (ℓ : ℕ) [Fact ℓ.Prime] :
    Transcendental (AlgebraicClosure (ZMod ℓ)) (formalLaurentModParam ℓ) :=
  (transcendental_algebraMap_iff
    (algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)).injective).mpr
    (transcendental_hahnSeries_single_one (AlgebraicClosure (ZMod ℓ)))

/-- Raising `formalLaurentModParam ℓ` to the `ℓ`-th power shifts `X ↦ X^ℓ`. -/
theorem formalLaurentModParam_pow (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    formalLaurentModParam ℓ ^ n =
      algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)
        (HahnSeries.single (n : ℤ) (1 : AlgebraicClosure (ZMod ℓ))) := by
  rw [formalLaurentModParam, ← map_pow, hahnSeries_single_one_pow]

/-- `coeffFrobeniusEquiv` sends `q ⊗ f ↦ q^ℓ ⊗ f` on `FractionRing (FormalLaurentMod ℓ ⊗ F_mod)`. -/
theorem coeffFrobeniusEquiv_formalLaurentModParam {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type} [Field F_mod] [Algebra (ZMod ℓ) F_mod] (x : F_mod) :
    coeffFrobeniusEquiv ℓ F_mod (FormalLaurentMod ℓ)
        (algebraMap (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)
          (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
          (formalLaurentModParam ℓ ⊗ₜ[ZMod ℓ] x)) =
      algebraMap (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)
        (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
        ((formalLaurentModParam ℓ ^ ℓ) ⊗ₜ[ZMod ℓ] x) :=
  coeffFrobeniusEquiv_algebraMap F_mod (FormalLaurentMod ℓ) (formalLaurentModParam ℓ) x

/-- `coeffFrobeniusEquiv` maps `𝔽̄_ℓ ↪ FormalLaurentMod ℓ` into itself by `c ↦ c^ℓ` and fixes
`ZMod ℓ` pointwise. -/
theorem coeffFrobeniusEquiv_algebraMap_algClosure {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (c : AlgebraicClosure (ZMod ℓ)) (x : F_mod) :
    coeffFrobeniusEquiv ℓ F_mod (FormalLaurentMod ℓ)
        (algebraMap (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)
          (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
          (algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ) c ⊗ₜ[ZMod ℓ] x)) =
      algebraMap (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)
        (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))
        (algebraMap (AlgebraicClosure (ZMod ℓ)) (FormalLaurentMod ℓ) (c ^ ℓ) ⊗ₜ[ZMod ℓ] x) := by
  rw [coeffFrobeniusEquiv_algebraMap, map_pow]

/-- `coeffFrobeniusEquiv` fixes `1 ⊗ x` pointwise for every `x ∈ F_mod`. -/
theorem coeffFrobeniusEquiv_one_tmul {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod K_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    [Field K_mod] [PerfectField K_mod] [Algebra (ZMod ℓ) K_mod] (x : F_mod) :
    coeffFrobeniusEquiv ℓ F_mod K_mod
        (algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))
          ((1 : K_mod) ⊗ₜ[ZMod ℓ] x)) =
      algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))
        ((1 : K_mod) ⊗ₜ[ZMod ℓ] x) := by
  rw [coeffFrobeniusEquiv_algebraMap, one_pow]

/-- For any algebraic function field `F_mod / ZMod ℓ` with exact constants `ZMod ℓ` and any
`ZMod ℓ`-field `K_mod`, the tensor product `K_mod ⊗[ZMod ℓ] F_mod` is an integral domain. -/
theorem isDomain_tensorProduct_of_exact_zmod {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (K_mod : Type*) [Field K_mod] [Algebra (ZMod ℓ) K_mod] :
    IsDomain (K_mod ⊗[ZMod ℓ] F_mod) := by
  let _ := isGeometricallyReduced_of_perfectField hF_mod
  let _ : IsDomain (F_mod ⊗[ZMod ℓ] K_mod) :=
    isDomain_tensorProduct_of_isGeometricallyReduced hex_mod K_mod
  exact (Algebra.TensorProduct.comm (ZMod ℓ) K_mod F_mod).toMulEquiv.isDomain _

/-- Specialization: `FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod` is an integral domain whenever `F_mod` is
a function field with exact constants `ZMod ℓ`. -/
theorem isDomain_formalLaurentMod_tensorProduct {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod) :
    IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod) :=
  isDomain_tensorProduct_of_exact_zmod hF_mod hex_mod (FormalLaurentMod ℓ)

/-- Characteristic-`0` formal Laurent constant field `AlgebraicClosure (LaurentSeries L)`. -/
abbrev FormalLaurentCharZero (L : Type u) [Field L] : Type u :=
  AlgebraicClosure (LaurentSeries L)

/-- **Unique Extension of a Derivation Along a Separable Algebraic Field Extension**: given any
separable algebraic extension `K / E` of fields over a commutative ring `R`, every `R`-derivation
`D : Derivation R E E` extends uniquely to `Derivation R K K`. -/
noncomputable def extendDerivationOfIsSeparable {R E K : Type*} [CommRing R] [Field E] [Field K]
    [Algebra R E] [Algebra R K] [Algebra E K] [IsScalarTower R E K] [Algebra.IsSeparable E K]
    (D : Derivation R E E) : Derivation R K K :=
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  ((Algebra.linearMap E K).compDer D).extendOfFormallyEtale K

@[simp]
theorem extendDerivationOfIsSeparable_algebraMap {R E K : Type*} [CommRing R] [Field E] [Field K]
    [Algebra R E] [Algebra R K] [Algebra E K] [IsScalarTower R E K] [Algebra.IsSeparable E K]
    (D : Derivation R E E) (x : E) :
    extendDerivationOfIsSeparable D (algebraMap E K x) = algebraMap E K (D x) := by
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  exact Derivation.extendOfFormallyEtale_algebraMap (T := K) ((Algebra.linearMap E K).compDer D) x

/-- Uniqueness of `extendDerivationOfIsSeparable`. -/
theorem eq_extendDerivationOfIsSeparable {R E K : Type*} [CommRing R] [Field E] [Field K]
    [Algebra R E] [Algebra R K] [Algebra E K] [IsScalarTower R E K] [Algebra.IsSeparable E K]
    (D : Derivation R E E) {δ : Derivation R K K}
    (h : ∀ x : E, δ (algebraMap E K x) = algebraMap E K (D x)) :
    δ = extendDerivationOfIsSeparable D := by
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  exact Derivation.eq_extendOfFormallyEtale (T := K) ((Algebra.linearMap E K).compDer D) h

/-- **Unique Extension of a Derivation to the Algebraic Closure in Characteristic Zero**: for any
characteristic-`0` field `E` over `R`, every `R`-derivation `D : Derivation R E E` extends uniquely
to `AlgebraicClosure E`. -/
noncomputable def extendDerivationToAlgClosure {R E : Type*} [CommRing R] [Field E] [CharZero E]
    [Algebra R E] (D : Derivation R E E) :
    Derivation R (AlgebraicClosure E) (AlgebraicClosure E) :=
  extendDerivationOfIsSeparable (R := R) (E := E) (K := AlgebraicClosure E) D

@[simp]
theorem extendDerivationToAlgClosure_algebraMap {R E : Type*} [CommRing R] [Field E] [CharZero E]
    [Algebra R E] (D : Derivation R E E) (x : E) :
    extendDerivationToAlgClosure D (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (D x) :=
  extendDerivationOfIsSeparable_algebraMap (R := R) (E := E) (K := AlgebraicClosure E) D x

/-- Uniqueness of `extendDerivationToAlgClosure`. -/
theorem eq_extendDerivationToAlgClosure {R E : Type*} [CommRing R] [Field E] [CharZero E]
    [Algebra R E] (D : Derivation R E E)
    {δ : Derivation R (AlgebraicClosure E) (AlgebraicClosure E)}
    (h : ∀ x : E, δ (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (D x)) :
    δ = extendDerivationToAlgClosure D :=
  eq_extendDerivationOfIsSeparable (R := R) (E := E) (K := AlgebraicClosure E) D h

/-- Unique horizontal `L`-derivation on `FormalLaurentCharZero L` extending formal differentiation
`d/dq` on `LaurentSeries L`. -/
noncomputable def formalLaurentCharZeroDeriv (L : Type u) [Field L] [CharZero L] :
    Derivation L (FormalLaurentCharZero L) (FormalLaurentCharZero L) :=
  extendDerivationToAlgClosure (R := L) (E := LaurentSeries L)
    (TauCeti.laurentSeriesAlgebraDerivation L)

@[simp]
theorem formalLaurentCharZeroDeriv_algebraMap (L : Type u) [Field L] [CharZero L]
    (f : LaurentSeries L) :
    formalLaurentCharZeroDeriv L (algebraMap (LaurentSeries L) (FormalLaurentCharZero L) f) =
      algebraMap (LaurentSeries L) (FormalLaurentCharZero L)
        (_root_.LaurentSeries.derivative L f) := by
  rw [← TauCeti.laurentSeriesAlgebraDerivation_apply]
  exact extendDerivationToAlgClosure_algebraMap (R := L) (E := LaurentSeries L)
    (TauCeti.laurentSeriesAlgebraDerivation L) f

/-- Uniqueness of `formalLaurentCharZeroDeriv L` among `L`-derivations extending `d/dq`. -/
theorem eq_formalLaurentCharZeroDeriv (L : Type u) [Field L] [CharZero L]
    {δ : Derivation L (FormalLaurentCharZero L) (FormalLaurentCharZero L)}
    (h : ∀ f : LaurentSeries L,
      δ (algebraMap (LaurentSeries L) (FormalLaurentCharZero L) f) =
        algebraMap (LaurentSeries L) (FormalLaurentCharZero L)
          (_root_.LaurentSeries.derivative L f)) :
    δ = formalLaurentCharZeroDeriv L := by
  exact eq_extendDerivationToAlgClosure (R := L) (E := LaurentSeries L)
    (TauCeti.laurentSeriesAlgebraDerivation L) fun f ↦ by
      rw [TauCeti.laurentSeriesAlgebraDerivation_apply]; exact h f

/-- `formalLaurentCharZeroDeriv L` vanishes on every element of `FormalLaurentCharZero L` that is
algebraic over `L`. -/
theorem formalLaurentCharZeroDeriv_eq_zero_of_isAlgebraic {L : Type u} [Field L] [CharZero L]
    {a : FormalLaurentCharZero L} (ha : IsAlgebraic L a) :
    formalLaurentCharZeroDeriv L a = 0 := by
  have hB : ∀ b ∈ (⊥ : Subalgebra L (FormalLaurentCharZero L)),
      formalLaurentCharZeroDeriv L b = 0 := by
    rintro _ ⟨c, rfl⟩
    exact (formalLaurentCharZeroDeriv L).map_algebraMap c
  have haB : IsAlgebraic (⊥ : Subalgebra L (FormalLaurentCharZero L)) a := by
    obtain ⟨p, hp0, hpa⟩ := ha
    refine ⟨p.map (Algebra.ofId L (⊥ : Subalgebra L (FormalLaurentCharZero L))).toRingHom, ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective _
        (Algebra.ofId L (⊥ : Subalgebra L (FormalLaurentCharZero L))).injective (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp :
          (algebraMap (⊥ : Subalgebra L (FormalLaurentCharZero L)) (FormalLaurentCharZero L)).comp
            (Algebra.ofId L (⊥ : Subalgebra L (FormalLaurentCharZero L))).toRingHom =
          algebraMap L (FormalLaurentCharZero L) := RingHom.ext fun _ ↦ rfl
      rw [hcomp]
      simpa [Polynomial.aeval_def] using hpa
  exact Derivation.apply_eq_zero_of_isAlgebraic (formalLaurentCharZeroDeriv L) hB haB

/-- Canonical injective embedding `L⟦X⟧ →+* FormalLaurentCharZero L`. -/
noncomputable def powerSeriesToFormalLaurentCharZero (L : Type u) [Field L] :
    L⟦X⟧ →+* FormalLaurentCharZero L :=
  (algebraMap (LaurentSeries L) (FormalLaurentCharZero L)).comp (HahnSeries.ofPowerSeries ℤ L)

/-- `powerSeriesToFormalLaurentCharZero L` is injective. -/
theorem powerSeriesToFormalLaurentCharZero_injective (L : Type u) [Field L] :
    Function.Injective (powerSeriesToFormalLaurentCharZero L) :=
  (algebraMap (LaurentSeries L) (FormalLaurentCharZero L)).injective.comp
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := L))

/-- `powerSeriesToFormalLaurentCharZero L` composed with a field embedding `ι : L₀ →+* L` is
injective. -/
theorem powerSeriesToFormalLaurentCharZero_comp_map_injective {L₀ : Type*} {L : Type u}
    [Field L₀] [Field L] (ι : L₀ →+* L) :
    Function.Injective ((powerSeriesToFormalLaurentCharZero L).comp (PowerSeries.map ι)) :=
  (powerSeriesToFormalLaurentCharZero_injective L).comp (PowerSeries.map_injective ι ι.injective)

/-- `formalLaurentCharZeroDeriv L` intertwines `powerSeriesToFormalLaurentCharZero L` with formal
power-series differentiation `d⁄dX`. -/
@[simp]
theorem formalLaurentCharZeroDeriv_powerSeries (L : Type u) [Field L] [CharZero L] (P : L⟦X⟧) :
    formalLaurentCharZeroDeriv L (powerSeriesToFormalLaurentCharZero L P) =
      powerSeriesToFormalLaurentCharZero L (d⁄dX P) := by
  rw [powerSeriesToFormalLaurentCharZero, RingHom.comp_apply,
    formalLaurentCharZeroDeriv_algebraMap, ← PowerSeries.coe_derivative]
  rfl

/-- `formalLaurentCharZeroDeriv L` maps the formal parameter `q = X` to `1`. -/
theorem formalLaurentCharZeroDeriv_param (L : Type u) [Field L] [CharZero L] :
    formalLaurentCharZeroDeriv L (powerSeriesToFormalLaurentCharZero L PowerSeries.X) = 1 := by
  rw [formalLaurentCharZeroDeriv_powerSeries, PowerSeries.derivative_X, map_one]

end FormalLaurentConstantFields

/-! ### 2. Constant-Field Extension Places and Formal Tate Curve Cusp Places -/

section ConstantExtensionAndTatePlaces

/-- Coefficientwise ring homomorphism `LaurentSeries k →+* LaurentSeries K` induced by a ring
homomorphism `φ : k →+* K`. -/
noncomputable def laurentSeriesMapRingHom {k K : Type*} [CommRing k] [CommRing K] (φ : k →+* K) :
    LaurentSeries k →+* LaurentSeries K where
  toFun f := f.map (φ : k →+ K)
  map_one' := by
    ext n; by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp

@[simp]
theorem coeff_laurentSeriesMapRingHom {k K : Type*} [CommRing k] [CommRing K] (φ : k →+* K)
    (f : LaurentSeries k) (n : ℤ) :
    (laurentSeriesMapRingHom φ f).coeff n = φ (f.coeff n) := by rfl

private theorem laurentSeries_coeff_algebraMap {k : Type*} [CommRing k] (c : k) (n : ℤ) :
    (algebraMap k (LaurentSeries k) c).coeff n = if n = 0 then c else 0 := by
  have h := TauCeti.LaurentSeries.coeff_algebraMap_mul c (1 : LaurentSeries k) n
  rw [mul_one] at h
  rw [h, HahnSeries.coeff_one]
  split_ifs <;> simp

private theorem laurentSeriesMapRingHom_algebraMap {k K : Type*} [Field k] [Field K]
    [Algebra k K] (c : k) :
    laurentSeriesMapRingHom (algebraMap k K) (algebraMap k (LaurentSeries k) c) =
      algebraMap K (LaurentSeries K) (algebraMap k K c) := by
  ext n
  rw [coeff_laurentSeriesMapRingHom, laurentSeries_coeff_algebraMap,
    laurentSeries_coeff_algebraMap]
  split_ifs <;> simp

/-- Coefficientwise `k`-algebra homomorphism `LaurentSeries k →ₐ[k] LaurentSeries K` for a field
extension `K / k`. -/
noncomputable def laurentSeriesMapAlgHom {k K : Type*} [Field k] [Field K] [Algebra k K] :
    LaurentSeries k →ₐ[k] LaurentSeries K where
  __ := laurentSeriesMapRingHom (algebraMap k K)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k K (LaurentSeries K)]
    exact laurentSeriesMapRingHom_algebraMap c

private theorem laurentSeriesMapRingHom_orderTop_of_injective {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (f : LaurentSeries k) :
    (laurentSeriesMapRingHom φ f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hsupp : (laurentSeriesMapRingHom φ f).support = f.support := by
      ext n
      simp only [HahnSeries.mem_support, coeff_laurentSeriesMapRingHom, ne_eq,
        map_eq_zero_iff φ φ.injective]
    have hmap_ne : laurentSeriesMapRingHom φ f ≠ 0 := by
      intro h0
      exact hf (by
        ext n
        have hc := congrArg (fun g : LaurentSeries K ↦ g.coeff n) h0
        simpa using (map_eq_zero_iff φ φ.injective).mp hc)
    rw [HahnSeries.orderTop_of_ne_zero hf, HahnSeries.orderTop_of_ne_zero hmap_ne]
    congr 1
    simp only [hsupp]

/-- Auxiliary `K`-algebra embedding `K ⊗[k] F →ₐ[K] LaurentSeries K` induced by Laurent expansion
at a degree-one place `P₀` of `F / k`. -/
noncomputable def constExtTensorToLaurent {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    K ⊗[k] F →ₐ[K] LaurentSeries K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (LaurentSeries K))
    (laurentSeriesMapAlgHom.comp (P₀.laurentSeriesExpansion hP₀ ht₀))
    fun _ _ ↦ mul_comm _ _

theorem constExtTensorToLaurent_tmul {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1)
    (c : K) (f : F) :
    constExtTensorToLaurent P₀ hP₀ ht₀ (c ⊗ₜ[k] f) =
      algebraMap K (LaurentSeries K) c *
        laurentSeriesMapRingHom (algebraMap k K) (P₀.laurentSeriesExpansion hP₀ ht₀ f) := by
  simp [constExtTensorToLaurent, laurentSeriesMapAlgHom]

theorem constExtTensorToLaurent_injective {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    Function.Injective (constExtTensorToLaurent (K := K) P₀ hP₀ ht₀) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  let b := Module.Basis.ofVectorSpace k K
  let coordF : Module.Basis.ofVectorSpaceIndex k K → (K ⊗[k] F →ₗ[k] F) := fun i ↦
    (TensorProduct.lid k F).toLinearMap.comp ((b.coord i).rTensor F)
  have hcoord_coeff : ∀ (i : Module.Basis.ofVectorSpaceIndex k K) (n : ℤ) (w : K ⊗[k] F),
      b.coord i ((constExtTensorToLaurent P₀ hP₀ ht₀ w).coeff n) =
        (P₀.laurentSeriesExpansion hP₀ ht₀ (coordF i w)).coeff n := by
    intro i n w
    induction w using TensorProduct.inductionOn with
    | tmul c f =>
      rw [constExtTensorToLaurent_tmul, TauCeti.LaurentSeries.coeff_algebraMap_mul,
        coeff_laurentSeriesMapRingHom, mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hcf : coordF i (c ⊗ₜ[k] f) = (b.coord i c) • f := by simp [coordF]
      rw [hcf, Algebra.smul_def, map_mul, AlgHom.commutes,
        TauCeti.LaurentSeries.coeff_algebraMap_mul, mul_comm]
    | add x y hx hy =>
      rw [map_add, HahnSeries.coeff_add, map_add, map_add, map_add, HahnSeries.coeff_add, hx, hy]
  have hcoord0 : ∀ i, coordF i u = 0 := fun i ↦ by
    apply (P₀.laurentSeriesExpansion hP₀ ht₀).injective
    rw [map_zero]
    ext n
    change (P₀.laurentSeriesExpansion hP₀ ht₀ (coordF i u)).coeff n = (0 : LaurentSeries k).coeff n
    rw [← hcoord_coeff i n u, hu, HahnSeries.coeff_zero, map_zero, HahnSeries.coeff_zero]
  have hreconstruct : ∀ w : K ⊗[k] F,
      ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k K), w = ∑ i ∈ s, b i ⊗ₜ[k] coordF i w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c f =>
      refine ⟨(b.repr c).support, ?_⟩
      have hc : c = ∑ i ∈ (b.repr c).support, (b.coord i c) • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.coord_apply] using
          (b.linearCombination_repr c).symm
      conv_lhs => rw [hc, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcf : coordF i (c ⊗ₜ[k] f) = (b.coord i c) • f := by simp [coordF]
      rw [hcf, TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨sx, hxeq⟩ := hx
      obtain ⟨sy, hyeq⟩ := hy
      refine ⟨sx ∪ sy, ?_⟩
      have hsub : ∀ (s₁ s₂ : Finset (Module.Basis.ofVectorSpaceIndex k K)) (z : K ⊗[k] F),
          s₁ ⊆ s₂ → z = ∑ i ∈ s₁, b i ⊗ₜ[k] coordF i z →
          z = ∑ i ∈ s₂, b i ⊗ₜ[k] coordF i z := by
        intro s₁ s₂ z h12 hz
        have hzero : ∀ j ∉ s₁, coordF j z = 0 := fun j hj ↦ by
          rw [hz, map_sum]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
          change (b.coord j (b i)) • coordF i z = 0
          rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne, zero_smul]
        conv_lhs => rw [hz]
        exact Finset.sum_subset h12 fun j _ hj ↦ by rw [hzero j hj, TensorProduct.tmul_zero]
      have hx' := hsub sx (sx ∪ sy) x Finset.subset_union_left hxeq
      have hy' := hsub sy (sx ∪ sy) y Finset.subset_union_right hyeq
      calc x + y
          = (∑ i ∈ sx ∪ sy, b i ⊗ₜ[k] coordF i x) + (∑ i ∈ sx ∪ sy, b i ⊗ₜ[k] coordF i y) :=
            congrArg₂ (· + ·) hx' hy'
        _ = ∑ i ∈ sx ∪ sy, (b i ⊗ₜ[k] coordF i x + b i ⊗ₜ[k] coordF i y) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ sx ∪ sy, b i ⊗ₜ[k] coordF i (x + y) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_add, TensorProduct.tmul_add]
  obtain ⟨s, hs⟩ := hreconstruct u
  rw [hs]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoord0 i, TensorProduct.tmul_zero]

/-- Auxiliary embedding `FractionRing (K ⊗[k] F) →+* LaurentSeries K` extending
`constExtTensorToLaurent`. -/
noncomputable def constExtFracToLaurent {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    FractionRing (K ⊗[k] F) →+* LaurentSeries K :=
  IsFractionRing.lift (constExtTensorToLaurent_injective (K := K) P₀ hP₀ ht₀)

theorem constExtFracToLaurent_algebraMap {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) (u : K ⊗[k] F) :
    constExtFracToLaurent (K := K) P₀ hP₀ ht₀
        (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) u) =
      constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ u :=
  IsFractionRing.lift_algebraMap _ u

theorem constExtFracToLaurent_algebraMap_left {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) (c : K) :
    constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (algebraMap K (FractionRing (K ⊗[k] F)) c) =
      algebraMap K (LaurentSeries K) c := by
  rw [IsScalarTower.algebraMap_apply K (K ⊗[k] F) (FractionRing (K ⊗[k] F)),
    constExtFracToLaurent_algebraMap, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, constExtTensorToLaurent_tmul, map_one, map_one,
    mul_one]

private theorem laurentSeries_orderTop_add_inv {K : Type*} [Field K] {x : LaurentSeries K}
    (hx : x ≠ 0) : ∃ m : ℤ, x.orderTop = m ∧ x⁻¹.orderTop = (-m : ℤ) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr (inv_ne_zero hx))
  have hsum : (m : WithTop ℤ) + (n : WithTop ℤ) = (0 : WithTop ℤ) := by
    rw [hm, hn, ← HahnSeries.orderTop_mul, mul_inv_cancel₀ hx, HahnSeries.orderTop_one]
  have hmn : m + n = 0 := WithTop.coe_injective (by simpa [WithTop.coe_add] using hsum)
  exact ⟨m, hm.symm, by rw [← hn]; congr 1; omega⟩

/-- Valuation subring of `FractionRing (K ⊗[k] F)` pulled back from `K⟦X⟧ ⊆ LaurentSeries K` along
`constExtFracToLaurent`. -/
noncomputable def constExtValSubring {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    ValuationSubring (FractionRing (K ⊗[k] F)) where
  carrier := {z | 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).orderTop}
  mul_mem' {a b} ha hb := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (a * b)).orderTop
    rw [map_mul, HahnSeries.orderTop_mul]
    exact add_nonneg ha hb
  one_mem' := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ 1).orderTop
    rw [map_one, HahnSeries.orderTop_one]
  add_mem' {a b} ha hb := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (a + b)).orderTop
    rw [map_add]
    exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ 0).orderTop
    rw [map_zero, HahnSeries.orderTop_zero]
    exact le_top
  neg_mem' {a} ha := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (-a)).orderTop
    rw [map_neg, HahnSeries.orderTop_neg]
    exact ha
  mem_or_inv_mem' a := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ a).orderTop ∨
      0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ a⁻¹).orderTop
    by_cases ha0 : a = 0
    · left; rw [ha0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · have hne : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
      obtain ⟨m, hm, hinv⟩ := laurentSeries_orderTop_add_inv hne
      rw [map_inv₀, hm, hinv]
      rcases le_total (0 : ℤ) m with h | h
      · left; exact WithTop.coe_le_coe.mpr h
      · right; exact WithTop.coe_le_coe.mpr (by omega)

theorem constExtValSubring_ne_top {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    constExtValSubring (K := K) P₀ hP₀ ht₀ ≠ ⊤ := by
  intro htop
  let z : FractionRing (K ⊗[k] F) :=
    algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) ((1 : K) ⊗ₜ[k] t₀⁻¹)
  have hz : z ∈ constExtValSubring (K := K) P₀ hP₀ ht₀ := htop ▸ trivial
  change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).orderTop at hz
  have hmap : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z =
      HahnSeries.single (-1 : ℤ) (1 : K) := by
    dsimp only [z]
    rw [constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one, one_mul,
      map_inv₀, P₀.laurentSeriesExpansion_uniformizer hP₀ ht₀, map_inv₀]
    have h1 : laurentSeriesMapRingHom (algebraMap k K) (HahnSeries.single (1 : ℤ) (1 : k)) =
        HahnSeries.single (1 : ℤ) (1 : K) := by
      ext n; by_cases hn : n = 1 <;> simp [hn]
    rw [h1]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  rw [hmap, HahnSeries.orderTop_single (one_ne_zero : (1 : K) ≠ 0)] at hz
  have : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp hz
  omega

/-- **Canonical Constant-Extension Place**: for any algebraic function field `F / k`, any (possibly
transcendental) constant extension `K / k` with `IsDomain (K ⊗[k] F)`, and any degree-one place
`P₀ : Place k F`, constructs the canonical degree-one place of `FractionRing (K ⊗[k] F)` over `K`
lying above `P₀`. -/
noncomputable def constExtPlace {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) :
    Place K (FractionRing (K ⊗[k] F)) :=
  let ht₀ := (P₀.ord_surjective 1).choose_spec
  Place.ofValuationSubring (A := constExtValSubring (K := K) P₀ hP₀ ht₀)
    (isFunctionField_fractionRing_tensorProduct hF K)
    (fun c ↦ by
      change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀
        (algebraMap K (FractionRing (K ⊗[k] F)) c)).orderTop
      rw [constExtFracToLaurent_algebraMap_left]
      exact HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
        have hn' : n < 0 := WithTop.coe_lt_coe.mp hn
        rw [laurentSeries_coeff_algebraMap]
        simp [hn'.ne])
    (constExtValSubring_ne_top (K := K) P₀ hP₀ ht₀)

/-- `constExtPlace` restricts on `1 ⊗ f` (`f ∈ F`) identically to `P₀`. -/
theorem mem_integers_constExtPlace_right {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (P₀ : Place k F) (hP₀ : P₀.degree = 1) (f : F) :
    algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) ((1 : K) ⊗ₜ[k] f) ∈
        (constExtPlace hF K P₀ hP₀).integers ↔ f ∈ P₀.integers := by
  let ht₀ := (P₀.ord_surjective 1).choose_spec
  rw [constExtPlace, Place.integers_ofValuationSubring]
  change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀
      (algebraMap (K ⊗[k] F) _ ((1 : K) ⊗ₜ[k] f))).orderTop ↔ f ∈ P₀.integers
  rw [constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one, one_mul,
    laurentSeriesMapRingHom_orderTop_of_injective, HahnSeries.le_orderTop_iff_forall,
    Place.mem_integers_iff, ← P₀.valuation_laurentSeriesExpansion hP₀ ht₀ f,
    _root_.LaurentSeries.valuation_le_one_iff]
  exact ⟨fun h n hn ↦ h n (WithTop.coe_lt_coe.mpr hn), fun h n hn ↦ h n (WithTop.coe_lt_coe.mp hn)⟩

/-- `constExtPlace` is injective on degree-one places of `F / k`. -/
theorem constExtPlace_injective {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    {P₁ P₂ : Place k F} (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1)
    (heq : constExtPlace hF K P₁ hP₁ = constExtPlace hF K P₂ hP₂) : P₁ = P₂ :=
  Place.eq_of_integers_le fun f hf ↦ by
    rw [← mem_integers_constExtPlace_right hF K P₁ hP₁, heq,
      mem_integers_constExtPlace_right hF K P₂ hP₂] at hf
    exact hf

/-- Every constant-extension place `constExtPlace hF K P₀ hP₀` has degree `1` over `K`. -/
theorem degree_constExtPlace {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) :
    (constExtPlace hF K P₀ hP₀).degree = 1 := by
  let ht₀ := (P₀.ord_surjective 1).choose_spec
  rw [Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
  intro z hz
  have hz_ord : 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).orderTop := by
    rw [constExtPlace, Place.integers_ofValuationSubring] at hz; exact hz
  set c : K := (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).coeff 0
  refine ⟨c, ?_⟩
  let w : FractionRing (K ⊗[k] F) := z - algebraMap K (FractionRing (K ⊗[k] F)) c
  change (constExtPlace hF K P₀ hP₀).valuation w < 1
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]; exact zero_lt_one
  · have hpos : (0 : WithTop ℤ) < (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ w).orderTop := by
      have hw_map : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ w =
          constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z - algebraMap K (LaurentSeries K) c := by
        dsimp only [w]; rw [map_sub, constExtFracToLaurent_algebraMap_left]
      have hge1 : (1 : WithTop ℤ) ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ w).orderTop := by
        refine HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_
        have hn' : n < 1 := WithTop.coe_lt_coe.mp hn
        rw [hw_map, HahnSeries.coeff_sub, laurentSeries_coeff_algebraMap]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hlt | rfl
        · have hz0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
            (hz_ord.trans_lt' (WithTop.coe_lt_coe.mpr hlt))
          simp [hz0, hlt.ne]
        · simp [c]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hge1
    have hwinv_not : w⁻¹ ∉ (constExtPlace hF K P₀ hP₀).integers := by
      rw [constExtPlace, Place.integers_ofValuationSubring]
      change ¬ 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ w⁻¹).orderTop
      have hne : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ w ≠ 0 := (_root_.map_ne_zero _).mpr hw0
      obtain ⟨m, hm, hinv⟩ := laurentSeries_orderTop_add_inv hne
      rw [hm] at hpos
      rw [map_inv₀, hinv]
      have hm_pos : 0 < m := WithTop.coe_lt_coe.mp hpos
      intro hle
      have : (0 : ℤ) ≤ -m := WithTop.coe_le_coe.mp hle
      omega
    have hv_le : (constExtPlace hF K P₀ hP₀).valuation w ≤ 1 := by
      rw [← Place.mem_integers_iff, constExtPlace, Place.integers_ofValuationSubring]
      exact hpos.le
    refine lt_of_le_of_ne hv_le fun hv1 ↦ hwinv_not ?_
    rw [Place.mem_integers_iff, map_inv₀, hv1, inv_one]

/-- **Frobenius Invariance of `ZMod ℓ`-Rational Constant Places**: for any degree-one place `P₀` of
`F / ZMod ℓ` and any perfect `ZMod ℓ`-field `K`, `constExtPlace hF K P₀ hP₀` is fixed by
`coeffFrobeniusEquiv ℓ F K`. -/
theorem constExtPlace_coeffFrobeniusEquiv_iff {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F]
    [Algebra (ZMod ℓ) F] (hF : IsFunctionField (ZMod ℓ) F)
    (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K] [IsDomain (K ⊗[ZMod ℓ] F)]
    (P₀ : Place (ZMod ℓ) F) (hP₀ : P₀.degree = 1) (g : FractionRing (K ⊗[ZMod ℓ] F)) :
    g ∈ (constExtPlace hF K P₀ hP₀).integers ↔
      coeffFrobeniusEquiv ℓ F K g ∈ (constExtPlace hF K P₀ hP₀).integers := by
  let _ : CharP K ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) K).injective ℓ
  let _ : ExpChar K ℓ := .prime Fact.out
  let ht₀ := (P₀.ord_surjective 1).choose_spec
  let σL : LaurentSeries K →+* LaurentSeries K := laurentSeriesMapRingHom (frobenius K ℓ)
  have hcomm :
      (constExtFracToLaurent (K := K) P₀ hP₀ ht₀).comp (coeffFrobeniusEquiv ℓ F K).toRingHom =
        σL.comp (constExtFracToLaurent (K := K) P₀ hP₀ ht₀) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (K ⊗[ZMod ℓ] F))
    apply Algebra.TensorProduct.ringHom_ext
    · ext x n
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeLeftRingHom_apply]
      rw [coeffFrobeniusEquiv_algebraMap, constExtFracToLaurent_algebraMap,
        constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul,
        constExtTensorToLaurent_tmul, map_one, map_one, mul_one, mul_one]
      change (algebraMap K (LaurentSeries K) (x ^ ℓ)).coeff n =
        ((algebraMap K (LaurentSeries K) x).coeff n) ^ ℓ
      rw [laurentSeries_coeff_algebraMap, laurentSeries_coeff_algebraMap]
      split_ifs
      · rfl
      · exact (zero_pow (Fact.out : ℓ.Prime).ne_zero).symm
    · ext x n
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [coeffFrobeniusEquiv_algebraMap, one_pow, constExtFracToLaurent_algebraMap,
        constExtTensorToLaurent_tmul, map_one, one_mul]
      change algebraMap (ZMod ℓ) K ((P₀.laurentSeriesExpansion hP₀ ht₀ x).coeff n) =
        (algebraMap (ZMod ℓ) K ((P₀.laurentSeriesExpansion hP₀ ht₀ x).coeff n)) ^ ℓ
      rw [← map_pow, ZMod.pow_card]
  have hmap_g : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (coeffFrobeniusEquiv ℓ F K g) =
      σL (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ g) :=
    RingHom.congr_fun hcomm g
  rw [constExtPlace, Place.integers_ofValuationSubring]
  change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ g).orderTop ↔
    0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (coeffFrobeniusEquiv ℓ F K g)).orderTop
  rw [hmap_g, laurentSeriesMapRingHom_orderTop_of_injective]

section GeomToConstExt

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- Canonical `K_mod`-algebra isomorphism between
`FractionRing (K_mod ⊗[𝔽̄_ℓ] GeomFunctionField (ZMod ℓ) F_mod)` and
`FractionRing (K_mod ⊗[ZMod ℓ] F_mod)` for any field `K_mod` extending `𝔽̄_ℓ`. -/
noncomputable def geomTensorFracEquiv {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (K_mod : Type v) [Field K_mod] [Algebra (ZMod ℓ) K_mod]
    [Algebra (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsScalarTower (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) K_mod] :
    let Fbar := GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod
    have : IsDomain (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar) := by
      let _ := isGeometricallyReduced_of_perfectField
        (isFunctionField_geomFunctionField hF_mod hex_mod)
      let _ : IsDomain (Fbar ⊗[AlgebraicClosure (ZMod ℓ)] K_mod) :=
        isDomain_tensorProduct_of_isGeometricallyReduced
          (isIntegrallyClosedIn_geomFunctionField hF_mod hex_mod) K_mod
      exact (Algebra.TensorProduct.comm
        (AlgebraicClosure (ZMod ℓ)) K_mod Fbar).toMulEquiv.isDomain _
    FractionRing (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar) ≃+*
      FractionRing (K_mod ⊗[ZMod ℓ] F_mod) := by
  intro Fbar
  let _ := isGeometricallyReduced_of_perfectField (isFunctionField_geomFunctionField hF_mod hex_mod)
  let _ : IsDomain (Fbar ⊗[AlgebraicClosure (ZMod ℓ)] K_mod) :=
    isDomain_tensorProduct_of_isGeometricallyReduced
      (isIntegrallyClosedIn_geomFunctionField hF_mod hex_mod) K_mod
  let _ : IsDomain (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar) :=
    (Algebra.TensorProduct.comm (AlgebraicClosure (ZMod ℓ)) K_mod Fbar).toMulEquiv.isDomain _
  let j : (F_mod ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) ≃ₐ[AlgebraicClosure (ZMod ℓ)] Fbar :=
    AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom (AlgebraicClosure (ZMod ℓ))
        (F_mod ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) Fbar)
      (algebraMap_tensor_geomFunctionField_bijective hF_mod hex_mod)
  let j' : Fbar ≃ₐ[AlgebraicClosure (ZMod ℓ)] (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod) :=
    AlgEquiv.ofRingEquiv
      (f := j.symm.toRingEquiv.trans
        (Algebra.TensorProduct.comm (ZMod ℓ) F_mod (AlgebraicClosure (ZMod ℓ))).toRingEquiv)
      fun c ↦ by
        have hc : algebraMap (AlgebraicClosure (ZMod ℓ)) Fbar c = j (1 ⊗ₜ[ZMod ℓ] c) :=
          IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
            (F_mod ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) Fbar c
        rw [hc, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv,
          AlgEquiv.symm_apply_apply]
        rfl
  let e1 : (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar) ≃ₐ[K_mod]
      (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod)) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : K_mod ≃ₐ[K_mod] K_mod) j'
  let e2 : (K_mod ⊗[AlgebraicClosure (ZMod ℓ)]
      (AlgebraicClosure (ZMod ℓ) ⊗[ZMod ℓ] F_mod)) ≃ₐ[K_mod]
      (K_mod ⊗[ZMod ℓ] F_mod) :=
    Algebra.TensorProduct.cancelBaseChange (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) K_mod K_mod F_mod
  exact IsFractionRing.ringEquivOfRingEquiv (e1.trans e2).toRingEquiv

/-- Injective constant-place embedding
`Place 𝔽̄_ℓ (GeomFunctionField F_mod) → Place K_mod (FractionRing (K_mod ⊗ F_mod))` for any
field `K_mod` extending `𝔽̄_ℓ`. -/
noncomputable def geomPlaceToConstExt {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (K_mod : Type v) [Field K_mod] [Algebra (ZMod ℓ) K_mod]
    [Algebra (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsScalarTower (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (P₀ : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod)) :
    Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) := by
  let Fbar := GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod
  let hFbar := isFunctionField_geomFunctionField hF_mod hex_mod
  let _ := isGeometricallyReduced_of_perfectField hFbar
  let _ : IsDomain (Fbar ⊗[AlgebraicClosure (ZMod ℓ)] K_mod) :=
    isDomain_tensorProduct_of_isGeometricallyReduced
      (isIntegrallyClosedIn_geomFunctionField hF_mod hex_mod) K_mod
  let _ : IsDomain (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar) :=
    (Algebra.TensorProduct.comm (AlgebraicClosure (ZMod ℓ)) K_mod Fbar).toMulEquiv.isDomain _
  let eF := geomTensorFracEquiv hF_mod hex_mod K_mod
  have hcomm : ∀ c : K_mod,
      eF (algebraMap K_mod (FractionRing (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar)) c) =
        algebraMap K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) ((RingEquiv.refl K_mod) c) :=
    fun c ↦ by
      rw [RingEquiv.refl_apply,
        IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar)
          (FractionRing (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar)),
        IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] F_mod)
          (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))]
      dsimp only [eF, geomTensorFracEquiv]
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      congr 1
      exact AlgEquiv.commutes _ c
  exact Place.equivOfRingEquiv (RingEquiv.refl K_mod) eF hcomm
    (constExtPlace hFbar K_mod P₀ (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hFbar))

/-- `geomPlaceToConstExt` is injective. -/
theorem geomPlaceToConstExt_injective {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (K_mod : Type v) [Field K_mod] [Algebra (ZMod ℓ) K_mod]
    [Algebra (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsScalarTower (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)] :
    Function.Injective (geomPlaceToConstExt hF_mod hex_mod K_mod) := by
  intro P₁ P₂ h
  let Fbar := GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod
  let hFbar := isFunctionField_geomFunctionField hF_mod hex_mod
  let _ := isGeometricallyReduced_of_perfectField hFbar
  let _ : IsDomain (Fbar ⊗[AlgebraicClosure (ZMod ℓ)] K_mod) :=
    isDomain_tensorProduct_of_isGeometricallyReduced
      (isIntegrallyClosedIn_geomFunctionField hF_mod hex_mod) K_mod
  let _ : IsDomain (K_mod ⊗[AlgebraicClosure (ZMod ℓ)] Fbar) :=
    (Algebra.TensorProduct.comm (AlgebraicClosure (ZMod ℓ)) K_mod Fbar).toMulEquiv.isDomain _
  dsimp only [geomPlaceToConstExt] at h
  exact constExtPlace_injective hFbar K_mod _ _ ((Place.equivOfRingEquiv _ _ _).injective h)

/-- Every constant `𝔽̄_ℓ`-place in `FractionRing (K_mod ⊗[ZMod ℓ] F_mod)` has degree `1`. -/
theorem degree_geomPlaceToConstExt {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (K_mod : Type v) [Field K_mod] [Algebra (ZMod ℓ) K_mod]
    [Algebra (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsScalarTower (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (P₀ : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod)) :
    (geomPlaceToConstExt hF_mod hex_mod K_mod P₀).degree = 1 := by
  dsimp only [geomPlaceToConstExt]
  rw [Place.degree_equivOfRingEquiv]
  exact degree_constExtPlace _ _ _ _

/-- **Abundant Constant `𝔽̄_ℓ`-Places and Nonspecial Constant Divisor**: over any algebraically
closed extension `K_mod` of `𝔽̄_ℓ` (including `FormalLaurentMod ℓ`), there exist `2g` constant
`𝔽̄_ℓ`-places disjoint from any prescribed finite set `badPts₀`, and a subset `S₀` of `g` such
constant `𝔽̄_ℓ`-places whose base-changed image `S_K` gives a divisor `WeilDivisor.ofFinset S_K` of
`Divisor.dim = 1` in `FractionRing (K_mod ⊗[ZMod ℓ] F_mod)`. -/
theorem exists_nonspecial_constExt_ofFinset {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (K_mod : Type v) [Field K_mod] [IsAlgClosed K_mod] [Algebra (ZMod ℓ) K_mod]
    [Algebra (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsScalarTower (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (badPts₀ : Finset (Place (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod))) :
    ∃ (S₀ : Finset (Place (AlgebraicClosure (ZMod ℓ))
        (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod)))
      (S_K : Finset (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))),
      Disjoint S₀ badPts₀ ∧
      (∀ Q, Q ∈ S_K ↔ ∃ P₀ ∈ S₀, geomPlaceToConstExt hF_mod hex_mod K_mod P₀ = Q) ∧
      S_K.card = genus K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) ∧
      Divisor.degree (WeilDivisor.ofFinset S_K :
        Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))) =
        genus K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) ∧
      Divisor.dim (WeilDivisor.ofFinset S_K :
        Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))) = 1 := by
  classical
  let hFbar := isFunctionField_geomFunctionField hF_mod hex_mod
  let hFK := isFunctionField_fractionRing_tensorProduct hF_mod K_mod
  set gK := genus K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))
  obtain ⟨T₀, hT₀disj, _, hT₀card⟩ :=
    exists_finset_degree_one_places_disjoint_ge hFbar badPts₀ (2 * gK)
  let ι := geomPlaceToConstExt hF_mod hex_mod K_mod
  have hι_inj : Function.Injective ι := geomPlaceToConstExt_injective hF_mod hex_mod K_mod
  let T_K := T₀.image ι
  have hTK_deg : ∀ P ∈ T_K, P.degree = 1 := fun P hP ↦ by
    obtain ⟨P₀, _, rfl⟩ := Finset.mem_image.mp hP
    exact degree_geomPlaceToConstExt hF_mod hex_mod K_mod P₀
  have hTK_card : 2 * gK ≤ T_K.card := by
    rw [Finset.card_image_of_injective T₀ hι_inj]; exact hT₀card
  obtain ⟨S_K, hSK_sub, hSK_card, hSK_deg, hSK_dim, _⟩ :=
    exists_ofFinset_degree_eq_genus_dim_eq_one hFK isIntegrallyClosedIn_of_isAlgClosed
      hTK_deg hTK_card
  let S₀ : Finset _ := T₀.filter fun P₀ ↦ ι P₀ ∈ S_K
  have hS₀_img : ∀ Q, Q ∈ S_K ↔ ∃ P₀ ∈ S₀, ι P₀ = Q := fun Q ↦ by
    simp only [S₀, Finset.mem_filter]
    refine ⟨fun hQ ↦ ?_, fun ⟨_, ⟨_, hmem⟩, hQ⟩ ↦ hQ ▸ hmem⟩
    obtain ⟨P₀, hP₀T, rfl⟩ := Finset.mem_image.mp (hSK_sub hQ)
    exact ⟨P₀, ⟨hP₀T, hQ⟩, rfl⟩
  exact ⟨S₀, S_K, Finset.disjoint_of_subset_left (Finset.filter_subset _ T₀) hT₀disj,
    hS₀_img, hSK_card, hSK_deg, hSK_dim⟩

end GeomToConstExt

section FormalTateCuspPlaces

/-- Coordinate-ring homomorphism `ModCurveCoordRing M ℓ →ₐ[ZMod ℓ] LaurentSeries 𝔽̄_ℓ` induced by
`TateCuspMorphism.formalTateCurveToYOne`. -/
noncomputable def tateCuspCoordHom {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    (ζ : AlgebraicClosure (ZMod ℓ)) (hζ : IsPrimitiveRoot ζ M) :
    ModCurveCoordRing M ℓ →ₐ[ZMod ℓ] LaurentSeries (AlgebraicClosure (ZMod ℓ)) := by
  let fR : ZMod ℓ →+* AlgebraicClosure (ZMod ℓ) := algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))
  let fCusp := formalTateCurveToYOne fR h4 ζ hζ
  let gBase : Spec (.of (WithAbs (laurentSeriesAbs (AlgebraicClosure (ZMod ℓ))))) ⟶
      (EllObj.yOne (Spec (.of (ZMod ℓ))) M).base := fCusp.base
  let φ_abs : ModCurveCoordRing M ℓ →+*
      WithAbs (laurentSeriesAbs (AlgebraicClosure (ZMod ℓ))) :=
    (gBase.appTop ≫ (Scheme.ΓSpecIso (.of _)).hom).hom
  let φ_laur : ModCurveCoordRing M ℓ →+* LaurentSeries (AlgebraicClosure (ZMod ℓ)) :=
    (WithAbs.equiv (laurentSeriesAbs (AlgebraicClosure (ZMod ℓ)))).toRingHom.comp φ_abs
  exact
    { φ_laur with
      commutes' := fun c ↦ by
        change φ_laur (algebraMap (ZMod ℓ) (ModCurveCoordRing M ℓ) c) =
          algebraMap (ZMod ℓ) (LaurentSeries (AlgebraicClosure (ZMod ℓ))) c
        rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast] }

/-- Evaluation point `ModCurveCoordRing M ℓ →ₐ[ZMod ℓ] FormalLaurentMod ℓ` attached to the formal
Tate curve `(Tate(q), ζ)` on `Y₁(M)`. -/
noncomputable def tateCuspPointMod {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    (ζ : AlgebraicClosure (ZMod ℓ)) (hζ : IsPrimitiveRoot ζ M) :
    ModCurveCoordRing M ℓ →ₐ[ZMod ℓ] FormalLaurentMod ℓ where
  __ := (algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)).comp
    (tateCuspCoordHom h4 ζ hζ).toRingHom
  commutes' c := by
    change ((algebraMap (LaurentSeries (AlgebraicClosure (ZMod ℓ))) (FormalLaurentMod ℓ)).comp
        (tateCuspCoordHom h4 ζ hζ).toRingHom) (algebraMap (ZMod ℓ) (ModCurveCoordRing M ℓ) c) =
      algebraMap (ZMod ℓ) (FormalLaurentMod ℓ) c
    rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast]

/-- Auxiliary `ZMod ℓ`-Frobenius algebra automorphism `c ↦ c ^ ℓ` of a perfect `ZMod ℓ`-field. -/
noncomputable def zmodFrobEquiv (ℓ : ℕ) [Fact ℓ.Prime] (K : Type*) [Field K] [PerfectField K]
    [Algebra (ZMod ℓ) K] : K ≃ₐ[ZMod ℓ] K :=
  let _ : CharP K ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) K).injective ℓ
  let _ : ExpChar K ℓ := .prime Fact.out
  { __ := frobeniusEquiv K ℓ
    commutes' c := by
      change (algebraMap (ZMod ℓ) K c) ^ ℓ = algebraMap (ZMod ℓ) K c
      rw [← map_pow, ZMod.pow_card] }

private theorem coeffFrobeniusEquiv_comm_zmodFrob {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type v) [Field F] [Algebra (ZMod ℓ) F]
    (K : Type v) [Field K] [PerfectField K] [Algebra (ZMod ℓ) K] (c : K) :
    coeffFrobeniusEquiv ℓ F K (algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) c) =
      algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) ((zmodFrobEquiv ℓ K).toRingEquiv c) := by
  simp_rw [IsScalarTower.algebraMap_apply K (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)),
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [coeffFrobeniusEquiv_algebraMap]; rfl

/-- Given any `ZMod ℓ`-point `φ : A →ₐ[ZMod ℓ] K_mod` of an affine model `A` of `F = FractionRing A`
over an algebraically closed field `K_mod`, constructs a degree-one place `Q` of
`FractionRing (K_mod ⊗[ZMod ℓ] F)` centered at `φ` (`1 ⊗ a ∈ Q.integers` and
`Q.valuation (1 ⊗ a - φ a) < 1` for every `a : A`). -/
theorem exists_place_of_affinePoint {ℓ : ℕ} [Fact ℓ.Prime]
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod ℓ) A]
    (hF : IsFunctionField (ZMod ℓ) (FractionRing A))
    (K_mod : Type) [Field K_mod] [IsAlgClosed K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] FractionRing A)]
    (φ : A →ₐ[ZMod ℓ] K_mod) :
    ∃ Q : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A)),
      Q.degree = 1 ∧
      ∀ a : A,
        algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A)
            (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A))
            ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) ∈ Q.integers ∧
        Q.valuation
            (algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A)
                (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A))
                ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) -
              algebraMap K_mod (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A)) (φ a)) < 1 := by
  let E := FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A)
  let hFE : IsFunctionField K_mod E := isFunctionField_fractionRing_tensorProduct hF K_mod
  let incA : K_mod ⊗[ZMod ℓ] A →ₐ[ZMod ℓ] K_mod ⊗[ZMod ℓ] FractionRing A :=
    Algebra.TensorProduct.map (AlgHom.id (ZMod ℓ) K_mod)
      (IsScalarTower.toAlgHom (ZMod ℓ) A (FractionRing A))
  have hincA_tmul : ∀ c a, incA (c ⊗ₜ[ZMod ℓ] a) = c ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a :=
    fun _ _ ↦ rfl
  have hincA_eq : incA.toLinearMap =
      LinearMap.lTensor K_mod (IsScalarTower.toAlgHom (ZMod ℓ) A (FractionRing A)).toLinearMap := by
    ext c a; rfl
  have hincA_inj : Function.Injective incA := by
    change Function.Injective incA.toLinearMap
    rw [hincA_eq]
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom (ZMod ℓ) A (FractionRing A)).toLinearMap
      (IsFractionRing.injective A (FractionRing A))
  let ιE : K_mod ⊗[ZMod ℓ] A →+* E :=
    (algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E).comp incA.toRingHom
  have hιE_inj : Function.Injective ιE :=
    (IsFractionRing.injective (K_mod ⊗[ZMod ℓ] FractionRing A) E).comp hincA_inj
  let ev : K_mod ⊗[ZMod ℓ] A →ₐ[K_mod] K_mod :=
    Algebra.TensorProduct.lift (AlgHom.id K_mod K_mod) φ fun _ _ ↦ mul_comm _ _
  have hev_tmul : ∀ c a, ev (c ⊗ₜ[ZMod ℓ] a) = c * φ a := fun c a ↦
    Algebra.TensorProduct.lift_tmul (AlgHom.id K_mod K_mod) φ _ c a
  have hev_surj : Function.Surjective ev := fun c ↦
    ⟨c ⊗ₜ[ZMod ℓ] 1, by rw [hev_tmul, map_one, mul_one]⟩
  have hker_max : (RingHom.ker ev.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev.toRingHom hev_surj
  have hker_ne_bot : RingHom.ker ev.toRingHom ≠ ⊥ := by
    intro hbot
    have hev_inj : Function.Injective ev :=
      (RingHom.injective_iff_ker_eq_bot (f := ev.toRingHom)).mpr hbot
    have hincR_inj : Function.Injective (fun a : A ↦ (1 : K_mod) ⊗ₜ[ZMod ℓ] a) := by
      have h1 : (fun a : A ↦ (1 : K_mod) ⊗ₜ[ZMod ℓ] a) =
          (LinearMap.rTensor A (Algebra.linearMap (ZMod ℓ) K_mod)).comp
            (TensorProduct.lid (ZMod ℓ) A).symm.toLinearMap := by
        ext a; simp
      rw [h1]
      exact (Module.Flat.rTensor_preserves_injective_linearMap
        (Algebra.linearMap (ZMod ℓ) K_mod) (algebraMap (ZMod ℓ) K_mod).injective).comp
        (TensorProduct.lid (ZMod ℓ) A).symm.injective
    have hφ_inj : Function.Injective φ := fun a₁ a₂ ha ↦
      hincR_inj (hev_inj (by rw [hev_tmul, hev_tmul, one_mul, one_mul, ha]))
    have hA_in_K : ∀ a : A,
        algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E
            ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) =
          algebraMap K_mod E (φ a) := fun a ↦ by
      have hw : ((1 : K_mod) ⊗ₜ[ZMod ℓ] a : K_mod ⊗[ZMod ℓ] A) = (φ a) ⊗ₜ[ZMod ℓ] 1 :=
        hev_inj (by rw [hev_tmul, hev_tmul, one_mul, map_one, mul_one])
      have hι : ιE ((1 : K_mod) ⊗ₜ[ZMod ℓ] a) = ιE ((φ a) ⊗ₜ[ZMod ℓ] 1) := congrArg ιE hw
      rw [IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] FractionRing A) E,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      simpa only [ιE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hincA_tmul,
        map_one] using hι
    have hF_in_K : ∀ x : FractionRing A, ∃ c : K_mod,
        algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E ((1 : K_mod) ⊗ₜ[ZMod ℓ] x) =
          algebraMap K_mod E c := fun x ↦ by
      obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) x
      have hd0 : d.1 ≠ 0 := nonZeroDivisors.ne_zero d.2
      have hφd0 : φ d.1 ≠ 0 := fun h0 ↦ hd0 (hφ_inj (h0.trans (map_zero φ).symm))
      have hKφd0 : algebraMap K_mod E (φ d.1) ≠ 0 := (_root_.map_ne_zero _).mpr hφd0
      refine ⟨φ a / φ d.1, ?_⟩
      rw [map_div₀]
      apply mul_right_cancel₀ hKφd0
      rw [div_mul_cancel₀ _ hKφd0, ← hA_in_K, ← hA_in_K, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (fun y ↦
        algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E ((1 : K_mod) ⊗ₜ[ZMod ℓ] y)) hd
    have hT_in_K : ∀ w : K_mod ⊗[ZMod ℓ] FractionRing A, ∃ c : K_mod,
        algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E w = algebraMap K_mod E c := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul c x =>
        obtain ⟨cx, hcx⟩ := hF_in_K x
        refine ⟨c * cx, ?_⟩
        rw [map_mul, ← hcx]
        have hce : algebraMap K_mod E c =
            algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E (c ⊗ₜ[ZMod ℓ] 1) := by
          rw [IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] FractionRing A) E]; rfl
        rw [hce, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add w₁ w₂ h₁ h₂ =>
        obtain ⟨c₁, hc₁⟩ := h₁
        obtain ⟨c₂, hc₂⟩ := h₂
        exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂]⟩
    have hE_alg : ∀ z : E, IsAlgebraic K_mod z := fun z ↦ by
      obtain ⟨⟨u, s⟩, hs⟩ :=
        IsLocalization.surj (nonZeroDivisors (K_mod ⊗[ZMod ℓ] FractionRing A)) z
      obtain ⟨cu, hcu⟩ := hT_in_K u
      obtain ⟨cs, hcs⟩ := hT_in_K s.1
      have hcs0 : algebraMap K_mod E cs ≠ 0 := by
        rw [← hcs]
        exact (map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr (nonZeroDivisors.ne_zero s.2)
      have hz_eq : z = algebraMap K_mod E (cu / cs) := by
        rw [map_div₀]
        apply mul_right_cancel₀ hcs0
        rw [div_mul_cancel₀ _ hcs0, ← hcs, ← hcu]
        exact hs
      rw [hz_eq]
      exact isAlgebraic_algebraMap _
    obtain ⟨x, hx⟩ := hFE.exists_transcendental
    exact hx (hE_alg x)
  let B : Subring E := ιE.range
  let eB : (K_mod ⊗[ZMod ℓ] A) ≃+* B := RingEquiv.ofBijective (ιE.rangeRestrict)
    ⟨fun x y h ↦ hιE_inj (congrArg Subtype.val h), ιE.rangeRestrict_surjective⟩
  let P_B : Ideal B := (RingHom.ker ev.toRingHom).map eB.toRingHom
  have hPB_prime : P_B.IsPrime := (Ideal.map_isMaximal_of_equiv eB).isPrime
  obtain ⟨V, hBV, hPBV⟩ := Ideal.image_subset_nonunits_valuationSubring P_B hPB_prime.ne_top
  have hK_le : ∀ c : K_mod, algebraMap K_mod E c ∈ V := fun c ↦ by
    have hmemB : algebraMap K_mod E c ∈ B := ⟨c ⊗ₜ[ZMod ℓ] 1, by
      change algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E (incA (c ⊗ₜ[ZMod ℓ] 1)) = _
      rw [hincA_tmul, map_one,
        IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] FractionRing A) E]
      rfl⟩
    exact hBV hmemB
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hne : ∃ w ∈ RingHom.ker ev.toRingHom, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hker_ne_bot (eq_bot_iff.mpr fun w hw ↦ hall w hw)
    obtain ⟨w, hw_ker, hw0⟩ := hne
    have hmem_non : (eB w : E) ∈ V.nonunits :=
      hPBV ⟨eB w, Ideal.mem_map_of_mem eB.toRingHom hw_ker, rfl⟩
    have heBw_ne : (eB w : E) ≠ 0 := fun h0 ↦ hw0 (hιE_inj (h0.trans (map_zero _).symm))
    rcases V.mem_nonunits_iff_or.mp hmem_non with h0 | hnot
    · exact heBw_ne h0
    · exact hnot (htop ▸ trivial)
  let Q : Place K_mod E := Place.ofValuationSubring hFE hK_le hV_ne_top
  refine ⟨Q, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE, fun a ↦ ?_⟩
  have ha_memB : algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E
      ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) ∈ B :=
    ⟨(1 : K_mod) ⊗ₜ[ZMod ℓ] a, by change algebraMap _ E (incA _) = _; rw [hincA_tmul]⟩
  have ha_int : algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E
      ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) ∈ Q.integers := by
    rw [Place.integers_ofValuationSubring]
    exact hBV ha_memB
  refine ⟨ha_int, ?_⟩
  let diff0 : K_mod ⊗[ZMod ℓ] A := (1 : K_mod) ⊗ₜ[ZMod ℓ] a - (φ a) ⊗ₜ[ZMod ℓ] 1
  have hdiff_ker : diff0 ∈ RingHom.ker ev.toRingHom := by
    change ev diff0 = 0
    rw [map_sub, hev_tmul, hev_tmul, one_mul, map_one, mul_one, sub_self]
  have hdiff_eq : (eB diff0 : E) =
      algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A) E
        ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) -
      algebraMap K_mod E (φ a) := by
    change ιE diff0 = _
    rw [map_sub]
    change algebraMap _ E (incA ((1 : K_mod) ⊗ₜ[ZMod ℓ] a)) -
        algebraMap _ E (incA ((φ a) ⊗ₜ[ZMod ℓ] 1)) = _
    rw [hincA_tmul, hincA_tmul, map_one,
      IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] FractionRing A) E,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hmem_non : (eB diff0 : E) ∈ V.nonunits :=
    hPBV ⟨eB diff0, Ideal.mem_map_of_mem eB.toRingHom hdiff_ker, rfl⟩
  rw [← hdiff_eq]
  rcases V.mem_nonunits_iff_or.mp hmem_non with h0 | hnot
  · rw [h0, map_zero]; exact zero_lt_one
  · have hv_le : Q.valuation (eB diff0 : E) ≤ 1 := by
      rw [← Place.mem_integers_iff, Place.integers_ofValuationSubring]
      exact hBV (eB diff0).2
    refine lt_of_le_of_ne hv_le fun hv1 ↦ hnot ?_
    rw [← Place.integers_ofValuationSubring hFE hK_le hV_ne_top, Place.mem_integers_iff,
      map_inv₀, hv1, inv_one]

/-- Generic Frobenius-shifted affine point and constant cusp triple `(Q_q, Q_s, Q_inf)` over any
perfect algebraically closed `ZMod ℓ`-field `K_mod`. -/
theorem exists_frobShift_and_cusp_places {ℓ : ℕ} [Fact ℓ.Prime]
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod ℓ) A]
    (hF : IsFunctionField (ZMod ℓ) (FractionRing A))
    (K_mod : Type) [Field K_mod] [IsAlgClosed K_mod] [PerfectField K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] FractionRing A)]
    (φ : A →ₐ[ZMod ℓ] K_mod) (P_inf : Place (ZMod ℓ) (FractionRing A)) (hP_inf : P_inf.degree = 1)
    (s : ℕ) :
    ∃ (Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A))),
      Q_q.degree = 1 ∧ Q_s.degree = 1 ∧ Q_inf.degree = 1 ∧
      (∀ g : FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A),
        g ∈ Q_q.integers ↔ (coeffFrobeniusEquiv ℓ (FractionRing A) K_mod)^[s] g ∈ Q_s.integers) ∧
      (∀ g : FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A),
        g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ (FractionRing A) K_mod g ∈ Q_inf.integers) ∧
      (∀ a : A,
        algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A)
            (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A))
            ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) ∈ Q_q.integers ∧
        Q_q.valuation
            (algebraMap (K_mod ⊗[ZMod ℓ] FractionRing A)
                (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A))
                ((1 : K_mod) ⊗ₜ[ZMod ℓ] algebraMap A (FractionRing A) a) -
              algebraMap K_mod (FractionRing (K_mod ⊗[ZMod ℓ] FractionRing A)) (φ a)) < 1) := by
  obtain ⟨Q_q, hQq, hQq_eval⟩ := exists_place_of_affinePoint hF K_mod φ
  let σ := (zmodFrobEquiv ℓ K_mod).toRingEquiv
  let τ := coeffFrobeniusEquiv ℓ (FractionRing A) K_mod
  let ePlace := Place.equivOfRingEquiv σ τ
    (coeffFrobeniusEquiv_comm_zmodFrob (FractionRing A) K_mod)
  let Q_s := ePlace^[s] Q_q
  let Q_inf := constExtPlace hF K_mod P_inf hP_inf
  have hQs : Q_s.degree = 1 :=
    Q_s.degree_eq_one_of_isAlgClosed_of_isFunctionField
      (isFunctionField_fractionRing_tensorProduct hF K_mod)
  have hshift : ∀ g, g ∈ Q_q.integers ↔ (⇑τ)^[s] g ∈ Q_s.integers := by
    have hmem : ∀ k (P : Place K_mod _) (g : _),
        g ∈ P.integers ↔ (⇑τ)^[k] g ∈ (ePlace^[k] P).integers := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        intro P g
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hstep : (⇑τ)^[k] g ∈ (ePlace^[k] P).integers ↔
            τ ((⇑τ)^[k] g) ∈ (ePlace (ePlace^[k] P)).integers := by
          rw [Place.mem_integers_iff, Place.mem_integers_iff]
          dsimp only [ePlace]
          rw [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply]
        exact (ih P g).trans hstep
    exact hmem s Q_q
  exact ⟨Q_q, Q_s, Q_inf, hQq, hQs, degree_constExtPlace hF K_mod P_inf hP_inf,
    hshift, constExtPlace_coeffFrobeniusEquiv_iff hF K_mod P_inf hP_inf, hQq_eval⟩

private theorem exists_isPrimitiveRoot_algClosure_zmod {M ℓ : ℕ} [Fact ℓ.Prime]
    (hℓM : ¬ ℓ ∣ M) : ∃ ζ : AlgebraicClosure (ZMod ℓ), IsPrimitiveRoot ζ M := by
  have hM_unit : IsUnit (M : ZMod ℓ) :=
    isUnit_iff_ne_zero.mpr ((ZMod.natCast_eq_zero_iff M ℓ).not.mpr hℓM)
  have hMk_unit : IsUnit (M : AlgebraicClosure (ZMod ℓ)) := by
    simpa only [map_natCast] using hM_unit.map (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)))
  have : NeZero (M : AlgebraicClosure (ZMod ℓ)) := ⟨hMk_unit.ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod ℓ)) M

/-- **Formal Tate Curve Cusp Places `(Q_q, Q_s, Q_inf)` over `FormalLaurentMod ℓ`**: from
`TateCuspMorphism.formalTateCurveToYOne` (at level `M ≥ 4`, `¬ ℓ ∣ M`) and any `ZMod ℓ`-rational
cusp place `P_inf`, constructs `(Q_q, Q_s, Q_inf)` on
`FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ)` satisfying `hQq`, `hQs`,
`hQinf`, `hshift`, and `hinf`, with `Q_q` centered at `(Tate(q), ζ)` and `Q_s` at its `ℓ^s`-th
Frobenius shift `(Tate(q^(ℓ^s)), ζ^(ℓ^s))`. -/
theorem exists_tateCuspPlaces_formalLaurentMod {M ℓ : ℕ} [NeZero M] [Fact ℓ.Prime]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF_mod : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ)]
    (P_inf : Place (ZMod ℓ) (ModCurveFunctionField M ℓ)) (hP_inf : P_inf.degree = 1) (s : ℕ) :
    ∃ (ζ : AlgebraicClosure (ZMod ℓ)) (hζ : IsPrimitiveRoot ζ M)
      (Q_q Q_s Q_inf : Place (FormalLaurentMod ℓ)
        (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ))),
      Q_q.degree = 1 ∧ Q_s.degree = 1 ∧ Q_inf.degree = 1 ∧
      (∀ g : FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ),
        g ∈ Q_q.integers ↔
          (coeffFrobeniusEquiv ℓ (ModCurveFunctionField M ℓ) (FormalLaurentMod ℓ))^[s] g ∈
            Q_s.integers) ∧
      (∀ g : FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ),
        g ∈ Q_inf.integers ↔
          coeffFrobeniusEquiv ℓ (ModCurveFunctionField M ℓ) (FormalLaurentMod ℓ) g ∈
            Q_inf.integers) ∧
      (∀ a : ModCurveCoordRing M ℓ,
        algebraMap (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ)
            (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ))
            ((1 : FormalLaurentMod ℓ) ⊗ₜ[ZMod ℓ]
              algebraMap (ModCurveCoordRing M ℓ) (ModCurveFunctionField M ℓ) a) ∈ Q_q.integers ∧
        Q_q.valuation
            (algebraMap (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ)
                (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ))
                ((1 : FormalLaurentMod ℓ) ⊗ₜ[ZMod ℓ]
                  algebraMap (ModCurveCoordRing M ℓ) (ModCurveFunctionField M ℓ) a) -
              algebraMap (FormalLaurentMod ℓ)
                (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] ModCurveFunctionField M ℓ))
                (tateCuspPointMod h4 ζ hζ a)) < 1) :=
  (exists_isPrimitiveRoot_algClosure_zmod hℓM).elim fun ζ hζ ↦
    ⟨ζ, hζ, exists_frobShift_and_cusp_places (A := ModCurveCoordRing M ℓ) hF_mod
      (FormalLaurentMod ℓ) (tateCuspPointMod h4 ζ hζ) P_inf hP_inf s⟩

end FormalTateCuspPlaces

end ConstantExtensionAndTatePlaces

end PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
