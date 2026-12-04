/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily.OrdinaryIdempotent

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iwasawa Weight Algebras, Hida's Control Theorem, Fourier–Hecke Duality, and Congruence Modules

Algebraic core of Hida's `Λ`-adic ordinary modular form theory over `Λ = R⟦X⟧` and diamond
algebras `R[ZMod (p ^ r)]`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Diamond & weight algebras**: `diamondPolyQuotEquiv`, `diamondPowerSeriesEquiv`,
   `isAdicComplete_zmodPow`, `weightIdeal`, `weightEval`, `ker_weightEval`.
2. **Hida's Control Theorem**: `surjective_of_surjective_mod_ideal`,
   `powerSeries_isUnit_one_add_of_constantCoeff`, `specializationQuotEquiv`,
   `hidaIdemp_specializeEnd_eq_of_lambda_idemp`, `endControlEquiv`, `heckeControlEquiv`,
   `liftEigenformChar`, `eigenformLiftEquiv`.
3. **Fourier–Hecke duality & congruence modules**: `fourierHeckePairing`,
   `fourierHeckeDualityEquiv`, `congruencePushoutEquiv`, `matrixFittingIdeal`,
   `radical_matrixFittingIdeal_eq_radical_annihilator`.
4. **Realizations & counterexamples**: `p = 3, 5` diamond algebras, `ℤ_[3]`/`ℤ_[5]` weights,
   rank-`2` Hecke family, `ℤ/3ℤ` & `ℤ/5ℤ` congruences, `P`-torsion & positive-slope counterexamples.

## References
* H. Hida, Ann. Sci. ÉNS **19** (1986), 231–273; Invent. Math. **85** (1986), 545–613.
* A. Wiles, Invent. Math. **94** (1988), 529–573.

## Tags
Hida theory, Iwasawa algebra, diamond algebra, control theorem, Fourier-Hecke duality, Fitting ideal
-/

public noncomputable section

open scoped BigOperators Pointwise Polynomial PowerSeries
open Polynomial PowerSeries

namespace PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily

/-! ### 1. Iwasawa Weight Algebra `R⟦X⟧`, Diamond Algebras, and Arithmetic Weight Evaluation -/

section DiamondAndWeightAlgebras

/-- `ZMod (p ^ n)` is `(p)`-adically complete for every `p, n : ℕ`. -/
theorem isAdicComplete_zmodPow (p n : ℕ) :
    IsAdicComplete (Ideal.span {(p : ZMod (p ^ n))}) (ZMod (p ^ n)) := by
  let I : Ideal (ZMod (p ^ n)) := Ideal.span {(p : ZMod (p ^ n))}
  have hbot : (I ^ n • (⊤ : Submodule (ZMod (p ^ n)) (ZMod (p ^ n)))) = ⊥ := by
    rw [show I ^ n = ⊥ by
      rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero],
      Submodule.bot_smul]
  have _ : IsHausdorff I (ZMod (p ^ n)) := ⟨fun _ hx ↦ by
    have hxm := hx n; rwa [SModEq.zero, hbot, Submodule.mem_bot] at hxm⟩
  have _ : IsPrecomplete I (ZMod (p ^ n)) := ⟨fun f hf ↦ ⟨f n, fun k ↦ (le_total k n).elim
    (fun h ↦ hf h) fun h ↦ by have h' := hf h; rw [hbot, SModEq.bot] at h'; rw [h']⟩⟩
  exact ⟨⟩

/-- For a prime `p` and `0 < j < p ^ r`, `p ∣ (p ^ r).choose j`. -/
theorem prime_dvd_choose_prime_pow {p r j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjr : j < p ^ r) :
    p ∣ (p ^ r).choose j := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hc := congr_arg (fun f : Polynomial (ZMod p) ↦ f.coeff j)
    (show ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ r)) = 1 + Polynomial.X ^ (p ^ r) by
      simpa [one_pow] using add_pow_char_pow (R := Polynomial (ZMod p)) 1 Polynomial.X p r)
  rw [add_comm (1 : Polynomial (ZMod p)), Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  simp only [hj0.ne', hjr.ne, ↓reduceIte, add_zero] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

section DiamondAlgebras
variable (R : Type*) [CommRing R]

/-- The finite-level diamond polynomial `ω_N(X) = (1 + X) ^ N - 1 ∈ R[X]`. -/
@[expose] def diamondPoly (N : ℕ) : Polynomial R := (1 + Polynomial.X) ^ N - 1

/-- The finite-level diamond power series `ω_N(X) = (1 + X) ^ N - 1 ∈ R⟦X⟧`. -/
@[expose] def diamondSeries (N : ℕ) : PowerSeries R := (1 + PowerSeries.X) ^ N - 1

/-- `diamondPoly R (p ^ r)` is distinguished at any ideal `I` containing `p`. -/
theorem isDistinguishedAt_diamondPoly {p r : ℕ} [Fact p.Prime] {I : Ideal R}
    (hpI : (p : R) ∈ I) : (diamondPoly R (p ^ r)).IsDistinguishedAt I := by
  have hpos : 1 ≤ p ^ r := Nat.one_le_pow r p (Fact.out : p.Prime).pos
  have hcoeff : ∀ j,
      (diamondPoly R (p ^ r)).coeff j = if j = 0 then 0 else ((p ^ r).choose j : R) := fun j ↦ by
    rw [diamondPoly, Polynomial.coeff_sub, add_comm (1 : Polynomial R),
      Polynomial.coeff_X_add_one_pow, Polynomial.coeff_one]; split_ifs with hj <;> simp [hj]
  have hmon : (diamondPoly R (p ^ r)).Monic := by
    rcases subsingleton_or_nontrivial R with _ | _; · exact Subsingleton.elim _ _
    have hx : (1 + Polynomial.X : Polynomial R) = Polynomial.X + Polynomial.C 1 := by
      rw [map_one, add_comm]
    have h1 : ((1 + Polynomial.X : Polynomial R) ^ (p ^ r)).Monic :=
      hx ▸ (Polynomial.monic_X_add_C 1).pow (p ^ r)
    refine Polynomial.Monic.sub_of_left h1 <| lt_of_le_of_lt Polynomial.degree_one_le ?_
    rw [Polynomial.degree_eq_natDegree h1.ne_zero, hx,
      (Polynomial.monic_X_add_C (1 : R)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    exact_mod_cast (by omega : 0 < p ^ r)
  refine ⟨⟨fun {j} hj ↦ ?_⟩, hmon⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim ((diamondPoly R (p ^ r)).coeff j) 0]; exact I.zero_mem
  · have hdeg : (diamondPoly R (p ^ r)).natDegree = p ^ r :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          rw [hcoeff, ite_eq_right_iff.mpr (by omega), Nat.choose_eq_zero_of_lt hk, Nat.cast_zero])
        (by rw [hcoeff, ite_eq_right_iff.mpr (by omega), Nat.choose_self, Nat.cast_one]
            exact one_ne_zero)
    rw [hdeg] at hj; rw [hcoeff]; split_ifs with hj0; · exact I.zero_mem
    rcases prime_dvd_choose_prime_pow (Fact.out : p.Prime) (Nat.pos_of_ne_zero hj0) hj with ⟨_, hc⟩
    rw [hc, Nat.cast_mul]; exact I.mul_mem_right _ hpI

/-- Canonical `R`-algebra evaluation `R[X] →ₐ[R] R[ZMod N]` sending `1 + X ↦ [1]`. -/
@[expose] def diamondPolyToGroupAlg (N : ℕ) : Polynomial R →ₐ[R] AddMonoidAlgebra R (ZMod N) :=
  Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod N) (1 : R) - 1)

private theorem single_one_pow_zmod (N k : ℕ) :
    (AddMonoidAlgebra.single (1 : ZMod N) (1 : R)) ^ k =
      AddMonoidAlgebra.single (k : ZMod N) (1 : R) := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]

/-- **Exact finite-level polynomial diamond algebra isomorphism**:
`R[X] ⧸ ((1 + X) ^ N - 1) ≃ₐ[R] R[ZMod N]` sending `1 + X ↦ [1]`. -/
@[expose] def diamondPolyQuotEquiv (N : ℕ) [NeZero N] :
    (Polynomial R ⧸ Ideal.span {diamondPoly R N}) ≃ₐ[R] AddMonoidAlgebra R (ZMod N) :=
  let J := Ideal.span {diamondPoly R N}; let g := Ideal.Quotient.mk J (1 + Polynomial.X)
  have h1X : diamondPolyToGroupAlg R N (1 + Polynomial.X) =
      AddMonoidAlgebra.single (1 : ZMod N) (1 : R) := by simp [diamondPolyToGroupAlg]
  let fwd : (Polynomial R ⧸ J) →ₐ[R] AddMonoidAlgebra R (ZMod N) :=
    Ideal.Quotient.liftₐ J (diamondPolyToGroupAlg R N) fun _ hf ↦ by
      rcases Ideal.mem_span_singleton.mp hf with ⟨_, rfl⟩
      rw [map_mul, diamondPoly, map_sub, map_pow, h1X, single_one_pow_zmod, ZMod.natCast_self,
        map_one, ← AddMonoidAlgebra.one_def, sub_self, zero_mul]
  let bwd : AddMonoidAlgebra R (ZMod N) →ₐ[R] (Polynomial R ⧸ J) :=
    AddMonoidAlgebra.lift R _ (ZMod N)
      { toFun := fun a ↦ g ^ a.toAdd.val, map_one' := by simp
        map_mul' := fun a b ↦ by
          have hN : g ^ N = 1 := by
            rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub,
              Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
          change g ^ (a.toAdd + b.toAdd).val = g ^ a.toAdd.val * g ^ b.toAdd.val
          rw [← pow_add, show a.toAdd.val + b.toAdd.val =
              (a.toAdd + b.toAdd).val + N * ((a.toAdd.val + b.toAdd.val) / N) by
            rw [ZMod.val_add, add_comm ((a.toAdd.val + b.toAdd.val) % N), Nat.div_add_mod],
            pow_add, pow_mul, hN, one_pow, mul_one] }
  AlgEquiv.ofAlgHom fwd bwd
    (AddMonoidAlgebra.algHom_ext (fun a ↦ by
        change fwd (bwd (AddMonoidAlgebra.single a 1)) = AddMonoidAlgebra.single a 1
        rw [show bwd (AddMonoidAlgebra.single a 1) = g ^ a.val by simp [bwd], map_pow]
        change (diamondPolyToGroupAlg R N (1 + Polynomial.X)) ^ a.val = _
        rw [h1X, single_one_pow_zmod, ZMod.natCast_zmod_val])
      (AlgHom.ext fun r ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        have hs : (AddMonoidAlgebra.singleZeroAlgHom : R →ₐ[R] AddMonoidAlgebra R (ZMod N)) r =
            algebraMap R _ r := AddMonoidAlgebra.singleZeroAlgHom.commutes r
        rw [hs, AlgHom.commutes, AlgHom.commutes]))
    (Ideal.Quotient.algHom_ext R <| Polynomial.algHom_ext <| by
      have h1' : g ^ (1 : ZMod N).val = g := by
        rcases eq_or_ne N 1 with rfl | hN1
        · have hX : Ideal.Quotient.mk J Polynomial.X = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem, ← show diamondPoly R 1 = Polynomial.X by
              simp [diamondPoly]]; exact Ideal.subset_span rfl
          simp [g, map_add, hX]
        · have _ : Fact (1 < N) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne N)) hN1.symm⟩
          rw [ZMod.val_one, pow_one]
      change bwd (diamondPolyToGroupAlg R N Polynomial.X) = Ideal.Quotient.mk J Polynomial.X
      simp only [diamondPolyToGroupAlg, Polynomial.aeval_X, map_sub, map_one, bwd,
        AddMonoidAlgebra.lift_single, one_smul]
      change g ^ (1 : ZMod N).val - 1 = _; rw [h1']; simp [g])

/-- **Exact Iwasawa–diamond isomorphism (Weierstrass preparation)**: for `[IsAdicComplete I R]`
with `(p : R) ∈ I`, `R⟦X⟧ ⧸ ((1 + X) ^ (p ^ r) - 1) ≃ₐ[R] R[ZMod (p ^ r)]`. -/
@[expose] def diamondPowerSeriesEquiv (p r : ℕ) [Fact p.Prime] (I : Ideal R) [IsAdicComplete I R]
    (hpI : (p : R) ∈ I) :
    (PowerSeries R ⧸ Ideal.span {diamondSeries R (p ^ r)}) ≃ₐ[R]
      AddMonoidAlgebra R (ZMod (p ^ r)) :=
  have _ : NeZero (p ^ r) := ⟨(pow_pos (Fact.out : p.Prime).pos r).ne'⟩
  (Ideal.quotientEquivAlgOfEq R (by simp [diamondPoly, diamondSeries])).trans <|
    ((isDistinguishedAt_diamondPoly R (p := p) (r := r) hpI).algEquivQuotient.symm).trans
      (diamondPolyQuotEquiv R (p ^ r))

/-- `diamondPowerSeriesEquiv` sends the class of `1 + X` to the diamond generator `[1]`. -/
theorem diamondPowerSeriesEquiv_mk_one_add_X (p r : ℕ) [Fact p.Prime] (I : Ideal R)
    [IsAdicComplete I R] (hpI : (p : R) ∈ I) :
    diamondPowerSeriesEquiv R p r I hpI (Ideal.Quotient.mk _ (1 + PowerSeries.X)) =
      AddMonoidAlgebra.single (1 : ZMod (p ^ r)) (1 : R) := by
  have _ : NeZero (p ^ r) := ⟨(pow_pos (Fact.out : p.Prime).pos r).ne'⟩
  set H := isDistinguishedAt_diamondPoly R (p := p) (r := r) hpI
  have h1 : H.algEquivQuotient (Ideal.Quotient.mk _ (1 + Polynomial.X)) =
      Ideal.Quotient.mk _ (1 + PowerSeries.X) := by
    rw [← show ((1 + Polynomial.X : Polynomial R) : PowerSeries R) = 1 + PowerSeries.X by simp]; rfl
  change (diamondPolyQuotEquiv R (p ^ r))
    (H.algEquivQuotient.symm (Ideal.Quotient.mk _ (1 + PowerSeries.X))) = _
  rw [← h1, AlgEquiv.symm_apply_apply]
  change diamondPolyToGroupAlg R (p ^ r) (1 + Polynomial.X) = _
  simp [diamondPolyToGroupAlg]

/-- Cardinality of the finite-level diamond algebra: `Nat.card (R[ZMod N]) = (Nat.card R) ^ N`. -/
theorem card_addMonoidAlgebra_zmod (N : ℕ) [NeZero N] :
    Nat.card (AddMonoidAlgebra R (ZMod N)) = Nat.card R ^ N := by
  rw [Nat.card_congr (AddMonoidAlgebra.coeffAddEquiv.toEquiv.trans Finsupp.equivFunOnFinite),
    Nat.card_fun, Nat.card_zmod]

end DiamondAlgebras

section WeightIdeals
variable {R : Type*} [CommRing R]

/-- Arithmetic weight-character polynomial `P_{k, ζ, u}(X) = (1 + X) - C (ζ * u ^ k) ∈ R[X]`. -/
@[expose] def weightPoly (k : ℕ) (ζ u : R) : Polynomial R :=
  (1 + Polynomial.X) - Polynomial.C (ζ * u ^ k)

/-- Arithmetic weight-character element `P_{k, ζ, u}(X) = (1 + X) - C (ζ * u ^ k) ∈ R⟦X⟧`. -/
@[expose] def weightElement (k : ℕ) (ζ u : R) : PowerSeries R :=
  (1 + PowerSeries.X) - PowerSeries.C (ζ * u ^ k)

/-- **Arithmetic weight-character ideal** `P_{k, ζ, u} = ((1 + X) - C (ζ * u ^ k)) ⊆ R⟦X⟧`. -/
@[expose] def weightIdeal (k : ℕ) (ζ u : R) : Ideal (PowerSeries R) :=
  Ideal.span {weightElement k ζ u}

/-- `weightPoly k ζ u` is distinguished at `I` whenever `ζ * u ^ k - 1 ∈ I`. -/
theorem isDistinguishedAt_weightPoly {I : Ideal R} {k : ℕ} {ζ u : R}
    (hmem : ζ * u ^ k - 1 ∈ I) : (weightPoly k ζ u).IsDistinguishedAt I := by
  rw [show weightPoly k ζ u = Polynomial.X - Polynomial.C (ζ * u ^ k - 1) by
    rw [weightPoly, map_sub, map_one]; ring]
  refine ⟨⟨fun {j} hj ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · have h0 : (Polynomial.X - Polynomial.C (ζ * u ^ k - 1)).coeff j = 0 := Subsingleton.elim _ _
    rw [h0]; exact I.zero_mem
  · rw [Polynomial.natDegree_X_sub_C] at hj; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub, Polynomial.coeff_C_zero]
    exact I.neg_mem hmem

/-- Polynomial weight evaluation `R[X] →ₐ[R] R` sending `1 + X ↦ ζ * u ^ k`. -/
@[expose] def polyWeightEval (k : ℕ) (ζ u : R) : Polynomial R →ₐ[R] R :=
  Polynomial.aeval (ζ * u ^ k - 1)

/-- Exact kernel of `polyWeightEval k ζ u` is `Ideal.span {weightPoly k ζ u}`. -/
theorem ker_polyWeightEval (k : ℕ) (ζ u : R) :
    RingHom.ker (polyWeightEval k ζ u).toRingHom = Ideal.span {weightPoly k ζ u} := by
  ext f; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton,
    show weightPoly k ζ u = Polynomial.X - Polynomial.C (ζ * u ^ k - 1) by
      rw [weightPoly, map_sub, map_one]; ring,
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, polyWeightEval, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]

/-- **Exact Iwasawa weight specialization isomorphism**: `R⟦X⟧ ⧸ weightIdeal k ζ u ≃ₐ[R] R`. -/
@[expose] def weightQuotEquiv (I : Ideal R) [IsAdicComplete I R] (k : ℕ) (ζ u : R)
    (hmem : ζ * u ^ k - 1 ∈ I) : (PowerSeries R ⧸ weightIdeal k ζ u) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (by simp [weightIdeal, weightPoly, weightElement])).trans <|
    ((isDistinguishedAt_weightPoly hmem).algEquivQuotient.symm).trans <|
      (Ideal.quotientEquivAlgOfEq R (ker_polyWeightEval k ζ u).symm).trans <|
        Ideal.quotientKerAlgEquivOfRightInverse (f := polyWeightEval k ζ u) (g := Polynomial.C)
          fun _ ↦ by simp [polyWeightEval]

/-- **Arithmetic weight-character evaluation `weightEval : R⟦X⟧ →ₐ[R] R`** sending
`1 + X ↦ ζ * u ^ k` with exact kernel `weightIdeal k ζ u`. -/
@[expose] def weightEval (I : Ideal R) [IsAdicComplete I R] (k : ℕ) (ζ u : R)
    (hmem : ζ * u ^ k - 1 ∈ I) : PowerSeries R →ₐ[R] R :=
  (weightQuotEquiv I k ζ u hmem).toAlgHom.comp (Ideal.Quotient.mkₐ R (weightIdeal k ζ u))

/-- On polynomials coerced into `R⟦X⟧`, `weightEval` agrees with `Polynomial.eval (ζ * u ^ k - 1)`.
-/
@[simp] theorem weightEval_coe_poly (I : Ideal R) [IsAdicComplete I R] (k : ℕ) (ζ u : R)
    (hmem : ζ * u ^ k - 1 ∈ I) (f : Polynomial R) :
    weightEval I k ζ u hmem (f : PowerSeries R) = Polynomial.eval (ζ * u ^ k - 1) f := by
  set H := isDistinguishedAt_weightPoly hmem
  have h2 : H.algEquivQuotient.symm (Ideal.Quotient.mk _ (f : PowerSeries R)) =
      Ideal.Quotient.mk _ f := by
    rw [← show H.algEquivQuotient (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (f : PowerSeries R)
      from rfl, AlgEquiv.symm_apply_apply]
  change (Ideal.quotientKerAlgEquivOfRightInverse (f := polyWeightEval k ζ u) (g := Polynomial.C)
      (fun _ ↦ by simp [polyWeightEval]))
    (Ideal.quotientEquivAlgOfEq R (ker_polyWeightEval k ζ u).symm
      (H.algEquivQuotient.symm (Ideal.Quotient.mk _ (f : PowerSeries R)))) = _
  rw [h2]; change polyWeightEval k ζ u f = _
  simp [polyWeightEval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- `weightEval` sends `X ↦ ζ * u ^ k - 1`. -/
@[simp] theorem weightEval_X (I : Ideal R) [IsAdicComplete I R] (k : ℕ) (ζ u : R)
    (hmem : ζ * u ^ k - 1 ∈ I) : weightEval I k ζ u hmem PowerSeries.X = ζ * u ^ k - 1 := by
  simpa using weightEval_coe_poly I k ζ u hmem Polynomial.X

/-- `weightEval` sends `1 + X ↦ ζ * u ^ k`. -/
@[simp] theorem weightEval_one_add_X (I : Ideal R) [IsAdicComplete I R] (k : ℕ) (ζ u : R)
    (hmem : ζ * u ^ k - 1 ∈ I) : weightEval I k ζ u hmem (1 + PowerSeries.X) = ζ * u ^ k := by
  rw [map_add, map_one, weightEval_X, add_sub_cancel]

/-- **Exact kernel of `weightEval`**: `RingHom.ker (weightEval I k ζ u hmem) = weightIdeal k ζ u`.
-/
theorem ker_weightEval (I : Ideal R) [IsAdicComplete I R] (k : ℕ) (ζ u : R)
    (hmem : ζ * u ^ k - 1 ∈ I) :
    RingHom.ker (weightEval I k ζ u hmem).toRingHom = weightIdeal k ζ u := by
  ext f; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, weightEval,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff _ (weightQuotEquiv I k ζ u hmem).injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Over `ℤ_[p]`, `u ≡ 1 [mod p]` and `ζ ≡ 1 [mod p]` imply `ζ * u ^ k - 1 ∈ maximalIdeal`. -/
theorem padicInt_weight_mem_maximalIdeal {p : ℕ} [Fact p.Prime] {ζ u : ℤ_[p]}
    (hζ : ζ - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p]) (hu : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (k : ℕ) : ζ * u ^ k - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rcases sub_dvd_pow_sub_pow u 1 k with ⟨q, hq⟩; rw [one_pow] at hq
  rw [show ζ * u ^ k - 1 = ζ * (u ^ k - 1) + (ζ - 1) by ring, hq]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ ζ (Ideal.mul_mem_right q _ hu)) hζ

end WeightIdeals
end DiamondAndWeightAlgebras

/-! ### 2. Hida's Control Theorem: Nakayama Surjectivity and Exact Specialization -/

section HidaControlTheorem

/-- **Algebraic Nakayama surjectivity criterion**: if `∀ a ∈ I, IsUnit (1 + a)`, `N` is finitely
generated over `Λ`, and `f : M →ₗ[Λ] N` is surjective modulo `I • ⊤`, then `f` is surjective. -/
theorem surjective_of_surjective_mod_ideal {Λ M N : Type*} [CommRing Λ]
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] [Module.Finite Λ N]
    {I : Ideal Λ} (hI : ∀ a ∈ I, IsUnit (1 + a)) (f : M →ₗ[Λ] N)
    (hsurj : Function.Surjective ((I • (⊤ : Submodule Λ N)).mkQ.comp f)) :
    Function.Surjective f := by
  let Q := N ⧸ LinearMap.range f
  have hQle : (⊤ : Submodule Λ Q) ≤ I • (⊤ : Submodule Λ Q) := fun q _ ↦ by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, hm⟩ := hsurj (Submodule.Quotient.mk n)
    have hmap : (LinearMap.range f).mkQ (n - f m) ∈
        (I • (⊤ : Submodule Λ N)).map (LinearMap.range f).mkQ :=
      ⟨n - f m, by
        rw [SetLike.mem_coe, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          sub_eq_zero]
        exact hm.symm, rfl⟩
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ, map_sub] at hmap
    change Submodule.Quotient.mk n - Submodule.Quotient.mk (f m) ∈ I • (⊤ : Submodule Λ Q) at hmap
    rwa [(Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨m, rfl⟩, sub_zero] at hmap
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (⊤ : Submodule Λ Q)
    (Module.Finite.of_surjective (LinearMap.range f).mkQ (Submodule.mkQ_surjective _)).fg_top hQle
  rcases (show IsUnit r from by rw [show r = 1 + (r - 1) by ring]; exact hI _ hr) with ⟨u, rfl⟩
  intro n; have h1 := congr_arg ((u⁻¹ : Λˣ) • ·) (hr0 (Submodule.Quotient.mk n) Submodule.mem_top)
  rw [smul_zero, Units.smul_def, smul_smul, Units.inv_mul, one_smul] at h1
  exact (Submodule.Quotient.mk_eq_zero _).mp h1

/-- In `PowerSeries R`, `constantCoeff f ∈ I` (`∀ a ∈ I, IsUnit (1 + a)`) implies `IsUnit (1 + f)`.
-/
theorem powerSeries_isUnit_one_add_of_constantCoeff {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ a ∈ I, IsUnit (1 + a)) {f : PowerSeries R} (hf : PowerSeries.constantCoeff f ∈ I) :
    IsUnit (1 + f) := by rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one]; exact hI _ hf

/-- Lift an `R`-linear map `f : M →ₗ[R] N` out of `M ⧸ K` for a `Λ`-submodule `K` annihilated by
`f`, avoiding `restrictScalars` quotient casts. -/
@[expose] def quotLiftR {R Λ M N : Type*} [CommRing R] [CommRing Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup N] [Module R N] (K : Submodule Λ M) (f : M →ₗ[R] N)
    (hK : ∀ x ∈ K, f x = 0) : (M ⧸ K) →ₗ[R] N where
  toFun q := Quotient.liftOn' q f fun _ _ hab ↦ by
    have h0 := hK _ ((Submodule.quotientRel_def K).mp hab); rwa [map_sub, sub_eq_zero] at h0
  map_add' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun a b ↦ map_add f a b
  map_smul' r q := Quotient.inductionOn' q fun a ↦ map_smul f r a

/-- Characterization of `P • ⊤` inside `Fin d → Λ`: `v ∈ P • ⊤ ↔ ∀ i, v i ∈ P`. -/
theorem mem_smul_top_pi_iff {Λ : Type*} [CommRing Λ] {P : Ideal Λ} {d : ℕ} {v : Fin d → Λ} :
    v ∈ (P • (⊤ : Submodule Λ (Fin d → Λ))) ↔ ∀ i : Fin d, v i ∈ P :=
  ⟨fun hv ↦ Submodule.smul_induction_on hv (fun c hc w _ i ↦ P.mul_mem_right (w i) hc)
      (fun _ _ hx hy i ↦ P.add_mem (hx i) (hy i)), fun hv ↦ by
    rw [show v = ∑ i : Fin d, v i • (Pi.single i (1 : Λ) : Fin d → Λ) from
      funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hv i) Submodule.mem_top⟩

section WeightSpecialization
variable {R Λ : Type*} [CommRing R] [CommRing Λ] [Algebra R Λ]
variable {H : Type*} [AddCommGroup H] [Module Λ H] [Module R H] [IsScalarTower R Λ H]

/-- **Hida Control Theorem for free finite-rank `Λ`-modules**: `H ⧸ (ker ev • ⊤) ≃ₗ[R] (Fin d → R)`.
-/
@[expose] def specializationQuotEquiv (ev : Λ →ₐ[R] R) {d : ℕ} (b : H ≃ₗ[Λ] (Fin d → Λ)) :
    (H ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ H))) ≃ₗ[R] (Fin d → R) :=
  let evalB : H →ₗ[R] (Fin d → R) :=
    { toFun := fun v i ↦ ev (b v i), map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun r v ↦ funext fun i ↦ by
        rw [← algebraMap_smul Λ r v, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, ev.commutes]
        rfl }
  { toLinearMap := quotLiftR (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ H)) evalB fun _ hx ↦
      Submodule.smul_induction_on hx
        (fun c hc v _ ↦ funext fun i ↦ by
          have hc' : ev c = 0 := hc; change ev (b (c • v) i) = 0
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hc', zero_mul])
        (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    invFun := fun w ↦ Submodule.Quotient.mk (b.symm (fun i ↦ algebraMap R Λ (w i)))
    left_inv := fun q ↦ Quotient.inductionOn' q fun v ↦ by
      change Submodule.Quotient.mk (b.symm (fun i ↦ algebraMap R Λ (ev (b v i)))) =
        Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq]
      have hmap : b.symm ((fun i ↦ algebraMap R Λ (ev (b v i))) - b v) ∈
          (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ (Fin d → Λ))).map b.symm.toLinearMap :=
        ⟨_, mem_smul_top_pi_iff.mpr fun i ↦ by
          rw [Pi.sub_apply, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
          simp [ev.commutes], rfl⟩
      rwa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, map_sub,
        LinearEquiv.symm_apply_apply] at hmap
    right_inv := fun w ↦ funext fun i ↦ by
      change ev (b (b.symm (fun j ↦ algebraMap R Λ (w j))) i) = w i
      rw [LinearEquiv.apply_symm_apply, ev.commutes]; rfl }

/-- **Exact free specialization isomorphism**: `(Fin d → Λ) ⧸ (ker ev • ⊤) ≃ₗ[R] (Fin d → R)`. -/
@[expose] def specializationFreeEquiv (ev : Λ →ₐ[R] R) (d : ℕ) :
    ((Fin d → Λ) ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ (Fin d → Λ)))) ≃ₗ[R]
      (Fin d → R) := specializationQuotEquiv ev (LinearEquiv.refl Λ (Fin d → Λ))

/-- **Weight-independence of specialization rank**: any two weights yield isomorphic fibers. -/
@[expose] def specializationEquivWeightIndependent (ev₁ ev₂ : Λ →ₐ[R] R) {d : ℕ}
    (b : H ≃ₗ[Λ] (Fin d → Λ)) :
    (H ⧸ (RingHom.ker ev₁.toRingHom • (⊤ : Submodule Λ H))) ≃ₗ[R]
      (H ⧸ (RingHom.ker ev₂.toRingHom • (⊤ : Submodule Λ H))) :=
  (specializationQuotEquiv ev₁ b).trans (specializationQuotEquiv ev₂ b).symm

/-- Constant specialization cardinality `Nat.card (H ⧸ (ker ev • ⊤)) = (Nat.card R) ^ d`. -/
theorem card_specialization_eq_of_free (ev : Λ →ₐ[R] R) {d : ℕ}
    (b : H ≃ₗ[Λ] (Fin d → Λ)) :
    Nat.card (H ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ H))) = Nat.card R ^ d := by
  rw [Nat.card_congr (specializationQuotEquiv ev b).toEquiv, Nat.card_fun, Nat.card_fin]

/-- Specialization of a `Λ`-linear endomorphism `T : Module.End Λ H` modulo `P • ⊤`. -/
@[expose] def specializeEnd (P : Ideal Λ) (T : Module.End Λ H) :
    Module.End R (H ⧸ (P • (⊤ : Submodule Λ H))) :=
  (Submodule.mapQ (P • (⊤ : Submodule Λ H)) (P • (⊤ : Submodule Λ H)) T fun _ hx ↦
    Submodule.mem_comap.mpr <| Submodule.smul_induction_on hx
      (fun _ hc _ _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul hc Submodule.mem_top)
      (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)).restrictScalars R

/-- The specialization `R`-algebra homomorphism `End_Λ(H) →ₐ[R] End_R(H ⧸ P • ⊤)`. -/
@[expose] def specializeEndHom (P : Ideal Λ) :
    Module.End Λ H →ₐ[R] Module.End R (H ⧸ (P • (⊤ : Submodule Λ H))) :=
  { toFun := specializeEnd P
    map_one' := LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
    map_zero' := LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
    map_mul' := fun _ _ ↦ LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
    map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
    commutes' := fun r ↦ LinearMap.ext fun q ↦ Quotient.inductionOn' q fun v ↦ by
      change Submodule.Quotient.mk ((algebraMap R (Module.End Λ H) r) v) = _
      rw [IsScalarTower.algebraMap_apply R Λ (Module.End Λ H), Module.algebraMap_end_apply,
        algebraMap_smul, Module.algebraMap_end_apply]
      exact map_smul ((P • (⊤ : Submodule Λ H)).mkQ.restrictScalars R) r v }

/-- Matrix transport of `specializeEnd` on `Fin d → Λ` under `specializationFreeEquiv ev d`. -/
theorem specializationFreeEquiv_specializeEnd (ev : Λ →ₐ[R] R) {d : ℕ}
    (T : Module.End Λ (Fin d → Λ)) (w : Fin d → R) :
    specializationFreeEquiv ev d
      (specializeEnd (R := R) (RingHom.ker ev.toRingHom) T ((specializationFreeEquiv ev d).symm w))
      = Matrix.toLin' ((LinearMap.toMatrix' T).map ev.toRingHom) w := by
  change (fun i ↦ ev (T (fun j ↦ algebraMap R Λ (w j)) i)) = _
  funext i; conv_lhs => rw [(Matrix.toLin'_toMatrix' T).symm]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact Finset.sum_congr rfl fun _ _ ↦ congr_arg _ (by rw [ev.commutes]; rfl)

/-- For a free finite-rank `Λ`-module `H ≃ₗ[Λ] (Fin d → Λ)`, `specializeEndHom` is surjective. -/
theorem specializeEndHom_surjective (ev : Λ →ₐ[R] R) {d : ℕ} (b : H ≃ₗ[Λ] (Fin d → Λ)) :
    Function.Surjective (specializeEndHom (R := R) (H := H) (RingHom.ker ev.toRingHom)) := by
  intro S; let e := specializationQuotEquiv ev b
  let S₀ : Module.End R (Fin d → R) := e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap
  let T₀ : Module.End Λ (Fin d → Λ) := Matrix.toLin' ((LinearMap.toMatrix' S₀).map (algebraMap R Λ))
  refine ⟨b.symm.toLinearMap ∘ₗ T₀ ∘ₗ b.toLinearMap, LinearMap.ext fun q ↦ e.injective ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [show e (S (Submodule.Quotient.mk v)) = S₀ (fun i ↦ ev (b v i)) by
      change _ = e (S (e.symm (e (Submodule.Quotient.mk v)))); rw [e.symm_apply_apply],
    show e (specializeEndHom (R := R) (RingHom.ker ev.toRingHom)
      (b.symm.toLinearMap ∘ₗ T₀ ∘ₗ b.toLinearMap) (Submodule.Quotient.mk v)) =
      fun i ↦ ev (T₀ (b v) i) by change (fun i ↦ ev (b (b.symm (T₀ (b v))) i)) = _; simp]
  funext i; conv_rhs => rw [(Matrix.toLin'_toMatrix' S₀).symm]
  simp only [T₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ congr_arg (· * ev (b v _)) (by rw [ev.commutes]; rfl)

/-- Exact kernel of `specializeEndHom` on a free finite-rank `Λ`-module `H` is `P • End_Λ(H)`. -/
theorem ker_specializeEndHom (ev : Λ →ₐ[R] R) {d : ℕ} (b : H ≃ₗ[Λ] (Fin d → Λ)) :
    LinearMap.ker (specializeEndHom (R := R) (H := H) (RingHom.ker ev.toRingHom)).toLinearMap =
      (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ (Module.End Λ H))).restrictScalars R := by
  let P := RingHom.ker ev.toRingHom; ext T
  change specializeEndHom (R := R) P T = 0 ↔ T ∈ P • (⊤ : Submodule Λ (Module.End Λ H))
  refine ⟨fun hT ↦ ?_, fun hT ↦ Submodule.smul_induction_on hT
    (fun c hc _ _ ↦ LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hc Submodule.mem_top))
    (fun A B hA hB ↦ by
      change specializeEndHom (R := R) P A = 0 at hA; change specializeEndHom (R := R) P B = 0 at hB
      change specializeEndHom (R := R) P (A + B) = 0; rw [map_add, hA, hB, add_zero])⟩
  let M := LinearMap.toMatrix' (b.toLinearMap ∘ₗ T ∘ₗ b.symm.toLinearMap)
  have hMmem : ∀ i j : Fin d, M i j ∈ P := fun i j ↦ by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h0 := congr_fun (congr_arg (specializationQuotEquiv ev b)
      (LinearMap.congr_fun hT (Submodule.Quotient.mk (b.symm (Pi.single j 1))))) i
    simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply] at h0
    change ev (b (T (b.symm (Pi.single j 1))) i) = 0 at h0
    simpa [M, LinearMap.toMatrix'_apply] using h0
  let Eij (i j : Fin d) : Module.End Λ H :=
    b.symm.toLinearMap ∘ₗ Matrix.toLin' (Matrix.single i j (1 : Λ)) ∘ₗ b.toLinearMap
  have hMsum : M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : Λ) := by
    ext x y; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hTsum : T = ∑ i : Fin d, ∑ j : Fin d, M i j • Eij i j := LinearMap.ext fun v ↦
    b.injective <| by
      have h1 := LinearMap.congr_fun (Matrix.toLin'_toMatrix'
        (b.toLinearMap ∘ₗ T ∘ₗ b.symm.toLinearMap)) (b v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
      conv_lhs =>
        rw [← h1, show LinearMap.toMatrix' (b.toLinearMap ∘ₗ T ∘ₗ b.symm.toLinearMap) = M from rfl,
          hMsum]
      simp only [Eij, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hTsum]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem_smul (hMmem i j) Submodule.mem_top

/-- **Exact endomorphism control isomorphism**: `(End_Λ(H) ⧸ P • ⊤) ≃ₗ[R] End_R(H ⧸ P • ⊤)`. -/
@[expose] def endControlEquiv (ev : Λ →ₐ[R] R) {d : ℕ} (b : H ≃ₗ[Λ] (Fin d → Λ)) :
    (Module.End Λ H ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ (Module.End Λ H)))) ≃ₗ[R]
      Module.End R (H ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ H))) :=
  let P := RingHom.ker ev.toRingHom
  LinearEquiv.ofBijective
    (quotLiftR (P • (⊤ : Submodule Λ (Module.End Λ H))) (specializeEndHom (R := R) P).toLinearMap
      fun _ hT ↦ by rw [← LinearMap.mem_ker, ker_specializeEndHom ev b]; exact hT)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (show T ∈ (P • (⊤ : Submodule Λ (Module.End Λ H))).restrictScalars R from by
            rw [← ker_specializeEndHom ev b]; exact hq),
      fun S ↦ let ⟨T, hT⟩ := specializeEndHom_surjective ev b S; ⟨Submodule.Quotient.mk T, hT⟩⟩

/-- **Projective / idempotent direct-summand specialization**: `range e ⧸ P • ⊤ ≃ₗ[R] range e_P`.
-/
@[expose] def idempotentRangeSpecEquiv (P : Ideal Λ) {e : Module.End Λ H} (he : e ∘ₗ e = e) :
    (LinearMap.range e ⧸ (P • (⊤ : Submodule Λ (LinearMap.range e)))) ≃ₗ[R]
      LinearMap.range (specializeEnd (R := R) P e) := by
  let φ : LinearMap.range e →ₗ[R] LinearMap.range (specializeEnd (R := R) P e) :=
    ⟨⟨fun x ↦ ⟨Submodule.Quotient.mk x.1, by
        rcases x.2 with ⟨y, hy⟩
        exact ⟨Submodule.Quotient.mk y, congr_arg Submodule.Quotient.mk hy⟩⟩,
      fun _ _ ↦ Subtype.ext rfl⟩, fun _ _ ↦ Subtype.ext rfl⟩
  have hker : ∀ v : LinearMap.range e,
      φ v = 0 ↔ v ∈ (P • (⊤ : Submodule Λ (LinearMap.range e))) := fun ⟨x, hx⟩ ↦ by
    rw [Subtype.ext_iff]; change Submodule.Quotient.mk x = (0 : H ⧸ (P • (⊤ : Submodule Λ H))) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hxP ↦ ?_, fun hxP ↦ Submodule.smul_mono le_rfl le_top <| by
      have hm : (⟨x, hx⟩ : LinearMap.range e).1 ∈
          (P • (⊤ : Submodule Λ (LinearMap.range e))).map (LinearMap.range e).subtype :=
        ⟨⟨x, hx⟩, hxP, rfl⟩
      rwa [Submodule.map_smul''] at hm⟩
    have hex : e x = x := by rcases hx with ⟨y, rfl⟩; exact LinearMap.congr_fun he y
    have hmem : (P • (⊤ : Submodule Λ H)).map e.rangeRestrict ≤
        P • (⊤ : Submodule Λ (LinearMap.range e)) := by
      rw [Submodule.map_smul'', Submodule.map_top]; exact Submodule.smul_mono le_rfl le_top
    exact hmem ⟨x, hxP, Subtype.ext hex⟩
  exact LinearEquiv.ofBijective
    (quotLiftR (P • (⊤ : Submodule Λ (LinearMap.range e))) φ fun v hv ↦ (hker v).mpr hv)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((hker v).mp hq),
      fun ⟨_, ⟨q', hq'⟩⟩ ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
        exact ⟨Submodule.Quotient.mk ⟨e y, ⟨y, rfl⟩⟩, Subtype.ext hq'⟩⟩

/-- **Bridge to Module 1 (`OrdinaryIdempotent`)**: if a `Λ`-adic idempotent `e` commutes with `U`,
`U_P` is injective on `range e_P`, and `U_P ^ m` vanishes on `ker e_P`, then
`ordinarySubmodule U_P = range e_P` and `hidaIdemp U_P = e_P`. -/
theorem hidaIdemp_specializeEnd_eq_of_lambda_idemp (P : Ideal Λ) {U e : Module.End Λ H}
    (he : e ∘ₗ e = e) (heU : e ∘ₗ U = U ∘ₗ e) [Finite (H ⧸ (P • (⊤ : Submodule Λ H)))]
    (hinj : ∀ v ∈ LinearMap.range (specializeEnd (R := R) P e),
      specializeEnd (R := R) P U v = 0 → v = 0)
    (hnil : ∃ m : ℕ, ∀ v ∈ LinearMap.ker (specializeEnd (R := R) P e),
      (specializeEnd (R := R) P U ^ m) v = 0) :
    ordinarySubmodule (specializeEnd (R := R) P U) =
        LinearMap.range (specializeEnd (R := R) P e) ∧
      hidaIdemp (specializeEnd (R := R) P U) = specializeEnd (R := R) P e := by
  let UP := specializeEnd (R := R) P U; let eP := specializeEnd (R := R) P e
  have heP : ∀ x, eP (eP x) = eP x := fun q ↦ Quotient.inductionOn' q fun x ↦
    congr_arg Submodule.Quotient.mk (LinearMap.congr_fun he x)
  have hcomm : ∀ v, eP (UP v) = UP (eP v) := fun v ↦
    Quotient.inductionOn' v fun x ↦ congr_arg Submodule.Quotient.mk (LinearMap.congr_fun heU x)
  have hW₁ : ∀ v ∈ LinearMap.range eP, UP v ∈ LinearMap.range eP := fun _ ⟨w, hw⟩ ↦
    ⟨UP w, hw ▸ hcomm w⟩
  have hW₂ : ∀ v ∈ LinearMap.ker eP, UP v ∈ LinearMap.ker eP := fun v hv ↦ by
    change eP v = 0 at hv; change eP (UP v) = 0; rw [hcomm v, hv, map_zero]
  have hcompl : IsCompl (LinearMap.range eP) (LinearMap.ker eP) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    exact ⟨fun v ⟨⟨w, hw⟩, hker⟩ ↦ (Submodule.mem_bot R).mpr <| by
        change eP v = 0 at hker; rw [← hw, ← heP w, hw, hker],
      fun v _ ↦ by
        rw [show v = eP v + (v - eP v) by abel]
        exact Submodule.add_mem_sup ⟨v, rfl⟩
          (show eP (v - eP v) = 0 by rw [map_sub, heP v, sub_self])⟩
  have hbij : Function.Bijective (UP.restrict hW₁) := Finite.injective_iff_bijective.mp <|
    (injective_iff_map_eq_zero _).mpr fun v hv ↦
      Subtype.ext (hinj v.1 v.2 (congr_arg Subtype.val hv))
  have hnil' : IsNilpotent (UP.restrict hW₂) := by
    rcases hnil with ⟨m, hm⟩
    have hpow : ∀ k (v : LinearMap.ker eP), ((UP.restrict hW₂ ^ k) v).1 = (UP ^ k) v.1 := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro v; rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        exact congr_arg UP (ih v)
    exact ⟨m, LinearMap.ext fun v ↦ Subtype.ext ((hpow m v).trans (hm v.1 v.2))⟩
  have huniq := ordinary_nilpotent_unique UP _ _ hcompl hW₁ hW₂ hbij hnil'
  refine ⟨huniq.1.symm, LinearMap.ext fun v ↦ ?_⟩
  have hsub : eP (v - eP v) = 0 := by rw [map_sub, heP v, sub_self]
  conv_lhs => rw [show v = eP v + (v - eP v) by abel]
  rw [map_add, mem_ordinarySubmodule_iff.mp (huniq.1 ▸ ⟨v, rfl⟩),
    mem_nilpotentSubmodule_iff.mp (huniq.2 ▸ hsub), add_zero]

/-- The `Λ`-adic Hecke algebra `𝕋_Λ ⊆ End_Λ(H)` generated by a family of Hecke operators `T`. -/
@[expose] def heckeAlg {ι : Type*} (T : ι → Module.End Λ H) : Subalgebra Λ (Module.End Λ H) :=
  Algebra.adjoin Λ (Set.range T)

/-- The specialized weight-`P` Hecke algebra `𝕋_P ⊆ End_R(H ⧸ P • ⊤)`. -/
@[expose] def specializedHeckeAlg (P : Ideal Λ) {ι : Type*} (T : ι → Module.End Λ H) :
    Subalgebra R (Module.End R (H ⧸ (P • (⊤ : Submodule Λ H)))) :=
  Algebra.adjoin R (Set.range fun i ↦ specializeEnd (R := R) P (T i))

private theorem specializeEnd_algebraMap_eq (ev : Λ →ₐ[R] R) (c : Λ) :
    specializeEnd (R := R) (RingHom.ker ev.toRingHom) (algebraMap Λ (Module.End Λ H) c) =
      algebraMap R (Module.End R (H ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ H)))) (ev c) :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun v ↦ by
    change Submodule.Quotient.mk (c • v) = (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ H)).mkQ
      (ev c • v)
    have hsub : c - algebraMap R Λ (ev c) ∈ RingHom.ker ev.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]; simp [ev.commutes]
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq,
      show c • v - ev c • v = (c - algebraMap R Λ (ev c)) • v by
        rw [sub_smul, IsScalarTower.algebraMap_smul Λ (ev c) v]]
    exact Submodule.smul_mem_smul hsub Submodule.mem_top

/-- Restriction of `specializeEndHom` to `heckeAlg T` lands in `specializedHeckeAlg P T`. -/
theorem specializeEnd_mem_specializedHeckeAlg (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H)
    {t : Module.End Λ H} (ht : t ∈ heckeAlg T) :
    specializeEnd (R := R) (RingHom.ker ev.toRingHom) t ∈
      specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T := by
  let P := RingHom.ker ev.toRingHom
  induction ht using Algebra.adjoin_induction with
  | mem _ hi => rcases hi with ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap c => rw [specializeEnd_algebraMap_eq ev c]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    change specializeEndHom (R := R) P (x + y) ∈ _; rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    change specializeEndHom (R := R) P (x * y) ∈ _; rw [map_mul]; exact mul_mem hx hy

/-- **Hecke-equivariant control homomorphism** `heckeControlHom : 𝕋_Λ →ₐ[R] 𝕋_P`. -/
@[expose] def heckeControlHom (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H) :
    heckeAlg T →ₐ[R] specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T :=
  { toFun := fun t ↦ ⟨specializeEnd (R := R) (RingHom.ker ev.toRingHom) t.1,
      specializeEnd_mem_specializedHeckeAlg ev T t.2⟩
    map_one' := Subtype.ext (map_one (specializeEndHom (R := R) _))
    map_zero' := Subtype.ext (map_zero (specializeEndHom (R := R) _))
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul (specializeEndHom (R := R) _) _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add (specializeEndHom (R := R) _) _ _)
    commutes' := fun r ↦ Subtype.ext ((specializeEndHom (R := R) _).commutes r) }

/-- **Surjectivity of Hecke control**: `heckeControlHom ev T : 𝕋_Λ →ₐ[R] 𝕋_P` is surjective. -/
theorem heckeControlHom_surjective (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H) :
    Function.Surjective (heckeControlHom ev T) := fun ⟨_, hs⟩ ↦ by
  induction hs using Algebra.adjoin_induction with
  | mem _ hi =>
    rcases hi with ⟨i, rfl⟩; exact ⟨⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, Subtype.ext rfl⟩
  | algebraMap r => exact ⟨algebraMap R (heckeAlg T) r, (heckeControlHom ev T).commutes r⟩
  | add _ _ _ _ ihx ihy =>
    rcases ihx with ⟨tx, htx⟩; rcases ihy with ⟨ty, hty⟩
    exact ⟨tx + ty, by rw [map_add, htx, hty]; rfl⟩
  | mul _ _ _ _ ihx ihy =>
    rcases ihx with ⟨tx, htx⟩; rcases ihy with ⟨ty, hty⟩
    exact ⟨tx * ty, by rw [map_mul, htx, hty]; rfl⟩

/-- **Exact Hecke-algebra control isomorphism** `(𝕋_Λ ⧸ P • ⊤) ≃ₗ[R] 𝕋_P` under saturation. -/
@[expose] def heckeControlEquiv (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H)
    (hsat : ∀ t : heckeAlg T, specializeEnd (R := R) (RingHom.ker ev.toRingHom) t.1 = 0 →
      t ∈ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ (heckeAlg T)))) :
    (heckeAlg T ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ (heckeAlg T)))) ≃ₗ[R]
      specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T := by
  let P := RingHom.ker ev.toRingHom
  have hker : ∀ t : heckeAlg T,
      heckeControlHom ev T t = 0 ↔ t ∈ (P • (⊤ : Submodule Λ (heckeAlg T))) := fun t ↦
    ⟨fun h ↦ hsat t (congr_arg Subtype.val h), fun ht ↦ Submodule.smul_induction_on ht
      (fun c hc _ _ ↦ Subtype.ext <| LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hc Submodule.mem_top))
      (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])⟩
  let f : (heckeAlg T ⧸ (P • (⊤ : Submodule Λ (heckeAlg T)))) →ₗ[R]
      specializedHeckeAlg (R := R) P T :=
    { toFun := fun q ↦ Quotient.liftOn' q (heckeControlHom ev T) fun _ _ hab ↦ by
        have h0 := (hker _).mpr ((Submodule.quotientRel_def _).mp hab)
        rwa [map_sub, sub_eq_zero] at h0
      map_add' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun a b ↦ map_add _ a b
      map_smul' := fun r q ↦ Quotient.inductionOn' q fun a ↦
        map_smul (heckeControlHom ev T).toLinearMap r a }
  exact LinearEquiv.ofBijective f
    ⟨(injective_iff_map_eq_zero f).mpr fun q ↦ Quotient.inductionOn' q fun t hq ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ((hker t).mp hq),
      fun s ↦ let ⟨t, ht⟩ := heckeControlHom_surjective ev T s; ⟨Submodule.Quotient.mk t, ht⟩⟩

/-- **Lifting ordinary eigenform specializations** (Hida 1986 Thm. 1.2): every weight-`P` Hecke
eigenform character `φ : 𝕋_P →ₐ[R] R` lifts canonically to `𝕋_Λ →ₐ[R] R` extending `ev`. -/
@[expose] def liftEigenformChar (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H)
    (φ : specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T →ₐ[R] R) :
    heckeAlg T →ₐ[R] R := φ.comp (heckeControlHom ev T)

/-- `liftEigenformChar` restricts on scalars `Λ` to the weight character `ev : Λ →ₐ[R] R`. -/
theorem liftEigenformChar_algebraMap (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H)
    (φ : specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T →ₐ[R] R) (c : Λ) :
    liftEigenformChar ev T φ (algebraMap Λ (heckeAlg T) c) = ev c := by
  have heq : heckeControlHom ev T (algebraMap Λ (heckeAlg T) c) =
      algebraMap R (specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T) (ev c) :=
    Subtype.ext (specializeEnd_algebraMap_eq ev c)
  rw [liftEigenformChar, AlgHom.comp_apply, heq, φ.commutes]; rfl

/-- **Exact bijection of weight-`P` eigenform characters**: `𝕋_P →ₐ[R] R` corresponds bijectively to
`ψ : 𝕋_Λ →ₐ[R] R` vanishing on `ker (heckeControlHom ev T)`. -/
@[expose] def eigenformLiftEquiv (ev : Λ →ₐ[R] R) {ι : Type*} (T : ι → Module.End Λ H) :
    (specializedHeckeAlg (R := R) (RingHom.ker ev.toRingHom) T →ₐ[R] R) ≃
      { ψ : heckeAlg T →ₐ[R] R //
        RingHom.ker (heckeControlHom ev T).toRingHom ≤ RingHom.ker ψ.toRingHom } :=
  Equiv.ofBijective
    (fun φ ↦ ⟨liftEigenformChar ev T φ, fun t ht ↦ by
      have ht' : heckeControlHom ev T t = 0 := ht
      change φ (heckeControlHom ev T t) = 0; rw [ht', map_zero]⟩)
    ⟨fun _ _ h ↦ AlgHom.ext fun s ↦ by
        obtain ⟨t, rfl⟩ := heckeControlHom_surjective ev T s
        exact AlgHom.congr_fun (congr_arg Subtype.val h) t,
      fun ⟨ψ, hψ⟩ ↦ by
        let f := heckeControlHom ev T; have hs := heckeControlHom_surjective ev T
        let g s := Classical.choose (hs s)
        have hg : ∀ s, f (g s) = s := fun s ↦ Classical.choose_spec (hs s)
        have hw : ∀ a b, f a = f b → ψ a = ψ b := fun a b hab ↦ by
          have h0 : ψ (a - b) = 0 := hψ (by change f (a - b) = 0; rw [map_sub, hab, sub_self])
          rwa [map_sub, sub_eq_zero] at h0
        refine ⟨{ toFun := fun s ↦ ψ (g s)
                  map_one' := (hw _ 1 (by rw [hg, map_one])).trans (map_one ψ)
                  map_zero' := (hw _ 0 (by rw [hg, map_zero])).trans (map_zero ψ)
                  map_add' := fun _ _ ↦ (hw _ _ (by rw [map_add, hg, hg, hg])).trans (map_add ψ _ _)
                  map_mul' := fun _ _ ↦ (hw _ _ (by rw [map_mul, hg, hg, hg])).trans (map_mul ψ _ _)
                  commutes' := fun r ↦ (hw _ _ (by rw [hg, f.commutes])).trans (ψ.commutes r) },
          Subtype.ext <| AlgHom.ext fun t ↦ hw _ t (hg (f t))⟩⟩

end WeightSpecialization
end HidaControlTheorem

/-! ### 3. Fourier–Hecke Duality Between Ordinary Hecke Algebras and `Λ`-Adic Cusp Forms -/

section FourierHeckeDuality

variable {Λ 𝕋 S : Type*} [CommRing Λ] [CommRing 𝕋] [Algebra Λ 𝕋]
variable [AddCommGroup S] [Module Λ S] [Module 𝕋 S] [IsScalarTower Λ 𝕋 S]

/-- **Canonical `Λ`-bilinear Fourier–Hecke pairing** `⟨t, f⟩ = a₁ (t • f)`. -/
@[expose] def fourierHeckePairing (a₁ : S →ₗ[Λ] Λ) : 𝕋 →ₗ[Λ] S →ₗ[Λ] Λ where
  toFun t :=
    { toFun := fun f ↦ a₁ (t • f), map_add' := fun _ _ ↦ by rw [smul_add, map_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul 𝕋 c f, smul_comm, algebraMap_smul, map_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_smul, map_add]
  map_smul' c t := LinearMap.ext fun f ↦ by
    change a₁ ((c • t) • f) = c * a₁ (t • f); rw [smul_assoc, map_smul, smul_eq_mul]

/-- Adjoint map `S →ₗ[Λ] Hom_Λ(𝕋, Λ)` sending `f` to `t ↦ a₁ (t • f)`. -/
@[expose] def cuspFormToDual (a₁ : S →ₗ[Λ] Λ) : S →ₗ[Λ] (𝕋 →ₗ[Λ] Λ) :=
  (fourierHeckePairing a₁).flip

/-- Gram matrix of the Fourier–Hecke pairing with respect to free bases `b𝕋, bS`. -/
@[expose] def fourierHeckeGram (a₁ : S →ₗ[Λ] Λ) {d : ℕ} (b𝕋 : 𝕋 ≃ₗ[Λ] (Fin d → Λ))
    (bS : S ≃ₗ[Λ] (Fin d → Λ)) : Matrix (Fin d) (Fin d) Λ :=
  Matrix.of fun i j ↦ a₁ (b𝕋.symm (Pi.single i 1) • bS.symm (Pi.single j 1))

/-- Action of `cuspFormToDual` in coordinates is given by multiplying by `fourierHeckeGram`. -/
theorem cuspFormToDual_coord_eq_gram (a₁ : S →ₗ[Λ] Λ) {d : ℕ} (b𝕋 : 𝕋 ≃ₗ[Λ] (Fin d → Λ))
    (bS : S ≃ₗ[Λ] (Fin d → Λ)) (f : S) (i : Fin d) :
    cuspFormToDual a₁ f (b𝕋.symm (Pi.single i 1)) =
      Matrix.toLin' (fourierHeckeGram a₁ b𝕋 bS) (bS f) i := by
  have hf : f = ∑ j : Fin d, bS f j • bS.symm (Pi.single j 1) := bS.injective <| funext fun _ ↦ by
    simp [map_sum, map_smul, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, fourierHeckeGram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- **Unimodular Fourier–Hecke duality isomorphism**: `S ≃ₗ[Λ] Hom_Λ(𝕋, Λ)` for unimodular Gram
matrix `fourierHeckeGram a₁ b𝕋 bS`. -/
@[expose] def fourierHeckeDualityEquiv (a₁ : S →ₗ[Λ] Λ) {d : ℕ} (b𝕋 : 𝕋 ≃ₗ[Λ] (Fin d → Λ))
    (bS : S ≃ₗ[Λ] (Fin d → Λ)) (hunit : IsUnit (fourierHeckeGram a₁ b𝕋 bS).det) :
    S ≃ₗ[Λ] (𝕋 →ₗ[Λ] Λ) := by
  let G := fourierHeckeGram a₁ b𝕋 bS; let u : Λˣ := hunit.unit
  let Ginv : Matrix (Fin d) (Fin d) Λ := (↑u⁻¹ : Λ) • G.adjugate
  have hL : Matrix.toLin' Ginv ∘ₗ Matrix.toLin' G = 1 := by
    rw [← Matrix.toLin'_mul, Matrix.smul_mul, Matrix.adjugate_mul, hunit.unit_spec.symm, smul_smul,
      Units.inv_mul u, one_smul, Matrix.toLin'_one]; rfl
  have hR : Matrix.toLin' G ∘ₗ Matrix.toLin' Ginv = 1 := by
    rw [← Matrix.toLin'_mul, Matrix.mul_smul, Matrix.mul_adjugate, hunit.unit_spec.symm, smul_smul,
      Units.inv_mul u, one_smul, Matrix.toLin'_one]; rfl
  exact
    { toLinearMap := cuspFormToDual a₁
      invFun := fun φ ↦ bS.symm (Matrix.toLin' Ginv fun i ↦ φ (b𝕋.symm (Pi.single i 1)))
      left_inv := fun f ↦ bS.injective <| funext fun i ↦ by
        rw [LinearEquiv.apply_symm_apply]
        change Matrix.toLin' Ginv (fun k ↦ cuspFormToDual a₁ f (b𝕋.symm (Pi.single k 1))) i = _
        rw [show (fun k ↦ cuspFormToDual a₁ f (b𝕋.symm (Pi.single k 1))) = Matrix.toLin' G (bS f)
            from funext fun k ↦ cuspFormToDual_coord_eq_gram a₁ b𝕋 bS f k]
        simpa using congr_fun (LinearMap.congr_fun hL (bS f)) i
      right_inv := fun φ ↦ LinearMap.ext fun t ↦ by
        have ht : t = ∑ i : Fin d, b𝕋 t i • b𝕋.symm (Pi.single i 1) := b𝕋.injective <| funext
          fun _ ↦ by simp [map_sum, map_smul, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [ht]
        conv_rhs => rw [ht]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ congr_arg (b𝕋 t i * ·) ?_
        change cuspFormToDual a₁ _ (b𝕋.symm (Pi.single i 1)) = _
        rw [cuspFormToDual_coord_eq_gram a₁ b𝕋 bS, LinearEquiv.apply_symm_apply]
        simpa using congr_fun (LinearMap.congr_fun hR (fun k ↦ φ (b𝕋.symm (Pi.single k 1)))) i }

/-- **Normalized eigenform criterion (forward)**: normalized eigenforms give algebra homs. -/
theorem cuspFormToDual_isAlgHom_of_eigenform (a₁ : S →ₗ[Λ] Λ) {f : S} {evT : 𝕋 → Λ}
    (hnorm : a₁ f = 1) (heig : ∀ t : 𝕋, t • f = evT t • f) :
    (∀ t : 𝕋, cuspFormToDual a₁ f t = evT t) ∧ cuspFormToDual a₁ f (1 : 𝕋) = 1 ∧
      (∀ t u : 𝕋, cuspFormToDual a₁ f (t * u) =
        cuspFormToDual a₁ f t * cuspFormToDual a₁ f u) := by
  have hev : ∀ t : 𝕋, cuspFormToDual a₁ f t = evT t := fun t ↦ by
    change a₁ (t • f) = evT t; rw [heig t, map_smul, hnorm, smul_eq_mul, mul_one]
  refine ⟨hev, by change a₁ ((1 : 𝕋) • f) = 1; rw [one_smul, hnorm], fun t u ↦ ?_⟩
  change a₁ ((t * u) • f) = _
  rw [mul_smul, heig u, ← algebraMap_smul 𝕋 (evT u) f, smul_comm, algebraMap_smul, map_smul,
    smul_eq_mul, hev u, mul_comm]; rfl

/-- **Normalized eigenform criterion (converse)**: under faithfulness, multiplicative dual
functionals correspond to normalized Hecke eigenforms. -/
theorem eigenform_of_cuspFormToDual_multiplicative (a₁ : S →ₗ[Λ] Λ)
    (hinj : Function.Injective (cuspFormToDual (𝕋 := 𝕋) a₁)) {f : S}
    (h1 : cuspFormToDual a₁ f (1 : 𝕋) = 1)
    (hmul : ∀ t u : 𝕋, cuspFormToDual a₁ f (t * u) =
      cuspFormToDual a₁ f t * cuspFormToDual a₁ f u) :
    a₁ f = 1 ∧ ∀ t : 𝕋, t • f = cuspFormToDual a₁ f t • f :=
  ⟨by change a₁ ((1 : 𝕋) • f) = 1 at h1; rwa [one_smul] at h1,
    fun t ↦ hinj <| LinearMap.ext fun u ↦ by
      change a₁ (u • t • f) = _; rw [← mul_smul]
      change cuspFormToDual a₁ f (u * t) = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hmul u t, mul_comm]⟩

/-- Induced specialized first-Fourier-coefficient functional `(S ⧸ P • ⊤) →ₗ[R] R`. -/
@[expose] def specializeFourierCoeff {R : Type*} [CommRing R] [Algebra R Λ] [Module R S]
    [IsScalarTower R Λ S] (ev : Λ →ₐ[R] R) (a₁ : S →ₗ[Λ] Λ) :
    (S ⧸ (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ S))) →ₗ[R] R :=
  quotLiftR (RingHom.ker ev.toRingHom • (⊤ : Submodule Λ S))
    (ev.toLinearMap.comp (a₁.restrictScalars R)) fun _ hs ↦ Submodule.smul_induction_on hs
      (fun c hc _ _ ↦ by
        have hc' : ev c = 0 := hc; change ev (a₁ (c • _)) = 0
        rw [map_smul, smul_eq_mul, map_mul, hc', zero_mul])
      (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])

end FourierHeckeDuality

/-- **Specialization compatibility of unimodular Fourier–Hecke duality**: specializing a unimodular
Gram matrix along `ev : Λ →ₐ[R] R` preserves unimodularity. -/
theorem fourierHeckeGram_specialize_isUnit {R Λ 𝕋 S : Type*} [CommRing R] [CommRing Λ]
    [Algebra R Λ] [CommRing 𝕋] [Algebra Λ 𝕋] [AddCommGroup S] [Module Λ S] [Module 𝕋 S]
    (ev : Λ →ₐ[R] R) (a₁ : S →ₗ[Λ] Λ) {d : ℕ} (b𝕋 : 𝕋 ≃ₗ[Λ] (Fin d → Λ))
    (bS : S ≃ₗ[Λ] (Fin d → Λ)) (hunit : IsUnit (fourierHeckeGram a₁ b𝕋 bS).det) :
    IsUnit ((fourierHeckeGram a₁ b𝕋 bS).map ev.toRingHom).det := by
  rw [show (fourierHeckeGram a₁ b𝕋 bS).map ev.toRingHom =
      ev.toRingHom.mapMatrix (fourierHeckeGram a₁ b𝕋 bS) from rfl, ← ev.toRingHom.map_det]
  exact hunit.map ev.toRingHom

/-! ### 4. Congruence Module and Fitting Ideal -/

section CongruenceModuleAndFittingIdeal

variable {Λ 𝕋₁ 𝕋₂ : Type*} [CommRing Λ] [CommRing 𝕋₁] [CommRing 𝕋₂]
variable [Algebra Λ 𝕋₁] [Algebra Λ 𝕋₂]

/-- Left branch ideal `I₁ = {x ∈ 𝕋₁ | (x, 0) ∈ 𝕋}` for `𝕋 ⊆ 𝕋₁ × 𝕋₂` with surjective `fst`. -/
@[expose] def leftBranchIdeal (𝕋 : Subalgebra Λ (𝕋₁ × 𝕋₂))
    (h₁ : ∀ x : 𝕋₁, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) : Ideal 𝕋₁ where
  carrier := { x | (x, 0) ∈ 𝕋 }; add_mem' ha hb := by simpa using 𝕋.add_mem ha hb
  zero_mem' := 𝕋.zero_mem
  smul_mem' r _ hx := by obtain ⟨_, hs⟩ := h₁ r; simpa [smul_eq_mul] using 𝕋.mul_mem hs hx

/-- Right branch ideal `I₂ = {y ∈ 𝕋₂ | (0, y) ∈ 𝕋}` for `𝕋 ⊆ 𝕋₁ × 𝕋₂` with surjective `snd`. -/
@[expose] def rightBranchIdeal (𝕋 : Subalgebra Λ (𝕋₁ × 𝕋₂))
    (h₂ : ∀ y : 𝕋₂, ∃ x : 𝕋₁, (x, y) ∈ 𝕋) : Ideal 𝕋₂ where
  carrier := { y | (0, y) ∈ 𝕋 }; add_mem' ha hb := by simpa using 𝕋.add_mem ha hb
  zero_mem' := 𝕋.zero_mem
  smul_mem' r _ hy := by obtain ⟨_, hs⟩ := h₂ r; simpa [smul_eq_mul] using 𝕋.mul_mem hs hy

/-- **Hida–Ribet congruence module** `C = 𝕋₁ ⧸ (𝕋 ∩ 𝕋₁)` for `𝕋 ⊆ 𝕋₁ × 𝕋₂`. -/
abbrev congruenceModule (𝕋 : Subalgebra Λ (𝕋₁ × 𝕋₂))
    (h₁ : ∀ x : 𝕋₁, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) : Type _ := 𝕋₁ ⧸ leftBranchIdeal 𝕋 h₁

/-- **Congruence annihilator ideal** `Ann_Λ(C) = Module.annihilator Λ (𝕋₁ ⧸ I₁)`. -/
@[expose] def congruenceAnnihilator (𝕋 : Subalgebra Λ (𝕋₁ × 𝕋₂))
    (h₁ : ∀ x : 𝕋₁, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) : Ideal Λ :=
  Module.annihilator Λ (congruenceModule 𝕋 h₁)

/-- **Ribet–Hida pushout isomorphism**: `𝕋₁ ⧸ I₁ ≃ₐ[Λ] 𝕋₂ ⧸ I₂`, sending `mk t.1 ↦ mk t.2`. -/
@[expose] def congruencePushoutEquiv (𝕋 : Subalgebra Λ (𝕋₁ × 𝕋₂))
    (h₁ : ∀ x : 𝕋₁, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) (h₂ : ∀ y : 𝕋₂, ∃ x : 𝕋₁, (x, y) ∈ 𝕋) :
    (𝕋₁ ⧸ leftBranchIdeal 𝕋 h₁) ≃ₐ[Λ] (𝕋₂ ⧸ rightBranchIdeal 𝕋 h₂) :=
  let I₁ := leftBranchIdeal 𝕋 h₁; let I₂ := rightBranchIdeal 𝕋 h₂
  let c₁ x := Classical.choose (h₁ x); let c₂ y := Classical.choose (h₂ y)
  have hc₁ : ∀ x, (x, c₁ x) ∈ 𝕋 := fun x ↦ Classical.choose_spec (h₁ x)
  have hc₂ : ∀ y, (c₂ y, y) ∈ 𝕋 := fun y ↦ Classical.choose_spec (h₂ y)
  have hr₂ : ∀ {x} {y₁ y₂}, (x, y₁) ∈ 𝕋 → (x, y₂) ∈ 𝕋 →
      Ideal.Quotient.mk I₂ y₁ = Ideal.Quotient.mk I₂ y₂ := fun h1 h2 ↦
    Ideal.Quotient.eq.mpr (show ((0 : 𝕋₁), _) ∈ 𝕋 by simpa using 𝕋.sub_mem h1 h2)
  have hr₁ : ∀ {x₁ x₂} {y}, (x₁, y) ∈ 𝕋 → (x₂, y) ∈ 𝕋 →
      Ideal.Quotient.mk I₁ x₁ = Ideal.Quotient.mk I₁ x₂ := fun h1 h2 ↦
    Ideal.Quotient.eq.mpr (show (_, (0 : 𝕋₂)) ∈ 𝕋 by simpa using 𝕋.sub_mem h1 h2)
  let fwd : (𝕋₁ ⧸ I₁) →ₐ[Λ] (𝕋₂ ⧸ I₂) := Ideal.Quotient.liftₐ I₁
    { toFun := fun x ↦ Ideal.Quotient.mk I₂ (c₁ x)
      map_one' := hr₂ (hc₁ 1) 𝕋.one_mem, map_zero' := hr₂ (hc₁ 0) 𝕋.zero_mem
      map_add' := fun a b ↦ (hr₂ (hc₁ _) (𝕋.add_mem (hc₁ a) (hc₁ b))).trans (map_add _ _ _)
      map_mul' := fun a b ↦ (hr₂ (hc₁ _) (𝕋.mul_mem (hc₁ a) (hc₁ b))).trans (map_mul _ _ _)
      commutes' := fun c ↦ hr₂ (hc₁ _) (𝕋.algebraMap_mem c) } fun _ hx ↦ hr₂ (hc₁ _) hx
  let bwd : (𝕋₂ ⧸ I₂) →ₐ[Λ] (𝕋₁ ⧸ I₁) := Ideal.Quotient.liftₐ I₂
    { toFun := fun y ↦ Ideal.Quotient.mk I₁ (c₂ y)
      map_one' := hr₁ (hc₂ 1) 𝕋.one_mem, map_zero' := hr₁ (hc₂ 0) 𝕋.zero_mem
      map_add' := fun a b ↦ (hr₁ (hc₂ _) (𝕋.add_mem (hc₂ a) (hc₂ b))).trans (map_add _ _ _)
      map_mul' := fun a b ↦ (hr₁ (hc₂ _) (𝕋.mul_mem (hc₂ a) (hc₂ b))).trans (map_mul _ _ _)
      commutes' := fun c ↦ hr₁ (hc₂ _) (𝕋.algebraMap_mem c) } fun _ hy ↦ hr₁ (hc₂ _) hy
  AlgEquiv.ofAlgHom fwd bwd
    (Ideal.Quotient.algHom_ext Λ <| AlgHom.ext fun y ↦ hr₂ (hc₁ (c₂ y)) (hc₂ y))
    (Ideal.Quotient.algHom_ext Λ <| AlgHom.ext fun x ↦ hr₁ (hc₂ (c₁ x)) (hc₁ x))

/-- Action of `congruencePushoutEquiv` on elements of `𝕋`: `mk t.1 ↦ mk t.2`. -/
theorem congruencePushoutEquiv_mk (𝕋 : Subalgebra Λ (𝕋₁ × 𝕋₂))
    (h₁ : ∀ x : 𝕋₁, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) (h₂ : ∀ y : 𝕋₂, ∃ x : 𝕋₁, (x, y) ∈ 𝕋)
    {t : 𝕋₁ × 𝕋₂} (ht : t ∈ 𝕋) :
    congruencePushoutEquiv 𝕋 h₁ h₂ (Ideal.Quotient.mk (leftBranchIdeal 𝕋 h₁) t.1) =
      Ideal.Quotient.mk (rightBranchIdeal 𝕋 h₂) t.2 := by
  rcases t with ⟨x, y⟩
  exact Ideal.Quotient.eq.mpr
    (show ((0 : 𝕋₁), _) ∈ 𝕋 by simpa using 𝕋.sub_mem (Classical.choose_spec (h₁ x)) ht)

/-- When the first branch is `𝕋₁ = Λ`, `leftBranchIdeal 𝕋 h₁ = congruenceAnnihilator 𝕋 h₁`. -/
theorem leftBranchIdeal_eq_congruenceAnnihilator (𝕋 : Subalgebra Λ (Λ × 𝕋₂))
    (h₁ : ∀ x : Λ, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) :
    leftBranchIdeal 𝕋 h₁ = congruenceAnnihilator 𝕋 h₁ := by
  ext c; rw [congruenceAnnihilator, Module.mem_annihilator]
  refine ⟨fun hc z ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((leftBranchIdeal 𝕋 h₁).mul_mem_right x hc),
    fun hc ↦ by
      have h1 := hc (Ideal.Quotient.mk (leftBranchIdeal 𝕋 h₁) 1)
      change Ideal.Quotient.mk (leftBranchIdeal 𝕋 h₁) (c * 1) = 0 at h1
      rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1⟩

/-- **Exact congruence criterion modulo primes/ideals `𝔭`**: a congruence `φ₂ : 𝕋₂ →ₐ[Λ] Λ ⧸ 𝔭`
matching `fst` on `𝕋 ⊆ Λ × 𝕋₂` exists iff `congruenceAnnihilator 𝕋 h₁ ≤ 𝔭`. -/
theorem exists_congruence_hom_iff_congruenceAnnihilator_le (𝕋 : Subalgebra Λ (Λ × 𝕋₂))
    (h₁ : ∀ x : Λ, ∃ y : 𝕋₂, (x, y) ∈ 𝕋) (h₂ : ∀ y : 𝕋₂, ∃ x : Λ, (x, y) ∈ 𝕋) (𝔭 : Ideal Λ) :
    (∃ φ₂ : 𝕋₂ →ₐ[Λ] (Λ ⧸ 𝔭), ∀ t ∈ 𝕋, Ideal.Quotient.mk 𝔭 t.1 = φ₂ t.2) ↔
      congruenceAnnihilator 𝕋 h₁ ≤ 𝔭 := by
  rw [← leftBranchIdeal_eq_congruenceAnnihilator 𝕋 h₁]
  refine ⟨fun ⟨φ₂, hφ₂⟩ c hc ↦ Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hφ₂ (c, 0) hc),
    fun hle ↦ ?_⟩
  let factor := Ideal.Quotient.liftₐ (leftBranchIdeal 𝕋 h₁) (Ideal.Quotient.mkₐ Λ 𝔭)
    fun _ hc ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hle hc)
  refine ⟨factor.comp ((congruencePushoutEquiv 𝕋 h₁ h₂).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ Λ (rightBranchIdeal 𝕋 h₂))), fun t ht ↦ ?_⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
  rw [← congruencePushoutEquiv_mk 𝕋 h₁ h₂ ht, AlgEquiv.symm_apply_apply]; rfl

section FittingIdeal
variable {d : ℕ}

/-- **Zeroth Fitting ideal** `Fitt_0(coker A) = (det A) ⊆ Λ` of a square presentation `A`. -/
@[expose] def matrixFittingIdeal (A : Matrix (Fin d) (Fin d) Λ) : Ideal Λ := Ideal.span {A.det}

/-- Cokernel module `Λ^d ⧸ range (toLin' A)` of a square presentation matrix `A`. -/
abbrev matrixCoker (A : Matrix (Fin d) (Fin d) Λ) : Type _ :=
  (Fin d → Λ) ⧸ LinearMap.range (Matrix.toLin' A)

/-- **Lower inclusion `Fitt_0(coker A) ≤ Ann_Λ(coker A)`** via Cramer's identity. -/
theorem matrixFittingIdeal_le_annihilator (A : Matrix (Fin d) (Fin d) Λ) :
    matrixFittingIdeal A ≤ Module.annihilator Λ (matrixCoker A) := by
  rw [matrixFittingIdeal, Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
  intro q; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (A.det • v) = (0 : matrixCoker A)
  rw [Submodule.Quotient.mk_eq_zero]; refine ⟨Matrix.toLin' A.adjugate v, ?_⟩
  change (Matrix.toLin' A ∘ₗ Matrix.toLin' A.adjugate) v = A.det • v
  rw [← Matrix.toLin'_mul, Matrix.mul_adjugate, map_smul, Matrix.toLin'_one]; rfl

/-- **Upper inclusion `Ann_Λ(coker A) ^ d ≤ Fitt_0(coker A)`** (Northcott / Hida–Mazur–Wiles). -/
theorem annihilator_pow_le_matrixFittingIdeal (A : Matrix (Fin d) (Fin d) Λ) :
    (Module.annihilator Λ (matrixCoker A)) ^ d ≤ matrixFittingIdeal A := by
  have hprod_mem : ∀ r : Fin d → Λ, (∀ i, r i ∈ Module.annihilator Λ (matrixCoker A)) →
      ∏ i : Fin d, r i ∈ matrixFittingIdeal A := fun r hr ↦ by
    have hex : ∀ j, ∃ w : Fin d → Λ, Matrix.toLin' A w = r j • Pi.single j (1 : Λ) := fun j ↦
      (Submodule.Quotient.mk_eq_zero _).mp <|
        (Module.mem_annihilator.mp (hr j)) (Submodule.Quotient.mk (Pi.single j (1 : Λ)))
    choose W hW using hex; let B : Matrix (Fin d) (Fin d) Λ := Matrix.of fun i j ↦ W j i
    have hAB : A * B = Matrix.diagonal r := by
      ext i j; have hij := congr_fun (hW j) i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply] at hij
      by_cases h : i = j
      · subst h; simpa [Matrix.mul_apply, B] using hij
      · simpa [Matrix.mul_apply, B, h] using hij
    have hdet := congr_arg Matrix.det hAB; rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
    exact Ideal.mem_span_singleton.mpr ⟨B.det, hdet.symm⟩
  suffices hgen : ∀ k : ℕ, ∀ x ∈ (Module.annihilator Λ (matrixCoker A)) ^ k,
      ∀ (g : Fin (d - k) → Λ), (∀ i, g i ∈ Module.annihilator Λ (matrixCoker A)) →
      k ≤ d → x * ∏ i : Fin (d - k), g i ∈ matrixFittingIdeal A by
    intro x hx; have h0 := hgen d x hx (fun i ↦ Fin.elim0 (by simpa using i))
      (fun i ↦ Fin.elim0 (by simpa using i)) le_rfl
    rwa [Finset.prod_eq_one fun i _ ↦ Fin.elim0 (by simpa using i), mul_one] at h0
  intro k; induction k with
  | zero =>
    intro x _ g hg _
    rw [show (∏ i : Fin (d - 0), g i) = ∏ i : Fin d, g (Fin.cast (Nat.sub_zero d).symm i) from
      Fintype.prod_equiv (finCongr (Nat.sub_zero d)) _ _ fun _ ↦ rfl]
    exact Ideal.mul_mem_left _ x (hprod_mem _ fun _ ↦ hg _)
  | succ k ih =>
    intro x hx g hg hkd; rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
      (fun _ _ hu hv ↦ by rw [add_mul]; exact Ideal.add_mem _ hu hv)
    let g' : Fin (d - k) → Λ := fun i ↦ if h : i.val < d - (k + 1) then g ⟨i.val, h⟩ else b
    have hsplit : d - k = (d - (k + 1)) + 1 := by omega
    have hprod : ∏ i : Fin (d - k), g' i = (∏ i : Fin (d - (k + 1)), g i) * b := by
      rw [show ∏ i : Fin (d - k), g' i = ∏ j : Fin ((d - (k + 1)) + 1), g' (Fin.cast hsplit.symm j)
          from Fintype.prod_equiv (finCongr hsplit) _ _ fun _ ↦ rfl, Fin.prod_univ_castSucc]
      congr 1; · exact Finset.prod_congr rfl fun j _ ↦ by simp [g', j.isLt]
      simp [g']
    have hmem := ih a ha g' (fun i ↦ by dsimp only [g']; split_ifs with h; exacts [hg _, hb])
      (by omega)
    rw [hprod, ← mul_assoc, mul_right_comm] at hmem; simpa [mul_assoc] using hmem

/-- **Equal radicals `√Fitt_0(coker A) = √Ann_Λ(coker A)`**. -/
theorem radical_matrixFittingIdeal_eq_radical_annihilator (A : Matrix (Fin d) (Fin d) Λ) :
    (matrixFittingIdeal A).radical = (Module.annihilator Λ (matrixCoker A)).radical :=
  le_antisymm (Ideal.radical_mono (matrixFittingIdeal_le_annihilator A)) fun _ ⟨m, hm⟩ ↦
    ⟨m * d, by rw [pow_mul]; exact annihilator_pow_le_matrixFittingIdeal A (Ideal.pow_mem_pow hm d)⟩

end FittingIdeal
end CongruenceModuleAndFittingIdeal

/-! ### 5. Concrete 0-Binder Realizations and Sharp Counterexamples -/

section ConcreteRealizations

/-- `1 * 4 ^ k - 1 ∈ Ideal.span {(3 : ZMod 9)}` for every `k : ℕ`. -/
theorem zmod9_weight_mem_span_three (k : ℕ) :
    (1 : ZMod 9) * (4 : ZMod 9) ^ k - 1 ∈ Ideal.span {(3 : ZMod 9)} := by
  rw [one_mul, Ideal.mem_span_singleton, ← Nat.div_add_mod k 3, pow_add, pow_mul,
    show (4 : ZMod 9) ^ 3 = 1 by decide, one_pow, one_mul]
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  rcases show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega with h | h | h <;> rw [h]
  exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

/-- **Concrete `p = 3, 5` finite-level diamond algebras and `ℤ_[3]`/`ℤ_[5]` weight evaluations**.
-/
theorem diamondAlgebra_zmod9_zmod25_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩; have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let I₃ : Ideal (ZMod 9) := Ideal.span {3}; let I₅ : Ideal (ZMod 25) := Ideal.span {5}
    have _ : IsAdicComplete I₃ (ZMod 9) := isAdicComplete_zmodPow 3 2
    have _ : IsAdicComplete I₅ (ZMod 25) := isAdicComplete_zmodPow 5 2
    have h3 : (3 : ZMod 9) ∈ I₃ := Ideal.subset_span rfl
    have h5 : (5 : ZMod 25) ∈ I₅ := Ideal.subset_span rfl
    have hmem : ∀ (p : ℕ) [Fact p.Prime],
        (1 : ℤ_[p]) * ((p : ℤ_[p]) + 1) ^ 2 - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := fun p _ ↦
      padicInt_weight_mem_maximalIdeal (by simp) (by
        rw [add_sub_cancel_right, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd]) 2
    let ev₃ := weightEval (IsLocalRing.maximalIdeal ℤ_[3]) 2 1 ((3 : ℤ_[3]) + 1) (hmem 3)
    let ev₅ := weightEval (IsLocalRing.maximalIdeal ℤ_[5]) 2 1 ((5 : ℤ_[5]) + 1) (hmem 5)
    (Nat.card (Polynomial (ZMod 9) ⧸ Ideal.span {diamondPoly (ZMod 9) 3}) = 729 ∧
      Nat.card (PowerSeries (ZMod 9) ⧸ Ideal.span {diamondSeries (ZMod 9) 3}) = 729 ∧
      diamondPowerSeriesEquiv (ZMod 9) 3 1 I₃ h3 (Ideal.Quotient.mk _ (1 + PowerSeries.X)) =
        AddMonoidAlgebra.single (1 : ZMod 3) 1) ∧
    (Nat.card (Polynomial (ZMod 25) ⧸ Ideal.span {diamondPoly (ZMod 25) 5}) = 9765625 ∧
      Nat.card (PowerSeries (ZMod 25) ⧸ Ideal.span {diamondSeries (ZMod 25) 5}) = 9765625 ∧
      diamondPowerSeriesEquiv (ZMod 25) 5 1 I₅ h5 (Ideal.Quotient.mk _ (1 + PowerSeries.X)) =
        AddMonoidAlgebra.single (1 : ZMod 5) 1) ∧
    (ev₃ ((1 : PowerSeries ℤ_[3]) + PowerSeries.X) = 16 ∧
      RingHom.ker ev₃.toRingHom = weightIdeal 2 1 ((3 : ℤ_[3]) + 1) ∧
      ev₅ ((1 : PowerSeries ℤ_[5]) + PowerSeries.X) = 36 ∧
      RingHom.ker ev₅.toRingHom = weightIdeal 2 1 ((5 : ℤ_[5]) + 1)) := by
  intro _ _ I₃ I₅ _ _ h3 h5 _ ev₃ ev₅
  refine ⟨⟨by rw [Nat.card_congr (diamondPolyQuotEquiv (ZMod 9) 3).toEquiv,
        card_addMonoidAlgebra_zmod, Nat.card_zmod]; norm_num,
      by rw [show (3 : ℕ) = 3 ^ 1 from rfl, Nat.card_congr
        (diamondPowerSeriesEquiv (ZMod 9) 3 1 I₃ h3).toEquiv, card_addMonoidAlgebra_zmod,
        Nat.card_zmod]; norm_num, diamondPowerSeriesEquiv_mk_one_add_X _ 3 1 I₃ h3⟩,
    ⟨by rw [Nat.card_congr (diamondPolyQuotEquiv (ZMod 25) 5).toEquiv,
        card_addMonoidAlgebra_zmod, Nat.card_zmod]; norm_num,
      by rw [show (5 : ℕ) = 5 ^ 1 from rfl, Nat.card_congr
        (diamondPowerSeriesEquiv (ZMod 25) 5 1 I₅ h5).toEquiv, card_addMonoidAlgebra_zmod,
        Nat.card_zmod]; norm_num, diamondPowerSeriesEquiv_mk_one_add_X _ 5 1 I₅ h5⟩,
    ⟨by change weightEval _ 2 1 _ _ (1 + PowerSeries.X) = 16; rw [weightEval_one_add_X]; norm_num,
     ker_weightEval _ 2 1 _ _,
     by change weightEval _ 2 1 _ _ (1 + PowerSeries.X) = 36; rw [weightEval_one_add_X]; norm_num,
     ker_weightEval _ 2 1 _ _⟩⟩

private theorem card_conj_end {R' M₁ M₂ : Type*} [Ring R'] [AddCommGroup M₁] [Module R' M₁]
    [Finite M₁] [AddCommGroup M₂] [Module R' M₂] [Finite M₂] (e : M₁ ≃ₗ[R'] M₂)
    (S : Module.End R' M₁) (T : Module.End R' M₂)
    (hST : e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap = T) :
    Nat.card (LinearMap.range S) = Nat.card (LinearMap.range T) ∧
      Nat.card (LinearMap.ker S) = Nat.card (LinearMap.ker T) ∧
      Nat.card (ordinarySubmodule S) = Nat.card (ordinarySubmodule T) := by
  have h1 : e.toLinearMap ∘ₗ S = T ∘ₗ e.toLinearMap :=
    LinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun hST (e x)
  have h2 : e.symm.toLinearMap ∘ₗ T = S ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun y ↦ e.injective (by simpa using (LinearMap.congr_fun hST y).symm)
  have mkEq : ∀ (P : Submodule R' M₁) (Q : Submodule R' M₂),
      (∀ x ∈ P, e x ∈ Q) → (∀ y ∈ Q, e.symm y ∈ P) → Nat.card P = Nat.card Q := fun _ _ ha hb ↦
    Nat.card_congr ⟨fun x ↦ ⟨e x.1, ha x.1 x.2⟩, fun y ↦ ⟨e.symm y.1, hb y.1 y.2⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  exact ⟨mkEq _ _ (fun _ ⟨x, hx⟩ ↦ ⟨e x, hx ▸ (LinearMap.congr_fun h1 x).symm⟩)
      (fun _ ⟨x, hx⟩ ↦ ⟨e.symm x, e.injective <| by
        rw [LinearEquiv.apply_symm_apply, ← hx]; exact LinearMap.congr_fun hST x⟩),
    mkEq _ _ (fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢; simpa [hx] using (LinearMap.congr_fun h1 x).symm)
      (fun y hy ↦ by
        rw [LinearMap.mem_ker] at hy ⊢; exact e.injective (by
          simpa [hy] using LinearMap.congr_fun hST y)),
    mkEq _ _ (fun x hx ↦ map_ordinarySubmodule_le e.toLinearMap h1 ⟨x, hx, rfl⟩)
      (fun y hy ↦ map_ordinarySubmodule_le e.symm.toLinearMap h2 ⟨y, hy, rfl⟩)⟩

private theorem conj_specializeEnd_mat2 {R' Λ' : Type*} [CommRing R'] [CommRing Λ'] [Algebra R' Λ']
    (ev : Λ' →ₐ[R'] R') (M : Matrix (Fin 2) (Fin 2) Λ') (A : Matrix (Fin 2) (Fin 2) R')
    (hM : M.map ev.toRingHom = A) :
    (specializationFreeEquiv ev 2).toLinearMap ∘ₗ
        specializeEnd (R := R') (RingHom.ker ev.toRingHom) (Matrix.toLin' M) ∘ₗ
        (specializationFreeEquiv ev 2).symm.toLinearMap = Matrix.toLin' A :=
  LinearMap.ext fun w ↦ by
    change specializationFreeEquiv ev 2 (specializeEnd (R := R') (RingHom.ker ev.toRingHom)
      (Matrix.toLin' M) ((specializationFreeEquiv ev 2).symm w)) = Matrix.toLin' A w
    rw [specializationFreeEquiv_specializeEnd, LinearMap.toMatrix'_toLin', hM]

/-- **Concrete rank-`2` `Λ`-adic Hecke algebra, weight-`k` specialization, Module-1 ordinary
idempotent constancy, eigenform lifting, and unimodular Fourier–Hecke duality** over
`(ZMod 9)⟦X⟧`. -/
theorem rankTwo_lambda_hecke_control_realization :
    let U : Module.End (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9)) :=
      Matrix.toLin' !![1 + PowerSeries.X, 1; 0, 2 + PowerSeries.X]
    let T : Unit → Module.End (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9)) := fun _ ↦ U
    have _ : IsAdicComplete (Ideal.span {(3 : ZMod 9)}) (ZMod 9) := isAdicComplete_zmodPow 3 2
    (∀ k : ℕ,
      let ev := weightEval (Ideal.span {(3 : ZMod 9)}) k 1 (4 : ZMod 9)
        (zmod9_weight_mem_span_three k)
      let P := RingHom.ker ev.toRingHom
      let MP := (Fin 2 → PowerSeries (ZMod 9)) ⧸
        (P • (⊤ : Submodule (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))))
      have _ : Finite MP := Finite.of_equiv (Fin 2 → ZMod 9) (specializationFreeEquiv ev 2).symm
      P = weightIdeal k 1 (4 : ZMod 9) ∧ Nat.card MP = 81 ∧
        IsUnit (specializeEnd (R := ZMod 9) P U) ∧
        hidaIdemp (specializeEnd (R := ZMod 9) P U) = 1 ∧
        Nat.card (ordinarySubmodule (specializeEnd (R := ZMod 9) P U)) = 81 ∧
        ∃ ψ : heckeAlg T →ₐ[ZMod 9] ZMod 9,
          ψ ⟨U, Algebra.subset_adjoin ⟨(), rfl⟩⟩ = (4 : ZMod 9) ^ k ∧
          ψ (algebraMap (PowerSeries (ZMod 9)) (heckeAlg T) (1 + PowerSeries.X)) =
            (4 : ZMod 9) ^ k) ∧
    (let a₁ : (Fin 2 → PowerSeries (ZMod 9)) →ₗ[PowerSeries (ZMod 9)] PowerSeries (ZMod 9) :=
        { toFun := fun f ↦ f 0 + f 1, map_add' := fun _ _ ↦ by simp [add_add_add_comm]
          map_smul' := fun _ _ ↦ by simp [mul_add] }
      let b := LinearEquiv.refl (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))
      (fourierHeckeGram (𝕋 := Fin 2 → PowerSeries (ZMod 9)) a₁ b b).det = 1 ∧
        IsUnit (fourierHeckeGram (𝕋 := Fin 2 → PowerSeries (ZMod 9)) a₁ b b).det) := by
  intro U T _; refine ⟨fun k ↦ ?_, by
    intro a₁ b
    have hgram : fourierHeckeGram (𝕋 := Fin 2 → PowerSeries (ZMod 9)) a₁ b b = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [fourierHeckeGram, a₁, b]
    rw [hgram, Matrix.det_one]; exact ⟨rfl, isUnit_one⟩⟩
  intro ev P MP _
  have hcard : Nat.card MP = 81 := by
    rw [card_specialization_eq_of_free ev (LinearEquiv.refl _ _), Nat.card_zmod]; norm_num
  let e := specializationFreeEquiv ev 2
  let Mk : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![(4 : ZMod 9) ^ k, 1; 0, 1 + (4 : ZMod 9) ^ k]
  have hconj : e.toLinearMap ∘ₗ specializeEnd (R := ZMod 9) P U ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' Mk := conj_specializeEnd_mat2 ev _ Mk (by
    have h2X : (2 + PowerSeries.X : PowerSeries (ZMod 9)) = 1 + (1 + PowerSeries.X) := by ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mk, ev, h2X, weightEval_one_add_X])
  have hdet : Mk.det = 2 := by
    simp only [Mk, Matrix.det_fin_two_of, mul_zero, sub_zero]
    rw [← Nat.div_add_mod k 3, pow_add, pow_mul, show (4 : ZMod 9) ^ 3 = 1 by decide, one_pow,
      one_mul]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega with h | h | h <;> rw [h] <;> decide
  have hUunit : IsUnit (specializeEnd (R := ZMod 9) P U) := by
    have h25 : (5 : ZMod 9) * 2 = 1 := by decide
    have h1 : Matrix.toLin' Mk ∘ₗ Matrix.toLin' ((5 : ZMod 9) • Mk.adjugate) = 1 := by
      rw [← Matrix.toLin'_mul, Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, h25, one_smul,
        Matrix.toLin'_one]; rfl
    have h2 : Matrix.toLin' ((5 : ZMod 9) • Mk.adjugate) ∘ₗ Matrix.toLin' Mk = 1 := by
      rw [← Matrix.toLin'_mul, Matrix.smul_mul, Matrix.adjugate_mul, hdet, smul_smul, h25, one_smul,
        Matrix.toLin'_one]; rfl
    refine ⟨⟨specializeEnd (R := ZMod 9) P U,
        e.symm.toLinearMap ∘ₗ Matrix.toLin' ((5 : ZMod 9) • Mk.adjugate) ∘ₗ e.toLinearMap,
      LinearMap.ext fun q ↦ e.injective <| by
        have h := LinearMap.congr_fun h1 (e q); rw [← hconj] at h
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_apply_eq_self,
          mul_apply_eq_comp] using h,
      LinearMap.ext fun q ↦ e.injective <| by
        have h := LinearMap.congr_fun h2 (e q); rw [← hconj] at h
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          LinearEquiv.symm_apply_apply, one_apply_eq_self, mul_apply_eq_comp] using h⟩, rfl⟩
  have hId1 : hidaIdemp (specializeEnd (R := ZMod 9) P U) = 1 :=
    hidaIdemp_eq_one_iff_isUnit.mpr hUunit
  have hordCard : Nat.card (ordinarySubmodule (specializeEnd (R := ZMod 9) P U)) = 81 := by
    rw [show ordinarySubmodule (specializeEnd (R := ZMod 9) P U) = ⊤ by
        ext _; rw [mem_ordinarySubmodule_iff, hId1]; exact ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩,
      Nat.card_congr Submodule.topEquiv.toEquiv, hcard]
  let v₀ := e.symm ![1, 0]; have hv₀ : e v₀ = ![1, 0] := e.apply_symm_apply _
  have hUv₀ : specializeEnd (R := ZMod 9) P U v₀ = (4 : ZMod 9) ^ k • v₀ := e.injective <| by
    have h := LinearMap.congr_fun hconj ![1, 0]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [show e (specializeEnd (R := ZMod 9) P U v₀) = Matrix.toLin' Mk ![1, 0] from h,
      map_smul, hv₀]
    ext i; fin_cases i <;> simp [Mk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hsm (c : ZMod 9) : e (c • v₀) 0 = c := by rw [map_smul, hv₀]; simp
  have heig : ∀ S ∈ specializedHeckeAlg (R := ZMod 9) P T, S v₀ = (e (S v₀) 0) • v₀ := fun S hS ↦ by
    induction hS using Algebra.adjoin_induction with
    | mem _ hi => rcases hi with ⟨_, rfl⟩; change specializeEnd (R := ZMod 9) P U v₀ = _
                  rw [hUv₀, hsm]
    | algebraMap r => rw [Module.algebraMap_end_apply, hsm]
    | add A B _ _ hA hB =>
      change A v₀ + B v₀ = e (A v₀ + B v₀) 0 • v₀
      rw [map_add, Pi.add_apply, add_smul, ← hA, ← hB]
    | mul A B _ _ hA hB =>
      change A (B v₀) = e (A (B v₀)) 0 • v₀
      have hAB : A (B v₀) = (e (B v₀) 0 * e (A v₀) 0) • v₀ := by
        conv_lhs => rw [hB, map_smul, hA, smul_smul]
      rw [hAB, hsm]
  let φk : specializedHeckeAlg (R := ZMod 9) P T →ₐ[ZMod 9] ZMod 9 :=
    { toFun := fun S ↦ e (S.1 v₀) 0
      map_one' := by change e v₀ 0 = 1; rw [hv₀]; rfl
      map_zero' := by change e (0 : MP) 0 = 0; rw [map_zero, Pi.zero_apply]
      map_add' := fun A B ↦ by change e (A.1 v₀ + B.1 v₀) 0 = _; rw [map_add, Pi.add_apply]
      commutes' := fun r ↦ by
        change e ((algebraMap (ZMod 9) (Module.End (ZMod 9) _) r) v₀) 0 = r
        rw [Module.algebraMap_end_apply, hsm]
      map_mul' := fun A B ↦ by
        change e (A.1 (B.1 v₀)) 0 = _; conv_lhs => rw [heig B.1 B.2]
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] }
  exact ⟨ker_weightEval _ k 1 4 _, hcard, hUunit, hId1, hordCard, liftEigenformChar ev T φk,
    by change e (specializeEnd (R := ZMod 9) P U v₀) 0 = _; rw [hUv₀, hsm],
    by rw [liftEigenformChar_algebraMap, weightEval_one_add_X, one_mul]⟩

/-- Concrete diagonal congruence subalgebra `𝕋_m = {(a, b) ∈ ℤ × ℤ | m ∣ a - b} ⊆ ℤ × ℤ`. -/
@[expose] def intCongruenceSubalgebra (m : ℤ) : Subalgebra ℤ (ℤ × ℤ) :=
  { carrier := { p | m ∣ p.1 - p.2 }, one_mem' := by simp, zero_mem' := by simp
    algebraMap_mem' := fun _ ↦ by simp
    mul_mem' := fun {p q} hp hq ↦ by
      change m ∣ p.1 * q.1 - p.2 * q.2
      rw [show p.1 * q.1 - p.2 * q.2 = (p.1 - p.2) * q.1 + p.2 * (q.1 - q.2) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hq _)
    add_mem' := fun {p q} hp hq ↦ by
      change m ∣ (p.1 + q.1) - (p.2 + q.2)
      rw [show (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) by ring]; exact dvd_add hp hq }

/-- **Concrete congruence module `ℤ/3ℤ` and `ℤ/5ℤ` witnesses** with exact Fitting ideals,
annihilators, cardinalities, and prime congruence separation. -/
theorem congruenceModule_zmod3_zmod5_realization :
    let h₁ (m : ℤ) : ∀ x : ℤ, ∃ y : ℤ, (x, y) ∈ intCongruenceSubalgebra m :=
      fun x ↦ ⟨x, by simp [intCongruenceSubalgebra]⟩
    let T₃ := intCongruenceSubalgebra 3; let T₅ := intCongruenceSubalgebra 5
    (congruenceAnnihilator T₃ (h₁ 3) = Ideal.span {(3 : ℤ)} ∧
      Nat.card (congruenceModule T₃ (h₁ 3)) = 3 ∧
      (∃ φ₂ : ℤ →ₐ[ℤ] (ℤ ⧸ Ideal.span {(3 : ℤ)}), ∀ t ∈ T₃, Ideal.Quotient.mk _ t.1 = φ₂ t.2) ∧
      (¬ ∃ φ₂ : ℤ →ₐ[ℤ] (ℤ ⧸ Ideal.span {(5 : ℤ)}), ∀ t ∈ T₃, Ideal.Quotient.mk _ t.1 = φ₂ t.2) ∧
      matrixFittingIdeal !![(3 : ℤ)] = Ideal.span {(3 : ℤ)}) ∧
    (congruenceAnnihilator T₅ (h₁ 5) = Ideal.span {(5 : ℤ)} ∧
      Nat.card (congruenceModule T₅ (h₁ 5)) = 5 ∧
      (∃ φ₂ : ℤ →ₐ[ℤ] (ℤ ⧸ Ideal.span {(5 : ℤ)}), ∀ t ∈ T₅, Ideal.Quotient.mk _ t.1 = φ₂ t.2) ∧
      (¬ ∃ φ₂ : ℤ →ₐ[ℤ] (ℤ ⧸ Ideal.span {(3 : ℤ)}), ∀ t ∈ T₅, Ideal.Quotient.mk _ t.1 = φ₂ t.2) ∧
      matrixFittingIdeal !![(5 : ℤ)] = Ideal.span {(5 : ℤ)}) := by
  intro h₁ _ _
  let h₂ (m : ℤ) : ∀ y : ℤ, ∃ x : ℤ, (x, y) ∈ intCongruenceSubalgebra m :=
    fun y ↦ ⟨y, by simp [intCongruenceSubalgebra]⟩
  have hcase (m q : ℕ) (hndvd : ¬ ((q : ℤ) ∣ (m : ℤ))) :
      let Tm := intCongruenceSubalgebra m
      congruenceAnnihilator Tm (h₁ m) = Ideal.span {(m : ℤ)} ∧
        Nat.card (congruenceModule Tm (h₁ m)) = m ∧
        (∃ φ₂ : ℤ →ₐ[ℤ] (ℤ ⧸ Ideal.span {(m : ℤ)}), ∀ t ∈ Tm, Ideal.Quotient.mk _ t.1 = φ₂ t.2) ∧
        (¬ ∃ φ₂ : ℤ →ₐ[ℤ] (ℤ ⧸ Ideal.span {(q : ℤ)}), ∀ t ∈ Tm, Ideal.Quotient.mk _ t.1 = φ₂ t.2) ∧
        matrixFittingIdeal !![(m : ℤ)] = Ideal.span {(m : ℤ)} := by
    intro Tm
    have hl : leftBranchIdeal Tm (h₁ m) = Ideal.span {(m : ℤ)} := by
      ext x; simp [Tm, leftBranchIdeal, intCongruenceSubalgebra, Ideal.mem_span_singleton]
    have ha := (leftBranchIdeal_eq_congruenceAnnihilator Tm (h₁ m)).symm.trans hl
    refine ⟨ha, by rw [congruenceModule, hl,
        Nat.card_congr (Int.quotientSpanNatEquivZMod m).toEquiv, Nat.card_zmod],
      (exists_congruence_hom_iff_congruenceAnnihilator_le _ (h₁ m) (h₂ m) _).mpr (by rw [ha]),
      fun h ↦ hndvd <| Ideal.mem_span_singleton.mp <|
        (ha ▸ (exists_congruence_hom_iff_congruenceAnnihilator_le _ (h₁ m) (h₂ m) _).mp h)
          (Ideal.subset_span rfl), by simp [matrixFittingIdeal]⟩
  exact ⟨hcase 3 5 (by omega), hcase 5 3 (by omega)⟩

/-- **Sharp counterexample (`P`-torsion breaks constant specialization rank)**:
`M = (ZMod 9)⟦X⟧ ⧸ weightIdeal 0 1 4` jumps specialization cardinality `9 → 3` at `k = 0, 1`. -/
theorem torsion_breaks_constant_specialization_rank_counterexample :
    let Λ := PowerSeries (ZMod 9); let P₀ : Ideal Λ := weightIdeal 0 1 (4 : ZMod 9)
    let P₁ : Ideal Λ := weightIdeal 1 1 (4 : ZMod 9); let M := Λ ⧸ P₀
    (∀ c ∈ P₀, ∀ x : M, c • x = 0) ∧ Nat.card (M ⧸ (P₀ • (⊤ : Submodule Λ M))) = 9 ∧
      Nat.card (M ⧸ (P₁ • (⊤ : Submodule Λ M))) = 3 ∧
      Nat.card (M ⧸ (P₀ • (⊤ : Submodule Λ M))) ≠ Nat.card (M ⧸ (P₁ • (⊤ : Submodule Λ M))) := by
  intro Λ P₀ P₁ M; let w₁ := weightElement 1 1 (4 : ZMod 9)
  have _ : IsAdicComplete (Ideal.span {(3 : ZMod 9)}) (ZMod 9) := isAdicComplete_zmodPow 3 2
  have htors : ∀ c ∈ P₀, ∀ x : M, c • x = 0 := fun c hc x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (P₀.mul_mem_right f hc)
  let e₀ : M ≃ₐ[ZMod 9] ZMod 9 :=
    weightQuotEquiv (Ideal.span {(3 : ZMod 9)}) 0 1 4 (zmod9_weight_mem_span_three 0)
  have hc0 : Nat.card (M ⧸ (P₀ • (⊤ : Submodule Λ M))) = 9 := by
    have hbot : (P₀ • (⊤ : Submodule Λ M)) = ⊥ := eq_bot_iff.mpr fun _ hx ↦
      (Submodule.mem_bot Λ).mpr <| Submodule.smul_induction_on hx
        (fun c hc y _ ↦ htors c hc y) (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
    rw [hbot, Nat.card_congr (Submodule.quotEquivOfEqBot ⊥ rfl).toEquiv,
      Nat.card_congr e₀.toEquiv, Nat.card_zmod]
  let q93 : ZMod 9 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)
  have hmk1 : e₀ (Ideal.Quotient.mk P₀ w₁) = (-3 : ZMod 9) := by
    change weightEval (Ideal.span {(3 : ZMod 9)}) 0 1 4 (zmod9_weight_mem_span_three 0)
      ((1 + PowerSeries.X) - PowerSeries.C ((1 : ZMod 9) * 4 ^ 1)) = (-3 : ZMod 9)
    rw [map_sub, weightEval_one_add_X, show PowerSeries.C ((1 : ZMod 9) * 4 ^ 1) =
      algebraMap (ZMod 9) Λ ((1 : ZMod 9) * 4 ^ 1) from rfl, AlgHom.commutes]; decide
  have hker : ∀ x : M, q93 (e₀ x) = 0 ↔ x ∈ (P₁ • (⊤ : Submodule Λ M)) := fun x ↦
    ⟨fun hx ↦ by
      rcases (show ∀ a : ZMod 9, q93 a = 0 → ∃ c : ZMod 9, a = (-3 : ZMod 9) * c by decide)
        (e₀ x) hx with ⟨c, hc⟩
      rw [show x = w₁ • e₀.symm c from e₀.injective <| by
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (e₀.symm c)
        rw [← hg, show w₁ • Ideal.Quotient.mk P₀ g =
            Ideal.Quotient.mk P₀ w₁ * Ideal.Quotient.mk P₀ g from rfl,
          map_mul, hg, AlgEquiv.apply_symm_apply, hmk1, hc]]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top,
    fun hx ↦ Submodule.smul_induction_on hx (fun _ hc y _ ↦ by
        rcases Ideal.mem_span_singleton.mp hc with ⟨g, rfl⟩
        obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [show (w₁ * g) • Ideal.Quotient.mk P₀ h =
            Ideal.Quotient.mk P₀ w₁ * Ideal.Quotient.mk P₀ (g * h) by
            change Ideal.Quotient.mk P₀ ((w₁ * g) * h) = _; rw [mul_assoc, map_mul],
          map_mul, map_mul, hmk1, show q93 (-3 : ZMod 9) = 0 by decide, zero_mul])
      (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])⟩
  let e₁ : (M ⧸ (P₁ • (⊤ : Submodule Λ M))) ≃ ZMod 3 :=
    ⟨fun q ↦ Quotient.liftOn' q (fun x ↦ q93 (e₀ x)) fun _ _ hab ↦ by
        have h0 := (hker _).mpr ((Submodule.quotientRel_def _).mp hab)
        rwa [map_sub, map_sub, sub_eq_zero] at h0,
      fun z ↦ Submodule.Quotient.mk (e₀.symm (z.val : ZMod 9)),
      fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change Submodule.Quotient.mk (e₀.symm ((q93 (e₀ x)).val : ZMod 9)) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, ← hker, map_sub, map_sub, AlgEquiv.apply_symm_apply,
          map_natCast, ZMod.natCast_zmod_val, sub_self],
      fun z ↦ by
        change q93 (e₀ (e₀.symm (z.val : ZMod 9))) = z
        rw [AlgEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]⟩
  have hc1 : Nat.card (M ⧸ (P₁ • (⊤ : Submodule Λ M))) = 3 := by
    rw [Nat.card_congr e₁, Nat.card_zmod]
  exact ⟨htors, hc0, hc1, by omega⟩

private theorem card_diag_unit_twoByTwo {R : Type} [CommRing R] {a b : R} (ha : IsUnit a) :
    Nat.card (LinearMap.ker (Matrix.toLin' !![a, 0; 0, b])) = Nat.card { t : R // b * t = 0 } ∧
      Nat.card (LinearMap.range (Matrix.toLin' !![a, 0; 0, b])) *
        Nat.card { t : R // b * t = 0 } = Nat.card R ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) R := !![a, 0; 0, b]
  have ha0 : ∀ x : R, a * x = 0 → x = 0 := fun x hx ↦ by
    rcases ha with ⟨u, rfl⟩; have h := congr_arg ((↑u⁻¹ : R) * ·) hx
    rwa [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h
  let eK : { t : R // b * t = 0 } ≃ LinearMap.ker (Matrix.toLin' A) :=
    { toFun := fun t ↦ ⟨![0, t.1], by
        rw [LinearMap.mem_ker]; ext i; fin_cases i
        · simp [A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        · simpa [A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using t.2⟩
      invFun := fun v ↦ ⟨v.1 1, by
        have hc := congr_fun (show Matrix.toLin' A v.1 = 0 from v.2) 1
        rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc
        simpa [A] using hc⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun v ↦ Subtype.ext <| by
        have hc := congr_fun (show Matrix.toLin' A v.1 = 0 from v.2) 0
        rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc
        have h0 : v.1 0 = 0 := ha0 _ (by simpa [A] using hc)
        ext i; fin_cases i <;> simp [h0] }
  have hk := (Nat.card_congr eK).symm
  have hmul : Nat.card (LinearMap.range (Matrix.toLin' A)) *
      Nat.card (LinearMap.ker (Matrix.toLin' A)) = Nat.card R ^ 2 := by
    rw [← Nat.card_congr (Matrix.toLin' A).quotKerEquivRange.toEquiv]
    change Nat.card ((Fin 2 → R) ⧸ (Matrix.toLin' A).ker.toAddSubgroup) *
      Nat.card (Matrix.toLin' A).ker.toAddSubgroup = Nat.card R ^ 2
    rw [← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_fun, Nat.card_fin]
  exact ⟨hk, hk ▸ hmul⟩

private theorem ordinarySubmodule_mat2_of_pow {R' : Type} [CommRing R'] [Finite R']
    {M E : Matrix (Fin 2) (Fin 2) R'} {m : ℕ} (hm : 0 < m) (hpow : M ^ m = E) (hE : E * E = E) :
    ordinarySubmodule (Matrix.toLin' M) = LinearMap.range (Matrix.toLin' E) := by
  have hElin : Matrix.toLin' E ∘ₗ Matrix.toLin' E = Matrix.toLin' E := by
    rw [← Matrix.toLin'_mul, hE]
  have hMpow : ∀ r : ℕ, (Matrix.toLin' M) ^ r = Matrix.toLin' (M ^ r) := fun r ↦ by
    induction r with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ r ih => rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih, ← Matrix.toLin'_mul]
  have hid : hidaIdemp (Matrix.toLin' M) = Matrix.toLin' E := by
    rw [hidaIdemp_eq_pow_of_isIdempotentElem hm (by rw [hMpow, hpow]; exact hElin), hMpow, hpow]
  ext v; rw [mem_ordinarySubmodule_iff, hid]
  exact ⟨fun hv ↦ ⟨v, hv⟩, fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun hElin w⟩

/-- **Sharp counterexample (non-ordinary positive-slope family fails control rank constancy)**:
1. Over `(ZMod 9)⟦X⟧`, `U = !![1 + X, 0; 0, X]` jumps `range` `9 → 27` and `ker` `9 → 3` between
   `k = 0` and `k = 1`, while `ordinarySubmodule` stays `9`.
2. Over `(ZMod 5)[X]`, `V = !![1, 0; 0, X]` jumps `ordinarySubmodule` `5 → 25` at `X = 0, 1`. -/
theorem nonOrdinary_positiveSlope_breaks_control_counterexample :
    let Λ := PowerSeries (ZMod 9); let Q := Polynomial (ZMod 5)
    let U : Module.End Λ (Fin 2 → Λ) := Matrix.toLin' !![1 + PowerSeries.X, 0; 0, PowerSeries.X]
    have _ : IsAdicComplete (Ideal.span {(3 : ZMod 9)}) (ZMod 9) := isAdicComplete_zmodPow 3 2
    let ev₀ := weightEval (Ideal.span {(3 : ZMod 9)}) 0 1 4 (zmod9_weight_mem_span_three 0)
    let ev₁ := weightEval (Ideal.span {(3 : ZMod 9)}) 1 1 4 (zmod9_weight_mem_span_three 1)
    let P₀ := RingHom.ker ev₀.toRingHom; let P₁ := RingHom.ker ev₁.toRingHom
    have _ : Finite ((Fin 2 → Λ) ⧸ (P₀ • (⊤ : Submodule Λ (Fin 2 → Λ)))) :=
      Finite.of_equiv (Fin 2 → ZMod 9) (specializationFreeEquiv ev₀ 2).symm
    have _ : Finite ((Fin 2 → Λ) ⧸ (P₁ • (⊤ : Submodule Λ (Fin 2 → Λ)))) :=
      Finite.of_equiv (Fin 2 → ZMod 9) (specializationFreeEquiv ev₁ 2).symm
    let V : Module.End Q (Fin 2 → Q) := Matrix.toLin' !![1, 0; 0, Polynomial.X]
    let pv₀ : Q →ₐ[ZMod 5] ZMod 5 := aeval 0; let pv₁ : Q →ₐ[ZMod 5] ZMod 5 := aeval 1
    let Q₀ := RingHom.ker pv₀.toRingHom; let Q₁ := RingHom.ker pv₁.toRingHom
    have _ : Finite ((Fin 2 → Q) ⧸ (Q₀ • (⊤ : Submodule Q (Fin 2 → Q)))) :=
      Finite.of_equiv (Fin 2 → ZMod 5) (specializationFreeEquiv pv₀ 2).symm
    have _ : Finite ((Fin 2 → Q) ⧸ (Q₁ • (⊤ : Submodule Q (Fin 2 → Q)))) :=
      Finite.of_equiv (Fin 2 → ZMod 5) (specializationFreeEquiv pv₁ 2).symm
    (Nat.card (LinearMap.range (specializeEnd (R := ZMod 9) P₀ U)) = 9 ∧
      Nat.card (LinearMap.range (specializeEnd (R := ZMod 9) P₁ U)) = 27 ∧
      Nat.card (LinearMap.ker (specializeEnd (R := ZMod 9) P₀ U)) = 9 ∧
      Nat.card (LinearMap.ker (specializeEnd (R := ZMod 9) P₁ U)) = 3 ∧
      Nat.card (ordinarySubmodule (specializeEnd (R := ZMod 9) P₀ U)) = 9 ∧
      Nat.card (ordinarySubmodule (specializeEnd (R := ZMod 9) P₁ U)) = 9) ∧
    (Nat.card (ordinarySubmodule (specializeEnd (R := ZMod 5) Q₀ V)) = 5 ∧
      Nat.card (ordinarySubmodule (specializeEnd (R := ZMod 5) Q₁ V)) = 25) := by
  intro Λ Q U _ ev₀ ev₁ P₀ P₁ _ _ V pv₀ pv₁ Q₀ Q₁ _ _
  let MU : Matrix (Fin 2) (Fin 2) Λ := !![1 + PowerSeries.X, 0; 0, PowerSeries.X]
  let MV : Matrix (Fin 2) (Fin 2) Q := !![1, 0; 0, Polynomial.X]
  let A₀ : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![1, 0; 0, 0]
  let A₁ : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![4, 0; 0, 3]
  let B₀ : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 0; 0, 0]
  have hc0 := card_conj_end (specializationFreeEquiv ev₀ 2) (specializeEnd (R := ZMod 9) P₀ U)
    (Matrix.toLin' A₀) <| conj_specializeEnd_mat2 ev₀ MU A₀ (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [MU, A₀, ev₀, weightEval_X])
  have hc1 := card_conj_end (specializationFreeEquiv ev₁ 2) (specializeEnd (R := ZMod 9) P₁ U)
    (Matrix.toLin' A₁) <| conj_specializeEnd_mat2 ev₁ MU A₁ (by
      have h43' : (4 : ZMod 9) - 1 = 3 := by decide
      have h13 : (1 : ZMod 9) + 3 = 4 := by decide
      ext i j; fin_cases i <;> fin_cases j <;> simp [MU, A₁, ev₁, weightEval_X, h43', h13])
  have hB0 := card_conj_end (specializationFreeEquiv pv₀ 2) (specializeEnd (R := ZMod 5) Q₀ V)
    (Matrix.toLin' B₀) <| conj_specializeEnd_mat2 pv₀ MV B₀ (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [MV, B₀, pv₀, Q])
  have hB1 := card_conj_end (specializationFreeEquiv pv₁ 2) (specializeEnd (R := ZMod 5) Q₁ V)
    (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) <| conj_specializeEnd_mat2 pv₁ MV 1 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [MV, pv₁, Q])
  have hcard : ∀ (n : ℕ) [NeZero n] (b : ZMod n) (c : ℕ),
      Fintype.card { t : ZMod n // b * t = 0 } = c → ∀ {a : ZMod n}, IsUnit a →
      Nat.card (LinearMap.ker (Matrix.toLin' !![a, 0; 0, b])) = c ∧
      Nat.card (LinearMap.range (Matrix.toLin' !![a, 0; 0, b])) * c = n ^ 2 :=
    fun n _ b c hc {_} ha ↦ by
      have h := card_diag_unit_twoByTwo (R := ZMod n) (b := b) ha
      rwa [show Nat.card { t : ZMod n // b * t = 0 } = c from Nat.card_eq_fintype_card.trans hc,
        Nat.card_zmod] at h
  have h09 := hcard 9 0 9 (by decide) isUnit_one; have h05 := hcard 5 0 5 (by decide) isUnit_one
  have h43 := hcard 9 3 3 (by decide) ⟨⟨4, 7, by decide, by decide⟩, rfl⟩
  have hA0r := Nat.eq_of_mul_eq_mul_right (k := 9) (by decide : 0 < 9) h09.2
  have hA1r := Nat.eq_of_mul_eq_mul_right (k := 27) (by decide : 0 < 3) h43.2
  have hB0r := Nat.eq_of_mul_eq_mul_right (k := 5) (by decide : 0 < 5) h05.2
  exact ⟨⟨hc0.1.trans hA0r, hc1.1.trans hA1r, hc0.2.1.trans h09.1, hc1.2.1.trans h43.1,
      by rw [hc0.2.2, ordinarySubmodule_mat2_of_pow (E := A₀) (m := 1) Nat.one_pos
           (by decide) (by decide)]; exact hA0r,
      by rw [hc1.2.2, ordinarySubmodule_mat2_of_pow (E := A₀) (m := 3) (by decide)
           (by decide) (by decide)]; exact hA0r⟩,
    ⟨by rw [hB0.2.2, ordinarySubmodule_mat2_of_pow (E := B₀) (m := 1) Nat.one_pos
          (by decide) (by decide)]; exact hB0r,
     by rw [hB1.2.2, ordinarySubmodule_mat2_of_pow (E := 1) (m := 1) Nat.one_pos (by decide)
          (by decide), Matrix.toLin'_one, LinearMap.range_id,
          Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
        norm_num⟩⟩
end ConcreteRealizations
end PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily
