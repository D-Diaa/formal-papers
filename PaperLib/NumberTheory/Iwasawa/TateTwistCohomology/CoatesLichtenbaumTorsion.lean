/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.Nakayama
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Algebra.Polynomial.Degree.Support
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Cyclotomic Twist Automorphisms and Twisted Iwasawa $\Lambda$-Modules

Over an $\mathfrak{m}$-adically complete local commutative ring $(\mathcal{O}, \mathfrak{m})$ with
formal power-series Iwasawa algebra $\Lambda = \mathcal{O}\llbracket X \rrbracket$, twisting a
continuous $\Gamma$-representation by a principal unit $u \in 1 + \mathfrak{m}$ acts on $\Lambda$
via the formal coordinate substitution $X \mapsto u(1 + X) - 1 = (u - 1) + u X$
(Coates–Lichtenbaum, *Ann. of Math.* (2) **98** (1973), §2; Soulé, *Invent. Math.* **55** (1979),
§III; Washington, *Introduction to Cyclotomic Fields*, Ch. 13). All results are proved from
standard Lean axioms with zero custom axioms or megatheorems.

## Main declarations

* `Iwasawa.CoatesLichtenbaumTorsion.principalUnits`, `padicOneAddP`, `adicEval`,
  `evalAtMaximalIdeal`, `twistSeries`, `twistAlgHom`: principal units $1 + \mathfrak{m}$,
  canonical $p$-adic principal unit $1 + p$, adic power-series evaluation, and cyclotomic twists.
* `Iwasawa.CoatesLichtenbaumTorsion.twistAlgEquiv`, `twistRingEquiv`, `twistRingEquiv_symm`,
  `twistRingEquiv_zpow_trans_zpow`, `twistRingEquiv_zpow_comp_zpow`, `twistSeries_zpow_dvd_iff`:
  cyclotomic twist ring automorphisms, integer-power laws, and root-divisibility equivalence.
* `Iwasawa.CoatesLichtenbaumTorsion.TwistedModule`, `toTwisted`, `ofTwistedSemilinearEquiv`,
  `twistedZPowZPowEquiv`, `moduleFinite_twistedModule_iff`, `isTorsion_twistedModule_iff`,
  `isPseudoNull_twistedModule_iff`: twisted $\Lambda$-modules $M\langle u \rangle$, group laws,
  and preservation of finite generation, torsion, and pseudo-nullity.
* `Iwasawa.CoatesLichtenbaumTorsion.twistedTorsionByXEquiv`, `twistedQuotSMulTopXEquiv`,
  `charIdeal_twistedModule_eq_span`, `twistPoly`, `charPoly_twistedModule`,
  `padicInt_twistedModule_quotient_X_invariants`: twisted coinvariant identifications,
  characteristic-ideal and Weierstrass transport, and $\mathbb{Z}_p\llbracket X \rrbracket$ witness.
-/

public section

open IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.Iwasawa.CoatesLichtenbaumTorsion

/-! ### 1. Principal Units, Adic Evaluation, and Cyclotomic Twist Ring Automorphisms -/

section CyclotomicTwistAutomorphism

/-- The *principal unit group* $U^{(1)}(\mathcal{O}) = 1 + \mathfrak{m} \le \mathcal{O}^\times$ of a
local commutative ring $\mathcal{O}$, defined as the kernel of reduction on units. -/
@[expose] noncomputable def principalUnits (O : Type*) [CommRing O] [IsLocalRing O] : Subgroup Oˣ :=
  (Units.map (IsLocalRing.residue O).toMonoidHom).ker

theorem principalUnits_def (O : Type*) [CommRing O] [IsLocalRing O] :
    principalUnits O = (Units.map (IsLocalRing.residue O).toMonoidHom).ker := (rfl)

@[simp, grind =]
theorem mem_principalUnits_iff {O : Type*} [CommRing O] [IsLocalRing O] {u : Oˣ} :
    u ∈ principalUnits O ↔ (u : O) - 1 ∈ maximalIdeal O := by
  rw [principalUnits_def, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_one,
    ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

theorem coe_sub_one_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (u : principalUnits O) : ((u : Oˣ) : O) - 1 ∈ maximalIdeal O :=
  mem_principalUnits_iff.mp u.2

@[simp]
theorem residue_coe_principalUnits {O : Type*} [CommRing O] [IsLocalRing O]
    (u : principalUnits O) : IsLocalRing.residue O ((u : Oˣ) : O) = 1 := by
  have h := (IsLocalRing.residue_eq_zero_iff _).mpr (coe_sub_one_mem_maximalIdeal u)
  rwa [map_sub, map_one, sub_eq_zero] at h

theorem principalUnits_padicInt_eq (p : ℕ) [Fact p.Prime] :
    principalUnits ℤ_[p] = TauCeti.unitsPrincipal p 1 :=
  (TauCeti.unitsPrincipal_one_eq_ker_unitsMap_residue p).symm

/-- The canonical principal unit $u_p = 1 + p \in U^{(1)}(\mathbb{Z}_p) = 1 + p\mathbb{Z}_p$. -/
@[expose] noncomputable def padicOneAddP (p : ℕ) [Fact p.Prime] : principalUnits ℤ_[p] :=
  ⟨(show IsUnit (1 + (p : ℤ_[p])) by
      rw [show (1 + (p : ℤ_[p])) = 1 - -(p : ℤ_[p]) by ring]
      refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        ((IsLocalRing.mem_maximalIdeal _).mp ((maximalIdeal ℤ_[p]).neg_mem ?_))
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _).unit,
    by
      rw [mem_principalUnits_iff, IsUnit.unit_spec, add_sub_cancel_left,
        PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _⟩

@[simp]
theorem coe_padicOneAddP (p : ℕ) [Fact p.Prime] :
    (((padicOneAddP p : ℤ_[p]ˣ) : ℤ_[p])) = 1 + (p : ℤ_[p]) := by
  simp [padicOneAddP]

theorem padicOneAddP_ne_one (p : ℕ) [Fact p.Prime] : padicOneAddP p ≠ 1 := fun h ↦ by
  have hc : (((padicOneAddP p : ℤ_[p]ˣ) : ℤ_[p])) = 1 :=
    congrArg (fun x : principalUnits ℤ_[p] ↦ ((x : ℤ_[p]ˣ) : ℤ_[p])) h
  rw [coe_padicOneAddP, add_eq_left] at hc
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hc

private theorem aeval_mem_pow_of_coeff_eq_zero {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {J : Ideal A} {a : A} (ha : a ∈ J) {P : O[X]} {n : ℕ} (hP : ∀ k < n, P.coeff k = 0) :
    Polynomial.aeval a P ∈ J ^ n := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Ideal.sum_mem (J ^ n) fun k _ ↦ ?_
  rcases lt_or_ge k n with hkn | hnk
  · rw [hP k hkn, zero_smul]
    exact (J ^ n).zero_mem
  · rw [Algebra.smul_def, ← Nat.sub_add_cancel hnk, pow_add,
      show algebraMap O A (P.coeff (k - n + n)) * (a ^ (k - n) * a ^ n) =
        (algebraMap O A (P.coeff (k - n + n)) * a ^ (k - n)) * a ^ n by ring]
    exact Ideal.mul_mem_left (J ^ n) _ (Ideal.pow_mem_pow ha n)

/-- Truncated polynomial evaluations of $f \in \mathcal{O}\llbracket X \rrbracket$ at $a \in J$
form a $J$-adically Cauchy sequence. -/
theorem adicEval_cauchy {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {J : Ideal A} {a : A} (ha : a ∈ J) (f : O⟦X⟧) {m n : ℕ} (hmn : m ≤ n) :
    Polynomial.aeval a (PowerSeries.trunc m f) ≡
      Polynomial.aeval a (PowerSeries.trunc n f) [SMOD (J ^ m • ⊤ : Submodule A A)] := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
  refine aeval_mem_pow_of_coeff_eq_zero ha fun k hk ↦ ?_
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk,
    ite_eq_left (hk.trans_le hmn), sub_self]

private theorem eq_of_forall_aeval_trunc_sub_mem {O A : Type*} [CommRing O] [CommRing A]
    [Algebra O A] (J : Ideal A) [IsHausdorff J A] (a : A) (f : O⟦X⟧) {x y : A}
    (hx : ∀ n, Polynomial.aeval a (PowerSeries.trunc n f) - x ∈ J ^ n)
    (hy : ∀ n, Polynomial.aeval a (PowerSeries.trunc n f) - y ∈ J ^ n) : x = y := by
  rw [IsHausdorff.eq_iff_smodEq (I := J)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hsub := (J ^ n).sub_mem (hy n) (hx n)
  rwa [sub_sub_sub_cancel_left] at hsub

/-- Underlying $J$-adic limit evaluation function on $\mathcal{O}\llbracket X \rrbracket$. -/
@[expose]
noncomputable def adicEvalFun {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
    [IsAdicComplete J A] {a : A} (ha : a ∈ J) (f : O⟦X⟧) : A :=
  Classical.choose (IsPrecomplete.prec (I := J) inferInstance
    (f := fun n ↦ Polynomial.aeval a (PowerSeries.trunc n f)) (adicEval_cauchy ha f))

private theorem aeval_trunc_sub_adicEvalFun_mem {O A : Type*} [CommRing O] [CommRing A]
    [Algebra O A] {J : Ideal A} [IsAdicComplete J A] {a : A} (ha : a ∈ J) (f : O⟦X⟧) (n : ℕ) :
    Polynomial.aeval a (PowerSeries.trunc n f) - adicEvalFun ha f ∈ J ^ n := by
  unfold adicEvalFun
  have hc := Classical.choose_spec (IsPrecomplete.prec (I := J) inferInstance
    (f := fun k ↦ Polynomial.aeval a (PowerSeries.trunc k f)) (adicEval_cauchy ha f)) n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hc

/-- **Adic evaluation of formal power series.** For an $\mathcal{O}$-algebra $A$ that is
$J$-adically complete with respect to $J \trianglelefteq A$ and $a \in J$, the unique
$\mathcal{O}$-algebra homomorphism $\mathcal{O}\llbracket X \rrbracket \to A$ sending $f$ to the
$J$-adic limit of `Polynomial.aeval a (trunc n f)`. -/
@[expose]
noncomputable def adicEval {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
    [IsAdicComplete J A] {a : A} (ha : a ∈ J) : O⟦X⟧ →ₐ[O] A where
  toFun := adicEvalFun ha
  map_one' := by
    refine eq_of_forall_aeval_trunc_sub_mem J a 1 (aeval_trunc_sub_adicEvalFun_mem ha 1) fun n ↦ ?_
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · rw [PowerSeries.trunc_one, map_one, sub_self]
      exact (J ^ (n + 1)).zero_mem
  map_mul' f g := by
    refine eq_of_forall_aeval_trunc_sub_mem J a (f * g)
      (aeval_trunc_sub_adicEvalFun_mem ha (f * g)) fun n ↦ ?_
    have hf := aeval_trunc_sub_adicEvalFun_mem ha f n
    have hg := aeval_trunc_sub_adicEvalFun_mem ha g n
    have hdiff : Polynomial.aeval a (PowerSeries.trunc n (f * g)) -
        Polynomial.aeval a (PowerSeries.trunc n f) *
          Polynomial.aeval a (PowerSeries.trunc n g) ∈ J ^ n := by
      rw [← map_mul, ← map_sub]
      refine aeval_mem_pow_of_coeff_eq_zero ha fun k hk ↦ ?_
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, PowerSeries.coeff_mul,
        Polynomial.coeff_mul]
      have hsum : ∑ p ∈ Finset.antidiagonal k, coeff p.1 f * coeff p.2 g =
          ∑ p ∈ Finset.antidiagonal k,
            (PowerSeries.trunc n f).coeff p.1 * (PowerSeries.trunc n g).coeff p.2 :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hp_eq := Finset.mem_antidiagonal.mp hp
          rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega),
            ite_eq_left (by omega)]
      rw [hsum, sub_self]
    have hprod : Polynomial.aeval a (PowerSeries.trunc n f) *
          Polynomial.aeval a (PowerSeries.trunc n g) -
          adicEvalFun ha f * adicEvalFun ha g ∈ J ^ n := by
      rw [show Polynomial.aeval a (PowerSeries.trunc n f) *
            Polynomial.aeval a (PowerSeries.trunc n g) -
            adicEvalFun ha f * adicEvalFun ha g =
          (Polynomial.aeval a (PowerSeries.trunc n f) - adicEvalFun ha f) *
            Polynomial.aeval a (PowerSeries.trunc n g) +
          adicEvalFun ha f * (Polynomial.aeval a (PowerSeries.trunc n g) -
            adicEvalFun ha g) by ring]
      exact (J ^ n).add_mem ((J ^ n).mul_mem_right _ hf) ((J ^ n).mul_mem_left _ hg)
    have htot := (J ^ n).add_mem hdiff hprod
    rwa [sub_add_sub_cancel] at htot
  map_zero' := by
    refine eq_of_forall_aeval_trunc_sub_mem J a 0 (aeval_trunc_sub_adicEvalFun_mem ha 0) fun n ↦ ?_
    rw [map_zero, map_zero, sub_self]
    exact (J ^ n).zero_mem
  map_add' f g := by
    refine eq_of_forall_aeval_trunc_sub_mem J a (f + g)
      (aeval_trunc_sub_adicEvalFun_mem ha (f + g)) fun n ↦ ?_
    rw [map_add, map_add, add_sub_add_comm]
    exact (J ^ n).add_mem (aeval_trunc_sub_adicEvalFun_mem ha f n)
      (aeval_trunc_sub_adicEvalFun_mem ha g n)
  commutes' r := by
    refine eq_of_forall_aeval_trunc_sub_mem J a (algebraMap O O⟦X⟧ r)
      (aeval_trunc_sub_adicEvalFun_mem ha (algebraMap O O⟦X⟧ r)) fun n ↦ ?_
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · rw [PowerSeries.algebraMap_eq, PowerSeries.trunc_C, Polynomial.aeval_C, sub_self]
      exact (J ^ (n + 1)).zero_mem

theorem adicEval_congr {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
    [IsAdicComplete J A] {a₁ a₂ : A} (h : a₁ = a₂) (ha₁ : a₁ ∈ J) (ha₂ : a₂ ∈ J) (f : O⟦X⟧) :
    adicEval ha₁ f = adicEval ha₂ f := h ▸ rfl

theorem aeval_trunc_sub_adicEval_mem {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {J : Ideal A} [IsAdicComplete J A] {a : A} (ha : a ∈ J) (f : O⟦X⟧) (n : ℕ) :
    Polynomial.aeval a (PowerSeries.trunc n f) - adicEval ha f ∈ J ^ n := by
  exact aeval_trunc_sub_adicEvalFun_mem ha f n

theorem eq_adicEval_of_forall_sub_mem {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {J : Ideal A} [IsAdicComplete J A] {a : A} (ha : a ∈ J) {f : O⟦X⟧} {L : A}
    (hL : ∀ n, Polynomial.aeval a (PowerSeries.trunc n f) - L ∈ J ^ n) : L = adicEval ha f := by
  exact eq_of_forall_aeval_trunc_sub_mem J a f hL (aeval_trunc_sub_adicEval_mem ha f)

@[simp]
theorem adicEval_coe {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
    [IsAdicComplete J A] {a : A} (ha : a ∈ J) (P : O[X]) :
    adicEval ha (P : O⟦X⟧) = Polynomial.aeval a P := by
  symm
  refine eq_adicEval_of_forall_sub_mem ha fun n ↦ ?_
  rw [← map_sub]
  refine aeval_mem_pow_of_coeff_eq_zero ha fun k hk ↦ ?_
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, Polynomial.coeff_coe, sub_self]

@[simp]
theorem adicEval_X {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
    [IsAdicComplete J A] {a : A} (ha : a ∈ J) : adicEval ha (X : O⟦X⟧) = a := by
  rw [← Polynomial.coe_X, adicEval_coe, Polynomial.aeval_X]

@[simp]
theorem adicEval_C {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
    [IsAdicComplete J A] {a : A} (ha : a ∈ J) (r : O) :
    adicEval ha (PowerSeries.C r : O⟦X⟧) = algebraMap O A r := by
  rw [← Polynomial.coe_C, adicEval_coe, Polynomial.aeval_C]

theorem adicEval_mem_of_mem_maximalIdeal {O A : Type*} [CommRing O] [IsLocalRing O] [CommRing A]
    [Algebra O A] {J : Ideal A} [IsAdicComplete J A]
    (hJ : ∀ r ∈ maximalIdeal O, algebraMap O A r ∈ J) {a : A} (ha : a ∈ J) {f : O⟦X⟧}
    (hf : f ∈ maximalIdeal O⟦X⟧) : adicEval ha f ∈ J := by
  have hc0 : f.constantCoeff ∈ maximalIdeal O := by
    rwa [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap] at hf
  have h1 := aeval_trunc_sub_adicEval_mem ha f 1
  rw [pow_one, PowerSeries.trunc_succ, PowerSeries.trunc_zero', zero_add,
    Polynomial.aeval_monomial, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff] at h1
  have hsub := J.sub_mem (hJ _ hc0) h1
  rwa [sub_sub_cancel] at hsub

/-- **Naturality of adic evaluation** along any $\mathcal{O}$-algebra map carrying $J$ into $K$. -/
theorem comp_adicEval {O A B : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommRing B]
    [Algebra O B] {J : Ideal A} [IsAdicComplete J A] {K : Ideal B} [IsAdicComplete K B]
    {a : A} (ha : a ∈ J) (φ : A →ₐ[O] B) (hJK : ∀ x ∈ J, φ x ∈ K) :
    φ.comp (adicEval ha) = adicEval (hJK a ha) := by
  have hpow : ∀ n, ∀ x ∈ J ^ n, φ x ∈ K ^ n := fun n x hx ↦ by
    have hmem : φ x ∈ (J ^ n).map (φ : A →+* B) := Ideal.mem_map_of_mem (φ : A →+* B) hx
    rw [Ideal.map_pow] at hmem
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hJK) n hmem
  refine AlgHom.ext fun f ↦ eq_adicEval_of_forall_sub_mem (hJK a ha) fun n ↦ ?_
  rw [AlgHom.comp_apply, Polynomial.aeval_algHom_apply φ a (PowerSeries.trunc n f), ← map_sub]
  exact hpow n _ (aeval_trunc_sub_adicEval_mem ha f n)

/-- **Point evaluation on $\mathcal{O}\llbracket X \rrbracket$ at $c \in \mathfrak{m}$.** -/
@[expose] noncomputable def evalAtMaximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) : O⟦X⟧ →ₐ[O] O :=
  adicEval (J := maximalIdeal O) hc

theorem evalAtMaximalIdeal_def {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) :
    evalAtMaximalIdeal hc = adicEval (J := maximalIdeal O) hc := (rfl)

theorem evalAtMaximalIdeal_congr {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c₁ c₂ : O} (h : c₁ = c₂) (hc₁ : c₁ ∈ maximalIdeal O)
    (hc₂ : c₂ ∈ maximalIdeal O) (F : O⟦X⟧) :
    evalAtMaximalIdeal hc₁ F = evalAtMaximalIdeal hc₂ F := h ▸ rfl

@[simp]
theorem evalAtMaximalIdeal_coe {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) (P : O[X]) :
    evalAtMaximalIdeal hc (P : O⟦X⟧) = P.eval c := by
  rw [evalAtMaximalIdeal_def, adicEval_coe, Polynomial.coe_aeval_eq_eval]

@[simp]
theorem evalAtMaximalIdeal_X {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) :
    evalAtMaximalIdeal hc (X : O⟦X⟧) = c := adicEval_X hc

@[simp]
theorem evalAtMaximalIdeal_C {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) (r : O) :
    evalAtMaximalIdeal hc (PowerSeries.C r : O⟦X⟧) = r := adicEval_C hc r

@[simp]
theorem evalAtMaximalIdeal_zero {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (f : O⟦X⟧) :
    evalAtMaximalIdeal (maximalIdeal O).zero_mem f = f.constantCoeff := by
  symm
  refine eq_adicEval_of_forall_sub_mem (maximalIdeal O).zero_mem fun n ↦ ?_
  rcases n with _ | n
  · rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · have h0 : Polynomial.aeval (0 : O) (PowerSeries.trunc (n + 1) f) = f.constantCoeff := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_eq_single 0
        (fun b _ hb ↦ by rw [zero_pow hb, smul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0),
        pow_zero, smul_eq_mul, mul_one, PowerSeries.coeff_trunc, ite_eq_left (Nat.succ_pos n),
        PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0, sub_self]
    exact (maximalIdeal O ^ (n + 1)).zero_mem

theorem evalAtMaximalIdeal_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) {f : O⟦X⟧}
    (hf : f ∈ maximalIdeal O⟦X⟧) : evalAtMaximalIdeal hc f ∈ maximalIdeal O :=
  adicEval_mem_of_mem_maximalIdeal (fun _ hr ↦ hr) hc hf

/-- The cyclotomic twist power series $\theta_s(X) = s(1 + X) - 1$ in
$\mathcal{O}\llbracket X \rrbracket$. -/
@[expose] noncomputable def twistSeries {O : Type*} [CommRing O] (s : O) : O⟦X⟧ :=
  PowerSeries.C s * (1 + PowerSeries.X) - 1

theorem twistSeries_def {O : Type*} [CommRing O] (s : O) :
    twistSeries s = PowerSeries.C s * (1 + PowerSeries.X) - 1 := (rfl)

theorem twistSeries_eq_add_mul {O : Type*} [CommRing O] (s : O) :
    twistSeries s = PowerSeries.C (s - 1) + PowerSeries.C s * PowerSeries.X := by
  rw [twistSeries_def, map_sub, map_one]
  ring

@[simp, grind =]
theorem constantCoeff_twistSeries {O : Type*} [CommRing O] (s : O) :
    (twistSeries s).constantCoeff = s - 1 := by
  simp [twistSeries_def]

@[simp]
theorem twistSeries_one {O : Type*} [CommRing O] :
    twistSeries (1 : O) = (PowerSeries.X : O⟦X⟧) := by
  rw [twistSeries_def, map_one, one_mul, add_sub_cancel_left]

theorem twistSeries_eq_C_mul_X_sub_C {O : Type*} [CommRing O] (u : Oˣ) :
    twistSeries (u : O) =
      PowerSeries.C (u : O) * (PowerSeries.X - PowerSeries.C (((u⁻¹ : Oˣ) : O) - 1)) := by
  have hmul : PowerSeries.C (u : O) * PowerSeries.C ((u⁻¹ : Oˣ) : O) = (1 : O⟦X⟧) := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc twistSeries (u : O)
      = PowerSeries.C (u : O) * PowerSeries.X + PowerSeries.C (u : O) - 1 := by
          rw [twistSeries_def]; ring
    _ = PowerSeries.C (u : O) * PowerSeries.X + PowerSeries.C (u : O) -
          PowerSeries.C (u : O) * PowerSeries.C ((u⁻¹ : Oˣ) : O) := by rw [hmul]
    _ = PowerSeries.C (u : O) * (PowerSeries.X - PowerSeries.C (((u⁻¹ : Oˣ) : O) - 1)) := by
          rw [map_sub, map_one]; ring

/-- Equality of principal ideals $(u(1 + X) - 1) = (X - (u^{-1} - 1))$ in $\Lambda$. -/
theorem span_twistSeries_eq_span_X_sub_C {O : Type*} [CommRing O] (u : Oˣ) :
    Ideal.span {twistSeries (u : O)} =
      Ideal.span {(PowerSeries.X - PowerSeries.C (((u⁻¹ : Oˣ) : O) - 1) : O⟦X⟧)} := by
  rw [twistSeries_eq_C_mul_X_sub_C,
    Ideal.span_singleton_mul_left_unit (u.isUnit.map PowerSeries.C)]

theorem twistSeries_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O] {s : O}
    (hs : s - 1 ∈ maximalIdeal O) : twistSeries s ∈ maximalIdeal O⟦X⟧ :=
  Iwasawa.mem_maximalIdeal_of_constantCoeff_mem (by rwa [constantCoeff_twistSeries])

/-- Closure of $1 + \mathfrak{m} \subseteq \mathcal{O}$ under multiplication. -/
theorem mul_sub_one_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O] {s t : O}
    (hs : s - 1 ∈ maximalIdeal O) (ht : t - 1 ∈ maximalIdeal O) : s * t - 1 ∈ maximalIdeal O := by
  rw [show s * t - 1 = (s - 1) * t + (t - 1) by ring]
  exact (maximalIdeal O).add_mem ((maximalIdeal O).mul_mem_right t hs) ht

section CompleteLocalTwist

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]

/-- The cyclotomic twist $\mathcal{O}$-algebra endomorphism $\tau_s : \Lambda \to \Lambda$ sending
$X \mapsto s(1 + X) - 1$ for $s \in 1 + \mathfrak{m}$. -/
@[expose] noncomputable def twistAlgHom {s : O} (hs : s - 1 ∈ maximalIdeal O) : O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  adicEval (J := maximalIdeal O⟦X⟧) (twistSeries_mem_maximalIdeal hs)

theorem twistAlgHom_def {s : O} (hs : s - 1 ∈ maximalIdeal O) :
    twistAlgHom hs = adicEval (J := maximalIdeal O⟦X⟧) (twistSeries_mem_maximalIdeal hs) := (rfl)

@[simp]
theorem twistAlgHom_X {s : O} (hs : s - 1 ∈ maximalIdeal O) :
    twistAlgHom hs (X : O⟦X⟧) = twistSeries s := adicEval_X (twistSeries_mem_maximalIdeal hs)

@[simp]
theorem twistAlgHom_one_add_X {s : O} (hs : s - 1 ∈ maximalIdeal O) :
    twistAlgHom hs (1 + X : O⟦X⟧) = PowerSeries.C s * (1 + X) := by
  rw [map_add, map_one, twistAlgHom_X, twistSeries_def, add_sub_cancel]

@[simp]
theorem twistAlgHom_C {s : O} (hs : s - 1 ∈ maximalIdeal O) (r : O) :
    twistAlgHom hs (PowerSeries.C r : O⟦X⟧) = PowerSeries.C r :=
  adicEval_C (twistSeries_mem_maximalIdeal hs) r

@[simp]
theorem twistAlgHom_coe {s : O} (hs : s - 1 ∈ maximalIdeal O) (P : O[X]) :
    twistAlgHom hs (P : O⟦X⟧) = Polynomial.aeval (twistSeries s) P :=
  adicEval_coe (twistSeries_mem_maximalIdeal hs) P

theorem twistAlgHom_mem_maximalIdeal {s : O} (hs : s - 1 ∈ maximalIdeal O) {f : O⟦X⟧}
    (hf : f ∈ maximalIdeal O⟦X⟧) : twistAlgHom hs f ∈ maximalIdeal O⟦X⟧ :=
  adicEval_mem_of_mem_maximalIdeal
    (fun _ hr ↦ Iwasawa.mem_maximalIdeal_of_constantCoeff_mem (by simpa using hr))
    (twistSeries_mem_maximalIdeal hs) hf

@[simp]
theorem twistAlgHom_one :
    twistAlgHom (show (1 : O) - 1 ∈ maximalIdeal O by rw [sub_self]; exact zero_mem _) =
      AlgHom.id O O⟦X⟧ := by
  symm
  refine AlgHom.ext fun f ↦ eq_adicEval_of_forall_sub_mem _ fun n ↦ ?_
  rw [AlgHom.id_apply, twistSeries_one]
  have hcoe : Polynomial.aeval (PowerSeries.X : O⟦X⟧) (PowerSeries.trunc n f) =
      ((PowerSeries.trunc n f : O[X]) : O⟦X⟧) := by
    simpa using (PowerSeries.algHom_coe_eq_aeval (AlgHom.id O O⟦X⟧) (PowerSeries.trunc n f)).symm
  rw [hcoe, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
    PowerSeries.mem_comap_constantCoeff_pow_iff]
  intro k
  rcases lt_or_ge k n with hkn | hnk
  · rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hkn, sub_self]
    exact zero_mem _
  · rw [Nat.sub_eq_zero_of_le hnk, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

theorem twistAlgHom_comp {s t : O} (hs : s - 1 ∈ maximalIdeal O) (ht : t - 1 ∈ maximalIdeal O) :
    (twistAlgHom hs).comp (twistAlgHom ht) =
      twistAlgHom (mul_sub_one_mem_maximalIdeal hs ht) := by
  have hcomp := comp_adicEval (J := maximalIdeal O⟦X⟧) (K := maximalIdeal O⟦X⟧)
    (twistSeries_mem_maximalIdeal ht) (twistAlgHom hs)
    (fun _ hx ↦ twistAlgHom_mem_maximalIdeal hs hx)
  have hval : twistAlgHom hs (twistSeries t) = twistSeries (s * t) := by
    rw [twistSeries_def, map_sub, map_mul, twistAlgHom_C, twistAlgHom_one_add_X, map_one,
      twistSeries_def, map_mul]
    ring
  refine AlgHom.ext fun f ↦ (AlgHom.congr_fun hcomp f).trans ?_
  exact adicEval_congr hval _ (twistSeries_mem_maximalIdeal (mul_sub_one_mem_maximalIdeal hs ht)) f

theorem evalAtMaximalIdeal_twistAlgHom {s c : O} (hs : s - 1 ∈ maximalIdeal O)
    (hc : c ∈ maximalIdeal O) (F : O⟦X⟧) :
    evalAtMaximalIdeal hc (twistAlgHom hs F) =
      evalAtMaximalIdeal (show s * (1 + c) - 1 ∈ maximalIdeal O by
        rw [show s * (1 + c) - 1 = (s - 1) + s * c by ring]
        exact (maximalIdeal O).add_mem hs ((maximalIdeal O).mul_mem_left s hc)) F := by
  have hcomp := comp_adicEval (J := maximalIdeal O⟦X⟧) (K := maximalIdeal O)
    (twistSeries_mem_maximalIdeal hs) (evalAtMaximalIdeal hc)
    (fun _ hx ↦ evalAtMaximalIdeal_mem_maximalIdeal hc hx)
  have hval : evalAtMaximalIdeal hc (twistSeries s) = s * (1 + c) - 1 := by
    rw [twistSeries_def, map_sub, map_mul, evalAtMaximalIdeal_C, map_add, map_one,
      evalAtMaximalIdeal_X]
  have hf := AlgHom.congr_fun hcomp F
  rw [AlgHom.comp_apply, ← evalAtMaximalIdeal_def] at hf
  exact hf.trans (evalAtMaximalIdeal_congr hval _ _ F)

theorem constantCoeff_twistAlgHom {s : O} (hs : s - 1 ∈ maximalIdeal O) (F : O⟦X⟧) :
    (twistAlgHom hs F).constantCoeff = evalAtMaximalIdeal hs F := by
  rw [← evalAtMaximalIdeal_zero (O := O),
    evalAtMaximalIdeal_twistAlgHom hs (maximalIdeal O).zero_mem F]
  exact evalAtMaximalIdeal_congr (by ring) _ hs F

/-- **Cyclotomic twist $\mathcal{O}$-algebra equivalence** for $u \in 1 + \mathfrak{m}$, sending
$X \mapsto u(1 + X) - 1$. -/
@[expose] noncomputable def twistAlgEquiv {u : Oˣ} (hu : u ∈ principalUnits O) : O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  AlgEquiv.ofAlgHom
    (twistAlgHom (mem_principalUnits_iff.mp hu))
    (twistAlgHom (mem_principalUnits_iff.mp ((principalUnits O).inv_mem hu)))
    (by
      rw [twistAlgHom_comp]
      convert twistAlgHom_one (O := O)
      exact Units.mul_inv u)
    (by
      rw [twistAlgHom_comp]
      convert twistAlgHom_one (O := O)
      exact Units.inv_mul u)

/-- **Cyclotomic twist ring automorphism**
`twistRingEquiv hu : O⟦X⟧ ≃+* O⟦X⟧` sending $X \mapsto u(1 + X) - 1 = (u - 1) + u X$, with
inverse `twistRingEquiv` at $u^{-1}$. -/
@[expose] noncomputable def twistRingEquiv {u : Oˣ} (hu : u ∈ principalUnits O) : O⟦X⟧ ≃+* O⟦X⟧ :=
  (twistAlgEquiv hu).toRingEquiv

theorem twistRingEquiv_def {u : Oˣ} (hu : u ∈ principalUnits O) :
    twistRingEquiv hu = (twistAlgEquiv hu).toRingEquiv := (rfl)

theorem twistRingEquiv_apply {u : Oˣ} (hu : u ∈ principalUnits O) (f : O⟦X⟧) :
    twistRingEquiv hu f = twistAlgHom (mem_principalUnits_iff.mp hu) f := (rfl)

@[simp]
theorem twistRingEquiv_X {u : Oˣ} (hu : u ∈ principalUnits O) :
    twistRingEquiv hu (X : O⟦X⟧) = twistSeries (u : O) :=
  twistAlgHom_X (mem_principalUnits_iff.mp hu)

theorem twistRingEquiv_X_eq_add_mul {u : Oˣ} (hu : u ∈ principalUnits O) :
    twistRingEquiv hu (X : O⟦X⟧) =
      PowerSeries.C ((u : O) - 1) + PowerSeries.C (u : O) * PowerSeries.X := by
  rw [twistRingEquiv_X, twistSeries_eq_add_mul]

@[simp]
theorem twistRingEquiv_one_add_X {u : Oˣ} (hu : u ∈ principalUnits O) :
    twistRingEquiv hu (1 + PowerSeries.X : O⟦X⟧) = PowerSeries.C (u : O) * (1 + PowerSeries.X) :=
  twistAlgHom_one_add_X (mem_principalUnits_iff.mp hu)

@[simp]
theorem twistRingEquiv_C {u : Oˣ} (hu : u ∈ principalUnits O) (r : O) :
    twistRingEquiv hu (PowerSeries.C r : O⟦X⟧) = PowerSeries.C r :=
  twistAlgHom_C (mem_principalUnits_iff.mp hu) r

@[simp]
theorem twistRingEquiv_one :
    twistRingEquiv (principalUnits O).one_mem = RingEquiv.refl O⟦X⟧ :=
  RingEquiv.ext fun f ↦ by
    rw [twistRingEquiv_apply, RingEquiv.refl_apply]
    have h1 : twistAlgHom (mem_principalUnits_iff.mp (principalUnits O).one_mem) =
        AlgHom.id O O⟦X⟧ := by convert twistAlgHom_one (O := O)
    rw [h1, AlgHom.id_apply]

@[simp]
theorem twistRingEquiv_symm {u : Oˣ} (hu : u ∈ principalUnits O) :
    (twistRingEquiv hu).symm = twistRingEquiv ((principalUnits O).inv_mem hu) :=
  RingEquiv.ext fun _ ↦ rfl

theorem twistRingEquiv_congr {u v : Oˣ} (huv : u = v) (hu : u ∈ principalUnits O)
    (hv : v ∈ principalUnits O) (f : O⟦X⟧) : twistRingEquiv hu f = twistRingEquiv hv f :=
  huv ▸ rfl

theorem twistRingEquiv_trans {u v : Oˣ} (hu : u ∈ principalUnits O) (hv : v ∈ principalUnits O) :
    (twistRingEquiv hu).trans (twistRingEquiv hv) =
      twistRingEquiv ((principalUnits O).mul_mem hu hv) :=
  RingEquiv.ext fun f ↦ by
    rw [RingEquiv.trans_apply, twistRingEquiv_apply, twistRingEquiv_apply, twistRingEquiv_apply]
    have hc := AlgHom.congr_fun
      (twistAlgHom_comp (mem_principalUnits_iff.mp hv) (mem_principalUnits_iff.mp hu)) f
    rw [AlgHom.comp_apply] at hc
    refine hc.trans ?_
    exact adicEval_congr (by rw [Units.val_mul, mul_comm]) _ _ f

/-- **Integer-power composition law (`RingEquiv.trans` form).** -/
theorem twistRingEquiv_zpow_trans_zpow {u : Oˣ} (hu : u ∈ principalUnits O) (k l : ℤ) :
    (twistRingEquiv ((principalUnits O).zpow_mem hu k)).trans
        (twistRingEquiv ((principalUnits O).zpow_mem hu l)) =
      twistRingEquiv ((principalUnits O).zpow_mem hu (k + l)) := by
  rw [twistRingEquiv_trans]
  exact RingEquiv.ext fun f ↦ twistRingEquiv_congr (zpow_add u k l).symm
    ((principalUnits O).mul_mem ((principalUnits O).zpow_mem hu k)
      ((principalUnits O).zpow_mem hu l))
    ((principalUnits O).zpow_mem hu (k + l)) f

/-- **Integer-power composition law (`∘` function composition form).** -/
theorem twistRingEquiv_zpow_comp_zpow {u : Oˣ} (hu : u ∈ principalUnits O) (k l : ℤ) :
    (⇑(twistRingEquiv ((principalUnits O).zpow_mem hu k)) ∘
      ⇑(twistRingEquiv ((principalUnits O).zpow_mem hu l))) =
      ⇑(twistRingEquiv ((principalUnits O).zpow_mem hu (k + l))) := by
  funext f
  change ((twistRingEquiv ((principalUnits O).zpow_mem hu l)).trans
    (twistRingEquiv ((principalUnits O).zpow_mem hu k))) f = _
  rw [twistRingEquiv_zpow_trans_zpow hu l k]
  exact twistRingEquiv_congr (by rw [add_comm l k])
    ((principalUnits O).zpow_mem hu (l + k)) ((principalUnits O).zpow_mem hu (k + l)) f

@[simp]
theorem twistRingEquiv_zpow_apply_zpow {u : Oˣ} (hu : u ∈ principalUnits O) (k l : ℤ) (f : O⟦X⟧) :
    twistRingEquiv ((principalUnits O).zpow_mem hu k)
        (twistRingEquiv ((principalUnits O).zpow_mem hu l) f) =
      twistRingEquiv ((principalUnits O).zpow_mem hu (k + l)) f :=
  congrFun (twistRingEquiv_zpow_comp_zpow hu k l) f

theorem evalAtMaximalIdeal_twistRingEquiv {u : Oˣ} (hu : u ∈ principalUnits O) {c : O}
    (hc : c ∈ maximalIdeal O) (F : O⟦X⟧) :
    evalAtMaximalIdeal hc (twistRingEquiv hu F) =
      evalAtMaximalIdeal (show (u : O) * (1 + c) - 1 ∈ maximalIdeal O by
        rw [show (u : O) * (1 + c) - 1 = ((u : O) - 1) + (u : O) * c by ring]
        exact (maximalIdeal O).add_mem (mem_principalUnits_iff.mp hu)
          ((maximalIdeal O).mul_mem_left _ hc)) F :=
  evalAtMaximalIdeal_twistAlgHom (mem_principalUnits_iff.mp hu) hc F

theorem constantCoeff_twistRingEquiv {u : Oˣ} (hu : u ∈ principalUnits O) (F : O⟦X⟧) :
    (twistRingEquiv hu F).constantCoeff =
      evalAtMaximalIdeal (mem_principalUnits_iff.mp hu) F :=
  constantCoeff_twistAlgHom (mem_principalUnits_iff.mp hu) F

theorem constantCoeff_twistRingEquiv_zpow_neg {u : Oˣ} (hu : u ∈ principalUnits O) (k : ℤ)
    (F : O⟦X⟧) :
    (twistRingEquiv ((principalUnits O).zpow_mem hu (-k)) F).constantCoeff =
      evalAtMaximalIdeal (mem_principalUnits_iff.mp ((principalUnits O).zpow_mem hu (-k))) F :=
  constantCoeff_twistRingEquiv ((principalUnits O).zpow_mem hu (-k)) F

@[simp]
theorem twistRingEquiv_inv_twistSeries {u : Oˣ} (hu : u ∈ principalUnits O) :
    twistRingEquiv ((principalUnits O).inv_mem hu) (twistSeries (u : O)) = (X : O⟦X⟧) := by
  rw [← twistRingEquiv_X hu, ← twistRingEquiv_symm hu, RingEquiv.symm_apply_apply]

/-- **Root-divisibility equivalence for cyclotomic twists:**
$(u^k(1 + X) - 1) \mid F \iff F(u^{-k} - 1) = 0$. -/
theorem twistSeries_zpow_dvd_iff {u : Oˣ} (hu : u ∈ principalUnits O) (k : ℤ) (F : O⟦X⟧) :
    twistSeries (((u ^ k : Oˣ) : O)) ∣ F ↔
      evalAtMaximalIdeal
        (mem_principalUnits_iff.mp ((principalUnits O).zpow_mem hu (-k))) F = 0 := by
  have huk : u ^ k ∈ principalUnits O := (principalUnits O).zpow_mem hu k
  rw [← map_dvd_iff (twistRingEquiv ((principalUnits O).inv_mem huk)),
    twistRingEquiv_inv_twistSeries huk, PowerSeries.X_dvd_iff,
    twistRingEquiv_congr (zpow_neg u k).symm ((principalUnits O).inv_mem huk)
      ((principalUnits O).zpow_mem hu (-k)) F,
    constantCoeff_twistRingEquiv_zpow_neg hu k F]

/-- Linear divisibility criterion $(X - C c) \mid F \iff F(c) = 0$ for $c \in \mathfrak{m}$. -/
theorem X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero {c : O} (hc : c ∈ maximalIdeal O) (F : O⟦X⟧) :
    (PowerSeries.X - PowerSeries.C c : O⟦X⟧) ∣ F ↔ evalAtMaximalIdeal hc F = 0 := by
  have hu1 : IsUnit (1 + c) := by
    rw [show 1 + c = 1 - (-c) by ring]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp ((maximalIdeal O).neg_mem hc))
  let v : Oˣ := hu1.unit
  have hv_mem : v ∈ principalUnits O := by
    rw [mem_principalUnits_iff, IsUnit.unit_spec, add_sub_cancel_left]
    exact hc
  have hvinv : v⁻¹ ∈ principalUnits O := (principalUnits O).inv_mem hv_mem
  have hc_eq : (((v⁻¹⁻¹ : Oˣ) : O) - 1) = c := by
    rw [inv_inv, IsUnit.unit_spec, add_sub_cancel_left]
  have hdvd : (PowerSeries.X - PowerSeries.C c : O⟦X⟧) ∣ F ↔ twistSeries ((v⁻¹ : Oˣ) : O) ∣ F := by
    rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
      span_twistSeries_eq_span_X_sub_C v⁻¹, hc_eq]
  have h1 := twistSeries_zpow_dvd_iff hvinv 1 F
  rw [zpow_one] at h1
  exact hdvd.trans (h1.trans (by
    rw [evalAtMaximalIdeal_congr (by rw [zpow_neg_one, hc_eq]) _ hc F]))

/-- Inverse-pair witness for `twistRingEquiv u.2` and `twistRingEquiv (u⁻¹).2`. -/
theorem instRingHomInvPairTwist (u : principalUnits O) :
    RingHomInvPair (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧)
      (twistRingEquiv (u⁻¹).2 : O⟦X⟧ →+* O⟦X⟧) :=
  ⟨RingHom.ext fun f ↦ by
      change twistRingEquiv (u⁻¹).2 (twistRingEquiv u.2 f) = f
      rw [← twistRingEquiv_symm u.2, RingEquiv.symm_apply_apply],
   RingHom.ext fun f ↦ by
      change twistRingEquiv u.2 (twistRingEquiv (u⁻¹).2 f) = f
      rw [← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply]⟩

/-- Symmetric inverse-pair witness for `twistRingEquiv (u⁻¹).2` and `twistRingEquiv u.2`. -/
theorem instRingHomInvPairTwistInv (u : principalUnits O) :
    RingHomInvPair (twistRingEquiv (u⁻¹).2 : O⟦X⟧ →+* O⟦X⟧)
      (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧) :=
  @RingHomInvPair.symm _ _ _ _ _ _ (instRingHomInvPairTwist u)

end CompleteLocalTwist

end CyclotomicTwistAutomorphism

/-! ### 2. Twisted $\Lambda$-Modules, Coinvariants, and Transport of Characteristic Ideals -/

section TwistedLambdaModules

/-- The cyclotomically twisted module $M\langle u \rangle$ attached to $u \in U^{(1)}(\mathcal{O})$
and an $\mathcal{O}\llbracket X \rrbracket$-module $M$. -/
@[ext]
structure TwistedModule (O : Type*) [CommRing O] [IsLocalRing O] (u : principalUnits O)
    (M : Type*) where
  /-- Extracts the underlying element of `M` from `TwistedModule O u M`. -/
  ofTwisted : M

section ModuleInstances

variable {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O)

/-- `Inhabited` structure on `TwistedModule O u M` inherited from `M`. -/
@[expose, instance_reducible]
def instInhabitedTwistedModule (M : Type*) [Inhabited M] :
    Inhabited (TwistedModule O u M) := ⟨⟨default⟩⟩

/-- `Subsingleton` witness for `TwistedModule O u M` inherited from `M`. -/
theorem instSubsingletonTwistedModule (M : Type*) [Subsingleton M] :
    Subsingleton (TwistedModule O u M) :=
  ⟨fun x y ↦ TwistedModule.ext (Subsingleton.elim x.ofTwisted y.ofTwisted)⟩

/-- `Nontrivial` witness for `TwistedModule O u M` inherited from `M`. -/
theorem instNontrivialTwistedModule (M : Type*) [Nontrivial M] :
    Nontrivial (TwistedModule O u M) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne M
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg TwistedModule.ofTwisted h)⟩⟩

/-- `AddCommMonoid` structure on `TwistedModule O u M` inherited from `M`. -/
@[expose, instance_reducible]
def instAddCommMonoidTwistedModule (M : Type*) [AddCommMonoid M] :
    AddCommMonoid (TwistedModule O u M) :=
  { zero := ⟨0⟩, add := fun x y ↦ ⟨x.ofTwisted + y.ofTwisted⟩,
    nsmul := fun n x ↦ ⟨n • x.ofTwisted⟩,
    add_assoc := fun _ _ _ ↦ TwistedModule.ext (add_assoc _ _ _),
    zero_add := fun _ ↦ TwistedModule.ext (zero_add _),
    add_zero := fun _ ↦ TwistedModule.ext (add_zero _),
    nsmul_zero := fun _ ↦ TwistedModule.ext (zero_nsmul _),
    nsmul_succ := fun _ _ ↦ TwistedModule.ext (succ_nsmul _ _),
    add_comm := fun _ _ ↦ TwistedModule.ext (add_comm _ _) }

attribute [local instance] instInhabitedTwistedModule instSubsingletonTwistedModule
  instNontrivialTwistedModule instAddCommMonoidTwistedModule

/-- `AddCommGroup` structure on `TwistedModule O u M` inherited from `M`. -/
@[expose, instance_reducible]
def instAddCommGroupTwistedModule (M : Type*) [AddCommGroup M] :
    AddCommGroup (TwistedModule O u M) :=
  { neg := fun x ↦ ⟨-x.ofTwisted⟩, sub := fun x y ↦ ⟨x.ofTwisted - y.ofTwisted⟩,
    zsmul := fun n x ↦ ⟨n • x.ofTwisted⟩,
    sub_eq_add_neg := fun _ _ ↦ TwistedModule.ext (sub_eq_add_neg _ _),
    zsmul_zero' := fun _ ↦ TwistedModule.ext (zero_zsmul _),
    zsmul_succ' := fun n x ↦ TwistedModule.ext (SubNegMonoid.zsmul_succ' n x.ofTwisted),
    zsmul_neg' := fun n x ↦ TwistedModule.ext (SubNegMonoid.zsmul_neg' n x.ofTwisted),
    neg_add_cancel := fun _ ↦ TwistedModule.ext (neg_add_cancel _) }

attribute [local instance] instAddCommGroupTwistedModule

@[simp, grind =]
theorem ofTwisted_zero (M : Type*) [AddCommMonoid M] :
    (0 : TwistedModule O u M).ofTwisted = 0 := (rfl)

/-- Untwisted base $\mathcal{O}$-module structure on `TwistedModule O u M`. -/
@[expose, instance_reducible]
def instModuleBaseTwistedModule (M : Type*) [AddCommMonoid M] [Module O M] :
    Module O (TwistedModule O u M) :=
  { smul := fun r x ↦ ⟨r • x.ofTwisted⟩,
    one_smul := fun x ↦ TwistedModule.ext (one_smul O x.ofTwisted),
    mul_smul := fun r s x ↦ TwistedModule.ext (mul_smul r s x.ofTwisted),
    smul_zero := fun r ↦ TwistedModule.ext (smul_zero r),
    smul_add := fun r x y ↦ TwistedModule.ext (smul_add r x.ofTwisted y.ofTwisted),
    add_smul := fun r s x ↦ TwistedModule.ext (add_smul r s x.ofTwisted),
    zero_smul := fun x ↦ TwistedModule.ext (zero_smul O x.ofTwisted) }

attribute [local instance] instModuleBaseTwistedModule

/-- Canonical $\mathcal{O}$-linear equivalence `M ≃ₗ[O] TwistedModule O u M`. -/
@[expose] def toTwisted {M : Type*} [AddCommMonoid M] [Module O M] : M ≃ₗ[O] TwistedModule O u M :=
  { toFun := fun m ↦ ⟨m⟩, invFun := TwistedModule.ofTwisted, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem toTwisted_def {M : Type*} [AddCommMonoid M] [Module O M] (m : M) :
    toTwisted u m = ⟨m⟩ := (rfl)

@[simp]
theorem ofTwisted_toTwisted {M : Type*} [AddCommMonoid M] [Module O M] (m : M) :
    (toTwisted u m).ofTwisted = m := (rfl)

@[simp]
theorem toTwisted_symm_apply {M : Type*} [AddCommMonoid M] [Module O M]
    (x : TwistedModule O u M) : (toTwisted u).symm x = x.ofTwisted := (rfl)

variable [IsAdicComplete (maximalIdeal O) O]

/-- Twisted scalar action of $\mathcal{O}\llbracket X \rrbracket$ on `TwistedModule O u M`. -/
@[expose, instance_reducible]
noncomputable def instSMulPowerSeriesTwistedModule (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] : SMul O⟦X⟧ (TwistedModule O u M) :=
  ⟨fun f x ↦ ⟨twistRingEquiv u.2 f • x.ofTwisted⟩⟩

attribute [local instance] instSMulPowerSeriesTwistedModule

/-- Twisted $\mathcal{O}\llbracket X \rrbracket$-module structure on `TwistedModule O u M`. -/
@[expose, instance_reducible]
noncomputable def instModulePowerSeriesTwistedModule (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] : Module O⟦X⟧ (TwistedModule O u M) where
  one_smul x := TwistedModule.ext (by
    change twistRingEquiv u.2 1 • x.ofTwisted = x.ofTwisted; rw [map_one, one_smul])
  mul_smul f g x := TwistedModule.ext (by
    change twistRingEquiv u.2 (f * g) • x.ofTwisted =
      twistRingEquiv u.2 f • (twistRingEquiv u.2 g • x.ofTwisted)
    rw [map_mul, mul_smul])
  smul_zero f := TwistedModule.ext (smul_zero (twistRingEquiv u.2 f))
  smul_add f x y := TwistedModule.ext (smul_add (twistRingEquiv u.2 f) _ _)
  add_smul f g x := TwistedModule.ext (by
    change twistRingEquiv u.2 (f + g) • x.ofTwisted =
      twistRingEquiv u.2 f • x.ofTwisted + twistRingEquiv u.2 g • x.ofTwisted
    rw [map_add, add_smul])
  zero_smul x := TwistedModule.ext (by
    change twistRingEquiv u.2 0 • x.ofTwisted = 0; rw [map_zero, zero_smul])

attribute [local instance] instModulePowerSeriesTwistedModule
  instRingHomInvPairTwist instRingHomInvPairTwistInv

@[simp, grind =]
theorem ofTwisted_smul {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (f : O⟦X⟧)
    (x : TwistedModule O u M) : (f • x).ofTwisted = twistRingEquiv u.2 f • x.ofTwisted := (rfl)

/-- Compatible scalar-tower witness between $\mathcal{O}$ and $\mathcal{O}\llbracket X \rrbracket$
on `TwistedModule O u M`. -/
theorem instIsScalarTowerTwistedModule (M : Type*) [AddCommGroup M] [Module O M]
    [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] :
    IsScalarTower O O⟦X⟧ (TwistedModule O u M) where
  smul_assoc r f x := TwistedModule.ext (by
    change twistRingEquiv u.2 (r • f) • x.ofTwisted = r • (twistRingEquiv u.2 f • x.ofTwisted)
    rw [Algebra.smul_def, map_mul, PowerSeries.algebraMap_eq, twistRingEquiv_C,
      ← PowerSeries.algebraMap_eq, ← Algebra.smul_def, smul_assoc])

attribute [local instance] instIsScalarTowerTwistedModule

/-- Unwrapping `TwistedModule O u M` as a `(twistRingEquiv u.2)`-semilinear equivalence onto `M`. -/
@[expose] noncomputable def ofTwistedSemilinearEquiv (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TwistedModule O u M ≃ₛₗ[(twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧)] M :=
  { toFun := TwistedModule.ofTwisted, invFun := fun m ↦ ⟨m⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem ofTwistedSemilinearEquiv_apply {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (x : TwistedModule O u M) : ofTwistedSemilinearEquiv u M x = x.ofTwisted := (rfl)

/-- Twisting along equal elements of `principalUnits O` yields $\Lambda$-linearly equivalent
modules. -/
@[expose] noncomputable def twistedCongrEquiv {u₁ u₂ : principalUnits O} (hu : u₁ = u₂) (M : Type*)
    [AddCommGroup M] [Module O⟦X⟧ M] : TwistedModule O u₁ M ≃ₗ[O⟦X⟧] TwistedModule O u₂ M :=
  { toFun := fun x ↦ ⟨x.ofTwisted⟩, invFun := fun y ↦ ⟨y.ofTwisted⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun f x ↦ TwistedModule.ext (by
      change twistRingEquiv u₁.2 f • x.ofTwisted = twistRingEquiv u₂.2 f • x.ofTwisted
      rw [twistRingEquiv_congr (congrArg Subtype.val hu) u₁.2 u₂.2 f]) }

/-- Twisting by $1 \in U^{(1)}(\mathcal{O})$ recovers $M$. -/
@[expose] noncomputable def twistedOneEquiv (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TwistedModule O 1 M ≃ₗ[O⟦X⟧] M :=
  { toFun := TwistedModule.ofTwisted, invFun := fun m ↦ ⟨m⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun f x ↦ by
      change twistRingEquiv (principalUnits O).one_mem f • x.ofTwisted = f • x.ofTwisted
      rw [twistRingEquiv_one, RingEquiv.refl_apply] }

/-- Iterated twisting
$(M\langle u \rangle)\langle v \rangle \simeq_\Lambda M\langle u v \rangle$. -/
@[expose] noncomputable def twistedTransEquiv (v : principalUnits O) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] :
    TwistedModule O v (TwistedModule O u M) ≃ₗ[O⟦X⟧] TwistedModule O (u * v) M :=
  { toFun := fun x ↦ ⟨x.ofTwisted.ofTwisted⟩, invFun := fun y ↦ ⟨⟨y.ofTwisted⟩⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun f x ↦ TwistedModule.ext (by
      change ((twistRingEquiv v.2).trans (twistRingEquiv u.2)) f • x.ofTwisted.ofTwisted =
        twistRingEquiv (u * v).2 f • x.ofTwisted.ofTwisted
      rw [twistRingEquiv_trans, twistRingEquiv_congr (mul_comm v.1 u.1) _ (u * v).2]) }

/-- Iterated integer-power twisting
$(M\langle u^k \rangle)\langle u^\ell \rangle \simeq_\Lambda M\langle u^{k + \ell} \rangle$. -/
@[expose]
noncomputable def twistedZPowZPowEquiv (k l : ℤ) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TwistedModule O (u ^ l) (TwistedModule O (u ^ k) M) ≃ₗ[O⟦X⟧]
      TwistedModule O (u ^ (k + l)) M :=
  (twistedTransEquiv (u ^ k) (u ^ l) M).trans (twistedCongrEquiv (zpow_add u k l).symm M)

/-- Twisting by $u$ followed by $u^{-1}$ cancels to $M$. -/
@[expose] noncomputable def twistedCancelInvEquiv (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    TwistedModule O u⁻¹ (TwistedModule O u M) ≃ₗ[O⟦X⟧] M :=
  (twistedTransEquiv u u⁻¹ M).trans ((twistedCongrEquiv (mul_inv_cancel u) M).trans
    (twistedOneEquiv M))

end ModuleInstances

attribute [local instance] instInhabitedTwistedModule instSubsingletonTwistedModule
  instNontrivialTwistedModule instAddCommMonoidTwistedModule instAddCommGroupTwistedModule
  instModuleBaseTwistedModule instSMulPowerSeriesTwistedModule instModulePowerSeriesTwistedModule
  instIsScalarTowerTwistedModule instRingHomInvPairTwist instRingHomInvPairTwistInv

section PermanenceAndCoinvariants

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (u : principalUnits O) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

theorem annihilator_twistedModule :
    Module.annihilator O⟦X⟧ (TwistedModule O u M) =
      (Module.annihilator O⟦X⟧ M).comap (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧) := by
  ext f
  simp only [Module.mem_annihilator, Ideal.mem_comap]
  exact ⟨fun h m ↦ congrArg TwistedModule.ofTwisted (h ⟨m⟩),
    fun h x ↦ TwistedModule.ext (h x.ofTwisted)⟩

/-- `Module.Finite` preservation on `TwistedModule O u M`. -/
theorem instModuleFiniteTwistedModule [hM : Module.Finite O⟦X⟧ M] :
    Module.Finite O⟦X⟧ (TwistedModule O u M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  refine ⟨⟨s.image (fun m ↦ (⟨m⟩ : TwistedModule O u M)), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : x.ofTwisted ∈ Submodule.span O⟦X⟧ (s : Set M) := hs ▸ Submodule.mem_top
  rw [Finset.coe_image]
  change (⟨x.ofTwisted⟩ : TwistedModule O u M) ∈ _
  refine Submodule.span_induction (fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩)
    (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun f m _ hm ↦ ?_) hx
  have hsmul : twistRingEquiv (u⁻¹).2 f • (⟨m⟩ : TwistedModule O u M) = ⟨f • m⟩ := by
    ext
    change twistRingEquiv u.2 (twistRingEquiv (u⁻¹).2 f) • m = f • m
    rw [← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply]
  rw [← hsmul]
  exact Submodule.smul_mem _ _ hm

attribute [local instance] instModuleFiniteTwistedModule

@[grind =]
theorem moduleFinite_twistedModule_iff :
    Module.Finite O⟦X⟧ (TwistedModule O u M) ↔ Module.Finite O⟦X⟧ M :=
  ⟨fun _ ↦
    let _ := instModuleFiniteTwistedModule u⁻¹ (M := TwistedModule O u M)
    Module.Finite.equiv (twistedCancelInvEquiv u M),
   fun _ ↦ instModuleFiniteTwistedModule u⟩

private theorem map_mem_nonZeroDivisors_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {a : R} (ha : a ∈ nonZeroDivisors R) : e a ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff] at ha ⊢
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, map_eq_zero_iff e e.injective] at hy
    rw [ha.1 x hy, map_zero]
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, map_eq_zero_iff e e.injective] at hy
    rw [ha.2 x hy, map_zero]

private theorem isTorsion_twistedModule_of_isTorsion (hM : Module.IsTorsion O⟦X⟧ M) :
    Module.IsTorsion O⟦X⟧ (TwistedModule O u M) := by
  intro x
  obtain ⟨⟨a, ha⟩, hax⟩ := @hM x.ofTwisted
  refine ⟨⟨(twistRingEquiv u.2).symm a,
    map_mem_nonZeroDivisors_ringEquiv (twistRingEquiv u.2).symm ha⟩, TwistedModule.ext ?_⟩
  change twistRingEquiv u.2 ((twistRingEquiv u.2).symm a) • x.ofTwisted = 0
  rw [RingEquiv.apply_symm_apply]
  exact hax

@[simp]
theorem isTorsion_twistedModule_iff :
    Module.IsTorsion O⟦X⟧ (TwistedModule O u M) ↔ Module.IsTorsion O⟦X⟧ M :=
  ⟨fun h ↦ (isTorsion_twistedModule_of_isTorsion u⁻¹ h).of_surjective
      (twistedCancelInvEquiv u M).surjective,
   isTorsion_twistedModule_of_isTorsion u⟩

private theorem isPseudoNull_twistedModule_of_isPseudoNull
    (hM : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (TwistedModule O u M) := by
  have _ : Module.Finite O⟦X⟧ M := hM.finite
  rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hM ⊢
  intro 𝔭 h𝔭
  rw [annihilator_twistedModule] at h𝔭
  let σe : O⟦X⟧ ≃+* O⟦X⟧ := twistRingEquiv u.2
  have hle : Module.annihilator O⟦X⟧ M ≤ 𝔭.asIdeal.comap σe.symm := fun f hf ↦ by
    have hf' : σe.symm f ∈ (Module.annihilator O⟦X⟧ M).comap (σe : O⟦X⟧ →+* O⟦X⟧) := by
      change σe (σe.symm f) ∈ Module.annihilator O⟦X⟧ M
      rwa [σe.apply_symm_apply]
    exact h𝔭 hf'
  have hht := hM ⟨𝔭.asIdeal.comap σe.symm, Ideal.IsPrime.comap _⟩ hle
  dsimp only at hht
  rwa [σe.symm.height_comap] at hht

@[simp, grind =]
theorem isPseudoNull_twistedModule_iff :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (TwistedModule O u M) ↔
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M :=
  ⟨fun h ↦ (isPseudoNull_twistedModule_of_isPseudoNull u⁻¹ h).of_surjective
      (twistedCancelInvEquiv u M).toLinearMap (twistedCancelInvEquiv u M).surjective,
   isPseudoNull_twistedModule_of_isPseudoNull u⟩

section BaseModule

variable [Module O M] [IsScalarTower O O⟦X⟧ M]

/-- **Twisted $X$-torsion $\mathcal{O}$-linear equivalence:**
$(M\langle u \rangle)[X] \simeq_{\mathcal{O}} M[u(1 + X) - 1]$. -/
@[expose] noncomputable def twistedTorsionByXEquiv :
    Submodule.torsionBy O⟦X⟧ (TwistedModule O u M) (X : O⟦X⟧) ≃ₗ[O]
      Submodule.torsionBy O⟦X⟧ M (twistSeries ((u : Oˣ) : O)) :=
  { toFun := fun x ↦ ⟨x.1.ofTwisted, by
      rw [Submodule.mem_torsionBy_iff]
      have h0 := congrArg TwistedModule.ofTwisted ((Submodule.mem_torsionBy_iff _ x.1).mp x.2)
      rwa [ofTwisted_smul, twistRingEquiv_X, ofTwisted_zero] at h0⟩
    invFun := fun y ↦ ⟨⟨y.1⟩, by
      rw [Submodule.mem_torsionBy_iff]
      ext
      rw [ofTwisted_smul, twistRingEquiv_X, ofTwisted_zero]
      exact (Submodule.mem_torsionBy_iff _ y.1).mp y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- **Twisted coinvariant $\mathcal{O}$-linear equivalence at $X = 0$:**
$M\langle u \rangle / X M\langle u \rangle \simeq_{\mathcal{O}} M / (u(1 + X) - 1) M$. -/
@[expose] noncomputable def twistedQuotSMulTopXEquiv :
    QuotSMulTop (X : O⟦X⟧) (TwistedModule O u M) ≃ₗ[O]
      QuotSMulTop (twistSeries ((u : Oˣ) : O)) M := by
  let S₁ : Submodule O⟦X⟧ (TwistedModule O u M) := (X : O⟦X⟧) • ⊤
  let S₂ : Submodule O⟦X⟧ M := twistSeries ((u : Oˣ) : O) • ⊤
  have hmap : Submodule.map (toTwisted u).symm.toLinearMap (S₁.restrictScalars O) =
      S₂.restrictScalars O := by
    ext m
    dsimp only [S₁, S₂]
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    refine ⟨fun ⟨y, ⟨z, hz⟩, hy⟩ ↦ ⟨z.ofTwisted, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨⟨m⟩, ⟨⟨z⟩, ?_⟩, rfl⟩⟩
    · have hmz := congrArg TwistedModule.ofTwisted hz
      rw [ofTwisted_smul, twistRingEquiv_X] at hmz
      exact hmz.trans hy
    · ext
      rw [ofTwisted_smul, twistRingEquiv_X]
      exact hz
  exact (Submodule.Quotient.restrictScalarsEquiv O S₁).symm.trans
    ((Submodule.Quotient.equiv (S₁.restrictScalars O) (S₂.restrictScalars O) (toTwisted u).symm
      hmap).trans (Submodule.Quotient.restrictScalarsEquiv O S₂))

end BaseModule

end PermanenceAndCoinvariants

attribute [local instance] instModuleFiniteTwistedModule

section CharIdealAndWeierstrass

section CompleteLocal

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]

/-- **Characteristic ideal of a cyclotomically twisted module:**
$\mathrm{char}_\Lambda(M\langle u \rangle) = \tau_u^{-1}(\mathrm{char}_\Lambda(M))$. -/
theorem charIdeal_twistedModule (u : principalUnits O) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ (TwistedModule O u M) =
      (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).comap (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧) :=
  LinearEquiv.charIdeal_eq_comap (A := O⟦X⟧) (B := O⟦X⟧) (ofTwistedSemilinearEquiv u M)

/-- **Principal characteristic-ideal transformation under twisting.** -/
theorem charIdeal_twistedModule_eq_span (u : principalUnits O) {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ (TwistedModule O u M) =
      Ideal.span {twistRingEquiv (u⁻¹).2 F} := by
  rw [charIdeal_twistedModule, hchar]
  ext g
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv (u⁻¹).2 q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv u.2 q, ?_⟩⟩
  · change twistRingEquiv u.2 g = F * q at hq
    have h := congrArg (twistRingEquiv u.2).symm hq
    rw [RingEquiv.symm_apply_apply, map_mul, twistRingEquiv_symm] at h
    exact h
  · have h := congrArg (twistRingEquiv u.2) hq
    rw [map_mul, ← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply] at h
    exact h

theorem charIdeal_twistedModule_zpow_eq_span (u : principalUnits O) (k : ℤ) {M : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ (TwistedModule O (u ^ k) M) =
      Ideal.span {twistRingEquiv (u ^ (-k)).2 F} := by
  rw [charIdeal_twistedModule_eq_span (u ^ k) hchar]
  congr 2
  exact twistRingEquiv_congr (zpow_neg u.1 k).symm _ _ F

end CompleteLocal

section TwistDistinguishedPoly

/-- The normalized cyclotomically twisted polynomial
$P^{(u)}(X) = u^{\deg P} P(u^{-1}(1 + X) - 1) \in \mathcal{O}[X]$. -/
@[expose]
noncomputable def twistPoly {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O)
    (P : O[X]) : O[X] :=
  Polynomial.C (((u.1 ^ P.natDegree : Oˣ) : O)) *
    P.comp (Polynomial.C ((((u⁻¹).1 : Oˣ) : O) - 1) +
      Polynomial.C (((u⁻¹).1 : Oˣ) : O) * Polynomial.X)

theorem twistPoly_def {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O) (P : O[X]) :
    twistPoly u P =
      Polynomial.C (((u.1 ^ P.natDegree : Oˣ) : O)) *
        P.comp (Polynomial.C ((((u⁻¹).1 : Oˣ) : O) - 1) +
          Polynomial.C (((u⁻¹).1 : Oˣ) : O) * Polynomial.X) := (rfl)

@[simp]
theorem twistPoly_one_right {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O) :
    twistPoly u (1 : O[X]) = 1 := by
  simp [twistPoly_def]

private theorem natDegree_linear_pow_le {R : Type*} [CommRing R] (a b : R) (d : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ d).natDegree ≤ d := by
  have h1 : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
      (Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))
  exact Polynomial.natDegree_pow_le.trans (by nlinarith)

private theorem coeff_linear_pow_self {R : Type*} [CommRing R] (a b : R) (d : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ d).coeff d = b ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    set Q := Polynomial.C a + Polynomial.C b * Polynomial.X
    have hdeg1 : Q.natDegree ≤ 1 := by simpa [Q, pow_one] using natDegree_linear_pow_le a b 1
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range d, (Q ^ d).coeff k * Q.coeff (d + 1 - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hklt : k < d := Finset.mem_range.mp hk
        have hQ0 : Q.coeff (d + 1 - k) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg1.trans_lt (by omega))
        rw [hQ0, mul_zero]
    have hd1 : (Q ^ d).coeff (d + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_linear_pow_le a b d).trans_lt (by omega))
    have hQ1 : Q.coeff 1 = b := by simp [Q, Polynomial.coeff_C]
    rw [hzero, zero_add, Nat.add_sub_self_left, ih, hQ1, hd1, zero_mul, add_zero, pow_succ]

section LocalProps

variable {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O)

theorem monic_and_natDegree_twistPoly {P : O[X]} (hP : P.Monic) :
    (twistPoly u P).Monic ∧ (twistPoly u P).natDegree = P.natDegree := by
  set a := (((u⁻¹).1 : Oˣ) : O) - 1
  set b := (((u⁻¹).1 : Oˣ) : O)
  set Q := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hcomp_eq :
      P.comp Q = ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i) * Q ^ i := by
    nth_rw 1 [P.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hgt : ∀ m > P.natDegree, (twistPoly u P).coeff m = 0 := fun m hm ↦ by
    rw [twistPoly_def, Polynomial.coeff_C_mul, hcomp_eq, ← Polynomial.lcoeff_apply, map_sum]
    have hsum0 : ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.lcoeff O m (Polynomial.C (P.coeff i) * Q ^ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_linear_pow_le a b i).trans_lt ?_),
          mul_zero]
        have : i < P.natDegree + 1 := Finset.mem_range.mp hi
        omega
    rw [hsum0, mul_zero]
  have hcd : (twistPoly u P).coeff P.natDegree = 1 := by
    rw [twistPoly_def, Polynomial.coeff_C_mul, hcomp_eq, Finset.sum_range_succ,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, hP.coeff_natDegree, one_mul,
      coeff_linear_pow_self]
    have hlow :
        (∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff i) * Q ^ i).coeff P.natDegree =
          0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_linear_pow_le a b i).trans_lt (Finset.mem_range.mp hi)),
        mul_zero]
    rw [hlow, zero_add, Units.val_pow_eq_pow_val]
    change (u.1 : O) ^ P.natDegree * ((u.1⁻¹ : Oˣ) : O) ^ P.natDegree = 1
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hdeg : (twistPoly u P).natDegree = P.natDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun m hm ↦ hgt m hm) (by rw [hcd]; exact one_ne_zero)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcd], hdeg⟩

/-- `twistPoly u` preserves distinguishedness at `maximalIdeal O`. -/
theorem isDistinguishedAt_twistPoly {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O)) :
    (twistPoly u P).IsDistinguishedAt (maximalIdeal O) := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_twistPoly u hP.monic
  refine ⟨⟨fun {k} hk ↦ ?_⟩, hmon⟩
  rw [hdeg] at hk
  rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, twistPoly_def,
    Polynomial.map_mul, Polynomial.map_C, Units.val_pow_eq_pow_val, map_pow,
    residue_coe_principalUnits, one_pow, Polynomial.C_1, one_mul,
    Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X, residue_coe_principalUnits u⁻¹,
    map_sub, map_one, residue_coe_principalUnits u⁻¹, sub_self, Polynomial.C_0, zero_add,
    Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.coeff_map,
    IsLocalRing.residue_eq_zero_iff]
  exact hP.1.mem hk

theorem coe_twistPoly_eq [IsAdicComplete (maximalIdeal O) O] (P : O[X]) :
    ((twistPoly u P : O[X]) : O⟦X⟧) =
      PowerSeries.C (((u.1 ^ P.natDegree : Oˣ) : O)) * twistRingEquiv (u⁻¹).2 (P : O⟦X⟧) := by
  rw [twistPoly_def, Polynomial.coe_mul, Polynomial.coe_C, twistRingEquiv_apply, twistAlgHom_coe]
  congr 1
  have hid : ∀ R : O[X], ((R : O[X]) : O⟦X⟧) = Polynomial.aeval (PowerSeries.X : O⟦X⟧) R := by
    intro R
    have h1 := AlgHom.congr_fun (twistAlgHom_one (O := O)).symm (R : O⟦X⟧)
    rwa [AlgHom.id_apply, twistAlgHom_coe, twistSeries_one] at h1
  rw [hid, Polynomial.aeval_comp]
  have hQ : Polynomial.aeval (PowerSeries.X : O⟦X⟧)
      (Polynomial.C ((((u⁻¹).1 : Oˣ) : O) - 1) +
        Polynomial.C (((u⁻¹).1 : Oˣ) : O) * Polynomial.X) =
      twistSeries (((u⁻¹).1 : Oˣ) : O) := by
    simp [twistSeries_eq_add_mul, Polynomial.aeval_C]
  rw [hQ]

theorem span_coe_twistPoly [IsAdicComplete (maximalIdeal O) O] (P : O[X]) :
    Ideal.span {((twistPoly u P : O[X]) : O⟦X⟧)} =
      Ideal.span {twistRingEquiv (u⁻¹).2 (P : O⟦X⟧)} := by
  rw [coe_twistPoly_eq,
    Ideal.span_singleton_mul_left_unit ((u.1 ^ P.natDegree).isUnit.map PowerSeries.C)]

private theorem twistPoly_mul_of_monic {P Q : O[X]} (hP : P.Monic) (hQ : Q.Monic) :
    twistPoly u (P * Q) = twistPoly u P * twistPoly u Q := by
  rw [twistPoly_def, twistPoly_def, twistPoly_def, hP.natDegree_mul hQ, pow_add, Units.val_mul,
    Polynomial.C_mul, Polynomial.mul_comp]
  ring

private theorem twistPoly_pow_of_monic {P : O[X]} (hP : P.Monic) (n : ℕ) :
    twistPoly u (P ^ n) = (twistPoly u P) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, twistPoly_mul_of_monic u (hP.pow n) hP, ih, pow_succ]

end LocalProps

section DVRInvariants

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

private noncomputable def torsionTwistedSemilinearEquiv (u : principalUnits O) (M : Type*)
    [AddCommGroup M] [Module O⟦X⟧ M] :
    Submodule.torsion O⟦X⟧ (TwistedModule O u M) ≃ₛₗ[(twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧)]
      Submodule.torsion O⟦X⟧ M :=
  { toFun := fun x ↦ ⟨x.1.ofTwisted, by
      obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.1).mp x.2
      exact (Submodule.mem_torsion_iff _).mpr
        ⟨⟨twistRingEquiv u.2 a, map_mem_nonZeroDivisors_ringEquiv (twistRingEquiv u.2) ha⟩,
          congrArg TwistedModule.ofTwisted hax⟩⟩
    invFun := fun y ↦ ⟨⟨y.1⟩, by
      obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff y.1).mp y.2
      refine (Submodule.mem_torsion_iff _).mpr ⟨⟨(twistRingEquiv u.2).symm a,
        map_mem_nonZeroDivisors_ringEquiv (twistRingEquiv u.2).symm ha⟩, TwistedModule.ext ?_⟩
      change twistRingEquiv u.2 ((twistRingEquiv u.2).symm a) • y.1 = 0
      rwa [RingEquiv.apply_symm_apply]⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem comap_twist_span_C (u : principalUnits O) (a : O) :
    (Ideal.span {(PowerSeries.C a : O⟦X⟧)}).comap (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧) =
      Ideal.span {PowerSeries.C a} := by
  ext f
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv (u⁻¹).2 q, ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv u.2 q, ?_⟩⟩
  · change twistRingEquiv u.2 f = PowerSeries.C a * q at hq
    have h := congrArg (twistRingEquiv u.2).symm hq
    rwa [RingEquiv.symm_apply_apply, map_mul, twistRingEquiv_symm, twistRingEquiv_C] at h
  · have h := congrArg (twistRingEquiv u.2) hq
    rw [map_mul, twistRingEquiv_C] at h
    exact h

/-- **Invariance of the module $\mu$-invariant under cyclotomic twisting.** -/
@[simp, grind =]
theorem muInvariant_twistedModule (u : principalUnits O) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.muInvariant O (TwistedModule O u M) = TauCeti.Iwasawa.muInvariant O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hvert : PrimeSpectrum.comap (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧)
      (TauCeti.Iwasawa.verticalPrime O) = TauCeti.Iwasawa.verticalPrime O := by
    refine PrimeSpectrum.ext ?_
    rw [PrimeSpectrum.comap_asIdeal, TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ,
      comap_twist_span_C]
  rw [TauCeti.Iwasawa.muInvariant_def, TauCeti.Iwasawa.muInvariant_def]
  nth_rw 1 [← hvert]
  exact LinearEquiv.charDivisor_apply_comap (A := O⟦X⟧) (B := O⟦X⟧)
    (torsionTwistedSemilinearEquiv u M) _

/-- **Transformation of Iwasawa characteristic polynomials under cyclotomic twisting:**
$F_{M\langle u \rangle} = (F_M)^{(u)}$. -/
@[simp]
theorem charPoly_twistedModule (u : principalUnits O) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.charPoly O (TwistedModule O u M) =
      twistPoly u (TauCeti.Iwasawa.charPoly O M) := by
  classical
  let σ : O⟦X⟧ →+* O⟦X⟧ := (twistRingEquiv u.2 : O⟦X⟧ →+* O⟦X⟧)
  let σ' : O⟦X⟧ →+* O⟦X⟧ := (twistRingEquiv (u⁻¹).2 : O⟦X⟧ →+* O⟦X⟧)
  let E : PrimeSpectrum O⟦X⟧ ≃ PrimeSpectrum O⟦X⟧ :=
    { toFun := PrimeSpectrum.comap σ
      invFun := PrimeSpectrum.comap σ'
      left_inv 𝔭 := PrimeSpectrum.ext <| by
        ext f
        change twistRingEquiv u.2 (twistRingEquiv (u⁻¹).2 f) ∈ 𝔭.asIdeal ↔ f ∈ 𝔭.asIdeal
        rw [← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply]
      right_inv 𝔭 := PrimeSpectrum.ext <| by
        ext f
        change twistRingEquiv (u⁻¹).2 (twistRingEquiv u.2 f) ∈ 𝔭.asIdeal ↔ f ∈ 𝔭.asIdeal
        rw [← twistRingEquiv_symm u.2, RingEquiv.symm_apply_apply] }
  set d := TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ M)
  have hd : TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (TwistedModule O u M)) =
      d.equivMapDomain E := by
    ext 𝔭
    obtain ⟨𝔮, rfl⟩ := E.surjective 𝔭
    rw [Finsupp.equivMapDomain_apply, E.symm_apply_apply]
    exact LinearEquiv.charDivisor_apply_comap (A := O⟦X⟧) (B := O⟦X⟧)
      (torsionTwistedSemilinearEquiv u M) 𝔮
  have hprod_monic : ∀ (s : Finset (PrimeSpectrum O⟦X⟧)) (g : PrimeSpectrum O⟦X⟧ → O[X]),
      (∀ 𝔮 ∈ s, (g 𝔮).Monic) →
      twistPoly u (∏ 𝔮 ∈ s, g 𝔮) = ∏ 𝔮 ∈ s, twistPoly u (g 𝔮) := fun s g hg ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        twistPoly_mul_of_monic u (hg a (Finset.mem_insert_self a s))
          (Polynomial.monic_prod_of_monic _ _ fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
  rw [TauCeti.Iwasawa.charPoly_def, TauCeti.Iwasawa.charPoly_def, hd, Finsupp.prod_equivMapDomain,
    Finsupp.prod, Finsupp.prod, hprod_monic _ _ fun 𝔮 _ ↦
      𝔮.isDistinguishedAt_distinguishedGenerator.monic.pow (d 𝔮)]
  refine Finset.prod_congr rfl fun 𝔮 h𝔮 ↦ ?_
  rw [twistPoly_pow_of_monic u 𝔮.isDistinguishedAt_distinguishedGenerator.monic]
  congr 1
  have hht : 𝔮.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔮 (TauCeti.Iwasawa.charDivisor_apply_of_height_ne_one hne)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases hv : 𝔮.asIdeal = Ideal.span {PowerSeries.C ϖ}
  · have hE : (E 𝔮).asIdeal = Ideal.span {PowerSeries.C ϖ} := by
      change 𝔮.asIdeal.comap σ = Ideal.span {PowerSeries.C ϖ}
      rw [hv, comap_twist_span_C]
    rw [PrimeSpectrum.distinguishedGenerator_eq_one_of_asIdeal_eq_span_C hv,
      PrimeSpectrum.distinguishedGenerator_eq_one_of_asIdeal_eq_span_C hE, twistPoly_one_right]
  · have hspan := PrimeSpectrum.span_distinguishedGenerator hϖ hht hv
    set F := 𝔮.distinguishedGenerator
    have hF : F.IsDistinguishedAt (maximalIdeal O) := 𝔮.isDistinguishedAt_distinguishedGenerator
    have hEspan : (E 𝔮).asIdeal = Ideal.span {((twistPoly u F : O[X]) : O⟦X⟧)} := by
      rw [span_coe_twistPoly]
      ext f
      change twistRingEquiv u.2 f ∈ 𝔮.asIdeal ↔ f ∈ Ideal.span {twistRingEquiv (u⁻¹).2 (F : O⟦X⟧)}
      rw [← hspan, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv (u⁻¹).2 q, ?_⟩,
        fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv u.2 q, ?_⟩⟩
      · have h := congrArg (twistRingEquiv u.2).symm hq
        rwa [RingEquiv.symm_apply_apply, map_mul, twistRingEquiv_symm] at h
      · have h := congrArg (twistRingEquiv u.2) hq
        rwa [map_mul, ← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply] at h
    exact PrimeSpectrum.distinguishedGenerator_eq (isDistinguishedAt_twistPoly u hF) hEspan

/-- **Invariance of the module $\lambda$-invariant under cyclotomic twisting.** -/
@[simp, grind =]
theorem lambdaInvariant_twistedModule (u : principalUnits O) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.lambdaInvariant O (TwistedModule O u M) =
      TauCeti.Iwasawa.lambdaInvariant O M := by
  rw [TauCeti.Iwasawa.lambdaInvariant_def, TauCeti.Iwasawa.lambdaInvariant_def,
    charPoly_twistedModule, (monic_and_natDegree_twistPoly u TauCeti.Iwasawa.monic_charPoly).2]

end DVRInvariants

end TwistDistinguishedPoly

/-- **Concrete `[Nontrivial]` twisted-module witness over $\mathbb{Z}_p\llbracket X \rrbracket$.**
-/
theorem padicInt_twistedModule_quotient_X_invariants (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let M₀ := Λ ⧸ Ideal.span {(X : Λ)}
    Nontrivial (TwistedModule ℤ_[p] u M₀) ∧
      Module.IsTorsion Λ (TwistedModule ℤ_[p] u M₀) ∧
      TauCeti.Iwasawa.charIdeal Λ (TwistedModule ℤ_[p] u M₀) =
        Ideal.span {twistSeries (((u⁻¹ : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (TwistedModule ℤ_[p] u M₀) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (TwistedModule ℤ_[p] u M₀) = 1 := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let M₀ := Λ ⧸ Ideal.span {(X : Λ)}
  have _ : UniqueFactorizationMonoid Λ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    (R := Λ) TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have _ : Nontrivial M₀ := Ideal.Quotient.nontrivial_iff.mpr <| by
    rw [ne_eq, Ideal.span_singleton_eq_top, PowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hM₀_tors : Module.IsTorsion Λ M₀ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
  have hchar₀ : TauCeti.Iwasawa.charIdeal Λ M₀ = Ideal.span {(X : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton PowerSeries.X_ne_zero
  have hX_dist : (Polynomial.X : ℤ_[p][X]).IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨⟨fun {k} hk ↦ by
        rw [Polynomial.natDegree_X] at hk
        obtain rfl : k = 0 := by omega
        simp⟩,
      Polynomial.monic_X⟩
  have hX_irr : Irreducible (Polynomial.X : ℤ_[p][X]) := Polynomial.irreducible_X
  have hlam₀ : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M₀ = 1 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hX_dist hX_irr 1
    rw [pow_one, Polynomial.coe_X, Polynomial.natDegree_X, mul_one] at h1
    exact h1
  have hmu₀ : TauCeti.Iwasawa.muInvariant ℤ_[p] M₀ = 0 := by
    have hspan := hchar₀.symm.trans
      (TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly PadicInt.irreducible_p hM₀_tors)
    obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    have hcp := TauCeti.Iwasawa.charPoly_quotient_span_pow hX_dist hX_irr 1
    rw [pow_one, Polynomial.coe_X] at hcp
    change TauCeti.Iwasawa.charPoly ℤ_[p] M₀ = Polynomial.X at hcp
    rw [hcp, Polynomial.coe_X] at hw
    have hc : (w : Λ) = PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M₀) :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination hw)
    have hunit : IsUnit ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M₀) := by
      have hw0 := PowerSeries.isUnit_iff_constantCoeff.mp w.isUnit
      rwa [hc, PowerSeries.constantCoeff_C] at hw0
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hk, pow_succ'] at hunit
    exact PadicInt.irreducible_p.not_isUnit (isUnit_of_mul_isUnit_left hunit)
  refine ⟨inferInstance, (isTorsion_twistedModule_iff u).mpr hM₀_tors, ?_, ?_, ?_⟩
  · rw [charIdeal_twistedModule_eq_span u hchar₀, twistRingEquiv_X]
  · rw [muInvariant_twistedModule, hmu₀]
  · rw [lambdaInvariant_twistedModule, hlam₀]

end CharIdealAndWeierstrass

end TwistedLambdaModules

end PaperLib.Iwasawa.CoatesLichtenbaumTorsion

end
