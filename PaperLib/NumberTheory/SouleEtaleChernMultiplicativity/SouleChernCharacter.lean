/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.SouleSerreClass
public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.StableSouleMaps
public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

import PaperLib.Algebra.Group.ToddDenominator
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.FieldTheory.GaloisCohomology.Kummer
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Soulé's Rational and $p$-Adic Étale Chern Character, Adams Eigenweights, and $S$-Unit Bounds

This module establishes the Soulé étale Chern character theory, fraction-field low-degree rigidity,
Soulé Serre-$\mathcal{S}_d$ base-change isomorphisms, Adams eigenweight scaling, $p$-adic
cyclotomic twist equivariance, and number-field $S$-unit Kummer rank bounds under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.souleChernCharacter`:
  universal $k$-th Soulé Chern character $(k!)^{-1} s_k(c_1, \dots, c_n)$ when $k!$ is invertible.
* `PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.souleModSerreRationalEquiv`:
  rational $\mathbb{Q}$-algebra base-change isomorphism for Soulé Serre-$\mathcal{S}_d$ maps.
* `PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.adamsEigenweightSpace`:
  weight-$i$ Adams eigenspace $\{y \in R \mid \forall k \ge 1,\ \psi^k(y) = k^i y\}$ in a
  pre-$\lambda$-ring.
* `PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.modMTateTwistPowerEndo`:
  $G_F$-equivariant $k$-th power endomorphism on $\mu_m^{\otimes n}$.
* `PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.cyclotomicTwistRep`:
  $p$-adic cyclotomic twist representation $A(i)$ via $\chi_{\mathrm{cyc}, p}^i$.

## Main results

* `souleChernCharacter_eq_chernChar`, `souleChernCharacter_snoc_zero`,
  `souleChernCharacter_blockDiag`: rational comparison, stabilization invariance, and block
  additivity.
* `souleLowDegreeSystemCompat`, `souleLowDegreeSystem_unique`: fraction-field compatibility and
  rigidity of the low-degree Soulé Chern maps on $K_0(R)$, $K_1(F)$, and $K_2^{\mathrm{M}}(F)$ for
  an integral principal ideal domain $R$ with fraction field $F = \mathrm{Frac}(R)$.
* `isUnit_two_mul_factorial_padicInt`, `souleModSerreEquiv_of_chernClassEquiv`,
  `souleModSerreTorsionEquiv`: $p$-adic bounded-torsion Serre-$\mathcal{S}_d$ isomorphisms for
  $p > 2d$.
* `adamsEigenweightChernClass`, `souleChernCharacter_adamsScale`, `mul_mem_adamsEigenweightSpace`,
  `souleAdamsEigenweightEquivariance`: Adams eigenweight and cyclotomic twist equivariance.
* `souleSUnitKummerKer`, `souleSUnitKummerSurjective`, `souleSUnitRankBound`: exact $S$-unit Kummer
  kernel, class-group surjectivity, and finiteness bounds.

## References

* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France **86** (1958),
  137–154, doi:10.24033/bsmf.1501.
* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274,
  doi:10.1007/BF01390012.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295, doi:10.1007/BF01406843.

## Tags

Chern character, algebraic K-theory, etale cohomology, Adams operations, cyclotomic character
-/

public section

open CategoryTheory AlgebraicTopology IsDedekindDomain
open NumberTheory.SouleEtaleChernMultiplicativity
open TauCeti (AbsoluteGaloisGroup)
open scoped TensorProduct

universe u v

namespace PaperLib.NumberTheory.SouleEtaleChernMultiplicativity

/-! ### 1. Universal Soulé Chern Character and Low-Degree Fraction-Field Rigidity -/

section ChernCharacterAndSystem

/-- Universal $k$-th **Soulé Chern character** $\mathrm{ch}_k(c) = (k!)^{-1} s_k(c_1, \dots, c_n)$
in any commutative ring $A$ where $k!$ is invertible. -/
@[expose] noncomputable def souleChernCharacter {A : Type*} [CommRing A] {n k : ℕ}
    (hfac : IsUnit ((k.factorial : ℕ) : A)) (c : Fin n → A) : A :=
  ((hfac.unit⁻¹ : Aˣ) : A) *
    MvPolynomial.aeval c (MvPolynomial.map (Int.castRingHom A) (souleFactorialNewtonPoly n k))

/-- Clearing denominators recovers the integral Newton polynomial evaluation:
$k!\,\mathrm{ch}_k(c) = s_k(c_1, \dots, c_n)$. -/
@[simp, grind =] theorem factorial_mul_souleChernCharacter {A : Type*} [CommRing A] {n k : ℕ}
    (hfac : IsUnit ((k.factorial : ℕ) : A)) (c : Fin n → A) :
    ((k.factorial : ℕ) : A) * souleChernCharacter hfac c =
      MvPolynomial.aeval c
        (MvPolynomial.map (Int.castRingHom A) (souleFactorialNewtonPoly n k)) := by
  rw [souleChernCharacter, ← mul_assoc]
  conv_lhs => lhs; lhs; rw [← hfac.unit_spec]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Over any $\mathbb{Q}$-algebra $A$, `souleChernCharacter` evaluated on the Chern classes of
splitting roots $x : \mathrm{Fin}\,n \to A$ coincides with `AlgebraicTopology.chernChar`. -/
theorem souleChernCharacter_eq_chernChar {A : Type*} [CommRing A] [Algebra ℚ A] {n k : ℕ}
    (hfac : IsUnit ((k.factorial : ℕ) : A)) (x : Fin n → A) :
    souleChernCharacter hfac (fun j : Fin n ↦ AlgebraicTopology.chernClass x (j.val + 1)) =
      AlgebraicTopology.chernChar x k := by
  apply hfac.mul_left_cancel
  rw [factorial_mul_souleChernCharacter, souleFactorialNewtonPoly_def]
  exact (factorial_mul_chernChar_eq_newton (Fintype.card_fin n) x k).symm

/-- Stabilization invariance of `souleChernCharacter` under zero extension `Fin.snoc c 0`. -/
theorem souleChernCharacter_snoc_zero {A : Type*} [CommRing A] {n k : ℕ} (hk : k ≠ 0)
    (hfac : IsUnit ((k.factorial : ℕ) : A)) (c : Fin n → A) :
    souleChernCharacter hfac (Fin.snoc c 0) = souleChernCharacter hfac c := by
  apply hfac.mul_left_cancel
  rw [factorial_mul_souleChernCharacter, factorial_mul_souleChernCharacter]
  exact souleFactorialClearedChernChar_snoc_zero hk c

/-- Block-diagonal additivity of `souleChernCharacter` on splitting roots in any commutative ring
$A$ where $k!$ is a unit. -/
theorem souleChernCharacter_blockDiag {A : Type*} [CommRing A] {m n k : ℕ}
    (hfac : IsUnit ((k.factorial : ℕ) : A)) (x : Fin m → A) (y : Fin n → A) :
    souleChernCharacter hfac
        (fun j : Fin (m + n) ↦
          AlgebraicTopology.chernClass (Sum.elim x y ∘ finSumFinEquiv.symm) (j.val + 1)) =
      souleChernCharacter hfac (fun i : Fin m ↦ AlgebraicTopology.chernClass x (i.val + 1)) +
        souleChernCharacter hfac (fun j : Fin n ↦ AlgebraicTopology.chernClass y (j.val + 1)) := by
  apply hfac.mul_left_cancel
  rw [mul_add, factorial_mul_souleChernCharacter, factorial_mul_souleChernCharacter,
    factorial_mul_souleChernCharacter, ← souleFactorialClearedChernChar_eq_newton,
    ← souleFactorialClearedChernChar_eq_newton, ← souleFactorialClearedChernChar_eq_newton,
    souleFactorialClearedChernChar_def, souleFactorialClearedChernChar_def,
    souleFactorialClearedChernChar_def]
  rw [AlgebraicTopology.chernCharPow_comp_equiv, AlgebraicTopology.chernCharPow_sumElim]

/-- **Fraction-field compatibility of the low-degree Soulé Chern system** for an integral principal
ideal domain $R$ with fraction field $F = \mathrm{Frac}(R)$ and level $m$ invertible in $F$:
1. $(m : R) \neq 0$ in $R$ (characteristic compatibility of $(R, F)$).
2. `souleK0RankClass` sends the rank-$1$ regular module class $[R] \in K_0(R)$ to the canonical unit
   class in $H_{\mathrm{cont}}^0(G_F, \mu_m^{\otimes 0})$.
3. Along the localization homomorphism $K_1(R) \to K_1(F)$ induced by `algebraMap R F`,
   `souleK1ChernClass` factors through the localized determinant in $F^\times$, and on scalar
   classes of nonzero elements $a \in R \setminus \{0\}$ agrees with `kummerFirstChern`.
4. On Steinberg symbols $\{u, v\} \in K_2^{\mathrm{M}}(F)$, `souleMilnorK2ChernClass` equals the
   cup product of the degree-$1$ Soulé Chern classes of $[u]$ and $[v]$.
5. Every class `souleK1ChernClass F m hm x` ($x \in K_1(F)$) factors as a ratio of Kummer classes of
   nonzero integral elements $a, b \in R$ via $F = \mathrm{Frac}(R)$ and $\mathrm{SK}_1(F) = 1$. -/
theorem souleLowDegreeSystemCompat
    (R : Type v) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (m : ℕ) (hm : IsUnit (m : F)) :
    (m : R) ≠ 0 ∧
      souleK0RankClass F R m (TauCeti.ExactK0.of (TauCeti.finiteProjectiveModulesRegular R)) =
        TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
          ((modMTateTwistZeroAddEquiv F m).symm (1 : ZMod m))
          (fun g ↦ modMTateTwist_zero_smul F m g _) ∧
      (∀ y : TauCeti.AlgebraicK1 R,
        souleK1ChernClass F m hm (TauCeti.AlgebraicK1.map (algebraMap R F) y) =
          kummerFirstChern F m hm
            (Units.map (algebraMap R F : R →* F) (TauCeti.AlgebraicK1.det R y))) ∧
      (∀ (a : R) (ha : algebraMap R F a ≠ 0),
        souleK1ChernClass F m hm (TauCeti.AlgebraicK1.ofUnits F (Units.mk0 (algebraMap R F a) ha)) =
          kummerFirstChern F m hm (Units.mk0 (algebraMap R F a) ha)) ∧
      (∀ u v : Fˣ,
        souleMilnorK2ChernClass F m hm (MilnorKTheory.symbol₂ u v) =
          (modMTateTwistMulPairing F m 1 1).cup 1 1
            (Multiplicative.toAdd (souleK1ChernClass F m hm (TauCeti.AlgebraicK1.ofUnits F u)))
            (Multiplicative.toAdd
              (souleK1ChernClass F m hm (TauCeti.AlgebraicK1.ofUnits F v)))) ∧
      (∀ x : TauCeti.AlgebraicK1 F, ∃ (a b : R) (ha : algebraMap R F a ≠ 0)
          (hb : algebraMap R F b ≠ 0),
        souleK1ChernClass F m hm x =
          kummerFirstChern F m hm (Units.mk0 (algebraMap R F a) ha) *
            (kummerFirstChern F m hm (Units.mk0 (algebraMap R F b) hb))⁻¹) := by
  refine ⟨?_, souleK0RankClass_regular F R m, fun y ↦ ?_,
    fun a ha ↦ souleK1ChernClass_ofUnits F m hm (Units.mk0 (algebraMap R F a) ha),
    fun u v ↦ ?_, fun x ↦ ?_⟩
  · intro hm0
    have hmF : (m : F) = 0 := by
      rw [← map_natCast (algebraMap R F) m, hm0, map_zero]
    exact hm.ne_zero hmF
  · rw [souleK1DetEquiv, TauCeti.AlgebraicK1.det_map]
  · rw [souleK1ChernClass_ofUnits, souleK1ChernClass_ofUnits, souleMilnorK2ChernClass_symbol₂]
  · let u := TauCeti.AlgebraicK1.det F x
    obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R) (u : F)
    have hb0 : algebraMap R F b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
    have ha0 : algebraMap R F a ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hab
      exact u.ne_zero hab.symm
    have hu_eq : u = Units.mk0 (algebraMap R F a) ha0 *
        (Units.mk0 (algebraMap R F b) hb0)⁻¹ := by
      ext
      simp [← div_eq_mul_inv, hab]
    refine ⟨a, b, ha0, hb0, ?_⟩
    rw [souleK1DetEquiv F m hm x]
    change kummerFirstChern F m hm u = _
    rw [hu_eq, map_mul, map_inv]

/-- **Uniqueness and fraction-field rigidity of the low-degree Soulé Chern system** on $K_0(R)$,
$K_1(F)$, and $K_2^{\mathrm{M}}(F)$ for an integral principal ideal domain $R$ with fraction field
$F = \mathrm{Frac}(R)$: any triple of homomorphisms $(\varphi_0, \varphi_1, \varphi_2)$ satisfying
1. rank-$1$ normalization on $[R] \in K_0(R)$,
2. Kummer normalization only on $1 \times 1$ scalar classes of nonzero integral elements
   $a \in R \setminus \{0\}$, and
3. cup-product compatibility on Steinberg symbols $\{u, v\} \in K_2^{\mathrm{M}}(F)$
coincides with `(souleK0RankClass F R m, souleK1ChernClass F m hm, souleMilnorK2ChernClass F m hm)`.

The proof uses fraction-field division $F = \mathrm{Frac}(R)$ to extend $\varphi_1$ from integral
elements $R \setminus \{0\}$ to all of $F^\times$, and Whitehead / Dieudonné determinant triviality
$\mathrm{SK}_1(F) = 1$ ($\mathrm{SL}_n(F) = E_n(F)$) to extend from $1 \times 1$ scalars to all
stabilized invertible matrices in $K_1(F)$. -/
theorem souleLowDegreeSystem_unique
    (R : Type v) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (m : ℕ) (hm : IsUnit (m : F))
    (φ₀ : TauCeti.ExactK0.{v} (TauCeti.finiteProjectiveModulesExactStructure R) →+
      continuousCohomology 0 (modMTateTwistRep F m 0))
    (φ₁ : TauCeti.AlgebraicK1 F →*
      Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)))
    (φ₂ : MilnorKTheory.MilnorKGroup F 2 →+
      continuousCohomology 2 (modMTateTwistRep F m 2))
    (h0 : φ₀ (TauCeti.ExactK0.of (TauCeti.finiteProjectiveModulesRegular R)) =
      TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
        ((modMTateTwistZeroAddEquiv F m).symm (1 : ZMod m))
        (fun g ↦ modMTateTwist_zero_smul F m g _))
    (h1 : ∀ (a : R) (ha : algebraMap R F a ≠ 0),
      φ₁ (TauCeti.AlgebraicK1.ofUnits F (Units.mk0 (algebraMap R F a) ha)) =
        kummerFirstChern F m hm (Units.mk0 (algebraMap R F a) ha))
    (h2 : ∀ u v : Fˣ,
      φ₂ (MilnorKTheory.symbol₂ u v) = (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (φ₁ (TauCeti.AlgebraicK1.ofUnits F u)))
        (Multiplicative.toAdd (φ₁ (TauCeti.AlgebraicK1.ofUnits F v)))) :
    φ₀ = souleK0RankClass F R m ∧
      φ₁ = souleK1ChernClass F m hm ∧
      φ₂ = souleMilnorK2ChernClass F m hm := by
  -- Step 1: Extend φ₁ from nonzero elements of R to all units u ∈ Fˣ via F = Frac(R).
  have h1_units : ∀ u : Fˣ,
      φ₁ (TauCeti.AlgebraicK1.ofUnits F u) = kummerFirstChern F m hm u := by
    intro u
    obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := R) (u : F)
    have hb0 : algebraMap R F b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
    have ha0 : algebraMap R F a ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hab
      exact u.ne_zero hab.symm
    have hu_eq : u = Units.mk0 (algebraMap R F a) ha0 *
        (Units.mk0 (algebraMap R F b) hb0)⁻¹ := by
      ext
      simp [← div_eq_mul_inv, hab]
    rw [hu_eq, map_mul (TauCeti.AlgebraicK1.ofUnits F), map_inv (TauCeti.AlgebraicK1.ofUnits F),
      map_mul φ₁, map_inv φ₁, map_mul (kummerFirstChern F m hm),
      map_inv (kummerFirstChern F m hm), h1 a ha0, h1 b hb0]
  -- Step 2: Extend φ₁ from 1×1 units Fˣ to all of K₁(F) via SK₁(F) = ⊥ (SL_n(F) = E_n(F)).
  have h1' : φ₁ = souleK1ChernClass F m hm := by
    apply MonoidHom.ext
    intro x
    have hx_det : TauCeti.AlgebraicK1.ofUnits F (TauCeti.AlgebraicK1.det F x) = x := by
      rw [← souleK1FieldDetEquiv_symm_apply, ← souleK1FieldDetEquiv_apply,
        MulEquiv.symm_apply_apply]
    rw [← hx_det, h1_units, hx_det, souleK1DetEquiv F m hm x]
  -- Step 3: Conclude uniqueness on K₀(R) (PID rank generation) and K₂ᴹ(F) (symbol generation).
  refine ⟨?_, h1', ?_⟩
  · apply AddMonoidHom.ext
    intro x
    have hx := souleK0_eq_rank_smul_regular R x
    conv_lhs => rw [hx, map_zsmul, h0, ← souleK0RankClass_regular F R m]
    conv_rhs => rw [hx, map_zsmul]
  · apply MilnorKTheory.hom_ext_symbol₂
    intro u v
    rw [h2 u v, h1', souleK1ChernClass_ofUnits, souleK1ChernClass_ofUnits,
      souleMilnorK2ChernClass_symbol₂]

end ChernCharacterAndSystem

/-! ### 2. Rational and Bounded-Torsion Soulé Serre-$\mathcal{S}_d$ Isomorphisms -/

section SerreRationalAndTorsion

/-- In any $\mathbb{Q}$-algebra $A$, every factorial $(2d)!$ is a unit. -/
theorem isUnit_two_mul_factorial_ratAlgebra (A : Type*) [CommRing A] [Algebra ℚ A] (d : ℕ) :
    IsUnit (((2 * d).factorial : ℕ) : A) := by
  have hq : IsUnit (((2 * d).factorial : ℕ) : ℚ) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * d)).ne')
  simpa using hq.map (algebraMap ℚ A)

/-- An integer $n : \mathbb{N}$ is a unit in $\mathbb{Z}_p$ if and only if $p \nmid n$. -/
theorem isUnit_natCast_padicInt_iff_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUnit (n : ℤ_[p]) ↔ ¬ p ∣ n := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    map_natCast, ZMod.natCast_eq_zero_iff]

/-- Whenever a prime $p$ satisfies $2d < p$, $(2d)!$ is a $p$-adic unit in $\mathbb{Z}_p$. -/
theorem isUnit_two_mul_factorial_padicInt (p : ℕ) [Fact p.Prime] {d : ℕ} (hpd : 2 * d < p) :
    IsUnit (((2 * d).factorial : ℕ) : ℤ_[p]) := by
  rw [isUnit_natCast_padicInt_iff_not_dvd]
  intro hdvd
  have hle : p ≤ 2 * d := (Nat.Prime.dvd_factorial Fact.out).mp hdvd
  omega

/-- Over any $\mathbb{Q}$-algebra $A$, every Soulé Serre-$\mathcal{S}_d$ homomorphism
$f : G \to_+ H$ ($d \ge 1$) induces an $A$-linear equivalence
$A \otimes_{\mathbb{Z}} G \simeq_A A \otimes_{\mathbb{Z}} H$. -/
@[expose] noncomputable def souleModSerreRationalEquiv (A : Type*) [CommRing A] [Algebra ℚ A]
    {d : ℕ} (hd : 1 ≤ d) {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H}
    (hf : AddCommGroup.IsModSouleSerreHom d f) :
    A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H :=
  souleModSerreBaseChangeEquiv hd (isUnit_two_mul_factorial_ratAlgebra A d) hf

/-- Evaluation of `souleModSerreRationalEquiv` on a pure tensor $a \otimes g$. -/
@[simp, grind =] theorem souleModSerreRationalEquiv_tmul (A : Type*) [CommRing A] [Algebra ℚ A]
    {d : ℕ} (hd : 1 ≤ d) {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H}
    (hf : AddCommGroup.IsModSouleSerreHom d f) (a : A) (g : G) :
    souleModSerreRationalEquiv A hd hf (a ⊗ₜ[ℤ] g) = a ⊗ₜ[ℤ] f g :=
  souleModSerreBaseChangeEquiv_tmul hd (isUnit_two_mul_factorial_ratAlgebra A d) hf a g

/-- Over any commutative ring $A$ inverting $(2d)!$, every Soulé Serre-$\mathcal{S}_d$ equivalence
between $G$ and $H$ yields an $A$-linear isomorphism $A \otimes_{\mathbb{Z}} G \simeq_A
A \otimes_{\mathbb{Z}} H$. -/
theorem souleModSerreEquiv_of_chernClassEquiv (A : Type*) [CommRing A] {d : ℕ} (hd : 1 ≤ d)
    (hfac : IsUnit (((2 * d).factorial : ℕ) : A)) {G : Type u} {H : Type v} [AddCommGroup G]
    [AddCommGroup H] (heq : AddCommGroup.IsModSouleSerreEquiv d G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) :=
  heq.nonempty_baseChangeEquiv_of_two_mul_factorial hd hfac

/-- **$p$-adic Soulé bounded-torsion isomorphism**: for every prime $p > 2d$ ($d \ge 1$) and every
$\mathbb{Z}_p$-algebra $A$, any Soulé Serre-$\mathcal{S}_d$ equivalence between $G$ and $H$ induces
an $A$-linear isomorphism $A \otimes_{\mathbb{Z}} G \simeq_A A \otimes_{\mathbb{Z}} H$. -/
theorem souleModSerreTorsionEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] {d : ℕ} (hd : 1 ≤ d) (hpd : 2 * d < p) {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (heq : AddCommGroup.IsModSouleSerreEquiv d G H) :
    Nonempty (A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H) := by
  have hfac : IsUnit (((2 * d).factorial : ℕ) : A) := by
    have hz := isUnit_two_mul_factorial_padicInt p hpd
    simpa using hz.map (algebraMap ℤ_[p] A)
  exact souleModSerreEquiv_of_chernClassEquiv A hd hfac heq

end SerreRationalAndTorsion

/-! ### 3. Adams Eigenweights and Cyclotomic Twist Equivariance -/

section AdamsEigenweightsAndCyclotomic

private theorem aeval_esymm_scale {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (s : A) (x : ι → A) (i : ℕ) :
    MvPolynomial.aeval (fun j ↦ s * x j) (MvPolynomial.esymm ι A i) =
      s ^ i * MvPolynomial.aeval x (MvPolynomial.esymm ι A i) := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_powersetCard] at ht
  have hprod : ∀ (u : Finset ι) (y : ι → A),
      MvPolynomial.aeval y
          (MvPolynomial.monomial (∑ j ∈ u, Finsupp.single j 1) (1 : A)) =
        ∏ j ∈ u, y j := by
    intro u y
    induction u using Finset.induction_on with
    | empty => simp
    | @insert j u hju ih =>
      rw [Finset.sum_insert hju, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      have h1 : (Finsupp.single j 1).prod (fun a b ↦ y a ^ b) = y j := by simp
      have h2 : (∑ k ∈ u, Finsupp.single k 1).prod (fun a b ↦ y a ^ b) = ∏ k ∈ u, y k := by
        rw [← ih, MvPolynomial.aeval_monomial, map_one, one_mul]
      change (Finsupp.single j 1).prod (fun a b ↦ y a ^ b) *
          (∑ k ∈ u, Finsupp.single k 1).prod (fun a b ↦ y a ^ b) = ∏ k ∈ insert j u, y k
      rw [h1, h2, Finset.prod_insert hju]
  rw [hprod t (fun j ↦ s * x j), hprod t x, Finset.prod_mul_distrib, Finset.prod_const, ht.2]

/-- Splitting-root Adams scaling on Chern classes and power-sum Chern characters: replacing roots
$x_j$ by $k \cdot x_j$ scales $c_i$ and $\mathrm{ch}_i^{\mathrm{pow}}$ by $k^i$. -/
theorem adamsEigenweightChernClass {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (x : ι → A) (k i : ℕ) :
    AlgebraicTopology.chernClass (fun j ↦ (k : A) * x j) i =
        (k : A) ^ i * AlgebraicTopology.chernClass x i ∧
      AlgebraicTopology.chernCharPow (fun j ↦ (k : A) * x j) i =
        (k : A) ^ i * AlgebraicTopology.chernCharPow x i := by
  refine ⟨?_, ?_⟩
  · rw [AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A),
      AlgebraicTopology.chernClass_eq_aeval_esymm (R₀ := A)]
    exact aeval_esymm_scale (k : A) x i
  · simp only [AlgebraicTopology.chernCharPow_def, mul_pow, ← Finset.mul_sum]

/-- Adams scaling invariance for `souleChernCharacter`: scaling splitting roots by
$k \in \mathbb{N}$ scales $\mathrm{ch}_i$ by $k^i$ whenever $i!$ is invertible in $A$. -/
theorem souleChernCharacter_adamsScale {A : Type*} [CommRing A] {n k i : ℕ}
    (hfac : IsUnit ((i.factorial : ℕ) : A)) (x : Fin n → A) :
    souleChernCharacter hfac
        (fun j : Fin n ↦ AlgebraicTopology.chernClass (fun r ↦ (k : A) * x r) (j.val + 1)) =
      (k : A) ^ i *
        souleChernCharacter hfac (fun j : Fin n ↦ AlgebraicTopology.chernClass x (j.val + 1)) := by
  apply hfac.mul_left_cancel
  rw [factorial_mul_souleChernCharacter, ← mul_assoc,
    mul_comm ((i.factorial : ℕ) : A) ((k : A) ^ i), mul_assoc,
    factorial_mul_souleChernCharacter, ← souleFactorialClearedChernChar_eq_newton,
    ← souleFactorialClearedChernChar_eq_newton, souleFactorialClearedChernChar_def,
    souleFactorialClearedChernChar_def]
  exact (adamsEigenweightChernClass x k i).2

/-- The **weight-$i$ Adams eigenspace** in a pre-$\lambda$-ring $R$:
$\{y \in R \mid \forall k \ge 1,\ \psi^k(y) = k^i y\}$. -/
@[expose] def adamsEigenweightSpace (R : Type*) [CommRing R] [PreLambdaRing R] (i : ℕ) :
    Submodule ℤ R where
  carrier := {y : R | ∀ k : ℕ, 1 ≤ k → PreLambdaRing.adamsOp k y = (k : R) ^ i * y}
  zero_mem' k _ := by simp [PreLambdaRing.adamsOp_zero_right]
  add_mem' {a b} ha hb k hk := by rw [PreLambdaRing.adamsOp_add, ha k hk, hb k hk, mul_add]
  smul_mem' c a ha k hk := by
    rw [← PreLambdaRing.adamsAddHom_apply, map_zsmul, PreLambdaRing.adamsAddHom_apply, ha k hk,
      ← mul_smul_comm]

/-- Membership criterion for `adamsEigenweightSpace R i`. -/
@[grind =] theorem mem_adamsEigenweightSpace_iff {R : Type*} [CommRing R] [PreLambdaRing R]
    {i : ℕ} {y : R} :
    y ∈ adamsEigenweightSpace R i ↔
      ∀ k : ℕ, 1 ≤ k → PreLambdaRing.adamsOp k y = (k : R) ^ i * y := Iff.rfl

/-- Graded multiplicativity of Adams eigenspaces in an `IsAdamsLambdaRing`. -/
theorem mul_mem_adamsEigenweightSpace (R : Type*) [CommRing R] [PreLambdaRing R]
    [IsAdamsLambdaRing R] {i j : ℕ} {x y : R} (hx : x ∈ adamsEigenweightSpace R i)
    (hy : y ∈ adamsEigenweightSpace R j) :
    x * y ∈ adamsEigenweightSpace R (i + j) := fun k hk ↦ by
  rw [PreLambdaRing.adamsOp_mul hk, hx k hk, hy k hk, pow_add]
  ring

private noncomputable def modMTateTwistPowerEndoAdd (F : Type u) [Field F] (m n k : ℕ) :
    ModMTateTwist F m n →ₗ[ZMod m] ModMTateTwist F m n :=
  let scalar : TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m :=
    (k : ZMod m) • LinearMap.id
  (ModMTateTwist.toTensorLinearEquiv F m n).symm.toLinearMap.comp
    ((PiTensorProduct.map (fun _ : Fin n ↦ scalar)).comp
      (ModMTateTwist.toTensorLinearEquiv F m n).toLinearMap)

private theorem modMTateTwistPowerEndoAdd_tprod (F : Type u) [Field F] (m n k : ℕ)
    (f : Fin n → TauCeti.KummerCoeff F m) :
    modMTateTwistPowerEndoAdd F m n k (ModMTateTwist.tprod F f) =
      (k ^ n) • ModMTateTwist.tprod F f := by
  ext
  change PiTensorProduct.map (fun _ : Fin n ↦ (k : ZMod m) • LinearMap.id)
      (PiTensorProduct.tprod (ZMod m) f) = _
  rw [PiTensorProduct.map_tprod]
  have h1 : (fun i : Fin n ↦ ((k : ZMod m) • (LinearMap.id :
        TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m)) (f i)) =
      fun i : Fin n ↦ (k : ZMod m) • f i := rfl
  rw [h1, (PiTensorProduct.tprod (ZMod m)).map_smul_univ (fun _ : Fin n ↦ (k : ZMod m)) f]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [RingHom.id_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rfl

private theorem modMTateTwistPowerEndoAdd_apply (F : Type u) [Field F] (m n k : ℕ)
    (x : ModMTateTwist F m n) :
    modMTateTwistPowerEndoAdd F m n k x = (k ^ n) • x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod a f => rw [LinearMap.map_smul, modMTateTwistPowerEndoAdd_tprod, smul_comm]
  | add x y hx hy => rw [map_add, nsmul_add, hx, hy]

/-- The $G_F$-equivariant Adams power endomorphism on $\mu_m^{\otimes n}$ induced by raising
each tensor factor to the $k$-th power ($x \mapsto k \cdot x$ additively on $\mu_m$). -/
noncomputable def modMTateTwistPowerEndo (F : Type u) [Field F] (m n k : ℕ) :
    modMTateTwistRep F m n ⟶ modMTateTwistRep F m n :=
  TauCeti.ofDiscreteModuleMap (modMTateTwistPowerEndoAdd F m n k).toAddMonoidHom.toIntLinearMap
    (fun g x ↦ by
      change modMTateTwistPowerEndoAdd F m n k (g • x) = g • modMTateTwistPowerEndoAdd F m n k x
      rw [modMTateTwistPowerEndoAdd_apply, modMTateTwistPowerEndoAdd_apply]
      exact (smul_comm g (k ^ n) x).symm)

/-- Pointwise evaluation of `modMTateTwistPowerEndo F m n k` on $\mu_m^{\otimes n}$. -/
@[simp, grind =] theorem modMTateTwistPowerEndo_hom_apply (F : Type u) [Field F] (m n k : ℕ)
    (x : ModMTateTwist F m n) :
    (modMTateTwistPowerEndo F m n k).hom x = (k ^ n) • x :=
  (TauCeti.ofDiscreteModuleMap_hom_apply _ _ x).trans (modMTateTwistPowerEndoAdd_apply F m n k x)

/-- Induced cohomology action of `modMTateTwistPowerEndo F m n k` on
$H_{\mathrm{cont}}^d(G_F, \mu_m^{\otimes n})$ scales every class by $k^n$. -/
@[simp, grind =] theorem modMTateTwistPowerEndo_coeffMap (F : Type u) [Field F] (m n d k : ℕ)
    (c : continuousCohomology d (modMTateTwistRep F m n)) :
    TauCeti.ContinuousCohomology.coeffMap (modMTateTwistPowerEndo F m n k) d c = (k ^ n) • c := by
  have heq : modMTateTwistPowerEndo F m n k =
      TauCeti.ofDiscreteModuleMap
        (nsmulAddMonoidHom (k ^ n) : ModMTateTwist F m n →+ _).toIntLinearMap
        (fun g x ↦ smul_comm (k ^ n) g x) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (x : ModMTateTwist F m n) ↦ ?_)
    exact (modMTateTwistPowerEndo_hom_apply F m n k x).trans
      ((nsmulAddMonoidHom_apply (k ^ n) x).symm.trans
        ((congrFun (AddMonoidHom.coe_toIntLinearMap
          (nsmulAddMonoidHom (k ^ n) : ModMTateTwist F m n →+ _)) x).symm.trans
          (TauCeti.ofDiscreteModuleMap_hom_apply _ _ x).symm))
  rw [heq, TauCeti.ContinuousCohomology.coeffMap_nsmulAddMonoidHom]
  change (TopModuleCat.Hom.hom (k ^ n • 𝟙 (continuousCohomology d (modMTateTwistRep F m n)))) c =
    (k ^ n) • c
  rw [TopModuleCat.hom_nsmul]
  rfl

/-- The $p$-adic cyclotomic twist Galois representation $A(i)$ on a $\mathbb{Z}_p$-algebra $A$,
where $\sigma \in G_F$ acts via multiplication by $\chi_{\mathrm{cyc}, p}(\sigma)^i$. -/
@[expose] noncomputable def cyclotomicTwistRep (p : ℕ) [Fact p.Prime] (F A : Type*) [Field F]
    [CommRing A] [Algebra ℤ_[p] A] (i : ℤ) :
    Representation A (Field.absoluteGaloisGroup F) A where
  toFun σ := LinearMap.mul A A
    (algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F σ ^ i : ℤ_[p]ˣ) : ℤ_[p]))
  map_one' := LinearMap.ext fun a ↦ by
    change algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F 1 ^ i : ℤ_[p]ˣ) : ℤ_[p]) *
        a = a
    rw [map_one, one_zpow, Units.val_one, map_one, one_mul]
  map_mul' σ τ := LinearMap.ext fun a ↦ by
    change algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F (σ * τ) ^ i : ℤ_[p]ˣ) :
        ℤ_[p]) * a =
      algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F σ ^ i : ℤ_[p]ˣ) : ℤ_[p]) *
        (algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F τ ^ i : ℤ_[p]ˣ) : ℤ_[p]) * a)
    rw [map_mul, mul_zpow, Units.val_mul, map_mul, mul_assoc]

/-- Action formula for `cyclotomicTwistRep p F A i`. -/
@[grind =] theorem cyclotomicTwistRep_apply (p : ℕ) [Fact p.Prime] (F A : Type*) [Field F]
    [CommRing A] [Algebra ℤ_[p] A] (i : ℤ) (σ : Field.absoluteGaloisGroup F) (a : A) :
    cyclotomicTwistRep p F A i σ a =
      algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F σ ^ i : ℤ_[p]ˣ) : ℤ_[p]) *
        a := rfl

/-- Over `AlgebraicClosure F`, `TauCeti.PadicTateTwist.galoisRepresentation` acts by
`TauCeti.localCyclotomicCharacter p F`. -/
theorem cyclotomicTwistRep_padicTateTwist (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    (σ : Field.absoluteGaloisGroup F) (x : TauCeti.PadicTateTwist p (AlgebraicClosure F)) :
    TauCeti.PadicTateTwist.galoisRepresentation (p := p) (F := F) σ x =
      (TauCeti.localCyclotomicCharacter p F σ : ℤ_[p]) • x := by
  rw [TauCeti.localCyclotomicCharacter_apply]
  exact TauCeti.PadicTateTwist.galoisRepresentation_apply_eq_smul σ x

/-- **Soulé Adams-eigenweight and cyclotomic twist equivariance**:
1. Scaling roots by $k \in \mathbb{N}$ acts on $\mathrm{ch}_i$ by multiplication by $k^i$.
2. Raising mod-$m$ roots of unity to the $k$-th power acts on $H_{\mathrm{cont}}^n(G_F,
   \mu_m^{\otimes i})$ by $k^i$.
3. On $p$-adic cyclotomic twists `cyclotomicTwistRep p F A`, weight $k \cdot i$ acts as the
   $k$-th power of the weight-$i$ action. -/
theorem souleAdamsEigenweightEquivariance (p : ℕ) [Fact p.Prime] {F A : Type*} [Field F]
    [CommRing A] [Algebra ℤ_[p] A] {r m n i k : ℕ} (hfac : IsUnit ((i.factorial : ℕ) : A))
    (x : Fin r → A) (c : continuousCohomology n (modMTateTwistRep F m i))
    (σ : Field.absoluteGaloisGroup F) (a : A) :
    souleChernCharacter hfac
        (fun j : Fin r ↦ AlgebraicTopology.chernClass (fun s ↦ (k : A) * x s) (j.val + 1)) =
      (k : A) ^ i *
        souleChernCharacter hfac (fun j : Fin r ↦ AlgebraicTopology.chernClass x (j.val + 1)) ∧
      TauCeti.ContinuousCohomology.coeffMap (modMTateTwistPowerEndo F m i k) n c = (k ^ i) • c ∧
      cyclotomicTwistRep p F A (k * i : ℤ) σ a =
        ((cyclotomicTwistRep p F A (i : ℤ) σ) ^ k) a := by
  refine ⟨souleChernCharacter_adamsScale hfac x, modMTateTwistPowerEndo_coeffMap F m i n k c, ?_⟩
  have hpow :
      algebraMap ℤ_[p] A ((TauCeti.localCyclotomicCharacter p F σ ^ (k * i : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) =
        (algebraMap ℤ_[p] A
          ((TauCeti.localCyclotomicCharacter p F σ ^ (i : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) ^ k := by
    rw [mul_comm (k : ℤ) (i : ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  rw [cyclotomicTwistRep_apply, hpow]
  clear hpow
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ← ih, mul_assoc]
    rfl

end AdamsEigenweightsAndCyclotomic

/-! ### 4. Number-Field $S$-Unit Kummer Exactness and Selmer Rank Bounds -/

section SUnitKummerBounds

/-- Kernel of `souleUnramifiedSUnitChern`: an $S$-unit $u \in \mathcal{O}_{K, S}^\times$ maps to
$0$ in $H_{\mathrm{unr}, S}^1(G_K, \mu_m)$ iff $u$ is an $m$-th power in
$\mathcal{O}_{K, S}^\times$. -/
theorem souleSUnitKummerKer {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal) :
    (souleUnramifiedSUnitChern τ S m hmK hS).ker =
      (powMonoidHom m : S.unit K →* S.unit K).range := by
  ext u
  rw [MonoidHom.mem_ker]
  refine ⟨fun hu ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hk1 : TauCeti.kummerMap K m hmK (u : Kˣ) = 1 := by
      have hsub := congrArg Multiplicative.toAdd hu
      rw [souleUnramifiedSUnitChern_apply, toAdd_one] at hsub
      exact Multiplicative.toAdd.injective (congrArg Subtype.val hsub)
    obtain ⟨a, ha⟩ := (TauCeti.kummerMap_eq_one_iff (K := K) (n := m) hmK (u : Kˣ)).mp hk1
    have hsel : IsDedekindDomain.selmerGroup.fromSUnitLift K S m (QuotientGroup.mk u) = 1 := by
      rw [IsDedekindDomain.selmerGroup.fromSUnitLift_mk]
      apply Subtype.ext
      rw [IsDedekindDomain.selmerGroup.coe_fromSUnit]
      change (QuotientGroup.mk (u : Kˣ) : Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨a, ha⟩
    have hinj := IsDedekindDomain.selmerGroup.fromSUnitLift_injective
      (R := NumberField.RingOfIntegers K) (K := K) (S := S) (n := m)
    have hq :
        (QuotientGroup.mk u : S.unit K ⧸ (powMonoidHom m : S.unit K →* S.unit K).range) = 1 :=
      hinj (hsel.trans (map_one _).symm)
    rwa [QuotientGroup.eq_one_iff] at hq
  · subst hw
    apply Multiplicative.toAdd.injective
    rw [souleUnramifiedSUnitChern_apply, toAdd_one]
    apply Subtype.ext
    rw [powMonoidHom_apply]
    change Multiplicative.toAdd (TauCeti.kummerMap K m hmK ((w ^ m : S.unit K) : Kˣ)) = 0
    rw [Subgroup.coe_pow]
    have h1 : TauCeti.kummerMap K m hmK (((w : S.unit K) : Kˣ) ^ m) = 1 :=
      (TauCeti.kummerMap_eq_one_iff (K := K) (n := m) hmK _).mpr ⟨(w : Kˣ), rfl⟩
    exact (congrArg Multiplicative.toAdd h1).trans toAdd_one

/-- When $S$ generates $\mathrm{Cl}(\mathcal{O}_K)$, `souleUnramifiedSUnitChern` is surjective onto
$H_{\mathrm{unr}, S}^1(G_K, \mu_m)$. -/
theorem souleSUnitKummerSurjective {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal)
    (hgen : Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) = ⊤) :
    Function.Surjective (souleUnramifiedSUnitChern τ S m hmK hS) := by
  intro y
  let c := (Multiplicative.toAdd y).1
  have hc : c ∈ TauCeti.unramifiedOutsideKummerCohomology τ S m := (Multiplicative.toAdd y).2
  rw [TauCeti.mem_unramifiedOutsideKummerCohomology_iff_exists hmK hS] at hc
  obtain ⟨a, ha_sel, ha_k⟩ := hc
  obtain ⟨u, hu⟩ := IsDedekindDomain.selmerGroup.fromSUnit_surjective (K := K) (S := S) (n := m)
    hgen ⟨QuotientGroup.mk a, ha_sel⟩
  have hmk : (QuotientGroup.mk (u : Kˣ) : Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range) =
      QuotientGroup.mk a := by
    rw [← IsDedekindDomain.selmerGroup.coe_fromSUnit (R := NumberField.RingOfIntegers K) K S m u,
      hu]
  rw [QuotientGroup.eq] at hmk
  obtain ⟨b, hb⟩ := hmk
  have hkdiff : TauCeti.kummerMap K m hmK ((u : Kˣ)⁻¹ * a) = 1 := by
    rw [← hb]
    exact (TauCeti.kummerMap_eq_one_iff (K := K) (n := m) hmK (b ^ m)).mpr ⟨b, rfl⟩
  have hku : TauCeti.kummerMap K m hmK (u : Kˣ) = TauCeti.kummerMap K m hmK a := by
    rw [map_mul, map_inv, inv_mul_eq_one] at hkdiff
    exact hkdiff
  refine ⟨u, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [souleUnramifiedSUnitChern_apply]
  apply Subtype.ext
  exact (congrArg Multiplicative.toAdd hku).trans ha_k

/-- **$S$-unit finiteness and Selmer bound** for a number field $K$, finite set of finite places
$S$, and $m$ invertible outside $S$. -/
theorem souleSUnitRankBound {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hSf : S.Finite) (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal) :
    Finite (S.unit K ⧸ (powMonoidHom m : S.unit K →* S.unit K).range) ∧
      Finite (TauCeti.unramifiedOutsideKummerCohomology τ S m) ∧
      (Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) = ⊤ →
        Function.Surjective (souleUnramifiedSUnitChern τ S m hmK hS)) := by
  have hfin : Finite (TauCeti.unramifiedOutsideKummerCohomology τ S m) :=
    TauCeti.finite_unramifiedOutsideKummerCohomology hSf hmK
  refine ⟨?_, hfin, fun hgen ↦ souleSUnitKummerSurjective τ S m hmK hS hgen⟩
  let φ : S.unit K ⧸ (powMonoidHom m : S.unit K →* S.unit K).range →*
      Multiplicative (TauCeti.unramifiedOutsideKummerCohomology τ S m) :=
    QuotientGroup.lift _ (souleUnramifiedSUnitChern τ S m hmK hS)
      (by rw [souleSUnitKummerKer])
  have hinj : Function.Injective φ :=
    (QuotientGroup.injective_lift_iff _ _ _).mpr (souleSUnitKummerKer τ S m hmK hS).symm
  exact Finite.of_injective φ hinj

end SUnitKummerBounds

/-! ### 5. Encapsulated Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem souleChernCharacter_rat_nontrivial :
    let hfac : IsUnit ((Nat.factorial 2 : ℕ) : ℚ) := by norm_num
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    souleChernCharacter hfac (![1, -1] : Fin 2 → ℚ) = 3 / 2 ∧
      ((2 : ℕ) : ℤ) ≠ 0 ∧
      souleK1ChernClass ℚ 2 (by norm_num) (TauCeti.AlgebraicK1.ofUnits ℚ (-1)) ≠ 1 ∧
      IsUnit (((2 * 2).factorial : ℕ) : ℤ_[5]) ∧
      Nonempty (ℤ_[5] ⊗[ℤ] (ZMod 4 × ℤ) ≃ₗ[ℤ_[5]] ℤ_[5] ⊗[ℤ] ℤ) ∧
      ¬ Nonempty ((cyclotomicTwistRep 5 ℚ ℤ_[5] 2).Equiv (cyclotomicTwistRep 5 ℚ ℤ_[5] 1)) := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, (souleLowDegreeSystemCompat ℤ ℚ 2 (by norm_num)).1, souleStableMaps_rat_witness.2.1,
    isUnit_two_mul_factorial_padicInt 5 (by decide),
    souleModSerreTorsionEquiv 5 ℤ_[5] (by decide) (by decide)
      (AddCommGroup.isModSouleSerreEquiv_prod_zmod_four_int 2), ?_⟩
  · have hmul : ((Nat.factorial 2 : ℕ) : ℚ) *
        souleChernCharacter (by norm_num : IsUnit ((Nat.factorial 2 : ℕ) : ℚ))
          (![1, -1] : Fin 2 → ℚ) = 3 := by
      rw [factorial_mul_souleChernCharacter, souleFactorialNewtonPoly_def,
        TauCeti.map_newtonMvPolynomial, TauCeti.newtonMvPolynomial_two_right]
      simp
      norm_num
    change (2 : ℚ) * souleChernCharacter _ ![1, -1] = 3 at hmul
    linarith
  · rintro ⟨e⟩
    have hsurj : Function.Surjective (TauCeti.localCyclotomicCharacter 5 ℚ) :=
      TauCeti.localCyclotomicCharacter_surjective_of_irreducible fun n ↦
        Polynomial.cyclotomic.irreducible_rat (pow_pos (by decide) n)
    obtain ⟨σ, hσ⟩ := hsurj (-1 : ℤ_[5]ˣ)
    have hinter :
        e (cyclotomicTwistRep 5 ℚ ℤ_[5] 2 σ 1) = cyclotomicTwistRep 5 ℚ ℤ_[5] 1 σ (e 1) :=
      LinearMap.congr_fun (e.isIntertwining' σ) 1
    have h1 : cyclotomicTwistRep 5 ℚ ℤ_[5] 2 σ (1 : ℤ_[5]) = 1 := by
      rw [cyclotomicTwistRep_apply, hσ]
      change (((-1 : ℤ_[5]ˣ) ^ (2 : ℤ) : ℤ_[5]ˣ) : ℤ_[5]) * 1 = 1
      norm_num
    have h2 : cyclotomicTwistRep 5 ℚ ℤ_[5] 1 σ (e 1) = -(e 1) := by
      rw [cyclotomicTwistRep_apply, hσ, zpow_one]
      change (((-1 : ℤ_[5]ˣ) : ℤ_[5])) * e 1 = -(e 1)
      simp
    rw [h1, h2] at hinter
    have h2e : (2 : ℤ_[5]) * e 1 = 0 := by
      have : e 1 + e 1 = 0 := eq_neg_iff_add_eq_zero.mp hinter
      rwa [← two_mul] at this
    have h2u : IsUnit (2 : ℤ_[5]) := (isUnit_natCast_padicInt_iff_not_dvd 5 2).mpr (by decide)
    have he0 : e 1 = 0 := h2u.mul_left_cancel (h2e.trans (mul_zero _).symm)
    have h10 : (1 : ℤ_[5]) = 0 := e.toLinearEquiv.injective (he0.trans (map_zero e).symm)
    exact one_ne_zero h10

private theorem souleChernCharacter_charP_sharpness (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (p : RatFunc (ZMod p)) ∧
      Subsingleton (continuousCohomology 1 (modMTateTwistRep (RatFunc (ZMod p)) p 1)) :=
  ⟨(subsingleton_modMTateTwistCohomology_charP p).1,
    (subsingleton_modMTateTwistCohomology_charP p).2⟩

private theorem souleChernCharacter_todd_and_padic3_sharpness :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ¬ IsUnit ((Nat.toddDenominator 2 : ℕ) : ℤ) ∧
      ¬ IsUnit (((2 * 2).factorial : ℕ) : ℤ_[3]) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨Nat.not_isUnit_toddDenominator_int (by decide), ?_⟩
  rw [isUnit_natCast_padicInt_iff_not_dvd]
  decide

end Witnesses

end PaperLib.NumberTheory.SouleEtaleChernMultiplicativity
