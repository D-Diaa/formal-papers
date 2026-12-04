/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg.MilnorSymbol
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.KummerCoboundary
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.CupSteinberg
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.TameCompatibility

import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Tate's Continuous Galois Symbol on Milnor $K_2$ and Local Tame Compatibility

For a field $F$ and an integer $m$ invertible in $F$ (in particular $m = p^n$ for a prime
$p \ne \mathrm{char}(F)$), Tate's cup-product Steinberg theorem shows that the continuous Kummer
cup pairing $(a, b) \mapsto \delta_{F, m}(a) \smile \delta_{F, m}(b)$ in
$H^2(G_F, \mu_m^{\otimes 2})$ is an additive Steinberg map annihilated by $m$. By the universal
property of Milnor's second $K$-group $K_2^{\mathrm{M}}(F)$ and its mod-$m$ quotient
$K_2^{\mathrm{M}}(F)/m$, it descends canonically to the **Tate continuous Galois symbol**
`TateGaloisSymbol.galoisSymbol : MilnorK2Mod F m →+ H²(G_F, μ_m^{⊗ 2})` and its prime-power
specialization `TateGaloisSymbol.tateSymbol` (Tate 1976, Theorem 2.1, Weibel 2013, Ch. III.6, and
Milnor 1971, §§11–12), proved unconditionally under standard Lean axioms.

## Main declarations

* **Induced Tate continuous Galois symbol**:
  `TateGaloisSymbol.isSteinbergMap_kummerCup`, `TateGaloisSymbol.isSteinbergMap_primePowKummerCup`,
  `TateGaloisSymbol.galoisSymbolRaw`, `TateGaloisSymbol.galoisSymbol`,
  `TateGaloisSymbol.tateSymbol`, `TateGaloisSymbol.tateSymbol_symbol`,
  `TateGaloisSymbol.tateSymbol_comp_mk`, `TateGaloisSymbol.nsmul_tateSymbol_eq_zero`,
  `TateGaloisSymbol.tateSymbol_norm_eq_zero`, `TateGaloisSymbol.tateSymbol_eq_zero_of_isAlgClosed`,
  `TateGaloisSymbol.tateSymbol_eq_zero_of_finite`.
* **Primitive-root contraction & Brauer $p^n$-torsion symbol**:
  `TateGaloisSymbol.untwistedGaloisSymbol`, `TateGaloisSymbol.brauerGaloisSymbol`,
  `TateGaloisSymbol.brauerTateSymbol`, `TateGaloisSymbol.brauerTateSymbol_symbol`,
  `TateGaloisSymbol.ker_brauerTateSymbol`,
  `TateGaloisSymbol.tateSymbol_symbol_eq_zero_iff_kummerBrauerClass_eq_zero`,
  `TateGaloisSymbol.tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one`.
* **Local tame descent & commuting tame-compatibility diagram away from $p$**:
  `TateGaloisSymbol.isMulSteinbergMap_localTameSymbol`, `TateGaloisSymbol.localMilnorTameSymbol`,
  `TateGaloisSymbol.localMilnorTameMod`, `TateGaloisSymbol.normResidueSymbol_eq_one_of_add_eq_one`,
  `TateGaloisSymbol.localNormResidueMilnorHom`,
  `TateGaloisSymbol.residueRootsHom_localNormResidueMilnorHom_mk`,
  `TateGaloisSymbol.residueRootsHom_localNormResidueMilnorHom`,
  `TateGaloisSymbol.localNormResidueMilnorHom_eq_zero_iff`,
  `TateGaloisSymbol.localNormResidueQuotientEquiv`, `TateGaloisSymbol.localHilbertMilnorHom`,
  `TateGaloisSymbol.coe_toMul_localHilbertMilnorHom_mk_eq_quadraticChar`.
* **Classical witnesses & sharpness counterexamples**:
  `TateGaloisSymbol.tateSymbol_real_neg_one_neg_one_ne_zero`,
  `TateGaloisSymbol.milnorK2Mod_real_two_symbol_neg_one_ne_zero`,
  `TateGaloisSymbol.milnorK2_real_symbol_neg_one_ne_zero`,
  `TateGaloisSymbol.padicThree_milnor_tame_nontrivial`,
  `TateGaloisSymbol.subsingleton_H2_muTensorTwo_ratFunc`,
  `TateGaloisSymbol.padicTwo_wild_unit_unit_milnor_counterexample`,
  `TateGaloisSymbol.padicTwo_not_exists_tame_factorization_tateSymbol`.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter III.6.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press, 1971, Sections 11–12.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter XIV,
  Sections 2–3.
-/

public section

noncomputable section

open scoped TensorProduct

namespace PaperLib.TateGaloisSymbol

open PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg

open TauCeti TauCeti.ClassFieldTheory IsLocalRing ValuativeRel IntermediateField Polynomial

universe u v

/-! ### 1. Induced Tate Continuous Galois Symbol on Milnor $K_2$ and $K_2^{\mathrm{M}}(F)/p^n$ -/

section GaloisSymbol

/-- **Tate's Kummer cup pairing is an additive Steinberg map**: for an exponent `m` invertible in
`F`, `TateCupSteinberg.kummerCup F m hm` is bimultiplicative and vanishes on pairs summing to `1`
in `F`. -/
theorem isSteinbergMap_kummerCup (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorK2.IsSteinbergMap (TateCupSteinberg.kummerCup F m hm) :=
  ⟨TateCupSteinberg.kummerCup_mul_left F m hm,
    TateCupSteinberg.kummerCup_mul_right F m hm,
    fun _ _ hab ↦ TateCupSteinberg.kummerCup_eq_zero_of_add_eq_one F m hm hab⟩

/-- **Prime-power Kummer cup pairing is an additive Steinberg map** whenever `ringChar F ≠ p`. -/
theorem isSteinbergMap_primePowKummerCup (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) :
    MilnorK2.IsSteinbergMap (TateCupSteinberg.primePowKummerCup F p n hp hchar) :=
  isSteinbergMap_kummerCup F (p ^ n) (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar)

/-- **Unreduced Tate continuous Galois symbol** `K₂ᴹ(F) →+ H²(G_F, μ_m^{⊗ 2})` obtained by lifting
`TateCupSteinberg.kummerCup` via `MilnorK2.lift`. -/
@[expose]
def galoisSymbolRaw (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorK2 F →+
      ContCohomology.H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) :=
  MilnorK2.lift (TateCupSteinberg.kummerCup F m hm) (isSteinbergMap_kummerCup F m hm)

/-- Definitional equality for `TateGaloisSymbol.galoisSymbolRaw`. -/
theorem galoisSymbolRaw_def (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    galoisSymbolRaw F m hm =
      MilnorK2.lift (TateCupSteinberg.kummerCup F m hm) (isSteinbergMap_kummerCup F m hm) :=
  rfl

/-- Evaluating `galoisSymbolRaw` on a Steinberg symbol `{a, b}` recovers `kummerCup F m hm a b`. -/
@[simp]
theorem galoisSymbolRaw_symbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a b : Fˣ) :
    galoisSymbolRaw F m hm (MilnorK2.symbol a b) = TateCupSteinberg.kummerCup F m hm a b := by
  rw [galoisSymbolRaw_def, MilnorK2.lift_symbol]

/-- Evaluating `galoisSymbolRaw` on `{a, b}` equals the continuous cup product of the Kummer
connecting coboundaries of `a` and `b`. -/
theorem galoisSymbolRaw_symbol_eq_cupClasses_coboundary (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbolRaw F m hm (MilnorK2.symbol a b) =
      TateCupSteinberg.cupClasses F m
        (KummerGalois.coboundary F m hm (Additive.ofMul a))
        (KummerGalois.coboundary F m hm (Additive.ofMul b)) := by
  rw [galoisSymbolRaw_symbol, TateCupSteinberg.kummerCup_def]
  rw [KummerGalois.coboundary_apply, KummerGalois.coboundary_apply, toMul_ofMul, toMul_ofMul]

/-- Every value of `galoisSymbolRaw F m hm` is annihilated by `m`. -/
theorem nsmul_galoisSymbolRaw_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (x : MilnorK2 F) :
    m • galoisSymbolRaw F m hm x = 0 :=
  TateCupSteinberg.nsmul_H2_eq_zero F m (galoisSymbolRaw F m hm x)

/-- **Mod-`m` induced Tate continuous Galois symbol**
`h_{F, m} : K₂ᴹ(F)/m →+ H²(G_F, μ_m^{⊗ 2})` (Tate 1976, Theorem 2.1 and Weibel, Theorem III.6.3). -/
@[expose]
def galoisSymbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorK2Mod F m →+
      ContCohomology.H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) :=
  MilnorK2Mod.lift m (TateCupSteinberg.kummerCup F m hm) (isSteinbergMap_kummerCup F m hm)
    (TateCupSteinberg.nsmul_kummerCup_eq_zero F m hm)

/-- Definitional equality for `TateGaloisSymbol.galoisSymbol`. -/
theorem galoisSymbol_def (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    galoisSymbol F m hm =
      MilnorK2Mod.lift m (TateCupSteinberg.kummerCup F m hm) (isSteinbergMap_kummerCup F m hm)
        (TateCupSteinberg.nsmul_kummerCup_eq_zero F m hm) :=
  rfl

/-- Factorization of `galoisSymbolRaw` through `MilnorK2Mod.mk` and `galoisSymbol`. -/
@[simp]
theorem galoisSymbol_mk (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (x : MilnorK2 F) :
    galoisSymbol F m hm (MilnorK2Mod.mk F m x) = galoisSymbolRaw F m hm x := by
  rw [galoisSymbol_def, galoisSymbolRaw_def, MilnorK2Mod.lift_mk]

/-- Bundled homomorphism factorization `(galoisSymbol F m hm).comp (MilnorK2Mod.mk F m) =
galoisSymbolRaw F m hm`. -/
theorem galoisSymbol_comp_mk (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    (galoisSymbol F m hm).comp (MilnorK2Mod.mk F m) = galoisSymbolRaw F m hm := by
  ext x
  exact galoisSymbol_mk F m hm x

/-- Evaluating `galoisSymbol F m hm` on a mod-`m` symbol `{a, b}_m` recovers `kummerCup`. -/
@[simp]
theorem galoisSymbol_symbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbol F m hm (MilnorK2Mod.symbol m a b) = TateCupSteinberg.kummerCup F m hm a b := by
  rw [galoisSymbol_def, MilnorK2Mod.lift_symbol]

/-- Evaluating `galoisSymbol F m hm` on `{a, b}_m` equals the cup product of Kummer coboundaries. -/
theorem galoisSymbol_symbol_eq_cupClasses_coboundary (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbol F m hm (MilnorK2Mod.symbol m a b) =
      TateCupSteinberg.cupClasses F m
        (KummerGalois.coboundary F m hm (Additive.ofMul a))
        (KummerGalois.coboundary F m hm (Additive.ofMul b)) := by
  rw [galoisSymbol_symbol, TateCupSteinberg.kummerCup_def]
  rw [KummerGalois.coboundary_apply, KummerGalois.coboundary_apply, toMul_ofMul, toMul_ofMul]

/-- Uniqueness of `galoisSymbol F m hm` among homomorphisms out of `MilnorK2Mod F m` matching
`kummerCup` on mod-`m` Steinberg symbols. -/
theorem galoisSymbol_unique (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (f : MilnorK2Mod F m →+
      ContCohomology.H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m))
    (hf : ∀ a b : Fˣ, f (MilnorK2Mod.symbol m a b) = TateCupSteinberg.kummerCup F m hm a b) :
    f = galoisSymbol F m hm := by
  rw [galoisSymbol_def]
  exact MilnorK2Mod.lift_unique m (TateCupSteinberg.kummerCup F m hm)
    (isSteinbergMap_kummerCup F m hm) (TateCupSteinberg.nsmul_kummerCup_eq_zero F m hm) f hf

/-- Every value of `galoisSymbol F m hm` is `m`-torsion. -/
theorem nsmul_galoisSymbol_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (z : MilnorK2Mod F m) :
    m • galoisSymbol F m hm z = 0 :=
  TateCupSteinberg.nsmul_H2_eq_zero F m (galoisSymbol F m hm z)

/-- **Norm vanishing for `galoisSymbol`**: if `a = β ^ m` in a finite extension `L/F` equipped with
an `F`-embedding `σ : L →ₐ[F] SeparableClosure F`, then `galoisSymbol` vanishes on
`{a, N_{L/F}(c)}_m` for every `c ∈ Lˣ`. -/
theorem galoisSymbol_norm_eq_zero (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {L : Type v} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ m = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    galoisSymbol F m hm (MilnorK2Mod.symbol m a (TauCeti.Algebra.normUnits F c)) = 0 := by
  rw [galoisSymbol_symbol]
  exact TateCupSteinberg.kummerCup_normUnits_eq_zero F m hm σ hβ c

/-- **Prime-power Tate continuous Galois symbol**
`h_{F, p^n} : K₂ᴹ(F)/p^n →+ H²(G_F, μ_{p^n}^{⊗ 2})` for `p` prime with `ringChar F ≠ p`. -/
@[expose]
def tateSymbol (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime) (hchar : ringChar F ≠ p) :
    MilnorK2Mod F (p ^ n) →+
      ContCohomology.H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F (p ^ n)) :=
  galoisSymbol F (p ^ n) (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar)

/-- Definitional equality for `TateGaloisSymbol.tateSymbol`. -/
theorem tateSymbol_def (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime) (hchar : ringChar F ≠ p) :
    tateSymbol F p n hp hchar =
      galoisSymbol F (p ^ n) (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) :=
  rfl

/-- Pointwise factorization of `galoisSymbolRaw` through `MilnorK2Mod.mk` and `tateSymbol`. -/
@[simp]
theorem tateSymbol_mk (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime) (hchar : ringChar F ≠ p)
    (x : MilnorK2 F) :
    tateSymbol F p n hp hchar (MilnorK2Mod.mk F (p ^ n) x) =
      galoisSymbolRaw F (p ^ n)
        (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) x := by
  rw [tateSymbol_def, galoisSymbol_mk]

/-- **Factorization of `tateSymbol`** with `MilnorK2Mod.mk`:
`(tateSymbol F p n hp hchar).comp (MilnorK2Mod.mk F (p ^ n)) = galoisSymbolRaw ...`. -/
theorem tateSymbol_comp_mk (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) :
    (tateSymbol F p n hp hchar).comp (MilnorK2Mod.mk F (p ^ n)) =
      galoisSymbolRaw F (p ^ n) (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) :=
  galoisSymbol_comp_mk F (p ^ n) (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar)

/-- Evaluating `tateSymbol` on `{a, b}_{p^n}` yields `primePowKummerCup F p n hp hchar a b`. -/
theorem tateSymbol_symbol_eq_primePowKummerCup (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    tateSymbol F p n hp hchar (MilnorK2Mod.symbol (p ^ n) a b) =
      TateCupSteinberg.primePowKummerCup F p n hp hchar a b := by
  rw [tateSymbol_def, galoisSymbol_symbol, TateCupSteinberg.primePowKummerCup_def]

/-- **Cup-of-Kummer-coboundaries formula for `tateSymbol`**: on every mod-`p^n` Steinberg symbol
`{a, b}_{p^n}`, `tateSymbol` evaluates to `δ_{F, p^n}(a) ⌣ δ_{F, p^n}(b)`. -/
@[simp]
theorem tateSymbol_symbol (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (a b : Fˣ) :
    tateSymbol F p n hp hchar (MilnorK2Mod.symbol (p ^ n) a b) =
      TateCupSteinberg.cupClasses F (p ^ n)
        (KummerGalois.primePowCoboundary F p n hp hchar a)
        (KummerGalois.primePowCoboundary F p n hp hchar b) := by
  rw [tateSymbol_def, galoisSymbol_symbol_eq_cupClasses_coboundary]
  rw [KummerGalois.primePowCoboundary_eq_coboundary, KummerGalois.primePowCoboundary_eq_coboundary]

/-- **`p ^ n`-torsion of `tateSymbol`**: `(p ^ n) • tateSymbol F p n hp hchar z = 0`. -/
theorem nsmul_tateSymbol_eq_zero (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (z : MilnorK2Mod F (p ^ n)) :
    (p ^ n) • tateSymbol F p n hp hchar z = 0 :=
  nsmul_galoisSymbol_eq_zero F (p ^ n)
    (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) z

/-- At level `n = 0` (`p ^ 0 = 1`), `tateSymbol` vanishes identically. -/
theorem tateSymbol_zero_level (F : Type u) [Field F] (p : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (z : MilnorK2Mod F (p ^ 0)) :
    tateSymbol F p 0 hp hchar z = 0 := by
  simpa only [pow_zero, one_smul] using nsmul_tateSymbol_eq_zero F p 0 hp hchar z

/-- **Norm vanishing for `tateSymbol`**: if `a = β ^ (p ^ n)` in a finite extension `L/F` equipped
with an `F`-embedding `σ : L →ₐ[F] SeparableClosure F`, then `tateSymbol` vanishes on
`{a, N_{L/F}(c)}_{p^n}` for every `c ∈ Lˣ`. -/
theorem tateSymbol_norm_eq_zero (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) {L : Type v} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ (p ^ n) = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    tateSymbol F p n hp hchar (MilnorK2Mod.symbol (p ^ n) a (TauCeti.Algebra.normUnits F c)) = 0 :=
  galoisSymbol_norm_eq_zero F (p ^ n)
    (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) σ hβ c

private lemma pos_of_isUnit_natCast {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    0 < m := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, Nat.cast_zero] at hm
  exact not_isUnit_zero hm

/-- **Automatic vanishing over algebraically closed fields**: `galoisSymbol F m hm` vanishes
identically when `F` is algebraically closed. -/
@[simp]
theorem galoisSymbol_eq_zero_of_isAlgClosed (F : Type u) [Field F] [IsAlgClosed F] (m : ℕ)
    (hm : IsUnit (m : F)) (z : MilnorK2Mod F m) :
    galoisSymbol F m hm z = 0 := by
  have hsub : Subsingleton (MilnorK2Mod F m) :=
    MilnorK2Mod.subsingleton_of_isAlgClosed F (pos_of_isUnit_natCast hm)
  rw [hsub.elim z 0, map_zero]

/-- **Automatic vanishing of `tateSymbol` over algebraically closed fields**. -/
@[simp]
theorem tateSymbol_eq_zero_of_isAlgClosed (F : Type u) [Field F] [IsAlgClosed F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (z : MilnorK2Mod F (p ^ n)) :
    tateSymbol F p n hp hchar z = 0 :=
  galoisSymbol_eq_zero_of_isAlgClosed F (p ^ n)
    (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) z

/-- Over a finite field `F`, `MilnorK2Mod F m` is a subsingleton because `MilnorK2 F` is a
subsingleton. -/
theorem subsingleton_milnorK2Mod_of_finite (F : Type u) [Field F] [Finite F] (m : ℕ) :
    Subsingleton (MilnorK2Mod F m) :=
  (MilnorK2Mod.mk_surjective F m).subsingleton

/-- **Automatic vanishing of `galoisSymbolRaw` over finite fields**. -/
@[simp]
theorem galoisSymbolRaw_eq_zero_of_finite (F : Type u) [Field F] [Finite F] (m : ℕ)
    (hm : IsUnit (m : F)) (x : MilnorK2 F) :
    galoisSymbolRaw F m hm x = 0 := by
  rw [(MilnorK2.subsingleton_of_finite F).elim x 0, map_zero]

/-- **Automatic vanishing of `galoisSymbol` over finite fields**. -/
@[simp]
theorem galoisSymbol_eq_zero_of_finite (F : Type u) [Field F] [Finite F] (m : ℕ)
    (hm : IsUnit (m : F)) (z : MilnorK2Mod F m) :
    galoisSymbol F m hm z = 0 := by
  rw [(subsingleton_milnorK2Mod_of_finite F m).elim z 0, map_zero]

/-- **Automatic vanishing of `tateSymbol` over finite fields**. -/
@[simp]
theorem tateSymbol_eq_zero_of_finite (F : Type u) [Field F] [Finite F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (z : MilnorK2Mod F (p ^ n)) :
    tateSymbol F p n hp hchar z = 0 :=
  galoisSymbol_eq_zero_of_finite F (p ^ n)
    (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) z

end GaloisSymbol

/-! ### 2. Primitive-Root Contraction & Brauer $p^n$-Torsion Symbol -/

section BrauerSymbol

/-- **Untwisted `μ_m`-valued Galois symbol** obtained by composing `galoisSymbol F m hm` with
`TateCupSteinberg.zetaContractionH2 ζ hζ` when `F` contains a primitive `m`-th root of unity `ζ`. -/
@[expose]
def untwistedGaloisSymbol (F : Type u) [Field F] (m : ℕ) [NeZero m] (hm : IsUnit (m : F))
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    MilnorK2Mod F m →+ ContCohomology.H2 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  (TateCupSteinberg.zetaContractionH2 ζ hζ).comp (galoisSymbol F m hm)

/-- Pointwise evaluation of `untwistedGaloisSymbol`. -/
theorem untwistedGaloisSymbol_apply (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (ζ : F) (hζ : IsPrimitiveRoot ζ m) (z : MilnorK2Mod F m) :
    untwistedGaloisSymbol F m hm ζ hζ z =
      TateCupSteinberg.zetaContractionH2 ζ hζ (galoisSymbol F m hm z) :=
  rfl

/-- **Brauer-valued Galois symbol homomorphism** `K₂ᴹ(F)/m →+ Br F` attached to a primitive `m`-th
root of unity `ζ ∈ F`, composing `untwistedGaloisSymbol` with `muNRepH2Equiv` and `h2MuToBr`. -/
@[expose]
def brauerGaloisSymbol (F : Type u) [Field F] (m : ℕ) [NeZero m] (hm : IsUnit (m : F))
    (ζ : F) (hζ : IsPrimitiveRoot ζ m) :
    MilnorK2Mod F m →+ TauCeti.ClassFieldTheory.Br F :=
  (TauCeti.ClassFieldTheory.h2MuToBr m F).comp
    ((TauCeti.ClassFieldTheory.muNRepH2Equiv m F).toAddMonoidHom.comp
      (untwistedGaloisSymbol F m hm ζ hζ))

/-- Pointwise evaluation of `brauerGaloisSymbol`. -/
theorem brauerGaloisSymbol_apply (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (ζ : F) (hζ : IsPrimitiveRoot ζ m) (z : MilnorK2Mod F m) :
    brauerGaloisSymbol F m hm ζ hζ z =
      TauCeti.ClassFieldTheory.h2MuToBr m F
        (TauCeti.ClassFieldTheory.muNRepH2Equiv m F
          (TateCupSteinberg.zetaContractionH2 ζ hζ (galoisSymbol F m hm z))) :=
  rfl

/-- **Exact symbol evaluation of `brauerGaloisSymbol`** to
`TauCeti.ClassFieldTheory.kummerBrauerClass`. -/
@[simp]
theorem brauerGaloisSymbol_symbol (F : Type u) [Field F] (m : ℕ) [NeZero m]
    (hm : IsUnit (m : F)) (ζ : F) (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    brauerGaloisSymbol F m hm ζ hζ (MilnorK2Mod.symbol m a b) =
      TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b := by
  rw [brauerGaloisSymbol_apply, galoisSymbol_symbol]
  exact TateCupSteinberg.h2MuToBr_zetaContractionH2_kummerCup ζ hζ hm a b

/-- On the entire quotient `MilnorK2Mod F m`, `galoisSymbol` and `brauerGaloisSymbol` have identical
zero sets because both `zetaContractionH2Equiv` and `h2MuToBr` are injective. -/
theorem galoisSymbol_eq_zero_iff_brauerGaloisSymbol_eq_zero (F : Type u) [Field F] (m : ℕ)
    [NeZero m] (hm : IsUnit (m : F)) (ζ : F) (hζ : IsPrimitiveRoot ζ m) (z : MilnorK2Mod F m) :
    galoisSymbol F m hm z = 0 ↔ brauerGaloisSymbol F m hm ζ hζ z = 0 := by
  rw [brauerGaloisSymbol_apply]
  rw [map_eq_zero_iff _ (TauCeti.ClassFieldTheory.h2MuToBr_injective m F hm)]
  rw [AddEquiv.map_eq_zero_iff]
  rw [← TateCupSteinberg.zetaContractionH2Equiv_apply, AddEquiv.map_eq_zero_iff]

/-- **Prime-power Brauer-valued Tate Galois symbol** `K₂ᴹ(F)/p^n →+ Br F` when `F` contains a
primitive `p ^ n`-th root of unity `ζ`. -/
@[expose]
def brauerTateSymbol (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime) (hchar : ringChar F ≠ p)
    (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    MilnorK2Mod F (p ^ n) →+ TauCeti.ClassFieldTheory.Br F :=
  have _ : NeZero (p ^ n) := KummerGalois.neZero_prime_pow hp n
  brauerGaloisSymbol F (p ^ n) (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) ζ hζ

/-- Definitional equality for `brauerTateSymbol` when `[NeZero (p ^ n)]` is in scope. -/
theorem brauerTateSymbol_def (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime) [NeZero (p ^ n)]
    (hchar : ringChar F ≠ p) (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    brauerTateSymbol F p n hp hchar ζ hζ =
      brauerGaloisSymbol F (p ^ n)
        (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) ζ hζ := by
  have hnez : ( ‹NeZero (p ^ n)› : NeZero (p ^ n)) = KummerGalois.neZero_prime_pow hp n :=
    Subsingleton.elim _ _
  subst hnez
  rfl

/-- **Exact symbol evaluation of `brauerTateSymbol`** to `kummerBrauerClass ζ hζ a b`. -/
@[simp]
theorem brauerTateSymbol_symbol (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime) [NeZero (p ^ n)]
    (hchar : ringChar F ≠ p) (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n)) (a b : Fˣ) :
    brauerTateSymbol F p n hp hchar ζ hζ (MilnorK2Mod.symbol (p ^ n) a b) =
      TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b := by
  rw [brauerTateSymbol_def, brauerGaloisSymbol_symbol]

/-- Every element in the image of `brauerTateSymbol` lies in the `p ^ n`-torsion of `Br F`. -/
theorem nsmul_brauerTateSymbol_eq_zero (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n))
    (z : MilnorK2Mod F (p ^ n)) :
    (p ^ n) • brauerTateSymbol F p n hp hchar ζ hζ z = 0 := by
  rw [← map_nsmul, MilnorK2Mod.nsmul_eq_zero, map_zero]

/-- **Global vanishing equivalence** between `tateSymbol` and `brauerTateSymbol` on all of
`MilnorK2Mod F (p ^ n)`. -/
theorem tateSymbol_eq_zero_iff_brauerTateSymbol_eq_zero (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n))
    (z : MilnorK2Mod F (p ^ n)) :
    tateSymbol F p n hp hchar z = 0 ↔ brauerTateSymbol F p n hp hchar ζ hζ z = 0 := by
  let _ : NeZero (p ^ n) := KummerGalois.neZero_prime_pow hp n
  rw [tateSymbol_def, brauerTateSymbol_def]
  exact galoisSymbol_eq_zero_iff_brauerGaloisSymbol_eq_zero F (p ^ n)
    (TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F n hp hchar) ζ hζ z

/-- Equality of kernels `(brauerTateSymbol ...).ker = (tateSymbol ...).ker`. -/
theorem ker_brauerTateSymbol (F : Type u) [Field F] (p n : ℕ) (hp : p.Prime)
    (hchar : ringChar F ≠ p) (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    (brauerTateSymbol F p n hp hchar ζ hζ).ker = (tateSymbol F p n hp hchar).ker := by
  ext z
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact (tateSymbol_eq_zero_iff_brauerTateSymbol_eq_zero F p n hp hchar ζ hζ z).symm

/-- `tateSymbol` is injective on `MilnorK2Mod F (p ^ n)` iff `brauerTateSymbol` is injective. -/
theorem tateSymbol_injective_iff_brauerTateSymbol_injective (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Function.Injective (tateSymbol F p n hp hchar) ↔
      Function.Injective (brauerTateSymbol F p n hp hchar ζ hζ) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← AddMonoidHom.ker_eq_bot_iff, ker_brauerTateSymbol]

/-- **Vanishing equivalence between `tateSymbol` on pure symbols and `kummerBrauerClass` in
`Br F`**. -/
theorem tateSymbol_symbol_eq_zero_iff_kummerBrauerClass_eq_zero (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) [NeZero (p ^ n)] (hchar : ringChar F ≠ p) (ζ : F)
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (a b : Fˣ) :
    tateSymbol F p n hp hchar (MilnorK2Mod.symbol (p ^ n) a b) = 0 ↔
      TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a b = 0 := by
  rw [tateSymbol_eq_zero_iff_brauerTateSymbol_eq_zero F p n hp hchar ζ hζ, brauerTateSymbol_symbol]

/-- **Quadratic Hilbert–conic criterion for `tateSymbol` at `p = 2, n = 1`**: over any field `F` of
characteristic `≠ 2`, `tateSymbol F 2 1 ... (MilnorK2Mod.symbol 2 a b) = 0` holds if and only if
the norm-equation Hilbert symbol `TauCeti.hilbertSymbol a b` equals `1`. -/
theorem tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one (F : Type) [Field F]
    (hchar : ringChar F ≠ 2) (a b : Fˣ) :
    tateSymbol F 2 1 Nat.prime_two hchar (MilnorK2Mod.symbol 2 a b) = 0 ↔
      TauCeti.hilbertSymbol a b = 1 := by
  by_cases hb_sq : IsSquare b
  · obtain ⟨c, rfl⟩ := hb_sq
    have hpow : c * c = c ^ 2 := (sq c).symm
    have hsym0 : MilnorK2Mod.symbol 2 a (c * c) = 0 := by
      rw [hpow, MilnorK2Mod.symbol_pow_self_right]
    have hhilb1 : TauCeti.hilbertSymbol a (c * c) = 1 :=
      TauCeti.hilbertSymbol_eq_one_of_isSquare_right a ⟨c, rfl⟩
    rw [hsym0, map_zero, hhilb1]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hm : IsUnit ((2 : ℕ) : F) := by
      simpa using TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne F 1 Nat.prime_two hchar
    have h2 : (2 : F) ≠ 0 := by simpa using hm.ne_zero
    let _ : Invertible (2 : F) := invertibleOfNonzero h2
    have hζ : IsPrimitiveRoot (-1 : F) 2 := TateTameCompat.isPrimitiveRoot_neg_one_two h2
    obtain ⟨s, hs⟩ :=
      IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (b : F)) two_pos
    have hint : IsIntegral F s := Algebra.IsIntegral.isIntegral s
    let _ : FiniteDimensional F F⟮s⟯ := adjoin.finiteDimensional hint
    have hs_gen : (AdjoinSimple.gen F s) ^ 2 = algebraMap F F⟮s⟯ (b : F) :=
      Subtype.ext (by simpa using hs)
    have hgen : F⟮AdjoinSimple.gen F s⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top (F := F) s
    have hnb : ∀ p : ℕ, p.Prime → p ∣ 2 → ∀ c : F, c ^ p ≠ (b : F) := by
      intro p hp hp2 c hc
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2] at hc
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero] at hc
        exact b.ne_zero hc.symm
      exact hb_sq ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hc.symm)⟩
    have hirr : Irreducible (X ^ 2 - C (b : F)) :=
      X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ hnb
    have hroot : aeval s (X ^ 2 - C (b : F)) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, hs, sub_self]
    have hmin : minpoly F s = X ^ 2 - C (b : F) :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C (b : F) two_ne_zero)).symm
    have hfin2 : Module.finrank F F⟮s⟯ = 2 := by
      rw [adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
    let _ : Algebra.IsQuadraticExtension F F⟮s⟯ :=
      { toFree := inferInstance
        finrank_eq_two' := hfin2 }
    have hnot_mem : AdjoinSimple.gen F s ∉ Set.range (algebraMap F F⟮s⟯) := by
      rintro ⟨c, hc⟩
      rw [← hc, ← map_pow] at hs_gen
      have hcb : c ^ 2 = b := (algebraMap F F⟮s⟯).injective hs_gen
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero] at hcb
        exact b.ne_zero hcb.symm
      exact hb_sq ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hcb.symm)⟩
    have htate :
        tateSymbol F 2 1 Nat.prime_two hchar (MilnorK2Mod.symbol 2 a b) =
          TateCupSteinberg.kummerCup F 2 hm a b := by
      change galoisSymbol F 2 hm (MilnorK2Mod.symbol 2 a b) =
        TateCupSteinberg.kummerCup F 2 hm a b
      exact galoisSymbol_symbol F 2 hm a b
    rw [htate, TateCupSteinberg.kummerCup_eq_zero_iff_cup_kummerClass_eq_zero (-1 : F) hζ hm a b]
    rw [TauCeti.ClassFieldTheory.cup_kummerClass_eq_zero_iff_mem_normGroup hζ hm a b hs_gen hgen]
    rw [TauCeti.mem_normGroup_iff_exists_sq_sub_mul_sq F⟮s⟯ hnot_mem hs_gen a]
    rw [TauCeti.hilbertSymbol_comm a b, TauCeti.hilbertSymbol_eq_one_iff]

end BrauerSymbol

/-! ### 3. Local Tame Descent to $K_2^{\mathrm{M}}(K)$ & Commuting Tame Compatibility Diagram -/

section LocalTameDescent

/-- **The local discrete valuation tame symbol is a multiplicative Steinberg map**. -/
theorem isMulSteinbergMap_localTameSymbol (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    MilnorK2.IsMulSteinbergMap (TateTameCompat.localTameSymbol K) :=
  ⟨TateTameCompat.localTameSymbol_mul_left K,
    TateTameCompat.localTameSymbol_mul_right K,
    fun _ _ hab ↦ TateTameCompat.localTameSymbol_eq_one_of_add_eq_one hab⟩

/-- **Local-field Milnor tame symbol** `Multiplicative (MilnorK2 K) →* 𝓀[K]ˣ` induced via
`MilnorK2.liftMul`. -/
@[expose]
def localMilnorTameSymbol (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Multiplicative (MilnorK2 K) →* 𝓀[K]ˣ :=
  MilnorK2.liftMul (TateTameCompat.localTameSymbol K) (isMulSteinbergMap_localTameSymbol K)

/-- Definitional equality for `localMilnorTameSymbol`. -/
theorem localMilnorTameSymbol_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localMilnorTameSymbol K =
      MilnorK2.liftMul (TateTameCompat.localTameSymbol K) (isMulSteinbergMap_localTameSymbol K) :=
  rfl

/-- Evaluating `localMilnorTameSymbol K` on `{a, b}` yields
`TateTameCompat.localTameSymbol K a b`. -/
@[simp]
theorem localMilnorTameSymbol_symbol (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (a b : Kˣ) :
    localMilnorTameSymbol K (Multiplicative.ofAdd (MilnorK2.symbol a b)) =
      TateTameCompat.localTameSymbol K a b := by
  rw [localMilnorTameSymbol_def, MilnorK2.liftMul_symbol]

/-- **Surjectivity of `localMilnorTameSymbol K`** onto `𝓀[K]ˣ`, proved via Teichmüller lifts and a
uniformizer of `K`. -/
theorem localMilnorTameSymbol_surjective (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Function.Surjective (localMilnorTameSymbol K) := by
  intro x
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer K
  let u₀ : 𝒪[K]ˣ := teichmuller 𝒪[K] x
  let u : TauCeti.unitFiltration K 0 := TauCeti.unitFiltrationZeroEquivIntegerUnits.symm u₀
  have hy : ((u₀ : 𝒪[K]) : K) = ((u : Kˣ) : K) := by
    have hcoe := TauCeti.coe_unitFiltrationZeroEquivIntegerUnits u
    simpa only [u, MulEquiv.apply_symm_apply] using hcoe
  have hres : TateTameCompat.unitResidue K u = x := by
    apply Units.ext
    rw [TateTameCompat.coe_unitResidue_of_coe_eq u (u₀ : 𝒪[K]) hy]
    exact residue_teichmuller 𝒪[K] x
  refine ⟨Multiplicative.ofAdd (MilnorK2.symbol (u : Kˣ) ϖ), ?_⟩
  rw [localMilnorTameSymbol_symbol, TateTameCompat.localTameSymbol_unit_uniformizer u.2 hϖ]
  exact hres

/-- **Mod-`m` local Milnor tame homomorphism**
`MilnorK2Mod K m →+ Additive (𝓀[K]ˣ ⧸ powerSubgroup 𝓀[K]ˣ m)`. -/
@[expose]
def localMilnorTameMod (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) :
    MilnorK2Mod K m →+ Additive (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ m) :=
  MilnorK2Mod.lift m
    (fun a b ↦ Additive.ofMul (QuotientGroup.mk (TateTameCompat.localTameSymbol K a b)))
    (MilnorK2.IsMulSteinbergMap.toAdditive
      (show MilnorK2.IsMulSteinbergMap (fun a b : Kˣ ↦
          (QuotientGroup.mk (TateTameCompat.localTameSymbol K a b) :
            𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ m)) from
        ⟨fun a₁ a₂ b ↦ by
           dsimp only
           rw [TateTameCompat.localTameSymbol_mul_left, QuotientGroup.mk_mul],
         fun a b₁ b₂ ↦ by
           dsimp only
           rw [TateTameCompat.localTameSymbol_mul_right, QuotientGroup.mk_mul],
         fun a b hab ↦ by
           dsimp only
           rw [TateTameCompat.localTameSymbol_eq_one_of_add_eq_one hab, QuotientGroup.mk_one]⟩))
    (fun a b ↦ by
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_ofMul, toMul_zero, ← QuotientGroup.mk_pow]
      rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff]
      exact ⟨TateTameCompat.localTameSymbol K a b, rfl⟩)

/-- Evaluation of `localMilnorTameMod K m` on a mod-`m` Steinberg symbol `{a, b}_m`. -/
@[simp]
theorem localMilnorTameMod_symbol (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) (a b : Kˣ) :
    localMilnorTameMod K m (MilnorK2Mod.symbol m a b) =
      Additive.ofMul (QuotientGroup.mk (TateTameCompat.localTameSymbol K a b)) :=
  MilnorK2Mod.lift_symbol m _ _ _ a b

/-- Compatibility of `localMilnorTameMod K m` with `localMilnorTameSymbol K` on all
`x : MilnorK2 K`. -/
theorem toMul_localMilnorTameMod_mk (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) (x : MilnorK2 K) :
    Additive.toMul (localMilnorTameMod K m (MilnorK2Mod.mk K m x)) =
      QuotientGroup.mk (localMilnorTameSymbol K (Multiplicative.ofAdd x)) := by
  refine MilnorK2.induction_on x (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [MilnorK2Mod.mk_symbol, localMilnorTameMod_symbol, toMul_ofMul, localMilnorTameSymbol_symbol]
  · rw [map_add, map_add, toMul_add, hu, hv, ofAdd_add, map_mul, QuotientGroup.mk_mul]

/-- **Surjectivity of `localMilnorTameMod K m`**. -/
theorem localMilnorTameMod_surjective (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) :
    Function.Surjective (localMilnorTameMod K m) := by
  intro q
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
  obtain ⟨x, hx⟩ := localMilnorTameSymbol_surjective K y
  refine ⟨MilnorK2Mod.mk K m (Multiplicative.toAdd x), ?_⟩
  apply Additive.toMul.injective
  rw [toMul_localMilnorTameMod_mk, ofAdd_toAdd, hx, hy]

/-- **Unconditional Steinberg vanishing of `normResidueSymbol` away from `ringChar 𝓀[K]`**: when
`¬ ringChar 𝓀[K] ∣ m` and `a + b = 1` in `K`, `normResidueSymbol K m a b = 1`, proved via
injectivity of `residueRootsHom` and `localTameSymbol_eq_one_of_add_eq_one`. -/
theorem normResidueSymbol_eq_one_of_add_eq_one (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) {a b : Kˣ}
    (hab : (a : K) + (b : K) = 1) :
    TauCeti.normResidueSymbol K m a b = 1 := by
  apply TateTameCompat.residueRootsHom_injective K hm
  rw [map_one, TateTameCompat.residueRootsHom_normResidueSymbol_eq_tamePowerChar K hm a b]
  have hba : (b : K) + (a : K) = 1 := by
    rw [add_comm]
    exact hab
  rw [TateTameCompat.localTameSymbol_eq_one_of_add_eq_one hba, map_one]

/-- Away from `ringChar 𝓀[K]`, `TauCeti.normResidueSymbol K m` is a multiplicative Steinberg map. -/
theorem isMulSteinbergMap_normResidueSymbol (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) :
    MilnorK2.IsMulSteinbergMap (TauCeti.normResidueSymbol K m) :=
  ⟨TauCeti.normResidueSymbol_mul_left,
    TauCeti.normResidueSymbol_mul_right,
    fun _ _ hab ↦ normResidueSymbol_eq_one_of_add_eq_one K hm hab⟩

/-- **Lifted local norm-residue homomorphism on `MilnorK2Mod K (p ^ n)` away from `p`**:
`MilnorK2Mod K (p ^ n) →+ Additive (rootsOfUnity (p ^ n) K)` when `ringChar 𝓀[K] ≠ p`. -/
@[expose]
def localNormResidueMilnorHom (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    MilnorK2Mod K (p ^ n) →+ Additive (rootsOfUnity (p ^ n) K) :=
  MilnorK2Mod.lift (p ^ n)
    (fun a b ↦ Additive.ofMul (TauCeti.normResidueSymbol K (p ^ n) a b))
    (isMulSteinbergMap_normResidueSymbol K
      (TateTameCompat.not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n)).toAdditive
    (fun a b ↦ by
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_ofMul, toMul_zero, ← TauCeti.normResidueSymbol_pow_left]
      exact TauCeti.normResidueSymbol_pow_left_eq_one a b)

/-- Evaluating `localNormResidueMilnorHom` on `{a, b}_{p^n}` recovers `normResidueSymbol`. -/
@[simp]
theorem localNormResidueMilnorHom_symbol (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) (a b : Kˣ) :
    localNormResidueMilnorHom K p n hchar (MilnorK2Mod.symbol (p ^ n) a b) =
      Additive.ofMul (TauCeti.normResidueSymbol K (p ^ n) a b) :=
  MilnorK2Mod.lift_symbol (p ^ n) _ _ _ a b

/-- **Commuting local tame-compatibility diagram on all of `MilnorK2 K`** (Tate 1976 §3, Serre XIV
§3): for every `x : MilnorK2 K`, reducing `localNormResidueMilnorHom (mk x)` via `residueRootsHom`
equals `tamePowerChar 𝓀[K] (p ^ n)` applied to `(localMilnorTameSymbol (ofAdd x))⁻¹`. -/
theorem residueRootsHom_localNormResidueMilnorHom_mk (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) (x : MilnorK2 K) :
    TateTameCompat.residueRootsHom K
        (TateTameCompat.not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n)
        (Additive.toMul (localNormResidueMilnorHom K p n hchar (MilnorK2Mod.mk K (p ^ n) x))) =
      TateTameCompat.tamePowerChar 𝓀[K] (p ^ n)
        (localMilnorTameSymbol K (Multiplicative.ofAdd x))⁻¹ := by
  refine MilnorK2.induction_on x (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [MilnorK2Mod.mk_symbol, localNormResidueMilnorHom_symbol, toMul_ofMul]
    rw [TateTameCompat.residueRootsHom_normResidueSymbol_eq_tamePowerChar]
    rw [TateTameCompat.localTameSymbol_symm, localMilnorTameSymbol_symbol]
  · rw [map_add, map_add, toMul_add, map_mul, hu, hv, ofAdd_add, map_mul, mul_inv, map_mul]

/-- **Quotient Kummer power character** `𝓀[K]ˣ ⧸ (𝓀[K]ˣ)^{p^n} →* 𝓀[K]ˣ` away from `p`. -/
@[expose]
def tamePowerQuotientHom (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (p ^ n) →* 𝓀[K]ˣ :=
  QuotientGroup.lift (TauCeti.powerSubgroup 𝓀[K]ˣ (p ^ n))
    (TateTameCompat.tamePowerChar 𝓀[K] (p ^ n))
    (fun x hx ↦
      (TateTameCompat.tamePowerChar_eq_one_iff_mem_powerSubgroup
        (TateTameCompat.prime_pow_dvd_card_residueField_sub_one K n hchar) x).mpr hx)

/-- Evaluation of `tamePowerQuotientHom` on a coset `QuotientGroup.mk x`. -/
@[simp]
theorem tamePowerQuotientHom_mk (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) (x : 𝓀[K]ˣ) :
    tamePowerQuotientHom K p n hchar (QuotientGroup.mk x) =
      TateTameCompat.tamePowerChar 𝓀[K] (p ^ n) x :=
  rfl

/-- `tamePowerQuotientHom` is injective because the kernel of `tamePowerChar 𝓀[K] (p ^ n)` is
`powerSubgroup 𝓀[K]ˣ (p ^ n)`. -/
theorem tamePowerQuotientHom_injective (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    Function.Injective (tamePowerQuotientHom K p n hchar) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [MonoidHom.mem_ker, tamePowerQuotientHom_mk] at hq
    rw [TateTameCompat.tamePowerChar_eq_one_iff_mem_powerSubgroup
      (TateTameCompat.prime_pow_dvd_card_residueField_sub_one K n hchar)] at hq
    exact (QuotientGroup.eq_one_iff x).mpr hq

/-- **Commuting local tame-compatibility diagram on all of `MilnorK2Mod K (p ^ n)`**: for every
`z : MilnorK2Mod K (p ^ n)`, reducing `localNormResidueMilnorHom z` via `residueRootsHom` equals
`tamePowerQuotientHom` applied to `(localMilnorTameMod z)⁻¹`. -/
theorem residueRootsHom_localNormResidueMilnorHom (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p)
    (z : MilnorK2Mod K (p ^ n)) :
    TateTameCompat.residueRootsHom K
        (TateTameCompat.not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n)
        (Additive.toMul (localNormResidueMilnorHom K p n hchar z)) =
      tamePowerQuotientHom K p n hchar
        (Additive.toMul (localMilnorTameMod K (p ^ n) z))⁻¹ := by
  obtain ⟨x, rfl⟩ := MilnorK2Mod.mk_surjective K (p ^ n) z
  rw [residueRootsHom_localNormResidueMilnorHom_mk, toMul_localMilnorTameMod_mk]
  rw [← QuotientGroup.mk_inv, tamePowerQuotientHom_mk]

/-- **Exact kernel characterization on `MilnorK2Mod K (p ^ n)`**: `localNormResidueMilnorHom z = 0`
holds if and only if `localMilnorTameMod K (p ^ n) z = 0`. -/
theorem localNormResidueMilnorHom_eq_zero_iff (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p)
    (z : MilnorK2Mod K (p ^ n)) :
    localNormResidueMilnorHom K p n hchar z = 0 ↔ localMilnorTameMod K (p ^ n) z = 0 := by
  have hm := TateTameCompat.not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n
  rw [← toMul_eq_one, ← (TateTameCompat.residueRootsHom_injective K hm).eq_iff, map_one]
  rw [residueRootsHom_localNormResidueMilnorHom]
  rw [← map_one (tamePowerQuotientHom K p n hchar)]
  rw [(tamePowerQuotientHom_injective K p n hchar).eq_iff, inv_eq_one, toMul_eq_one]

/-- **Kernel characterization in terms of `powerSubgroup 𝓀[K]ˣ (p ^ n)`**: for every
`x : MilnorK2 K`, `localNormResidueMilnorHom (mk x) = 0` iff `localMilnorTameSymbol (ofAdd x)`
belongs to `(𝓀[K]ˣ)^{p^n}`. -/
theorem localNormResidueMilnorHom_mk_eq_zero_iff (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) (x : MilnorK2 K) :
    localNormResidueMilnorHom K p n hchar (MilnorK2Mod.mk K (p ^ n) x) = 0 ↔
      localMilnorTameSymbol K (Multiplicative.ofAdd x) ∈ TauCeti.powerSubgroup 𝓀[K]ˣ (p ^ n) := by
  rw [localNormResidueMilnorHom_eq_zero_iff, ← toMul_eq_one, toMul_localMilnorTameMod_mk]
  exact QuotientGroup.eq_one_iff _

/-- Equality of kernels `(localNormResidueMilnorHom ...).ker = (localMilnorTameMod ...).ker`. -/
theorem ker_localNormResidueMilnorHom (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    (localNormResidueMilnorHom K p n hchar).ker = (localMilnorTameMod K (p ^ n)).ker := by
  ext z
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact localNormResidueMilnorHom_eq_zero_iff K p n hchar z

/-- **Induced homomorphism** from `MilnorK2Mod K (p ^ n) ⧸ (localMilnorTameMod K (p ^ n)).ker`
into `Additive (rootsOfUnity (p ^ n) K)`. -/
@[expose]
def localNormResidueKerLift (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    MilnorK2Mod K (p ^ n) ⧸ (localMilnorTameMod K (p ^ n)).ker →+
      Additive (rootsOfUnity (p ^ n) K) :=
  QuotientAddGroup.lift (localMilnorTameMod K (p ^ n)).ker (localNormResidueMilnorHom K p n hchar)
    (fun _ hz ↦ (ker_localNormResidueMilnorHom K p n hchar).symm ▸ hz)

/-- Evaluation of `localNormResidueKerLift` on a quotient class. -/
@[simp]
theorem localNormResidueKerLift_mk (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) (z : MilnorK2Mod K (p ^ n)) :
    localNormResidueKerLift K p n hchar (QuotientAddGroup.mk z) =
      localNormResidueMilnorHom K p n hchar z :=
  rfl

/-- **Injectivity of `localNormResidueKerLift`** into `Additive (rootsOfUnity (p ^ n) K)`. -/
theorem localNormResidueKerLift_injective (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) :
    Function.Injective (localNormResidueKerLift K p n hchar) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [AddMonoidHom.mem_ker, localNormResidueKerLift_mk] at hq
    rw [localNormResidueMilnorHom_eq_zero_iff] at hq
    exact (QuotientAddGroup.eq_zero_iff z).mpr hq

/-- **Surjectivity of `localNormResidueMilnorHom`** onto `Additive (rootsOfUnity (p ^ n) K)` when
`[HasEnoughRootsOfUnity K (p ^ n)]` and `ringChar 𝓀[K] ≠ p`. -/
theorem localNormResidueMilnorHom_surjective (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) :
    Function.Surjective (localNormResidueMilnorHom K p n hchar) := by
  intro w
  let ζ₀ : rootsOfUnity (p ^ n) K := Additive.toMul w
  have hm := TateTameCompat.not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n
  have hdvd : p ^ n ∣ Nat.card 𝓀[K] - 1 :=
    TateTameCompat.prime_pow_dvd_card_residueField_sub_one K n hchar
  have hN_ne : Nat.card 𝓀[K] - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Finite.one_lt_card
  have hcard_units : Nat.card 𝓀[K]ˣ = Nat.card 𝓀[K] - 1 := Nat.card_units 𝓀[K]
  let η : rootsOfUnity (p ^ n) 𝓀[K] := TateTameCompat.residueRootsEquiv K hm ζ₀
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := 𝓀[K]ˣ)
  have htop : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hg]
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top (η : 𝓀[K]ˣ))
  let k₀ : ℕ := (z % (orderOf g : ℤ)).toNat
  have hg_pos : (0 : ℤ) < orderOf g := by
    rw [hg, hcard_units]
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
  have hgk₀ : (η : 𝓀[K]ˣ) = g ^ k₀ := by
    rw [← hz, ← zpow_mod_orderOf, ← zpow_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z hg_pos.ne')]
  have hpow1 : g ^ (k₀ * p ^ n) = 1 := by
    rw [pow_mul, ← hgk₀]
    exact (mem_rootsOfUnity (p ^ n) (η : 𝓀[K]ˣ)).mp η.2
  have hdvd_ord : orderOf g ∣ k₀ * p ^ n := orderOf_dvd_iff_pow_eq_one.mpr hpow1
  let d : ℕ := (Nat.card 𝓀[K] - 1) / p ^ n
  have hord_eq : orderOf g = p ^ n * d :=
    hg.trans (hcard_units.trans (Nat.mul_div_cancel' hdvd).symm)
  rw [hord_eq, mul_comm k₀ (p ^ n)] at hdvd_ord
  obtain ⟨r, hr⟩ :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos n) hdvd_ord
  have hchar_eq : TateTameCompat.tamePowerChar 𝓀[K] (p ^ n) (g ^ r) = (η : 𝓀[K]ˣ) := by
    rw [TateTameCompat.tamePowerChar_apply, ← pow_mul, mul_comm r d, ← hr, hgk₀]
  obtain ⟨x, hx⟩ := localMilnorTameSymbol_surjective K (g ^ r)⁻¹
  refine ⟨MilnorK2Mod.mk K (p ^ n) (Multiplicative.toAdd x), ?_⟩
  apply Additive.toMul.injective
  apply TateTameCompat.residueRootsHom_injective K hm
  rw [residueRootsHom_localNormResidueMilnorHom_mk, ofAdd_toAdd, hx, inv_inv, hchar_eq]
  rfl

/-- **Canonical additive isomorphism** identifying
`MilnorK2Mod K (p ^ n) ⧸ (localMilnorTameMod K (p ^ n)).ker` with
`Additive (rootsOfUnity (p ^ n) K)` away from `ringChar 𝓀[K]`. -/
@[expose]
def localNormResidueQuotientEquiv (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ n)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    (MilnorK2Mod K (p ^ n) ⧸ (localMilnorTameMod K (p ^ n)).ker) ≃+
      Additive (rootsOfUnity (p ^ n) K) :=
  AddEquiv.ofBijective (localNormResidueKerLift K p n hchar)
    ⟨localNormResidueKerLift_injective K p n hchar, fun w ↦ by
      obtain ⟨z, hz⟩ := localNormResidueMilnorHom_surjective K p n hchar w
      exact ⟨QuotientAddGroup.mk z, hz⟩⟩

/-- Evaluation of `localNormResidueQuotientEquiv` on a quotient representative. -/
@[simp]
theorem localNormResidueQuotientEquiv_mk (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p n : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p)
    (z : MilnorK2Mod K (p ^ n)) :
    localNormResidueQuotientEquiv K p n hchar (QuotientAddGroup.mk z) =
      localNormResidueMilnorHom K p n hchar z :=
  rfl

end LocalTameDescent

/-! ### 4. Odd-Residue Quadratic Hilbert Symbol Descent on $K_2^{\mathrm{M}}(K)/2$ -/

section LocalHilbertDescent

/-- In odd residue characteristic (`ringChar 𝓀[K] ≠ 2`), the quadratic Hilbert symbol
`TauCeti.hilbertSymbol` is a multiplicative Steinberg map. -/
theorem isMulSteinbergMap_hilbertSymbol (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) :
    MilnorK2.IsMulSteinbergMap (TauCeti.hilbertSymbol (K := K)) := by
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar]
    rw [TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar]
    rw [TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar]
    rw [TateTameCompat.localTameSymbol_mul_left, map_mul, TauCeti.Units.oddResidueSign_mul]
  · rw [TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar]
    rw [TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar]
    rw [TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar]
    rw [TateTameCompat.localTameSymbol_mul_right, map_mul, TauCeti.Units.oddResidueSign_mul]
  · rw [TauCeti.hilbertSymbol_eq_one_iff]
    refine ⟨1, 1, ?_⟩
    linear_combination hab

/-- **Lifted quadratic Hilbert symbol homomorphism** `MilnorK2Mod K 2 →+ Additive ℤˣ` on a
nonarchimedean local field of odd residue characteristic (`ringChar 𝓀[K] ≠ 2`). -/
@[expose]
def localHilbertMilnorHom (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) :
    MilnorK2Mod K 2 →+ Additive ℤˣ :=
  MilnorK2Mod.lift 2 (fun a b ↦ Additive.ofMul (TauCeti.hilbertSymbol a b))
    (isMulSteinbergMap_hilbertSymbol K hchar).toAdditive
    (fun a b ↦ by
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_ofMul, toMul_zero]
      rcases Int.units_eq_one_or (TauCeti.hilbertSymbol a b) with h1 | hneg1
      · rw [h1, one_pow]
      · rw [hneg1]
        decide)

/-- Evaluation of `localHilbertMilnorHom` on `{a, b}_2`. -/
@[simp]
theorem localHilbertMilnorHom_symbol (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) (a b : Kˣ) :
    localHilbertMilnorHom K hchar (MilnorK2Mod.symbol 2 a b) =
      Additive.ofMul (TauCeti.hilbertSymbol a b) :=
  MilnorK2Mod.lift_symbol 2 _ _ _ a b

/-- Compatibility of `localHilbertMilnorHom` with `oddResidueSign ∘ teichmuller ∘
localMilnorTameSymbol` on all of `MilnorK2 K`. -/
theorem toMul_localHilbertMilnorHom_mk_eq_oddResidueSign (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (x : MilnorK2 K) :
    Additive.toMul (localHilbertMilnorHom K hchar (MilnorK2Mod.mk K 2 x)) =
      TauCeti.Units.oddResidueSign
        (teichmuller 𝒪[K] (localMilnorTameSymbol K (Multiplicative.ofAdd x))) := by
  refine MilnorK2.induction_on x (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [MilnorK2Mod.mk_symbol, localHilbertMilnorHom_symbol, toMul_ofMul]
    rw [localMilnorTameSymbol_symbol]
    exact TateTameCompat.hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar a b
  · rw [map_add, map_add, toMul_add, hu, hv, ofAdd_add, map_mul, map_mul]
    rw [TauCeti.Units.oddResidueSign_mul]

/-- **Compatibility of `localHilbertMilnorHom` with `quadraticChar 𝓀[K]` and
`localMilnorTameSymbol` on all of `MilnorK2 K`**. -/
theorem coe_toMul_localHilbertMilnorHom_mk_eq_quadraticChar (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype 𝓀[K]] [DecidableEq 𝓀[K]]
    (hchar : ringChar 𝓀[K] ≠ 2) (x : MilnorK2 K) :
    ((Additive.toMul (localHilbertMilnorHom K hchar (MilnorK2Mod.mk K 2 x)) : ℤˣ) : ℤ) =
      quadraticChar 𝓀[K] ((localMilnorTameSymbol K (Multiplicative.ofAdd x) : 𝓀[K]ˣ) : 𝓀[K]) := by
  refine MilnorK2.induction_on x (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [MilnorK2Mod.mk_symbol, localHilbertMilnorHom_symbol, toMul_ofMul]
    rw [localMilnorTameSymbol_symbol]
    exact TateTameCompat.hilbertSymbol_eq_quadraticChar_localTameSymbol K hchar a b
  · rw [map_add, map_add, toMul_add, Units.val_mul, hu, hv, ofAdd_add, map_mul]
    rw [Units.val_mul, map_mul]

/-- Kernel characterization of `localHilbertMilnorHom`: `localHilbertMilnorHom (mk x) = 0` iff
`localMilnorTameSymbol (ofAdd x)` is a square in `𝓀[K]ˣ`. -/
theorem localHilbertMilnorHom_mk_eq_zero_iff (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (x : MilnorK2 K) :
    localHilbertMilnorHom K hchar (MilnorK2Mod.mk K 2 x) = 0 ↔
      localMilnorTameSymbol K (Multiplicative.ofAdd x) ∈ TauCeti.powerSubgroup 𝓀[K]ˣ 2 := by
  rw [← toMul_eq_one, toMul_localHilbertMilnorHom_mk_eq_oddResidueSign K hchar x]
  rw [TauCeti.Units.oddResidueSign_eq_one_iff, unitsMap_residue_teichmuller]
  rw [TauCeti.mem_powerSubgroup_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, by rw [hu, sq]⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, by rw [← hu, sq]⟩

end LocalHilbertDescent

/-! ### 5. Classical Witnesses & Sharpness Counterexamples -/

section WitnessesAndSharpness

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Sign criterion for `tateSymbol` over `ℝ` at `p = 2, n = 1`**: `h_{ℝ, 2}({a, b}_2) = 0` iff
`0 < a` or `0 < b`. -/
theorem tateSymbol_real_two_one_symbol_eq_zero_iff (a b : ℝˣ) :
    tateSymbol ℝ 2 1 Nat.prime_two TateCupSteinberg.ringChar_real_ne_two
        (MilnorK2Mod.symbol 2 a b) = 0 ↔
      (0 : ℝ) < (a : ℝ) ∨ (0 : ℝ) < (b : ℝ) := by
  have hm : IsUnit ((2 : ℕ) : ℝ) :=
    TateCupSteinberg.isUnit_prime_pow_of_ringChar_ne ℝ 1 Nat.prime_two
      TateCupSteinberg.ringChar_real_ne_two
  change galoisSymbol ℝ 2 hm (MilnorK2Mod.symbol 2 a b) = 0 ↔
    (0 : ℝ) < (a : ℝ) ∨ (0 : ℝ) < (b : ℝ)
  rw [galoisSymbol_symbol]
  exact TateCupSteinberg.primePowKummerCup_real_two_one_eq_zero_iff a b

/-- **Real Non-Triviality Witness (`ℝ`, `p = 2, n = 1`)**: `tateSymbol` of `{-1, -1}_2` over `ℝ` is
nonzero in `H²(G_ℝ, μ₂^{⊗ 2})`. -/
theorem tateSymbol_real_neg_one_neg_one_ne_zero :
    tateSymbol ℝ 2 1 Nat.prime_two TateCupSteinberg.ringChar_real_ne_two
      (MilnorK2Mod.symbol 2 (-1 : ℝˣ) (-1 : ℝˣ)) ≠ 0 := by
  rw [ne_eq, tateSymbol_real_two_one_symbol_eq_zero_iff]
  rw [Units.val_neg, Units.val_one]
  norm_num

/-- Non-vanishing of `{-1, -1}_2` in `MilnorK2Mod ℝ 2`, deduced from `tateSymbol`. -/
theorem milnorK2Mod_real_two_symbol_neg_one_ne_zero :
    MilnorK2Mod.symbol 2 (-1 : ℝˣ) (-1 : ℝˣ) ≠ 0 := by
  intro h0
  apply tateSymbol_real_neg_one_neg_one_ne_zero
  rw [h0, map_zero]

/-- Non-vanishing of `{-1, -1}` in `MilnorK2 ℝ`, deduced from `tateSymbol`. -/
theorem milnorK2_real_symbol_neg_one_ne_zero :
    MilnorK2.symbol (-1 : ℝˣ) (-1 : ℝˣ) ≠ 0 := by
  intro h0
  apply milnorK2Mod_real_two_symbol_neg_one_ne_zero
  rw [← MilnorK2Mod.mk_symbol, h0, map_zero]

/-- The valuation unit `2 ∈ ℚ_[3]ˣ`. -/
@[expose]
def padicThreeUnitTwo : ℚ_[3]ˣ :=
  Units.mk0 (2 : ℚ_[3]) (by norm_num)

/-- The uniformizer `3 ∈ ℚ_[3]ˣ`. -/
@[expose]
def padicThreeUniformizerThree : ℚ_[3]ˣ :=
  Units.mk0 (3 : ℚ_[3]) (by norm_num)

/-- Every `p`-adic field `ℚ_[p]` has ring characteristic `0 ≠ 2`. -/
theorem ringChar_padic_ne_two (p : ℕ) [Fact p.Prime] : ringChar ℚ_[p] ≠ 2 := by
  rw [ringChar.eq_zero]
  decide

/-- **3-Adic Tame Compatibility Witness (`ℚ_[3]`, `p = 2, n = 1`)**: on `{2, 3}`,
`localMilnorTameSymbol`, `localHilbertMilnorHom`, `localNormResidueMilnorHom`, and `tateSymbol` are
all non-trivial and satisfy the commuting tame-compatibility identity simultaneously. -/
theorem padicThree_milnor_tame_nontrivial :
    let _ : HasEnoughRootsOfUnity ℚ_[3] 2 := TateTameCompat.hasEnoughRootsOfUnityTwo ℚ_[3]
    let z₂ : MilnorK2Mod ℚ_[3] 2 :=
      MilnorK2Mod.symbol 2 padicThreeUnitTwo padicThreeUniformizerThree
    localMilnorTameSymbol ℚ_[3]
        (Multiplicative.ofAdd (MilnorK2.symbol padicThreeUnitTwo padicThreeUniformizerThree)) ≠ 1 ∧
      localHilbertMilnorHom ℚ_[3] TateTameCompat.padicThree_ringChar_ne_two.2 z₂ ≠ 0 ∧
      localNormResidueMilnorHom ℚ_[3] 2 1 TateTameCompat.padicThree_ringChar_ne_two.2 z₂ ≠ 0 ∧
      tateSymbol ℚ_[3] 2 1 Nat.prime_two (ringChar_padic_ne_two 3) z₂ ≠ 0 ∧
      TateTameCompat.residueRootsHom ℚ_[3]
          (TateTameCompat.not_ringChar_dvd_prime_pow ℚ_[3] Nat.prime_two
            TateTameCompat.padicThree_ringChar_ne_two.2 1)
          (Additive.toMul
            (localNormResidueMilnorHom ℚ_[3] 2 1 TateTameCompat.padicThree_ringChar_ne_two.2 z₂)) =
        TateTameCompat.tamePowerChar 𝓀[ℚ_[3]] 2
          (localMilnorTameSymbol ℚ_[3]
            (Multiplicative.ofAdd
              (MilnorK2.symbol padicThreeUnitTwo padicThreeUniformizerThree)))⁻¹ := by
  intro _ z₂
  let _ : HasEnoughRootsOfUnity ℚ_[3] 2 := TateTameCompat.hasEnoughRootsOfUnityTwo ℚ_[3]
  have hw := TateTameCompat.padicThree_tame_nontrivial
  have htame_ne :
      localMilnorTameSymbol ℚ_[3]
        (Multiplicative.ofAdd (MilnorK2.symbol padicThreeUnitTwo padicThreeUniformizerThree)) ≠
          1 := by
    rw [localMilnorTameSymbol_symbol]
    exact hw.2.1
  have hhilb_eq : TauCeti.hilbertSymbol padicThreeUnitTwo padicThreeUniformizerThree = -1 :=
    hw.2.2.1
  have hhilb_ne :
      localHilbertMilnorHom ℚ_[3] TateTameCompat.padicThree_ringChar_ne_two.2 z₂ ≠ 0 := by
    change localHilbertMilnorHom ℚ_[3] _ (MilnorK2Mod.symbol 2 _ _) ≠ 0
    rw [localHilbertMilnorHom_symbol, hhilb_eq]
    intro h0
    have h1 : (-1 : ℤˣ) = 1 := congrArg Additive.toMul h0
    norm_num at h1
  have hcomm :
      TateTameCompat.residueRootsHom ℚ_[3]
          (TateTameCompat.not_ringChar_dvd_prime_pow ℚ_[3] Nat.prime_two
            TateTameCompat.padicThree_ringChar_ne_two.2 1)
          (Additive.toMul
            (localNormResidueMilnorHom ℚ_[3] 2 1 TateTameCompat.padicThree_ringChar_ne_two.2 z₂)) =
        TateTameCompat.tamePowerChar 𝓀[ℚ_[3]] 2
          (localMilnorTameSymbol ℚ_[3]
            (Multiplicative.ofAdd
              (MilnorK2.symbol padicThreeUnitTwo padicThreeUniformizerThree)))⁻¹ :=
    residueRootsHom_localNormResidueMilnorHom_mk ℚ_[3] 2 1
      TateTameCompat.padicThree_ringChar_ne_two.2
      (MilnorK2.symbol padicThreeUnitTwo padicThreeUniformizerThree)
  have htame_eq :
      TateTameCompat.localTameSymbol ℚ_[3] padicThreeUnitTwo padicThreeUniformizerThree = -1 :=
    hw.1
  have hnrs_ne :
      localNormResidueMilnorHom ℚ_[3] 2 1 TateTameCompat.padicThree_ringChar_ne_two.2 z₂ ≠ 0 := by
    intro h0
    have hval1 :
        TateTameCompat.tamePowerChar 𝓀[ℚ_[3]] 2
          (localMilnorTameSymbol ℚ_[3]
            (Multiplicative.ofAdd
              (MilnorK2.symbol padicThreeUnitTwo padicThreeUniformizerThree)))⁻¹ = 1 := by
      rw [← hcomm, h0, toMul_zero, map_one]
    rw [localMilnorTameSymbol_symbol, htame_eq, inv_neg, inv_one,
      TateTameCompat.tamePowerChar_apply, _root_.Padic.natCard_residueField 3] at hval1
    exact hw.2.1 (htame_eq.trans hval1)
  have htate_ne : tateSymbol ℚ_[3] 2 1 Nat.prime_two (ringChar_padic_ne_two 3) z₂ ≠ 0 := by
    change tateSymbol ℚ_[3] 2 1 _ _ (MilnorK2Mod.symbol 2 _ _) ≠ 0
    rw [ne_eq, tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one, hhilb_eq]
    decide
  exact ⟨htame_ne, hhilb_ne, hnrs_ne, htate_ne, hcomm⟩

/-- In characteristic `p`, the twisted module `MuTensorTwo F p` is a subsingleton because
`KummerCoeff F p` is a subsingleton. -/
theorem subsingleton_muTensorTwo_of_charP (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] :
    Subsingleton (TateCupSteinberg.MuTensorTwo F p) := by
  have hsubK : Subsingleton (TauCeti.KummerCoeff F p) := TauCeti.subsingleton_kummerCoeff_of_charP
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_
  obtain ⟨t, rfl⟩ := (TateCupSteinberg.muTensorTwoEquivTensor F p).symm.surjective z
  refine TensorProduct.inductionOn t (fun x y ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
  · rw [hsubK.elim x 0, TensorProduct.zero_tmul, map_zero]
  · rw [map_add, ih₁, ih₂, add_zero]

/-- **Characteristic-`p` collapse of `H²(G_F, μ_p^{⊗ 2})`**: for any field `F` of characteristic
`p`, `H²(G_F, μ_p^{⊗ 2})` is a subsingleton. -/
theorem subsingleton_H2_muTensorTwo_of_charP (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] :
    Subsingleton
      (ContCohomology.H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F p)) := by
  have hsubM : Subsingleton (TateCupSteinberg.MuTensorTwo F p) :=
    subsingleton_muTensorTwo_of_charP F p
  refine subsingleton_iff_forall_eq 0 |>.mpr fun w ↦ ?_
  induction w using QuotientAddGroup.induction_on with
  | H z =>
    have hz : z = 0 := by
      ext q
      exact hsubM.elim _ _
    rw [hz, QuotientAddGroup.mk_zero]

/-- **Sharpness #1 (Characteristic-`p` Collapse over `RatFunc (ZMod p)`)**: for every prime `p`,
`H²(G_{𝔽_p(t)}, μ_p^{⊗ 2})` is a subsingleton, demonstrating collapse of naive étale
`μ_p^{⊗ 2}` coefficients when `ringChar F = p`. -/
theorem subsingleton_H2_muTensorTwo_ratFunc (p : ℕ) [Fact p.Prime] :
    Subsingleton
      (ContCohomology.H2 (AbsoluteGaloisGroup (RatFunc (ZMod p)))
        (TateCupSteinberg.MuTensorTwo (RatFunc (ZMod p)) p)) := by
  have _ : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  exact subsingleton_H2_muTensorTwo_of_charP (RatFunc (ZMod p)) p

/-- Over `ℚ_[2]`, `localMilnorTameSymbol ℚ_[2]` vanishes identically (`= 1`). -/
theorem padicTwo_localMilnorTameSymbol_eq_one (x : Multiplicative (MilnorK2 ℚ_[2])) :
    localMilnorTameSymbol ℚ_[2] x = 1 := by
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
  refine MilnorK2.induction_on y (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [localMilnorTameSymbol_symbol]
    exact TateTameCompat.padicTwo_localTameSymbol_eq_one a b
  · rw [ofAdd_add, map_mul, hu, hv, mul_one]

/-- The valuation unit `5 ∈ ℚ_[2]ˣ` (`5 = 1² + 2²` is a norm from `ℚ_[2](√-1)`, whereas `-5` is
not). -/
@[expose]
def padicTwoUnitFive : ℚ_[2]ˣ :=
  Units.mk0 (5 : ℚ_[2]) (by norm_num)

/-- **Sharpness #2 (Wild Ramification at `p = ringChar 𝓀[K]` on `ℚ_[2]`)**: while `{-1, 5}_2` has
vanishing `tateSymbol` (`5 = 1² + 2²`), the unit-unit symbols `{-1, -1}` and `{-1, -5}` have
valuation-unit entries in `unitFiltration ℚ_[2] 0` and vanishing `localMilnorTameSymbol = 1`, yet
have non-zero `2`-adic `tateSymbol`, non-zero Milnor symbols, and non-zero Galois `localSymbol`. -/
theorem padicTwo_wild_unit_unit_milnor_counterexample
    (hζ : IsPrimitiveRoot (-1 : ℚ_[2]) 2)
    (tr : continuousCohomology 2 (muNRep 2 ℚ_[2]) ≃+ ZMod 2) :
    (-1 : ℚ_[2]ˣ) ∈ TauCeti.unitFiltration ℚ_[2] 0 ∧
      -padicTwoUnitFive ∈ TauCeti.unitFiltration ℚ_[2] 0 ∧
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) padicTwoUnitFive) = 0 ∧
      localMilnorTameSymbol ℚ_[2]
        (Multiplicative.ofAdd (MilnorK2.symbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ))) = 1 ∧
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)) ≠ 0 ∧
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-padicTwoUnitFive)) ≠ 0 ∧
      TauCeti.ClassFieldTheory.localSymbol (TauCeti.ClassFieldTheory.kummerCupPairing (-1) hζ) tr
        (TauCeti.ClassFieldTheory.kummerClass ℚ_[2] hζ.neZero'.out.isUnit (-1))
        (TauCeti.ClassFieldTheory.kummerClass ℚ_[2] hζ.neZero'.out.isUnit (-1)) = 1 := by
  have hneg1_mem : (-1 : ℚ_[2]ˣ) ∈ TauCeti.unitFiltration ℚ_[2] 0 :=
    TateTameCompat.padicTwo_wild_unit_unit_counterexample.1
  have h5_int : IsUnit (5 : 𝒪[ℚ_[2]]) := by
    simpa using (_root_.Padic.isUnit_intCast_integerRing (p := 2) (m := 5) (by decide))
  let x₅ : TauCeti.unitFiltration ℚ_[2] 0 :=
    TauCeti.unitFiltrationZeroEquivIntegerUnits.symm h5_int.unit
  have hx₅ : (x₅ : ℚ_[2]ˣ) = padicTwoUnitFive := by
    apply Units.ext
    have h1 := (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits x₅).symm
    rw [MulEquiv.apply_symm_apply] at h1
    change ((x₅ : ℚ_[2]ˣ) : ℚ_[2]) = (5 : ℚ_[2])
    rw [h1]
    have hspec : ((h5_int.unit : 𝒪[ℚ_[2]]) : ℚ_[2]) = ((5 : 𝒪[ℚ_[2]]) : ℚ_[2]) :=
      congrArg Subtype.val h5_int.unit_spec
    exact hspec.trans (map_ofNat (Subring.subtype 𝒪[ℚ_[2]]) 5)
  have h5_mem : padicTwoUnitFive ∈ TauCeti.unitFiltration ℚ_[2] 0 := hx₅ ▸ x₅.2
  have hneg5_mem : -padicTwoUnitFive ∈ TauCeti.unitFiltration ℚ_[2] 0 := by
    have heq : (-padicTwoUnitFive : ℚ_[2]ˣ) = (-1 : ℚ_[2]ˣ) * padicTwoUnitFive := by
      ext
      simp
    rw [heq]
    exact mul_mem hneg1_mem h5_mem
  have hhilb_5 : TauCeti.hilbertSymbol (-1 : ℚ_[2]ˣ) padicTwoUnitFive = 1 :=
    (TauCeti.hilbertSymbol_eq_one_iff (-1 : ℚ_[2]ˣ) padicTwoUnitFive).mpr
      ⟨1, 2, by
        change (5 : ℚ_[2]) = 1 ^ 2 - ((-1 : ℚ_[2]ˣ) : ℚ_[2]) * 2 ^ 2
        rw [Units.val_neg, Units.val_one]
        norm_num⟩
  have htate_5 :
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) padicTwoUnitFive) = 0 :=
    (tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one ℚ_[2]
      (ringChar_padic_ne_two 2) (-1) padicTwoUnitFive).mpr hhilb_5
  have htame_1 :
      localMilnorTameSymbol ℚ_[2]
        (Multiplicative.ofAdd (MilnorK2.symbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ))) = 1 :=
    padicTwo_localMilnorTameSymbol_eq_one _
  have htate_neg1 :
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)) ≠ 0 := by
    rw [ne_eq, tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one]
    rw [TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo]
    decide
  have htate_neg5 :
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-padicTwoUnitFive)) ≠ 0 := by
    have heq : (-padicTwoUnitFive : ℚ_[2]ˣ) = (-1 : ℚ_[2]ˣ) * padicTwoUnitFive := by
      ext
      simp
    rw [heq, MilnorK2Mod.symbol_mul_right, map_add, htate_5, add_zero]
    exact htate_neg1
  exact ⟨hneg1_mem, hneg5_mem, htate_5, htame_1, htate_neg1, htate_neg5,
    TateTameCompat.padicTwo_wild_localSymbol_ne_zero hζ tr⟩

/-- **Impossibility of tame factorization for `tateSymbol` on `ℚ_[2]` at `p = 2`**: no map out of
`𝓀[ℚ_[2]]ˣ` can compute `tateSymbol ℚ_[2] 2 1 ∘ MilnorK2Mod.mk` from `localMilnorTameSymbol ℚ_[2]`,
proving the necessity of `ringChar 𝓀[K] ≠ p`. -/
theorem padicTwo_not_exists_tame_factorization_tateSymbol :
    ¬ ∃ f : 𝓀[ℚ_[2]]ˣ →
        ContCohomology.H2 (AbsoluteGaloisGroup ℚ_[2]) (TateCupSteinberg.MuTensorTwo ℚ_[2] 2),
      ∀ x : MilnorK2 ℚ_[2],
        tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
          (MilnorK2Mod.mk ℚ_[2] 2 x) =
          f (localMilnorTameSymbol ℚ_[2] (Multiplicative.ofAdd x)) := by
  rintro ⟨f, hf⟩
  have h0 := hf 0
  rw [map_zero, map_zero, padicTwo_localMilnorTameSymbol_eq_one] at h0
  have h1 := hf (MilnorK2.symbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ))
  rw [MilnorK2Mod.mk_symbol, padicTwo_localMilnorTameSymbol_eq_one, ← h0] at h1
  have htate_neg1 :
      tateSymbol ℚ_[2] 2 1 Nat.prime_two (ringChar_padic_ne_two 2)
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)) ≠ 0 := by
    rw [ne_eq, tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one]
    rw [TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo]
    decide
  exact htate_neg1 h1

end WitnessesAndSharpness

end PaperLib.TateGaloisSymbol

end
