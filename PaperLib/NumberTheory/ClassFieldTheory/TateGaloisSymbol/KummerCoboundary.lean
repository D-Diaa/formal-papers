/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import TauCeti.FieldTheory.GaloisCohomology.Kummer

/-!
# Continuous Kummer Connecting Coboundary and Hilbert's Theorem 90

For a field `F` with separable closure `SeparableClosure F`, profinite absolute Galois group
`G_F = AbsoluteGaloisGroup F`, and an integer `m` invertible in `F` (in particular a prime power
`m = p ^ n` when `ringChar F ≠ p`), the Kummer short exact sequence of discrete `G_F`-modules
`1 → μ_m → (Fˢ)ˣ → (Fˢ)ˣ → 1` induces in degree zero the continuous Kummer connecting coboundary
`δ_{F, m} : Fˣ → H¹_cont(G_F, μ_m)`. Together with Hilbert's Theorem 90
(`H¹_cont(G_F, (Fˢ)ˣ) = 0`), exactness of the continuous cohomology sequence identifies the kernel
of `δ_{F, p^n}` with `(Fˣ)^{p^n}` and proves surjectivity onto `H¹_cont(G_F, μ_{p^n})`, yielding
the Kummer connecting isomorphism `Fˣ ⧸ (Fˣ)^{p^n} ≃* H¹_cont(G_F, μ_{p^n})`.

We establish:
1. Prime-power invertibility in `F` away from `ringChar F = p`, cyclicity and cardinality `p ^ n`
   of `μ_{p^n}`, Hilbert's Theorem 90 on `(Fˢ)ˣ`, and the additive and prime-power Kummer
   connecting coboundaries `KummerGalois.coboundary` and `KummerGalois.primePowCoboundary`.
2. Explicit cocycle representation `g ↦ g α / α` for any `p ^ n`-th root `α` in `(Fˢ)ˣ`,
   homomorphism and `p ^ n`-torsion laws, exact kernel characterization, surjectivity, the Kummer
   connecting isomorphism `KummerGalois.primePowCoboundaryIso`, and the continuous-character
   identification when `F` contains a primitive `p ^ n`-th root of unity.
3. Functoriality under field extensions (restriction naturality and radical splitting criterion),
   finite-extension corestriction–norm compatibility `cor (δ_L b) = δ_F (N_{L/F} b)`, and
   projective level-change compatibility along `μ_{p^n} → μ_{p^k}` (`ζ ↦ ζ ^ (p ^ (n - k))`) for
   `k ≤ n`.
4. Concrete rational witnesses over `ℚ` at `p = 2`, `n = 1, 2` (`-1`, `2`, `-2`, and `4`), and
   sharpness of the characteristic hypothesis over `K = RatFunc (ZMod p)` (`ringChar K = p`), where
   `H¹_cont(G_K, μ_p)` is trivial while `Kˣ ⧸ (Kˣ)^p` is nontrivial via `RatFunc.X`.

All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

* `KummerGalois.isUnit_prime_pow_of_ringChar_ne`, `KummerGalois.neZero_prime_pow`: prime-power
  invertibility in `F` when `ringChar F ≠ p`.
* `KummerGalois.coboundary`, `KummerGalois.primePowCoboundaryHom`,
  `KummerGalois.primePowCoboundary`: additive and prime-power Kummer connecting coboundaries.
* `KummerGalois.coboundaryIso`, `KummerGalois.primePowCoboundaryIso`,
  `KummerGalois.coboundaryAddIso`, `KummerGalois.primePowCoboundaryAddIso`: multiplicative and
  additive Kummer connecting isomorphisms `Fˣ ⧸ (Fˣ)^{p^n} ≃ H¹(G_F, μ_{p^n})`.
* `KummerGalois.primePowCoboundary_eq_zero_iff`, `KummerGalois.primePowCoboundary_surjective`,
  `KummerGalois.primePowCoboundary_eq_cocycleClass`,
  `KummerGalois.nsmul_primePowCoboundary_eq_zero`: kernel, surjectivity, cocycle formula, and
  `p ^ n`-torsion annihilation.
* `KummerGalois.resHom`, `KummerGalois.corHom`, `KummerGalois.levelChangeHom`,
  `KummerGalois.resHom_primePowCoboundary`, `KummerGalois.corHom_primePowCoboundary`,
  `KummerGalois.levelChangeHom_primePowCoboundary`: restriction, corestriction–norm, and
  prime-power level-change compatibilities.
* `KummerGalois.rat_coboundary_two_one_neg_one_ne_zero`,
  `KummerGalois.rat_coboundary_two_one_two_ne_zero`,
  `KummerGalois.rat_coboundary_two_one_neg_one_ne_two`,
  `KummerGalois.rat_coboundary_two_two_four_ne_zero`: classical `ℚ` witnesses at `p = 2, n = 1, 2`.
* `KummerGalois.subsingleton_H1_kummerCoeff_ratFunc`,
  `KummerGalois.nontrivial_powerQuotient_ratFunc`,
  `KummerGalois.not_injective_powerQuotient_to_H1_ratFunc`: characteristic-`p` failure over
  `RatFunc (ZMod p)`.

## Source correspondence

- References: J. Tate (1976), *Invent. Math.* 36, 257–274, and C. A. Weibel (2013), *The K-Book*,
  Ch. III.6.
- `\label{sec:mh-kt-kummer-coboundary}`:
  - `\label{lem:mh-kt-prime-pow-invertible}`: `KummerGalois.neZero_prime_pow`,
    `KummerGalois.isUnit_prime_of_ringChar_ne`, `KummerGalois.isUnit_prime_pow_of_ringChar_ne`,
    `KummerGalois.neZero_prime_pow_cast`, `KummerGalois.ringChar_ne_of_algebra`,
    `KummerGalois.primePowKummerCoeffAddEquivZMod`, `KummerGalois.natCard_primePow_kummerCoeff`.
  - `\label{thm:mh-kt-kummer-ses-hilbert90}`: `KummerGalois.primePowShortExact`,
    `KummerGalois.exists_separableClosure_root_of_isUnit`,
    `KummerGalois.exists_separableClosure_root_prime_pow`,
    `KummerGalois.hilbert90_unitsCoeff_subsingleton`,
    `KummerGalois.hilbert90_closedSubgroup_subsingleton`.
  - `\label{def:mh-kt-kummer-coboundary}`: `KummerGalois.coboundary`,
    `KummerGalois.coboundary_apply`, `KummerGalois.primePowCoboundaryHom`,
    `KummerGalois.primePowCoboundary`, `KummerGalois.primePowCoboundary_eq_coboundary`,
    `KummerGalois.primePowCoboundaryHom_ofMul`.
  - `\label{prop:mh-kt-kummer-cocycle-laws}`: `KummerGalois.coboundary_eq_cocycleClass`,
    `KummerGalois.primePowCoboundary_eq_cocycleClass`, `KummerGalois.primePowCoboundary_mul`,
    `KummerGalois.primePowCoboundary_one`, `KummerGalois.primePowCoboundary_inv`,
    `KummerGalois.primePowCoboundary_div`, `KummerGalois.primePowCoboundary_pow`,
    `KummerGalois.primePowCoboundary_zpow`, `KummerGalois.primePowCoboundary_pow_self`,
    `KummerGalois.nsmul_H1_primePow_eq_zero`, `KummerGalois.nsmul_primePowCoboundary_eq_zero`,
    `KummerGalois.primePowCoboundary_zero_level`.
  - `\label{thm:mh-kt-kummer-isomorphism}`: `KummerGalois.ker_coboundary`,
    `KummerGalois.coboundary_eq_zero_iff`, `KummerGalois.ker_primePowCoboundaryHom`,
    `KummerGalois.primePowCoboundary_eq_zero_iff`, `KummerGalois.primePowCoboundary_eq_iff`,
    `KummerGalois.coboundary_surjective`, `KummerGalois.primePowCoboundary_surjective`,
    `KummerGalois.coboundaryIso`, `KummerGalois.coboundaryIso_mk`,
    `KummerGalois.coboundaryAddIso`, `KummerGalois.coboundaryAddIso_ofMul_mk`,
    `KummerGalois.primePowCoboundaryIso`, `KummerGalois.primePowCoboundaryIso_mk`,
    `KummerGalois.primePowCoboundaryAddIso`, `KummerGalois.primePowCoboundaryAddIso_ofMul_mk`,
    `KummerGalois.primePowHomEquivOfPrimitiveRoot`,
    `KummerGalois.primePowCoboundaryIso_to_hom_of_isPrimitiveRoot`.
  - `\label{def:mh-kt-res-cor-level}`: `KummerGalois.resHom`, `KummerGalois.resHom_apply`,
    `KummerGalois.corHom`, `KummerGalois.corHom_apply`,
    `KummerGalois.kummerCoeffPow_prime_pow_apply`, `KummerGalois.levelChangeHom`,
    `KummerGalois.levelChangeHom_apply`, `KummerGalois.powerSubgroup_prime_pow_antitone`,
    `KummerGalois.powerQuotientLevelHom`, `KummerGalois.powerQuotientLevelHom_mk`.
  - `\label{thm:mh-kt-res-cor-naturality}`: `KummerGalois.resHom_coboundary`,
    `KummerGalois.resHom_primePowCoboundary`, `KummerGalois.kummerRes_primePowCoboundaryIso`,
    `KummerGalois.resHom_primePowCoboundary_eq_zero_iff`, `KummerGalois.corHom_coboundary`,
    `KummerGalois.corHom_primePowCoboundary`, `KummerGalois.corHom_primePowCoboundary_mk0_norm`,
    `KummerGalois.kummerCor_primePowCoboundaryIso`.
  - `\label{thm:mh-kt-level-change}`: `KummerGalois.levelChangeHom_primePowCoboundary`,
    `KummerGalois.levelChangeHom_surjective`, `KummerGalois.levelChangeHom_refl`,
    `KummerGalois.levelChangeHom_comp`, `KummerGalois.levelChangeHom_primePowCoboundaryAddIso`.
  - `\label{prop:mh-kt-rational-witness}`: `KummerGalois.ringChar_rat_ne_two`,
    `KummerGalois.ratUnitTwo`, `KummerGalois.val_ratUnitTwo`,
    `KummerGalois.not_exists_sq_eq_neg_one_rat`, `KummerGalois.not_exists_sq_eq_two_rat`,
    `KummerGalois.not_exists_sq_eq_neg_two_rat`,
    `KummerGalois.rat_coboundary_two_one_neg_one_ne_zero`,
    `KummerGalois.rat_coboundary_two_one_two_ne_zero`,
    `KummerGalois.rat_coboundary_two_one_neg_two_ne_zero`,
    `KummerGalois.rat_coboundary_two_one_neg_one_ne_two`,
    `KummerGalois.rat_coboundary_two_two_neg_one_ne_zero`,
    `KummerGalois.rat_coboundary_two_two_two_ne_zero`,
    `KummerGalois.rat_coboundary_two_two_neg_one_ne_two`,
    `KummerGalois.rat_coboundary_two_two_four_ne_zero`,
    `KummerGalois.rat_levelChange_two_one_four_eq_zero`.
  - `\label{thm:mh-kt-char-p-counterexample}`: `KummerGalois.ratFunc_ringChar_eq`,
    `KummerGalois.subsingleton_kummerCoeff_ratFunc`,
    `KummerGalois.subsingleton_H1_kummerCoeff_ratFunc`, `KummerGalois.ratFuncXUnit`,
    `KummerGalois.val_ratFuncXUnit`, `KummerGalois.intDegree_units_pow`,
    `KummerGalois.ratFuncXUnit_not_mem_powerSubgroup`,
    `KummerGalois.nontrivial_powerQuotient_ratFunc`,
    `KummerGalois.not_injective_powerQuotient_to_H1_ratFunc`,
    `KummerGalois.isEmpty_powerQuotient_mulEquiv_H1_ratFunc`.
-/

public section

noncomputable section

namespace PaperLib.TateGaloisSymbol.KummerGalois

open TauCeti ContCohomology

universe u v

/-! ### 1. Invertibility, roots-of-unity coefficients, Hilbert 90, and Kummer coboundary -/

section Setup

/-- Every natural power `p ^ n` of a prime number `p` is nonzero. -/
theorem neZero_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) : NeZero (p ^ n) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpow : p ^ n ≠ 0 := pow_ne_zero n hp0
  exact ⟨hpow⟩

/-- A prime `p` distinct from `ringChar F` casts to an invertible element of the field `F`. -/
theorem isUnit_prime_of_ringChar_ne (F : Type u) [Field F] {p : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) : IsUnit (p : F) := by
  have hp0 : (p : F) ≠ 0 := by
    intro hzero
    have heq : ringChar F = p := CharP.ringChar_of_prime_eq_zero hp hzero
    exact hchar heq
  exact hp0.isUnit

/-- Every prime power `p ^ n` casts to an invertible element of a field `F` when
`ringChar F ≠ p`. -/
theorem isUnit_prime_pow_of_ringChar_ne (F : Type u) [Field F] {p : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (n : ℕ) :
    IsUnit (((p ^ n : ℕ) : F)) := by
  have hpUnit : IsUnit (p : F) := isUnit_prime_of_ringChar_ne F hp hchar
  rw [Nat.cast_pow]
  exact hpUnit.pow n

/-- Under `ringChar F ≠ p`, the cast of `p ^ n` into `F` satisfies `NeZero`. -/
theorem neZero_prime_pow_cast (F : Type u) [Field F] {p : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (n : ℕ) :
    NeZero (((p ^ n : ℕ) : F)) := by
  have hunit : IsUnit (((p ^ n : ℕ) : F)) :=
    isUnit_prime_pow_of_ringChar_ne F hp hchar n
  exact ⟨hunit.ne_zero⟩

/-- Any field extension `L / F` preserves the condition `ringChar ≠ p`. -/
theorem ringChar_ne_of_algebra (F : Type u) (L : Type v) [Field F] [Field L]
    [Algebra F L] {p : ℕ} (hchar : ringChar F ≠ p) : ringChar L ≠ p := by
  have hring : ringChar F = ringChar L := Algebra.ringChar_eq F L
  rw [← hring]
  exact hchar

/-- Non-canonical additive equivalence between the discrete `G_F`-module `μ_{p^n}(Fˢ)` and
`ZMod (p ^ n)` when `ringChar F ≠ p`. -/
@[expose]
def primePowKummerCoeffAddEquivZMod (F : Type u) [Field F] {p : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (n : ℕ) :
    TauCeti.KummerCoeff F (p ^ n) ≃+ ZMod (p ^ n) :=
  TauCeti.kummerCoeffAddEquivZMod (isUnit_prime_pow_of_ringChar_ne F hp hchar n)

/-- When `ringChar F ≠ p`, the discrete Kummer coefficient module `μ_{p^n}(Fˢ)` has cardinality
`p ^ n`. -/
theorem natCard_primePow_kummerCoeff (F : Type u) [Field F] {p : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (n : ℕ) :
    Nat.card (TauCeti.KummerCoeff F (p ^ n)) = p ^ n := by
  have heq : Nat.card (TauCeti.KummerCoeff F (p ^ n)) = Nat.card (ZMod (p ^ n)) :=
    Nat.card_congr (primePowKummerCoeffAddEquivZMod F hp hchar n).toEquiv
  rw [heq]
  exact Nat.card_zmod (p ^ n)

/-- The prime-power Kummer short exact sequence `1 → μ_{p^n} → (Fˢ)ˣ → (Fˢ)ˣ → 1` of discrete
`G_F`-modules when `ringChar F ≠ p`. -/
@[expose]
def primePowShortExact (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    ContCohomology.DiscreteShortExact (AbsoluteGaloisGroup F)
      (TauCeti.KummerCoeff F (p ^ n)) (TauCeti.UnitsCoeff F) (TauCeti.UnitsCoeff F) :=
  TauCeti.kummerShortExact F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)

/-- When `m` is invertible in `F`, every unit `a : Fˣ` admits an `m`-th root in
`(SeparableClosure F)ˣ`. -/
theorem exists_separableClosure_root_of_isUnit (F : Type u) [Field F] {m : ℕ}
    (hm : IsUnit (m : F)) (a : Fˣ) :
    ∃ α : (SeparableClosure F)ˣ,
      α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a :=
  TauCeti.exists_pow_eq_units_map hm a

/-- When `ringChar F ≠ p`, every unit `a : Fˣ` admits a `p ^ n`-th root in
`(SeparableClosure F)ˣ` via surjectivity of the projection in `primePowShortExact`. -/
theorem exists_separableClosure_root_prime_pow (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    ∃ α : (SeparableClosure F)ˣ,
      α ^ (p ^ n) = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a := by
  obtain ⟨x, hx⟩ := (primePowShortExact F p n hp hchar).proj_surjective
    (Additive.ofMul (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a))
  refine ⟨Additive.toMul x, ?_⟩
  have hproj : (primePowShortExact F p n hp hchar).proj = TauCeti.unitsCoeffPow F (p ^ n) :=
    TauCeti.kummerShortExact_proj F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)
  rw [hproj] at hx
  have hx' := congrArg Additive.toMul hx
  rwa [TauCeti.toMul_unitsCoeffPow, toMul_ofMul] at hx'

/-- **Hilbert's Theorem 90 for the absolute Galois group**: `H¹_cont(G_F, (Fˢ)ˣ)` is a
subsingleton. -/
theorem hilbert90_unitsCoeff_subsingleton (F : Type u) [Field F] :
    Subsingleton (ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F)) :=
  TauCeti.subsingleton_H1_unitsCoeff F

/-- **Hilbert's Theorem 90 for closed subgroups**: `H¹_cont(N, (Fˢ)ˣ)` is a subsingleton for
every closed subgroup `N` of `AbsoluteGaloisGroup F`. -/
theorem hilbert90_closedSubgroup_subsingleton (F : Type u) [Field F]
    (N : Subgroup (AbsoluteGaloisGroup F))
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup F))) :
    Subsingleton (ContCohomology.H1 N (TauCeti.UnitsCoeff F)) :=
  TauCeti.subsingleton_H1_unitsCoeff_of_isClosed F N hN

/-- **The additive Kummer connecting coboundary** `Additive Fˣ →+ H¹_cont(G_F, μ_m)` for an
exponent `m` invertible in `F`. -/
@[expose]
def coboundary (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Additive Fˣ →+ ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) where
  toFun x := Multiplicative.toAdd (TauCeti.kummerMap F m hm (Additive.toMul x))
  map_zero' := by
    rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by
    rw [toMul_add, map_mul, toAdd_mul]

/-- Evaluation of `coboundary` in terms of `TauCeti.kummerMap`. -/
theorem coboundary_apply (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (x : Additive Fˣ) :
    coboundary F m hm x =
      Multiplicative.toAdd (TauCeti.kummerMap F m hm (Additive.toMul x)) :=
  rfl

/-- Bundled additive homomorphism form of the prime-power Kummer connecting coboundary
`Additive Fˣ →+ H¹_cont(G_F, μ_{p^n})`. -/
@[expose]
def primePowCoboundaryHom (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    Additive Fˣ →+
      ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n)) :=
  coboundary F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)

/-- **The prime-power Kummer connecting coboundary** `δ_{F, p^n} : Fˣ → H¹_cont(G_F, μ_{p^n})`
for a prime `p` with `ringChar F ≠ p` and `n : ℕ`. -/
@[expose]
def primePowCoboundary (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n)) :=
  primePowCoboundaryHom F p n hp hchar (Additive.ofMul a)

/-- `primePowCoboundary` is `coboundary` at exponent `m = p ^ n` applied to `Additive.ofMul a`. -/
theorem primePowCoboundary_eq_coboundary (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundary F p n hp hchar a =
      coboundary F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)
        (Additive.ofMul a) :=
  rfl

/-- Evaluating `primePowCoboundaryHom` on `Additive.ofMul a` yields `primePowCoboundary`. -/
@[simp]
theorem primePowCoboundaryHom_ofMul (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundaryHom F p n hp hchar (Additive.ofMul a) =
      primePowCoboundary F p n hp hchar a :=
  rfl

end Setup

/-! ### 2. Explicit cocycle formula, group laws, and the Kummer connecting isomorphism -/

section Isomorphism

/-- For any chosen `m`-th root `α ∈ (Fˢ)ˣ` of `a ∈ Fˣ`, `coboundary` sends `a` to the explicit
Kummer cocycle class `g ↦ g α / α`. -/
theorem coboundary_eq_cocycleClass (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    {a : Fˣ} {α : (SeparableClosure F)ˣ}
    (hα : α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a) :
    coboundary F m hm (Additive.ofMul a) = TauCeti.kummerCocycleClass hα := by
  rw [coboundary_apply, toMul_ofMul]
  exact TauCeti.kummerMap_eq_kummerCocycleClass hm hα

/-- **Explicit cocycle representation of `primePowCoboundary`**: for any chosen `p ^ n`-th root
`α ∈ (SeparableClosure F)ˣ` of `a ∈ Fˣ`, `δ_{F, p^n}(a)` is represented by the continuous
`1`-cocycle `g ↦ g α / α`. -/
theorem primePowCoboundary_eq_cocycleClass (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) {a : Fˣ} {α : (SeparableClosure F)ˣ}
    (hα : α ^ (p ^ n) = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a) :
    primePowCoboundary F p n hp hchar a = TauCeti.kummerCocycleClass hα := by
  rw [primePowCoboundary_eq_coboundary]
  exact coboundary_eq_cocycleClass F (p ^ n)
    (isUnit_prime_pow_of_ringChar_ne F hp hchar n) hα

/-- Multiplicativity-to-additivity of `primePowCoboundary`:
`δ(a * b) = δ(a) + δ(b)`. -/
@[simp]
theorem primePowCoboundary_mul (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowCoboundary F p n hp hchar (a * b) =
      primePowCoboundary F p n hp hchar a + primePowCoboundary F p n hp hchar b := by
  rw [← primePowCoboundaryHom_ofMul, ofMul_mul, map_add]
  rw [primePowCoboundaryHom_ofMul, primePowCoboundaryHom_ofMul]

/-- `primePowCoboundary` sends the multiplicative identity `1 : Fˣ` to `0`. -/
@[simp]
theorem primePowCoboundary_one (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    primePowCoboundary F p n hp hchar 1 = 0 := by
  rw [← primePowCoboundaryHom_ofMul, ofMul_one, map_zero]

/-- `primePowCoboundary` sends `a⁻¹` to `-δ(a)`. -/
@[simp]
theorem primePowCoboundary_inv (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundary F p n hp hchar a⁻¹ = -primePowCoboundary F p n hp hchar a := by
  rw [← primePowCoboundaryHom_ofMul, ofMul_inv, map_neg, primePowCoboundaryHom_ofMul]

/-- `primePowCoboundary` sends `a / b` to `δ(a) - δ(b)`. -/
@[simp]
theorem primePowCoboundary_div (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowCoboundary F p n hp hchar (a / b) =
      primePowCoboundary F p n hp hchar a - primePowCoboundary F p n hp hchar b := by
  rw [div_eq_mul_inv, primePowCoboundary_mul, primePowCoboundary_inv, sub_eq_add_neg]

/-- `primePowCoboundary` sends natural-number powers `a ^ k` to `k • δ(a)`. -/
@[simp]
theorem primePowCoboundary_pow (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) (k : ℕ) :
    primePowCoboundary F p n hp hchar (a ^ k) =
      k • primePowCoboundary F p n hp hchar a := by
  rw [← primePowCoboundaryHom_ofMul, ofMul_pow, map_nsmul, primePowCoboundaryHom_ofMul]

/-- `primePowCoboundary` sends integer powers `a ^ r` to `r • δ(a)`. -/
@[simp]
theorem primePowCoboundary_zpow (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) (r : ℤ) :
    primePowCoboundary F p n hp hchar (a ^ r) =
      r • primePowCoboundary F p n hp hchar a := by
  rw [← primePowCoboundaryHom_ofMul, ofMul_zpow, map_zsmul, primePowCoboundaryHom_ofMul]

/-- Every continuous cohomology class in `H¹_cont(G_F, μ_{p^n})` is annihilated by `p ^ n`. -/
theorem nsmul_H1_primePow_eq_zero (F : Type u) [Field F] (p n : ℕ)
    (ξ : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n))) :
    (p ^ n) • ξ = 0 := by
  refine ContCohomology.nsmul_H1_eq_zero (fun x ↦ ?_) ξ
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [toMul_nsmul, toMul_zero, Subgroup.coe_pow, OneMemClass.coe_one]
  exact (mem_rootsOfUnity (p ^ n) _).mp x.toMul.2

/-- **Torsion annihilation**: `(p ^ n) • δ_{F, p^n}(a) = 0` for every `a : Fˣ`. -/
theorem nsmul_primePowCoboundary_eq_zero (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    (p ^ n) • primePowCoboundary F p n hp hchar a = 0 :=
  nsmul_H1_primePow_eq_zero F p n (primePowCoboundary F p n hp hchar a)

/-- Every `p ^ n`-th power in `Fˣ` has trivial Kummer coboundary class. -/
theorem primePowCoboundary_pow_self (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundary F p n hp hchar (a ^ (p ^ n)) = 0 := by
  rw [primePowCoboundary_pow]
  exact nsmul_primePowCoboundary_eq_zero F p n hp hchar a

/-- At level `n = 0` (`p ^ 0 = 1`), `primePowCoboundary` vanishes identically. -/
@[simp]
theorem primePowCoboundary_zero_level (F : Type u) [Field F] (p : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundary F p 0 hp hchar a = 0 := by
  simpa only [pow_zero, one_smul] using nsmul_primePowCoboundary_eq_zero F p 0 hp hchar a

/-- The additive kernel of `coboundary F m hm` is `(Fˣ)^m` viewed as an additive subgroup. -/
theorem ker_coboundary (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    (coboundary F m hm).ker = (TauCeti.powerSubgroup Fˣ m).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, coboundary_apply, toAdd_eq_zero]
  rw [← MonoidHom.mem_ker, TauCeti.ker_kummerMap hm, Additive.mem_toAddSubgroup]

/-- Pointwise kernel criterion for `coboundary`: `δ_{F, m}(a) = 0` iff `a` is an `m`-th power in
`Fˣ`. -/
theorem coboundary_eq_zero_iff (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a : Fˣ) :
    coboundary F m hm (Additive.ofMul a) = 0 ↔ ∃ c : Fˣ, c ^ m = a := by
  rw [coboundary_apply, toAdd_eq_zero]
  exact TauCeti.kummerMap_eq_one_iff hm a

/-- The kernel of `primePowCoboundaryHom` is the additive subgroup `(Fˣ)^{p^n}`. -/
theorem ker_primePowCoboundaryHom (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    (primePowCoboundaryHom F p n hp hchar).ker =
      (TauCeti.powerSubgroup Fˣ (p ^ n)).toAddSubgroup :=
  ker_coboundary F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)

/-- **Exact kernel characterization of `primePowCoboundary`**: `δ_{F, p^n}(a) = 0` iff `a` is a
`p ^ n`-th power in `Fˣ`. -/
theorem primePowCoboundary_eq_zero_iff (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundary F p n hp hchar a = 0 ↔ ∃ c : Fˣ, c ^ (p ^ n) = a := by
  rw [primePowCoboundary_eq_coboundary]
  exact coboundary_eq_zero_iff F (p ^ n)
    (isUnit_prime_pow_of_ringChar_ne F hp hchar n) a

/-- Two units `a, b : Fˣ` have the same prime-power Kummer class iff `a * b⁻¹` is a `p ^ n`-th
power in `Fˣ`. -/
theorem primePowCoboundary_eq_iff (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a b : Fˣ) :
    primePowCoboundary F p n hp hchar a = primePowCoboundary F p n hp hchar b ↔
      ∃ c : Fˣ, c ^ (p ^ n) = a * b⁻¹ := by
  rw [← sub_eq_zero, ← primePowCoboundary_div, div_eq_mul_inv]
  exact primePowCoboundary_eq_zero_iff F p n hp hchar (a * b⁻¹)

/-- **Surjectivity of `coboundary`** onto `H¹_cont(G_F, μ_m)`, deduced from Hilbert's Theorem 90
on `(Fˢ)ˣ`. -/
theorem coboundary_surjective (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Function.Surjective (coboundary F m hm) := by
  intro ξ
  obtain ⟨a, ha⟩ := TauCeti.kummerMap_surjective hm (Multiplicative.ofAdd ξ)
  refine ⟨Additive.ofMul a, ?_⟩
  rw [coboundary_apply, toMul_ofMul, ha, toAdd_ofAdd]

/-- **Surjectivity of `primePowCoboundary`** onto `H¹_cont(G_F, μ_{p^n})`. -/
theorem primePowCoboundary_surjective (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    Function.Surjective (primePowCoboundary F p n hp hchar) := by
  intro ξ
  obtain ⟨x, hx⟩ :=
    coboundary_surjective F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n) ξ
  refine ⟨Additive.toMul x, ?_⟩
  rw [primePowCoboundary_eq_coboundary, ofMul_toMul]
  exact hx

/-- **The Kummer connecting isomorphism** `Fˣ ⧸ (Fˣ)^m ≃* Multiplicative H¹_cont(G_F, μ_m)` for
an exponent `m` invertible in `F`. -/
@[expose]
def coboundaryIso (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Fˣ ⧸ TauCeti.powerSubgroup Fˣ m ≃*
      Multiplicative (ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :=
  TauCeti.kummerIso F m hm

/-- `coboundaryIso` sends the coset of `a : Fˣ` to the multiplicative wrapper of
`coboundary F m hm (Additive.ofMul a)`. -/
theorem coboundaryIso_mk (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) (a : Fˣ) :
    coboundaryIso F m hm (QuotientGroup.mk a) =
      Multiplicative.ofAdd (coboundary F m hm (Additive.ofMul a)) := by
  rw [coboundaryIso, TauCeti.kummerIso_mk, coboundary_apply, toMul_ofMul, ofAdd_toAdd]

/-- Additive form of the Kummer connecting isomorphism:
`Additive (Fˣ ⧸ (Fˣ)^m) ≃+ H¹_cont(G_F, μ_m)`. -/
@[expose]
def coboundaryAddIso (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Additive (Fˣ ⧸ TauCeti.powerSubgroup Fˣ m) ≃+
      ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) where
  toFun x := Multiplicative.toAdd (coboundaryIso F m hm (Additive.toMul x))
  invFun ξ := Additive.ofMul ((coboundaryIso F m hm).symm (Multiplicative.ofAdd ξ))
  left_inv x := by
    dsimp only
    rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, ofMul_toMul]
  right_inv ξ := by
    dsimp only
    rw [toMul_ofMul, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_add' x y := by
    rw [toMul_add, map_mul, toAdd_mul]

/-- `coboundaryAddIso` sends the additive coset of `a : Fˣ` to `coboundary F m hm`. -/
theorem coboundaryAddIso_ofMul_mk (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (a : Fˣ) :
    coboundaryAddIso F m hm (Additive.ofMul (QuotientGroup.mk a)) =
      coboundary F m hm (Additive.ofMul a) := by
  change Multiplicative.toAdd (coboundaryIso F m hm (QuotientGroup.mk a)) = _
  rw [coboundaryIso_mk, toAdd_ofAdd]

/-- **The prime-power Kummer connecting isomorphism**
`Fˣ ⧸ (Fˣ)^{p^n} ≃* Multiplicative H¹_cont(G_F, μ_{p^n})` for `p` prime and `ringChar F ≠ p`. -/
@[expose]
def primePowCoboundaryIso (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    Fˣ ⧸ TauCeti.powerSubgroup Fˣ (p ^ n) ≃*
      Multiplicative
        (ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n))) :=
  coboundaryIso F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)

/-- `primePowCoboundaryIso` sends the coset `QuotientGroup.mk a` to
`Multiplicative.ofAdd (primePowCoboundary F p n hp hchar a)`. -/
@[simp]
theorem primePowCoboundaryIso_mk (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundaryIso F p n hp hchar (QuotientGroup.mk a) =
      Multiplicative.ofAdd (primePowCoboundary F p n hp hchar a) := by
  rw [primePowCoboundaryIso, coboundaryIso_mk, primePowCoboundary_eq_coboundary]

/-- Additive form of the prime-power Kummer connecting isomorphism:
`Additive (Fˣ ⧸ (Fˣ)^{p^n}) ≃+ H¹_cont(G_F, μ_{p^n})`. -/
@[expose]
def primePowCoboundaryAddIso (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) :
    Additive (Fˣ ⧸ TauCeti.powerSubgroup Fˣ (p ^ n)) ≃+
      ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n)) :=
  coboundaryAddIso F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n)

/-- `primePowCoboundaryAddIso` sends the additive coset of `a : Fˣ` to
`primePowCoboundary F p n hp hchar a`. -/
@[simp]
theorem primePowCoboundaryAddIso_ofMul_mk (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (a : Fˣ) :
    primePowCoboundaryAddIso F p n hp hchar (Additive.ofMul (QuotientGroup.mk a)) =
      primePowCoboundary F p n hp hchar a := by
  rw [primePowCoboundaryAddIso, coboundaryAddIso_ofMul_mk, primePowCoboundary_eq_coboundary]

/-- When `F` contains a primitive `p ^ n`-th root of unity `ζ`, `G_F` acts trivially on `μ_{p^n}`
and `H¹_cont(G_F, μ_{p^n})` identifies additively with continuous homomorphisms
`G_F →ₜ* Multiplicative (μ_{p^n})`. -/
@[expose]
def primePowHomEquivOfPrimitiveRoot (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n)) ≃+
      Additive
        (ContinuousMonoidHom (AbsoluteGaloisGroup F)
          (Multiplicative (TauCeti.KummerCoeff F (p ^ n)))) :=
  have : NeZero (p ^ n) := neZero_prime_pow hp n
  ContCohomology.H1EquivOfSmulEqSelf (TauCeti.smul_kummerCoeff_eq_self hζ)

/-- Over a field `F` (`ringChar F ≠ p`) containing a primitive `p ^ n`-th root of unity `ζ`,
transporting `primePowCoboundaryIso` along `primePowHomEquivOfPrimitiveRoot` evaluates on any
chosen `p ^ n`-th root `α` of `a` as the continuous Kummer character `g ↦ g α / α`. -/
theorem primePowCoboundaryIso_to_hom_of_isPrimitiveRoot (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) {ζ : F} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {a : Fˣ} {α : (SeparableClosure F)ˣ}
    (hα : α ^ (p ^ n) = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)
    (g : AbsoluteGaloisGroup F) :
    ((Additive.toMul
        (primePowHomEquivOfPrimitiveRoot F p n hp hζ
          (Multiplicative.toAdd
            (primePowCoboundaryIso F p n hp hchar (QuotientGroup.mk a)))) g).toAdd.toMul :
        (SeparableClosure F)ˣ) = g • α * α⁻¹ := by
  have : NeZero (p ^ n) := neZero_prime_pow hp n
  rw [primePowCoboundaryIso_mk, toAdd_ofAdd]
  rw [primePowCoboundary_eq_cocycleClass F p n hp hchar hα]
  rw [TauCeti.kummerCocycleClass_def, primePowHomEquivOfPrimitiveRoot]
  rw [QuotientAddGroup.mk'_apply, ContCohomology.H1EquivOfSmulEqSelf_mk]
  rw [ContCohomology.Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]
  exact TauCeti.toMul_kummerCocycle hα g

end Isomorphism

/-! ### 3. Naturality, corestriction–norm compatibility, and prime-power level change -/

section Functoriality

/-- Additive restriction homomorphism `H¹_cont(G_F, μ_m) →+ H¹_cont(G_L, μ_m)` along an
`F`-algebra embedding `σ : L →ₐ[F] SeparableClosure F`. -/
@[expose]
def resHom (F : Type u) [Field F] (m : ℕ) (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) :
    ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) →+
      ContCohomology.H1 (AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m) where
  toFun ξ := Multiplicative.toAdd (TauCeti.kummerRes F m L σ (Multiplicative.ofAdd ξ))
  map_zero' := by
    rw [ofAdd_zero, map_one, toAdd_one]
  map_add' x y := by
    rw [ofAdd_add, map_mul, toAdd_mul]

/-- Evaluation of `resHom` in terms of `TauCeti.kummerRes`. -/
theorem resHom_apply (F : Type u) [Field F] (m : ℕ) (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F)
    (ξ : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    resHom F m L σ ξ =
      Multiplicative.toAdd (TauCeti.kummerRes F m L σ (Multiplicative.ofAdd ξ)) :=
  rfl

/-- Additive corestriction homomorphism `H¹_cont(G_L, μ_m) →+ H¹_cont(G_F, μ_m)` along an
`F`-algebra embedding `σ : L →ₐ[F] SeparableClosure F` of a finite extension `L / F`. -/
@[expose]
def corHom (F : Type u) [Field F] (m : ℕ) (L : Type v) [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F) :
    ContCohomology.H1 (AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m) →+
      ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) where
  toFun ξ := Multiplicative.toAdd (TauCeti.kummerCor F m L σ (Multiplicative.ofAdd ξ))
  map_zero' := by
    rw [ofAdd_zero, map_one, toAdd_one]
  map_add' x y := by
    rw [ofAdd_add, map_mul, toAdd_mul]

/-- Evaluation of `corHom` in terms of `TauCeti.kummerCor`. -/
theorem corHom_apply (F : Type u) [Field F] (m : ℕ) (L : Type v) [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F)
    (ξ : ContCohomology.H1 (AbsoluteGaloisGroup L) (TauCeti.KummerCoeff L m)) :
    corHom F m L σ ξ =
      Multiplicative.toAdd (TauCeti.kummerCor F m L σ (Multiplicative.ofAdd ξ)) :=
  rfl

/-- For `k ≤ n` and `p` prime, `TauCeti.kummerCoeffPow` along `p ^ k ∣ p ^ n` raises every
`p ^ n`-th root of unity in `SeparableClosure F` to the power `p ^ (n - k)`. -/
theorem kummerCoeffPow_prime_pow_apply (F : Type u) [Field F] {p k n : ℕ}
    (hp : p.Prime) (hk : k ≤ n) (x : TauCeti.KummerCoeff F (p ^ n)) :
    ((TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hk) x).toMul : (SeparableClosure F)ˣ) =
      (x.toMul : (SeparableClosure F)ˣ) ^ (p ^ (n - k)) := by
  rw [TauCeti.coe_toMul_kummerCoeffPow]
  rw [Nat.pow_div hk hp.pos]

/-- **Prime-power level-change homomorphism**
`H¹_cont(G_F, μ_{p^n}) →+ H¹_cont(G_F, μ_{p^k})` for `k ≤ n`, induced by `ζ ↦ ζ ^ (p ^ (n - k))`
(`TauCeti.kummerCoeffPow`). -/
@[expose]
def levelChangeHom (F : Type u) [Field F] (p : ℕ) {k n : ℕ} (hk : k ≤ n) :
    ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n)) →+
      ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ k)) :=
  ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F)
    (TauCeti.KummerCoeff F (p ^ n))
    (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hk))
    continuous_of_discreteTopology

/-- Evaluation of `levelChangeHom` via `ContCohomology.explicitCoeff1`. -/
theorem levelChangeHom_apply (F : Type u) [Field F] (p : ℕ) {k n : ℕ} (hk : k ≤ n)
    (ξ : ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n))) :
    levelChangeHom F p hk ξ =
      ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F (p ^ n))
        (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hk))
        continuous_of_discreteTopology ξ :=
  rfl

/-- Inclusion of prime-power subgroups `(G)^{p^n} ≤ (G)^{p^k}` for `k ≤ n`. -/
theorem powerSubgroup_prime_pow_antitone {G : Type u} [CommGroup G] (p : ℕ) {k n : ℕ}
    (hk : k ≤ n) :
    TauCeti.powerSubgroup G (p ^ n) ≤ TauCeti.powerSubgroup G (p ^ k) := by
  intro g hg
  rw [TauCeti.mem_powerSubgroup_iff] at hg ⊢
  obtain ⟨c, rfl⟩ := hg
  refine ⟨c ^ (p ^ (n - k)), ?_⟩
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hk]

/-- Canonical quotient projection `Fˣ ⧸ (Fˣ)^{p^n} →* Fˣ ⧸ (Fˣ)^{p^k}` for `k ≤ n`. -/
@[expose]
def powerQuotientLevelHom (F : Type u) [Field F] (p : ℕ) {k n : ℕ} (hk : k ≤ n) :
    Fˣ ⧸ TauCeti.powerSubgroup Fˣ (p ^ n) →* Fˣ ⧸ TauCeti.powerSubgroup Fˣ (p ^ k) :=
  QuotientGroup.map (TauCeti.powerSubgroup Fˣ (p ^ n))
    (TauCeti.powerSubgroup Fˣ (p ^ k)) (MonoidHom.id Fˣ)
    (powerSubgroup_prime_pow_antitone p hk)

/-- `powerQuotientLevelHom` preserves representatives `QuotientGroup.mk a`. -/
@[simp]
theorem powerQuotientLevelHom_mk (F : Type u) [Field F] (p : ℕ) {k n : ℕ}
    (hk : k ≤ n) (a : Fˣ) :
    powerQuotientLevelHom F p hk (QuotientGroup.mk a) = QuotientGroup.mk a :=
  QuotientGroup.map_mk _ _ _ _ a

/-- **Restriction naturality of `coboundary`** along `σ : L →ₐ[F] SeparableClosure F`. -/
theorem resHom_coboundary (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (L : Type v) [Field L] [Algebra F L] (σ : L →ₐ[F] SeparableClosure F) (a : Fˣ) :
    resHom F m L σ (coboundary F m hm (Additive.ofMul a)) =
      coboundary L m (by simpa using hm.map (algebraMap F L))
        (Additive.ofMul (Units.map (algebraMap F L).toMonoidHom a)) := by
  rw [resHom_apply, coboundary_apply, coboundary_apply, toMul_ofMul, toMul_ofMul, ofAdd_toAdd]
  rw [TauCeti.kummerRes_kummerMap]

/-- **Restriction naturality of `primePowCoboundary`**:
`res_{L/F}(δ_{F, p^n}(a)) = δ_{L, p^n}(algebraMap F L a)`. -/
@[simp]
theorem resHom_primePowCoboundary (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (a : Fˣ) :
    resHom F (p ^ n) L σ (primePowCoboundary F p n hp hchar a) =
      primePowCoboundary L p n hp (ringChar_ne_of_algebra F L hchar)
        (Units.map (algebraMap F L).toMonoidHom a) := by
  rw [primePowCoboundary_eq_coboundary, primePowCoboundary_eq_coboundary]
  exact resHom_coboundary F (p ^ n) (isUnit_prime_pow_of_ringChar_ne F hp hchar n) L σ a

/-- **Restriction square for `primePowCoboundaryIso`** along `σ : L →ₐ[F] SeparableClosure F`. -/
theorem kummerRes_primePowCoboundaryIso (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (x : Fˣ ⧸ TauCeti.powerSubgroup Fˣ (p ^ n)) :
    TauCeti.kummerRes F (p ^ n) L σ (primePowCoboundaryIso F p n hp hchar x) =
      primePowCoboundaryIso L p n hp (ringChar_ne_of_algebra F L hchar)
        (TauCeti.powerClassMap (p ^ n) (Units.map (algebraMap F L).toMonoidHom) x) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [primePowCoboundaryIso_mk, TauCeti.powerClassMap_mk, primePowCoboundaryIso_mk]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, ← resHom_apply, resHom_primePowCoboundary]

/-- **Radical splitting criterion**: `res_{L/F}(δ_{F, p^n}(a)) = 0` iff `a` becomes a `p ^ n`-th
power in `Lˣ`. -/
theorem resHom_primePowCoboundary_eq_zero_iff (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (L : Type v) [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) (a : Fˣ) :
    resHom F (p ^ n) L σ (primePowCoboundary F p n hp hchar a) = 0 ↔
      ∃ b : Lˣ, b ^ (p ^ n) = Units.map (algebraMap F L).toMonoidHom a := by
  rw [resHom_primePowCoboundary]
  exact primePowCoboundary_eq_zero_iff L p n hp (ringChar_ne_of_algebra F L hchar)
    (Units.map (algebraMap F L).toMonoidHom a)

/-- **Corestriction–norm compatibility for `coboundary`** along a finite extension `L / F`. -/
theorem corHom_coboundary (F : Type u) [Field F] (m : ℕ) (L : Type v) [Field L]
    [Algebra F L] [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F)
    (hmL : IsUnit (m : L)) (b : Lˣ) :
    corHom F m L σ (coboundary L m hmL (Additive.ofMul b)) =
      coboundary F m (TauCeti.isUnit_natCast_of_isUnit_natCast (algebraMap F L) hmL)
        (Additive.ofMul (TauCeti.Algebra.normUnits F b)) := by
  rw [corHom_apply, coboundary_apply, coboundary_apply, toMul_ofMul, toMul_ofMul, ofAdd_toAdd]
  rw [TauCeti.kummerCor_kummerMap]

/-- **Corestriction–norm identity for `primePowCoboundary`**: for a finite extension `L / F`,
`cor_{L/F}(δ_{L, p^n}(b)) = δ_{F, p^n}(N_{L/F}(b))` via `TauCeti.Algebra.normUnits`. -/
theorem corHom_primePowCoboundary (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (L : Type v) [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F) (b : Lˣ) :
    corHom F (p ^ n) L σ
        (primePowCoboundary L p n hp (ringChar_ne_of_algebra F L hchar) b) =
      primePowCoboundary F p n hp hchar (TauCeti.Algebra.normUnits F b) := by
  rw [primePowCoboundary_eq_coboundary, primePowCoboundary_eq_coboundary]
  exact corHom_coboundary F (p ^ n) L σ
    (isUnit_prime_pow_of_ringChar_ne L hp (ringChar_ne_of_algebra F L hchar) n) b

/-- Corestriction–norm identity written directly with `Units.mk0 (Algebra.norm F (b : L))`:
`cor_{L/F}(δ_{L, p^n}(b)) = δ_{F, p^n}(Algebra.norm F b)`. -/
theorem corHom_primePowCoboundary_mk0_norm (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (L : Type v) [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F) (b : Lˣ) :
    corHom F (p ^ n) L σ
        (primePowCoboundary L p n hp (ringChar_ne_of_algebra F L hchar) b) =
      primePowCoboundary F p n hp hchar
        (Units.mk0 (Algebra.norm F (b : L))
          (by
            rw [← TauCeti.Algebra.coe_normUnits]
            exact (TauCeti.Algebra.normUnits F b).ne_zero)) := by
  rw [corHom_primePowCoboundary F p n hp hchar L σ b]
  congr 1
  apply Units.ext
  rw [Units.val_mk0, TauCeti.Algebra.coe_normUnits]

/-- **Norm square for `primePowCoboundaryIso`** along a finite extension `L / F`. -/
theorem kummerCor_primePowCoboundaryIso (F : Type u) [Field F] (p n : ℕ)
    (hp : p.Prime) (hchar : ringChar F ≠ p) (L : Type v) [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L →ₐ[F] SeparableClosure F)
    (x : Lˣ ⧸ TauCeti.powerSubgroup Lˣ (p ^ n)) :
    TauCeti.kummerCor F (p ^ n) L σ
        (primePowCoboundaryIso L p n hp (ringChar_ne_of_algebra F L hchar) x) =
      primePowCoboundaryIso F p n hp hchar
        (TauCeti.powerClassMap (p ^ n) (TauCeti.Algebra.normUnits F) x) := by
  induction x using QuotientGroup.induction_on with
  | H b =>
    rw [primePowCoboundaryIso_mk, TauCeti.powerClassMap_mk, primePowCoboundaryIso_mk]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, ← corHom_apply, corHom_primePowCoboundary F p n hp hchar L σ b]

/-- **Change-of-level compatibility of `primePowCoboundary`**: for `k ≤ n`,
`levelChangeHom F p hk (δ_{F, p^n}(a)) = δ_{F, p^k}(a)`. -/
@[simp]
theorem levelChangeHom_primePowCoboundary (F : Type u) [Field F] (p : ℕ) {k n : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (hk : k ≤ n) (a : Fˣ) :
    levelChangeHom F p hk (primePowCoboundary F p n hp hchar a) =
      primePowCoboundary F p k hp hchar a := by
  rw [levelChangeHom_apply, primePowCoboundary_eq_coboundary, primePowCoboundary_eq_coboundary]
  rw [coboundary_apply, coboundary_apply]
  exact TauCeti.explicitCoeff1_kummerCoeffPow_kummerMap
    (isUnit_prime_pow_of_ringChar_ne F hp hchar n) (Nat.pow_dvd_pow p hk) a

/-- When `ringChar F ≠ p`, the prime-power level-change homomorphism
`H¹_cont(G_F, μ_{p^n}) →+ H¹_cont(G_F, μ_{p^k})` is surjective for all `k ≤ n`. -/
theorem levelChangeHom_surjective (F : Type u) [Field F] (p : ℕ) {k n : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (hk : k ≤ n) :
    Function.Surjective (levelChangeHom F p hk) :=
  TauCeti.explicitCoeff1_kummerCoeffPow_surjective
    (isUnit_prime_pow_of_ringChar_ne F hp hchar n) (Nat.pow_dvd_pow p hk)

/-- At `k = n` (`le_rfl`), `levelChangeHom` is the identity on `H¹_cont(G_F, μ_{p^n})`. -/
@[simp]
theorem levelChangeHom_refl (F : Type u) [Field F] {p : ℕ} (hp : p.Prime) (n : ℕ) :
    levelChangeHom F p (le_refl n) = AddMonoidHom.id _ := by
  have hcoeff :
      TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p (le_refl n)) =
        DistribMulActionHom.id (AbsoluteGaloisGroup F) := by
    refine DFunLike.ext _ _ fun x ↦ Additive.toMul.injective (Subtype.ext ?_)
    rw [kummerCoeffPow_prime_pow_apply F hp (le_refl n), Nat.sub_self, pow_zero, pow_one]
    rfl
  have hcongr :
      ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F (p ^ n))
        (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p (le_refl n)))
        continuous_of_discreteTopology =
      ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F (p ^ n))
        (DistribMulActionHom.id (AbsoluteGaloisGroup F))
        continuous_id := by
    rw [hcoeff]
  exact hcongr.trans (ContCohomology.explicitCoeff1_id _ _)

/-- Transitivity of `levelChangeHom` along `j ≤ k ≤ n`: `π_{k, j} ∘ π_{n, k} = π_{n, j}`. -/
theorem levelChangeHom_comp (F : Type u) [Field F] {p j k n : ℕ} (hp : p.Prime)
    (hjk : j ≤ k) (hkn : k ≤ n) :
    (levelChangeHom F p hjk).comp (levelChangeHom F p hkn) =
      levelChangeHom F p (hjk.trans hkn) := by
  have hcoeff :
      (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hjk)).comp
        (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hkn)) =
      TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p (hjk.trans hkn)) := by
    refine DFunLike.ext _ _ fun x ↦ Additive.toMul.injective (Subtype.ext ?_)
    rw [DistribMulActionHom.comp_apply]
    rw [kummerCoeffPow_prime_pow_apply F hp hjk]
    rw [kummerCoeffPow_prime_pow_apply F hp hkn]
    rw [kummerCoeffPow_prime_pow_apply F hp (hjk.trans hkn)]
    rw [← pow_mul, ← pow_add, Nat.sub_add_sub_cancel hkn hjk]
  symm
  refine ( ?_ :
    ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n))
      (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p (hjk.trans hkn)))
      continuous_of_discreteTopology =
    ContCohomology.explicitCoeff1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ n))
      ((TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hjk)).comp
        (TauCeti.kummerCoeffPow F (Nat.pow_dvd_pow p hkn)))
      (continuous_of_discreteTopology.comp continuous_of_discreteTopology)).trans
    (ContCohomology.explicitCoeff1_comp _ _ _ _ _ _)
  rw [hcoeff]

/-- `levelChangeHom` intertwines `primePowCoboundaryAddIso` at levels `n` and `k` with the
canonical power-quotient projection `powerQuotientLevelHom`. -/
theorem levelChangeHom_primePowCoboundaryAddIso (F : Type u) [Field F] (p : ℕ) {k n : ℕ}
    (hp : p.Prime) (hchar : ringChar F ≠ p) (hk : k ≤ n)
    (x : Fˣ ⧸ TauCeti.powerSubgroup Fˣ (p ^ n)) :
    levelChangeHom F p hk (primePowCoboundaryAddIso F p n hp hchar (Additive.ofMul x)) =
      primePowCoboundaryAddIso F p k hp hchar
        (Additive.ofMul (powerQuotientLevelHom F p hk x)) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [primePowCoboundaryAddIso_ofMul_mk, powerQuotientLevelHom_mk]
    rw [primePowCoboundaryAddIso_ofMul_mk, levelChangeHom_primePowCoboundary]

end Functoriality

/-! ### 4. Classical rational witnesses at `p = 2`, `n = 1, 2` -/

section RationalWitness

/-- The ring characteristic of `ℚ` is `0`, hence distinct from `2`. -/
theorem ringChar_rat_ne_two : ringChar ℚ ≠ 2 := by
  intro h2
  have hcast : ((ringChar ℚ : ℕ) : ℚ) = 0 := ringChar.Nat.cast_ringChar
  rw [h2] at hcast
  exact two_ne_zero (by exact_mod_cast hcast)

/-- The rational number `2` packaged as a unit in `ℚˣ`. -/
@[expose]
def ratUnitTwo : ℚˣ :=
  Units.mk0 (2 : ℚ) two_ne_zero

/-- Underlying rational value of `ratUnitTwo`. -/
@[simp]
theorem val_ratUnitTwo : (ratUnitTwo : ℚ) = 2 :=
  rfl

/-- `-1` is not a square in `ℚˣ`. -/
theorem not_exists_sq_eq_neg_one_rat : ¬∃ c : ℚˣ, c ^ 2 = (-1 : ℚˣ) := by
  rintro ⟨c, hc⟩
  have hval : ((c ^ 2 : ℚˣ) : ℚ) = ((-1 : ℚˣ) : ℚ) := congrArg Units.val hc
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
  have hnonneg : (0 : ℚ) ≤ (c : ℚ) ^ 2 := sq_nonneg (c : ℚ)
  linarith

/-- `2` (`ratUnitTwo`) is not a square in `ℚˣ`. -/
theorem not_exists_sq_eq_two_rat : ¬∃ c : ℚˣ, c ^ 2 = ratUnitTwo := by
  rintro ⟨c, hc⟩
  have hval : ((c ^ 2 : ℚˣ) : ℚ) = (ratUnitTwo : ℚ) := congrArg Units.val hc
  rw [Units.val_pow_eq_pow_val, val_ratUnitTwo, sq] at hval
  have hsqQ : IsSquare (2 : ℚ) := ⟨(c : ℚ), hval.symm⟩
  have hsqN : IsSquare (2 : ℕ) := Rat.isSquare_ofNat_iff.mp hsqQ
  obtain ⟨k, hk⟩ := hsqN
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

/-- `-2` (`-ratUnitTwo`) is not a square in `ℚˣ`. -/
theorem not_exists_sq_eq_neg_two_rat : ¬∃ c : ℚˣ, c ^ 2 = -ratUnitTwo := by
  rintro ⟨c, hc⟩
  have hval : ((c ^ 2 : ℚˣ) : ℚ) = ((-ratUnitTwo : ℚˣ) : ℚ) := congrArg Units.val hc
  rw [Units.val_pow_eq_pow_val, Units.val_neg, val_ratUnitTwo] at hval
  have hnonneg : (0 : ℚ) ≤ (c : ℚ) ^ 2 := sq_nonneg (c : ℚ)
  linarith

/-- **Classical witness (`ℚ`, `p = 2, n = 1`)**: `δ_{ℚ, 2}(-1) ≠ 0`. -/
theorem rat_coboundary_two_one_neg_one_ne_zero :
    primePowCoboundary ℚ 2 1 Nat.prime_two ringChar_rat_ne_two (-1 : ℚˣ) ≠ 0 := by
  rw [ne_eq, primePowCoboundary_eq_zero_iff, pow_one]
  exact not_exists_sq_eq_neg_one_rat

/-- **Classical witness (`ℚ`, `p = 2, n = 1`)**: `δ_{ℚ, 2}(2) ≠ 0`. -/
theorem rat_coboundary_two_one_two_ne_zero :
    primePowCoboundary ℚ 2 1 Nat.prime_two ringChar_rat_ne_two ratUnitTwo ≠ 0 := by
  rw [ne_eq, primePowCoboundary_eq_zero_iff, pow_one]
  exact not_exists_sq_eq_two_rat

/-- **Classical witness (`ℚ`, `p = 2, n = 1`)**: `δ_{ℚ, 2}(-2) ≠ 0`. -/
theorem rat_coboundary_two_one_neg_two_ne_zero :
    primePowCoboundary ℚ 2 1 Nat.prime_two ringChar_rat_ne_two (-ratUnitTwo) ≠ 0 := by
  rw [ne_eq, primePowCoboundary_eq_zero_iff, pow_one]
  exact not_exists_sq_eq_neg_two_rat

/-- **Classical witness (`ℚ`, `p = 2, n = 1`)**: `δ_{ℚ, 2}(-1) ≠ δ_{ℚ, 2}(2)`. -/
theorem rat_coboundary_two_one_neg_one_ne_two :
    primePowCoboundary ℚ 2 1 Nat.prime_two ringChar_rat_ne_two (-1 : ℚˣ) ≠
      primePowCoboundary ℚ 2 1 Nat.prime_two ringChar_rat_ne_two ratUnitTwo := by
  rw [ne_eq, primePowCoboundary_eq_iff, pow_one]
  rintro ⟨c, hc⟩
  have hval : ((c ^ 2 : ℚˣ) : ℚ) = (((-1 : ℚˣ) * ratUnitTwo⁻¹ : ℚˣ) : ℚ) :=
    congrArg Units.val hc
  rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one] at hval
  rw [Units.val_inv_eq_inv_val, val_ratUnitTwo] at hval
  have hnonneg : (0 : ℚ) ≤ (c : ℚ) ^ 2 := sq_nonneg (c : ℚ)
  linarith

/-- **Classical witness (`ℚ`, `p = 2, n = 2`)**: `δ_{ℚ, 4}(-1) ≠ 0`. -/
theorem rat_coboundary_two_two_neg_one_ne_zero :
    primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two (-1 : ℚˣ) ≠ 0 := by
  intro hzero
  have h1 :
      levelChangeHom ℚ 2 (by decide : 1 ≤ 2)
        (primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two (-1 : ℚˣ)) = 0 := by
    rw [hzero, map_zero]
  rw [levelChangeHom_primePowCoboundary] at h1
  exact rat_coboundary_two_one_neg_one_ne_zero h1

/-- **Classical witness (`ℚ`, `p = 2, n = 2`)**: `δ_{ℚ, 4}(2) ≠ 0`. -/
theorem rat_coboundary_two_two_two_ne_zero :
    primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two ratUnitTwo ≠ 0 := by
  intro hzero
  have h1 :
      levelChangeHom ℚ 2 (by decide : 1 ≤ 2)
        (primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two ratUnitTwo) = 0 := by
    rw [hzero, map_zero]
  rw [levelChangeHom_primePowCoboundary] at h1
  exact rat_coboundary_two_one_two_ne_zero h1

/-- **Classical witness (`ℚ`, `p = 2, n = 2`)**: `δ_{ℚ, 4}(-1) ≠ δ_{ℚ, 4}(2)`. -/
theorem rat_coboundary_two_two_neg_one_ne_two :
    primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two (-1 : ℚˣ) ≠
      primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two ratUnitTwo := by
  intro heq
  have h1 := congrArg (levelChangeHom ℚ 2 (by decide : 1 ≤ 2)) heq
  rw [levelChangeHom_primePowCoboundary, levelChangeHom_primePowCoboundary] at h1
  exact rat_coboundary_two_one_neg_one_ne_two h1

/-- **Classical witness (`ℚ`, `p = 2, n = 2`)**: `4 = 2 ^ 2` has nonzero level-`2` Kummer class
`δ_{ℚ, 4}(4) ≠ 0` in `H¹_cont(G_ℚ, μ_4)`. -/
theorem rat_coboundary_two_two_four_ne_zero :
    primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two (ratUnitTwo ^ 2) ≠ 0 := by
  rw [ne_eq, primePowCoboundary_eq_zero_iff]
  rintro ⟨c, hc⟩
  have hval : ((c ^ (2 ^ 2) : ℚˣ) : ℚ) = ((ratUnitTwo ^ 2 : ℚˣ) : ℚ) :=
    congrArg Units.val hc
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_ratUnitTwo] at hval
  have hfac : ((c : ℚ) ^ 2 - 2) * ((c : ℚ) ^ 2 + 2) = 0 := by
    linear_combination hval
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · refine not_exists_sq_eq_two_rat ⟨c, ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, val_ratUnitTwo]
    linarith
  · have hnonneg : (0 : ℚ) ≤ (c : ℚ) ^ 2 := sq_nonneg (c : ℚ)
    linarith

/-- Under `levelChangeHom` from `n = 2` (`μ_4`) to `n = 1` (`μ_2`), the nonzero class
`δ_{ℚ, 4}(4)` maps to `0`. -/
theorem rat_levelChange_two_one_four_eq_zero :
    levelChangeHom ℚ 2 (by decide : 1 ≤ 2)
      (primePowCoboundary ℚ 2 2 Nat.prime_two ringChar_rat_ne_two (ratUnitTwo ^ 2)) = 0 := by
  rw [levelChangeHom_primePowCoboundary]
  exact primePowCoboundary_pow_self ℚ 2 1 Nat.prime_two ringChar_rat_ne_two ratUnitTwo

end RationalWitness

/-! ### 5. Characteristic-`p` sharpness counterexample over `RatFunc (ZMod p)` -/

section CharPCounterexample

/-- For any prime `p`, the rational function field `RatFunc (ZMod p)` has ring characteristic
`p`. -/
theorem ratFunc_ringChar_eq (p : ℕ) [Fact p.Prime] :
    ringChar (RatFunc (ZMod p)) = p := by
  have halg : ringChar (ZMod p) = ringChar (RatFunc (ZMod p)) :=
    Algebra.ringChar_eq (ZMod p) (RatFunc (ZMod p))
  rw [← halg]
  exact ZMod.ringChar_zmod_n p

/-- In characteristic `p`, `μ_p` over `RatFunc (ZMod p)` has no nontrivial elements
(`ζ ^ p = 1` implies `(ζ - 1) ^ p = 0`, so `ζ = 1`). -/
theorem subsingleton_kummerCoeff_ratFunc (p : ℕ) [Fact p.Prime] :
    Subsingleton (TauCeti.KummerCoeff (RatFunc (ZMod p)) p) := by
  have hchar : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  exact TauCeti.subsingleton_kummerCoeff_of_charP

/-- Over `K = RatFunc (ZMod p)`, `H¹_cont(G_K, μ_p)` is trivial (`Subsingleton`). -/
theorem subsingleton_H1_kummerCoeff_ratFunc (p : ℕ) [Fact p.Prime] :
    Subsingleton
      (ContCohomology.H1 (AbsoluteGaloisGroup (RatFunc (ZMod p)))
        (TauCeti.KummerCoeff (RatFunc (ZMod p)) p)) := by
  have hsub : Subsingleton (TauCeti.KummerCoeff (RatFunc (ZMod p)) p) :=
    subsingleton_kummerCoeff_ratFunc p
  exact ContCohomology.subsingleton_H1_of_subsingleton_coefficients _ _

/-- The indeterminate `RatFunc.X` packaged as a unit of `RatFunc (ZMod p)`. -/
@[expose]
def ratFuncXUnit (p : ℕ) [Fact p.Prime] : (RatFunc (ZMod p))ˣ :=
  Units.mk0 (RatFunc.X : RatFunc (ZMod p)) RatFunc.X_ne_zero

/-- Underlying rational function of `ratFuncXUnit p`. -/
@[simp]
theorem val_ratFuncXUnit (p : ℕ) [Fact p.Prime] :
    (ratFuncXUnit p : RatFunc (ZMod p)) = RatFunc.X :=
  rfl

/-- For any unit `u` of `RatFunc K` over a field `K` and any `m : ℕ`,
`intDegree (u ^ m) = m * intDegree u`. -/
theorem intDegree_units_pow {K : Type u} [Field K] (u : (RatFunc K)ˣ) (m : ℕ) :
    RatFunc.intDegree ((u ^ m : (RatFunc K)ˣ) : RatFunc K) =
      (m : ℤ) * RatFunc.intDegree (u : RatFunc K) := by
  induction m with
  | zero =>
    rw [pow_zero, Units.val_one, RatFunc.intDegree_one, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ, Units.val_mul]
    rw [RatFunc.intDegree_mul (u ^ m).ne_zero u.ne_zero, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Over `K = RatFunc (ZMod p)` (`p` prime), the unit `X` does not belong to `Kˣ ^ p` because
`intDegree X = 1` whereas every `p`-th power has `intDegree` divisible by `p`. -/
theorem ratFuncXUnit_not_mem_powerSubgroup (p : ℕ) [Fact p.Prime] :
    ratFuncXUnit p ∉ TauCeti.powerSubgroup (RatFunc (ZMod p))ˣ p := by
  rw [TauCeti.mem_powerSubgroup_iff]
  rintro ⟨c, hc⟩
  have hdeg :
      RatFunc.intDegree ((c ^ p : (RatFunc (ZMod p))ˣ) : RatFunc (ZMod p)) =
        RatFunc.intDegree (ratFuncXUnit p : RatFunc (ZMod p)) :=
    congrArg (fun u : (RatFunc (ZMod p))ˣ ↦ RatFunc.intDegree (u : RatFunc (ZMod p))) hc
  rw [intDegree_units_pow, val_ratFuncXUnit, RatFunc.intDegree_X] at hdeg
  have hdvdZ : (p : ℤ) ∣ (1 : ℤ) := ⟨RatFunc.intDegree (c : RatFunc (ZMod p)), hdeg.symm⟩
  have hdvdN : p ∣ 1 := Int.ofNat_dvd.mp hdvdZ
  exact (Fact.out : p.Prime).not_dvd_one hdvdN

/-- For every prime `p` and `K = RatFunc (ZMod p)`, the `p`-th power-class quotient
`Kˣ ⧸ Kˣ ^ p` is nontrivial. -/
theorem nontrivial_powerQuotient_ratFunc (p : ℕ) [Fact p.Prime] :
    Nontrivial ((RatFunc (ZMod p))ˣ ⧸ TauCeti.powerSubgroup (RatFunc (ZMod p))ˣ p) := by
  refine ⟨⟨QuotientGroup.mk (ratFuncXUnit p), 1, ?_⟩⟩
  intro heq
  have hmem : ratFuncXUnit p ∈ TauCeti.powerSubgroup (RatFunc (ZMod p))ˣ p :=
    (QuotientGroup.eq_one_iff (ratFuncXUnit p)).mp heq
  exact ratFuncXUnit_not_mem_powerSubgroup p hmem

/-- **Characteristic-`p` failure of Kummer injectivity**: for `K = RatFunc (ZMod p)`
(`ringChar K = p`), no homomorphism `Kˣ ⧸ Kˣ ^ p →* Multiplicative H¹_cont(G_K, μ_p)` can be
injective. -/
theorem not_injective_powerQuotient_to_H1_ratFunc (p : ℕ) [Fact p.Prime]
    (f : (RatFunc (ZMod p))ˣ ⧸ TauCeti.powerSubgroup (RatFunc (ZMod p))ˣ p →*
      Multiplicative
        (ContCohomology.H1 (AbsoluteGaloisGroup (RatFunc (ZMod p)))
          (TauCeti.KummerCoeff (RatFunc (ZMod p)) p))) :
    ¬Function.Injective f := by
  intro hinj
  have hnt :
      Nontrivial ((RatFunc (ZMod p))ˣ ⧸ TauCeti.powerSubgroup (RatFunc (ZMod p))ˣ p) :=
    nontrivial_powerQuotient_ratFunc p
  have hsubH1 :
      Subsingleton
        (ContCohomology.H1 (AbsoluteGaloisGroup (RatFunc (ZMod p)))
          (TauCeti.KummerCoeff (RatFunc (ZMod p)) p)) :=
    subsingleton_H1_kummerCoeff_ratFunc p
  have hsubMul :
      Subsingleton
        (Multiplicative
          (ContCohomology.H1 (AbsoluteGaloisGroup (RatFunc (ZMod p)))
            (TauCeti.KummerCoeff (RatFunc (ZMod p)) p))) :=
    Multiplicative.ofAdd.surjective.subsingleton
  obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
  exact hxy (hinj (Subsingleton.elim (f x) (f y)))

/-- **Sharpness of `ringChar F ≠ p`**: for `K = RatFunc (ZMod p)` (`ringChar K = p`), the type of
group isomorphisms `Kˣ ⧸ Kˣ ^ p ≃* Multiplicative H¹_cont(G_K, μ_p)` is empty. -/
theorem isEmpty_powerQuotient_mulEquiv_H1_ratFunc (p : ℕ) [Fact p.Prime] :
    IsEmpty
      ((RatFunc (ZMod p))ˣ ⧸ TauCeti.powerSubgroup (RatFunc (ZMod p))ˣ p ≃*
        Multiplicative
          (ContCohomology.H1 (AbsoluteGaloisGroup (RatFunc (ZMod p)))
            (TauCeti.KummerCoeff (RatFunc (ZMod p)) p))) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_injective_powerQuotient_to_H1_ratFunc p e.toMonoidHom e.injective

end CharPCounterexample

end PaperLib.TateGaloisSymbol.KummerGalois
