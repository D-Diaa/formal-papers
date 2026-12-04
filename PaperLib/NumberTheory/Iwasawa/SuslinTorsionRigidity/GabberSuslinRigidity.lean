/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import PaperLib.NumberTheory.Iwasawa.SuslinTorsionRigidity.LocalFieldTorsion
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.FieldTheory.IsAlgClosed.PowerClasses
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Gabber–Suslin Divisibility-to-Rigidity, Nilpotent Pairs, and Algebraically Closed K₁

Suslin's rigidity principle (Suslin 1983, 1984) and Gabber's Henselian rigidity theorem (Gabber
1992) deduce isomorphisms on mod-`n` algebraic `K`-groups `K_m(A; ℤ/n)` from two inputs:
universal-coefficient Bockstein short exact sequences
`0 ⟶ K_m(A) / n K_m(A) ⟶ K_m(A; ℤ/n) ⟶ K_{m-1}(A)[n] ⟶ 0`
and unique `n`-divisibility or `n`-divisibility of the surrounding integral groups.

This module establishes the three algebraic pillars of Gabber–Suslin torsion rigidity and
combines them with `LocalFieldTorsion`:

1. **Suslin's Universal-Coefficient Divisibility-to-Rigidity Theorem**: for any compatible
   morphism between universal-coefficient short exact sequences, if both `K_m(A)` and `K_m(B)`
   are `n`-divisible, then the induced map `K_m(A; ℤ/n) →+ K_m(B; ℤ/n)` is an isomorphism if and
   only if the `n`-torsion map `K_{m-1}(A)[n] →+ K_{m-1}(B)[n]` is an isomorphism.
2. **Split Henselian / Nilpotent Pair Rigidity**: for any commutative ring retraction
   `π : A ⇄ B : σ` (`π ∘ σ = id_B`) whose unipotent kernel `(1 + ker π)ˣ` is uniquely
   `n`-divisible, `πˣ : Aˣ →* Bˣ` induces isomorphisms `μ_n(A) ≃* μ_n(B)` and
   `Aˣ / (Aˣ)^n ≃+ Bˣ / (Bˣ)^n`. Unique `n`-divisibility of `(1 + I)ˣ` is proved explicitly for
   every nilpotent ideal `I^N = 0` when `IsUnit (n : A)` via quadratic Newton–Hensel iteration
   and geometric-series unipotent torsion cancellation.
3. **Algebraically Closed Extension Rigidity on Kummer `K₁`**: for any homomorphism `φ : k →+* Ω`
   between algebraically closed fields with `IsUnit (n : k)`, both `kˣ` and `Ωˣ` are
   `n`-divisible (`kˣ / (kˣ)^n = 0`) and `φ` induces an isomorphism `μ_n(k) ≃* μ_n(Ω)` of cyclic
   groups of exact order `n` (hence an isomorphism on `K₁(-; ℤ/n)`).

Concrete syntheses instantiate the theory on `ℤ_[7]` vs `ZMod 7` and `ℚ_[7]`, dual numbers
`DualNumber (ZMod 7)` at `n = 3`, and `AlgebraicClosure ℚ` vs `ℂ` for all `n ≥ 1`, paired with
sharpness counterexamples dropping `IsUnit (n : A)` (`DualNumber (ZMod p)` at `n = p`), dropping
`IsAlgClosed` (`ℚ ↪ ℂ` at `n = 3`), and dropping `n`-divisibility (`ℤ → 0` at `n ≥ 2`).

## Main definitions

* `modNsmulQuot`, `nsmulTorsion`, `IsNDivisible`: additive mod-`n` cokernel `M / nM`, `n`-torsion
  `M[n]`, and `n`-divisibility predicate, bridged to `k1ModPow` and `rootsOfUnity`.
* `UnivCoeffSequence`, `IsUnivCoeffShortExact`, `UnivCoeffHom`, `IsCompatibleUnivCoeffHom`:
  universal-coefficient sequences and compatible morphisms.
* `RingRetraction`, `IsRingRetraction`, `kerPrincipalUnits`, `retractionUnitsEquiv`: ring
  retractions, unipotent kernel units `(1 + ker π)ˣ`, and semi-direct unit splittings.
* `algClosedRootsOfUnityEquivOfRingHom`, `algClosedRootsOfUnityEquiv`: Kummer `K₁`-torsion
  equivalences for extensions of algebraically closed fields.
* `dualNumberRetraction`, `algClosureRatToComplexHom`: concrete dual-number retraction and
  `ℚ̄ ↪ ℂ` embedding.

## Main results

* `bijective_mapCoeff_of_bijective_coker_and_torsion`,
  `suslin_bijective_mapCoeff_iff_bijective_torsion`: five-lemma and Suslin divisibility-to-rigidity
  equivalence on universal-coefficient sequences.
* `nilpotentIdeal_kerPrincipalUnits_pow_bijective`, `retraction_rigidity_of_nilpotent_ker`:
  quadratic Newton–Hensel unique `n`-divisibility of `(1 + I)ˣ` and split nilpotent `K₁`-rigidity.
* `algClosed_k1_divisible`, `algClosed_kummerK1UnivCoeff_bijective`: algebraically closed
  `n`-divisibility and `μ_n(k) ≃* μ_n(Ω)` rigidity.
* `dualNumber_zmod_seven_three_rigidity`, `algClosureRat_complex_rigidity`,
  `padic_seven_three_univCoeff_synthesis`: concrete cross-module evaluations.
* `not_bijective_rootsOfUnityMap_dualNumber_self`,
  `not_bijective_rootsOfUnityMap_rat_complex_three`,
  `not_bijective_mapCoeff_int_to_zero`: drop-one-hypothesis sharpness counterexamples.

## References

* O. Gabber, *K-theory of Henselian local rings and Henselian pairs*, Contemp. Math. 126, Amer.
  Math. Soc. (1992), 59–70.
* H. Gillet and R. W. Thomason, *The K-theory of strict Hensel local rings and a theorem of
  Suslin*, J. Pure Appl. Algebra 34 (1984), 241–254.
* A. A. Suslin, *On the K-theory of algebraically closed fields*, Invent. Math. 73 (1983),
  241–245.
* A. A. Suslin, *On the K-theory of local fields*, J. Pure Appl. Algebra 34 (1984), 301–318.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.SuslinTorsionRigidity.GabberSuslinRigidity

open PaperLib.NumberTheory.Iwasawa.SuslinTorsionRigidity.LocalFieldTorsion

/-! ## Section 1: n-Divisibility, Additive Mod-n Cokernels, and n-Torsion Functors -/

section DivisibilityAndTorsion

/-- Additive mod-`n` cokernel `M ⧸ nM` of an abelian group `M`. -/
@[expose]
def modNsmulQuot (M : Type*) [AddCommGroup M] (n : ℕ) : Type _ :=
  M ⧸ (nsmulAddMonoidHom n : M →+ M).range

instance instAddCommGroupModNsmulQuot (M : Type*) [AddCommGroup M] (n : ℕ) :
    AddCommGroup (modNsmulQuot M n) := by
  delta modNsmulQuot
  infer_instance

/-- Quotient projection `M →+ modNsmulQuot M n`. -/
@[expose]
def mkModNsmulQuot (M : Type*) [AddCommGroup M] (n : ℕ) : M →+ modNsmulQuot M n :=
  QuotientAddGroup.mk' (nsmulAddMonoidHom n : M →+ M).range

/-- Every element of `modNsmulQuot M n` is represented by an element of `M`. -/
theorem mkModNsmulQuot_surjective (M : Type*) [AddCommGroup M] (n : ℕ) :
    Function.Surjective (mkModNsmulQuot M n) :=
  QuotientAddGroup.mk_surjective

/-- An element `x ∈ M` vanishes in `modNsmulQuot M n` if and only if `x ∈ n • M`. -/
theorem mkModNsmulQuot_eq_zero_iff (M : Type*) [AddCommGroup M] (n : ℕ) (x : M) :
    mkModNsmulQuot M n x = 0 ↔ ∃ y : M, n • y = x :=
  QuotientAddGroup.eq_zero_iff x

/-- Scalar multiplication by `n` annihilates `modNsmulQuot M n`. -/
@[simp]
theorem nsmul_modNsmulQuot_eq_zero (M : Type*) [AddCommGroup M] (n : ℕ) (q : modNsmulQuot M n) :
    n • q = 0 := by
  obtain ⟨x, rfl⟩ := mkModNsmulQuot_surjective M n q
  rw [← map_nsmul, mkModNsmulQuot_eq_zero_iff]
  exact ⟨x, rfl⟩

instance instModuleZModModNsmulQuot (M : Type*) [AddCommGroup M] (n : ℕ) :
    Module (ZMod n) (modNsmulQuot M n) :=
  AddCommGroup.zmodModule (nsmul_modNsmulQuot_eq_zero M n)

/-- Functorial pushforward `modNsmulQuot M n →+ modNsmulQuot N n` along `φ : M →+ N`. -/
@[expose]
def modNsmulQuotMap {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) (n : ℕ) :
    modNsmulQuot M n →+ modNsmulQuot N n :=
  QuotientAddGroup.map (nsmulAddMonoidHom n : M →+ M).range
    (nsmulAddMonoidHom n : N →+ N).range φ (by
      rintro _ ⟨x, rfl⟩
      exact ⟨φ x, (map_nsmul φ n x).symm⟩)

/-- Evaluating `modNsmulQuotMap φ n` on `mkModNsmulQuot M n x` gives
`mkModNsmulQuot N n (φ x)`. -/
@[simp]
theorem modNsmulQuotMap_mk {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) (n : ℕ)
    (x : M) :
    modNsmulQuotMap φ n (mkModNsmulQuot M n x) = mkModNsmulQuot N n (φ x) :=
  rfl

/-- Additive `n`-torsion subgroup `M[n] = ker(n • ·)` of an abelian group `M`. -/
@[expose]
def nsmulTorsion (M : Type*) [AddCommGroup M] (n : ℕ) : Type _ :=
  (nsmulAddMonoidHom n : M →+ M).ker

instance instAddCommGroupNsmulTorsion (M : Type*) [AddCommGroup M] (n : ℕ) :
    AddCommGroup (nsmulTorsion M n) := by
  delta nsmulTorsion
  infer_instance

/-- Scalar multiplication by `n` annihilates `nsmulTorsion M n`. -/
@[simp]
theorem nsmul_nsmulTorsion_eq_zero (M : Type*) [AddCommGroup M] (n : ℕ) (x : nsmulTorsion M n) :
    n • x = 0 := by
  apply Subtype.ext
  exact x.2

instance instModuleZModNsmulTorsion (M : Type*) [AddCommGroup M] (n : ℕ) :
    Module (ZMod n) (nsmulTorsion M n) :=
  AddCommGroup.zmodModule (nsmul_nsmulTorsion_eq_zero M n)

/-- Functorial pushforward `nsmulTorsion M n →+ nsmulTorsion N n` along `φ : M →+ N`. -/
@[expose]
def nsmulTorsionMap {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) (n : ℕ) :
    nsmulTorsion M n →+ nsmulTorsion N n where
  toFun x := ⟨φ x.1, by
    change n • φ x.1 = 0
    rw [← map_nsmul, show n • x.1 = 0 from x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x.1 y.1)

/-- Underlying value of `nsmulTorsionMap φ n x` equals `φ x.1`. -/
@[simp]
theorem coe_nsmulTorsionMap {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) (n : ℕ)
    (x : nsmulTorsion M n) :
    (nsmulTorsionMap φ n x).1 = φ x.1 :=
  rfl

/-- Predicate stating that an abelian group `M` is `n`-divisible (`M = nM`). -/
@[expose]
def IsNDivisible (M : Type*) [AddCommGroup M] (n : ℕ) : Prop :=
  ∀ x : M, ∃ y : M, n • y = x

/-- An abelian group `M` is `n`-divisible if and only if its mod-`n` cokernel `M / nM` is
trivial (`Subsingleton`). -/
theorem isNDivisible_iff_subsingleton_modNsmulQuot (M : Type*) [AddCommGroup M] (n : ℕ) :
    IsNDivisible M n ↔ Subsingleton (modNsmulQuot M n) := by
  constructor
  · intro hdiv
    have h0 : ∀ q : modNsmulQuot M n, q = 0 := by
      intro q
      obtain ⟨x, rfl⟩ := mkModNsmulQuot_surjective M n q
      exact (mkModNsmulQuot_eq_zero_iff M n x).mpr (hdiv x)
    exact ⟨fun q₁ q₂ ↦ (h0 q₁).trans (h0 q₂).symm⟩
  · intro hsub x
    have hq0 : mkModNsmulQuot M n x = 0 := Subsingleton.elim _ _
    exact (mkModNsmulQuot_eq_zero_iff M n x).mp hq0

/-- Bridge isomorphism `(Additive Aˣ) ⧸ n(Additive Aˣ) ≃+ k1ModPow A n` connecting additive
mod-`n` cokernels with Module 1's multiplicative `K₁` quotients. -/
@[expose]
def additiveUnitsModNsmulEquivK1ModPow (A : Type*) [CommRing A] (n : ℕ) :
    modNsmulQuot (Additive Aˣ) n ≃+ k1ModPow A n :=
  let toK1 : modNsmulQuot (Additive Aˣ) n →+ k1ModPow A n :=
    QuotientAddGroup.lift (nsmulAddMonoidHom n : Additive Aˣ →+ Additive Aˣ).range
      (mkK1ModPow A n) (by
        rintro _ ⟨u, rfl⟩
        change mkK1ModPow A n (n • u) = 0
        rw [← ofMul_toMul u, ← ofMul_pow, mkK1ModPow_eq_zero_iff]
        exact ⟨Additive.toMul u, rfl⟩)
  let liftMul : Aˣ ⧸ (unitPowHom A n).range →* Multiplicative (modNsmulQuot (Additive Aˣ) n) :=
    QuotientGroup.lift (unitPowHom A n).range
      { toFun := fun u ↦ Multiplicative.ofAdd (mkModNsmulQuot (Additive Aˣ) n (Additive.ofMul u))
        map_one' := by
          rw [ofMul_one, map_zero, ofAdd_zero]
        map_mul' := fun u v ↦ by
          rw [ofMul_mul, map_add, ofAdd_add] }
      (by
        rintro _ ⟨u, rfl⟩
        change Multiplicative.ofAdd
          (mkModNsmulQuot (Additive Aˣ) n (Additive.ofMul (u ^ n))) = 1
        rw [ofMul_pow, map_nsmul, nsmul_modNsmulQuot_eq_zero, ofAdd_zero])
  { toFun := toK1
    invFun := fun q ↦ Multiplicative.toAdd (liftMul (Additive.toMul q))
    left_inv := fun q ↦ by
      obtain ⟨u, rfl⟩ := mkModNsmulQuot_surjective (Additive Aˣ) n q
      rw [← ofMul_toMul u]
      exact toAdd_ofAdd _
    right_inv := fun q ↦ by
      obtain ⟨u, rfl⟩ := mkK1ModPow_surjective A n q
      rw [← ofMul_toMul u]
      rfl
    map_add' := map_add toK1 }

/-- Bridge isomorphism `(Additive Aˣ)[n] ≃+ Additive (rootsOfUnity n A)`. -/
@[expose]
def additiveUnitsTorsionEquivRootsOfUnity (A : Type*) [CommRing A] (n : ℕ) :
    nsmulTorsion (Additive Aˣ) n ≃+ Additive (rootsOfUnity n A) where
  toFun x := Additive.ofMul ⟨Additive.toMul x.1, by
    rw [mem_rootsOfUnity, ← toMul_nsmul]
    have hx : n • x.1 = 0 := x.2
    rw [hx, toMul_zero]⟩
  invFun ζ := ⟨Additive.ofMul ((Additive.toMul ζ : rootsOfUnity n A) : Aˣ), by
    change n • Additive.ofMul ((Additive.toMul ζ : rootsOfUnity n A) : Aˣ) = 0
    rw [← ofMul_pow, (mem_rootsOfUnity n _).mp (Additive.toMul ζ).2, ofMul_one]⟩
  left_inv x := Subtype.ext (ofMul_toMul x.1)
  right_inv ζ := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rfl
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact toMul_add x.1 y.1

end DivisibilityAndTorsion

/-! ## Section 2: Suslin's Universal-Coefficient Divisibility-to-Rigidity Theorem -/

section UniversalCoefficientRigidity

/-- Pure-homomorphism data of a universal-coefficient sequence
`0 ⟶ K_m / n K_m ⟶ K_m(-; ℤ/n) ⟶ K_{m-1}[n] ⟶ 0`. -/
structure UnivCoeffSequence (Kdeg Km1 coeffMod : Type*) [AddCommGroup Kdeg] [AddCommGroup Km1]
    [AddCommGroup coeffMod] (n : ℕ) : Type _ where
  /-- Left universal-coefficient map `K_m / n K_m →+ K_m(-; ℤ/n)`. -/
  cokerIncl : modNsmulQuot Kdeg n →+ coeffMod
  /-- Right Bockstein boundary map `K_m(-; ℤ/n) →+ K_{m-1}[n]`. -/
  torsionProj : coeffMod →+ nsmulTorsion Km1 n

/-- Exactness predicate asserting that a `UnivCoeffSequence` is short exact at all three nodes. -/
@[expose]
def IsUnivCoeffShortExact {Kdeg Km1 coeffMod : Type*} [AddCommGroup Kdeg] [AddCommGroup Km1]
    [AddCommGroup coeffMod] {n : ℕ} (S : UnivCoeffSequence Kdeg Km1 coeffMod n) : Prop :=
  Function.Injective S.cokerIncl ∧
    Function.Exact S.cokerIncl S.torsionProj ∧
    Function.Surjective S.torsionProj

/-- Canonical split universal-coefficient sequence
`0 ⟶ K_m / n K_m ⟶ (K_m / n K_m) × K_{m-1}[n] ⟶ K_{m-1}[n] ⟶ 0`. -/
@[expose]
def splitUnivCoeffSequence (Kdeg Km1 : Type*) [AddCommGroup Kdeg] [AddCommGroup Km1] (n : ℕ) :
    UnivCoeffSequence Kdeg Km1 (modNsmulQuot Kdeg n × nsmulTorsion Km1 n) n where
  cokerIncl := AddMonoidHom.inl (modNsmulQuot Kdeg n) (nsmulTorsion Km1 n)
  torsionProj := AddMonoidHom.snd (modNsmulQuot Kdeg n) (nsmulTorsion Km1 n)

/-- `splitUnivCoeffSequence Kdeg Km1 n` is always short exact. -/
theorem isUnivCoeffShortExact_split (Kdeg Km1 : Type*) [AddCommGroup Kdeg] [AddCommGroup Km1]
    (n : ℕ) :
    IsUnivCoeffShortExact (splitUnivCoeffSequence Kdeg Km1 n) := by
  refine ⟨fun a b h ↦ (Prod.ext_iff.mp h).1, ?_, fun t ↦ ⟨(0, t), rfl⟩⟩
  intro p
  refine ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, ?_⟩
  rintro ⟨q, hq⟩
  rw [← hq]
  rfl

/-- Pure-homomorphism data of a morphism between two universal-coefficient sequences. -/
structure UnivCoeffHom {KdegA Km1A coeffModA KdegB Km1B coeffModB : Type*}
    [AddCommGroup KdegA] [AddCommGroup Km1A] [AddCommGroup coeffModA]
    [AddCommGroup KdegB] [AddCommGroup Km1B] [AddCommGroup coeffModB] {n : ℕ}
    (_SA : UnivCoeffSequence KdegA Km1A coeffModA n)
    (_SB : UnivCoeffSequence KdegB Km1B coeffModB n) : Type _ where
  /-- Degree-`m` integral homomorphism `K_m(A) →+ K_m(B)`. -/
  mapDeg : KdegA →+ KdegB
  /-- Degree-`(m - 1)` integral homomorphism `K_{m-1}(A) →+ K_{m-1}(B)`. -/
  mapPrev : Km1A →+ Km1B
  /-- Mod-`n` coefficient homomorphism `K_m(A; ℤ/n) →+ K_m(B; ℤ/n)`. -/
  mapCoeff : coeffModA →+ coeffModB

/-- Commutativity predicate asserting that a `UnivCoeffHom` intertwines both universal-coefficient
maps. -/
@[expose]
def IsCompatibleUnivCoeffHom {KdegA Km1A coeffModA KdegB Km1B coeffModB : Type*}
    [AddCommGroup KdegA] [AddCommGroup Km1A] [AddCommGroup coeffModA]
    [AddCommGroup KdegB] [AddCommGroup Km1B] [AddCommGroup coeffModB] {n : ℕ}
    {SA : UnivCoeffSequence KdegA Km1A coeffModA n}
    {SB : UnivCoeffSequence KdegB Km1B coeffModB n}
    (F : UnivCoeffHom SA SB) : Prop :=
  (∀ q : modNsmulQuot KdegA n,
    F.mapCoeff (SA.cokerIncl q) = SB.cokerIncl (modNsmulQuotMap F.mapDeg n q)) ∧
    (∀ c : coeffModA,
      SB.torsionProj (F.mapCoeff c) = nsmulTorsionMap F.mapPrev n (SA.torsionProj c))

/-- Canonical split universal-coefficient morphism induced by `(φ_m, φ_{m-1})`. -/
@[expose]
def splitUnivCoeffHom {KdegA Km1A KdegB Km1B : Type*}
    [AddCommGroup KdegA] [AddCommGroup Km1A] [AddCommGroup KdegB] [AddCommGroup Km1B]
    (φDeg : KdegA →+ KdegB) (φPrev : Km1A →+ Km1B) (n : ℕ) :
    UnivCoeffHom (splitUnivCoeffSequence KdegA Km1A n)
      (splitUnivCoeffSequence KdegB Km1B n) where
  mapDeg := φDeg
  mapPrev := φPrev
  mapCoeff := AddMonoidHom.prodMap (modNsmulQuotMap φDeg n) (nsmulTorsionMap φPrev n)

/-- `splitUnivCoeffHom φDeg φPrev n` is compatible with the universal-coefficient boundary maps. -/
theorem isCompatible_splitUnivCoeffHom {KdegA Km1A KdegB Km1B : Type*}
    [AddCommGroup KdegA] [AddCommGroup Km1A] [AddCommGroup KdegB] [AddCommGroup Km1B]
    (φDeg : KdegA →+ KdegB) (φPrev : Km1A →+ Km1B) (n : ℕ) :
    IsCompatibleUnivCoeffHom (splitUnivCoeffHom φDeg φPrev n) := by
  refine ⟨fun q ↦ ?_, fun _ ↦ rfl⟩
  exact Prod.ext rfl (map_zero (nsmulTorsionMap φPrev n))

/-- **Short Five-Lemma on Universal-Coefficient Sequences**: if a compatible morphism induces
bijections on `K_m / n K_m` and on `K_{m-1}[n]`, then it induces a bijection on `K_m(-; ℤ/n)`. -/
theorem bijective_mapCoeff_of_bijective_coker_and_torsion
    {KdegA Km1A coeffModA KdegB Km1B coeffModB : Type*}
    [AddCommGroup KdegA] [AddCommGroup Km1A] [AddCommGroup coeffModA]
    [AddCommGroup KdegB] [AddCommGroup Km1B] [AddCommGroup coeffModB] {n : ℕ}
    {SA : UnivCoeffSequence KdegA Km1A coeffModA n}
    {SB : UnivCoeffSequence KdegB Km1B coeffModB n}
    (hSA : IsUnivCoeffShortExact SA) (hSB : IsUnivCoeffShortExact SB)
    (F : UnivCoeffHom SA SB) (hF : IsCompatibleUnivCoeffHom F)
    (hcoker : Function.Bijective (modNsmulQuotMap F.mapDeg n))
    (htors : Function.Bijective (nsmulTorsionMap F.mapPrev n)) :
    Function.Bijective F.mapCoeff := by
  obtain ⟨_, hexA, hsurjA⟩ := hSA
  obtain ⟨hinjB, hexB, _⟩ := hSB
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc0
    have hproj0 : nsmulTorsionMap F.mapPrev n (SA.torsionProj c) = 0 := by
      rw [← hF.2 c, hc0, map_zero]
    have hSA_c0 : SA.torsionProj c = 0 :=
      htors.1 (hproj0.trans (map_zero (nsmulTorsionMap F.mapPrev n)).symm)
    obtain ⟨q, rfl⟩ := (hexA c).mp hSA_c0
    have hSB_q0 : SB.cokerIncl (modNsmulQuotMap F.mapDeg n q) = 0 := by
      rw [← hF.1 q]
      exact hc0
    have hmap_q0 : modNsmulQuotMap F.mapDeg n q = 0 :=
      hinjB (hSB_q0.trans (map_zero SB.cokerIncl).symm)
    have hq0 : q = 0 :=
      hcoker.1 (hmap_q0.trans (map_zero (modNsmulQuotMap F.mapDeg n)).symm)
    rw [hq0, map_zero]
  · intro d
    obtain ⟨tA, htA⟩ := htors.2 (SB.torsionProj d)
    obtain ⟨c₀, hc₀⟩ := hsurjA tA
    have hdiff_ker : SB.torsionProj (d - F.mapCoeff c₀) = 0 := by
      rw [map_sub, hF.2 c₀, hc₀, htA, sub_self]
    obtain ⟨qB, hqB⟩ := (hexB (d - F.mapCoeff c₀)).mp hdiff_ker
    obtain ⟨qA, hqA⟩ := hcoker.2 qB
    refine ⟨c₀ + SA.cokerIncl qA, ?_⟩
    rw [map_add, hF.1 qA, hqA, hqB, add_sub_cancel]

/-- When `K_m` is `n`-divisible in a short exact `UnivCoeffSequence`, the Bockstein boundary map
`K_m(-; ℤ/n) →+ K_{m-1}[n]` is an isomorphism of abelian groups. -/
theorem bijective_torsionProj_of_isNDivisible {Kdeg Km1 coeffMod : Type*}
    [AddCommGroup Kdeg] [AddCommGroup Km1] [AddCommGroup coeffMod] {n : ℕ}
    {S : UnivCoeffSequence Kdeg Km1 coeffMod n} (hS : IsUnivCoeffShortExact S)
    (hdiv : IsNDivisible Kdeg n) :
    Function.Bijective S.torsionProj := by
  have : Subsingleton (modNsmulQuot Kdeg n) :=
    (isNDivisible_iff_subsingleton_modNsmulQuot Kdeg n).mp hdiv
  refine ⟨?_, hS.2.2⟩
  rw [injective_iff_map_eq_zero]
  intro c hc0
  obtain ⟨q, rfl⟩ := (hS.2.1 c).mp hc0
  rw [Subsingleton.elim q 0, map_zero]

/-- **Suslin's Divisibility-to-Rigidity Theorem (Forward and Converse)**: if `K_m(A)` and
`K_m(B)` are both `n`-divisible, then for any compatible morphism `F` of short exact
universal-coefficient sequences, `F.mapCoeff : K_m(A; ℤ/n) →+ K_m(B; ℤ/n)` is bijective IF AND
ONLY IF `nsmulTorsionMap F.mapPrev n : K_{m-1}(A)[n] →+ K_{m-1}(B)[n]` is bijective. -/
theorem suslin_bijective_mapCoeff_iff_bijective_torsion
    {KdegA Km1A coeffModA KdegB Km1B coeffModB : Type*}
    [AddCommGroup KdegA] [AddCommGroup Km1A] [AddCommGroup coeffModA]
    [AddCommGroup KdegB] [AddCommGroup Km1B] [AddCommGroup coeffModB] {n : ℕ}
    {SA : UnivCoeffSequence KdegA Km1A coeffModA n}
    {SB : UnivCoeffSequence KdegB Km1B coeffModB n}
    (hSA : IsUnivCoeffShortExact SA) (hSB : IsUnivCoeffShortExact SB)
    (F : UnivCoeffHom SA SB) (hF : IsCompatibleUnivCoeffHom F)
    (hdivA : IsNDivisible KdegA n) (hdivB : IsNDivisible KdegB n) :
    Function.Bijective F.mapCoeff ↔
      Function.Bijective (nsmulTorsionMap F.mapPrev n) := by
  have hbijA : Function.Bijective SA.torsionProj :=
    bijective_torsionProj_of_isNDivisible hSA hdivA
  have hbijB : Function.Bijective SB.torsionProj :=
    bijective_torsionProj_of_isNDivisible hSB hdivB
  have hcomm : (nsmulTorsionMap F.mapPrev n) ∘ SA.torsionProj =
      SB.torsionProj ∘ F.mapCoeff := by
    funext c
    exact (hF.2 c).symm
  constructor
  · intro hbijCoeff
    have hcomp_bij : Function.Bijective ((nsmulTorsionMap F.mapPrev n) ∘ SA.torsionProj) := by
      rw [hcomm]
      exact hbijB.comp hbijCoeff
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun tB ↦ ?_⟩
    · obtain ⟨c₁, rfl⟩ := hbijA.2 t₁
      obtain ⟨c₂, rfl⟩ := hbijA.2 t₂
      exact congrArg SA.torsionProj (hcomp_bij.1 ht)
    · obtain ⟨cA, hcA⟩ := hcomp_bij.2 tB
      exact ⟨SA.torsionProj cA, hcA⟩
  · intro hbijTors
    have hcomp_bij : Function.Bijective (SB.torsionProj ∘ F.mapCoeff) := by
      rw [← hcomm]
      exact hbijTors.comp hbijA
    refine ⟨fun c₁ c₂ hc ↦ hcomp_bij.1 (congrArg SB.torsionProj hc), fun d ↦ ?_⟩
    obtain ⟨cA, hcA⟩ := hcomp_bij.2 (SB.torsionProj d)
    exact ⟨cA, hbijB.1 hcA⟩

end UniversalCoefficientRigidity

/-! ## Section 3: Split Henselian / Nilpotent Pair Rigidity via Newton–Hensel Iteration -/

section SplitNilpotentRigidity

/-- Pure-homomorphism data of a commutative ring retraction `π : A ⇄ B : σ`. -/
structure RingRetraction (A B : Type*) [CommRing A] [CommRing B] : Type _ where
  /-- Surjective projection `π : A →+* B`. -/
  proj : A →+* B
  /-- Ring homomorphism section `σ : B →+* A`. -/
  sect : B →+* A

/-- Retraction law `π ∘ σ = id_B`. -/
@[expose]
def IsRingRetraction {A B : Type*} [CommRing A] [CommRing B] (R : RingRetraction A B) : Prop :=
  R.proj.comp R.sect = RingHom.id B

/-- Kernel ideal `I = ker π` of a `RingRetraction`. -/
@[expose]
def RingRetraction.kerIdeal {A B : Type*} [CommRing A] [CommRing B] (R : RingRetraction A B) :
    Ideal A :=
  RingHom.ker R.proj

/-- Identity `RingRetraction` on a commutative ring `A`. -/
@[expose]
def idRingRetraction (A : Type*) [CommRing A] : RingRetraction A A where
  proj := RingHom.id A
  sect := RingHom.id A

/-- `idRingRetraction A` satisfies `IsRingRetraction`. -/
theorem isRingRetraction_id (A : Type*) [CommRing A] :
    IsRingRetraction (idRingRetraction A) :=
  rfl

/-- Unipotent kernel unit subgroup `(1 + ker π)ˣ = ker(πˣ : Aˣ →* Bˣ)`. -/
@[expose]
def kerPrincipalUnits {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) : Subgroup Aˣ :=
  (Units.map (π : A →* B)).ker

/-- Membership in `kerPrincipalUnits π` means `u - 1 ∈ RingHom.ker π`. -/
theorem mem_kerPrincipalUnits_iff {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    {u : Aˣ} :
    u ∈ kerPrincipalUnits π ↔ (u : A) - 1 ∈ RingHom.ker π := by
  rw [kerPrincipalUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map,
    MonoidHom.coe_ofClass, Units.val_one, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

/-- Direct-product decomposition `Aˣ ≃* Bˣ × (1 + ker π)ˣ` induced by a `RingRetraction`. -/
@[expose]
def retractionUnitsEquiv {A B : Type*} [CommRing A] [CommRing B] (R : RingRetraction A B)
    (hR : IsRingRetraction R) :
    Aˣ ≃* Bˣ × kerPrincipalUnits R.proj :=
  have hps : ∀ v : Bˣ,
      Units.map (R.proj : A →* B) (Units.map (R.sect : B →* A) v) = v := fun v ↦ by
    apply Units.ext
    change (R.proj.comp R.sect) (v : B) = (v : B)
    rw [hR, RingHom.id_apply]
  { toFun := fun u ↦
      (Units.map (R.proj : A →* B) u,
        ⟨u * (Units.map (R.sect : B →* A) (Units.map (R.proj : A →* B) u))⁻¹, by
          rw [kerPrincipalUnits, MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]⟩)
    invFun := fun p ↦ Units.map (R.sect : B →* A) p.1 * p.2.1
    left_inv := fun u ↦ by
      change Units.map (R.sect : B →* A) (Units.map (R.proj : A →* B) u) *
        (u * (Units.map (R.sect : B →* A) (Units.map (R.proj : A →* B) u))⁻¹) = u
      rw [mul_comm (Units.map (R.sect : B →* A) _) _, inv_mul_cancel_right]
    right_inv := fun p ↦ by
      apply Prod.ext
      · change Units.map (R.proj : A →* B) (Units.map (R.sect : B →* A) p.1 * p.2.1) = p.1
        rw [map_mul, hps, MonoidHom.mem_ker.mp p.2.2, mul_one]
      · apply Subtype.ext
        change (Units.map (R.sect : B →* A) p.1 * p.2.1) *
          (Units.map (R.sect : B →* A)
            (Units.map (R.proj : A →* B) (Units.map (R.sect : B →* A) p.1 * p.2.1)))⁻¹ = p.2.1
        rw [map_mul, hps, MonoidHom.mem_ker.mp p.2.2, mul_one,
          mul_comm (Units.map (R.sect : B →* A) p.1) p.2.1, mul_inv_cancel_right]
    map_mul' := fun u v ↦ by
      apply Prod.ext
      · exact map_mul (Units.map (R.proj : A →* B)) u v
      · apply Subtype.ext
        change (u * v) * (Units.map (R.sect : B →* A) (Units.map (R.proj : A →* B) (u * v)))⁻¹ =
          (u * (Units.map (R.sect : B →* A) (Units.map (R.proj : A →* B) u))⁻¹) *
            (v * (Units.map (R.sect : B →* A) (Units.map (R.proj : A →* B) v))⁻¹)
        rw [map_mul, map_mul, mul_inv]
        exact mul_mul_mul_comm u v _ _ }

/-- Cardinality factorization `|Aˣ| = |Bˣ| · |(1 + ker π)ˣ|` for any `RingRetraction`. -/
theorem natCard_units_eq_mul_of_retraction {A B : Type*} [CommRing A] [CommRing B]
    (R : RingRetraction A B) (hR : IsRingRetraction R) :
    Nat.card Aˣ = Nat.card Bˣ * Nat.card (kerPrincipalUnits R.proj) := by
  rw [Nat.card_congr (retractionUnitsEquiv R hR).toEquiv, Nat.card_prod]

/-- **Abstract Split Pair `K₁`-Rigidity**: if `R : RingRetraction A B` satisfies
`IsRingRetraction R` and `(1 + ker π)ˣ` is uniquely `n`-divisible, then `R.proj` induces
bijections `μ_n(A) →* μ_n(B)` and `Aˣ / (Aˣ)^n →+ Bˣ / (Bˣ)^n`. -/
theorem retraction_k1_rigidity_of_bijective_kerPow {A B : Type*} [CommRing A] [CommRing B]
    (R : RingRetraction A B) (hR : IsRingRetraction R) (n : ℕ)
    (hdiv : Function.Bijective
      (powMonoidHom n : kerPrincipalUnits R.proj →* kerPrincipalUnits R.proj)) :
    Function.Bijective (rootsOfUnityMap R.proj n) ∧
      Function.Bijective (k1ModPowMap R.proj n) := by
  have hcomp_mu : (rootsOfUnityMap R.proj n).comp (rootsOfUnityMap R.sect n) =
      MonoidHom.id (rootsOfUnity n B) := by
    rw [← rootsOfUnityMap_comp, hR]
    ext ζ
    rfl
  have hcomp_k1 : (k1ModPowMap R.proj n).comp (k1ModPowMap R.sect n) =
      AddMonoidHom.id (k1ModPow B n) := by
    rw [← k1ModPowMap_comp, hR, k1ModPowMap_id]
  refine ⟨⟨?_, fun ζB ↦ ⟨rootsOfUnityMap R.sect n ζB,
    congrArg (fun φ : rootsOfUnity n B →* rootsOfUnity n B ↦ φ ζB) hcomp_mu⟩⟩,
    ⟨?_, fun qB ↦ ⟨k1ModPowMap R.sect n qB,
      congrArg (fun φ : k1ModPow B n →+ k1ModPow B n ↦ φ qB) hcomp_k1⟩⟩⟩
  · rw [injective_iff_map_eq_one]
    intro ζ hζ
    have hker : (ζ : Aˣ) ∈ kerPrincipalUnits R.proj := by
      rw [kerPrincipalUnits, MonoidHom.mem_ker]
      apply Units.ext
      have hval := congrArg (fun z : rootsOfUnity n B ↦ ((z : Bˣ) : B)) hζ
      rw [coe_rootsOfUnityMap] at hval
      exact hval
    have hpow1 : (⟨(ζ : Aˣ), hker⟩ : kerPrincipalUnits R.proj) ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (ζ : Aˣ)).mp ζ.2)
    have hu1 : (⟨(ζ : Aˣ), hker⟩ : kerPrincipalUnits R.proj) = 1 :=
      hdiv.1 (hpow1.trans (one_pow n).symm)
    have hζ_val : (ζ : Aˣ) = 1 := congrArg Subtype.val hu1
    exact Subtype.ext hζ_val
  · rw [injective_iff_map_eq_zero]
    intro qA hqA
    obtain ⟨uAdd, rfl⟩ := mkK1ModPow_surjective A n qA
    let u : Aˣ := Additive.toMul uAdd
    rw [show uAdd = Additive.ofMul u from (ofMul_toMul uAdd).symm] at hqA ⊢
    rw [k1ModPowMap_mk, mkK1ModPow_eq_zero_iff] at hqA
    obtain ⟨vB, hvB⟩ := hqA
    let w : Aˣ := Units.map (R.sect : B →* A) vB
    have hproj_w : Units.map (R.proj : A →* B) w = vB := by
      change ((Units.map (R.proj : A →* B)).comp (Units.map (R.sect : B →* A))) vB = vB
      rw [← Units.map_comp]
      have hid : (R.proj : A →* B).comp (R.sect : B →* A) = MonoidHom.id B :=
        congrArg RingHom.toMonoidHom hR
      rw [hid, Units.map_id, MonoidHom.id_apply]
    have hp_mem : u * (w ^ n)⁻¹ ∈ kerPrincipalUnits R.proj := by
      rw [kerPrincipalUnits, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hproj_w, hvB,
        mul_inv_cancel]
    obtain ⟨z, hz⟩ := hdiv.2 ⟨u * (w ^ n)⁻¹, hp_mem⟩
    have hz_pow : (z : Aˣ) ^ n = u * (w ^ n)⁻¹ := congrArg Subtype.val hz
    rw [mkK1ModPow_eq_zero_iff]
    refine ⟨(z : Aˣ) * w, ?_⟩
    rw [mul_pow, hz_pow, inv_mul_cancel_right]

/-- Geometric-series unit criterion: any `y ∈ A` with `(y - 1)^N = 0` is a unit in `A`. -/
theorem isUnit_of_sub_one_pow_eq_zero {A : Type*} [CommRing A] {y : A} {N : ℕ}
    (hN : (y - 1) ^ N = 0) :
    IsUnit y := by
  let x : A := 1 - y
  have hxN : x ^ N = 0 := by
    have hneg : x = -(y - 1) := by ring
    rw [hneg, neg_pow, hN, mul_zero]
  have hgeom : y * (∑ i ∈ Finset.range N, x ^ i) = 1 := by
    have hg := mul_neg_geom_sum x N
    rw [hxN, sub_zero, show 1 - x = y by ring] at hg
    exact hg
  exact isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range N, x ^ i, hgeom⟩

/-- Sum of a unit `u₀` and an element `z` with `z^N = 0` is a unit in any commutative ring `A`. -/
theorem isUnit_add_of_pow_eq_zero {A : Type*} [CommRing A] {u₀ z : A} (hu₀ : IsUnit u₀)
    {N : ℕ} (hz : z ^ N = 0) :
    IsUnit (u₀ + z) := by
  let uInv : A := ((hu₀.unit⁻¹ : Aˣ) : A)
  have hmul : u₀ * uInv = 1 := hu₀.mul_val_inv
  have hw_nil : ((1 + uInv * z) - 1) ^ N = 0 := by
    have hsub : (1 + uInv * z) - 1 = uInv * z := by ring
    rw [hsub, mul_pow, hz, mul_zero]
  have hw_unit : IsUnit (1 + uInv * z) := isUnit_of_sub_one_pow_eq_zero hw_nil
  have hprod : u₀ * (1 + uInv * z) = u₀ + z := by
    calc u₀ * (1 + uInv * z) = u₀ + (u₀ * uInv) * z := by ring
      _ = u₀ + 1 * z := by rw [hmul]
      _ = u₀ + z := by ring
  rw [← hprod]
  exact hu₀.mul hw_unit

/-- **Quadratic Newton–Hensel Step for Unipotent `n`-th Roots**: given `I^N = ⊥`, `IsUnit (n : A)`,
`u - 1 ∈ I`, `J ≤ I`, and an approximate root `y` with `y - 1 ∈ I` and `u - y^n ∈ J`, there
exists `y'` with `y' - 1 ∈ I` and `u - y'^n ∈ J^2`. -/
theorem newtonHensel_quadStep_nilpotent {A : Type*} [CommRing A] [Nontrivial A] {I J : Ideal A}
    {N : ℕ} (hI : I ^ N = ⊥) (hJI : J ≤ I) {n : ℕ} (hn : IsUnit (n : A))
    {u y : A} (hyI : y - 1 ∈ I) (hyJ : u - y ^ n ∈ J) :
    ∃ y' : A, y' - 1 ∈ I ∧ u - y' ^ n ∈ J ^ 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hy_pow0 : (y - 1) ^ N = 0 := by
    have hmem : (y - 1) ^ N ∈ I ^ N := Ideal.pow_mem_pow hyI N
    rwa [hI, Submodule.mem_bot] at hmem
  have hy_unit : IsUnit y := isUnit_of_sub_one_pow_eq_zero hy_pow0
  let w : A := (((hy_unit.pow m).unit⁻¹ : Aˣ) : A)
  have hyw : y ^ m * w = 1 := (hy_unit.pow m).mul_val_inv
  let nInv : A := ((hn.unit⁻¹ : Aˣ) : A)
  have hnn : ((m + 1 : ℕ) : A) * nInv = 1 := hn.mul_val_inv
  let h : A := nInv * w * (u - y ^ (m + 1))
  have hhJ : h ∈ J := J.mul_mem_left (nInv * w) hyJ
  refine ⟨y + h, ?_, ?_⟩
  · have hsum : (y + h) - 1 = (y - 1) + h := by ring
    rw [hsum]
    exact I.add_mem hyI (hJI hhJ)
  · have hexp : (h + y) ^ (m + 1) =
        y ^ (m + 1) + (u - y ^ (m + 1)) +
          ∑ j ∈ Finset.range m,
            h ^ (j + 2) * y ^ (m + 1 - (j + 2)) * ((m + 1).choose (j + 2) : A) := by
      rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        zero_add, pow_one, Nat.add_sub_cancel_right, Nat.choose_one_right]
      have hlin : h * y ^ m * ((m + 1 : ℕ) : A) = u - y ^ (m + 1) := by
        calc h * y ^ m * ((m + 1 : ℕ) : A)
            = (((m + 1 : ℕ) : A) * nInv) * (y ^ m * w) * (u - y ^ (m + 1)) := by ring
          _ = 1 * 1 * (u - y ^ (m + 1)) := by rw [hnn, hyw]
          _ = u - y ^ (m + 1) := by ring
      rw [hlin]
      ring
    have hrem : (∑ j ∈ Finset.range m,
        h ^ (j + 2) * y ^ (m + 1 - (j + 2)) * ((m + 1).choose (j + 2) : A)) ∈ J ^ 2 := by
      refine Submodule.sum_mem (J ^ 2) fun j _ ↦ ?_
      have hh2 : h ^ 2 ∈ J ^ 2 := Ideal.pow_mem_pow hhJ 2
      have hfac : h ^ (j + 2) * y ^ (m + 1 - (j + 2)) * ((m + 1).choose (j + 2) : A) =
          (h ^ j * y ^ (m + 1 - (j + 2)) * ((m + 1).choose (j + 2) : A)) * h ^ 2 := by
        rw [pow_add h j 2]
        ring
      rw [hfac]
      exact (J ^ 2).mul_mem_left _ hh2
    have hdiff : u - (y + h) ^ (m + 1) =
        -(∑ j ∈ Finset.range m,
          h ^ (j + 2) * y ^ (m + 1 - (j + 2)) * ((m + 1).choose (j + 2) : A)) := by
      rw [add_comm y h, hexp]
      ring
    rw [hdiff]
    exact (J ^ 2).neg_mem hrem

/-- **Explicit Nilpotent Unipotent Unique `n`-Divisibility**: for any ideal `I ≤ A` with
`I^N = ⊥` and any `n` with `IsUnit (n : A)`, every `u ∈ 1 + I` has a unique `n`-th root in
`1 + I`, so `v ↦ v ^ n` is an automorphism of `{u : Aˣ | (u : A) - 1 ∈ I}`. -/
theorem nilpotentIdeal_unipotent_pow_existsUnique {A : Type*} [CommRing A] {I : Ideal A}
    {N : ℕ} (hI : I ^ N = ⊥) {n : ℕ} (hn : IsUnit (n : A)) {u : A} (hu : u - 1 ∈ I) :
    ∃! v : A, v - 1 ∈ I ∧ v ^ n = u := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨1, ⟨by rw [sub_self]; exact I.zero_mem, Subsingleton.elim _ _⟩, ?_⟩
    intro v _
    exact Subsingleton.elim v 1
  · have hiter : ∀ k : ℕ, ∃ y : A, y - 1 ∈ I ∧ u - y ^ n ∈ I ^ (2 ^ k) := by
      intro k
      induction k with
      | zero =>
        refine ⟨1, by rw [sub_self]; exact I.zero_mem, ?_⟩
        rw [pow_zero, pow_one, one_pow]
        exact hu
      | succ k ih =>
        obtain ⟨y, hyI, hyk⟩ := ih
        have hJI : I ^ (2 ^ k) ≤ I :=
          Ideal.pow_le_self (pow_ne_zero k two_ne_zero)
        obtain ⟨y', hy'I, hy'k⟩ := newtonHensel_quadStep_nilpotent hI hJI hn hyI hyk
        have hpow_eq : (I ^ (2 ^ k)) ^ 2 = I ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]
        rw [hpow_eq] at hy'k
        exact ⟨y', hy'I, hy'k⟩
    obtain ⟨v, hvI, hvN⟩ := hiter N
    have hleN : N ≤ 2 ^ N := le_of_lt Nat.lt_two_pow_self
    have hv_bot : u - v ^ n ∈ (⊥ : Ideal A) := by
      rw [← hI]
      exact Ideal.pow_le_pow_right hleN hvN
    rw [Submodule.mem_bot] at hv_bot
    have hv_pow : v ^ n = u := (sub_eq_zero.mp hv_bot).symm
    refine ⟨v, ⟨hvI, hv_pow⟩, ?_⟩
    rintro v' ⟨hv'I, hv'pow⟩
    have hv_nil : (v - 1) ^ N = 0 := by
      have hm := Ideal.pow_mem_pow hvI N
      rwa [hI, Submodule.mem_bot] at hm
    have hv_unit : IsUnit v := isUnit_of_sub_one_pow_eq_zero hv_nil
    let vInv : A := ((hv_unit.unit⁻¹ : Aˣ) : A)
    have hvv : v * vInv = 1 := hv_unit.mul_val_inv
    let w : A := v' * vInv
    have hwI : w - 1 ∈ I := by
      have hw_eq : w - 1 = ((v' - 1) - (v - 1)) * vInv := by
        calc v' * vInv - 1 = v' * vInv - v * vInv := by rw [hvv]
          _ = ((v' - 1) - (v - 1)) * vInv := by ring
      rw [hw_eq]
      exact I.mul_mem_right vInv (I.sub_mem hv'I hvI)
    have hwn : w ^ n = 1 := by
      calc (v' * vInv) ^ n = v' ^ n * vInv ^ n := mul_pow v' vInv n
        _ = v ^ n * vInv ^ n := by rw [hv'pow, hv_pow]
        _ = (v * vInv) ^ n := (mul_pow v vInv n).symm
        _ = 1 := by rw [hvv, one_pow]
    let s : A := ∑ i ∈ Finset.range n, w ^ i
    have hs_mem : s - (n : A) ∈ I := by
      have hs_eq : s - (n : A) = ∑ i ∈ Finset.range n, (w ^ i - 1) := by
        simp only [s, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
      rw [hs_eq]
      refine Submodule.sum_mem I fun i _ ↦ ?_
      obtain ⟨q, hq⟩ : (w - 1) ∣ (w ^ i - 1) := sub_one_dvd_pow_sub_one w i
      rw [hq]
      exact I.mul_mem_right q hwI
    have hs_nil : (s - (n : A)) ^ N = 0 := by
      have hm := Ideal.pow_mem_pow hs_mem N
      rwa [hI, Submodule.mem_bot] at hm
    have hs_unit : IsUnit s := by
      have hs_add : s = (n : A) + (s - (n : A)) := by ring
      rw [hs_add]
      exact isUnit_add_of_pow_eq_zero hn hs_nil
    have hgeom0 : s * (w - 1) = 0 := by
      have hg := geom_sum_mul w n
      rw [hwn, sub_self] at hg
      exact hg
    have hw1 : w = 1 := sub_eq_zero.mp (hs_unit.mul_right_eq_zero.mp hgeom0)
    calc v' = v' * (v * vInv) := by rw [hvv, mul_one]
      _ = w * v := by ring
      _ = 1 * v := by rw [hw1]
      _ = v := one_mul v

/-- **Nilpotent Kernel Unipotent Bijectivity**: if `(RingHom.ker π)^N = ⊥` and `IsUnit (n : A)`,
then raising to the `n`-th power on `kerPrincipalUnits π` is bijective. -/
theorem nilpotentIdeal_kerPrincipalUnits_pow_bijective {A B : Type*} [CommRing A] [CommRing B]
    (π : A →+* B) {N : ℕ} (hkerN : (RingHom.ker π) ^ N = ⊥) {n : ℕ} (hn : IsUnit (n : A)) :
    Function.Bijective (powMonoidHom n : kerPrincipalUnits π →* kerPrincipalUnits π) := by
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    have hu1 : (u₁.1 : A) - 1 ∈ RingHom.ker π := (mem_kerPrincipalUnits_iff π).mp u₁.2
    have hu2 : (u₂.1 : A) - 1 ∈ RingHom.ker π := (mem_kerPrincipalUnits_iff π).mp u₂.2
    have hpow_eq : (u₁.1 : A) ^ n = (u₂.1 : A) ^ n := by
      have hv := congrArg (fun z : kerPrincipalUnits π ↦ (z.1 : A)) hu
      simpa only [powMonoidHom_apply, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using hv
    obtain ⟨_, _, huniq⟩ := nilpotentIdeal_unipotent_pow_existsUnique hkerN hn
      (u := (u₂.1 : A) ^ n) (by
        obtain ⟨q, hq⟩ : ((u₂.1 : A) - 1) ∣ ((u₂.1 : A) ^ n - 1) :=
          sub_one_dvd_pow_sub_one (u₂.1 : A) n
        rw [hq]
        exact (RingHom.ker π).mul_mem_right q hu2)
    have heqA : (u₁.1 : A) = (u₂.1 : A) :=
      (huniq (u₁.1 : A) ⟨hu1, hpow_eq⟩).trans (huniq (u₂.1 : A) ⟨hu2, rfl⟩).symm
    exact Subtype.ext (Units.ext heqA)
  · intro u
    have huI : (u.1 : A) - 1 ∈ RingHom.ker π := (mem_kerPrincipalUnits_iff π).mp u.2
    obtain ⟨v, ⟨hvI, hvn⟩, _⟩ := nilpotentIdeal_unipotent_pow_existsUnique hkerN hn huI
    have hv_nil : (v - 1) ^ N = 0 := by
      have hm := Ideal.pow_mem_pow hvI N
      rwa [hkerN, Submodule.mem_bot] at hm
    have hv_unit : IsUnit v := isUnit_of_sub_one_pow_eq_zero hv_nil
    refine ⟨⟨hv_unit.unit, ?_⟩, ?_⟩
    · rw [mem_kerPrincipalUnits_iff, IsUnit.unit_spec]
      exact hvI
    · apply Subtype.ext
      apply Units.ext
      change v ^ n = (u.1 : A)
      exact hvn

/-- **Gabber–Suslin Split Nilpotent Pair `K₁`-Rigidity**: for any ring retraction
`R : RingRetraction A B` (`π ∘ σ = id_B`) with nilpotent kernel `(ker π)^N = ⊥` and
`IsUnit (n : A)`, `π` induces isomorphisms `μ_n(A) ≃* μ_n(B)` and
`Aˣ / (Aˣ)^n ≃+ Bˣ / (Bˣ)^n`. -/
theorem retraction_rigidity_of_nilpotent_ker {A B : Type*} [CommRing A] [CommRing B]
    (R : RingRetraction A B) (hR : IsRingRetraction R) {N : ℕ}
    (hkerN : (RingRetraction.kerIdeal R) ^ N = ⊥) {n : ℕ} (hn : IsUnit (n : A)) :
    Function.Bijective (rootsOfUnityMap R.proj n) ∧
      Function.Bijective (k1ModPowMap R.proj n) :=
  retraction_k1_rigidity_of_bijective_kerPow R hR n
    (nilpotentIdeal_kerPrincipalUnits_pow_bijective R.proj hkerN hn)

end SplitNilpotentRigidity

/-! ## Section 4: Algebraically Closed Field Extensions and Kummer K₁-Rigidity -/

section AlgClosedExtensionRigidity

/-- Every algebraically closed field `k` has `n`-divisible multiplicative group `kˣ` (`n ≠ 0`) and
trivial `k1ModPow k n`. -/
theorem algClosed_k1_divisible (k : Type*) [Field k] [IsAlgClosed k] (n : ℕ) [NeZero n] :
    IsNDivisible (Additive kˣ) n ∧ Subsingleton (k1ModPow k n) := by
  have hdiv : IsNDivisible (Additive kˣ) n := by
    intro x
    let u : kˣ := Additive.toMul x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (NeZero.pos n)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne n)] at hy
      exact u.ne_zero hy.symm
    refine ⟨Additive.ofMul (Units.mk0 y hy0), ?_⟩
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul]
    exact Units.ext hy
  have hsub_mod : Subsingleton (modNsmulQuot (Additive kˣ) n) :=
    (isNDivisible_iff_subsingleton_modNsmulQuot (Additive kˣ) n).mp hdiv
  have hsub_k1 : Subsingleton (k1ModPow k n) :=
    Equiv.subsingleton (additiveUnitsModNsmulEquivK1ModPow k n).symm.toEquiv
  exact ⟨hdiv, hsub_k1⟩

/-- Over an algebraically closed field `k` in which `n` is invertible (`IsUnit (n : k)`), `μ_n(k)`
is cyclic of exact cardinality `n`. -/
theorem algClosed_rootsOfUnity_card_eq (k : Type*) [Field k] [IsAlgClosed k] {n : ℕ}
    (hn : IsUnit (n : k)) :
    IsCyclic (rootsOfUnity n k) ∧ Nat.card (rootsOfUnity n k) = n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : k) := ⟨hn.ne_zero⟩
  have : HasEnoughRootsOfUnity k n := IsSepClosed.hasEnoughRootsOfUnity k n
  exact ⟨inferInstance, HasEnoughRootsOfUnity.natCard_rootsOfUnity k n⟩

/-- **Algebraically Closed Kummer `K₁` Torsion Rigidity Along Field Homomorphisms**: for any ring
homomorphism `φ : k →+* Ω` between algebraically closed fields with `IsUnit (n : k)`, `φ` induces
a bijection `μ_n(k) →* μ_n(Ω)` between cyclic groups of order `n`. -/
theorem algClosed_rootsOfUnityMap_bijective {k Ω : Type*} [Field k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] (φ : k →+* Ω) {n : ℕ} (hn : IsUnit (n : k)) :
    Function.Bijective (rootsOfUnityMap φ n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have : NeZero n := ⟨hn0⟩
  have hcard_k : Nat.card (rootsOfUnity n k) = n := (algClosed_rootsOfUnity_card_eq k hn).2
  have hnΩ : IsUnit (n : Ω) := by
    rw [← map_natCast φ]
    exact hn.map φ
  have hcard_Ω : Nat.card (rootsOfUnity n Ω) = n := (algClosed_rootsOfUnity_card_eq Ω hnΩ).2
  have hinj : Function.Injective (rootsOfUnityMap φ n) := by
    intro ζ₁ ζ₂ h
    apply Subtype.ext
    apply Units.ext
    apply φ.injective
    have hv := congrArg (fun z : rootsOfUnity n Ω ↦ ((z : Ωˣ) : Ω)) h
    simpa only [coe_rootsOfUnityMap] using hv
  have hfin_k : Finite (rootsOfUnity n k) :=
    Nat.finite_of_card_ne_zero (hcard_k.trans_ne hn0)
  have hfin_Ω : Finite (rootsOfUnity n Ω) :=
    Nat.finite_of_card_ne_zero (hcard_Ω.trans_ne hn0)
  let := Fintype.ofFinite (rootsOfUnity n k)
  let := Fintype.ofFinite (rootsOfUnity n Ω)
  refine (Fintype.bijective_iff_injective_and_card (rootsOfUnityMap φ n)).mpr ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_k, hcard_Ω]

/-- Canonical multiplicative isomorphism `μ_n(k) ≃* μ_n(Ω)` along any `φ : k →+* Ω` between
algebraically closed fields when `IsUnit (n : k)`. -/
@[expose]
def algClosedRootsOfUnityEquivOfRingHom {k Ω : Type*} [Field k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] (φ : k →+* Ω) {n : ℕ} (hn : IsUnit (n : k)) :
    rootsOfUnity n k ≃* rootsOfUnity n Ω :=
  MulEquiv.ofBijective (rootsOfUnityMap φ n) (algClosed_rootsOfUnityMap_bijective φ hn)

/-- Canonical multiplicative isomorphism `μ_n(k) ≃* μ_n(Ω)` for an algebra extension `k ⊆ Ω` of
algebraically closed fields when `IsUnit (n : k)`. -/
@[expose]
def algClosedRootsOfUnityEquiv (k Ω : Type*) [Field k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : IsUnit (n : k)) :
    rootsOfUnity n k ≃* rootsOfUnity n Ω :=
  algClosedRootsOfUnityEquivOfRingHom (algebraMap k Ω) hn

/-- Equality of root-of-unity cardinalities `|μ_n(k)| = |μ_n(Ω)| = n` along any algebra extension
`k ⊆ Ω` of algebraically closed fields when `IsUnit (n : k)`. -/
theorem natCard_rootsOfUnity_eq_of_algClosed_algebra (k Ω : Type*) [Field k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {n : ℕ} (hn : IsUnit (n : k)) :
    Nat.card (rootsOfUnity n Ω) = Nat.card (rootsOfUnity n k) ∧
      Nat.card (rootsOfUnity n k) = n :=
  ⟨(Nat.card_congr (algClosedRootsOfUnityEquiv k Ω hn).toEquiv).symm,
    (algClosed_rootsOfUnity_card_eq k hn).2⟩

/-- **Suslin Universal-Coefficient Rigidity on Kummer `K₁` of Algebraically Closed Extensions**:
for any `φ : k →+* Ω` between algebraically closed fields with `IsUnit (n : k)`, the induced
universal-coefficient morphism on `splitUnivCoeffSequence (Additive kˣ) (Additive kˣ) n` is
bijective of exact cardinality `n`. -/
theorem algClosed_kummerK1UnivCoeff_bijective {k Ω : Type*} [Field k] [IsAlgClosed k]
    [Field Ω] [IsAlgClosed Ω] (φ : k →+* Ω) {n : ℕ} (hn : IsUnit (n : k)) :
    let uMap : Additive kˣ →+ Additive Ωˣ := (Units.map (φ : k →* Ω)).toAdditive
    Function.Bijective (splitUnivCoeffHom uMap uMap n).mapCoeff ∧
      Nat.card (modNsmulQuot (Additive kˣ) n × nsmulTorsion (Additive kˣ) n) = n := by
  intro uMap
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have : NeZero n := ⟨hn0⟩
  have hdiv_k : IsNDivisible (Additive kˣ) n := (algClosed_k1_divisible k n).1
  have hdiv_Ω : IsNDivisible (Additive Ωˣ) n := (algClosed_k1_divisible Ω n).1
  have htors_bij : Function.Bijective (nsmulTorsionMap uMap n) := by
    let eK := additiveUnitsTorsionEquivRootsOfUnity k n
    let eΩ := additiveUnitsTorsionEquivRootsOfUnity Ω n
    have hmu := algClosed_rootsOfUnityMap_bijective φ hn
    have hEq : (eΩ.toEquiv.trans Additive.toMul) ∘ (nsmulTorsionMap uMap n) =
        (rootsOfUnityMap φ n) ∘ (eK.toEquiv.trans Additive.toMul) := by
      funext x
      apply Subtype.ext
      rfl
    have hrhs : Function.Bijective ((rootsOfUnityMap φ n) ∘ (eK.toEquiv.trans Additive.toMul)) :=
      hmu.comp (eK.toEquiv.trans Additive.toMul).bijective
    rw [← hEq] at hrhs
    refine ⟨fun x y h ↦ hrhs.1 (congrArg (eΩ.toEquiv.trans Additive.toMul) h), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hrhs.2 ((eΩ.toEquiv.trans Additive.toMul) y)
    exact ⟨x, (eΩ.toEquiv.trans Additive.toMul).injective hx⟩
  have hcoeff_bij : Function.Bijective (splitUnivCoeffHom uMap uMap n).mapCoeff :=
    (suslin_bijective_mapCoeff_iff_bijective_torsion
      (isUnivCoeffShortExact_split (Additive kˣ) (Additive kˣ) n)
      (isUnivCoeffShortExact_split (Additive Ωˣ) (Additive Ωˣ) n)
      (splitUnivCoeffHom uMap uMap n)
      (isCompatible_splitUnivCoeffHom uMap uMap n)
      hdiv_k hdiv_Ω).mpr htors_bij
  have hsub_mod : Subsingleton (modNsmulQuot (Additive kˣ) n) :=
    (isNDivisible_iff_subsingleton_modNsmulQuot (Additive kˣ) n).mp hdiv_k
  have hc_mod : Nat.card (modNsmulQuot (Additive kˣ) n) = 1 := Nat.card_unique
  have hc_tors : Nat.card (nsmulTorsion (Additive kˣ) n) = n := by
    rw [Nat.card_congr (additiveUnitsTorsionEquivRootsOfUnity k n).toEquiv,
      Nat.card_congr Additive.toMul]
    exact (algClosed_rootsOfUnity_card_eq k hn).2
  refine ⟨hcoeff_bij, ?_⟩
  rw [Nat.card_prod, hc_mod, hc_tors, one_mul]

end AlgClosedExtensionRigidity

/-! ## Section 5: Concrete Instantiations and Cross-Module Synthesis -/

section ConcreteRigiditySynthesis

/-- Canonical `RingRetraction (DualNumber B) B` (`a + bε ↦ a`, `a ↦ a + 0ε`). -/
@[expose]
def dualNumberRetraction (B : Type*) [CommRing B] : RingRetraction (DualNumber B) B where
  proj := (TrivSqZeroExt.fstHom B B B).toRingHom
  sect := TrivSqZeroExt.inlHom B B

/-- `dualNumberRetraction B` is a valid ring retraction (`fstHom ∘ inlHom = id_B`). -/
theorem isRingRetraction_dualNumber (B : Type*) [CommRing B] :
    IsRingRetraction (dualNumberRetraction B) := by
  ext b
  rfl

/-- Square-zero kernel theorem: `(ker (dualNumberRetraction B).proj)^2 = ⊥`. -/
theorem sq_kerIdeal_dualNumber_eq_bot (B : Type*) [CommRing B] :
    (RingRetraction.kerIdeal (dualNumberRetraction B)) ^ 2 = ⊥ := by
  rw [sq, Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    have hxfst : x.fst = 0 := hx
    have hyfst : y.fst = 0 := hy
    ext
    · change x.fst * y.fst = 0
      rw [hxfst, zero_mul]
    · change x.fst * y.snd + x.snd * y.fst = 0
      rw [hxfst, hyfst, zero_mul, mul_zero, add_zero]
  · intro a b ha hb
    rw [ha, hb, add_zero]

/-- **General Dual-Number `K₁`-Rigidity**: for any commutative ring `B` and `n : ℕ` invertible in
`B`, `(DualNumber B)ˣ` and `Bˣ` have isomorphic `n`-th roots of unity and mod-`n`
`K₁`-quotients. -/
theorem dualNumber_k1_rigidity (B : Type*) [CommRing B] {n : ℕ} (hn : IsUnit (n : B)) :
    Function.Bijective (rootsOfUnityMap (dualNumberRetraction B).proj n) ∧
      Function.Bijective (k1ModPowMap (dualNumberRetraction B).proj n) := by
  have hnD : IsUnit (n : DualNumber B) := by
    rw [← map_natCast (dualNumberRetraction B).sect]
    exact hn.map (dualNumberRetraction B).sect
  exact retraction_rigidity_of_nilpotent_ker (dualNumberRetraction B)
    (isRingRetraction_dualNumber B) (sq_kerIdeal_dualNumber_eq_bot B) hnD

/-- **Concrete Synthesis 1 (`DualNumber (ZMod 7)` at `n = 3`)**: combining split nilpotent pair
rigidity with Module 1's finite cyclic formulas yields
`|μ_3(𝔽_7[ε])| = 3` and `|𝔽_7[ε]ˣ / (𝔽_7[ε]ˣ)^3| = 3`. -/
theorem dualNumber_zmod_seven_three_rigidity :
    Nat.card (rootsOfUnity 3 (DualNumber (ZMod 7))) = 3 ∧
      Nat.card (k1ModPow (DualNumber (ZMod 7)) 3) = 3 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hn : IsUnit (3 : ZMod 7) := IsUnit.mk0 (3 : ZMod 7) (by
    intro h0
    have hdvd : 7 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 7).mp h0
    omega)
  obtain ⟨hbij_mu, hbij_k1⟩ := dualNumber_k1_rigidity (ZMod 7) (n := 3) hn
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective _ hbij_mu), natCard_rootsOfUnity_zmod 7 3]
    norm_num
  · rw [Nat.card_congr (Equiv.ofBijective _ hbij_k1), natCard_k1ModPow_zmod 7 3]
    norm_num

/-- Field embedding `AlgebraicClosure ℚ →+* ℂ` constructed via `IsAlgClosed.lift`. -/
@[expose]
def algClosureRatToComplexHom : AlgebraicClosure ℚ →+* ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom

/-- **Concrete Synthesis 2 (`AlgebraicClosure ℚ` vs `ℂ` for all `n ≥ 1`)**: for every `n ≠ 0`,
`algClosureRatToComplexHom` induces an isomorphism `μ_n(ℚ̄) ≃* μ_n(ℂ)` of cyclic groups of order
`n`, while `k1ModPow (AlgebraicClosure ℚ) n` and `k1ModPow ℂ n` are subsingletons. -/
theorem algClosureRat_complex_rigidity (n : ℕ) [NeZero n] :
    Function.Bijective (rootsOfUnityMap algClosureRatToComplexHom n) ∧
      Nat.card (rootsOfUnity n (AlgebraicClosure ℚ)) = n ∧
      Subsingleton (k1ModPow (AlgebraicClosure ℚ) n) := by
  have hn : IsUnit (n : AlgebraicClosure ℚ) :=
    IsUnit.mk0 (n : AlgebraicClosure ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  exact ⟨algClosed_rootsOfUnityMap_bijective algClosureRatToComplexHom hn,
    (algClosed_rootsOfUnity_card_eq (AlgebraicClosure ℚ) hn).2,
    (algClosed_k1_divisible (AlgebraicClosure ℚ) n).2⟩

/-- **Concrete Synthesis 3 (`ℤ_[7]` / `ZMod 7` / `ℚ_[7]` Universal-Coefficient Cross-Module
Synthesis at `n = 3`)**: the mod-`3` universal-coefficient `K₁`-carrier of `ℤ_[7]` maps
bijectively onto that of `ZMod 7` of order `9`, while `ℚ_[7]` has order `27`. -/
theorem padic_seven_three_univCoeff_synthesis :
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    Nat.card (modNsmulQuot (Additive ℤ_[7]ˣ) 3 × nsmulTorsion (Additive ℤ_[7]ˣ) 3) = 9 ∧
      Nat.card (modNsmulQuot (Additive (ZMod 7)ˣ) 3 × nsmulTorsion (Additive (ZMod 7)ˣ) 3) = 9 ∧
      Nat.card (modNsmulQuot (Additive ℚ_[7]ˣ) 3 × nsmulTorsion (Additive ℚ_[7]ˣ) 3) = 27 := by
  intro _
  have hcop : Nat.Coprime 7 3 := by norm_num
  obtain ⟨hc_qp, hc_zp, hc_mu_qp⟩ := natCard_k1ModPow_padic_seven_three
  have hc_mu_zp : Nat.card (rootsOfUnity 3 ℤ_[7]) = 3 := by
    rw [natCard_rootsOfUnity_padicInt_of_coprime 7 hcop]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_congr (additiveUnitsModNsmulEquivK1ModPow ℤ_[7] 3).toEquiv,
      Nat.card_congr (additiveUnitsTorsionEquivRootsOfUnity ℤ_[7] 3).toEquiv,
      Nat.card_congr Additive.toMul, hc_zp, hc_mu_zp]
  · rw [Nat.card_prod, Nat.card_congr (additiveUnitsModNsmulEquivK1ModPow (ZMod 7) 3).toEquiv,
      Nat.card_congr (additiveUnitsTorsionEquivRootsOfUnity (ZMod 7) 3).toEquiv,
      Nat.card_congr Additive.toMul, natCard_k1ModPow_zmod 7 3, natCard_rootsOfUnity_zmod 7 3]
    norm_num
  · rw [Nat.card_prod, Nat.card_congr (additiveUnitsModNsmulEquivK1ModPow ℚ_[7] 3).toEquiv,
      Nat.card_congr (additiveUnitsTorsionEquivRootsOfUnity ℚ_[7] 3).toEquiv,
      Nat.card_congr Additive.toMul, hc_qp, hc_mu_qp]

end ConcreteRigiditySynthesis

/-! ## Section 6: Drop-One-Hypothesis Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness 1 (dropping `IsUnit (n : A)` in nilpotent pair rigidity: `DualNumber (ZMod p)` at
`n = p`)**: for every prime `p`, the unipotent element `1 + ε` has order `p` in
`(DualNumber (ZMod p))ˣ`, making `μ_p(𝔽_p[ε])` non-trivial while `|μ_p(𝔽_p)| = 1`. -/
theorem not_bijective_rootsOfUnityMap_dualNumber_self (p : ℕ) [Fact p.Prime] :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    Nontrivial (rootsOfUnity p (DualNumber (ZMod p))) ∧
      Nat.card (rootsOfUnity p (ZMod p)) = 1 ∧
      ¬ Function.Bijective (rootsOfUnityMap (dualNumberRetraction (ZMod p)).proj p) := by
  have hp_ne0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp_ne0⟩
  have hpow_inr : ∀ k : ℕ,
      (1 + TrivSqZeroExt.inr (1 : ZMod p) : DualNumber (ZMod p)) ^ k =
        1 + TrivSqZeroExt.inr (k : ZMod p) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, TrivSqZeroExt.inr_zero, add_zero]
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ, TrivSqZeroExt.inr_add]
      calc (1 + TrivSqZeroExt.inr (k : ZMod p)) * (1 + TrivSqZeroExt.inr (1 : ZMod p))
          = 1 + TrivSqZeroExt.inr (k : ZMod p) + TrivSqZeroExt.inr (1 : ZMod p) +
              (TrivSqZeroExt.inr (k : ZMod p) : DualNumber (ZMod p)) *
                TrivSqZeroExt.inr (1 : ZMod p) := by ring
        _ = 1 + (TrivSqZeroExt.inr (k : ZMod p) + TrivSqZeroExt.inr (1 : ZMod p)) := by
          rw [TrivSqZeroExt.inr_mul_inr, add_zero, add_assoc]
  let u : (DualNumber (ZMod p))ˣ := TauCeti.dualNumberUnit (1 : ZMod p)
  have hu_pow : u ^ p = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, TauCeti.coe_dualNumberUnit, hpow_inr p,
      CharP.cast_eq_zero (ZMod p) p, TrivSqZeroExt.inr_zero, add_zero, Units.val_one]
  let ζ : rootsOfUnity p (DualNumber (ZMod p)) := ⟨u, (mem_rootsOfUnity p u).mpr hu_pow⟩
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hsnd := congrArg (fun z : rootsOfUnity p (DualNumber (ZMod p)) ↦
      (((z : (DualNumber (ZMod p))ˣ) : DualNumber (ZMod p))).snd) h1
    have hlhs : (((ζ : (DualNumber (ZMod p))ˣ) : DualNumber (ZMod p))).snd = (1 : ZMod p) := by
      have hζu : (ζ : (DualNumber (ZMod p))ˣ) = u := rfl
      rw [hζu, TauCeti.coe_dualNumberUnit]
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add]
    have hrhs : ((((1 : rootsOfUnity p (DualNumber (ZMod p))) :
        (DualNumber (ZMod p))ˣ) : DualNumber (ZMod p))).snd = 0 :=
      TrivSqZeroExt.snd_one
    rw [hlhs, hrhs] at hsnd
    exact one_ne_zero hsnd
  have hc_fp : Nat.card (rootsOfUnity p (ZMod p)) = 1 := by
    rw [natCard_rootsOfUnity_zmod]
    have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hcop : Nat.Coprime p (p - 1) := by
      have h1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left (p - 1)
    exact hcop.gcd_eq_one
  refine ⟨⟨⟨ζ, 1, hζ_ne1⟩⟩, hc_fp, fun hbij ↦ ?_⟩
  have huniq := Nat.card_eq_one_iff_unique.mp hc_fp
  have hsub_cod : Subsingleton (rootsOfUnity p (ZMod p)) := huniq.1
  have hsub_dom : Subsingleton (rootsOfUnity p (DualNumber (ZMod p))) :=
    Function.Injective.subsingleton hbij.1
  exact hζ_ne1 (Subsingleton.elim ζ 1)

/-- **Sharpness 2 (dropping `IsAlgClosed k` in extension rigidity: `ℚ ↪ ℂ` at `n = 3`)**: although
`IsUnit (3 : ℚ)` and `IsAlgClosed ℂ` hold, `|μ_3(ℚ)| = 1 < 3 = |μ_3(ℂ)|`, `ℚˣ` is NOT
`3`-divisible (`2 ∉ (ℚˣ)^3`), and `rootsOfUnityMap (algebraMap ℚ ℂ) 3` is NOT bijective. -/
theorem not_bijective_rootsOfUnityMap_rat_complex_three :
    Nat.card (rootsOfUnity 3 ℚ) = 1 ∧
      Nat.card (rootsOfUnity 3 ℂ) = 3 ∧
      (¬ IsNDivisible (Additive ℚˣ) 3 ∧
        ¬ Function.Bijective (rootsOfUnityMap (algebraMap ℚ ℂ) 3)) := by
  have hsubQ : Subsingleton (rootsOfUnity 3 ℚ) := by
    refine ⟨fun ζ₁ ζ₂ ↦ ?_⟩
    have h1 : ∀ ζ : rootsOfUnity 3 ℚ, ζ = 1 := by
      intro ζ
      have hpow : ((ζ : ℚˣ) : ℚ) ^ 3 = 1 := (mem_rootsOfUnity' 3 _).mp ζ.2
      have hq1 : ((ζ : ℚˣ) : ℚ) = 1 := by
        nlinarith [sq_nonneg (((ζ : ℚˣ) : ℚ) - 1), sq_nonneg (((ζ : ℚˣ) : ℚ) + (1 / 2 : ℚ))]
      exact Subtype.ext (Units.ext hq1)
    exact (h1 ζ₁).trans (h1 ζ₂).symm
  have hcQ : Nat.card (rootsOfUnity 3 ℚ) = 1 := Nat.card_unique
  have hcC : Nat.card (rootsOfUnity 3 ℂ) = 3 :=
    (algClosed_rootsOfUnity_card_eq ℂ (IsUnit.mk0 (3 : ℂ) (by norm_num))).2
  have hnot_div : ¬ IsNDivisible (Additive ℚˣ) 3 := by
    intro hdiv
    obtain ⟨y, hy⟩ := hdiv (Additive.ofMul (Units.mk0 (2 : ℚ) (by norm_num)))
    have hy_pow : ((Additive.toMul y : ℚˣ) : ℚ) ^ 3 = ((2 : ℕ) : ℚ) := by
      have hu := congrArg (fun z : Additive ℚˣ ↦ ((Additive.toMul z : ℚˣ) : ℚ)) hy
      simpa only [toMul_nsmul, Units.val_pow_eq_pow_val, toMul_ofMul, Units.val_mk0,
        Nat.cast_ofNat] using hu
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval := congrArg (padicValRat 2) hy_pow
    rw [padicValRat.pow, padicValRat.self one_lt_two] at hval
    omega
  refine ⟨hcQ, hcC, hnot_div, fun hbij ↦ ?_⟩
  have heq := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [hcQ, hcC] at heq
  omega

/-- **Sharpness 3 (dropping `IsNDivisible` in Suslin's Universal-Coefficient Rigidity: `ℤ → 0`)**:
for every `n ≥ 2`, the morphism `splitUnivCoeffHom (0 : ℤ →+ ZMod 1) 0 n` induces a bijection on
`n`-torsion `0[n] →+ 0[n]`, YET `ℤ` is NOT `n`-divisible and `mapCoeff` is NOT bijective. -/
theorem not_bijective_mapCoeff_int_to_zero {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (nsmulTorsionMap (0 : ℤ →+ ZMod 1) n) ∧
      ¬ IsNDivisible ℤ n ∧
      ¬ Function.Bijective
        (splitUnivCoeffHom (0 : ℤ →+ ZMod 1) (0 : ZMod 1 →+ ZMod 1) n).mapCoeff := by
  have hsub_tors : Subsingleton (nsmulTorsion (ZMod 1) n) := by
    refine ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hsub_mod : Subsingleton (modNsmulQuot (ZMod 1) n) := by
    have h0 : ∀ q : modNsmulQuot (ZMod 1) n, q = 0 := by
      intro q
      obtain ⟨x, rfl⟩ := mkModNsmulQuot_surjective (ZMod 1) n q
      rw [Subsingleton.elim x 0, map_zero]
    exact ⟨fun q₁ q₂ ↦ (h0 q₁).trans (h0 q₂).symm⟩
  have hbij_tors : Function.Bijective (nsmulTorsionMap (0 : ℤ →+ ZMod 1) n) := by
    refine ⟨fun x y _ ↦ ?_, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    apply Subtype.ext
    have hx0 : n • x.1 = 0 := x.2
    have hy0 : n • y.1 = 0 := y.2
    rw [nsmul_eq_mul] at hx0 hy0
    have hn0 : (n : ℤ) ≠ 0 := by omega
    exact ((mul_eq_zero.mp hx0).resolve_left hn0).trans
      ((mul_eq_zero.mp hy0).resolve_left hn0).symm
  have hnot_div : ¬ IsNDivisible ℤ n := by
    intro hdiv
    obtain ⟨y, hy⟩ := hdiv 1
    rw [nsmul_eq_mul] at hy
    rcases le_or_gt y 0 with hle | hgt
    · nlinarith
    · nlinarith
  refine ⟨hbij_tors, hnot_div, fun hbij ↦ ?_⟩
  let q1 : modNsmulQuot ℤ n × nsmulTorsion (ZMod 1) n := (mkModNsmulQuot ℤ n 1, 0)
  have hmap0 : (splitUnivCoeffHom (0 : ℤ →+ ZMod 1) (0 : ZMod 1 →+ ZMod 1) n).mapCoeff q1 = 0 :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hq1_eq0 : q1 = 0 := hbij.1 (hmap0.trans (map_zero _).symm)
  have hmk0 : mkModNsmulQuot ℤ n 1 = 0 := (Prod.ext_iff.mp hq1_eq0).1
  obtain ⟨y, hy⟩ := (mkModNsmulQuot_eq_zero_iff ℤ n 1).mp hmk0
  rw [nsmul_eq_mul] at hy
  rcases le_or_gt y 0 with hle | hgt
  · nlinarith
  · nlinarith

end SharpnessCounterexamples

end PaperLib.NumberTheory.Iwasawa.SuslinTorsionRigidity.GabberSuslinRigidity
