module

public import PaperLib.Algebra.KTheory.DedekindSymbols.EuclideanMilnorFiniteness
public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.OddPrimeFiniteness

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

open PaperLib.Algebra.KTheory

noncomputable section

/-!
# Quillen Tame Residue Localization Exactness and Prime-to-`ℓ` `K₂` Completion

For a Dedekind domain `R` with fraction field `F` and a set `S` of height-one prime ideals of `R`,
combining Stein's local-ring `K₂` symbol generation over discrete valuation localizations with
Matsumoto's presentation of `K₂(F)` connects integral algebraic `K₂(R)` and `S`-integral
`K₂(R_S)` directly to the Bass–Tate tame boundary sequence on `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)`,
following D. Quillen (*Lecture Notes in Math.* **341**, 1973, pp. 85–147 and 179–198), H. Bass and
J. Tate (*Lecture Notes in Math.* **342**, 1973, pp. 349–446), J. Tate (*Invent. Math.* **36**,
1976, Theorem 6.2), and C. Soulé (*Invent. Math.* **55**, 1979, p. 276 and Corollary p. 287).

## Mathematical Overview

1. **Integral and `S`-Integral Vanishing of Local Tame Symbols on Full `AlgebraicK2`**:
   Bridging the multiplicative Dedekind tame homomorphism `dedekindTameK2Hom` with the additive
   boundary `algebraicK2LocalTameHom` proves unconditionally that *every* class in
   `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)` vanishes at all height-one primes of `R`,
   and *every* class in
   `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F))` vanishes at all height-one
   primes outside `S`,
   yielding canonical localization homomorphisms `intTameHom` and `locTameHom`.
2. **Quillen Tame Localization Exactness (`IsTameExact`)**:
   Characterizes exactness of `0 → K₂(R) → K₂(F) → ⨁_{v ∉ S} (R / 𝔭_v)ˣ`, proves equivalence at
   `S = ∅` with bijectivity of `intTameHom`, constructs the canonical isomorphism
   `quillenTameEquiv`, proves residue-unit subsingleton invariance of `algebraicK2STameKernel`, and
   transfers `Finite`, `Nat.card`, and `Group.FG` between `PaperLib.Algebra.KTheory.AlgebraicK2 R`
   and
   `algebraicK2TameKernel R F`.
3. **Admissible Prime-to-`ℓ` Loci (`IsPrimeLocus`) and `ℤ_ℓ`-Tensor Isomorphisms**:
   For any prime `ℓ` and set `S ⊇ S_ℓ` of finite places of a number field `F` whose residue unit
   groups `(𝓞 F ⧸ v.asIdeal)ˣ` have order coprime to `ℓ` (in particular `S = S_ℓ`), constructs the
   canonical torsion isomorphism `locusTorsionEquiv` and `ℤ_ℓ`-linear completion isomorphisms
   `locusPadicEquiv` and `quillenPadicEquiv` identifying
   `ℤ_ℓ ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` with
   `ℤ_ℓ ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S`.
4. **Unconditional Arithmetic Realizations and Sharpness Counterexamples**:
   Establishes `IsTameExact ℤ ℚ ∅`, `IsTameExact (𝓞 ℚ) ℚ ∅`, and the dyadic boundary phenomenon
   `IsTameExact (𝓞 ℚ) ℚ ratTwoSet` (`|(ℤ/2ℤ)ˣ| = 1`), contrasted with failure of `IsTameExact` at
   `(3)` over `ℤ` and `ratThreeSet` over `𝓞 ℚ` (`|(ℤ/3ℤ)ˣ| = 2`), admissibility of `ratThreeSet` and
   `ratThreeSet ∪ ratTwoSet` for `IsPrimeLocus ℚ 3`, failure on `∅`, and the odd-vs-dyadic
   `ℤ_ℓ`-completion dichotomy on `ratIntGen`.
-/

open PaperLib
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness

open PaperLib.Algebra.KTheory PaperLib.Algebra.KTheory.DedekindSymbols
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
open scoped DirectSum NumberField TensorProduct

universe u

/-- Scoped primality witness `Fact (Nat.Prime 2)`. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- Scoped primality witness `Fact (Nat.Prime 3)`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

/-! ### 1. Integral and `S`-Integral Localization into Tame Kernels on `AlgebraicK2` -/

/-- Canonical ring homomorphism embedding a Dedekind domain `R` into its subring `S.integer F` of
`S`-integers inside a fraction field `F`. -/
@[expose]
def intLocHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    R →+* S.integer F where
  toFun r := ⟨algebraMap R F r, fun v _ ↦ v.valuation_le_one r⟩
  map_one' := Subtype.ext (map_one (algebraMap R F))
  map_mul' a b := Subtype.ext (map_mul (algebraMap R F) a b)
  map_zero' := Subtype.ext (map_zero (algebraMap R F))
  map_add' a b := Subtype.ext (map_add (algebraMap R F) a b)

/-- Underlying fraction-field value of `intLocHom R F S r` agrees with `algebraMap R F r`. -/
@[scoped simp]
theorem coe_intLocHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (r : R) :
    (intLocHom R F S r : F) = algebraMap R F r :=
  rfl

/-- Additive homomorphism `Additive (AlgebraicK2 (S.integer F)) →+ Additive (AlgebraicK2 F)`
induced by the canonical inclusion `(S.integer F).subtype : S.integer F →+* F`. -/
@[expose]
def locIntMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    Additive (AlgebraicK2 (S.integer F)) →+ Additive (AlgebraicK2 F) :=
  MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (S.integer F).subtype)

/-- Evaluation of `locIntMap R F S` on `Additive.ofMul z`. -/
@[scoped simp]
theorem locIntMap_ofMul (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (z : PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F)) :
    locIntMap R F S (Additive.ofMul z) =
      Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (S.integer F).subtype z) :=
  rfl

/-- Functorial factorization `locIntMap R F S ∘ AlgebraicK2.map (intLocHom R F S) =
algebraicK2IntegralMap R F`. -/
theorem locIntMap_comp_intLocHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    (locIntMap R F S).comp
        (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (intLocHom R F S))) =
      algebraicK2IntegralMap R F := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have hring : (S.integer F).subtype.comp (intLocHom R F S) = algebraMap R F :=
    RingHom.ext fun r ↦ rfl
  change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (S.integer F).subtype
      (PaperLib.Algebra.KTheory.AlgebraicK2.map (intLocHom R F S) (Additive.toMul x))) =
    Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap R F) (Additive.toMul x))
  rw [PaperLib.Algebra.KTheory.AlgebraicK2.map_map, hring]

private theorem milnorFieldEquiv_eq_symm (F : Type u) [Field F]
    (w : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2FieldAddEquivMilnor F w =
      (milnorKGroupTwoAddEquivAlgebraicK2 F).symm w := by
  let lhs : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup F 2 :=
    (algebraicK2FieldAddEquivMilnor F).toAddMonoidHom
  let rhs : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ TauCeti.MilnorKGroup F 2 :=
    (milnorKGroupTwoAddEquivAlgebraicK2 F).symm.toAddMonoidHom
  have heq : lhs = rhs := additiveAlgebraicK2_hom_ext fun a b ↦ by
    change algebraicK2FieldAddEquivMilnor F (Additive.ofMul (milnorSym a b)) =
      (milnorKGroupTwoAddEquivAlgebraicK2 F).symm (Additive.ofMul (milnorSym a b))
    rw [algebraicK2FieldAddEquivMilnor_milnorSym, milnorKGroupTwoAddEquivAlgebraicK2_symm_milnorSym]
  exact DFunLike.congr_fun heq w

/-- Exact correspondence between the additive residue tame boundary `algebraicK2LocalTameHom` and
the multiplicative DVR residue tame homomorphism `dedekindTameK2Hom` on
`PaperLib.Algebra.KTheory.AlgebraicK2 F`. -/
theorem localTame_eq_zero_iff_dedekind (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) (z : PaperLib.Algebra.KTheory.AlgebraicK2 F) :
    algebraicK2LocalTameHom R F v (Additive.ofMul z) = 0 ↔
      dedekindTameK2Hom R F v z = 1 := by
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom, milnorFieldEquiv_eq_symm,
    dedekindTameK2Hom_def]
  let y := DedekindBoundary.heightOneTameHom R F v
    ((milnorKGroupTwoAddEquivAlgebraicK2 F).symm (Additive.ofMul z))
  have hlhs : (quotientUnitsEquivDvrResidueUnits R v).symm y = 0 ↔ y = 0 :=
    map_eq_zero_iff (quotientUnitsEquivDvrResidueUnits R v).symm
      (quotientUnitsEquivDvrResidueUnits R v).symm.injective
  have hrhs : y = 0 ↔ Additive.toMul y = 1 :=
    ⟨fun h0 ↦ by rw [h0, toMul_zero],
     fun h1 ↦ Additive.toMul.injective (h1.trans toMul_zero.symm)⟩
  exact hlhs.trans hrhs

/-- **Unconditional Integral `K₂(R)` Tame Vanishing**: for every Dedekind domain `R` with fraction
field `F`, every height-one prime `v` of `R`, and every `x : Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 R)`,
`algebraicK2LocalTameHom R F v (algebraicK2IntegralMap R F x) = 0`. -/
@[scoped simp]
theorem localTame_integralMap_eq_zero (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)) :
    algebraicK2LocalTameHom R F v (algebraicK2IntegralMap R F x) = 0 := by
  let z : PaperLib.Algebra.KTheory.AlgebraicK2 R := Additive.toMul x
  change algebraicK2LocalTameHom R F v
    (Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap R F) z)) = 0
  exact (localTame_eq_zero_iff_dedekind R F v _).mpr (dedekindTameK2Hom_map_eq_one R F v z)

/-- The composite `(algebraicK2GlobalTameBoundary R F).comp (algebraicK2IntegralMap R F)` vanishes
identically for every Dedekind domain `R` with fraction field `F`. -/
theorem globalTame_comp_integralMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] :
    (algebraicK2GlobalTameBoundary R F).comp (algebraicK2IntegralMap R F) = 0 := by
  refine AddMonoidHom.ext fun x ↦ DirectSum.ext fun v ↦ ?_
  rw [AddMonoidHom.comp_apply, algebraicK2GlobalTameBoundary_apply, localTame_integralMap_eq_zero,
    AddMonoidHom.zero_apply, DirectSum.zero_apply]

/-- Every element in the range of `algebraicK2IntegralMap R F` lies inside
`algebraicK2TameKernel R F`. -/
theorem range_integralMap_le_tameKernel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] :
    (algebraicK2IntegralMap R F).range ≤ algebraicK2TameKernel R F := by
  rintro _ ⟨x, rfl⟩
  exact mem_algebraicK2TameKernel_iff.mpr fun v ↦ localTame_integralMap_eq_zero R F v x

/-- **Unconditional `S`-Integer `K₂(R_S)` Tame Vanishing Away from `S`**: for every Dedekind domain
`R` with fraction field `F`, every `v ∉ S`, and every
`x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F))`,
`algebraicK2LocalTameHom R F v (locIntMap R F S x) = 0`. -/
theorem localTame_locIntMap_eq_zero (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) {v : HeightOneSpectrum R} (hv : v ∉ S)
    (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F))) :
    algebraicK2LocalTameHom R F v (locIntMap R F S x) = 0 := by
  let z : PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F) := Additive.toMul x
  change algebraicK2LocalTameHom R F v
    (Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (S.integer F).subtype z)) = 0
  exact (localTame_eq_zero_iff_dedekind R F v _).mpr
    (dedekindTameK2Hom_map_sInteger_eq_one R F S hv z)

/-- Away-from-`S` tame boundary composition `(algebraicK2STameBoundary R F S).comp
(locIntMap R F S)` vanishes identically. -/
theorem sTame_comp_locIntMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    (algebraicK2STameBoundary R F S).comp (locIntMap R F S) = 0 := by
  refine AddMonoidHom.ext fun x ↦ DirectSum.ext fun v ↦ ?_
  rw [AddMonoidHom.comp_apply, algebraicK2STameBoundary_apply,
    localTame_locIntMap_eq_zero R F S v.2, AddMonoidHom.zero_apply, DirectSum.zero_apply]

/-- The image of `locIntMap R F S` lies inside `algebraicK2STameKernel R F S`. -/
theorem range_locIntMap_le_sTameKernel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    (locIntMap R F S).range ≤ algebraicK2STameKernel R F S := by
  rintro _ ⟨x, rfl⟩
  exact mem_algebraicK2STameKernel_iff.mpr fun v hv ↦ localTame_locIntMap_eq_zero R F S hv x

/-- Canonical integral tame localization homomorphism
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R) →+ algebraicK2TameKernel R F`. -/
@[expose]
def intTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R) →+ algebraicK2TameKernel R F :=
  (algebraicK2IntegralMap R F).codRestrict (algebraicK2TameKernel R F) fun x ↦
    range_integralMap_le_tameKernel R F ⟨x, rfl⟩

/-- Coercion of `intTameHom R F x` to `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` recovers
`algebraicK2IntegralMap R F x`. -/
@[scoped simp]
theorem coe_intTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)) :
    (intTameHom R F x : Additive (AlgebraicK2 F)) = algebraicK2IntegralMap R F x :=
  rfl

/-- Canonical `S`-integral tame localization homomorphism
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F)) →+ algebraicK2STameKernel R F S`. -/
@[expose]
def locTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (S.integer F)) →+ algebraicK2STameKernel R F S :=
  (locIntMap R F S).codRestrict (algebraicK2STameKernel R F S) fun x ↦
    range_locIntMap_le_sTameKernel R F S ⟨x, rfl⟩

/-- Coercion of `locTameHom R F S x` to `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` recovers
`locIntMap R F S x`. -/
@[scoped simp]
theorem coe_locTameHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (x : Additive (AlgebraicK2 (S.integer F))) :
    (locTameHom R F S x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) = locIntMap R F S x :=
  rfl

/-- Commutative square intertwining `intTameHom R F` and `locTameHom R F S` via `intLocHom` and
`algebraicK2TameToSTameLinear`. -/
theorem locTameHom_comp_intLocHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    (locTameHom R F S).comp
        (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map (intLocHom R F S))) =
      (algebraicK2TameToSTameLinear R F S).toAddMonoidHom.comp (intTameHom R F) := by
  refine AddMonoidHom.ext fun x ↦ Subtype.ext ?_
  change locIntMap R F S (MonoidHom.toAdditive (AlgebraicK2.map (intLocHom R F S)) x) =
    algebraicK2IntegralMap R F x
  exact DFunLike.congr_fun (locIntMap_comp_intLocHom R F S) x

/-! ### 2. Quillen Tame Localization Exactness (`IsTameExact`) and Equivalence Criteria -/

/-- **Quillen Tame Localization Exactness Predicate**: asserts that the integral localization map
`algebraicK2IntegralMap R F` is injective and forms an exact sequence with the away-from-`S` tame
residue boundary `algebraicK2STameBoundary R F S`. At `S = ∅`, this is Quillen's exact localization
sequence `0 → K₂(R) → K₂(F) → ⨁_v (R / 𝔭_v)ˣ` when residue `K₂` groups vanish. -/
@[expose]
def IsTameExact (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) : Prop :=
  Function.Injective (algebraicK2IntegralMap R F) ∧
    Function.Exact (algebraicK2IntegralMap R F) (algebraicK2STameBoundary R F S)

/-- Unfolding characterization of `IsTameExact R F S`. -/
@[scoped simp]
theorem isTameExact_iff (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    IsTameExact R F S ↔
      Function.Injective (algebraicK2IntegralMap R F) ∧
        Function.Exact (algebraicK2IntegralMap R F) (algebraicK2STameBoundary R F S) :=
  Iff.rfl

/-- Characterization of `IsTameExact R F S` via injectivity and equality `(algebraicK2IntegralMap R
F).range = algebraicK2STameKernel R F S`. -/
theorem isTameExact_iff_range_eq (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    IsTameExact R F S ↔
      Function.Injective (algebraicK2IntegralMap R F) ∧
        (algebraicK2IntegralMap R F).range = algebraicK2STameKernel R F S := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hex
    ext z
    exact ((hex z).trans Iff.rfl).symm
  · intro hrange z
    change z ∈ algebraicK2STameKernel R F S ↔ z ∈ (algebraicK2IntegralMap R F).range
    rw [hrange]

/-- At `S = ∅`, `IsTameExact R F ∅` holds if and only if `intTameHom R F` is bijective. -/
theorem isTameExact_empty_iff_bijective (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] :
    IsTameExact R F ∅ ↔ Function.Bijective (intTameHom R F) := by
  constructor
  · rintro ⟨hinj, hex⟩
    refine ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), fun z ↦ ?_⟩
    have hzS : algebraicK2STameBoundary R F ∅ z.1 = 0 := by
      change z.1 ∈ algebraicK2STameKernel R F ∅
      rw [algebraicK2STameKernel_empty]
      exact z.2
    obtain ⟨x, hx⟩ := (hex z.1).mp hzS
    exact ⟨x, Subtype.ext hx⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy ↦ hinj (Subtype.ext hxy), fun z ↦ ?_⟩
    constructor
    · intro hz
      have hmem : z ∈ algebraicK2TameKernel R F := by
        rw [← algebraicK2STameKernel_empty]
        exact hz
      obtain ⟨x, hx⟩ := hsurj ⟨z, hmem⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, rfl⟩
      change algebraicK2IntegralMap R F x ∈ algebraicK2STameKernel R F ∅
      rw [algebraicK2STameKernel_empty]
      exact range_integralMap_le_tameKernel R F ⟨x, rfl⟩

/-- Promotion from multiplicative `integralToAlgebraicTameKernel` bijectivity to
`IsTameExact R F ∅`. -/
theorem isTameExact_empty_of_bijective_mul (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (hbij : Function.Bijective (integralToAlgebraicTameKernel R F)) :
    IsTameExact R F ∅ := by
  rw [isTameExact_empty_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hval : AlgebraicK2.map (algebraMap R F) (Additive.toMul x) =
        AlgebraicK2.map (algebraMap R F) (Additive.toMul y) :=
      Additive.ofMul.injective (congrArg Subtype.val hxy)
    exact Additive.toMul.injective (hbij.1 (Subtype.ext (by
      rw [coe_integralToAlgebraicTameKernel, coe_integralToAlgebraicTameKernel]
      exact hval)))
  · have hmem_mul : Additive.toMul z.1 ∈ algebraicTameKernel R F := by
      rw [mem_algebraicTameKernel_iff]
      intro v
      refine (localTame_eq_zero_iff_dedekind R F v (Additive.toMul z.1)).mp ?_
      rw [ofMul_toMul]
      exact mem_algebraicK2TameKernel_iff.mp z.2 v
    obtain ⟨k, hk⟩ := hbij.2 ⟨Additive.toMul z.1, hmem_mul⟩
    refine ⟨Additive.ofMul k, Subtype.ext ?_⟩
    change Additive.ofMul (AlgebraicK2.map (algebraMap R F) k) = z.1
    have hk_val : AlgebraicK2.map (algebraMap R F) k = Additive.toMul z.1 := by
      simpa only [coe_integralToAlgebraicTameKernel] using congrArg Subtype.val hk
    rw [hk_val, ofMul_toMul]

/-- **Canonical Quillen Tame Kernel Isomorphism**: when `IsTameExact R F ∅` holds, `intTameHom R F`
upgrades to an additive equivalence `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R) ≃+
algebraicK2TameKernel R F`.
-/
@[expose]
def quillenTameEquiv {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (hEx : IsTameExact R F ∅) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R) ≃+ algebraicK2TameKernel R F :=
  AddEquiv.ofBijective (intTameHom R F) ((isTameExact_empty_iff_bijective R F).mp hEx)

/-- Forward evaluation of `quillenTameEquiv hEx` agrees with `intTameHom R F`. -/
@[scoped simp]
theorem quillenTameEquiv_apply {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (hEx : IsTameExact R F ∅) (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)) :
    quillenTameEquiv hEx x = intTameHom R F x :=
  rfl

/-- Explicit action of `quillenTameEquiv hEx` on a unit Steinberg symbol `milnorSym u w`. -/
theorem quillenTameEquiv_milnorSym {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (hEx : IsTameExact R F ∅) (u w : Rˣ) :
    (quillenTameEquiv hEx (Additive.ofMul (milnorSym u w)) : Additive (AlgebraicK2 F)) =
      Additive.ofMul
        (milnorSym (Units.map (algebraMap R F).toMonoidHom u)
          (Units.map (algebraMap R F).toMonoidHom w)) := by
  change Additive.ofMul (AlgebraicK2.map (algebraMap R F) (milnorSym u w)) = _
  rw [milnorSym_map]

/-- Under `IsTameExact R F ∅`, the range of `algebraicK2IntegralMap R F` equals
`algebraicK2TameKernel R F`. -/
theorem range_integralMap_of_isTameExact {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (hEx : IsTameExact R F ∅) :
    (algebraicK2IntegralMap R F).range = algebraicK2TameKernel R F := by
  refine le_antisymm (range_integralMap_le_tameKernel R F) fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := (quillenTameEquiv hEx).surjective ⟨z, hz⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- Under `IsTameExact R F ∅`, finiteness, `Nat.card`, and finite generation coincide between
`PaperLib.Algebra.KTheory.AlgebraicK2 R` and `algebraicK2TameKernel R F`. -/
theorem finite_card_fg_of_isTameExact {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (hEx : IsTameExact R F ∅) :
    (Finite (PaperLib.Algebra.KTheory.AlgebraicK2 R) ↔ Finite (algebraicK2TameKernel R F)) ∧
      Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 R) = Nat.card (algebraicK2TameKernel R F) ∧
      (Group.FG (AlgebraicK2 R) ↔ AddGroup.FG (algebraicK2TameKernel R F)) := by
  let e := quillenTameEquiv hEx
  let eqv : AlgebraicK2 R ≃ algebraicK2TameKernel R F := Additive.ofMul.trans e.toEquiv
  refine ⟨eqv.finite_iff, Nat.card_congr eqv, ?_⟩
  rw [GroupFG.iff_add_fg]
  exact ⟨fun hfg ↦ @AddGroup.fg_of_surjective _ _ _ _ hfg e.toAddMonoidHom e.surjective,
    fun hfg ↦ @AddGroup.fg_of_surjective _ _ _ _ hfg e.symm.toAddMonoidHom e.symm.surjective⟩

/-- Enlarging `S` by primes `T` with subsingleton residue unit groups `(R ⧸ v.asIdeal)ˣ` leaves
`algebraicK2STameKernel R F` unchanged. -/
theorem sTameKernel_union_of_subsingleton (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S T : Set (HeightOneSpectrum R))
    (hT : ∀ v ∈ T, Subsingleton (R ⧸ v.asIdeal)ˣ) :
    algebraicK2STameKernel R F (S ∪ T) = algebraicK2STameKernel R F S := by
  refine le_antisymm (fun z hz ↦ mem_algebraicK2STameKernel_iff.mpr fun v hvS ↦ ?_)
    (algebraicK2STameKernel_mono R F Set.subset_union_left)
  by_cases hvT : v ∈ T
  · have hsubU : Subsingleton (R ⧸ v.asIdeal)ˣ := hT v hvT
    have hsubA : Subsingleton (Additive (R ⧸ v.asIdeal)ˣ) :=
      Additive.toMul.subsingleton
    exact @Subsingleton.elim _ hsubA _ _
  · exact mem_algebraicK2STameKernel_iff.mp hz v fun hmem ↦
      hmem.elim hvS hvT

/-- Whenever `IsTameExact R F ∅` holds and every prime `v ∈ S` has subsingleton residue unit group
`(R ⧸ v.asIdeal)ˣ`, `IsTameExact R F S` holds as well. -/
theorem isTameExact_of_subsingleton_units {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (hEx0 : IsTameExact R F ∅) {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∈ S, Subsingleton (R ⧸ v.asIdeal)ˣ) :
    IsTameExact R F S := by
  rw [isTameExact_iff_range_eq]
  refine ⟨hEx0.1, ?_⟩
  have hunion := sTameKernel_union_of_subsingleton R F ∅ S hS
  rw [Set.empty_union, algebraicK2STameKernel_empty] at hunion
  rw [hunion]
  exact range_integralMap_of_isTameExact hEx0

/-! ### 3. Admissible Prime-to-`ℓ` Loci (`IsPrimeLocus`) and `ℤ_ℓ`-Completion Isomorphisms -/

/-- **Admissible Prime-to-`ℓ` Locus Predicate**: a set `S` of finite places of a number field `F`
is admissible for a rational prime `ℓ` if `S` contains all places above `ℓ` (`primesAbovePrimeSet F
ℓ ⊆ S`) and every place `v ∈ S` has residue unit group order coprime to `ℓ`. -/
@[expose]
def IsPrimeLocus (F : Type u) [Field F]
    (ℓ : ℕ) (S : Set (HeightOneSpectrum (𝓞 F))) : Prop :=
  primesAbovePrimeSet F ℓ ⊆ S ∧
    ∀ v ∈ S, Nat.Coprime (Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ)) ℓ

/-- Unfolding characterization of `IsPrimeLocus F ℓ S`. -/
theorem isPrimeLocus_iff (F : Type u) [Field F]
    (ℓ : ℕ) (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsPrimeLocus F ℓ S ↔
      primesAbovePrimeSet F ℓ ⊆ S ∧
        ∀ v ∈ S, Nat.Coprime (Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ)) ℓ :=
  Iff.rfl

/-- Canonical `S_ℓ` admissibility: for every number field `F` and prime `ℓ`,
`primesAbovePrimeSet F ℓ` satisfies `IsPrimeLocus F ℓ (primesAbovePrimeSet F ℓ)`. -/
theorem isPrimeLocus_primesAbove (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    IsPrimeLocus F ℓ (primesAbovePrimeSet F ℓ) := by
  refine ⟨Set.Subset.rfl, fun v hv ↦ ?_⟩
  simpa only [pow_one] using
    coprime_card_residueUnits_primePow_of_mem_primesAbovePrimeSet F hℓ.out hv 1

/-- Closure of `IsPrimeLocus F ℓ` under union with places whose residue unit group has order
coprime to `ℓ`. -/
theorem isPrimeLocus_union {F : Type u} [Field F] {ℓ : ℕ}
    {S T : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S)
    (hT : ∀ v ∈ T, Nat.Coprime (Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ)) ℓ) :
    IsPrimeLocus F ℓ (S ∪ T) :=
  ⟨hS.1.trans Set.subset_union_left, fun v hv ↦ hv.elim (hS.2 v) (hT v)⟩

/-- Every nonzero rational prime `ℓ` invested in an `IsPrimeLocus F ℓ S` defines an `S`-unit in
`S.unit F`. -/
theorem natCast_mem_sUnit_of_isPrimeLocus (F : Type u) [Field F] [NumberField F]
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S) :
    Units.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ0) ∈ S.unit F := by
  intro v hvS
  have hv_not : v ∉ primesAbovePrimeSet F ℓ := fun hvℓ ↦ hvS (hS.1 hvℓ)
  have hcast : (Units.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ0) : F) =
      algebraMap (𝓞 F) F (ℓ : 𝓞 F) := by
    simp
  rw [hcast]
  exact v.valuation_eq_one_iff_notMem.mpr hv_not

/-- Every element of `⨁_{v ∈ S \ ∅} Additive (𝓞 F ⧸ v.asIdeal)ˣ` for an `IsPrimeLocus F ℓ S` is
annihilated by a positive integer coprime to `ℓ`. -/
theorem exists_coprime_ann_of_isPrimeLocus (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) {S : Set (HeightOneSpectrum (𝓞 F))} (hS : IsPrimeLocus F ℓ S)
    (y : ⨁ v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S \ ∅}, Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) :
    ∃ k : ℕ, k.Coprime ℓ ∧ k • y = 0 := by
  classical
  induction y using DirectSum.induction_on with
  | zero => exact ⟨1, Nat.coprime_one_left ℓ, smul_zero 1⟩
  | of v x =>
    have hcop := hS.2 v.1 v.2.1
    have hfinDvr : Finite (Additive (IsLocalRing.ResidueField
        (Localization.AtPrime v.1.asIdeal))ˣ) :=
      MinkowskiReduction.finite_additive_units_residueField F v.1
    have hfinAdd : Finite (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) :=
      (quotientUnitsEquivDvrResidueUnits (𝓞 F) v.1).toEquiv.finite_iff.mpr hfinDvr
    have hfinU : Finite (𝓞 F ⧸ v.1.asIdeal)ˣ :=
      Additive.ofMul.finite_iff.mpr hfinAdd
    let hFintypeU : Fintype (𝓞 F ⧸ v.1.asIdeal)ˣ := Fintype.ofFinite (𝓞 F ⧸ v.1.asIdeal)ˣ
    have hcard_eq : Nat.card (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) =
        @Fintype.card (𝓞 F ⧸ v.1.asIdeal)ˣ hFintypeU := by
      rw [Nat.card_congr Additive.toMul, @Nat.card_eq_fintype_card _ hFintypeU]
    have hx0 : Nat.card (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) • x = 0 := by
      rw [hcard_eq]
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_zero, @pow_card_eq_one _ _ hFintypeU]
    refine ⟨Nat.card (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ), hcop, ?_⟩
    rw [← map_nsmul, hx0, map_zero]
  | add y₁ y₂ hy₁ hy₂ =>
    obtain ⟨k₁, hcop₁, hk₁⟩ := hy₁
    obtain ⟨k₂, hcop₂, hk₂⟩ := hy₂
    refine ⟨k₁ * k₂, hcop₁.mul_left hcop₂, ?_⟩
    rw [smul_add, mul_comm k₁ k₂, mul_nsmul', hk₁, smul_zero, zero_add,
      mul_comm k₂ k₁, mul_nsmul', hk₂, smul_zero]

/-- Canonical `ℓ ^ m`-torsion isomorphism between `algebraicK2TameKernel (𝓞 F) F` and
`algebraicK2STameKernel (𝓞 F) F S` for any `IsPrimeLocus F ℓ S`. -/
@[expose]
def locusTorsionEquiv (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S) (m : ℕ) :
    Submodule.torsionBy ℤ (algebraicK2TameKernel (𝓞 F) F) ((ℓ ^ m : ℕ) : ℤ) ≃ₗ[ℤ]
      Submodule.torsionBy ℤ (algebraicK2STameKernel (𝓞 F) F S) ((ℓ ^ m : ℕ) : ℤ) :=
  torsionEquivOfCoprimeCokernel
    (AddSubgroup.inclusion_injective (algebraicK2TameKernel_le_sTameKernel (𝓞 F) F S))
    (exact_tameToSTame_relTameBoundary (𝓞 F) F S)
    ℓ
    (exists_coprime_ann_of_isPrimeLocus F ℓ hS)
    m

/-- Cardinality invariance of `ℓ ^ m`-torsion along `locusTorsionEquiv F ℓ hS m`. -/
theorem natCard_locusTorsionEquiv (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S) (m : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (algebraicK2TameKernel (𝓞 F) F) ((ℓ ^ m : ℕ) : ℤ)) =
      Nat.card (Submodule.torsionBy ℤ (algebraicK2STameKernel (𝓞 F) F S) ((ℓ ^ m : ℕ) : ℤ)) ∧
    Function.Bijective (locusTorsionEquiv F ℓ hS m) :=
  ⟨Nat.card_congr (locusTorsionEquiv F ℓ hS m).toEquiv, (locusTorsionEquiv F ℓ hS m).bijective⟩

/-- Canonical `ℤ_[ℓ]`-linear completion isomorphism between `ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F)
F` and `ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S` for any `IsPrimeLocus F ℓ S`. -/
@[expose]
def locusPadicEquiv (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S) :
    (ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F) ≃ₗ[ℤ_[ℓ]]
      (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S) :=
  padicTensorEquivOfCoprimeCokernel
    (AddSubgroup.inclusion_injective (algebraicK2TameKernel_le_sTameKernel (𝓞 F) F S))
    (exact_tameToSTame_relTameBoundary (𝓞 F) F S)
    ℓ
    (exists_coprime_ann_of_isPrimeLocus F ℓ hS)

/-- Evaluation of `locusPadicEquiv F ℓ hS` on pure tensors `α ⊗ₜ[ℤ] z`. -/
@[scoped simp]
theorem locusPadicEquiv_tmul (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S) (α : ℤ_[ℓ]) (z : algebraicK2TameKernel (𝓞 F) F) :
    locusPadicEquiv F ℓ hS (α ⊗ₜ[ℤ] z) =
      α ⊗ₜ[ℤ] algebraicK2TameToSTameLinear (𝓞 F) F S z :=
  rfl

/-- Bijectivity and cardinality preservation of `locusPadicEquiv F ℓ hS`. -/
theorem bijective_and_card_locusPadicEquiv (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : IsPrimeLocus F ℓ S) :
    Function.Bijective (locusPadicEquiv F ℓ hS) ∧
      Nat.card (ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F) =
        Nat.card (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S) :=
  ⟨(locusPadicEquiv F ℓ hS).bijective, Nat.card_congr (locusPadicEquiv F ℓ hS).toEquiv⟩

/-- **Quillen `ℤ_[ℓ]`-Completion Localization Isomorphism**: when `IsTameExact (𝓞 F) F ∅` and
`IsPrimeLocus F ℓ S` hold, `ℤ_[ℓ] ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` is
canonically
`ℤ_[ℓ]`-linearly isomorphic to `ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S`. -/
@[expose]
def quillenPadicEquiv (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hEx : IsTameExact (𝓞 F) F ∅) (hS : IsPrimeLocus F ℓ S) :
    (ℤ_[ℓ] ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) ≃ₗ[ℤ_[ℓ]]
      (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℤ_[ℓ] ℤ_[ℓ])
    (quillenTameEquiv hEx).toIntLinearEquiv).trans (locusPadicEquiv F ℓ hS)

/-- Evaluation of `quillenPadicEquiv F ℓ hEx hS` on pure tensors `α ⊗ₜ[ℤ] x`. -/
@[scoped simp]
theorem quillenPadicEquiv_tmul (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hEx : IsTameExact (𝓞 F) F ∅) (hS : IsPrimeLocus F ℓ S)
    (α : ℤ_[ℓ]) (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) :
    quillenPadicEquiv F ℓ hEx hS (α ⊗ₜ[ℤ] x) =
      α ⊗ₜ[ℤ] algebraicK2TameToSTameLinear (𝓞 F) F S (intTameHom (𝓞 F) F x) :=
  rfl

/-- Finiteness and cardinality transfer along `quillenPadicEquiv F ℓ hEx hS`. -/
theorem card_and_finite_quillenPadicEquiv (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hEx : IsTameExact (𝓞 F) F ∅) (hS : IsPrimeLocus F ℓ S) :
    (Finite (ℤ_[ℓ] ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) ↔
      Finite (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S)) ∧
    Nat.card (ℤ_[ℓ] ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) =
      Nat.card (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F S) ∧
    Function.Bijective (quillenPadicEquiv F ℓ hEx hS) := by
  let e := quillenPadicEquiv F ℓ hEx hS
  exact ⟨e.toEquiv.finite_iff, Nat.card_congr e.toEquiv, e.bijective⟩

/-! ### 4. Unconditional Arithmetic Realizations and Sharpness Counterexamples -/

/-- Explicit Steinberg generator `{-1, -1}` in `Additive (AlgebraicK2 (𝓞 ℚ))`. -/
@[expose]
def ratIntGen : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ)) :=
  Additive.ofMul (milnorSym (-1 : (𝓞 ℚ)ˣ) (-1 : (𝓞 ℚ)ˣ))

/-- Dyadic finite-place locus `S_2 = primesAbovePrimeSet ℚ 2` on `𝓞 ℚ`. -/
@[expose]
def ratTwoSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  primesAbovePrimeSet ℚ 2

/-- Ternary finite-place locus `S_3 = primesAbovePrimeSet ℚ 3` on `𝓞 ℚ`. -/
@[expose]
def ratThreeSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  primesAbovePrimeSet ℚ 3

private theorem intTameHom_ratIntGen_val :
    (intTameHom (𝓞 ℚ) ℚ ratIntGen : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) =
      Additive.ofMul (milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) := by
  have hu : Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom (-1 : (𝓞 ℚ)ˣ) = (-1 : ℚˣ) := by
    ext
    simp
  change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap (𝓞 ℚ) ℚ)
    (milnorSym (-1 : (𝓞 ℚ)ˣ) (-1 : (𝓞 ℚ)ˣ))) = _
  rw [milnorSym_map, hu]

/-- Exact order-`2` properties of `ratIntGen` and nonvanishing of `intTameHom (𝓞 ℚ) ℚ ratIntGen`. -/
theorem ratIntGen_ne_zero_and_two_smul :
    ratIntGen ≠ 0 ∧
      2 • ratIntGen = 0 ∧
      intTameHom (𝓞 ℚ) ℚ ratIntGen ≠ 0 := by
  have himg_ne : intTameHom (𝓞 ℚ) ℚ ratIntGen ≠ 0 := by
    intro h0
    have hval0 : (intTameHom (𝓞 ℚ) ℚ ratIntGen : Additive (AlgebraicK2 ℚ)) = 0 :=
      congrArg Subtype.val h0
    rw [intTameHom_ratIntGen_val] at hval0
    exact milnorSym_neg_one_rat_ne_one (ofMul_eq_zero.mp hval0)
  have hgen_ne : ratIntGen ≠ 0 := fun h0 ↦ himg_ne (by rw [h0, map_zero])
  have htwo : 2 • ratIntGen = 0 := by
    rw [two_nsmul]
    dsimp only [ratIntGen]
    rw [← ofMul_mul, ← milnorSym_mul_left, neg_one_mul, neg_neg, milnorSym_one_left, ofMul_one]
  exact ⟨hgen_ne, htwo, himg_ne⟩

/-- **Unconditional Quillen Tame Exactness over `(ℤ, ℚ)`**: `IsTameExact ℤ ℚ ∅` holds. -/
theorem isTameExact_int_rat_empty : IsTameExact ℤ ℚ ∅ :=
  isTameExact_empty_of_bijective_mul ℤ ℚ integralToAlgebraicTameKernel_int_rat_bijective

/-- **Unconditional Quillen Tame Exactness over `(𝓞 ℚ, ℚ)`**: `IsTameExact (𝓞 ℚ) ℚ ∅` holds. -/
theorem isTameExact_ratInt_empty : IsTameExact (𝓞 ℚ) ℚ ∅ := by
  rw [isTameExact_empty_iff_bijective]
  have hfinA : Finite (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ))) :=
    Additive.toMul.finite_iff.mpr finite_algebraicK2_ringOfIntegers_rat
  have hcardA : Nat.card (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ))) = 2 :=
    (Nat.card_congr Additive.toMul).trans card_algebraicK2_ringOfIntegers_rat
  have hcardB : Nat.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 :=
    (oddPrime_subsingleton_rat_tameKernel_completions 3 (by decide) 1).1
  have hfinB : Finite (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcardB]
      decide)
  let ftA : Fintype (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ))) := Fintype.ofFinite _
  let ftB : Fintype (algebraicK2TameKernel (𝓞 ℚ) ℚ) := Fintype.ofFinite _
  have hinj : Function.Injective (intTameHom (𝓞 ℚ) ℚ) := by
    rw [← AddMonoidHom.ker_eq_bot_iff]
    by_contra hne_bot
    have hgt : 1 < Nat.card (intTameHom (𝓞 ℚ) ℚ).ker :=
      (Nat.one_lt_iff_ne_zero_and_ne_one).mpr
        ⟨Nat.card_pos.ne', fun hc1 ↦ hne_bot (AddSubgroup.card_eq_one.mp hc1)⟩
    have hdvd : Nat.card (intTameHom (𝓞 ℚ) ℚ).ker ∣ 2 :=
      hcardA ▸ AddSubgroup.card_addSubgroup_dvd_card _
    have hle : Nat.card (intTameHom (𝓞 ℚ) ℚ).ker ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have heq2 : Nat.card (intTameHom (𝓞 ℚ) ℚ).ker =
        Nat.card (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ))) := by omega
    have htop : (intTameHom (𝓞 ℚ) ℚ).ker = ⊤ := AddSubgroup.eq_top_of_card_eq _ heq2
    exact ratIntGen_ne_zero_and_two_smul.2.2 (AddMonoidHom.mem_ker.mp (htop ▸ trivial))
  refine (@Fintype.bijective_iff_injective_and_card _ _ ftA ftB _).mpr ⟨hinj, ?_⟩
  rw [← @Nat.card_eq_fintype_card _ ftA, ← @Nat.card_eq_fintype_card _ ftB, hcardA, hcardB]

private theorem subsingleton_units_of_mem_ratTwoSet {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ ratTwoSet) :
    Subsingleton (𝓞 ℚ ⧸ v.asIdeal)ˣ := by
  have hv2 : ((2 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := hv
  have h2zero : (Ideal.Quotient.mk v.asIdeal ((2 : ℕ) : 𝓞 ℚ)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hv2
  have hsurj : ∀ q : 𝓞 ℚ ⧸ v.asIdeal, q = 0 ∨ q = 1 := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    let n : ℤ := Rat.ringOfIntegersEquiv r
    have hr : r = (n : 𝓞 ℚ) := by
      apply Rat.ringOfIntegersEquiv.injective
      change n = Rat.ringOfIntegersEquiv (n : 𝓞 ℚ)
      rw [map_intCast, Int.cast_id]
    have hmod01 : ∃ k : ℤ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    obtain ⟨k, hk0 | hk1⟩ := hmod01
    · left
      rw [hr, hk0, Int.cast_mul, map_mul]
      have hcast2 : ((2 : ℤ) : 𝓞 ℚ) = ((2 : ℕ) : 𝓞 ℚ) := rfl
      rw [hcast2, h2zero, zero_mul]
    · right
      rw [hr, hk1, Int.cast_add, Int.cast_mul, Int.cast_one, map_add, map_mul, map_one]
      have hcast2 : ((2 : ℤ) : 𝓞 ℚ) = ((2 : ℕ) : 𝓞 ℚ) := rfl
      rw [hcast2, h2zero, zero_mul, zero_add]
  refine ⟨fun u₁ u₂ ↦ Units.ext ?_⟩
  have hmax : v.asIdeal.IsMaximal := v.isMaximal
  let fInst : Field (𝓞 ℚ ⧸ v.asIdeal) := @Ideal.Quotient.field _ _ v.asIdeal hmax
  have hu1 : (u₁ : 𝓞 ℚ ⧸ v.asIdeal) = 1 :=
    (hsurj u₁).resolve_left
      (@Units.ne_zero (𝓞 ℚ ⧸ v.asIdeal) fInst.toDivisionRing.toMonoidWithZero fInst.toNontrivial u₁)
  have hu2 : (u₂ : 𝓞 ℚ ⧸ v.asIdeal) = 1 :=
    (hsurj u₂).resolve_left
      (@Units.ne_zero (𝓞 ℚ ⧸ v.asIdeal) fInst.toDivisionRing.toMonoidWithZero fInst.toNontrivial u₂)
  exact hu1.trans hu2.symm

/-- **Dyadic Boundary Phenomenon over `ℚ`**: `IsTameExact (𝓞 ℚ) ℚ ratTwoSet` holds despite
`ratTwoSet` being nonempty, because `(𝓞 ℚ ⧸ 𝔭_2)ˣ ≅ (ℤ/2ℤ)ˣ` is trivial (`Nat.card = 1`). -/
theorem isTameExact_ratInt_two : IsTameExact (𝓞 ℚ) ℚ ratTwoSet :=
  isTameExact_of_subsingleton_units isTameExact_ratInt_empty fun _ hv ↦
    subsingleton_units_of_mem_ratTwoSet hv

/-- **Sharpness Counterexample at `(3) ⊂ ℤ`**: `IsTameExact ℤ ℚ {intHeightOneThree}` fails because
`{2, 3}` has trivial tame boundary outside `(3)` yet nontrivial tame residue at `(3)`. -/
theorem not_isTameExact_int_three :
    ¬ IsTameExact ℤ ℚ {DedekindBoundary.intHeightOneThree} := by
  intro hex
  have hrange := (isTameExact_iff_range_eq ℤ ℚ
    {DedekindBoundary.intHeightOneThree}).mp hex |>.2
  have hmemS : (ratTwoThreeSTameProducer : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ)) ∈
      (algebraicK2IntegralMap ℤ ℚ).range := by
    rw [hrange]
    exact ratTwoThreeSTameProducer.2
  exact ratRealSteinbergGenerator_ne_zero_and_twoThree_notMem.2.2
    (range_integralMap_le_tameKernel ℤ ℚ hmemS)

/-- **Sharpness Counterexample at `ratThreeSet` over `𝓞 ℚ`**: `IsTameExact (𝓞 ℚ) ℚ ratThreeSet`
fails because `(𝓞 ℚ ⧸ 𝔭_3)ˣ` has order `2 > 1`. -/
theorem not_isTameExact_ratInt_three : ¬ IsTameExact (𝓞 ℚ) ℚ ratThreeSet := by
  intro hex
  have hrange := (isTameExact_iff_range_eq (𝓞 ℚ) ℚ ratThreeSet).mp hex |>.2
  have hu2 : Units.mk0 (2 : ℚ) (by norm_num) ∈ (ratThreeSet ∪ ratTwoSet).unit ℚ :=
    fun v hvU ↦ natCast_mem_sUnit_of_isPrimeLocus ℚ (by decide : 2 ≠ 0)
      (isPrimeLocus_primesAbove ℚ 2) v (fun hv2 ↦ hvU (Or.inr hv2))
  have hu3 : Units.mk0 (3 : ℚ) (by norm_num) ∈ (ratThreeSet ∪ ratTwoSet).unit ℚ :=
    fun v hvU ↦ natCast_mem_sUnit_of_isPrimeLocus ℚ (by decide : 3 ≠ 0)
      (isPrimeLocus_primesAbove ℚ 3) v (fun hv3 ↦ hvU (Or.inl hv3))
  let z23 : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ) :=
    Additive.ofMul (milnorSym (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num)))
  have hz_mem32 : z23 ∈ algebraicK2STameKernel (𝓞 ℚ) ℚ (ratThreeSet ∪ ratTwoSet) :=
    sUnit_milnorSym_mem_algebraicK2STameKernel (𝓞 ℚ) ℚ (ratThreeSet ∪ ratTwoSet)
      ⟨Units.mk0 (2 : ℚ) (by norm_num), hu2⟩ ⟨Units.mk0 (3 : ℚ) (by norm_num), hu3⟩
  have hunion : algebraicK2STameKernel (𝓞 ℚ) ℚ (ratThreeSet ∪ ratTwoSet) =
      algebraicK2STameKernel (𝓞 ℚ) ℚ ratThreeSet :=
    sTameKernel_union_of_subsingleton (𝓞 ℚ) ℚ ratThreeSet ratTwoSet fun _ hv ↦
      subsingleton_units_of_mem_ratTwoSet hv
  have hz_mem0 : z23 ∈ algebraicK2TameKernel (𝓞 ℚ) ℚ := by
    refine range_integralMap_le_tameKernel (𝓞 ℚ) ℚ ?_
    rw [hrange, ← hunion]
    exact hz_mem32
  have hKeq : algebraicK2TameKernel (𝓞 ℚ) ℚ = algebraicK2TameKernel ℤ ℚ := by
    let g0 : Additive (AlgebraicK2 ℚ) := Additive.ofMul (milnorSym (-1 : ℚˣ) (-1 : ℚˣ))
    have hg_ratInt : g0 ∈ algebraicK2TameKernel (𝓞 ℚ) ℚ := by
      dsimp only [g0]
      rw [← intTameHom_ratIntGen_val]
      exact (intTameHom (𝓞 ℚ) ℚ ratIntGen).2
    have hg_int : g0 ∈ algebraicK2TameKernel ℤ ℚ := by
      have hval : (ratRealSteinbergGenerator : Additive (AlgebraicK2 ℚ)) = g0 := by
        have hu : Units.map (algebraMap ℤ ℚ).toMonoidHom (-1 : ℤˣ) = (-1 : ℚˣ) := by
          ext
          simp
        change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap ℤ ℚ)
          (milnorSym (-1 : ℤˣ) (-1 : ℤˣ))) = g0
        rw [milnorSym_map, hu]
      exact hval ▸ ratRealSteinbergGenerator.2
    have hle1 : AddSubgroup.zmultiples g0 ≤ algebraicK2TameKernel (𝓞 ℚ) ℚ :=
      AddSubgroup.zmultiples_le.mpr hg_ratInt
    have hle2 : AddSubgroup.zmultiples g0 ≤ algebraicK2TameKernel ℤ ℚ :=
      AddSubgroup.zmultiples_le.mpr hg_int
    have hg_ne : g0 ≠ 0 := fun h0 ↦ milnorSym_neg_one_rat_ne_one (ofMul_eq_zero.mp h0)
    have hcard_ge : 2 ≤ Nat.card (AddSubgroup.zmultiples g0) := by
      have hnt : Nontrivial (AddSubgroup.zmultiples g0) :=
        ⟨⟨⟨g0, AddSubgroup.mem_zmultiples g0⟩, 0, fun h ↦ hg_ne (congrArg Subtype.val h)⟩⟩
      have hfinZ : Finite (AddSubgroup.zmultiples g0) := by
        have hfin0 : Finite (algebraicK2TameKernel ℤ ℚ) :=
          Nat.finite_of_card_ne_zero (by
            rw [natCard_algebraicK2TameKernel_rat_gaussian_eisenstein.1]
            decide)
        exact @Finite.of_injective _ _ hfin0 (AddSubgroup.inclusion hle2)
          (AddSubgroup.inclusion_injective hle2)
      exact @Finite.one_lt_card _ hfinZ hnt
    have hc1 : Nat.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) ≤ Nat.card (AddSubgroup.zmultiples g0) := by
      rw [(oddPrime_subsingleton_rat_tameKernel_completions 3 (by decide) 1).1]
      exact hcard_ge
    have hc2 : Nat.card (algebraicK2TameKernel ℤ ℚ) ≤ Nat.card (AddSubgroup.zmultiples g0) := by
      rw [natCard_algebraicK2TameKernel_rat_gaussian_eisenstein.1]
      exact hcard_ge
    have hfinK1 : Finite (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
      Nat.finite_of_card_ne_zero (by
        rw [(oddPrime_subsingleton_rat_tameKernel_completions 3 (by decide) 1).1]
        decide)
    have hfinK2 : Finite (algebraicK2TameKernel ℤ ℚ) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_algebraicK2TameKernel_rat_gaussian_eisenstein.1]
        decide)
    exact (AddSubgroup.eq_of_le_of_card_ge hle1 hc1).symm.trans
      (AddSubgroup.eq_of_le_of_card_ge hle2 hc2)
  have hz_eq_prod : z23 = (ratTwoThreeSTameProducer : Additive (AlgebraicK2 ℚ)) := by
    apply (algebraicK2FieldAddEquivMilnor ℚ).injective
    rw [algebraicK2FieldAddEquivMilnor_milnorSym]
    exact ((algebraicK2FieldAddEquivMilnor ℚ).apply_symm_apply _).symm
  rw [hKeq, hz_eq_prod] at hz_mem0
  exact ratRealSteinbergGenerator_ne_zero_and_twoThree_notMem.2.2 hz_mem0

/-- Positive `0`-binder witness: `ratThreeSet` satisfies `IsPrimeLocus ℚ 3 ratThreeSet`. -/
theorem isPrimeLocus_ratThreeSet : IsPrimeLocus ℚ 3 ratThreeSet :=
  isPrimeLocus_primesAbove ℚ 3

/-- Positive `0`-binder witness beyond `S_3`: `ratThreeSet ∪ ratTwoSet` also satisfies
`IsPrimeLocus ℚ 3` since `|(𝓞 ℚ ⧸ 𝔭_2)ˣ| = 1` is coprime to `3`. -/
theorem isPrimeLocus_ratThreeTwo : IsPrimeLocus ℚ 3 (ratThreeSet ∪ ratTwoSet) := by
  refine isPrimeLocus_union isPrimeLocus_ratThreeSet fun v hv ↦ ?_
  have hsubU : Subsingleton (𝓞 ℚ ⧸ v.asIdeal)ˣ := subsingleton_units_of_mem_ratTwoSet hv
  have hsubA : Subsingleton (Additive (𝓞 ℚ ⧸ v.asIdeal)ˣ) := Additive.toMul.subsingleton
  have hc1 : Nat.card (Additive (𝓞 ℚ ⧸ v.asIdeal)ˣ) = 1 :=
    @Nat.card_unique (Additive (𝓞 ℚ ⧸ v.asIdeal)ˣ) ⟨0⟩ hsubA
  rw [hc1]
  exact Nat.coprime_one_left 3

/-- Negative `0`-binder witness: `∅` fails `IsPrimeLocus ℚ 3 ∅` because `ratThreeSet` is nonempty.
-/
theorem not_isPrimeLocus_rat_empty : ¬ IsPrimeLocus ℚ 3 ∅ := by
  rintro ⟨hsub, -⟩
  let I3 : Ideal ℤ := Ideal.span ({(3 : ℤ)} : Set ℤ)
  have hp3 : Prime (3 : ℤ) :=
    (Int.prime_iff_natAbs_prime (k := (3 : ℤ))).mpr (by decide : Nat.Prime (3 : ℤ).natAbs)
  have hmaxZ : I3.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp3.irreducible
  let J : Ideal (𝓞 ℚ) := Ideal.comap Rat.ringOfIntegersEquiv.toRingHom I3
  have hJ_max : J.IsMaximal := by
    refine ⟨⟨fun htop ↦ hmaxZ.ne_top (I3.eq_top_iff_one.mpr ?_), fun K hJK ↦ ?_⟩⟩
    · have h1J : (1 : 𝓞 ℚ) ∈ J := htop ▸ Submodule.mem_top
      change Rat.ringOfIntegersEquiv 1 ∈ I3 at h1J
      rwa [map_one] at h1J
    · let KZ : Ideal ℤ := Ideal.comap Rat.ringOfIntegersEquiv.symm.toRingHom K
      have hlt : I3 < KZ := by
        refine lt_of_le_not_ge (fun n hn ↦ ?_) fun hKZ_le ↦ not_le_of_gt hJK fun x hxK ↦ ?_
        · have hmemJ : Rat.ringOfIntegersEquiv.symm n ∈ J := by
            change Rat.ringOfIntegersEquiv (Rat.ringOfIntegersEquiv.symm n) ∈ I3
            rwa [Rat.ringOfIntegersEquiv.apply_symm_apply]
          exact le_of_lt hJK hmemJ
        · change Rat.ringOfIntegersEquiv x ∈ I3
          refine hKZ_le ?_
          change Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x) ∈ K
          rwa [Rat.ringOfIntegersEquiv.symm_apply_apply]
      have hKZ_top : KZ = ⊤ := hmaxZ.out.2 KZ hlt
      refine K.eq_top_iff_one.mpr ?_
      have h1 : (1 : ℤ) ∈ KZ := hKZ_top ▸ Submodule.mem_top
      change Rat.ringOfIntegersEquiv.symm 1 ∈ K at h1
      rwa [map_one] at h1
  have hJ_ne_bot : J ≠ ⊥ := fun hbot ↦ by
    have hmem3 : ((3 : ℕ) : 𝓞 ℚ) ∈ J := by
      change Rat.ringOfIntegersEquiv ((3 : ℕ) : 𝓞 ℚ) ∈ I3
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self (3 : ℤ)
    rw [hbot, Ideal.mem_bot] at hmem3
    exact Nat.cast_ne_zero.mpr (by decide : 3 ≠ 0) hmem3
  let v3 : HeightOneSpectrum (𝓞 ℚ) := ⟨J, hJ_max.isPrime, hJ_ne_bot⟩
  have hv3 : v3 ∈ primesAbovePrimeSet ℚ 3 := by
    change Rat.ringOfIntegersEquiv ((3 : ℕ) : 𝓞 ℚ) ∈ I3
    rw [map_natCast]
    exact Ideal.mem_span_singleton_self (3 : ℤ)
  exact hsub hv3

/-- **Odd-Prime vs Dyadic `ℤ_[ℓ]`-Completion Dichotomy on `ratIntGen`**: under `quillenPadicEquiv`,
`(1 : ℤ_[3]) ⊗ₜ[ℤ] ratIntGen = 0` whereas `(1 : ℤ_[2]) ⊗ₜ[ℤ] ratIntGen ≠ 0`. -/
theorem ratIntGen_padic_dichotomy :
    quillenPadicEquiv ℚ 3 isTameExact_ratInt_empty isPrimeLocus_ratThreeSet
        ((1 : ℤ_[3]) ⊗ₜ[ℤ] ratIntGen) = 0 ∧
      quillenPadicEquiv ℚ 2 isTameExact_ratInt_empty (isPrimeLocus_primesAbove ℚ 2)
        ((1 : ℤ_[2]) ⊗ₜ[ℤ] ratIntGen) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hsub3 := (oddPrime_subsingleton_rat_tameKernel_completions 3 (by decide) 1).2.2.2.2
    exact @Subsingleton.elim _ hsub3 _ _
  · intro h0
    have hinj := (quillenPadicEquiv ℚ 2 isTameExact_ratInt_empty
      (isPrimeLocus_primesAbove ℚ 2)).injective
    have ht0 : ((1 : ℤ_[2]) ⊗ₜ[ℤ] ratIntGen) = 0 :=
      hinj (h0.trans (map_zero _).symm)
    let fwd0 : (ℤ_[2] ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ))) ≃ₗ[ℤ_[2]]
        (ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℤ_[2] ℤ_[2])
        (quillenTameEquiv isTameExact_ratInt_empty).toIntLinearEquiv
    have hprod_eq : fwd0 ((1 : ℤ_[2]) ⊗ₜ[ℤ] ratIntGen) = ratDyadicPadicTensorProducer := by
      change (1 : ℤ_[2]) ⊗ₜ[ℤ] intTameHom (𝓞 ℚ) ℚ ratIntGen =
        (1 : ℤ_[2]) ⊗ₜ[ℤ] ratRingOfIntegersSteinbergGenerator
      rfl
    have hprod0 : ratDyadicPadicTensorProducer = 0 :=
      hprod_eq.symm.trans ((congrArg fwd0 ht0).trans (map_zero fwd0))
    exact dyadic_nontrivial_and_card_padicTensor_rat_tameKernel.2.1 hprod0

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness
end
