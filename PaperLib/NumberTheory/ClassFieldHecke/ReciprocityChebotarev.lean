module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius

import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.CyclotomicRamification
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent

/-!
# Global Artin Reciprocity Equivalences and Finite-Union Chebotarev Density

This module packages the (under standard Lean axioms) global Artin reciprocity law and Chebotarev
density theorem of
`TauCeti` into multiplicative Layer 3 APIs, finite conjugacy-class union density bridges, concrete
base-case witnesses, and hypothesis-sharpness counterexamples.

1. **Multiplicative global Artin reciprocity** (`ideleClassNormQuotientEquivAbelianization`,
   `ideleClassNormQuotientEquivGal`): canonically identifies the idele-class norm quotient
   `C_K ⧸ N_{L/K}(C_L)` multiplicatively with `Abelianization Gal(L/K)` for every finite Galois
   extension `L/K` of number fields, and with `Gal(L/K)` itself when `L/K` is abelian, sending
   unramified prime idele classes to arithmetic Frobenius elements.
2. **Finite conjugacy-class union Chebotarev density**
   (`hasDirichletDensity_biUnion_frobeniusPrimeSet`,
   `hasNaturalDensity_biUnion_frobeniusPrimeSet`, `infinite_biUnion_frobeniusPrimeSet`): proves
   that any finite union `⋃ C ∈ S, frobeniusPrimeSet K L C` of Frobenius fibres has Dirichlet and
   natural density `(∑ C ∈ S, #C) / #Gal(L/K)` and is infinite whenever `S.Nonempty`.
3. **Base-case (under standard Lean axioms) witnesses**: establishes trivial-extension base cases
   (`K/K`) for both
   global Artin reciprocity and Chebotarev density, the concrete cyclotomic norm index
   `[C_ℚ : N_{ℚ(ζ₄)/ℚ}(C_{ℚ(ζ₄)})] = 2`, and Dirichlet equidistribution modulo `4` (`p ≡ 1` and
   `p ≡ 3 (mod 4)` each have natural and Dirichlet density `1/2` and are disjoint and infinite).
4. **Sharpness counterexamples (under standard Lean axioms)**: demonstrates that the trivial modulus
   `(1)` is not
   admissible for `ℚ(ζ₄)/ℚ`, that abelianization is necessary in Artin reciprocity (via the `S₃`
   splitting field of `X³ - 2` over `ℚ`, where `[C_ℚ : N(C_M)] = 2 < 6 = [M : ℚ]`), that the
   ramified prime `(2)` in `ℚ(ζ₄)/ℚ` belongs to no Frobenius fibre, and that finiteness of the
   extension is necessary in Chebotarev's theorem (`AlgebraicClosure ℚ / ℚ` has infinite degree and
   infinite Galois group with `Nat.card = 0`).

## Main declarations

* `TauCeti.ClassFieldTheory.ideleClassNormQuotientEquivAbelianization`: multiplicative global Artin
  reciprocity isomorphism `C_K ⧸ N_{L/K}(C_L) ≃* Abelianization Gal(L/K)` for finite Galois `L/K`.
* `TauCeti.ClassFieldTheory.ideleClassNormQuotientEquivGal`: multiplicative global Artin
  reciprocity isomorphism `C_K ⧸ N_{L/K}(C_L) ≃* Gal(L/K)` for finite abelian `L/K`.
* `TauCeti.ClassFieldTheory.card_ideleClassNormQuotient_eq_card_abelianization`: norm-index
  formula `#(C_K ⧸ N_{L/K}(C_L)) = #(Abelianization Gal(L/K))`.
* `TauCeti.ClassFieldTheory.exists_galois_card_ideleClassNormQuotient_lt_finrank`: `S₃` splitting
  field of `X³ - 2` over `ℚ`, showing `[C_ℚ : N(C_M)] = 2 < 6 = [M : ℚ]`.
* `NumberField.Chebotarev.hasDirichletDensity_biUnion_frobeniusPrimeSet`,
  `NumberField.Chebotarev.hasNaturalDensity_biUnion_frobeniusPrimeSet`,
  `NumberField.Chebotarev.infinite_biUnion_frobeniusPrimeSet`: Chebotarev density and infinitude
  for finite unions of conjugacy classes.
* `NumberField.Chebotarev.hasNaturalDensity_primesCongruent_four_one_and_three`: Dirichlet density
  and natural density `1/2` for rational primes congruent to `1` and `3` modulo `4`.
* `NumberField.Chebotarev.exists_ramified_notMem_frobeniusPrimeSet_cyclotomicFour`,
  `NumberField.Chebotarev.infinite_gal_algebraicClosure_rat`: sharpness witnesses for ramification
  and finiteness in Chebotarev's theorem.
-/

public noncomputable section

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields

/-! ### Multiplicative global Artin reciprocity equivalences -/

namespace TauCeti.ClassFieldTheory

section GlobalArtinEquivalences

variable (K : Type) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L]
  [Algebra K L]

/-- **Multiplicative global Artin reciprocity isomorphism for a finite Galois extension `L/K`**:
identifies the idele-class norm quotient `C_K ⧸ N_{L/K}(C_L)` multiplicatively with the
abelianization `Abelianization Gal(L/K)`. It is obtained by reading `globalArtinEquiv`
multiplicatively and is independent of the choice of embedding `L →ₐ[K] SeparableClosure K`. -/
def ideleClassNormQuotientEquivAbelianization [IsGalois K L] :
    IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ≃*
      Group.Abelianization Gal(L/K) :=
  MulEquiv.toAdditive.symm (globalArtinEquiv K L IsSepClosed.lift)

/-- Definitional expansion of `ideleClassNormQuotientEquivAbelianization K L`. -/
theorem ideleClassNormQuotientEquivAbelianization_def [IsGalois K L] :
    ideleClassNormQuotientEquivAbelianization K L =
      MulEquiv.toAdditive.symm (globalArtinEquiv K L IsSepClosed.lift) :=
  (rfl)

/-- Evaluation of `ideleClassNormQuotientEquivAbelianization K L` at a coset `[c]` matches
`globalArtinMap K L IsSepClosed.lift (.ofMul c)`. -/
@[simp]
theorem ideleClassNormQuotientEquivAbelianization_mk [IsGalois K L]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormQuotientEquivAbelianization K L (c : IdeleClassGroup (𝓞 K) K ⧸
      (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) =
      (globalArtinMap K L IsSepClosed.lift (.ofMul c)).toMul := by
  rw [ideleClassNormQuotientEquivAbelianization_def, globalArtinMap_apply]
  rfl

/-- Evaluation of `ideleClassNormQuotientEquivAbelianization K L` on any coset agrees with
`globalArtinMap K L ι` for an arbitrary embedding `ι : L →ₐ[K] SeparableClosure K`. -/
theorem ideleClassNormQuotientEquivAbelianization_mk_eq_globalArtinMap [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormQuotientEquivAbelianization K L (c : IdeleClassGroup (𝓞 K) K ⧸
      (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) =
      (globalArtinMap K L ι (.ofMul c)).toMul := by
  rw [ideleClassNormQuotientEquivAbelianization_mk,
    globalArtinMap_eq_of_iota K L IsSepClosed.lift ι]

/-- **Norm-index formula for finite Galois extensions**: the cardinality of the idele-class norm
quotient `C_K ⧸ N_{L/K}(C_L)` equals the cardinality of `Abelianization Gal(L/K)`. -/
theorem card_ideleClassNormQuotient_eq_card_abelianization [IsGalois K L] :
    Nat.card (IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) =
      Nat.card (Group.Abelianization Gal(L/K)) :=
  Nat.card_congr (ideleClassNormQuotientEquivAbelianization K L).toEquiv

open scoped IsMulCommutative in
/-- **Multiplicative global Artin reciprocity isomorphism for a finite abelian extension `L/K`**:
identifies the idele-class norm quotient `C_K ⧸ N_{L/K}(C_L)` multiplicatively with `Gal(L/K)`. -/
def ideleClassNormQuotientEquivGal [IsAbelianGalois K L] :
    IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ≃* Gal(L/K) :=
  (ideleClassNormQuotientEquivAbelianization K L).trans Group.Abelianization.equivOfComm.symm

open scoped IsMulCommutative in
/-- Definitional expansion of `ideleClassNormQuotientEquivGal K L`. -/
theorem ideleClassNormQuotientEquivGal_def [IsAbelianGalois K L] :
    ideleClassNormQuotientEquivGal K L =
      (ideleClassNormQuotientEquivAbelianization K L).trans Group.Abelianization.equivOfComm.symm :=
  (rfl)

/-- Forward evaluation of `ideleClassNormQuotientEquivGal K L` on a coset `[c]` equals
`ideleClassArtinMap K L c`. -/
@[simp]
theorem ideleClassNormQuotientEquivGal_mk [IsAbelianGalois K L]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormQuotientEquivGal K L (c : IdeleClassGroup (𝓞 K) K ⧸
      (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) =
      ideleClassArtinMap K L c := by
  open scoped IsMulCommutative in
  apply Group.Abelianization.of_injective
  rw [of_ideleClassArtinMap K L IsSepClosed.lift, ideleClassNormQuotientEquivGal_def,
    MulEquiv.trans_apply, ideleClassNormQuotientEquivAbelianization_mk]
  exact Group.Abelianization.equivOfComm.apply_symm_apply _

/-- The inverse of `ideleClassNormQuotientEquivGal K L` maps `ideleClassArtinMap K L c` back to the
coset of `c`. -/
@[simp]
theorem ideleClassNormQuotientEquivGal_symm_ideleClassArtinMap [IsAbelianGalois K L]
    (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassNormQuotientEquivGal K L).symm (ideleClassArtinMap K L c) =
      (c : IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) := by
  rw [← ideleClassNormQuotientEquivGal_mk K L c, MulEquiv.symm_apply_apply]

end GlobalArtinEquivalences

section UnramifiedPrimeIdeleClass

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Frobenius evaluation of multiplicative global Artin reciprocity**: at a finite place `v` of
`K` unramified at a prime `Q` of `L` above `v`, any arithmetic Frobenius `σ ∈ Gal(L/K)` at `Q`
represents the image of `primeIdeleClass K v` in `Abelianization Gal(L/K)`. -/
theorem ideleClassNormQuotientEquivAbelianization_primeIdeleClass [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    ideleClassNormQuotientEquivAbelianization K L (primeIdeleClass K v :
      IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) =
      Group.Abelianization.of σ := by
  rw [ideleClassNormQuotientEquivAbelianization_mk,
    globalArtinMap_primeIdeleClass_eq_of_isArithFrobAt L IsSepClosed.lift v Q hσ, toMul_ofMul]

/-- **Arithmetic Frobenius characterization for abelian extensions**: at a finite place `v` of `K`
unramified at a prime `Q` of `L` above `v`, the image of `primeIdeleClass K v` under
`ideleClassNormQuotientEquivGal K L` is an arithmetic Frobenius at `Q`. -/
theorem ideleClassNormQuotientEquivGal_primeIdeleClass_isArithFrobAt [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    IsArithFrobAt (𝓞 K) (ideleClassNormQuotientEquivGal K L (primeIdeleClass K v :
      IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range)) Q := by
  rw [ideleClassNormQuotientEquivGal_mk]
  have h := of_ideleClassArtinMap K L IsSepClosed.lift (primeIdeleClass K v)
  exact globalArtinMap_isArithFrobAt L IsSepClosed.lift v Q
    (by simpa [ofMul_toMul] using congrArg Additive.ofMul h.symm)

end UnramifiedPrimeIdeleClass

/-! ### Base cases and sharpness counterexamples for global Artin reciprocity -/

section ArtinBaseCasesAndSharpness

/-- For the trivial extension `K/K`, the idele-class norm map is surjective. -/
@[simp]
theorem range_ideleClassNormMap_self (K : Type) [Field K] [NumberField K] :
    (ideleClassNormMap K K :
      IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K).range = ⊤ := by
  rw [eq_top_iff]
  intro c _
  exact ⟨ideleClassExtension K K c, by
    simpa only [MonoidHom.coe_ofClass, Module.finrank_self, pow_one] using
      ideleClassNormMap_ideleClassExtension K K c⟩

/-- For the trivial extension `K/K`, the idele-class norm quotient `C_K ⧸ N_{K/K}(C_K)` is
subsingleton. -/
theorem subsingleton_ideleClassNormQuotient_self (K : Type) [Field K] [NumberField K] :
    Subsingleton (IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K K :
      IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K).range) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with
  | H x =>
    induction b using QuotientGroup.induction_on with
    | H y =>
      rw [QuotientGroup.eq, range_ideleClassNormMap_self]
      trivial

/-- **Trivial-extension norm index**: `#(C_K ⧸ N_{K/K}(C_K)) = 1`. -/
theorem card_ideleClassNormQuotient_self (K : Type) [Field K] [NumberField K] :
    Nat.card (IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K K :
      IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K).range) = 1 := by
  have : Subsingleton (IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K K :
      IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K).range) :=
    subsingleton_ideleClassNormQuotient_self K
  have : Unique (IdeleClassGroup (𝓞 K) K ⧸ (ideleClassNormMap K K :
      IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K).range) :=
    uniqueOfSubsingleton 1
  exact Nat.card_unique

/-- **Concrete cyclotomic base case**: the idele-class norm quotient of `CyclotomicField 4 ℚ / ℚ`
has cardinality `2`. -/
theorem card_ideleClassNormQuotient_cyclotomicFour :
    Nat.card (IdeleClassGroup (𝓞 ℚ) ℚ ⧸ (ideleClassNormMap ℚ
      (CyclotomicField 4 ℚ) :
      IdeleClassGroup (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) →*
        IdeleClassGroup (𝓞 ℚ) ℚ).range) = 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ)
  have : IsMulCommutative Gal(CyclotomicField 4 ℚ/ℚ) :=
    IsCyclotomicExtension.isMulCommutative {4} ℚ (CyclotomicField 4 ℚ)
  have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) := ⟨⟩
  rw [card_ideleClassNormQuotient ℚ (CyclotomicField 4 ℚ),
    IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ) (n := 4)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

/-- **Sharpness of admissibility in global class field theory**: the trivial modulus `Modulus.one ℚ`
is not admissible for `CyclotomicField 4 ℚ / ℚ`. -/
theorem not_isAdmissibleModulus_one_cyclotomicFour :
    ¬ IsAdmissibleModulus ℚ (CyclotomicField 4 ℚ) (Modulus.one ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact not_isAdmissibleModulus_one_Qi (CyclotomicField 4 ℚ)

/-- **Sharpness of abelianization in global Artin reciprocity**: for the non-abelian `S₃`
splitting field `M` of `X³ - 2` over `ℚ`, we have `[M : ℚ] = 6` while the idele-class norm index
`[C_ℚ : N_{M/ℚ}(C_M)] = #Gal(M/ℚ)^ab = 2 < 6 = [M : ℚ]`. -/
theorem exists_galois_card_ideleClassNormQuotient_lt_finrank :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra ℚ M) (_ : IsGalois ℚ M),
      Module.finrank ℚ M = 6 ∧
      Nat.card (IdeleClassGroup (𝓞 ℚ) ℚ ⧸ (ideleClassNormMap ℚ M :
        IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 ℚ) ℚ).range) = 2 ∧
      Nat.card (IdeleClassGroup (𝓞 ℚ) ℚ ⧸ (ideleClassNormMap ℚ M :
        IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 ℚ) ℚ).range) <
        Module.finrank ℚ M := by
  classical
  let f : Polynomial ℚ := Polynomial.X ^ 3 - 2
  let M : Type := f.SplittingField
  have hchar : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
  have hnf : NumberField M := ⟨⟩
  have hgal : IsGalois ℚ M := ⟨⟩
  have hcard_gal : Nat.card (M ≃ₐ[ℚ] M) = 6 := TauCeti.natCard_gal_X_pow_three_sub_two
  have hfinrank : Module.finrank ℚ M = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ M, hcard_gal]
  have hsep : f.Separable := TauCeti.irreducible_X_pow_three_sub_two.separable
  have hdeg : f.natDegree = 3 := TauCeti.hasGaloisLabel_X_pow_three_sub_two.natDegree_eq
  have hcard_roots : Fintype.card (f.rootSet M) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits f), hdeg]
  let e : f.rootSet M ≃ Fin 3 := Fintype.equivFinOfCardEq hcard_roots
  have : Fact ((f.map (algebraMap ℚ M)).Splits) := ⟨Polynomial.SplittingField.splits f⟩
  let φ : (M ≃ₐ[ℚ] M) →* Equiv.Perm (Fin 3) :=
    e.permCongrHom.toMonoidHom.comp (Polynomial.Gal.galActionHom f M)
  have hφ_inj : Function.Injective φ :=
    e.permCongrHom.injective.comp (Polynomial.Gal.galActionHom_injective f M)
  have hφ_bij : Function.Bijective φ := by
    have : Fintype (M ≃ₐ[ℚ] M) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard_gal, Fintype.card_perm, Fintype.card_fin]
    decide
  let eGal : (M ≃ₐ[ℚ] M) ≃* Equiv.Perm (Fin 3) := MulEquiv.ofBijective φ hφ_bij
  have hcard_ab : Nat.card (Group.Abelianization (M ≃ₐ[ℚ] M)) = 2 := by
    rw [Nat.card_congr eGal.abelianizationCongr.toEquiv,
      TauCeti.card_abelianization_perm_fin_three]
  have hcard_norm :
      Nat.card (IdeleClassGroup (𝓞 ℚ) ℚ ⧸ (ideleClassNormMap ℚ M :
        IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 ℚ) ℚ).range) = 2 := by
    rw [card_ideleClassNormQuotient_eq_card_abelianization ℚ M, hcard_ab]
  exact ⟨M, inferInstance, hnf, inferInstance, hgal, hfinrank, hcard_norm, by omega⟩

end ArtinBaseCasesAndSharpness

end TauCeti.ClassFieldTheory

/-! ### Finite-union Chebotarev density, base cases, and sharpness counterexamples -/

namespace NumberField.Chebotarev

section FiniteUnionChebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **Dirichlet-density Chebotarev theorem for finite unions of conjugacy classes**: for any
`S : Finset (ConjClasses (L ≃ₐ[K] L))`, the union of Frobenius prime sets
`⋃ C ∈ S, frobeniusPrimeSet K L C` has Dirichlet density `(∑ C ∈ S, #C) / #Gal(L/K)`. -/
theorem hasDirichletDensity_biUnion_frobeniusPrimeSet
    (S : Finset (ConjClasses (L ≃ₐ[K] L))) :
    NumberField.Set.HasDirichletDensity
      (⋃ C ∈ S, frobeniusPrimeSet K L C)
      ((∑ C ∈ S, (Nat.card C.carrier : ℝ)) / Nat.card (L ≃ₐ[K] L)) := by
  rw [Finset.sum_div]
  exact NumberField.Set.hasDirichletDensity_biUnion_finset
    (fun C _ ↦ hasDirichletDensity_frobeniusPrimeSet K L C)
    ((pairwise_disjoint_frobeniusPrimeSet K L).set_pairwise _)

/-- **Natural-density Chebotarev theorem for finite unions of conjugacy classes**: for any
`S : Finset (ConjClasses (L ≃ₐ[K] L))`, the union of Frobenius prime sets
`⋃ C ∈ S, frobeniusPrimeSet K L C` has natural density `(∑ C ∈ S, #C) / #Gal(L/K)`. -/
theorem hasNaturalDensity_biUnion_frobeniusPrimeSet
    (S : Finset (ConjClasses (L ≃ₐ[K] L))) :
    NumberField.Set.HasNaturalDensity
      (⋃ C ∈ S, frobeniusPrimeSet K L C)
      ((∑ C ∈ S, (Nat.card C.carrier : ℝ)) / Nat.card (L ≃ₐ[K] L)) := by
  rw [Finset.sum_div]
  exact NumberField.Set.hasNaturalDensity_biUnion_finset
    (fun C _ ↦ hasNaturalDensity_frobeniusPrimeSet K L C)
    ((pairwise_disjoint_frobeniusPrimeSet K L).set_pairwise _)

/-- **Infinitude of primes in any nonempty finite union of Frobenius conjugacy classes**. -/
theorem infinite_biUnion_frobeniusPrimeSet
    {S : Finset (ConjClasses (L ≃ₐ[K] L))} (hS : S.Nonempty) :
    (⋃ C ∈ S, frobeniusPrimeSet K L C).Infinite := by
  obtain ⟨C, hC⟩ := hS
  exact (infinite_frobeniusPrimeSet K L C).mono (Set.subset_biUnion_of_mem hC)

end FiniteUnionChebotarev

section ChebotarevBaseCasesAndSharpness

/-- Every cyclotomic field of nonzero level over `ℚ` is Galois over `ℚ`. -/
instance instIsGaloisRatCyclotomicField (n : ℕ) [NeZero n] :
    IsGalois ℚ (CyclotomicField n ℚ) :=
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  IsCyclotomicExtension.isGalois {n} ℚ (CyclotomicField n ℚ)

/-- **Trivial-extension Dirichlet-density base case**: for `K/K`, the unique Frobenius prime set
has Dirichlet density `1`. -/
theorem hasDirichletDensity_frobeniusPrimeSet_self
    (K : Type*) [Field K] [NumberField K] (C : ConjClasses (K ≃ₐ[K] K)) :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K K C) 1 := by
  rw [TauCeti.NumberField.Chebotarev.frobeniusPrimeSet_self]
  exact NumberField.Set.hasDirichletDensity_univ

/-- **Trivial-extension natural-density base case**: for `K/K`, the unique Frobenius prime set has
natural density `1`. -/
theorem hasNaturalDensity_frobeniusPrimeSet_self
    (K : Type*) [Field K] [NumberField K] (C : ConjClasses (K ≃ₐ[K] K)) :
    NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K K C) 1 := by
  rw [TauCeti.NumberField.Chebotarev.frobeniusPrimeSet_self]
  exact NumberField.Set.hasNaturalDensity_univ

/-- **Dirichlet cyclotomic base case modulo `4`**: rational primes of absolute norm congruent to
`1 (mod 4)` and `3 (mod 4)` each have natural density and Dirichlet density `1/2`, are disjoint,
and are both infinite. -/
theorem hasNaturalDensity_primesCongruent_four_one_and_three :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1} (1 / 2) ∧
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3} (1 / 2) ∧
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1} (1 / 2) ∧
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3} (1 / 2) ∧
    Disjoint
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1}
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3} ∧
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1}.Infinite ∧
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3}.Infinite := by
  have hφ : (Nat.totient 4 : ℝ) = 2 := by
    have : Nat.totient 4 = 2 := by decide
    exact_mod_cast this
  have hnat1 : NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1} (1 / 2) := by
    simpa only [hφ] using hasNaturalDensity_primesCongruent 4 1 (by decide)
  have hnat3 : NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3} (1 / 2) := by
    simpa only [hφ] using hasNaturalDensity_primesCongruent 4 3 (by decide)
  have hdir1 : NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1} (1 / 2) := by
    simpa only [hφ] using hasDirichletDensity_primesCongruent 4 1 (by decide)
  have hdir3 : NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3} (1 / 2) := by
    simpa only [hφ] using hasDirichletDensity_primesCongruent 4 3 (by decide)
  have hdisj : Disjoint
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 1}
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 4 = 3} := by
    rw [Set.disjoint_left]
    intro 𝔭 h1 h3
    simp only [Set.mem_ofPred_eq] at h1 h3
    omega
  exact ⟨hnat1, hnat3, hdir1, hdir3, hdisj,
    hdir1.infinite (by norm_num), hdir3.infinite (by norm_num)⟩

/-- **Sharpness of the unramified hypothesis in Chebotarev's theorem**: in
`CyclotomicField 4 ℚ / ℚ`, the prime `v` of `𝓞 ℚ` of absolute norm `2` ramifies and therefore lies
in no Frobenius fibre `frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) C`. -/
theorem exists_ramified_notMem_frobeniusPrimeSet_cyclotomicFour :
    ∃ v : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = 2 ∧
      v ∈ ramifiedPrimes ℚ (CyclotomicField 4 ℚ) ∧
      ∀ C : ConjClasses (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ),
        v ∉ frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ) C := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  have h4 : ((4 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]
    decide
  have hram : v ∈ ramifiedPrimes ℚ (CyclotomicField 4 ℚ) :=
    mem_ramifiedPrimes_of_natCast_mem (CyclotomicField 4 ℚ) 4 (fun _ ↦ dvd_rfl) h4
  refine ⟨v, hv, hram, fun C hmem ↦ ?_⟩
  exact frobeniusPrimeSet_subset_compl_ramifiedPrimes C hmem (Finset.mem_coe.mpr hram)

/-- **Sharpness of the finiteness hypothesis in Chebotarev's theorem**: `AlgebraicClosure ℚ / ℚ`
is not finite-dimensional, its Galois group `Gal(AlgebraicClosure ℚ / ℚ)` is infinite, and the
totalized `Nat.card` of its Galois group degenerates to `0`. -/
theorem infinite_gal_algebraicClosure_rat :
    ¬ FiniteDimensional ℚ (AlgebraicClosure ℚ) ∧
    Infinite (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∧
    Nat.card (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) = 0 := by
  have hinf : Infinite (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    obtain ⟨p, hp_ge, hp_prime⟩ :=
      Nat.exists_infinite_primes (Nat.card (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) + 2)
    have : Fact p.Prime := ⟨hp_prime⟩
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    let F := CyclotomicField p ℚ
    have : IsCyclotomicExtension {p} ℚ F := CyclotomicField.isCyclotomicExtension p ℚ
    let f : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let E : IntermediateField ℚ (AlgebraicClosure ℚ) := f.fieldRange
    let eEF : F ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField f
    have : Normal ℚ E := Normal.of_algEquiv eEF
    have hle : Nat.card (E ≃ₐ[ℚ] E) ≤
        Nat.card (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
      Nat.card_le_card_of_surjective _
        (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) (AlgebraicClosure ℚ))
    have hcardE : Nat.card (E ≃ₐ[ℚ] E) = p - 1 := by
      have hcardF : Nat.card (F ≃ₐ[ℚ] F) = p - 1 := by
        rw [IsGalois.card_aut_eq_finrank ℚ F,
          IsCyclotomicExtension.finrank F (n := p)
            (Polynomial.cyclotomic.irreducible_rat hp_prime.pos),
          Nat.totient_prime hp_prime]
      rw [← hcardF]
      exact Nat.card_congr (AlgEquiv.autCongr eEF).symm.toEquiv
    omega
  have hnotfd : ¬ FiniteDimensional ℚ (AlgebraicClosure ℚ) := by
    intro hfd
    have hfin : Finite (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
      Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
    exact not_finite (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
  exact ⟨hnotfd, hinf, Nat.card_eq_zero_of_infinite⟩

end ChebotarevBaseCasesAndSharpness

end NumberField.Chebotarev
