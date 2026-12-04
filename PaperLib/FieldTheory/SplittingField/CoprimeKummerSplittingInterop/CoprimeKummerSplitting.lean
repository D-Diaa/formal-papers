/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.KummerExtension.PontryaginPairing.KummerGaloisBijection
public import PaperLib.RingTheory.Unit.RootsOfUnity
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.KummerCharacter

import PaperLib.FieldTheory.Galois.Compositum
import PaperLib.FieldTheory.KummerExtension.Capelli
import PaperLib.FieldTheory.Normal.MuTwoPontryaginKummerInterop.KummerCharPairing
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.Basic

/-!
# Coprime-Degree Kummer Splitting, Odd-Degree Square-Class Stability, and Coprime Product Pairings

This module bridges coprime-degree linear disjointness and minimal-polynomial preservation
(proved directly via Mathlib's `IntermediateField.LinearDisjoint`) and roots-of-unity coprime
product decomposition (`PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`,
`PaperLib.HasEnoughRootsOfUnity.mul_of_coprime`) with Kummer splitting fields, quadratic `μ₂` Galois
cohomology (`TauCeti.galoisRes`, `TauCeti.galoisKummerCharacter`, `RingHom.squareClassMap`), and
the general Pontryagin Kummer pairing (`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FieldTheory.SplittingField.coprimeKummerGalRestrictBaseChangeEquiv`: canonical
  restriction isomorphism `Gal((M ⊔ L)/M) ≃* Gal(L/F)` when `L / F` is finite Galois and `M` is
  linearly disjoint from `L`.
* `PaperLib.FieldTheory.SplittingField.galoisSupProdMulEquiv`: direct-product Galois isomorphism
  `Gal((M ⊔ N)/F) ≃* Gal(M/F) × Gal(N/F)` for linearly disjoint `M` and `N`.
* `PaperLib.FieldTheory.SplittingField.coprimeKummerGaloisProdMulEquiv`: direct-product Galois
  isomorphism for coprime-exponent Kummer fields `K(Δ₁^{1/m})` and `K(Δ₂^{1/n})`.
* `PaperLib.FieldTheory.SplittingField.coprimeKummerGaloisMulProdEquiv`: direct-product Galois
  isomorphism `Gal(K(Δ^{1/(m*n)})/F) ≃* Gal(K(Δ^{1/m})/F) × Gal(K(Δ^{1/n})/F)` for
  `Nat.Coprime m n`.

## Main results

* `PaperLib.FieldTheory.SplittingField.coprimeKummer_minpoly_preservation`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_minpoly_eq_map`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_natDegree_minpoly_eq`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_linearIndependent_pow`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_irreducible_X_pow_sub_C_baseChange`:
  preservation of minimal polynomials, degrees, power-basis linear independence, and binomial
  irreducibility under extensions `M / F` of degree coprime to the Kummer exponent `n`.
* `PaperLib.FieldTheory.SplittingField.coprimeKummer_linearDisjoint_splitting`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_linearDisjoint_of_coprime_exponents`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_linearDisjoint_isSplittingField`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_finrank_sup_kummerField`: linear
  disjointness of Kummer splitting extensions from coprime-degree extensions and from Kummer
  fields of coprime exponent, proved via Cauchy's theorem and the Galois exponent bound.
* `PaperLib.FieldTheory.SplittingField.isSquare_algebraMap_iff_of_odd_finrank`,
  `PaperLib.FieldTheory.SplittingField.isSquare_units_map_iff_of_odd_finrank`,
  `PaperLib.FieldTheory.SplittingField.squareClassMap_injective_of_odd_finrank`,
  `PaperLib.FieldTheory.SplittingField.multiplicativeSquareClassMap_injective_of_odd_finrank`,
  `PaperLib.FieldTheory.SplittingField.galoisRes_injective_of_odd_finrank`,
  `PaperLib.FieldTheory.SplittingField.galoisRes_one_injective_of_odd_finrank`,
  `PaperLib.FieldTheory.SplittingField.galoisKummerCharacter_odd_baseChange_eq_one_iff`,
  `PaperLib.FieldTheory.SplittingField.coprimeKummer_kummerPairing_baseChange_compat`,
  `PaperLib.FieldTheory.SplittingField.kummerPairing_odd_baseChange_compat`: stability of
  squares, square-class maps, `𝔽₂`-cohomology restriction, quadratic Kummer characters, and
  Kummer pairings under odd-degree and coprime-degree extensions.
* `PaperLib.FieldTheory.SplittingField.kummerField_mul_eq_sup_of_coprime`,
  `PaperLib.FieldTheory.SplittingField.kummerPairing_coprime_prod_compat`: compositum decomposition
  of coprime-exponent Kummer fields and direct-product decomposition of the Kummer pairing via
  `PaperLib.rootsOfUnity.powProdMulEquivOfCoprime`.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  VII, Section 7 (Proposition 4), MR354618.
* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Elements of Mathematics, Ch. V,
  Sections 2, 10–11, ISBN 3-540-19375-8, MR1080964.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics 211, Ch. VI,
  Sections 1, 8–9, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Kummer theory, linear disjointness, splitting fields, square-class group, Galois cohomology
-/

public section

namespace PaperLib.FieldTheory.SplittingField

open _root_.IntermediateField _root_.Polynomial
open PaperLib.FieldTheory.KummerKrullRadical

universe u

/-! ### 1. Coprime-Degree Minimal Polynomial Preservation for Kummer Radicals -/

section MinpolyPreservation

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem isIntegral_of_pow_eq_algebraMap {n : ℕ} [NeZero n] {a : F} {β : E}
    (hβ : β ^ n = algebraMap F E a) : IsIntegral F β := by
  refine ⟨X ^ n - C a, Polynomial.monic_X_pow_sub_C a (NeZero.ne n), ?_⟩
  simp [hβ]

private theorem finrank_adjoin_simple_dvd_of_pow_eq {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] {a : Fˣ} {β : E} (hβ : β ^ n = algebraMap F E (a : F)) :
    Module.finrank F F⟮β⟯ ∣ n := by
  let α : F⟮β⟯ := ⟨β, mem_adjoin_simple_self F β⟩
  have hα : α ^ n = algebraMap F F⟮β⟯ (a : F) := Subtype.ext (by simpa [α] using hβ)
  have htop : F⟮α⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : F⟮β⟯ ≤ (F⟮α⟯).map F⟮β⟯.val := by
      rw [adjoin_simple_le_iff]
      exact ⟨α, mem_adjoin_simple_self F α, rfl⟩
    rcases hle x.2 with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  open PaperLib.IsGalois
    (isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_of_hasEnoughRootsOfUnity) in
  exact ((isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_of_hasEnoughRootsOfUnity
    (K := F) (L := F⟮β⟯) (n := n)).mpr ⟨a, α, hα, htop⟩).2.2.2

private theorem linearIndependent_pow_of_linearDisjoint (M : IntermediateField F E) {β : E}
    (hβ : IsIntegral F β) (hld : M.LinearDisjoint F⟮β⟯) :
    LinearIndependent M (fun j : Fin (minpoly F β).natDegree ↦ β ^ (j : ℕ)) := by
  let pb := IntermediateField.adjoin.powerBasis hβ
  have hdim : pb.dim = (minpoly F β).natDegree := IntermediateField.adjoin.powerBasis_dim hβ
  have hli : LinearIndependent M (F⟮β⟯.val ∘ pb.basis) :=
    hld.linearIndependent_right pb.basis.linearIndependent
  have hfun : (fun j : Fin (minpoly F β).natDegree ↦ β ^ (j : ℕ)) =
      (F⟮β⟯.val ∘ pb.basis) ∘ Fin.cast hdim.symm := by
    funext j
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  rw [hfun]
  exact hli.comp (Fin.cast hdim.symm) (Fin.cast_injective hdim.symm)

private theorem minpoly_eq_map_of_linearDisjoint (M : IntermediateField F E) {β : E}
    (hβ : IsIntegral F β) (hld : M.LinearDisjoint F⟮β⟯) :
    minpoly M β = (minpoly F β).map (algebraMap F M) := by
  set q : M[X] := (minpoly F β).map (algebraMap F M)
  have hq_monic : q.Monic := (minpoly.monic hβ).map (algebraMap F M)
  have hq_aeval : aeval β q = 0 := by simp [q, Polynomial.aeval_map_algebraMap, minpoly.aeval]
  have hdvd : minpoly M β ∣ q := minpoly.dvd M β hq_aeval
  have hdeg_le : (minpoly F β).natDegree ≤ (minpoly M β).natDegree := by
    by_contra hlt
    push Not at hlt
    set d : ℕ := (minpoly M β).natDegree
    have hli := linearIndependent_pow_of_linearDisjoint M hβ hld
    have hsum :
        ∑ j : Fin (minpoly F β).natDegree, (minpoly M β).coeff (j : ℕ) • β ^ (j : ℕ) = 0 := by
      have haev : aeval β (minpoly M β) = 0 := minpoly.aeval M β
      rw [Polynomial.aeval_eq_sum_range' hlt] at haev
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (minpoly M β).coeff i • β ^ i)]
      simpa [Algebra.smul_def] using haev
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun j ↦ (minpoly M β).coeff (j : ℕ)) hsum
      ⟨d, hlt⟩
    have hlc : (minpoly M β).coeff d = 1 := (minpoly.monic hβ.tower_top).leadingCoeff
    exact one_ne_zero (hlc.symm.trans hcoeff)
  have hq_deg : q.natDegree = (minpoly F β).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap F M).injective _
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ.tower_top) hq_monic hdvd
    (hq_deg.trans_le hdeg_le)).symm

private theorem linearDisjoint_adjoin_simple_of_pow_eq_of_coprime (M : IntermediateField F E)
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity F n] {a : Fˣ} {β : E}
    (hβ : β ^ n = algebraMap F E (a : F)) (hcop : Nat.Coprime (Module.finrank F M) n) :
    M.LinearDisjoint F⟮β⟯ :=
  IntermediateField.LinearDisjoint.of_finrank_coprime
    (hcop.coprime_dvd_right (finrank_adjoin_simple_dvd_of_pow_eq hβ))

/-- **Minimal polynomial preservation under coprime-degree base change**: if `F` has enough `n`-th
roots of unity, `β ^ n = a ∈ Fˣ`, and `gcd([M : F], n) = 1`, then the minimal polynomial of `β`
over `M` is the base change `(minpoly F β).map (algebraMap F M)`. -/
theorem coprimeKummer_minpoly_eq_map (M : IntermediateField F E) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] {a : Fˣ} {β : E} (hβ : β ^ n = algebraMap F E (a : F))
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    minpoly M β = (minpoly F β).map (algebraMap F M) :=
  minpoly_eq_map_of_linearDisjoint M (isIntegral_of_pow_eq_algebraMap hβ)
    (linearDisjoint_adjoin_simple_of_pow_eq_of_coprime M hβ hcop)

/-- **Minimal polynomial degree preservation** for a Kummer radical under an extension `M / F` of
degree coprime to `n`. -/
theorem coprimeKummer_natDegree_minpoly_eq (M : IntermediateField F E) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] {a : Fˣ} {β : E} (hβ : β ^ n = algebraMap F E (a : F))
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    (minpoly M β).natDegree = (minpoly F β).natDegree := by
  rw [coprimeKummer_minpoly_eq_map M hβ hcop,
    Polynomial.natDegree_map_eq_of_injective (algebraMap F M).injective]

/-- **Power-basis linear independence over `M`** for a Kummer radical `β` when
`gcd([M : F], n) = 1`. -/
theorem coprimeKummer_linearIndependent_pow (M : IntermediateField F E) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] {a : Fˣ} {β : E} (hβ : β ^ n = algebraMap F E (a : F))
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    LinearIndependent M (fun j : Fin (minpoly F β).natDegree ↦ β ^ (j : ℕ)) :=
  linearIndependent_pow_of_linearDisjoint M (isIntegral_of_pow_eq_algebraMap hβ)
    (linearDisjoint_adjoin_simple_of_pow_eq_of_coprime M hβ hcop)

/-- **Combined coprime Kummer minimal-polynomial preservation theorem**: when `F` has enough `n`-th
roots of unity, `β ^ n = a ∈ Fˣ`, and `gcd([M : F], n) = 1`, base change to `M` preserves the
minimal polynomial, its degree, and the power-basis linear independence of `β`. -/
theorem coprimeKummer_minpoly_preservation (M : IntermediateField F E) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] {a : Fˣ} {β : E} (hβ : β ^ n = algebraMap F E (a : F))
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    minpoly M β = (minpoly F β).map (algebraMap F M) ∧
      (minpoly M β).natDegree = (minpoly F β).natDegree ∧
      LinearIndependent M (fun j : Fin (minpoly F β).natDegree ↦ β ^ (j : ℕ)) :=
  ⟨coprimeKummer_minpoly_eq_map M hβ hcop,
    coprimeKummer_natDegree_minpoly_eq M hβ hcop,
    coprimeKummer_linearIndependent_pow M hβ hcop⟩

/-- **Irreducibility preservation for Kummer binomials under coprime-degree extensions**: if `F`
has enough `n`-th roots of unity, `X ^ n - C a` is irreducible over `F`, and `gcd([M : F], n) = 1`,
then `X ^ n - C (algebraMap F M a)` remains irreducible over `M`. -/
theorem coprimeKummer_irreducible_X_pow_sub_C_baseChange {M : Type*} [Field M] [Algebra F M]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity F n] {a : Fˣ}
    (hirr : Irreducible (X ^ n - C (a : F))) (hcop : Nat.Coprime (Module.finrank F M) n) :
    Irreducible (X ^ n - C (algebraMap F M (a : F))) := by
  by_cases hn1 : n = 1
  · subst hn1
    simpa using Polynomial.irreducible_X_sub_C (algebraMap F M (a : F))
  have hfin_pos : 0 < Module.finrank F M := by
    by_contra h0
    have hzero : Module.finrank F M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, Nat.coprime_zero_left] at hcop
    exact hn1 hcop
  have : FiniteDimensional F M := Module.finite_of_finrank_pos hfin_pos
  let Ω := AlgebraicClosure F
  let ι : M →ₐ[F] Ω := IsAlgClosed.lift
  have hdeg : (X ^ n - C (a : F)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero (NeZero.ne n))]
    exact Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨β, hβroot⟩ := IsAlgClosed.exists_aeval_eq_zero Ω _ hdeg
  have hβ : β ^ n = algebraMap F Ω (a : F) :=
    sub_eq_zero.mp (by simpa using hβroot)
  have hminF : minpoly F β = X ^ n - C (a : F) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hβ])
      (Polynomial.monic_X_pow_sub_C (a : F) (NeZero.ne n))).symm
  let M' : IntermediateField F Ω := ι.fieldRange
  let eM : M ≃ₐ[F] M' := AlgEquiv.ofInjectiveField ι
  have hfinM' : Module.finrank F M' = Module.finrank F M := eM.toLinearEquiv.finrank_eq.symm
  have hminM' : minpoly M' β = (minpoly F β).map (algebraMap F M') :=
    coprimeKummer_minpoly_eq_map M' hβ (hfinM' ▸ hcop)
  have hmap_eq : (minpoly F β).map (algebraMap F M') =
      (X ^ n - C (algebraMap F M (a : F))).map eM.toRingHom := by
    rw [hminF, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    congr 2
    exact (eM.commutes (a : F)).symm
  have hirrM' : Irreducible ((X ^ n - C (algebraMap F M (a : F))).map eM.toRingHom) := by
    rw [← hmap_eq, ← hminM']
    exact minpoly.irreducible (isIntegral_of_pow_eq_algebraMap hβ).tower_top
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eM.toRingEquiv)).mp hirrM'

end MinpolyPreservation

/-! ### 2. Coprime Kummer Linear Disjointness and Splitting Fields -/

section LinearDisjointSplitting

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem prime_dvd_of_dvd_finrank_kummerField {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] (Δ : Subgroup Fˣ)
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Module.finrank F (TauCeti.kummerField E n Δ)) :
    p ∣ n := by
  let K := TauCeti.kummerField E n Δ
  have : FiniteDimensional F K := TauCeti.finiteDimensional_kummerField
  have : IsGalois F K := inferInstance
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (K ≃ₐ[F] K) = Module.finrank F K := IsGalois.card_aut_eq_finrank F K
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := K ≃ₐ[F] K) p (hcard ▸ hdvd)
  have hexp : Monoid.exponent (K ≃ₐ[F] K) ∣ n := TauCeti.exponent_algEquiv_kummerField_dvd
  exact hg ▸ (Monoid.order_dvd_exponent g).trans hexp

private theorem coprime_finrank_kummerField {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity F n]
    (Δ : Subgroup Fˣ) [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    {m : ℕ} (hcop : Nat.Coprime m n) :
    Nat.Coprime m (Module.finrank F (TauCeti.kummerField E n Δ)) := by
  refine Nat.coprime_of_dvd fun p hp hpm hpk ↦ ?_
  have hpn : p ∣ n := prime_dvd_of_dvd_finrank_kummerField (E := E) Δ hp hpk
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)

/-- **Coprime-degree linear disjointness from Kummer fields**: if `F` has enough `n`-th roots of
unity, `Δ ≤ Fˣ` has finite `n`-th power relative index, and `gcd([M : F], n) = 1`, then `M` is
linearly disjoint from `TauCeti.kummerField E n Δ`. -/
theorem coprimeKummer_linearDisjoint_splitting (M : IntermediateField F E) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] (Δ : Subgroup Fˣ)
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    M.LinearDisjoint (TauCeti.kummerField E n Δ) :=
  IntermediateField.LinearDisjoint.of_finrank_coprime
    (coprime_finrank_kummerField (E := E) Δ hcop)

/-- **Linear disjointness of Kummer fields of coprime exponents**: when `gcd(m, n) = 1`, any
finite-degree `m`-Kummer field and `n`-Kummer field over `F` are linearly disjoint. -/
theorem coprimeKummer_linearDisjoint_of_coprime_exponents {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ₁ Δ₂ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₂]
    (hcop : Nat.Coprime m n) :
    (TauCeti.kummerField E m Δ₁).LinearDisjoint (TauCeti.kummerField E n Δ₂) := by
  refine IntermediateField.LinearDisjoint.of_finrank_coprime ?_
  refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
  have hm : p ∣ m := prime_dvd_of_dvd_finrank_kummerField (E := E) Δ₁ hp hpm
  have hn : p ∣ n := prime_dvd_of_dvd_finrank_kummerField (E := E) Δ₂ hp hpn
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hm hn)

/-- **Linear disjointness of coprime-degree extensions from Kummer binomial splitting fields**: if
`L` is a splitting field of `X ^ n - C a` over `F` and `gcd([M : F], n) = 1`, then `M` and `L` are
linearly disjoint. -/
theorem coprimeKummer_linearDisjoint_isSplittingField (M L : IntermediateField F E) {n : ℕ}
    [NeZero n] [HasEnoughRootsOfUnity F n] {a : Fˣ}
    (hsp : (X ^ n - C (a : F)).IsSplittingField F L)
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    M.LinearDisjoint L := by
  have hdvd : Module.finrank F L ∣ n :=
    ((PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_isSplittingField
      (K := F) (L := L) (HasEnoughRootsOfUnity.primitiveRoots_nonempty (R := F) n)).mpr
        ⟨a, hsp⟩).2.2.2
  exact IntermediateField.LinearDisjoint.of_finrank_coprime (hcop.coprime_dvd_right hdvd)

/-- **Degree of compositum with a coprime-exponent Kummer field**: when `gcd([M : F], n) = 1`,
`[M ⊔ K(Δ^{1/n}) : F] = [M : F] * [K(Δ^{1/n}) : F]`. -/
theorem coprimeKummer_finrank_sup_kummerField (M : IntermediateField F E) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] (Δ : Subgroup Fˣ)
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hcop : Nat.Coprime (Module.finrank F M) n) :
    Module.finrank F ↥(M ⊔ TauCeti.kummerField E n Δ) =
      Module.finrank F M * Module.finrank F (TauCeti.kummerField E n Δ) :=
  (coprimeKummer_linearDisjoint_splitting M Δ hcop).finrank_sup

end LinearDisjointSplitting

/-! ### 3. Odd-Degree Stability of Squares, Square-Class Maps, and Quadratic Kummer Data -/

section OddDegreeSquareStability

/-- **Odd-degree square stability (arbitrary characteristic)**: an element of `F` becomes a square
in an odd-degree extension `M / F` if and only if it is already a square in `F`. -/
@[scoped simp]
theorem isSquare_algebraMap_iff_of_odd_finrank {F M : Type*} [Field F] [Field M] [Algebra F M]
    (hodd : Odd (Module.finrank F M)) (a : F) :
    IsSquare (algebraMap F M a) ↔ IsSquare a := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨algebraMap F M c, by rw [hc, map_mul]⟩⟩
  have : FiniteDimensional F M := Module.finite_of_finrank_pos hodd.pos
  have hb_sq : b ^ 2 = algebraMap F M a := by rw [sq, hb]
  have hint : IsIntegral F b := isIntegral_of_pow_eq_algebraMap hb_sq
  have hdvd_poly : minpoly F b ∣ X ^ 2 - C a := minpoly.dvd F b (by simp [hb_sq])
  have hdeg_le : (minpoly F b).natDegree ≤ 2 := by
    have hne : (X ^ 2 - C a : F[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C a two_ne_zero).ne_zero
    calc (minpoly F b).natDegree
        ≤ (X ^ 2 - C a).natDegree := Polynomial.natDegree_le_of_dvd hdvd_poly hne
      _ = 2 := Polynomial.natDegree_X_pow_sub_C a
  have hfin_eq : Module.finrank F F⟮b⟯ = (minpoly F b).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hdvd_fin : Module.finrank F F⟮b⟯ ∣ Module.finrank F M :=
    ⟨Module.finrank F⟮b⟯ M, (Module.finrank_mul_finrank F F⟮b⟯ M).symm⟩
  have hpos : 0 < Module.finrank F F⟮b⟯ := Module.finrank_pos
  have hne2 : Module.finrank F F⟮b⟯ ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hdvd_fin))
  have hfin1 : Module.finrank F F⟮b⟯ = 1 := by omega
  have hbot : F⟮b⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hbot ▸ mem_adjoin_simple_self F b)
  exact ⟨c, (algebraMap F M).injective (by rw [map_mul, hc, ← hb])⟩

/-- **Odd-degree unit-square stability**: a unit `a ∈ Fˣ` becomes a square in `Mˣ` over an
odd-degree extension `M / F` if and only if `a` is already a square in `Fˣ`. -/
theorem isSquare_units_map_iff_of_odd_finrank {F M : Type*} [Field F] [Field M] [Algebra F M]
    (hodd : Odd (Module.finrank F M)) (a : Fˣ) :
    IsSquare (Units.map (algebraMap F M).toMonoidHom a) ↔ IsSquare a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨Units.map (algebraMap F M).toMonoidHom v, by
    rw [hv, map_mul]⟩⟩
  have hval : IsSquare (algebraMap F M (a : F)) :=
    ⟨(u : M), by simpa using congrArg Units.val hu⟩
  obtain ⟨c, hc⟩ := (isSquare_algebraMap_iff_of_odd_finrank hodd (a : F)).mp hval
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact a.ne_zero hc
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩

/-- **Injectivity of the multiplicative square-class map under odd-degree extensions**. -/
theorem multiplicativeSquareClassMap_injective_of_odd_finrank {F M : Type*} [Field F] [Field M]
    [Algebra F M] (hodd : Odd (Module.finrank F M)) :
    Function.Injective ((algebraMap F M).multiplicativeSquareClassMap) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [RingHom.multiplicativeSquareClassMap_mk, ← TauCeti.squareClassHom_apply,
      TauCeti.squareClassHom_eq_one_iff] at hx
    rw [← TauCeti.squareClassHom_apply, TauCeti.squareClassHom_eq_one_iff]
    exact (isSquare_units_map_iff_of_odd_finrank hodd a).mp hx

/-- **Injectivity of the additive `𝔽₂`-linear square-class map under odd-degree extensions**. -/
theorem squareClassMap_injective_of_odd_finrank {F M : Type*} [Field F] [Field M] [Algebra F M]
    (hodd : Odd (Module.finrank F M)) :
    Function.Injective ((algebraMap F M).squareClassMap) := by
  intro x y hxy
  have hmul :
      (algebraMap F M).multiplicativeSquareClassMap
          (TauCeti.multiplicativeSquareClassEquiv.symm (Multiplicative.ofAdd x)) =
        (algebraMap F M).multiplicativeSquareClassMap
          (TauCeti.multiplicativeSquareClassEquiv.symm (Multiplicative.ofAdd y)) := by
    apply TauCeti.multiplicativeSquareClassEquiv.injective
    simp only [RingHom.multiplicativeSquareClassEquiv_map, MulEquiv.apply_symm_apply, toAdd_ofAdd,
      hxy]
  exact Multiplicative.ofAdd.injective
    (TauCeti.multiplicativeSquareClassEquiv.symm.injective
      (multiplicativeSquareClassMap_injective_of_odd_finrank hodd hmul))

/-- **Injectivity of `𝔽₂`-cohomology restriction in every degree under odd-degree extensions**:
proved via `cor ∘ res = [M : F] • id` and `2 • x = 0` in `Hⁿ(G_F, 𝔽₂)`. -/
theorem galoisRes_injective_of_odd_finrank {F M : Type u} [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] (σ : M →ₐ[F] SeparableClosure F)
    (hodd : Odd (Module.finrank F M)) (n : ℕ) :
    Function.Injective (TauCeti.galoisRes F M σ n) := by
  obtain ⟨k, hk⟩ := hodd
  intro x y hxy
  have hsmul (z : TauCeti.cohomF2 (TauCeti.AbsoluteGaloisGroup F) n) :
      Module.finrank F M • z = z := by
    rw [hk, add_nsmul, mul_nsmul, TauCeti.cohomF2.two_nsmul_eq_zero, smul_zero, zero_add,
      one_nsmul]
  have hx := TauCeti.galoisCor_galoisRes F M σ n x
  have hy := TauCeti.galoisCor_galoisRes F M σ n y
  rw [hsmul x] at hx
  rw [hsmul y] at hy
  rw [← hx, hxy, hy]

/-- **Injectivity of degree-1 `𝔽₂`-cohomology restriction `TauCeti.galoisRes F M σ 1`** under an
odd-degree extension `M / F`. -/
theorem galoisRes_one_injective_of_odd_finrank {F M : Type u} [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] (σ : M →ₐ[F] SeparableClosure F)
    (hodd : Odd (Module.finrank F M)) :
    Function.Injective (TauCeti.galoisRes F M σ 1) :=
  galoisRes_injective_of_odd_finrank σ hodd 1

/-- **Odd-degree base-change triviality criterion for `TauCeti.galoisKummerCharacter`**: for a unit
`a ∈ Fˣ`, the quadratic Galois Kummer character of `a` over an odd-degree extension `M / F` is
trivial if and only if `a` is already a square in `Fˣ`. -/
theorem galoisKummerCharacter_odd_baseChange_eq_one_iff {F M : Type u} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] (σ : M →ₐ[F] SeparableClosure F)
    (hodd : Odd (Module.finrank F M)) (a : Fˣ) {r : SeparableClosure F}
    (hr : r ^ 2 = σ (algebraMap F M (a : F))) :
    TauCeti.galoisKummerCharacter σ (Units.map (algebraMap F M).toMonoidHom a) r hr = 1 ↔
      IsSquare a := by
  rw [PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.galoisKummerCharacter_eq_one_iff_mem_square
      σ (Units.map (algebraMap F M).toMonoidHom a) hr,
    Subgroup.mem_square, isSquare_units_map_iff_of_odd_finrank hodd a]

section BaseChangePairingCompat

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem extendScalars_sup_left_eq_sup_right (M L : IntermediateField F E) :
    extendScalars (le_sup_left (a := M) (b := L)) =
      extendScalars (le_sup_right (a := L) (b := M)) :=
  IntermediateField.restrictScalars_injective F (by
    simp only [extendScalars_restrictScalars, sup_comm])

/-- Canonical restriction isomorphism `Gal(↥(M ⊔ L)/M) ≃* Gal(L/F)` when `L / F` is finite Galois
and `M` is linearly disjoint from `L`. -/
noncomputable def coprimeKummerGalRestrictBaseChangeEquiv (M L : IntermediateField F E)
    [IsGalois F L] [FiniteDimensional F L] (hld : M.LinearDisjoint L) :
    Gal(↥(extendScalars (le_sup_left (a := M) (b := L)))/M) ≃* Gal(L/F) :=
  (AlgEquiv.autCongr (equivOfEq (extendScalars_sup_left_eq_sup_right M L))).trans
    (IntermediateField.supGalRestrictMulEquiv L M hld.symm.inf_eq_bot)

/-- Evaluation of `coprimeKummerGalRestrictBaseChangeEquiv` on elements of `L`. -/
@[simp, grind =]
theorem coprimeKummerGalRestrictBaseChangeEquiv_apply (M L : IntermediateField F E)
    [IsGalois F L] [FiniteDimensional F L] (hld : M.LinearDisjoint L)
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := L)))/M)) (x : L) :
    (coprimeKummerGalRestrictBaseChangeEquiv M L hld φ x : E) =
      (φ ⟨x.1, le_sup_right (a := M) (b := L) x.2⟩ : E) := by
  change (IntermediateField.supGalRestrictMulEquiv L M hld.symm.inf_eq_bot _ x : E) = _
  rw [IntermediateField.supGalRestrictMulEquiv_apply]
  rfl

/-- Evaluation of `(coprimeKummerGalRestrictBaseChangeEquiv).symm` on elements of `L`. -/
@[simp, grind =]
theorem coprimeKummerGalRestrictBaseChangeEquiv_symm_apply (M L : IntermediateField F E)
    [IsGalois F L] [FiniteDimensional F L] (hld : M.LinearDisjoint L)
    (ψ : Gal(L/F)) (x : L) :
    ((coprimeKummerGalRestrictBaseChangeEquiv M L hld).symm ψ
      ⟨x.1, le_sup_right (a := M) (b := L) x.2⟩ : E) = (ψ x : E) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (coprimeKummerGalRestrictBaseChangeEquiv_apply M L hld
      ((coprimeKummerGalRestrictBaseChangeEquiv M L hld).symm ψ) x).symm

/-- **Base-change compatibility of the Kummer pairing under coprime-degree extensions**:
for `L = TauCeti.kummerField E n Δ` and `M` with `gcd([M : F], n) = 1`, transporting `φ ∈
Gal((M ⊔ L)/M)` to `Gal(L/F)` along `coprimeKummerGalRestrictBaseChangeEquiv` commutes with the
Kummer pairing via `PaperLib.Algebra.rootsOfUnityMapEquiv F M n`. -/
theorem coprimeKummer_kummerPairing_baseChange_compat (M : IntermediateField F E) {n : ℕ}
    [NeZero n] [HasEnoughRootsOfUnity F n] {Δ : Subgroup Fˣ}
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap F E a)
    (hcop : Nat.Coprime (Module.finrank F M) n)
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := TauCeti.kummerField E n Δ)))/M))
    (a : Δ) :
    let L := TauCeti.kummerField E n Δ
    let ML := extendScalars (le_sup_left (a := M) (b := L))
    let ΔM : Subgroup Mˣ := Δ.map (Units.map (algebraMap F M).toMonoidHom)
    have : HasEnoughRootsOfUnity M n :=
      HasEnoughRootsOfUnity.of_injective (algebraMap F M).injective
    have hrootsL : ∀ b ∈ Δ, ∃ y : L, y ^ n = algebraMap F L b :=
      TauCeti.exists_pow_eq_kummerField hroots
    have hrootsM : ∀ b ∈ ΔM, ∃ y : ML, y ^ n = algebraMap M ML b := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨y, hy⟩ := hrootsL b hb
      refine ⟨⟨y.1, le_sup_right (a := M) (b := L) y.2⟩, Subtype.ext ?_⟩
      simpa using congrArg Subtype.val hy
    let aM : ΔM := ⟨Units.map (algebraMap F M).toMonoidHom a.1, ⟨a.1, a.2, rfl⟩⟩
    have hld : M.LinearDisjoint L := coprimeKummer_linearDisjoint_splitting M Δ hcop
    kummerPairing hrootsM φ (QuotientGroup.mk aM) =
      PaperLib.Algebra.rootsOfUnityMapEquiv F M n
        (kummerPairing hrootsL (coprimeKummerGalRestrictBaseChangeEquiv M L hld φ)
          (QuotientGroup.mk a)) := by
  intro L ML ΔM _ hrootsL hrootsM aM hld
  obtain ⟨y, hy⟩ := hrootsL a.1 a.2
  let yM : ML := ⟨y.1, le_sup_right (a := M) (b := L) y.2⟩
  have hyM : yM ^ n = algebraMap M ML (aM : Mˣ) := Subtype.ext (by
    simpa [yM, aM] using congrArg Subtype.val hy)
  have h1 := congrArg Subtype.val (kummerPairing_apply_of_pow_eq hrootsM φ hyM)
  have h2 := congrArg Subtype.val
    (kummerPairing_apply_of_pow_eq hrootsL (coprimeKummerGalRestrictBaseChangeEquiv M L hld φ) hy)
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap M E).injective
  rw [PaperLib.Algebra.coe_rootsOfUnityMapEquiv_apply]
  change (algebraMap M ML
      ((kummerPairing hrootsM φ (QuotientGroup.mk aM) : Mˣ) : M) : E) =
    algebraMap F E
      ((kummerPairing hrootsL (coprimeKummerGalRestrictBaseChangeEquiv M L hld φ)
        (QuotientGroup.mk a) : Fˣ) : F)
  rw [h1]
  have h2' : algebraMap F E
      ((kummerPairing hrootsL (coprimeKummerGalRestrictBaseChangeEquiv M L hld φ)
        (QuotientGroup.mk a) : Fˣ) : F) =
      ((coprimeKummerGalRestrictBaseChangeEquiv M L hld φ y : E) / (y : E)) := by
    simpa using h2
  rw [h2', coprimeKummerGalRestrictBaseChangeEquiv_apply M L hld φ y]
  rfl

/-- **Odd-degree base-change compatibility of the quadratic Kummer pairing**: for an odd-degree
extension `M / F` with enough square roots of unity in `F`, the `n = 2` Pontryagin Kummer pairing
on `M ⊔ L` over `M` agrees with the base Kummer pairing on `L = TauCeti.kummerField E 2 Δ` over
`F` along `coprimeKummerGalRestrictBaseChangeEquiv` and
`PaperLib.Algebra.rootsOfUnityMapEquiv F M 2`. -/
theorem kummerPairing_odd_baseChange_compat (M : IntermediateField F E) [HasEnoughRootsOfUnity F 2]
    {Δ : Subgroup Fˣ} [(powMonoidHom 2 : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ 2 = algebraMap F E a)
    (hodd : Odd (Module.finrank F M))
    (φ : Gal(↥(extendScalars (le_sup_left (a := M) (b := TauCeti.kummerField E 2 Δ)))/M))
    (a : Δ) :
    let L := TauCeti.kummerField E 2 Δ
    let ML := extendScalars (le_sup_left (a := M) (b := L))
    let ΔM : Subgroup Mˣ := Δ.map (Units.map (algebraMap F M).toMonoidHom)
    have : HasEnoughRootsOfUnity M 2 :=
      HasEnoughRootsOfUnity.of_injective (algebraMap F M).injective
    have hrootsL : ∀ b ∈ Δ, ∃ y : L, y ^ 2 = algebraMap F L b :=
      TauCeti.exists_pow_eq_kummerField hroots
    have hrootsM : ∀ b ∈ ΔM, ∃ y : ML, y ^ 2 = algebraMap M ML b := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨y, hy⟩ := hrootsL b hb
      refine ⟨⟨y.1, le_sup_right (a := M) (b := L) y.2⟩, Subtype.ext ?_⟩
      simpa using congrArg Subtype.val hy
    let aM : ΔM := ⟨Units.map (algebraMap F M).toMonoidHom a.1, ⟨a.1, a.2, rfl⟩⟩
    have hld : M.LinearDisjoint L :=
      coprimeKummer_linearDisjoint_splitting M Δ hodd.coprime_two_right
    kummerPairing hrootsM φ (QuotientGroup.mk aM) =
      PaperLib.Algebra.rootsOfUnityMapEquiv F M 2
        (kummerPairing hrootsL (coprimeKummerGalRestrictBaseChangeEquiv M L hld φ)
          (QuotientGroup.mk a)) :=
  coprimeKummer_kummerPairing_baseChange_compat M hroots hodd.coprime_two_right φ a

end BaseChangePairingCompat

end OddDegreeSquareStability

/-! ### 4. Direct-Product Decomposition of Galois Groups, Kummer Fields, and Pairings -/

section CoprimeProductDecomposition

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Direct-product Galois isomorphism for linearly disjoint extensions**: if `M / F` is normal,
`N / F` is finite Galois, and `M.LinearDisjoint N`, then restriction induces a canonical
multiplicative isomorphism `Gal(↥(M ⊔ N)/F) ≃* Gal(M/F) × Gal(N/F)`. -/
noncomputable def galoisSupProdMulEquiv (M N : IntermediateField F E) [Normal F M] [IsGalois F N]
    [FiniteDimensional F N] (hld : M.LinearDisjoint N) :
    Gal(↥(M ⊔ N)/F) ≃* Gal(M/F) × Gal(N/F) :=
  MulEquiv.ofBijective (IntermediateField.restrictNormalHomSupProd M N)
    ⟨IntermediateField.restrictNormalHomSupProd_injective M N, fun f ↦ by
      rw [← MonoidHom.mem_range,
        IntermediateField.mem_range_restrictNormalHomSupProd_iff_of_isGalois_right]
      intro x
      have hxbot : x.1 ∈ (⊥ : IntermediateField F E) := by
        rw [← hld.inf_eq_bot]
        exact x.2
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxbot
      have h1 : (⟨x.1, x.2.1⟩ : M) = algebraMap F M c := Subtype.ext hc.symm
      have h2 : (⟨x.1, x.2.2⟩ : N) = algebraMap F N c := Subtype.ext hc.symm
      rw [h1, h2, f.1.commutes, f.2.commutes]
      rfl⟩

/-- Definitional characterization of `galoisSupProdMulEquiv`. -/
theorem galoisSupProdMulEquiv_def (M N : IntermediateField F E) [Normal F M] [IsGalois F N]
    [FiniteDimensional F N] (hld : M.LinearDisjoint N) :
    (galoisSupProdMulEquiv M N hld : Gal(↥(M ⊔ N)/F) →* Gal(M/F) × Gal(N/F)) =
      IntermediateField.restrictNormalHomSupProd M N := by
  rfl

/-- Evaluation of `galoisSupProdMulEquiv` equals `IntermediateField.restrictNormalHomSupProd`. -/
theorem galoisSupProdMulEquiv_apply (M N : IntermediateField F E) [Normal F M] [IsGalois F N]
    [FiniteDimensional F N] (hld : M.LinearDisjoint N) (σ : Gal(↥(M ⊔ N)/F)) :
    galoisSupProdMulEquiv M N hld σ = IntermediateField.restrictNormalHomSupProd M N σ := by
  rfl

/-- Evaluation of the first component of `galoisSupProdMulEquiv M N hld σ` on `x : M`. -/
@[simp, grind =]
theorem galoisSupProdMulEquiv_fst_apply (M N : IntermediateField F E) [Normal F M] [IsGalois F N]
    [FiniteDimensional F N] (hld : M.LinearDisjoint N) (σ : Gal(↥(M ⊔ N)/F)) (x : M) :
    ((galoisSupProdMulEquiv M N hld σ).1 x : E) =
      (σ ⟨x.1, le_sup_left (a := M) (b := N) x.2⟩ : E) :=
  IntermediateField.restrictNormalHomSupProd_fst_apply M N σ x

/-- Evaluation of the second component of `galoisSupProdMulEquiv M N hld σ` on `x : N`. -/
@[simp, grind =]
theorem galoisSupProdMulEquiv_snd_apply (M N : IntermediateField F E) [Normal F M] [IsGalois F N]
    [FiniteDimensional F N] (hld : M.LinearDisjoint N) (σ : Gal(↥(M ⊔ N)/F)) (x : N) :
    ((galoisSupProdMulEquiv M N hld σ).2 x : E) =
      (σ ⟨x.1, le_sup_right (a := M) (b := N) x.2⟩ : E) :=
  IntermediateField.restrictNormalHomSupProd_snd_apply M N σ x

/-- Evaluation of `(galoisSupProdMulEquiv M N hld).symm (σ₁, σ₂)` on `x : M`. -/
@[simp, grind =]
theorem galoisSupProdMulEquiv_symm_apply_left (M N : IntermediateField F E) [Normal F M]
    [IsGalois F N] [FiniteDimensional F N] (hld : M.LinearDisjoint N)
    (σ₁ : Gal(M/F)) (σ₂ : Gal(N/F)) (x : M) :
    ((galoisSupProdMulEquiv M N hld).symm (σ₁, σ₂)
      ⟨x.1, le_sup_left (a := M) (b := N) x.2⟩ : E) = (σ₁ x : E) := by
  have h := galoisSupProdMulEquiv_fst_apply M N hld
    ((galoisSupProdMulEquiv M N hld).symm (σ₁, σ₂)) x
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- Evaluation of `(galoisSupProdMulEquiv M N hld).symm (σ₁, σ₂)` on `x : N`. -/
@[simp, grind =]
theorem galoisSupProdMulEquiv_symm_apply_right (M N : IntermediateField F E) [Normal F M]
    [IsGalois F N] [FiniteDimensional F N] (hld : M.LinearDisjoint N)
    (σ₁ : Gal(M/F)) (σ₂ : Gal(N/F)) (x : N) :
    ((galoisSupProdMulEquiv M N hld).symm (σ₁, σ₂)
      ⟨x.1, le_sup_right (a := M) (b := N) x.2⟩ : E) = (σ₂ x : E) := by
  have h := galoisSupProdMulEquiv_snd_apply M N hld
    ((galoisSupProdMulEquiv M N hld).symm (σ₁, σ₂)) x
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- **Direct-product Galois isomorphism for coprime-exponent Kummer fields**: when `gcd(m, n) = 1`,
`Gal((K(Δ₁^{1/m}) ⊔ K(Δ₂^{1/n}))/F) ≃* Gal(K(Δ₁^{1/m})/F) × Gal(K(Δ₂^{1/n})/F)`. -/
noncomputable def coprimeKummerGaloisProdMulEquiv {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ₁ Δ₂ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₂]
    (hcop : Nat.Coprime m n) :
    Gal(↥(TauCeti.kummerField E m Δ₁ ⊔ TauCeti.kummerField E n Δ₂)/F) ≃*
      Gal(TauCeti.kummerField E m Δ₁/F) × Gal(TauCeti.kummerField E n Δ₂/F) :=
  galoisSupProdMulEquiv (TauCeti.kummerField E m Δ₁) (TauCeti.kummerField E n Δ₂)
    (coprimeKummer_linearDisjoint_of_coprime_exponents Δ₁ Δ₂ hcop)

/-- Definitional characterization of `coprimeKummerGaloisProdMulEquiv`. -/
theorem coprimeKummerGaloisProdMulEquiv_def {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ₁ Δ₂ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₂]
    (hcop : Nat.Coprime m n) :
    coprimeKummerGaloisProdMulEquiv (E := E) Δ₁ Δ₂ hcop =
      galoisSupProdMulEquiv (TauCeti.kummerField E m Δ₁) (TauCeti.kummerField E n Δ₂)
        (coprimeKummer_linearDisjoint_of_coprime_exponents Δ₁ Δ₂ hcop) := by
  rfl

/-- Evaluation of `coprimeKummerGaloisProdMulEquiv` equals
`IntermediateField.restrictNormalHomSupProd`. -/
theorem coprimeKummerGaloisProdMulEquiv_apply {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ₁ Δ₂ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₂]
    (hcop : Nat.Coprime m n)
    (σ : Gal(↥(TauCeti.kummerField E m Δ₁ ⊔ TauCeti.kummerField E n Δ₂)/F)) :
    coprimeKummerGaloisProdMulEquiv (E := E) Δ₁ Δ₂ hcop σ =
      IntermediateField.restrictNormalHomSupProd
        (TauCeti.kummerField E m Δ₁) (TauCeti.kummerField E n Δ₂) σ := by
  rfl

/-- First-component evaluation of `coprimeKummerGaloisProdMulEquiv`. -/
@[simp, grind =]
theorem coprimeKummerGaloisProdMulEquiv_fst_apply {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ₁ Δ₂ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₂]
    (hcop : Nat.Coprime m n)
    (σ : Gal(↥(TauCeti.kummerField E m Δ₁ ⊔ TauCeti.kummerField E n Δ₂)/F))
    (x : TauCeti.kummerField E m Δ₁) :
    ((coprimeKummerGaloisProdMulEquiv (E := E) Δ₁ Δ₂ hcop σ).1 x : E) =
      (σ ⟨x.1, le_sup_left (a := TauCeti.kummerField E m Δ₁)
        (b := TauCeti.kummerField E n Δ₂) x.2⟩ : E) :=
  galoisSupProdMulEquiv_fst_apply _ _ _ σ x

/-- Second-component evaluation of `coprimeKummerGaloisProdMulEquiv`. -/
@[simp, grind =]
theorem coprimeKummerGaloisProdMulEquiv_snd_apply {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ₁ Δ₂ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ₂]
    (hcop : Nat.Coprime m n)
    (σ : Gal(↥(TauCeti.kummerField E m Δ₁ ⊔ TauCeti.kummerField E n Δ₂)/F))
    (x : TauCeti.kummerField E n Δ₂) :
    ((coprimeKummerGaloisProdMulEquiv (E := E) Δ₁ Δ₂ hcop σ).2 x : E) =
      (σ ⟨x.1, le_sup_right (a := TauCeti.kummerField E m Δ₁)
        (b := TauCeti.kummerField E n Δ₂) x.2⟩ : E) :=
  galoisSupProdMulEquiv_snd_apply _ _ _ σ x

/-- **Coprime-exponent Kummer field compositum law**: when `gcd(m, n) = 1` with `m, n ≠ 0`,
`K(Δ^{1/(m*n)}) = K(Δ^{1/m}) ⊔ K(Δ^{1/n})`. -/
theorem kummerField_mul_eq_sup_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (Δ : Subgroup Fˣ) :
    TauCeti.kummerField E (m * n) Δ =
      TauCeti.kummerField E m Δ ⊔ TauCeti.kummerField E n Δ := by
  apply le_antisymm
  · rw [TauCeti.kummerField_le_iff]
    intro a ha x hx
    have hmn0 : m * n ≠ 0 := mul_ne_zero (NeZero.ne m) (NeZero.ne n)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hmn0] at hx
      exact a.ne_zero ((algebraMap F E).injective (by simpa using hx.symm))
    have hy1 : x ^ n ∈ TauCeti.kummerField E m Δ :=
      TauCeti.mem_kummerField_of_pow_eq ha (by rw [← pow_mul, mul_comm, hx])
    have hy2 : x ^ m ∈ TauCeti.kummerField E n Δ :=
      TauCeti.mem_kummerField_of_pow_eq ha (by rw [← pow_mul, hx])
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      have h := Nat.gcd_eq_gcd_ab m n
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    have hx_eq : x = (x ^ m) ^ (Nat.gcdA m n) * (x ^ n) ^ (Nat.gcdB m n) := by
      rw [← zpow_natCast x m, ← zpow_natCast x n, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx0, hbez,
        zpow_one]
    rw [hx_eq]
    exact mul_mem
      (zpow_mem (le_sup_right (a := TauCeti.kummerField E m Δ)
        (b := TauCeti.kummerField E n Δ) hy2) _)
      (zpow_mem (le_sup_left (a := TauCeti.kummerField E m Δ)
        (b := TauCeti.kummerField E n Δ) hy1) _)
  · exact sup_le (PaperLib.IntermediateField.kummerField_le_of_dvd (dvd_mul_right m n) Δ)
      (PaperLib.IntermediateField.kummerField_le_of_dvd (dvd_mul_left n m) Δ)

/-- Canonical Galois direct-product isomorphism `Gal(K(Δ^{1/(m*n)})/F) ≃* Gal(K(Δ^{1/m})/F) ×
Gal(K(Δ^{1/n})/F)` for coprime exponents `gcd(m, n) = 1`. -/
noncomputable def coprimeKummerGaloisMulProdEquiv {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hcop : Nat.Coprime m n) :
    Gal(TauCeti.kummerField E (m * n) Δ/F) ≃*
      Gal(TauCeti.kummerField E m Δ/F) × Gal(TauCeti.kummerField E n Δ/F) :=
  (AlgEquiv.autCongr (IntermediateField.equivOfEq
    (kummerField_mul_eq_sup_of_coprime (E := E) hcop Δ))).trans
    (coprimeKummerGaloisProdMulEquiv (E := E) Δ Δ hcop)

/-- Definitional characterization of `coprimeKummerGaloisMulProdEquiv`. -/
theorem coprimeKummerGaloisMulProdEquiv_def {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hcop : Nat.Coprime m n) :
    coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop =
      (AlgEquiv.autCongr (IntermediateField.equivOfEq
        (kummerField_mul_eq_sup_of_coprime (E := E) hcop Δ))).trans
        (coprimeKummerGaloisProdMulEquiv (E := E) Δ Δ hcop) := by
  rfl

/-- First-component evaluation of `coprimeKummerGaloisMulProdEquiv`. -/
@[simp, grind =]
theorem coprimeKummerGaloisMulProdEquiv_fst_apply {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hcop : Nat.Coprime m n)
    (σ : Gal(TauCeti.kummerField E (m * n) Δ/F))
    (x : TauCeti.kummerField E m Δ) :
    ((coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop σ).1 x : E) =
      (σ ⟨x.1, PaperLib.IntermediateField.kummerField_le_of_dvd (dvd_mul_right m n) Δ x.2⟩ :
        E) := by
  change ((coprimeKummerGaloisProdMulEquiv (E := E) Δ Δ hcop _).1 x : E) = _
  rw [coprimeKummerGaloisProdMulEquiv_fst_apply]
  rfl

/-- Second-component evaluation of `coprimeKummerGaloisMulProdEquiv`. -/
@[simp, grind =]
theorem coprimeKummerGaloisMulProdEquiv_snd_apply {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (Δ : Subgroup Fˣ)
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hcop : Nat.Coprime m n)
    (σ : Gal(TauCeti.kummerField E (m * n) Δ/F))
    (x : TauCeti.kummerField E n Δ) :
    ((coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop σ).2 x : E) =
      (σ ⟨x.1, PaperLib.IntermediateField.kummerField_le_of_dvd (dvd_mul_left n m) Δ x.2⟩ :
        E) := by
  change ((coprimeKummerGaloisProdMulEquiv (E := E) Δ Δ hcop _).2 x : E) = _
  rw [coprimeKummerGaloisProdMulEquiv_snd_apply]
  rfl

private theorem algebraMap_kummerField_kummerPairing_eq_div {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity F n] {Δ : Subgroup Fˣ}
    (hroots : ∀ b ∈ Δ, ∃ y : TauCeti.kummerField E n Δ,
      y ^ n = algebraMap F (TauCeti.kummerField E n Δ) b)
    (σ : Gal(TauCeti.kummerField E n Δ/F)) {a : Δ} {y : TauCeti.kummerField E n Δ}
    (hy : y ^ n = algebraMap F (TauCeti.kummerField E n Δ) (a : Fˣ)) :
    algebraMap F E ((kummerPairing hroots σ (QuotientGroup.mk a) : Fˣ) : F) =
      (σ y : E) / (y : E) := by
  simpa using congrArg Subtype.val (kummerPairing_apply_of_pow_eq hroots σ hy)

/-- **Direct-product decomposition of the Kummer pairing for coprime exponents**: when
`gcd(m, n) = 1` and every `a ∈ Δ` admits an `(m * n)`-th root in `E`, decomposing the `(m * n)`-th
root of unity via `PaperLib.rootsOfUnity.powProdMulEquivOfCoprime` matches the `(m * n)`-Kummer
pairing on `Gal(K(Δ^{1/(m*n)})/F)` with the product of the `m`-Kummer pairing on
`Gal(K(Δ^{1/m})/F)` and the `n`-Kummer pairing on `Gal(K(Δ^{1/n})/F)` under
`coprimeKummerGaloisMulProdEquiv`. -/
theorem kummerPairing_coprime_prod_compat {m n : ℕ} [NeZero m] [NeZero n]
    [HasEnoughRootsOfUnity F m] [HasEnoughRootsOfUnity F n]
    (hcop : Nat.Coprime m n) {Δ : Subgroup Fˣ}
    [(powMonoidHom m : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    [(powMonoidHom n : Fˣ →* Fˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ (m * n) = algebraMap F E a)
    (σ : Gal(TauCeti.kummerField E (m * n) Δ/F)) (a : Δ) :
    have : HasEnoughRootsOfUnity F (m * n) :=
      PaperLib.HasEnoughRootsOfUnity.mul_of_coprime hcop
    have hroots_mn :
        ∀ b ∈ Δ, ∃ y : TauCeti.kummerField E (m * n) Δ,
          y ^ (m * n) = algebraMap F (TauCeti.kummerField E (m * n) Δ) b :=
      TauCeti.exists_pow_eq_kummerField hroots
    have hroots_m :
        ∀ b ∈ Δ, ∃ y : TauCeti.kummerField E m Δ,
          y ^ m = algebraMap F (TauCeti.kummerField E m Δ) b :=
      TauCeti.exists_pow_eq_kummerField fun b hb ↦ by
        obtain ⟨x, hx⟩ := hroots b hb
        exact ⟨x ^ n, by rw [← pow_mul, mul_comm, hx]⟩
    have hroots_n :
        ∀ b ∈ Δ, ∃ y : TauCeti.kummerField E n Δ,
          y ^ n = algebraMap F (TauCeti.kummerField E n Δ) b :=
      TauCeti.exists_pow_eq_kummerField fun b hb ↦ by
        obtain ⟨x, hx⟩ := hroots b hb
        exact ⟨x ^ m, by rw [← pow_mul, hx]⟩
    PaperLib.rootsOfUnity.powProdMulEquivOfCoprime hcop
        (kummerPairing hroots_mn σ (QuotientGroup.mk a)) =
      (kummerPairing hroots_m (coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop σ).1
          (QuotientGroup.mk a),
        kummerPairing hroots_n (coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop σ).2
          (QuotientGroup.mk a)) := by
  intro _ hroots_mn hroots_m hroots_n
  -- Step 1: Extract an `(m * n)`-th root `x` of `a` and split it into `m`-th and `n`-th roots.
  obtain ⟨x, hx⟩ := hroots_mn a.1 a.2
  let xE : E := x
  have hxE : xE ^ (m * n) = algebraMap F E (a.1 : F) := by
    simpa [xE] using congrArg Subtype.val hx
  have hxE_nm : (xE ^ n) ^ m = algebraMap F E (a.1 : F) := by
    rw [← pow_mul, mul_comm, hxE]
  have hxE_mn : (xE ^ m) ^ n = algebraMap F E (a.1 : F) := by
    rw [← pow_mul, hxE]
  let y₁ : TauCeti.kummerField E m Δ :=
    ⟨xE ^ n, TauCeti.mem_kummerField_of_pow_eq a.2 hxE_nm⟩
  have hy₁ : y₁ ^ m = algebraMap F (TauCeti.kummerField E m Δ) (a.1 : F) :=
    Subtype.ext hxE_nm
  let y₂ : TauCeti.kummerField E n Δ :=
    ⟨xE ^ m, TauCeti.mem_kummerField_of_pow_eq a.2 hxE_mn⟩
  have hy₂ : y₂ ^ n = algebraMap F (TauCeti.kummerField E n Δ) (a.1 : F) :=
    Subtype.ext hxE_mn
  -- Step 2: Evaluate all three Kummer pairings inside `E` via the Galois ratio formula.
  have hratio_mn := algebraMap_kummerField_kummerPairing_eq_div hroots_mn σ hx
  have hratio_m := algebraMap_kummerField_kummerPairing_eq_div hroots_m
    (coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop σ).1 hy₁
  have hratio_n := algebraMap_kummerField_kummerPairing_eq_div hroots_n
    (coprimeKummerGaloisMulProdEquiv (E := E) Δ hcop σ).2 hy₂
  -- Step 3: Compare both factors of `PaperLib.rootsOfUnity.powProdMulEquivOfCoprime` inside `E`.
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · apply (algebraMap F E).injective
    rw [PaperLib.rootsOfUnity.coe_powProdMulEquivOfCoprime_fst, Units.val_pow_eq_pow_val,
      map_pow, hratio_mn, hratio_m, coprimeKummerGaloisMulProdEquiv_fst_apply]
    have hxpow : (⟨(x : E) ^ n,
        PaperLib.IntermediateField.kummerField_le_of_dvd (dvd_mul_right m n) Δ y₁.2⟩ :
        TauCeti.kummerField E (m * n) Δ) = x ^ n := Subtype.ext rfl
    rw [hxpow, map_pow, div_pow]
    rfl
  · apply (algebraMap F E).injective
    rw [PaperLib.rootsOfUnity.coe_powProdMulEquivOfCoprime_snd, Units.val_pow_eq_pow_val,
      map_pow, hratio_mn, hratio_n, coprimeKummerGaloisMulProdEquiv_snd_apply]
    have hxpow : (⟨(x : E) ^ m,
        PaperLib.IntermediateField.kummerField_le_of_dvd (dvd_mul_left n m) Δ y₂.2⟩ :
        TauCeti.kummerField E (m * n) Δ) = x ^ m := Subtype.ext rfl
    rw [hxpow, map_pow, div_pow]
    rfl

end CoprimeProductDecomposition

/-! ### 5. Non-Vacuity and Sharpness Examples over `ℚ` -/

section Examples

private theorem rat_pow_ne_prime {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (q : ℚ) :
    q ^ d ≠ (p : ℚ) := by
  intro hq
  have hnum : (q.num : ℚ) ^ d = (p : ℚ) * (q.den : ℚ) ^ d := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ d = (p : ℚ) := by rwa [Rat.num_div_den]
    rw [div_pow] at h1
    have hden0 : ((q.den : ℚ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr q.den_nz)
    exact (div_eq_iff hden0).mp h1
  have hint : q.num ^ d = (p : ℤ) * (q.den : ℤ) ^ d := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ d = p * q.den ^ d := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hpdvd_num : p ∣ q.num.natAbs := hp.dvd_of_dvd_pow ⟨q.den ^ d, hnat⟩
  obtain ⟨k, hk⟩ := hpdvd_num
  have hpdvd_den_pow : p ∣ q.den ^ d := by
    have h1 : p ^ d * k ^ d = p * q.den ^ d := by
      rw [← mul_pow, ← hk, hnat]
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have h2 : p * (p ^ (d - 1) * k ^ d) = p * q.den ^ d := by
      calc p * (p ^ (d - 1) * k ^ d)
          = (p ^ (d - 1) * p) * k ^ d := by ring
        _ = p ^ ((d - 1) + 1) * k ^ d := by rw [pow_succ]
        _ = p ^ d * k ^ d := by rw [← hd1]
        _ = p * q.den ^ d := h1
    have h3 : p ^ (d - 1) * k ^ d = q.den ^ d := Nat.eq_of_mul_eq_mul_left hp.pos h2
    have hpdvd_pow : p ∣ p ^ (d - 1) := dvd_pow_self p (by omega)
    exact h3 ▸ dvd_mul_of_dvd_left hpdvd_pow _
  have hpdvd_den : p ∣ q.den := hp.dvd_of_dvd_pow hpdvd_den_pow
  exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ hpdvd_den)

private theorem irreducible_X_pow_prime_sub_prime_rat {p l : ℕ} (hp : p.Prime) (hl : l.Prime) :
    Irreducible (X ^ l - C (p : ℚ)) := by
  rw [Polynomial.irreducible_X_pow_sub_C_iff_forall_dvd hl.ne_zero]
  refine ⟨fun d hdl hd1 b ↦ ?_, fun h4 ↦ ?_⟩
  · have hd : d = l := (hl.eq_one_or_self_of_dvd d hdl).resolve_left hd1
    subst hd
    exact rat_pow_ne_prime hp hl.two_le b
  · have h2dvd : 2 ∣ l := dvd_trans (by decide : 2 ∣ 4) h4
    have hl2 : l = 2 := ((hl.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by decide)).symm
    subst hl2
    norm_num at h4

private theorem exists_prime_root_minpoly_finrank_rat {p l : ℕ} (hp : p.Prime) (hl : l.Prime) :
    ∃ α : AlgebraicClosure ℚ,
      α ^ l = algebraMap ℚ (AlgebraicClosure ℚ) p ∧
        Irreducible (X ^ l - C (p : ℚ)) ∧
        minpoly ℚ α = X ^ l - C (p : ℚ) ∧
        Module.finrank ℚ ℚ⟮α⟯ = l := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hdeg : (X ^ l - C (p : ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hl.pos]
    exact Nat.cast_ne_zero.mpr hl.ne_zero
  obtain ⟨α, hαroot⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) _ hdeg
  have hα : α ^ l = algebraMap ℚ (AlgebraicClosure ℚ) p := sub_eq_zero.mp (by simpa using hαroot)
  have hirr : Irreducible (X ^ l - C (p : ℚ)) := irreducible_X_pow_prime_sub_prime_rat hp hl
  have hmin : minpoly ℚ α = X ^ l - C (p : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα])
      (Polynomial.monic_X_pow_sub_C (p : ℚ) hl.ne_zero)).symm
  have hfin : Module.finrank ℚ ℚ⟮α⟯ = l := by
    rw [IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_algebraMap hα), hmin,
      Polynomial.natDegree_X_pow_sub_C]
  exact ⟨α, hα, hirr, hmin, hfin⟩

private theorem isFiniteRelIndex_pow_zpowers {G : Type*} [CommGroup G] (u : G) {n : ℕ}
    (hn : n ≠ 0) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex (Subgroup.zpowers u) := by
  have hfg : (Subgroup.zpowers u).FG :=
    (Subgroup.fg_iff _).mpr ⟨{u}, (Subgroup.zpowers_eq_closure u).symm, Set.finite_singleton u⟩
  have := Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg hfg hn
  have hle : (Subgroup.zpowers u).map (powMonoidHom n : G →* G) ≤
      (powMonoidHom n : G →* G).range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  exact Subgroup.isFiniteRelIndex_of_le_left (Subgroup.zpowers u) hle

-- Non-vacuity example over `ℚ`: `M = ℚ(∛2)` is linearly disjoint from `L = ℚ(√5)`, preserves
-- `X ^ 2 - 5` and non-squareness of `5`, has compositum degree `6`, and gives injective
-- `squareClassMap`.
example :
    let u5 : ℚˣ := Units.mk0 (5 : ℚ) (by norm_num)
    let Δ5 : Subgroup ℚˣ := Subgroup.zpowers u5
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ5
    ∃ (α β : AlgebraicClosure ℚ),
      α ^ 3 = algebraMap ℚ (AlgebraicClosure ℚ) 2 ∧
      β ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 5 ∧
      let M : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮α⟯
      Module.finrank ℚ M = 3 ∧
      M.LinearDisjoint L ∧
      ¬ IsSquare (algebraMap ℚ M 5) ∧
      Irreducible (X ^ 2 - C (algebraMap ℚ M 5)) ∧
      minpoly M β = (minpoly ℚ β).map (algebraMap ℚ M) ∧
      (minpoly M β).natDegree = 2 ∧
      Function.Injective ((algebraMap ℚ M).squareClassMap) ∧
      Module.finrank ℚ ↥(M ⊔ L) = 6 := by
  intro u5 Δ5 L
  obtain ⟨α, hα, -, -, hfinM⟩ :=
    exists_prime_root_minpoly_finrank_rat Nat.prime_two (by decide : Nat.Prime 3)
  obtain ⟨β, hβ, hirr5, hminβ, -⟩ :=
    exists_prime_root_minpoly_finrank_rat (by decide : Nat.Prime 5) Nat.prime_two
  have hα' : α ^ 3 = algebraMap ℚ (AlgebraicClosure ℚ) 2 := by simpa using hα
  have hβ' : β ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 5 := by simpa using hβ
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮α⟯
  have hoddM : Odd (Module.finrank ℚ M) := hfinM ▸ ⟨1, rfl⟩
  have hcopM : Nat.Coprime (Module.finrank ℚ M) 2 := by rw [hfinM]; decide
  have : HasEnoughRootsOfUnity ℚ 2 := PaperLib.HasEnoughRootsOfUnity.of_neZero_two
  have : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ5 :=
    isFiniteRelIndex_pow_zpowers u5 two_ne_zero
  have hld : M.LinearDisjoint L := coprimeKummer_linearDisjoint_splitting M Δ5 hcopM
  have hnsq5 : ¬ IsSquare (5 : ℚ) := fun ⟨c, hc⟩ ↦
    rat_pow_ne_prime (by decide : Nat.Prime 5) le_rfl c (by rw [sq, ← hc]; norm_num)
  have hnsq5M : ¬ IsSquare (algebraMap ℚ M 5) :=
    mt (isSquare_algebraMap_iff_of_odd_finrank hoddM 5).mp hnsq5
  have hirr5M : Irreducible (X ^ 2 - C (algebraMap ℚ M 5)) :=
    coprimeKummer_irreducible_X_pow_sub_C_baseChange (a := u5) (by simpa [u5] using hirr5) hcopM
  have hpres := coprimeKummer_minpoly_preservation M (n := 2) (a := u5) hβ' hcopM
  have hfinL : Module.finrank ℚ L = 2 := by
    have hL_eq : L = ℚ⟮β⟯ := by
      apply le_antisymm
      · rw [TauCeti.kummerField_le_iff]
        intro a ha x hx
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
        have hβ0 : β ≠ 0 := by
          rintro rfl
          exact (by norm_num : (5 : ℚ) ≠ 0) ((algebraMap ℚ (AlgebraicClosure ℚ)).injective
            (by simpa using hβ'.symm))
        have hβm0 : β ^ m ≠ 0 := zpow_ne_zero m hβ0
        have hx' : (x / β ^ m) ^ 2 = 1 := by
          rw [div_pow, hx, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hβ',
            ← map_zpow₀, Units.val_zpow_eq_zpow_val]
          exact div_self (map_ne_zero_of_mem_nonZeroDivisors _
            (algebraMap ℚ (AlgebraicClosure ℚ)).injective
            (mem_nonZeroDivisors_of_ne_zero (zpow_ne_zero m (by norm_num : (5 : ℚ) ≠ 0))))
        have hmem_pow : β ^ m ∈ ℚ⟮β⟯ := zpow_mem (mem_adjoin_simple_self ℚ β) m
        rcases sq_eq_one_iff.mp hx' with h1 | h1
        · exact ((div_eq_one_iff_eq hβm0).mp h1) ▸ hmem_pow
        · have hx_eq : x = -(β ^ m) := by
            have := (div_eq_iff hβm0).mp h1
            simpa using this
          exact hx_eq ▸ neg_mem hmem_pow
      · rw [adjoin_simple_le_iff]
        exact TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u5) hβ'
    rw [hL_eq, IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_algebraMap hβ'), hminβ,
      Polynomial.natDegree_X_pow_sub_C]
  have hfinSup : Module.finrank ℚ ↥(M ⊔ L) = 6 := by
    rw [coprimeKummer_finrank_sup_kummerField M Δ5 hcopM, hfinM, hfinL]
  refine ⟨α, β, hα', hβ', hfinM, hld, hnsq5M, hirr5M, hpres.1, ?_,
    squareClassMap_injective_of_odd_finrank hoddM, hfinSup⟩
  rw [hpres.2.1, hminβ, Polynomial.natDegree_X_pow_sub_C]

-- Sharpness example over `ℚ`: even degree `[ℚ(√2) : ℚ] = 2` fails square-class stability and
-- linear disjointness from `TauCeti.kummerField (AlgebraicClosure ℚ) 2 ⟨2⟩`.
example :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let Δ2 : Subgroup ℚˣ := Subgroup.zpowers u2
    let K2 : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ2
    ∃ γ : AlgebraicClosure ℚ,
      γ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 ∧
      let E₂ : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮γ⟯
      Module.finrank ℚ E₂ = 2 ∧
      ¬ Odd (Module.finrank ℚ E₂) ∧
      ¬ IsSquare (2 : ℚ) ∧
      IsSquare (algebraMap ℚ E₂ 2) ∧
      ¬ Function.Injective ((algebraMap ℚ E₂).squareClassMap) ∧
      ¬ E₂.LinearDisjoint K2 := by
  intro u2 Δ2 K2
  obtain ⟨γ, hγ, -, -, hfinE₂⟩ :=
    exists_prime_root_minpoly_finrank_rat Nat.prime_two Nat.prime_two
  have hγ' : γ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 := by simpa using hγ
  let E₂ : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮γ⟯
  have hfinE₂' : Module.finrank ℚ E₂ = 2 := hfinE₂
  have hnot_odd : ¬ Odd (Module.finrank ℚ E₂) := by rw [hfinE₂']; decide
  have hnsq2 : ¬ IsSquare (2 : ℚ) := fun ⟨c, hc⟩ ↦
    rat_pow_ne_prime Nat.prime_two le_rfl c (by rw [sq, ← hc]; norm_num)
  have hsq2E₂ : IsSquare (algebraMap ℚ E₂ 2) :=
    ⟨⟨γ, mem_adjoin_simple_self ℚ γ⟩, Subtype.ext (by
      change algebraMap ℚ (AlgebraicClosure ℚ) 2 = γ * γ
      rw [← sq, hγ'])⟩
  have hnot_inj : ¬ Function.Injective ((algebraMap ℚ E₂).squareClassMap) := by
    intro hinj
    have h0 : (algebraMap ℚ E₂).squareClassMap (TauCeti.squareClass u2) =
        (algebraMap ℚ E₂).squareClassMap (0 : TauCeti.SquareClassGroup ℚ) := by
      rw [map_zero, RingHom.squareClassMap_apply, TauCeti.squareClass_eq_zero_iff]
      obtain ⟨c, hc⟩ := hsq2E₂
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hc
        exact (by norm_num : (2 : ℚ) ≠ 0) ((algebraMap ℚ E₂).injective (by simp at hc))
      exact ⟨Units.mk0 c hc0, Units.ext hc⟩
    obtain ⟨v, hv⟩ := (TauCeti.squareClass_eq_zero_iff u2).mp (hinj h0)
    exact hnsq2 ⟨(v : ℚ), congrArg Units.val hv⟩
  have hnot_ld : ¬ E₂.LinearDisjoint K2 := by
    intro hld
    have hle : E₂ ≤ K2 := by
      rw [adjoin_simple_le_iff]
      exact TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u2) hγ'
    have h1 : Module.finrank ℚ E₂ = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr (by
        have := hld.inf_eq_bot
        rwa [inf_eq_left.mpr hle] at this)
    omega
  exact ⟨γ, hγ', hfinE₂', hnot_odd, hnsq2, hsq2E₂, hnot_inj, hnot_ld⟩

-- Coprime-exponent `gcd(2, 3) = 1` specialization over `AlgebraicClosure ℚ`.
example (Δ : Subgroup ℚˣ) :
    TauCeti.kummerField (AlgebraicClosure ℚ) 6 Δ =
      TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ ⊔
        TauCeti.kummerField (AlgebraicClosure ℚ) 3 Δ ∧
      Nonempty (rootsOfUnity 6 (AlgebraicClosure ℚ) ≃*
        rootsOfUnity 2 (AlgebraicClosure ℚ) × rootsOfUnity 3 (AlgebraicClosure ℚ)) :=
  ⟨kummerField_mul_eq_sup_of_coprime (m := 2) (n := 3) (by decide) Δ,
    ⟨PaperLib.rootsOfUnity.powProdMulEquivOfCoprime (m := 2) (n := 3) (by decide)⟩⟩

end Examples

end PaperLib.FieldTheory.SplittingField
