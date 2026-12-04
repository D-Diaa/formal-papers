/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import PaperLib.NumberTheory.Iwasawa.UnramifiedUnits

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring

/-!
# Affine Étale Kummer Acyclicity, Picard/Brauer Vanishing, and $S$-Integer Instantiation

Following A. Grothendieck (*Le groupe de Brauer* I–III, Dix Exposés sur la Cohomologie des
Schémas, North-Holland, 1968), J. S. Milne (*Étale Cohomology*, Princeton Univ. Press, 1980,
Ch. III, §4), and C. Soulé (*Invent. Math.* **55** (1979), 251–295, §II.2), this module develops
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Terminal Object and Degree-Zero Small Étale Cohomology**:
   identifies the terminal object `etaleId S` of `S.Etale`, establishes the canonical additive
   isomorphisms `h0GmEquiv : H^0(S_ét, 𝔾_m) ≃+ Additive Γ(S, ⊤)ˣ` and
   `h0MuEquiv : H^0(S_ét, μ_n) ≃+ Additive (rootsOfUnity n Γ(S, ⊤))`, and proves that the
   induced endomorphism `Sheaf.H.map (etalePowHom S n) q` on `H^q(S_ét, 𝔾_m)` coincides with
   scalar multiplication `n • ·` in every degree `q`.
2. **Affine Spectra `Spec R` and Global Unit Surjectivity**:
   transports `H^0(Spec R, 𝔾_m)` along `Scheme.ΓSpecIso` to `Additive Rˣ` (`h0GmSpecEquiv`) and
   proves that surjectivity of `u ↦ u ^ (ℓ ^ m)` on `Rˣ` implies surjectivity of
   `Sheaf.H.map (etalePowHom (specScheme R) (ℓ ^ m)) 0` (`surjective_h0_etalePowHom_spec`).
3. **Kummer Acyclicity in Degrees 1 and 2**:
   extracts the exactness statements `exact_kummerSpec_deg01`, `exact_kummerSpec_deg1_conn`,
   `exact_kummerSpec_deg1_gm`, and `exact_kummerSpec_deg2_gm` for `Spec R`, and proves vanishing
   of `H^1_{ét}(Spec R, μ_{ℓ^m})` (`subsingleton_h1_mu_spec_of_kummerAcyclic`) and
   `H^2_{ét}(Spec R, μ_{ℓ^m})` (`subsingleton_h2_mu_spec_of_kummerAcyclic`) from unit
   `ℓ^m`-divisibility, trivial `ℓ^m`-torsion in `H^1(Spec R, 𝔾_m)`, `ℓ^m`-divisibility of
   `H^1(Spec R, 𝔾_m)`, and trivial `ℓ^m`-torsion in `H^2(Spec R, 𝔾_m)`.
4. **Modulus-Reduction Compatibility**:
   constructs the short-complex morphism `etaleKummerReduceHom` for `n ∣ m` and proves
   compatibility of `etaleMuReduce` with the Kummer connecting homomorphism
   (`map_etaleMuReduce_kummerDelta`).
5. **Geometric Points and Arithmetic $S$-Integer Instantiation**:
   proves higher étale cohomology vanishing on `Spec Ω` for any separably closed field `Ω`
   (`subsingleton_h_succ_of_isSepClosed`), yielding unconditional non-degenerate joint-hypothesis
   witnesses over algebraically closed fields (`subsingleton_h1_and_h2_mu_of_isAlgClosed`), and
   constructs the subring `sClosureIntegers F S` of $S$-integers in the maximal $S$-ramified
   extension $F_S$, proving unconditional `H^0` power-map surjectivity whenever `S ⊇ S_ℓ`
   (`surjective_h0_etalePowHom_spec_sClosureIntegers`).

## Main definitions

* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.etaleId`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.specScheme`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.h0GmSpecEquiv`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.h0MuSpecEquiv`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.etaleKummerReduceHom`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.sClosureIntegers`

## Main results

* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.h_map_etalePowHom_apply`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.surjective_h0_etalePowHom_spec`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.subsingleton_h1_mu_spec_of_kummerAcyclic`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.subsingleton_h2_mu_spec_of_kummerAcyclic`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.map_etaleMuReduce_kummerDelta`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.subsingleton_h_succ_of_isSepClosed`
* `PaperLib.NumberTheory.Iwasawa.DedekindEtalePic.surjective_h0_etalePowHom_spec_sClosureIntegers`

## References

* A. Grothendieck, *Le groupe de Brauer I, II, III*, in *Dix Exposés sur la Cohomologie des
  Schémas*, North-Holland, 1968, pp. 46–188.
* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series **33**, Princeton Univ. Press,
  1980, Ch. III, §4.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295, §II.2.

## Tags

étale cohomology, Kummer sequence, Picard group, Brauer group, Dedekind domain, Iwasawa theory
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open scoped NumberField

namespace PaperLib.NumberTheory.Iwasawa.DedekindEtalePic

universe u w

/-! ### 1. Terminal Object of the Small Étale Site and Degree-Zero Cohomology -/

section SmallEtaleGlobalSections

variable (S : Scheme.{u})

/-- The identity morphism `𝟙 S : S ⟶ S` as an object of the small étale site `S.Etale`
(`\label{def:dep-etale-id}`). -/
@[expose] def etaleId : S.Etale :=
  Etale.mk (𝟙 S)

/-- Underlying scheme of `etaleId S` is `S` (`\label{def:dep-etale-id}`). -/
@[simp]
lemma etaleId_left : (etaleId S).left = S := rfl

/-- `etaleId S` is a terminal object of the small étale site `S.Etale`
(`\label{lem:dep-etale-id-terminal}`). -/
def isTerminalEtaleId : Limits.IsTerminal (etaleId S) :=
  Limits.IsTerminal.ofUniqueHom
    (fun U ↦ (Etale.forgetFullyFaithful S).preimage
      (Over.homMk U.hom (Category.comp_id U.hom)))
    (fun U m ↦ by
      apply (Etale.forgetFullyFaithful S).map_injective
      rw [(Etale.forgetFullyFaithful S).map_preimage]
      ext
      change ((Etale.forget S).map m).left = U.hom
      rw [← Category.comp_id ((Etale.forget S).map m).left]
      exact Over.w ((Etale.forget S).map m))

/-- The small étale `n`-th power endomorphism `etalePowHom S n` equals `n • 𝟙 (gmEtaleSheaf S)`
in the additive category of abelian sheaves (`\label{lem:dep-pow-nsmul}`). -/
theorem etalePowHom_eq_nsmul (n : ℕ) :
    etalePowHom S n = n • 𝟙 (gmEtaleSheaf S) := by
  ext U u
  rcases U with ⟨U⟩
  let u' : Additive Γ(U.left, ⊤)ˣ := u
  change (etalePowHom S n).hom.app (op U) u' =
    ((sheafToPresheaf _ _).map (n • 𝟙 (gmEtaleSheaf S))).app (op U) u'
  rw [etalePowHom_app_apply]
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, CategoryTheory.Functor.map_zero]
    rfl
  | succ k ih =>
    rw [succ_nsmul, CategoryTheory.Functor.map_add, NatTrans.app_add]
    change Additive.ofMul (u'.toMul ^ (k + 1)) =
      (((sheafToPresheaf _ _).map (k • 𝟙 (gmEtaleSheaf S))).app (op U) u') +
      (((sheafToPresheaf _ _).map (𝟙 (gmEtaleSheaf S))).app (op U) u')
    rw [← ih, pow_succ]
    rfl

/-- In every cohomological degree `q`, the map on `H^q_{ét}(S, 𝔾_m)` induced by `etalePowHom S n`
is scalar multiplication by `n` (`\label{thm:dep-h-map-pow}`). -/
@[simp]
theorem h_map_etalePowHom_apply
    [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    (n q : ℕ) (x : Sheaf.H (gmEtaleSheaf S) q) :
    Sheaf.H.map (etalePowHom S n) q x = n • x := by
  rw [etalePowHom_eq_nsmul]
  induction n with
  | zero =>
    rw [zero_smul, zero_smul]
    have h0 : Sheaf.H.map (0 : gmEtaleSheaf S ⟶ gmEtaleSheaf S) q x +
        Sheaf.H.map (0 : gmEtaleSheaf S ⟶ gmEtaleSheaf S) q x =
        Sheaf.H.map (0 : gmEtaleSheaf S ⟶ gmEtaleSheaf S) q x := by
      rw [← Sheaf.H.map_add_apply, add_zero]
    exact add_left_cancel (h0.trans (add_zero _).symm)
  | succ k ih =>
    rw [succ_nsmul, Sheaf.H.map_add_apply, ih, Sheaf.H.map_id_apply, succ_nsmul]

/-- Canonical additive isomorphism `H^0_{ét}(S, 𝔾_m) ≃+ Additive Γ(S, ⊤)ˣ`
(`\label{def:dep-h0-equiv}`). -/
def h0GmEquiv [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})] :
    Sheaf.H (gmEtaleSheaf S) 0 ≃+ Additive Γ(S, ⊤)ˣ :=
  Sheaf.H.equiv₀ (gmEtaleSheaf S) (isTerminalEtaleId S)

/-- Canonical additive isomorphism `H^0_{ét}(S, μ_n) ≃+ Additive (rootsOfUnity n Γ(S, ⊤))`
(`\label{def:dep-h0-equiv}`). -/
def h0MuEquiv [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})] (n : ℕ) :
    Sheaf.H (muEtaleSheaf S n) 0 ≃+ Additive (rootsOfUnity n Γ(S, ⊤)) :=
  Sheaf.H.equiv₀ (muEtaleSheaf S n) (isTerminalEtaleId S)

/-- Naturality of `h0GmEquiv` with respect to the `n`-th power map `etalePowHom S n`
(`\label{lem:dep-h0-nat}`). -/
theorem h0GmEquiv_map_etalePowHom
    [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    (n : ℕ) (x : Sheaf.H (gmEtaleSheaf S) 0) :
    h0GmEquiv S (Sheaf.H.map (etalePowHom S n) 0 x) =
      Additive.ofMul ((h0GmEquiv S x).toMul ^ n) := by
  have hnat := Sheaf.H.equiv₀_naturality (isTerminalEtaleId S) (etalePowHom S n) x
  exact hnat.symm.trans (etalePowHom_app_apply S n (etaleId S) (h0GmEquiv S x))

/-- Naturality of `h0MuEquiv` and `h0GmEquiv` with respect to `etaleMuToGm S n`
(`\label{lem:dep-h0-nat}`). -/
@[simp]
theorem h0MuEquiv_map_etaleMuToGm
    [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    (n : ℕ) (x : Sheaf.H (muEtaleSheaf S n) 0) :
    h0GmEquiv S (Sheaf.H.map (etaleMuToGm S n) 0 x) =
      Additive.ofMul ((h0MuEquiv S n x).toMul : Γ(S, ⊤)ˣ) := by
  have hnat := Sheaf.H.equiv₀_naturality (isTerminalEtaleId S) (etaleMuToGm S n) x
  exact hnat.symm.trans (etaleMuToGm_app_apply S n (etaleId S) (h0MuEquiv S n x))

end SmallEtaleGlobalSections

/-! ### 2. Affine Spectra `Spec R`, Global Units, and Kummer Exactness -/

section AffineSpecKummer

/-- The affine scheme `Spec R` associated to a commutative ring `R`
(`\label{def:dep-spec-scheme}`). -/
abbrev specScheme (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (.of R)

/-- Canonical ring isomorphism `Γ(Spec R, ⊤) ≃+* R` extracted from `Scheme.ΓSpecIso`
(`\label{def:dep-spec-scheme}`). -/
def gammaSpecRingEquiv (R : Type u) [CommRing R] : Γ(specScheme R, ⊤) ≃+* R :=
  (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv

/-- Canonical multiplicative isomorphism `Γ(Spec R, ⊤)ˣ ≃* Rˣ` (`\label{def:dep-spec-scheme}`). -/
def gammaSpecUnitsEquiv (R : Type u) [CommRing R] : Γ(specScheme R, ⊤)ˣ ≃* Rˣ :=
  Units.mapEquiv (gammaSpecRingEquiv R).toMulEquiv

/-- A natural number `n` is invertible in `Γ(Spec R, ⊤)` if and only if it is invertible in `R`
(`\label{lem:dep-spec-unit}`). -/
theorem isUnit_natCast_specScheme_iff (R : Type u) [CommRing R] (n : ℕ) :
    IsUnit (n : Γ(specScheme R, ⊤)) ↔ IsUnit (n : R) := by
  constructor
  · intro hn
    simpa only [map_natCast] using hn.map (gammaSpecRingEquiv R).toRingHom
  · intro hn
    simpa only [map_natCast] using hn.map (gammaSpecRingEquiv R).symm.toRingHom

/-- If `ℓ` is invertible in `R`, then `ℓ ^ m` is invertible in `Γ(Spec R, ⊤)` for every `m : ℕ`
(`\label{lem:dep-spec-unit}`). -/
theorem isUnit_pow_natCast_specScheme {R : Type u} [CommRing R] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : R)) (m : ℕ) :
    IsUnit (((ℓ ^ m : ℕ) : Γ(specScheme R, ⊤))) := by
  rw [isUnit_natCast_specScheme_iff, Nat.cast_pow]
  exact hℓ.pow m

/-- Canonical additive isomorphism `H^0_{ét}(Spec R, 𝔾_m) ≃+ Additive Rˣ`
(`\label{def:dep-h0-spec-equiv}`). -/
def h0GmSpecEquiv (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})] :
    Sheaf.H (gmEtaleSheaf (specScheme R)) 0 ≃+ Additive Rˣ :=
  (h0GmEquiv (specScheme R)).trans (gammaSpecUnitsEquiv R).toAdditive

/-- Canonical additive isomorphism `H^0_{ét}(Spec R, μ_n) ≃+ Additive (rootsOfUnity n R)`
(`\label{def:dep-h0-spec-equiv}`). -/
def h0MuSpecEquiv (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})] (n : ℕ) :
    Sheaf.H (muEtaleSheaf (specScheme R) n) 0 ≃+ Additive (rootsOfUnity n R) :=
  (h0MuEquiv (specScheme R) n).trans
    (MulEquiv.toAdditive
      { toFun := fun ζ ↦ ⟨gammaSpecUnitsEquiv R ζ.val, by
          rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n ζ.val).mp ζ.property, map_one]⟩
        invFun := fun ζ ↦ ⟨(gammaSpecUnitsEquiv R).symm ζ.val, by
          rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n ζ.val).mp ζ.property, map_one]⟩
        left_inv := fun ζ ↦ Subtype.ext ((gammaSpecUnitsEquiv R).symm_apply_apply ζ.val)
        right_inv := fun ζ ↦ Subtype.ext ((gammaSpecUnitsEquiv R).apply_symm_apply ζ.val)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul (gammaSpecUnitsEquiv R) _ _) })

/-- Under `h0GmSpecEquiv R`, the degree-zero `n`-th power map on `H^0_{ét}(Spec R, 𝔾_m)`
corresponds to `u ↦ u ^ n` on `Rˣ` (`\label{lem:dep-h0-spec-pow}`). -/
theorem h0GmSpecEquiv_map_etalePowHom (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    (n : ℕ) (x : Sheaf.H (gmEtaleSheaf (specScheme R)) 0) :
    h0GmSpecEquiv R (Sheaf.H.map (etalePowHom (specScheme R) n) 0 x) =
      Additive.ofMul ((h0GmSpecEquiv R x).toMul ^ n) := by
  change (gammaSpecUnitsEquiv R).toAdditive
      (h0GmEquiv (specScheme R) (Sheaf.H.map (etalePowHom (specScheme R) n) 0 x)) = _
  rw [h0GmEquiv_map_etalePowHom]
  exact congrArg Additive.ofMul (map_pow (gammaSpecUnitsEquiv R) _ n)

/-- Surjectivity of `Sheaf.H.map (etalePowHom (specScheme R) n) 0` is equivalent to surjectivity
of `u ↦ u ^ n` on `Rˣ` (`\label{thm:dep-h0-surj}`). -/
theorem surjective_h0_etalePowHom_spec_iff (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})] (n : ℕ) :
    Function.Surjective (Sheaf.H.map (etalePowHom (specScheme R) n) 0) ↔
      Function.Surjective (fun u : Rˣ ↦ u ^ n) := by
  constructor
  · intro hsurj u
    obtain ⟨x, hx⟩ := hsurj ((h0GmSpecEquiv R).symm (Additive.ofMul u))
    refine ⟨(h0GmSpecEquiv R x).toMul, ?_⟩
    have h1 := congrArg (h0GmSpecEquiv R) hx
    rw [h0GmSpecEquiv_map_etalePowHom, AddEquiv.apply_symm_apply] at h1
    exact congrArg Additive.toMul h1
  · intro hsurj y
    obtain ⟨v, hv⟩ := hsurj (h0GmSpecEquiv R y).toMul
    refine ⟨(h0GmSpecEquiv R).symm (Additive.ofMul v), ?_⟩
    apply (h0GmSpecEquiv R).injective
    rw [h0GmSpecEquiv_map_etalePowHom, AddEquiv.apply_symm_apply]
    exact congrArg Additive.ofMul hv

/-- **Degree-Zero Kummer Surjectivity on `Spec R`** (`\label{thm:dep-h0-surj}`):
if every unit of `R` is an `ℓ ^ m`-th power in `Rˣ`, then the `ℓ ^ m`-th power endomorphism on
`H^0_{ét}(Spec R, 𝔾_m)` is surjective. -/
theorem surjective_h0_etalePowHom_spec (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    (ℓ m : ℕ) (hUnits : Function.Surjective (fun u : Rˣ ↦ u ^ (ℓ ^ m))) :
    Function.Surjective (Sheaf.H.map (etalePowHom (specScheme R) (ℓ ^ m)) 0) :=
  (surjective_h0_etalePowHom_spec_iff R (ℓ ^ m)).mpr hUnits

/-- Exactness of the Kummer long exact sequence at `H^0_{ét}(Spec R, 𝔾_m)` into
`H^1_{ét}(Spec R, μ_{ℓ^m})` (`\label{lem:dep-kummer-exact}`). -/
theorem exact_kummerSpec_deg01 (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ) :
    Function.Exact
      (Sheaf.H.map (etalePowHom (specScheme R) (ℓ ^ m)) 0)
      (etaleKummerDelta (specScheme R) (ℓ ^ m) (isUnit_pow_natCast_specScheme hℓ m) 0) :=
  (exact_etaleKummer_longSequence (specScheme R) (ℓ ^ m)
    (isUnit_pow_natCast_specScheme hℓ m) 0).left

/-- Exactness of the Kummer long exact sequence at `H^1_{ét}(Spec R, μ_{ℓ^m})`
(`\label{lem:dep-kummer-exact}`). -/
theorem exact_kummerSpec_deg1_conn (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ) :
    Function.Exact
      (etaleKummerDelta (specScheme R) (ℓ ^ m) (isUnit_pow_natCast_specScheme hℓ m) 0)
      (Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 1) :=
  (exact_etaleKummer_longSequence (specScheme R) (ℓ ^ m)
    (isUnit_pow_natCast_specScheme hℓ m) 0).right

/-- Exactness of the Kummer long exact sequence at `H^q_{ét}(Spec R, 𝔾_m)` for any degree `q`
(`\label{lem:dep-kummer-exact}`). -/
theorem exact_kummerSpec_gm (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m q : ℕ) :
    Function.Exact
      (Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) q)
      (Sheaf.H.map (etalePowHom (specScheme R) (ℓ ^ m)) q) :=
  Sheaf.H.exact_map_map
    (shortExact_etaleKummerSequence (specScheme R) (ℓ ^ m)
      (isUnit_pow_natCast_specScheme hℓ m)) q

/-- Exactness of the Kummer long exact sequence at `H^1_{ét}(Spec R, 𝔾_m)`
(`\label{lem:dep-kummer-exact}`). -/
theorem exact_kummerSpec_deg1_gm (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ) :
    Function.Exact
      (Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 1)
      (Sheaf.H.map (etalePowHom (specScheme R) (ℓ ^ m)) 1) :=
  exact_kummerSpec_gm R hℓ m 1

/-- Exactness of the Kummer long exact sequence at `H^2_{ét}(Spec R, 𝔾_m)`
(`\label{lem:dep-kummer-exact}`). -/
theorem exact_kummerSpec_deg2_gm (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ) :
    Function.Exact
      (Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 2)
      (Sheaf.H.map (etalePowHom (specScheme R) (ℓ ^ m)) 2) :=
  exact_kummerSpec_gm R hℓ m 2

end AffineSpecKummer

/-! ### 3. Kummer Acyclicity and Vanishing of $H^1_{\text{ét}}(\mathrm{Spec}\,R, \mu_{\ell^m})$
and $H^2_{\text{ét}}(\mathrm{Spec}\,R, \mu_{\ell^m})$ -/

section KummerAcyclicity

/-- **General-Degree Kummer Vanishing Criterion** (`\label{thm:dep-general-vanish}`):
on any scheme `S` with `n` invertible in `Γ(S, ⊤)`, if `H^q_{ét}(S, 𝔾_m)` is `n`-divisible and
`H^{q+1}_{ét}(S, 𝔾_m)` has trivial `n`-torsion, then `H^{q+1}_{ét}(S, μ_n) = 0`. -/
theorem subsingleton_h_mu_succ_of_div_and_tors (S : Scheme.{u})
    [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) (q : ℕ)
    (hDiv : ∀ y : Sheaf.H (gmEtaleSheaf S) q, ∃ x, n • x = y)
    (hTors : ∀ y : Sheaf.H (gmEtaleSheaf S) (q + 1), n • y = 0 → y = 0) :
    Subsingleton (Sheaf.H (muEtaleSheaf S n) (q + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hEx := exact_etaleKummer_longSequence S n hn q
  have hGm : Function.Exact (Sheaf.H.map (etaleMuToGm S n) (q + 1))
      (Sheaf.H.map (etalePowHom S n) (q + 1)) :=
    Sheaf.H.exact_map_map (shortExact_etaleKummerSequence S n hn) (q + 1)
  have hpow0 : n • Sheaf.H.map (etaleMuToGm S n) (q + 1) x = 0 := by
    rw [← h_map_etalePowHom_apply]
    exact (hGm _).mpr ⟨x, rfl⟩
  have hiota0 : Sheaf.H.map (etaleMuToGm S n) (q + 1) x = 0 := hTors _ hpow0
  obtain ⟨u, hu⟩ := (hEx.right x).mp hiota0
  obtain ⟨v, hv⟩ := hDiv u
  rw [← hu, ← hv, ← h_map_etalePowHom_apply]
  exact (hEx.left _).mpr ⟨v, rfl⟩

/-- **Degree-1 Kummer Acyclicity on `Spec R`** (`\label{thm:dep-h1-vanish}`):
if `ℓ` is invertible in `R`, every unit of `R` is an `ℓ ^ m`-th power, and
`H^1_{ét}(Spec R, 𝔾_m)` has trivial `ℓ ^ m`-torsion, then `H^1_{ét}(Spec R, μ_{ℓ^m}) = 0`. -/
theorem subsingleton_h1_mu_spec_of_kummerAcyclic (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ)
    (hUnits : Function.Surjective (fun u : Rˣ ↦ u ^ (ℓ ^ m)))
    (hPicTors : ∀ y : Sheaf.H (gmEtaleSheaf (specScheme R)) 1, (ℓ ^ m) • y = 0 → y = 0) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme R) (ℓ ^ m)) 1) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hpow0 : (ℓ ^ m) • Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 1 x = 0 := by
    rw [← h_map_etalePowHom_apply]
    exact (exact_kummerSpec_deg1_gm R hℓ m _).mpr ⟨x, rfl⟩
  have hiota0 : Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 1 x = 0 := hPicTors _ hpow0
  obtain ⟨u, hu⟩ := (exact_kummerSpec_deg1_conn R hℓ m x).mp hiota0
  obtain ⟨v, hv⟩ := surjective_h0_etalePowHom_spec R ℓ m hUnits u
  rw [← hu, ← hv]
  exact (exact_kummerSpec_deg01 R hℓ m _).mpr ⟨v, rfl⟩

/-- **Degree-2 Kummer Acyclicity on `Spec R`** (`\label{thm:dep-h2-vanish}`):
if `ℓ` is invertible in `R`, `H^1_{ét}(Spec R, 𝔾_m)` is `ℓ ^ m`-divisible, and
`H^2_{ét}(Spec R, 𝔾_m)` has trivial `ℓ ^ m`-torsion, then `H^2_{ét}(Spec R, μ_{ℓ^m}) = 0`. -/
theorem subsingleton_h2_mu_spec_of_kummerAcyclic (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ)
    (hPicDiv : ∀ y : Sheaf.H (gmEtaleSheaf (specScheme R)) 1, ∃ x, (ℓ ^ m) • x = y)
    (hBrTors : ∀ y : Sheaf.H (gmEtaleSheaf (specScheme R)) 2, (ℓ ^ m) • y = 0 → y = 0) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme R) (ℓ ^ m)) 2) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hEx1 := exact_etaleKummer_longSequence (specScheme R) (ℓ ^ m)
    (isUnit_pow_natCast_specScheme hℓ m) 1
  have hpow0 : (ℓ ^ m) • Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 2 x = 0 := by
    rw [← h_map_etalePowHom_apply]
    exact (exact_kummerSpec_deg2_gm R hℓ m _).mpr ⟨x, rfl⟩
  have hiota0 : Sheaf.H.map (etaleMuToGm (specScheme R) (ℓ ^ m)) 2 x = 0 := hBrTors _ hpow0
  obtain ⟨c, hc⟩ := (hEx1.right x).mp hiota0
  obtain ⟨c', hc'⟩ := hPicDiv c
  rw [← hc, ← hc', ← h_map_etalePowHom_apply]
  exact (hEx1.left _).mpr ⟨c', rfl⟩

/-- When `H^1_{ét}(Spec R, 𝔾_m)` vanishes and units are `ℓ ^ m`-divisible,
`H^1_{ét}(Spec R, μ_{ℓ^m})` vanishes (`\label{cor:dep-pic-zero}`). -/
theorem subsingleton_h1_mu_spec_of_subsingleton_pic (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ)
    (hUnits : Function.Surjective (fun u : Rˣ ↦ u ^ (ℓ ^ m)))
    (hPic : Subsingleton (Sheaf.H (gmEtaleSheaf (specScheme R)) 1)) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme R) (ℓ ^ m)) 1) :=
  subsingleton_h1_mu_spec_of_kummerAcyclic R hℓ m hUnits fun y _ ↦ Subsingleton.elim y 0

/-- When `H^1_{ét}(Spec R, 𝔾_m)` vanishes and `H^2_{ét}(Spec R, 𝔾_m)` has trivial `ℓ ^ m`-torsion,
`H^2_{ét}(Spec R, μ_{ℓ^m})` vanishes (`\label{cor:dep-pic-zero}`). -/
theorem subsingleton_h2_mu_spec_of_subsingleton_pic (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) (m : ℕ)
    (hPic : Subsingleton (Sheaf.H (gmEtaleSheaf (specScheme R)) 1))
    (hBrTors : ∀ y : Sheaf.H (gmEtaleSheaf (specScheme R)) 2, (ℓ ^ m) • y = 0 → y = 0) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme R) (ℓ ^ m)) 2) :=
  subsingleton_h2_mu_spec_of_kummerAcyclic R hℓ m
    (fun y ↦ ⟨0, Subsingleton.elim _ y⟩) hBrTors

end KummerAcyclicity

/-! ### 4. Modulus-Reduction Compatibility of the Kummer Sequence -/

section ModulusReduction

variable (S : Scheme.{u})

/-- Functoriality of `etaleMuReduce`: self-reduction is the identity
(`\label{lem:dep-mu-reduce-functor}`). -/
theorem etaleMuReduce_refl {n : ℕ} (hn : n ≠ 0) :
    etaleMuReduce S (dvd_refl n) = 𝟙 (muEtaleSheaf S n) := by
  ext U u
  rcases U with ⟨U⟩
  let u' : Additive (rootsOfUnity n Γ(U.left, ⊤)) := u
  change (etaleMuReduce S (dvd_refl n)).hom.app (op U) u' = u'
  rw [etaleMuReduce_app_apply]
  apply congrArg Additive.ofMul
  apply Subtype.ext
  change u'.toMul.val ^ (n / n) = u'.toMul.val
  rw [Nat.div_self (Nat.pos_of_ne_zero hn), pow_one]

/-- Functoriality of `etaleMuReduce`: reduction composes along chains of divisors `n ∣ m ∣ k`
(`\label{lem:dep-mu-reduce-functor}`). -/
theorem etaleMuReduce_comp {n m k : ℕ} (hnm : n ∣ m) (hmk : m ∣ k) :
    etaleMuReduce S hmk ≫ etaleMuReduce S hnm = etaleMuReduce S (dvd_trans hnm hmk) := by
  have hdiv : (k / m) * (m / n) = k / n := by
    rcases eq_or_ne n 0 with rfl | hn₀
    · have hm0 : m = 0 := zero_dvd_iff.mp hnm
      subst hm0
      simp only [Nat.div_zero, mul_zero]
    · rcases eq_or_ne m 0 with rfl | hm₀
      · have hk0 : k = 0 := zero_dvd_iff.mp hmk
        subst hk0
        simp only [Nat.div_zero, Nat.zero_div, zero_mul]
      · apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn₀)
        rw [mul_assoc, Nat.div_mul_cancel hnm, Nat.div_mul_cancel hmk,
          Nat.div_mul_cancel (dvd_trans hnm hmk)]
  ext U u
  rcases U with ⟨U⟩
  let u' : Additive (rootsOfUnity k Γ(U.left, ⊤)) := u
  change (etaleMuReduce S hnm).hom.app (op U) ((etaleMuReduce S hmk).hom.app (op U) u') =
    (etaleMuReduce S (dvd_trans hnm hmk)).hom.app (op U) u'
  rw [etaleMuReduce_app_apply, etaleMuReduce_app_apply, etaleMuReduce_app_apply]
  apply congrArg Additive.ofMul
  apply Subtype.ext
  change (u'.toMul.val ^ (k / m)) ^ (m / n) = u'.toMul.val ^ (k / n)
  rw [← pow_mul, hdiv]

/-- Morphism of small étale Kummer short complexes induced by modulus divisibility `n ∣ m`
(`\label{def:dep-kummer-reduce-hom}`). -/
def etaleKummerReduceHom {n m : ℕ} (h : n ∣ m) :
    etaleKummerShortComplex S m ⟶ etaleKummerShortComplex S n where
  τ₁ := etaleMuReduce S h
  τ₂ := etalePowHom S (m / n)
  τ₃ := 𝟙 (gmEtaleSheaf S)
  comm₁₂ := by
    ext U u
    rcases U with ⟨U⟩
    let u' : Additive (rootsOfUnity m Γ(U.left, ⊤)) := u
    change (etaleMuToGm S n).hom.app (op U) ((etaleMuReduce S h).hom.app (op U) u') =
      (etalePowHom S (m / n)).hom.app (op U) ((etaleMuToGm S m).hom.app (op U) u')
    rw [etaleMuReduce_app_apply, etaleMuToGm_app_apply, etaleMuToGm_app_apply,
      etalePowHom_app_apply]
    rfl
  comm₂₃ := by
    ext U u
    rcases U with ⟨U⟩
    let u' : Additive Γ(U.left, ⊤)ˣ := u
    change (etalePowHom S n).hom.app (op U) ((etalePowHom S (m / n)).hom.app (op U) u') =
      (etalePowHom S m).hom.app (op U) u'
    rw [etalePowHom_app_apply, etalePowHom_app_apply, etalePowHom_app_apply]
    apply congrArg Additive.ofMul
    change (u'.toMul ^ (m / n)) ^ n = u'.toMul ^ m
    rw [← pow_mul, Nat.div_mul_cancel h]

/-- Component `τ₁` of `etaleKummerReduceHom` (`\label{def:dep-kummer-reduce-hom}`). -/
@[simp]
lemma etaleKummerReduceHom_τ₁ {n m : ℕ} (h : n ∣ m) :
    (etaleKummerReduceHom S h).τ₁ = etaleMuReduce S h := by rfl

/-- Component `τ₂` of `etaleKummerReduceHom` (`\label{def:dep-kummer-reduce-hom}`). -/
@[simp]
lemma etaleKummerReduceHom_τ₂ {n m : ℕ} (h : n ∣ m) :
    (etaleKummerReduceHom S h).τ₂ = etalePowHom S (m / n) := by rfl

/-- Component `τ₃` of `etaleKummerReduceHom` (`\label{def:dep-kummer-reduce-hom}`). -/
@[simp]
lemma etaleKummerReduceHom_τ₃ {n m : ℕ} (h : n ∣ m) :
    (etaleKummerReduceHom S h).τ₃ = 𝟙 (gmEtaleSheaf S) := by rfl

/-- **Modulus-Reduction Compatibility of the Kummer Connecting Homomorphism**
(`\label{thm:dep-kummer-delta-reduce}`): for `n ∣ m` with both moduli invertible on `S`,
`etaleMuReduce` intertwines the modulus-`m` and modulus-`n` Kummer connecting homomorphisms in
every cohomological degree. -/
theorem map_etaleMuReduce_kummerDelta
    [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]
    {n m : ℕ} (h : n ∣ m) (hn : IsUnit (n : Γ(S, ⊤))) (hm : IsUnit (m : Γ(S, ⊤)))
    (q : ℕ) (x : Sheaf.H (gmEtaleSheaf S) q) :
    Sheaf.H.map (etaleMuReduce S h) (q + 1)
        (Sheaf.H.δ (shortExact_etaleKummerSequence S m hm) q (q + 1) rfl x) =
      Sheaf.H.δ (shortExact_etaleKummerSequence S n hn) q (q + 1) rfl x := by
  have hnat := Sheaf.H.δ_naturality q (q + 1) rfl
    (shortExact_etaleKummerSequence S m hm) (shortExact_etaleKummerSequence S n hn)
    (etaleKummerReduceHom S h) x
  have hnat' :
      Sheaf.H.δ (shortExact_etaleKummerSequence S n hn) q (q + 1) rfl
          (Sheaf.H.map (𝟙 (gmEtaleSheaf S)) q x) =
        Sheaf.H.map (etaleMuReduce S h) (q + 1)
          (Sheaf.H.δ (shortExact_etaleKummerSequence S m hm) q (q + 1) rfl x) := hnat
  rw [Sheaf.H.map_id_apply] at hnat'
  exact hnat'.symm

/-- Prime-power specialization of `map_etaleMuReduce_kummerDelta` on `Spec R` for `m₁ ≤ m₂`
(`\label{cor:dep-kummer-delta-reduce-spec}`). -/
theorem map_etaleMuReduce_pow_kummerDelta_spec (R : Type u) [CommRing R]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme R)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : R)) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (q : ℕ)
    (x : Sheaf.H (gmEtaleSheaf (specScheme R)) q) :
    Sheaf.H.map (etaleMuReduce (specScheme R) (Nat.pow_dvd_pow ℓ hle)) (q + 1)
        (Sheaf.H.δ (shortExact_etaleKummerSequence (specScheme R) (ℓ ^ m₂)
          (isUnit_pow_natCast_specScheme hℓ m₂)) q (q + 1) rfl x) =
      Sheaf.H.δ (shortExact_etaleKummerSequence (specScheme R) (ℓ ^ m₁)
        (isUnit_pow_natCast_specScheme hℓ m₁)) q (q + 1) rfl x :=
  map_etaleMuReduce_kummerDelta (specScheme R) (Nat.pow_dvd_pow ℓ hle)
    (isUnit_pow_natCast_specScheme hℓ m₁) (isUnit_pow_natCast_specScheme hℓ m₂) q x

end ModulusReduction

/-! ### 5. Higher Étale Cohomology Vanishing on Separably Closed Fields -/

section GeometricPointVanishing

/-- Every epimorphism of small étale abelian sheaves over `Spec Ω` (`Ω` separably closed) is
surjective on global sections (`\label{lem:dep-sep-closed-epi}`). -/
theorem epi_hom_app_terminal_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    {F G : Sheaf (smallEtaleTopology (specScheme Ω)) AddCommGrpCat.{u}}
    (f : F ⟶ G) [Epi f] :
    Function.Surjective (f.hom.app (op (etaleId (specScheme Ω)))) := by
  intro g
  have hls : Presheaf.IsLocallySurjective (smallEtaleTopology (specScheme Ω)) f.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := f)).mpr inferInstance
  rw [Presheaf.isLocallySurjective_iff_whisker_forget] at hls
  have hcov := hls.imageSieve_mem (U := etaleId (specScheme Ω)) g
  let pt := Scheme.pointSmallEtale (𝟙 (specScheme Ω))
  let h1 : Over.mk (𝟙 (specScheme Ω)) ⟶
      (Etale.forget (specScheme Ω)).obj (etaleId (specScheme Ω)) := 𝟙 _
  obtain ⟨Y, φ, hφ, σ, hσ⟩ := pt.jointly_surjective _ hcov h1
  have hmem : ∃ a : F.obj.obj (op Y), f.hom.app (op Y) a = G.obj.map φ.op g := hφ
  obtain ⟨a, ha⟩ := hmem
  let σ' : (Etale.forget (specScheme Ω)).obj (etaleId (specScheme Ω)) ⟶
      (Etale.forget (specScheme Ω)).obj Y := σ
  let σEt : etaleId (specScheme Ω) ⟶ Y :=
    (Etale.forgetFullyFaithful (specScheme Ω)).preimage σ'
  have hσEt : (Etale.forget (specScheme Ω)).map σEt = σ' :=
    (Etale.forgetFullyFaithful (specScheme Ω)).map_preimage σ'
  have hσ' : σ' ≫ (Etale.forget (specScheme Ω)).map φ =
      𝟙 ((Etale.forget (specScheme Ω)).obj (etaleId (specScheme Ω))) := hσ
  have hcomp : σEt ≫ φ = 𝟙 (etaleId (specScheme Ω)) := by
    apply (Etale.forgetFullyFaithful (specScheme Ω)).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hσEt]
    exact hσ'
  refine ⟨F.obj.map σEt.op a, ?_⟩
  have hnat := ConcreteCategory.congr_hom (f.hom.naturality σEt.op) a
  have hstep : f.hom.app (op (etaleId (specScheme Ω))) (F.obj.map σEt.op a) =
      G.obj.map σEt.op (f.hom.app (op Y) a) := hnat
  rw [hstep, ha]
  have hfun : G.obj.map σEt.op (G.obj.map φ.op g) = G.obj.map (σEt ≫ φ).op g := by
    change (G.obj.map φ.op ≫ G.obj.map σEt.op) g = _
    rw [← G.obj.map_comp]
    rfl
  rw [hfun, hcomp, op_id, G.obj.map_id]
  rfl

/-- Over a separably closed field `Ω`, the constant sheaf `ℤ` on `(Spec Ω)_ét` is projective
(`\label{lem:dep-sep-closed-proj}`). -/
theorem projective_constantSheaf_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    Projective
      ((constantSheaf (smallEtaleTopology (specScheme Ω)) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ))) := by
  let S := specScheme Ω
  let T := etaleId S
  let hT := isTerminalEtaleId S
  let adj := constantSheafAdj (smallEtaleTopology S) AddCommGrpCat.{u} hT
  refine ⟨fun {E X} f e _ ↦ ?_⟩
  let g : X.obj.obj (op T) :=
    AddCommGrpCat.uliftZMultiplesAddEquiv (X.obj.obj (op T)) (adj.homEquiv _ X f)
  obtain ⟨a, ha⟩ := epi_hom_app_terminal_of_isSepClosed Ω e g
  refine ⟨(adj.homEquiv _ E).symm
    ((AddCommGrpCat.uliftZMultiplesAddEquiv (E.obj.obj (op T))).symm a), ?_⟩
  apply (adj.homEquiv _ X).injective
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (X.obj.obj (op T))).injective
  have hnat : adj.homEquiv _ X
      ((adj.homEquiv _ E).symm
        ((AddCommGrpCat.uliftZMultiplesAddEquiv (E.obj.obj (op T))).symm a) ≫ e) =
      (AddCommGrpCat.uliftZMultiplesAddEquiv (E.obj.obj (op T))).symm a ≫
        e.hom.app (op T) := by
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    rfl
  rw [hnat]
  change e.hom.app (op T) ((AddCommGrpCat.uliftZMultiplesAddEquiv (E.obj.obj (op T)))
    ((AddCommGrpCat.uliftZMultiplesAddEquiv (E.obj.obj (op T))).symm a)) = g
  rw [AddEquiv.apply_symm_apply]
  exact ha

/-- **Higher Étale Cohomology Vanishing on a Separably Closed Field**
(`\label{thm:dep-sep-closed-vanish}`): for any separably closed field `Ω`, any abelian sheaf `F`
on `(Spec Ω)_ét`, and every `q : ℕ`, `H^{q+1}_{ét}(Spec Ω, F) = 0`. -/
theorem subsingleton_h_succ_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme Ω)) AddCommGrpCat.{u})]
    (F : Sheaf (smallEtaleTopology (specScheme Ω)) AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (Sheaf.H F (q + 1)) := by
  have hproj : Projective
      ((constantSheaf (smallEtaleTopology (specScheme Ω)) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ))) :=
    projective_constantSheaf_of_isSepClosed Ω
  exact Abelian.Ext.subsingleton_of_projective _ F q

/-- **Unconditional Kummer Acyclicity over Algebraically Closed Fields**
(`\label{thm:dep-alg-closed-kummer}`): for any algebraically closed field `K` and `ℓ` invertible
in `K`, the unit `ℓ ^ m`-th power map is surjective and both `H^1_{ét}(Spec K, μ_{ℓ^m})` and
`H^2_{ét}(Spec K, μ_{ℓ^m})` vanish. -/
theorem subsingleton_h1_and_h2_mu_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme K)) AddCommGrpCat.{u})]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : K)) (m : ℕ) :
    Function.Surjective (Sheaf.H.map (etalePowHom (specScheme K) (ℓ ^ m)) 0) ∧
      Subsingleton (Sheaf.H (muEtaleSheaf (specScheme K) (ℓ ^ m)) 1) ∧
      Subsingleton (Sheaf.H (muEtaleSheaf (specScheme K) (ℓ ^ m)) 2) := by
  have hℓpos : 0 < ℓ ^ m := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ₀
    · exfalso
      have h0 : (0 : K) = 1 := isUnit_zero_iff.mp (by simpa only [Nat.cast_zero] using hℓ)
      exact zero_ne_one h0
    · exact pow_pos (Nat.pos_of_ne_zero hℓ₀) m
  have hUnits : Function.Surjective (fun u : Kˣ ↦ u ^ (ℓ ^ m)) := by
    intro u
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) hℓpos
    have hxne : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hℓpos.ne'] at hx
      exact u.ne_zero hx.symm
    exact ⟨Units.mk0 x hxne, Units.ext hx⟩
  have hPic : Subsingleton (Sheaf.H (gmEtaleSheaf (specScheme K)) 1) :=
    subsingleton_h_succ_of_isSepClosed K (gmEtaleSheaf (specScheme K)) 0
  have hBr : Subsingleton (Sheaf.H (gmEtaleSheaf (specScheme K)) 2) :=
    subsingleton_h_succ_of_isSepClosed K (gmEtaleSheaf (specScheme K)) 1
  exact ⟨surjective_h0_etalePowHom_spec K ℓ m hUnits,
    subsingleton_h1_mu_spec_of_subsingleton_pic K hℓ m hUnits hPic,
    subsingleton_h2_mu_spec_of_subsingleton_pic K hℓ m hPic
      (fun y _ ↦ Subsingleton.elim y 0)⟩

-- Non-vacuity witness over the infinite characteristic-zero field `AlgebraicClosure ℚ`.
example :
    let K := AlgebraicClosure ℚ
    ∃ (_ : HasExt.{0} (Sheaf (smallEtaleTopology (specScheme K)) AddCommGrpCat.{0})),
      Function.Surjective (Sheaf.H.map (etalePowHom (specScheme K) (5 ^ 2)) 0) ∧
        Subsingleton (Sheaf.H (muEtaleSheaf (specScheme K) (5 ^ 2)) 1) ∧
        Subsingleton (Sheaf.H (muEtaleSheaf (specScheme K) (5 ^ 2)) 2) := by
  let _ : IsGrothendieckAbelian.{0}
      (Sheaf (smallEtaleTopology (specScheme (AlgebraicClosure ℚ))) AddCommGrpCat.{0}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology _ _
  let _ : HasExt.{0} (Sheaf (smallEtaleTopology (specScheme (AlgebraicClosure ℚ)))
      AddCommGrpCat.{0}) :=
    hasExt_of_enoughInjectives _
  have h5 : IsUnit ((5 : ℕ) : AlgebraicClosure ℚ) :=
    isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨inferInstance, subsingleton_h1_and_h2_mu_of_isAlgClosed (AlgebraicClosure ℚ) h5 2⟩

end GeometricPointVanishing

/-! ### 6. Arithmetic Instantiation: Ring of $S$-Integers of the Maximal $S$-Ramified Extension -/

section SClosureIntegers

/-- Zero is locally integral at every height-one prime `v` (`\label{def:dep-sclosure-integers}`). -/
theorem isLocallyIntegralAt_zero {F : Type u} [Field F]
    (v : HeightOneSpectrum (𝓞 F)) :
    IsLocallyIntegralAt F v 0 :=
  ⟨1, v.isPrime.one_notMem, by simpa only [mul_zero] using isIntegral_zero⟩

/-- Local integrality at `v` is closed under negation (`\label{def:dep-sclosure-integers}`). -/
theorem isLocallyIntegralAt_neg {F : Type u} [Field F]
    {v : HeightOneSpectrum (𝓞 F)} {α : AlgebraicClosure F}
    (hα : IsLocallyIntegralAt F v α) :
    IsLocallyIntegralAt F v (-α) := by
  obtain ⟨s, hs, hi⟩ := hα
  exact ⟨s, hs, by simpa only [mul_neg] using hi.neg⟩

/-- Local integrality at `v` is closed under addition (`\label{def:dep-sclosure-integers}`). -/
theorem isLocallyIntegralAt_add {F : Type u} [Field F]
    {v : HeightOneSpectrum (𝓞 F)} {α β : AlgebraicClosure F}
    (hα : IsLocallyIntegralAt F v α) (hβ : IsLocallyIntegralAt F v β) :
    IsLocallyIntegralAt F v (α + β) := by
  obtain ⟨s₁, hs₁, hi₁⟩ := hα
  obtain ⟨s₂, hs₂, hi₂⟩ := hβ
  refine ⟨s₁ * s₂, v.isPrime.mul_notMem hs₁ hs₂, ?_⟩
  have hrew : algebraMap (𝓞 F) (AlgebraicClosure F) (s₁ * s₂) * (α + β) =
      algebraMap (𝓞 F) (AlgebraicClosure F) s₂ *
        (algebraMap (𝓞 F) (AlgebraicClosure F) s₁ * α) +
      algebraMap (𝓞 F) (AlgebraicClosure F) s₁ *
        (algebraMap (𝓞 F) (AlgebraicClosure F) s₂ * β) := by
    rw [map_mul]
    ring
  rw [hrew]
  have hint₁ : IsIntegral ℤ (algebraMap (𝓞 F) (AlgebraicClosure F) s₁) :=
    (Algebra.IsIntegral.isIntegral (R := ℤ) s₁).map
      (algebraMap (𝓞 F) (AlgebraicClosure F)).toIntAlgHom
  have hint₂ : IsIntegral ℤ (algebraMap (𝓞 F) (AlgebraicClosure F) s₂) :=
    (Algebra.IsIntegral.isIntegral (R := ℤ) s₂).map
      (algebraMap (𝓞 F) (AlgebraicClosure F)).toIntAlgHom
  exact (hint₂.mul hi₁).add (hint₁.mul hi₂)

/-- The subring $\mathcal{O}_{F_S, S} \le F_S$ of $S$-integers in the maximal $S$-ramified
extension $F_S / F$, consisting of elements locally integral at every prime $v \notin S$
(`\label{def:dep-sclosure-integers}`). -/
@[expose] def sClosureIntegers (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Subring (↥(unramifiedOutsideMaximalField F S)) where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
    IsLocallyIntegralAt F v (x : AlgebraicClosure F)}
  mul_mem' ha hb v hv := isLocallyIntegralAt_mul (ha v hv) (hb v hv)
  one_mem' v _ := isLocallyIntegralAt_one F v
  add_mem' ha hb v hv := isLocallyIntegralAt_add (ha v hv) (hb v hv)
  zero_mem' v _ := isLocallyIntegralAt_zero v
  neg_mem' ha v hv := isLocallyIntegralAt_neg (ha v hv)

/-- Membership criterion for `sClosureIntegers F S` (`\label{def:dep-sclosure-integers}`). -/
theorem mem_sClosureIntegers_iff {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    (x : ↥(unramifiedOutsideMaximalField F S)) :
    x ∈ sClosureIntegers F S ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        IsLocallyIntegralAt F v (x : AlgebraicClosure F) := Iff.rfl

/-- Canonical multiplicative isomorphism `(sClosureIntegers F S)ˣ ≃* sClosureUnits F S`
identifying the units of $\mathcal{O}_{F_S, S}$ with the $S$-unit group $U_S(F_S)$
(`\label{def:dep-sclosure-units-equiv}`). -/
def sClosureIntegersUnitsEquiv (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (sClosureIntegers F S)ˣ ≃* sClosureUnits F S where
  toFun u :=
    ⟨Units.map (sClosureIntegers F S).subtype.toMonoidHom u,
      fun v hv ↦ ⟨u.val.property v hv, (u⁻¹).val.property v hv⟩⟩
  invFun u :=
    { val := ⟨(u.val : ↥(unramifiedOutsideMaximalField F S)), fun v hv ↦ (u.property v hv).left⟩
      inv := ⟨((u.val⁻¹ : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)), fun v hv ↦ (u.property v hv).right⟩
      val_inv := Subtype.ext u.val.mul_inv
      inv_val := Subtype.ext u.val.inv_mul }
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Whenever `S` contains all primes of `F` above a prime `ℓ`, `ℓ` is invertible in
`sClosureIntegers F S` (`\label{lem:dep-sclosure-ell-unit}`). -/
theorem isUnit_natCast_sClosureIntegers {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) :
    IsUnit ((ℓ : ℕ) : sClosureIntegers F S) := by
  have hℓne : ((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S)) ≠ 0 :=
    Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hinv_mem : ((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S))⁻¹ ∈
      sClosureIntegers F S := by
    intro v hv
    have hv_not_ℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
      hv (hSℓ (mem_primesAboveSet_iff.mpr hmem))
    refine ⟨(ℓ : 𝓞 F), hv_not_ℓ, ?_⟩
    have hℓbar : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 :=
      Nat.cast_ne_zero.mpr hℓ.out.ne_zero
    have hmul : algebraMap (𝓞 F) (AlgebraicClosure F) (ℓ : 𝓞 F) *
        ((((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S))⁻¹ :
          ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) = 1 := by
      change algebraMap (𝓞 F) (AlgebraicClosure F) (ℓ : 𝓞 F) *
        (unramifiedOutsideMaximalField F S).val
          (((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S))⁻¹) = 1
      rw [map_natCast, map_inv₀, map_natCast, mul_inv_cancel₀ hℓbar]
    rw [hmul]
    exact isIntegral_one
  refine isUnit_iff_exists_inv.mpr ⟨⟨((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S))⁻¹,
    hinv_mem⟩, ?_⟩
  apply Subtype.ext
  change ((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S)) *
    ((ℓ : ℕ) : ↥(unramifiedOutsideMaximalField F S))⁻¹ = 1
  exact mul_inv_cancel₀ hℓne

/-- Surjectivity of `u ↦ u ^ (ℓ ^ m)` on `(sClosureIntegers F S)ˣ` when `S ⊇ S_ℓ`
(`\label{thm:dep-sclosure-h0-surj}`). -/
theorem surjective_pow_sClosureIntegers_units {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (m : ℕ) :
    Function.Surjective (fun u : (sClosureIntegers F S)ˣ ↦ u ^ (ℓ ^ m)) := by
  intro u
  obtain ⟨w, hw⟩ := exists_pow_eq_sClosureUnits hSℓ m (sClosureIntegersUnitsEquiv F S u)
  refine ⟨(sClosureIntegersUnitsEquiv F S).symm w, ?_⟩
  apply (sClosureIntegersUnitsEquiv F S).injective
  rw [map_pow, MulEquiv.apply_symm_apply, hw]

/-- **Unconditional Degree-Zero Kummer Surjectivity on `Spec 𝒪_{F_S, S}`**
(`\label{thm:dep-sclosure-h0-surj}`): for every number field `F`, prime `ℓ`, and set of places
`S ⊇ S_ℓ`, the `ℓ ^ m`-th power endomorphism on `H^0_{ét}(Spec (sClosureIntegers F S), 𝔾_m)`
is surjective. -/
theorem surjective_h0_etalePowHom_spec_sClosureIntegers {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (m : ℕ)
    [HasExt.{w} (Sheaf (smallEtaleTopology (specScheme (sClosureIntegers F S)))
      AddCommGrpCat.{u})] :
    Function.Surjective
      (Sheaf.H.map (etalePowHom (specScheme (sClosureIntegers F S)) (ℓ ^ m)) 0) :=
  surjective_h0_etalePowHom_spec (sClosureIntegers F S) ℓ m
    (surjective_pow_sClosureIntegers_units hSℓ m)

end SClosureIntegers

end PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
