module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.Henselization.Algebra
public import TauCeti.RingTheory.StrictHenselization.Algebra

import PaperLib.RingTheory.Smooth.SymmetricAlgebra
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.IndEtale

/-!
# Colimits of Formally Étale Algebras and Formal Smoothness of Ind-Étale Algebras

This module proves that `Algebra.FormallyUnramified` and `Algebra.FormallyEtale` are closed under
arbitrary colimits in `CommAlgCat R` (and hence any colimit of formally étale `R`-algebras is
formally smooth over `R`). Unpacking `TauCeti.Algebra.IndEtale`, every ind-étale `R`-algebra—and in
particular every Henselization `TauCeti.Henselization.algebra I` and strict Henselization
`TauCeti.StrictHenselization.algebra R Ω`—is formally étale and formally smooth over `R`. By
contrast, we construct the sequential colimit `Algebra.dyadicPolynomialDiagram` of smooth
polynomial algebras `Polynomial ℤ` along `X ↦ 2 * X` whose colimit in `CommAlgCat.{0} ℤ` is
`SymmetricAlgebra ℤ (Localization.Away (2 : ℤ))`, which fails to be formally smooth over `ℤ`
because `Localization.Away (2 : ℤ)` is not projective over `ℤ`.

## Main declarations

- `Algebra.FormallyUnramified.of_isColimit`, `Algebra.FormallyUnramified.of_isColimit_algEquiv`,
  `Algebra.FormallyEtale.of_isColimit`, `Algebra.FormallyEtale.of_isColimit'`,
  `Algebra.FormallyEtale.of_isColimit_algEquiv`, `Algebra.FormallyEtale.of_isColimit_algEquiv'`,
  `Algebra.FormallySmooth.of_isColimit_of_formallyEtale`,
  `Algebra.FormallySmooth.of_isColimit_of_formallyEtale'`,
  `Algebra.FormallySmooth.of_isColimit_algEquiv_of_formallyEtale`: colimit stability of formal
  unramifiedness and formal étaleness in `CommAlgCat R`, and deduced formal smoothness.
- `Algebra.IndEtale.formallyEtale`, `Algebra.IndEtale.formallySmooth`,
  `Algebra.IndEtale.formallyUnramified`, `Algebra.IndEtale.subsingleton_kaehlerDifferential`,
  `Algebra.IndEtale.subsingleton_h1Cotangent`, `Algebra.IndEtale.henselization_formallyEtale`,
  `Algebra.IndEtale.henselization_formallySmooth`,
  `Algebra.IndEtale.henselization_formallyUnramified`,
  `Algebra.IndEtale.strictHenselization_formallyEtale`,
  `Algebra.IndEtale.strictHenselization_formallySmooth`,
  `Algebra.IndEtale.strictHenselization_formallyEtale_separableClosure`,
  `Algebra.IndEtale.strictHenselization_formallySmooth_separableClosure`: formal étaleness and
  formal smoothness of ind-étale algebras, Henselizations, and strict Henselizations.
- `Algebra.not_projective_int_localization_away_two`,
  `Algebra.not_formallySmooth_int_symmetricAlgebra_localization_away_two`,
  `Algebra.dyadicPolynomialDiagram`, `Algebra.dyadicPolynomialDiagram_def`,
  `Algebra.dyadicPolynomialDiagram_obj`, `Algebra.dyadicPolynomialDiagram_map_homOfLE_succ`,
  `Algebra.dyadicPolynomialDiagram_map_homOfLE_succ_X`,
  `Algebra.smooth_dyadicPolynomialDiagram_obj`,
  `Algebra.formallySmooth_dyadicPolynomialDiagram_obj`,
  `Algebra.dyadicPolynomialCocone`, `Algebra.dyadicPolynomialCocone_def`,
  `Algebra.dyadicPolynomialCocone_pt`, `Algebra.dyadicPolynomialCocone_ι_app`,
  `Algebra.dyadicPolynomialCocone_ι_app_X`, `Algebra.dyadicPolynomialCoconeIsColimit`,
  `Algebra.not_formallySmooth_dyadicPolynomialCocone_pt`,
  `Algebra.exists_colimit_smooth_not_formallySmooth`: sequential colimit of smooth `ℤ`-algebras
  whose colimit in `CommAlgCat.{0} ℤ` is not formally smooth over `ℤ`.
- `Algebra.formallyEtale_int_rat`, `Algebra.not_etale_int_rat`: nontrivial witness separating
  ind-étale formally étale algebras from étale algebras over `ℤ`.
-/

open CategoryTheory Limits

universe u v

/-! ### Colimits of Formally Unramified and Formally Étale Algebras -/

namespace Algebra

namespace FormallyUnramified

/-- The vertex `c.pt` of any colimit cocone `c` in `CommAlgCat R` of a diagram `D` of formally
unramified `R`-algebras is formally unramified over `R`. -/
public theorem of_isColimit {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{v} R} [∀ j, FormallyUnramified R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) : FormallyUnramified R c.pt := by
  rw [iff_comp_injective]
  intro B _ _ I hI g₁ g₂ hg
  have hhom : CommAlgCat.ofHom g₁ = CommAlgCat.ofHom g₂ := by
    refine hc.hom_ext fun j ↦ CommAlgCat.hom_ext ?_
    refine FormallyUnramified.comp_injective I hI ?_
    change ((Ideal.Quotient.mkₐ R I).comp g₁).comp (c.ι.app j).hom =
      ((Ideal.Quotient.mkₐ R I).comp g₂).comp (c.ι.app j).hom
    rw [hg]
  exact congrArg CommAlgCat.Hom.hom hhom

/-- Any `R`-algebra `S` isomorphic to the vertex of a colimit cocone of formally unramified
`R`-algebras in `CommAlgCat R` is formally unramified over `R`. -/
public theorem of_isColimit_algEquiv {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{v} R} [∀ j, FormallyUnramified R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) {S : Type*} [CommRing S] [Algebra R S] (e : c.pt ≃ₐ[R] S) :
    FormallyUnramified R S :=
  have := of_isColimit hc
  of_equiv e

end FormallyUnramified

namespace FormallyEtale

/-- The vertex `c.pt` of any colimit cocone `c` in `CommAlgCat.{max u v} R` of a diagram `D` of
formally étale `R`-algebras is formally étale over `R`: uniqueness of lifts out of each stage
assembles the stagewise lifts into a cocone on `D`. -/
public theorem of_isColimit {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{max u v} R} [∀ j, FormallyEtale R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) : FormallyEtale R c.pt := by
  have : FormallyUnramified R c.pt := FormallyUnramified.of_isColimit hc
  rw [iff_comp_bijective]
  intro B _ _ I hI
  refine ⟨FormallyUnramified.comp_injective I hI, fun f ↦ ?_⟩
  choose ℓ hℓ using fun j : J ↦
    (comp_bijective R (D.obj j) I hI).2 (f.comp (c.ι.app j).hom)
  have hcompat : ∀ {i j : J} (φ : i ⟶ j), (ℓ j).comp (D.map φ).hom = ℓ i := by
    intro i j φ
    refine (comp_bijective R (D.obj i) I hI).1 ?_
    calc (Ideal.Quotient.mkₐ R I).comp ((ℓ j).comp (D.map φ).hom)
        = ((Ideal.Quotient.mkₐ R I).comp (ℓ j)).comp (D.map φ).hom := rfl
      _ = (f.comp (c.ι.app j).hom).comp (D.map φ).hom := by rw [hℓ j]
      _ = f.comp (D.map φ ≫ c.ι.app j).hom := rfl
      _ = f.comp (c.ι.app i).hom := by rw [c.w φ]
      _ = (Ideal.Quotient.mkₐ R I).comp (ℓ i) := (hℓ i).symm
  let liftCocone : Cocone D :=
    { pt := CommAlgCat.of R B
      ι :=
        { app := fun j ↦ CommAlgCat.ofHom (ℓ j)
          naturality := fun i j φ ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            exact CommAlgCat.hom_ext (hcompat φ) } }
  let L : c.pt →ₐ[R] B := (hc.desc liftCocone).hom
  refine ⟨L, ?_⟩
  have hhom :
      CommAlgCat.ofHom ((Ideal.Quotient.mkₐ R I).comp L) = CommAlgCat.ofHom f := by
    refine hc.hom_ext fun j ↦ CommAlgCat.hom_ext ?_
    calc (c.ι.app j ≫ CommAlgCat.ofHom ((Ideal.Quotient.mkₐ R I).comp L)).hom
        = (Ideal.Quotient.mkₐ R I).comp (c.ι.app j ≫ hc.desc liftCocone).hom := rfl
      _ = (Ideal.Quotient.mkₐ R I).comp (ℓ j) := by rw [hc.fac liftCocone j]; rfl
      _ = f.comp (c.ι.app j).hom := hℓ j
      _ = (c.ι.app j ≫ CommAlgCat.ofHom f).hom := rfl
  exact congrArg CommAlgCat.Hom.hom hhom

/-- Single-universe specialization of `Algebra.FormallyEtale.of_isColimit`: the vertex of any
colimit cocone in `CommAlgCat.{u} R` of formally étale `R`-algebras is formally étale over `R`. -/
public theorem of_isColimit' {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{u} R} [∀ j, FormallyEtale R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) : FormallyEtale R c.pt :=
  of_isColimit.{u, u} hc

/-- Any `R`-algebra `S` isomorphic to the vertex of a colimit cocone in `CommAlgCat.{max u v} R`
of formally étale `R`-algebras is formally étale over `R`. -/
public theorem of_isColimit_algEquiv {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{max u v} R} [∀ j, FormallyEtale R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) {S : Type*} [CommRing S] [Algebra R S] (e : c.pt ≃ₐ[R] S) :
    FormallyEtale R S :=
  have := of_isColimit hc
  of_equiv e

/-- Single-universe specialization of `Algebra.FormallyEtale.of_isColimit_algEquiv` for diagrams in
`CommAlgCat.{u} R`. -/
public theorem of_isColimit_algEquiv' {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{u} R} [∀ j, FormallyEtale R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) {S : Type*} [CommRing S] [Algebra R S] (e : c.pt ≃ₐ[R] S) :
    FormallyEtale R S :=
  of_isColimit_algEquiv.{u, u} hc e

end FormallyEtale

namespace FormallySmooth

/-- The vertex `c.pt` of any colimit cocone in `CommAlgCat.{max u v} R` of formally étale
`R`-algebras is formally smooth over `R`. -/
public theorem of_isColimit_of_formallyEtale {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{max u v} R} [∀ j, FormallyEtale R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) : FormallySmooth R c.pt := by
  have := FormallyEtale.of_isColimit hc
  infer_instance

/-- Single-universe specialization of `Algebra.FormallySmooth.of_isColimit_of_formallyEtale` for
diagrams in `CommAlgCat.{u} R`. -/
public theorem of_isColimit_of_formallyEtale' {R : Type u} [CommRing R] {J : Type*} [Category* J]
    {D : J ⥤ CommAlgCat.{u} R} [∀ j, FormallyEtale R (D.obj j)] {c : Cocone D}
    (hc : IsColimit c) : FormallySmooth R c.pt :=
  of_isColimit_of_formallyEtale.{u, u} hc

/-- Any `R`-algebra `S` isomorphic to the vertex of a colimit cocone in `CommAlgCat.{max u v} R`
of formally étale `R`-algebras is formally smooth over `R`. -/
public theorem of_isColimit_algEquiv_of_formallyEtale {R : Type u} [CommRing R] {J : Type*}
    [Category* J] {D : J ⥤ CommAlgCat.{max u v} R} [∀ j, FormallyEtale R (D.obj j)]
    {c : Cocone D} (hc : IsColimit c) {S : Type*} [CommRing S] [Algebra R S]
    (e : c.pt ≃ₐ[R] S) : FormallySmooth R S := by
  have := FormallyEtale.of_isColimit_algEquiv hc e
  infer_instance

end FormallySmooth

end Algebra

/-! ### Ind-Étale Algebras, Henselizations, and Strict Henselizations -/

namespace Algebra.IndEtale

open TauCeti.Algebra (IndEtale)
open TauCeti

/-- Every ind-étale `R`-algebra `S` is formally étale over `R`, as a small filtered colimit in
`CommAlgCat.{u} R` of étale (hence formally étale) `R`-algebras. -/
scoped instance formallyEtale {R S : Type u} [CommRing R] [CommRing S] [_root_.Algebra R S]
    [IndEtale R S] : _root_.Algebra.FormallyEtale R S := by
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  have (j : J) : _root_.Algebra.FormallyEtale R (pres.diag.obj j) := by
    have := hD j
    infer_instance
  exact _root_.Algebra.FormallyEtale.of_isColimit' pres.isColimit

/-- Every ind-étale `R`-algebra `S` is formally smooth over `R`. -/
theorem formallySmooth (R S : Type u) [CommRing R] [CommRing S] [_root_.Algebra R S]
    [IndEtale R S] : _root_.Algebra.FormallySmooth R S :=
  inferInstance

/-- Every ind-étale `R`-algebra `S` is formally unramified over `R`. -/
theorem formallyUnramified (R S : Type u) [CommRing R] [CommRing S] [_root_.Algebra R S]
    [IndEtale R S] : _root_.Algebra.FormallyUnramified R S :=
  inferInstance

/-- The module of Kähler differentials `Ω[S⁄R]` of an ind-étale `R`-algebra `S` is trivial. -/
theorem subsingleton_kaehlerDifferential (R S : Type u) [CommRing R] [CommRing S]
    [_root_.Algebra R S] [IndEtale R S] : Subsingleton Ω[S⁄R] :=
  inferInstance

/-- The first André–Quillen cotangent homology `H¹(L_{S/R})` of an ind-étale `R`-algebra `S` is
trivial. -/
theorem subsingleton_h1Cotangent (R S : Type u) [CommRing R] [CommRing S] [_root_.Algebra R S]
    [IndEtale R S] : Subsingleton (_root_.Algebra.H1Cotangent R S) :=
  inferInstance

/-- For every ideal `I` of a commutative ring `R`, the Henselization
`TauCeti.Henselization.algebra I` is formally étale over `R`. -/
theorem henselization_formallyEtale {R : Type u} [CommRing R] (I : Ideal R) :
    _root_.Algebra.FormallyEtale R (Henselization.algebra I) :=
  inferInstance

/-- For every ideal `I` of a commutative ring `R`, the Henselization
`TauCeti.Henselization.algebra I` is formally smooth over `R`. -/
theorem henselization_formallySmooth {R : Type u} [CommRing R] (I : Ideal R) :
    _root_.Algebra.FormallySmooth R (Henselization.algebra I) :=
  inferInstance

/-- For every ideal `I` of a commutative ring `R`, the Henselization
`TauCeti.Henselization.algebra I` is formally unramified over `R`. -/
theorem henselization_formallyUnramified {R : Type u} [CommRing R] (I : Ideal R) :
    _root_.Algebra.FormallyUnramified R (Henselization.algebra I) :=
  inferInstance

/-- For every commutative `R`-algebra `Ω`, the colimit `TauCeti.StrictHenselization.algebra R Ω`
of pointed étale neighbourhoods of `R → Ω` is formally étale over `R`. -/
theorem strictHenselization_formallyEtale (R Ω : Type u) [CommRing R] [CommRing Ω]
    [_root_.Algebra R Ω] : _root_.Algebra.FormallyEtale R (StrictHenselization.algebra R Ω) :=
  inferInstance

/-- For every commutative `R`-algebra `Ω`, the colimit `TauCeti.StrictHenselization.algebra R Ω`
of pointed étale neighbourhoods of `R → Ω` is formally smooth over `R`. -/
theorem strictHenselization_formallySmooth (R Ω : Type u) [CommRing R] [CommRing Ω]
    [_root_.Algebra R Ω] : _root_.Algebra.FormallySmooth R (StrictHenselization.algebra R Ω) :=
  inferInstance

/-- For a local ring `R`, its strict Henselization
`TauCeti.StrictHenselization.algebra R (SeparableClosure (IsLocalRing.ResidueField R))` is
formally étale over `R`. -/
theorem strictHenselization_formallyEtale_separableClosure (R : Type u) [CommRing R]
    [IsLocalRing R] :
    _root_.Algebra.FormallyEtale R
      (StrictHenselization.algebra R (SeparableClosure (IsLocalRing.ResidueField R))) :=
  inferInstance

/-- For a local ring `R`, its strict Henselization
`TauCeti.StrictHenselization.algebra R (SeparableClosure (IsLocalRing.ResidueField R))` is
formally smooth over `R`. -/
theorem strictHenselization_formallySmooth_separableClosure (R : Type u) [CommRing R]
    [IsLocalRing R] :
    _root_.Algebra.FormallySmooth R
      (StrictHenselization.algebra R (SeparableClosure (IsLocalRing.ResidueField R))) :=
  inferInstance

end Algebra.IndEtale

/-! ### Failure of Colimit Stability for Formally Smooth Algebras -/

namespace Algebra

/-- The dyadic localization `Localization.Away (2 : ℤ)` (`ℤ[1/2]`) is not projective as a
`ℤ`-module: any `ℤ`-linear section into a free module `_ →₀ ℤ` would force a nonzero coordinate of
`1` to be divisible by `2 ^ k` for every `k : ℕ`. -/
theorem not_projective_int_localization_away_two :
    ¬ Module.Projective ℤ (Localization.Away (2 : ℤ)) := by
  intro hproj
  obtain ⟨s, hs⟩ := hproj.out
  have h1_ne : (1 : Localization.Away (2 : ℤ)) ≠ 0 := by
    intro h0
    have hsub : Subsingleton (Localization.Away (2 : ℤ)) := subsingleton_of_zero_eq_one h0.symm
    rw [IsLocalization.subsingleton_iff (M := Submonoid.powers (2 : ℤ))
      (S := Localization.Away (2 : ℤ))] at hsub
    obtain ⟨n, hn⟩ := hsub
    exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hn
  have hs1_ne : s 1 ≠ 0 := by
    intro h0
    have hcomb : Finsupp.linearCombination ℤ _root_.id (s 1) = (1 : Localization.Away (2 : ℤ)) :=
      hs 1
    rw [h0, map_zero] at hcomb
    exact h1_ne hcomb.symm
  obtain ⟨x₀, hx₀⟩ := Finsupp.ne_iff.mp hs1_ne
  set c : ℤ := s 1 x₀
  have hc_ne : c ≠ 0 := hx₀
  let u : Localization.Away (2 : ℤ) := IsLocalization.Away.invSelf (2 : ℤ) ^ c.natAbs
  have hu : ((2 : ℤ) ^ c.natAbs) • u = (1 : Localization.Away (2 : ℤ)) := by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
    have h2 : (2 : Localization.Away (2 : ℤ)) = algebraMap ℤ (Localization.Away (2 : ℤ)) 2 :=
      (map_ofNat _ 2).symm
    rw [h2, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  have hdvd : (2 : ℤ) ^ c.natAbs ∣ c := by
    refine ⟨s u x₀, ?_⟩
    have hlin := congrArg (fun f : Localization.Away (2 : ℤ) →₀ ℤ ↦ f x₀)
      (s.map_smul ((2 : ℤ) ^ c.natAbs) u)
    rw [hu, Finsupp.smul_apply, smul_eq_mul] at hlin
    exact hlin
  have hle : (2 ^ c.natAbs : ℕ) ≤ c.natAbs := by
    have habs : ((2 : ℤ) ^ c.natAbs).natAbs ≤ c.natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdvd hc_ne
    simpa using habs
  exact (Nat.lt_two_pow_self (n := c.natAbs)).not_ge hle

/-- The symmetric algebra `SymmetricAlgebra ℤ (Localization.Away (2 : ℤ))` is not formally smooth
over `ℤ`. -/
theorem not_formallySmooth_int_symmetricAlgebra_localization_away_two :
    ¬ FormallySmooth ℤ (SymmetricAlgebra ℤ (Localization.Away (2 : ℤ))) := by
  rw [SymmetricAlgebra.formallySmooth_iff]
  exact not_projective_int_localization_away_two

/-- The sequential diagram `ℕ ⥤ CommAlgCat.{0} ℤ` whose stages are `Polynomial ℤ` and whose step
morphisms `k ⟶ k + 1` send `X ↦ 2 * X`. -/
noncomputable def dyadicPolynomialDiagram : ℕ ⥤ CommAlgCat.{0} ℤ :=
  Functor.ofSequence (X := fun _ ↦ CommAlgCat.of ℤ (Polynomial ℤ))
    fun _ ↦ CommAlgCat.ofHom (Polynomial.aeval (2 * Polynomial.X : Polynomial ℤ))

/-- Defining equation for `Algebra.dyadicPolynomialDiagram`. -/
theorem dyadicPolynomialDiagram_def :
    dyadicPolynomialDiagram =
      Functor.ofSequence (X := fun _ ↦ CommAlgCat.of ℤ (Polynomial ℤ))
        fun _ ↦ CommAlgCat.ofHom (Polynomial.aeval (2 * Polynomial.X : Polynomial ℤ)) :=
  rfl

/-- Every stage `dyadicPolynomialDiagram.obj k` is `CommAlgCat.of ℤ (Polynomial ℤ)`. -/
@[simp, grind =]
theorem dyadicPolynomialDiagram_obj (k : ℕ) :
    dyadicPolynomialDiagram.obj k = CommAlgCat.of ℤ (Polynomial ℤ) :=
  rfl

/-- Each transition step `k ⟶ k + 1` in `dyadicPolynomialDiagram` is `Polynomial.aeval (2 * X)`. -/
@[simp, grind =]
theorem dyadicPolynomialDiagram_map_homOfLE_succ (k : ℕ) :
    (dyadicPolynomialDiagram.map (homOfLE (Nat.le_add_right k 1))).hom =
      Polynomial.aeval (2 * Polynomial.X : Polynomial ℤ) :=
  congrArg CommAlgCat.Hom.hom
    (Functor.ofSequence_map_homOfLE_succ
      (X := fun _ ↦ CommAlgCat.of ℤ (Polynomial ℤ))
      (fun _ ↦ CommAlgCat.ofHom (Polynomial.aeval (2 * Polynomial.X : Polynomial ℤ))) k)

/-- Each transition step `k ⟶ k + 1` in `dyadicPolynomialDiagram` maps `Polynomial.X` to
`2 * Polynomial.X`. -/
@[grind =]
theorem dyadicPolynomialDiagram_map_homOfLE_succ_X (k : ℕ) :
    (dyadicPolynomialDiagram.map (homOfLE (Nat.le_add_right k 1))).hom Polynomial.X =
      (2 * Polynomial.X : Polynomial ℤ) := by
  have h := congrArg (fun f ↦ f.hom Polynomial.X)
    (Functor.ofSequence_map_homOfLE_succ
      (X := fun _ ↦ CommAlgCat.of ℤ (Polynomial ℤ))
      (fun _ ↦ CommAlgCat.ofHom (Polynomial.aeval (2 * Polynomial.X : Polynomial ℤ))) k)
  exact h.trans (Polynomial.aeval_X (2 * Polynomial.X : Polynomial ℤ))

/-- Every stage of `Algebra.dyadicPolynomialDiagram` is smooth over `ℤ`. -/
theorem smooth_dyadicPolynomialDiagram_obj (k : ℕ) :
    Smooth ℤ (dyadicPolynomialDiagram.obj k) :=
  Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1))

/-- Every stage of `Algebra.dyadicPolynomialDiagram` is formally smooth over `ℤ`. -/
theorem formallySmooth_dyadicPolynomialDiagram_obj (k : ℕ) :
    FormallySmooth ℤ (dyadicPolynomialDiagram.obj k) := by
  have := smooth_dyadicPolynomialDiagram_obj k
  infer_instance

private theorem two_smul_invSelf_pow_succ (k : ℕ) :
    (2 : ℤ) • (IsLocalization.Away.invSelf (2 : ℤ) ^ (k + 1)) =
      (IsLocalization.Away.invSelf (2 : ℤ) ^ k : Localization.Away (2 : ℤ)) := by
  rw [zsmul_eq_mul, Int.cast_ofNat, pow_succ', ← mul_assoc]
  have h2 : (2 : Localization.Away (2 : ℤ)) = algebraMap ℤ (Localization.Away (2 : ℤ)) 2 :=
    (map_ofNat _ 2).symm
  rw [h2, IsLocalization.Away.mul_invSelf, one_mul]

/-- Cocone on `Algebra.dyadicPolynomialDiagram` with vertex
`CommAlgCat.of ℤ (SymmetricAlgebra ℤ (Localization.Away (2 : ℤ)))` sending the stage-`k` generator
`X` to `SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ)) (2⁻¹ ^ k)`. -/
noncomputable def dyadicPolynomialCocone : Cocone dyadicPolynomialDiagram where
  pt := CommAlgCat.of ℤ (SymmetricAlgebra ℤ (Localization.Away (2 : ℤ)))
  ι := NatTrans.ofSequence
    (fun k ↦ CommAlgCat.ofHom (Polynomial.aeval
      (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
        (IsLocalization.Away.invSelf (2 : ℤ) ^ k))))
    fun k ↦ by
      refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
      change (Polynomial.aeval
          (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
            (IsLocalization.Away.invSelf (2 : ℤ) ^ (k + 1))))
          ((dyadicPolynomialDiagram.map (homOfLE (Nat.le_add_right k 1))).hom Polynomial.X) =
        (Polynomial.aeval
          (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
            (IsLocalization.Away.invSelf (2 : ℤ) ^ k))) Polynomial.X
      rw [dyadicPolynomialDiagram_map_homOfLE_succ_X, map_mul, map_ofNat,
        Polynomial.aeval_X, Polynomial.aeval_X]
      have hsmul := congrArg (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ)))
        (two_smul_invSelf_pow_succ k)
      rw [LinearMap.map_smul, zsmul_eq_mul, Int.cast_ofNat] at hsmul
      exact hsmul

/-- Defining equation for `Algebra.dyadicPolynomialCocone`. -/
theorem dyadicPolynomialCocone_def :
    dyadicPolynomialCocone.pt =
        CommAlgCat.of ℤ (SymmetricAlgebra ℤ (Localization.Away (2 : ℤ))) ∧
      ∀ k : ℕ, (dyadicPolynomialCocone.ι.app k).hom =
        Polynomial.aeval (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
          (IsLocalization.Away.invSelf (2 : ℤ) ^ k)) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The vertex of `Algebra.dyadicPolynomialCocone` is
`CommAlgCat.of ℤ (SymmetricAlgebra ℤ (Localization.Away (2 : ℤ)))`. -/
@[simp, grind =]
theorem dyadicPolynomialCocone_pt :
    dyadicPolynomialCocone.pt =
      CommAlgCat.of ℤ (SymmetricAlgebra ℤ (Localization.Away (2 : ℤ))) :=
  rfl

/-- The `k`-th leg of `Algebra.dyadicPolynomialCocone` evaluates at `ι (2⁻¹ ^ k)`. -/
@[simp, grind =]
theorem dyadicPolynomialCocone_ι_app (k : ℕ) :
    (dyadicPolynomialCocone.ι.app k).hom =
      Polynomial.aeval (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
        (IsLocalization.Away.invSelf (2 : ℤ) ^ k)) :=
  rfl

/-- Evaluation of the `k`-th leg of `Algebra.dyadicPolynomialCocone` at `Polynomial.X`. -/
@[grind =]
theorem dyadicPolynomialCocone_ι_app_X (k : ℕ) :
    dyadicPolynomialCocone.ι.app k Polynomial.X =
      SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
        (IsLocalization.Away.invSelf (2 : ℤ) ^ k) :=
  Polynomial.aeval_X
    (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
      (IsLocalization.Away.invSelf (2 : ℤ) ^ k))

private theorem dyadic_step_pow {M : Type*} [Semiring M] [Algebra ℤ M] {b : ℕ → M}
    (hb : ∀ k, (2 : ℤ) • b (k + 1) = b k) (k d : ℕ) :
    ((2 : ℤ) ^ d) • b (k + d) = b k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_smul, ← add_assoc, hb (k + d), ih]

private noncomputable def dyadicFun {M : Type*} [Semiring M] [Algebra ℤ M] (b : ℕ → M)
    (x : Localization.Away (2 : ℤ)) : M :=
  (IsLocalization.Away.sec (2 : ℤ) x).1 • b (IsLocalization.Away.sec (2 : ℤ) x).2

private theorem dyadicFun_eq {M : Type*} [Semiring M] [Algebra ℤ M] {b : ℕ → M}
    (hb : ∀ k, (2 : ℤ) • b (k + 1) = b k) (x : Localization.Away (2 : ℤ)) (a : ℤ) (k : ℕ)
    (hxk : x * algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ k) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) a) :
    dyadicFun b x = a • b k := by
  let a₀ := (IsLocalization.Away.sec (2 : ℤ) x).1
  let k₀ := (IsLocalization.Away.sec (2 : ℤ) x).2
  have hx₀ : x * algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ k₀) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) a₀ := IsLocalization.Away.sec_spec (2 : ℤ) x
  have halg : algebraMap ℤ (Localization.Away (2 : ℤ)) (a₀ * (2 : ℤ) ^ k) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) (a * (2 : ℤ) ^ k₀) := by
    rw [map_mul, map_mul, ← hx₀, ← hxk]
    ring
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (x := (2 : ℤ)) halg
  have heq : a₀ * (2 : ℤ) ^ k = a * (2 : ℤ) ^ k₀ :=
    mul_left_cancel₀ (pow_ne_zero m (by decide : (2 : ℤ) ≠ 0)) hm
  calc dyadicFun b x = a₀ • b k₀ := rfl
    _ = a₀ • (((2 : ℤ) ^ k) • b (k₀ + k)) := by rw [dyadic_step_pow hb k₀ k]
    _ = (a₀ * (2 : ℤ) ^ k) • b (k₀ + k) := (mul_smul _ _ _).symm
    _ = (a * (2 : ℤ) ^ k₀) • b (k + k₀) := by rw [heq, add_comm k₀ k]
    _ = a • (((2 : ℤ) ^ k₀) • b (k + k₀)) := mul_smul _ _ _
    _ = a • b k := by rw [dyadic_step_pow hb k k₀]

private noncomputable def dyadicLinearLift {M : Type*} [Semiring M] [Algebra ℤ M] (b : ℕ → M)
    (hb : ∀ k, (2 : ℤ) • b (k + 1) = b k) : Localization.Away (2 : ℤ) →ₗ[ℤ] M where
  toFun := dyadicFun b
  map_add' x y := by
    obtain ⟨m, a, hx⟩ := IsLocalization.Away.surj (2 : ℤ) x
    obtain ⟨n, c, hy⟩ := IsLocalization.Away.surj (2 : ℤ) y
    rw [← map_pow] at hx hy
    have hxy : (x + y) * algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ (m + n)) =
        algebraMap ℤ (Localization.Away (2 : ℤ)) (a * (2 : ℤ) ^ n + c * (2 : ℤ) ^ m) := by
      calc (x + y) * algebraMap ℤ _ ((2 : ℤ) ^ (m + n))
          = x * algebraMap ℤ _ ((2 : ℤ) ^ m) * algebraMap ℤ _ ((2 : ℤ) ^ n) +
              y * algebraMap ℤ _ ((2 : ℤ) ^ n) * algebraMap ℤ _ ((2 : ℤ) ^ m) := by
            rw [pow_add, map_mul]
            ring
        _ = algebraMap ℤ _ (a * (2 : ℤ) ^ n + c * (2 : ℤ) ^ m) := by
            rw [hx, hy, map_add, map_mul, map_mul]
    rw [dyadicFun_eq hb x a m hx, dyadicFun_eq hb y c n hy,
      dyadicFun_eq hb (x + y) _ (m + n) hxy, add_smul, mul_smul, mul_smul,
      dyadic_step_pow hb m n, add_comm m n, dyadic_step_pow hb n m]
  map_smul' r x := by
    obtain ⟨m, a, hx⟩ := IsLocalization.Away.surj (2 : ℤ) x
    rw [← map_pow] at hx
    have hrx : (r • x) * algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ m) =
        algebraMap ℤ (Localization.Away (2 : ℤ)) (r * a) := by
      have hr : (r : Localization.Away (2 : ℤ)) = algebraMap ℤ (Localization.Away (2 : ℤ)) r := by
        simp
      rw [zsmul_eq_mul, hr, mul_assoc, hx, ← map_mul]
    rw [RingHom.id_apply, dyadicFun_eq hb x a m hx, dyadicFun_eq hb (r • x) (r * a) m hrx,
      mul_smul]

private theorem dyadicLinearLift_invSelf_pow {M : Type*} [Semiring M] [Algebra ℤ M] (b : ℕ → M)
    (hb : ∀ k, (2 : ℤ) • b (k + 1) = b k) (k : ℕ) :
    dyadicLinearLift b hb (IsLocalization.Away.invSelf (2 : ℤ) ^ k) = b k := by
  have hxk : IsLocalization.Away.invSelf (2 : ℤ) ^ k *
      algebraMap ℤ (Localization.Away (2 : ℤ)) ((2 : ℤ) ^ k) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) 1 := by
    rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow, map_one]
  simpa [dyadicLinearLift] using dyadicFun_eq hb _ 1 k hxk

private theorem dyadic_linearMap_ext {M : Type*} [Semiring M] [Algebra ℤ M]
    {f₁ f₂ : Localization.Away (2 : ℤ) →ₗ[ℤ] M}
    (h : ∀ k : ℕ, f₁ (IsLocalization.Away.invSelf (2 : ℤ) ^ k) =
      f₂ (IsLocalization.Away.invSelf (2 : ℤ) ^ k)) : f₁ = f₂ := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨k, a, hxk⟩ := IsLocalization.Away.surj (2 : ℤ) x
  have hx_eq : x = a • (IsLocalization.Away.invSelf (2 : ℤ) ^ k) := by
    have ha : (a : Localization.Away (2 : ℤ)) = algebraMap ℤ (Localization.Away (2 : ℤ)) a := by
      simp
    rw [zsmul_eq_mul, ha, ← hxk, mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  rw [hx_eq, f₁.map_smul, f₂.map_smul, h k]

/-- `Algebra.dyadicPolynomialCocone` is a colimit cocone in `CommAlgCat.{0} ℤ`: compatible
sequences of elements `(b_k)_{k : ℕ}` in a commutative `ℤ`-algebra `B` with `2 * b_{k+1} = b_k`
correspond bijectively to `ℤ`-linear maps `Localization.Away (2 : ℤ) →ₗ[ℤ] B` and hence to
`ℤ`-algebra homomorphisms `SymmetricAlgebra ℤ (Localization.Away (2 : ℤ)) →ₐ[ℤ] B`. -/
@[no_expose]
noncomputable def dyadicPolynomialCoconeIsColimit : IsColimit dyadicPolynomialCocone where
  desc s :=
    CommAlgCat.ofHom <| SymmetricAlgebra.lift <|
      dyadicLinearLift (fun k ↦ (s.ι.app k).hom Polynomial.X) fun k ↦ by
        let g : Polynomial ℤ →ₐ[ℤ] s.pt := (s.ι.app (k + 1)).hom
        have hw := congrArg (fun f : dyadicPolynomialDiagram.obj k ⟶ s.pt ↦ f.hom Polynomial.X)
          (s.w (homOfLE (Nat.le_add_right k 1)))
        change g ((dyadicPolynomialDiagram.map (homOfLE (Nat.le_add_right k 1))).hom Polynomial.X) =
          (s.ι.app k).hom Polynomial.X at hw
        rw [dyadicPolynomialDiagram_map_homOfLE_succ_X, map_mul, map_ofNat] at hw
        rw [Algebra.smul_def, map_ofNat]
        exact hw
  fac s k := by
    refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
    change SymmetricAlgebra.lift _ (dyadicPolynomialCocone.ι.app k Polynomial.X) =
      (s.ι.app k).hom Polynomial.X
    rw [dyadicPolynomialCocone_ι_app_X, SymmetricAlgebra.lift_ι_apply]
    exact dyadicLinearLift_invSelf_pow _ _ k
  uniq s m hm := by
    refine CommAlgCat.hom_ext (SymmetricAlgebra.algHom_ext (dyadic_linearMap_ext fun k ↦ ?_))
    change m.hom (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
        (IsLocalization.Away.invSelf (2 : ℤ) ^ k)) =
      SymmetricAlgebra.lift _ (SymmetricAlgebra.ι ℤ (Localization.Away (2 : ℤ))
        (IsLocalization.Away.invSelf (2 : ℤ) ^ k))
    rw [SymmetricAlgebra.lift_ι_apply, dyadicLinearLift_invSelf_pow]
    have hmk := congrArg (fun f : dyadicPolynomialDiagram.obj k ⟶ s.pt ↦ f.hom Polynomial.X) (hm k)
    change m.hom (dyadicPolynomialCocone.ι.app k Polynomial.X) =
      (s.ι.app k).hom Polynomial.X at hmk
    rwa [dyadicPolynomialCocone_ι_app_X] at hmk

/-- The colimit vertex `dyadicPolynomialCocone.pt` is not formally smooth over `ℤ`. -/
theorem not_formallySmooth_dyadicPolynomialCocone_pt :
    ¬ FormallySmooth ℤ dyadicPolynomialCocone.pt :=
  not_formallySmooth_int_symmetricAlgebra_localization_away_two

/-- Failure of colimit stability for general smooth and formally smooth algebras: there exists a
sequential diagram `D : ℕ ⥤ CommAlgCat.{0} ℤ` with colimit cocone `c` such that every stage
`D.obj k` is smooth (hence formally smooth) over `ℤ`, yet `c.pt` is not formally smooth over `ℤ`. -/
theorem exists_colimit_smooth_not_formallySmooth :
    ∃ (D : ℕ ⥤ CommAlgCat.{0} ℤ) (c : Cocone D),
      Nonempty (IsColimit c) ∧ (∀ k : ℕ, Smooth ℤ (D.obj k)) ∧ ¬ FormallySmooth ℤ c.pt :=
  ⟨dyadicPolynomialDiagram, dyadicPolynomialCocone, ⟨dyadicPolynomialCoconeIsColimit⟩,
    smooth_dyadicPolynomialDiagram_obj, not_formallySmooth_dyadicPolynomialCocone_pt⟩

end Algebra

/-! ### Nontrivial Ind-Étale Separation Witness -/

namespace Algebra

/-- Nontrivial ind-étale witness: `ℚ` is formally étale (hence formally smooth) over `ℤ` via
`Algebra.IndEtale.formallyEtale`. -/
theorem formallyEtale_int_rat : FormallyEtale ℤ ℚ := by
  have : TauCeti.Algebra.IndEtale ℤ ℚ :=
    TauCeti.Algebra.IndEtale.of_isLocalization (nonZeroDivisors ℤ)
  exact IndEtale.formallyEtale

/-- Separation witness: although `ℚ` is ind-étale and formally étale over `ℤ`, `ℚ` is not étale
over `ℤ` because `ℚ` is not finitely generated as a `ℤ`-algebra. -/
theorem not_etale_int_rat : ¬ Etale ℤ ℚ := by
  intro het
  have : FiniteType ℤ ℚ := inferInstance
  obtain ⟨s, hs⟩ := ‹FiniteType ℤ ℚ›.out
  let D : ℕ := ∏ x ∈ s, x.den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ x.den_pos
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (D + 1)
  have hp_gt : D < p := Nat.lt_of_succ_le hp_le
  have hden : ∀ y ∈ Algebra.adjoin ℤ (s : Set ℚ), ∃ n : ℕ, y.den ∣ D ^ n := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      exact ⟨1, by simpa only [pow_one] using Finset.dvd_prod_of_mem Rat.den hx⟩
    · intro r
      exact ⟨0, by simp⟩
    · rintro a b - - ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, (Rat.add_den_dvd a b).trans ?_⟩
      rw [pow_add]
      exact mul_dvd_mul hm hn
    · rintro a b - - ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, (Rat.mul_den_dvd a b).trans ?_⟩
      rw [pow_add]
      exact mul_dvd_mul hm hn
  have hmem : (p : ℚ)⁻¹ ∈ Algebra.adjoin ℤ (s : Set ℚ) := by
    rw [hs]
    trivial
  obtain ⟨n, hn⟩ := hden (p : ℚ)⁻¹ hmem
  have hp_dvd_den : p ∣ ((p : ℚ)⁻¹).den := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hmul : (p : ℚ) * (((p : ℚ)⁻¹).num : ℚ) = (((p : ℚ)⁻¹).den : ℚ) := by
      rw [← Rat.mul_den_eq_num, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    have hint : (p : ℤ) * ((p : ℚ)⁻¹).num = (((p : ℚ)⁻¹).den : ℤ) := by exact_mod_cast hmul
    exact Int.natCast_dvd_natCast.mp ⟨((p : ℚ)⁻¹).num, hint.symm⟩
  have hp_dvd_D : p ∣ D := hp_prime.dvd_of_dvd_pow (hp_dvd_den.trans hn)
  exact (Nat.le_of_dvd hD_pos hp_dvd_D).not_gt hp_gt

end Algebra
