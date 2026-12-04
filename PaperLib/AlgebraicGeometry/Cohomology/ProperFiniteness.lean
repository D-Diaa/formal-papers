module

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

import PaperLib.AlgebraicGeometry.Cohomology.ProperFinitenessProof
import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Presheaf
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective

/-!
# Grothendieck's Proper Coherence and Finiteness Theorem for Higher Direct Images

This module establishes the (under standard Lean axioms) affine-base bridge identifying global
sections of
quasi-coherent higher direct images `Γ(R^q f_* M, ⊤)` with sheaf cohomology `H^q(X, M)`, proves
base cases under standard Lean axioms (finite morphisms, closed immersions, identities, and
twisting sheaves on
`ℙ^{n+1}_R`) and (under standard Lean axioms) hypothesis-sharpness counterexamples (affine line
`𝔸¹_ℚ
⟶ Spec ℚ`
dropping properness, and infinite free quasi-coherent sheaf `tilde (ℕ →₀ ℚ)` on `Spec ℚ` dropping
coherence), proves Grothendieck's coherence theorem for higher direct images along proper
morphisms under standard Lean axioms, and derives its standard finiteness consequences.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.higherDirectImageGlobalSectionsLinearEquivCohomology`,
  `AlgebraicGeometry.Scheme.Modules.moduleFinite_cohomology_of_isCoherent_higherDirectImage`: proved
  under standard Lean axioms, affine-base comparison `Γ(R^q f_* M, ⊤) ≃ₗ[R] H^q(X, M)` for
  quasi-compact
  quasi-separated `f : X ⟶ Spec R` and finite-generation transfer from coherence of `R^q f_* M`.
* `AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_of_isFinite`,
  `AlgebraicGeometry.Scheme.Modules.moduleFinite_cohomology_of_isFinite`,
  `AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_id`,
  `Module.Basis.moduleFinite_cohomology_twistingSheaf_of_card_eq`,
  `AlgebraicGeometry.finiteDimensional_cohomology_projectiveLine_twistingSheaf_rat`,
  `AlgebraicGeometry.projectivePlane_rat_finiteDimensional_and_nontrivial_witness`:
  base cases under standard Lean axioms for finite morphisms, closed immersions, identities, and
  twisting sheaves
  on projective spaces `ℙ^{n+1}_R`, `ℙ¹_ℚ`, and `ℙ²_ℚ`.
* `AlgebraicGeometry.affineLine_rat_not_isProper_sharpness_witness`,
  `AlgebraicGeometry.spec_rat_nonCoherent_sharpness_witness`: proved under standard Lean axioms,
  hypothesis-sharpness counterexamples refuting coherence of `R^0 f_* M` and finiteness of
  `H^0(X, M)` when properness or coherence is dropped.
* `AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_of_isProper`:
  pure-proof under standard Lean axioms of Grothendieck's coherence theorem for higher direct
  images of coherent sheaves
  along proper morphisms into locally Noetherian targets (EGA III₁, Théorème 3.2.1).
* `AlgebraicGeometry.Scheme.Hom.isCoherent_pushforward_of_isProper`,
  `AlgebraicGeometry.Scheme.Hom.isFinitePresentation_higherDirectImage_of_isProper`,
  `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_higherDirectImage_of_isProper`,
  `AlgebraicGeometry.Scheme.Hom.isFiniteType_higherDirectImage_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.moduleFinite_cohomology_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.moduleFinite_globalSections_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.finiteDimensional_globalSections_of_isProper`,
  `AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_of_isProjectiveOver`,
  `AlgebraicGeometry.Scheme.Modules.moduleFinite_cohomology_of_isProjectiveOver`,
  `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_of_isProjectiveOver`,
  `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_finiteLocallyFree_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper`,
  `AlgebraicGeometry.Scheme.Hom.exists_isZero_higherDirectImage_and_isCoherent_of_isProper`:
  consequences under standard Lean axioms of Grothendieck's proper coherence theorem.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

/-! ### Section 1 — standard Lean axioms Higher Direct Image / Affine-Base Cohomology Bridge -/

section AffineBaseBridge

private def restrictGlobalRing {Y : Scheme.{u}} (U : Y.Opens) (r : Γ(Y, ⊤)) :
    Y.ringCatSheaf.obj.obj (op U) :=
  Y.presheaf.map U.leTop.op r

private def higherDirectImagePresheafToCohomologyOn {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (q : ℕ) (V : Y.Opens) :
    ((f.higherDirectImagePresheaf q).obj M).obj (op V) →+
      Scheme.Modules.cohomologyOn M q (f ⁻¹ᵁ V) :=
  ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V)).hom

private lemma higherDirectImagePresheafToCohomologyOn_bijective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (q : ℕ) (V : Y.Opens) :
    Function.Bijective (higherDirectImagePresheafToCohomologyOn f M q V) :=
  ConcreteCategory.bijective_of_isIso
    ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V))

private lemma higherDirectImagePresheafToCohomologyOn_smul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (q : ℕ) (V : Y.Opens) (r : Γ(Y, ⊤))
    (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    higherDirectImagePresheafToCohomologyOn f M q V (restrictGlobalRing V r • x) =
      f.appTop r • higherDirectImagePresheafToCohomologyOn f M q V x :=
  f.higherDirectImagePresheafToPresheafIso_hom_app_smul M q r V x

private lemma isLocalizedModule_higherDirectImagePresheaf_map_basicOpen {X Y : Scheme.{u}}
    (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (g : Γ(Y, ⊤)) :
    let P : PresheafOfModulesOfCommRing.{u} Y.presheaf := (f.higherDirectImagePresheaf q).obj M
    IsLocalizedModule (.powers g) (P.map (homOfLE (Y.basicOpen_le g)).op).hom :=
  f.isLocalizedModule_higherDirectImagePresheaf_map_basicOpen M q g

private lemma bijective_higherDirectImagePresheaf_unit_app_top {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    Function.Bijective
      (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
        ((f.higherDirectImagePresheaf q).obj M)).app (op ⊤)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  exact (isAffineOpen_top Y).bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _
    (f.isLocalizedModule_higherDirectImagePresheaf_map_basicOpen M q)

private lemma baseRingToGlobalSections_spec_self (R : Type u) [CommRing R] (r : R) :
    Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
      (Scheme.ΓSpecIso (.of R)).inv r := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply, specOverSpec_over]
  have hid : (CommRingCat.ofHom (algebraMap R R) : CommRingCat.of R ⟶ CommRingCat.of R) =
      𝟙 (CommRingCat.of R) := rfl
  rw [hid, Spec.map_id, Scheme.Hom.id_appTop]
  rfl

private def specGlobalSectionsLinearEquivModuleSpecΓ (R : Type u) [CommRing R]
    (N : (Spec (.of R)).Modules) :
    Γ(N, ⊤) ≃ₗ[R] (moduleSpecΓFunctor (R := .of R)).obj N where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
      baseRingToGlobalSections_spec_self]
    rfl

namespace AlgebraicGeometry.Scheme.Modules

/-- **Under standard Lean axioms, affine-base cohomology bridge**: for a quasi-compact,
quasi-separated morphism `f = (X ↘ Spec R)` and a quasi-coherent `𝒪_X`-module `M`, the
`R`-module of global sections of the higher direct image `R^q f_* M` on `Spec R` is canonically
`R`-linearly equivalent to the sheaf cohomology `H^q(X, M)`. -/
def higherDirectImageGlobalSectionsLinearEquivCohomology
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    Γ(((X ↘ Spec (.of R)).higherDirectImage q).obj M, ⊤) ≃ₗ[R] Cohomology M q := by
  let f : X ⟶ Spec (.of R) := X ↘ Spec (.of R)
  let P : PresheafOfModulesOfCommRing.{u} (Spec (.of R)).presheaf :=
    (f.higherDirectImagePresheaf q).obj M
  let Ptop : ModuleCat.{u} Γ(Spec (.of R), ⊤) :=
    PresheafOfModulesOfCommRing.obj (R := (Spec (.of R)).presheaf) P (op ⊤)
  let S : (Spec (.of R)).Modules :=
    (PresheafOfModules.sheafification (𝟙 (Spec (.of R)).ringCatSheaf.obj)).obj P
  let η : P ⟶ S.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 (Spec (.of R)).ringCatSheaf.obj)).unit.app P
  let eUnit : Ptop ≃ₗ[Γ(Spec (.of R), ⊤)] Γ(S, ⊤) :=
    LinearEquiv.ofBijective
      (PresheafOfModules.Hom.app' (R := (Spec (.of R)).presheaf) η (op ⊤)).hom
      (bijective_higherDirectImagePresheaf_unit_app_top f M q)
  let eSh : Ptop ≃ₗ[Γ(Spec (.of R), ⊤)] Γ((f.higherDirectImage q).obj M, ⊤) :=
    eUnit.trans (((sectionsFunctor ⊤).mapIso
      ((f.higherDirectImagePresheafSheafificationIso q).app M)).toLinearEquiv)
  let eTop : Ptop ≃+ Cohomology M q :=
    (AddEquiv.ofBijective
      (higherDirectImagePresheafToCohomologyOn f M q ⊤)
      (higherDirectImagePresheafToCohomologyOn_bijective f M q ⊤)).trans
      (cohomologyOnTopLinearEquiv M q).toAddEquiv
  exact
    { toFun := fun x ↦ eTop (eSh.symm x)
      invFun := fun y ↦ eSh (eTop.symm y)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, base_smul_globalSections, base_smul_cohomology]
        have hΓ : baseRingToGlobalSections R (Spec (.of R)) r = (Scheme.ΓSpecIso (.of R)).inv r :=
          baseRingToGlobalSections_spec_self R r
        have htop : restrictGlobalRing (Y := Spec (.of R)) ⊤
            (baseRingToGlobalSections R (Spec (.of R)) r) =
            baseRingToGlobalSections R (Spec (.of R)) r := by
          change (Spec (.of R)).presheaf.map (⊤ : (Spec (.of R)).Opens).leTop.op _ = _
          have : (⊤ : (Spec (.of R)).Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
          rw [this]
          exact ConcreteCategory.congr_hom ((Spec (.of R)).presheaf.map_id _) _
        have hsmul := higherDirectImagePresheafToCohomologyOn_smul f M q ⊤
          (baseRingToGlobalSections R (Spec (.of R)) r) (eSh.symm x)
        rw [htop] at hsmul
        have hmap : eSh.symm (baseRingToGlobalSections R (Spec (.of R)) r • x) =
            baseRingToGlobalSections R (Spec (.of R)) r • eSh.symm x :=
          eSh.symm.map_smul (baseRingToGlobalSections R (Spec (.of R)) r) x
        rw [hmap]
        have h1 := congrArg (cohomologyOnTopLinearEquiv M q) hsmul
        have h2 : cohomologyOnTopLinearEquiv M q
            (f.appTop (baseRingToGlobalSections R (Spec (.of R)) r) •
              higherDirectImagePresheafToCohomologyOn f M q ⊤ (eSh.symm x)) =
            baseRingToGlobalSections R X r •
              cohomologyOnTopLinearEquiv M q
                (higherDirectImagePresheafToCohomologyOn f M q ⊤ (eSh.symm x)) := by
          have hsmul' := (cohomologyOnTopLinearEquiv M q).map_smul
            (f.appTop (baseRingToGlobalSections R (Spec (.of R)) r))
            (higherDirectImagePresheafToCohomologyOn f M q ⊤ (eSh.symm x))
          have hbase : f.appTop (baseRingToGlobalSections R (Spec (.of R)) r) =
              baseRingToGlobalSections R X r := by
            rw [hΓ, baseRingToGlobalSections_apply]
          exact hsmul'.trans (by rw [hbase])
        exact h1.trans h2 }

/-- **Under standard Lean axioms, finite-generation transfer from coherent higher direct images**:
for a quasi-compact,
quasi-separated morphism `X ⟶ Spec R` and a quasi-coherent `𝒪_X`-module `M`, if the higher direct
image `R^q (X ↘ Spec R)_* M` is coherent on `Spec R`, then `H^q(X, M)` is a finitely generated
`R`-module. -/
theorem moduleFinite_cohomology_of_isCoherent_higherDirectImage
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
    [(((X ↘ Spec (.of R)).higherDirectImage q).obj M).IsCoherent] :
    Module.Finite R (Cohomology M q) := by
  have hspec : Module.Finite (CommRingCat.of R)
      (moduleSpecΓFunctor.obj (((X ↘ Spec (.of R)).higherDirectImage q).obj M)) :=
    Scheme.Modules.finite_moduleSpecΓ (((X ↘ Spec (.of R)).higherDirectImage q).obj M)
  have hΓ : Module.Finite R Γ(((X ↘ Spec (.of R)).higherDirectImage q).obj M, ⊤) :=
    @Module.Finite.equiv _ _ _ _ _ _ _ _ hspec
      (specGlobalSectionsLinearEquivModuleSpecΓ R _).symm
  exact Module.Finite.equiv (higherDirectImageGlobalSectionsLinearEquivCohomology M q)

end AlgebraicGeometry.Scheme.Modules

end AffineBaseBridge

/-! ### Section 2 — Base Cases (under standard Lean axioms) -/

section BaseCases

namespace AlgebraicGeometry.Scheme.Hom

/-- **Base case 1 (finite morphisms, under standard Lean axioms)**: for a finite morphism `f : X ⟶
Y` into a locally
Noetherian target `Y` and any coherent `𝒪_X`-module `M`, every higher direct image `R^q f_* M` is
coherent on `Y`. -/
theorem isCoherent_higherDirectImage_of_isFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent :=
  (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian _).mpr
    (f.isFinitePresentation_higherDirectImage_of_isFinite M q)

/-- **Base case 2a (closed immersions, under standard Lean axioms)**: for a closed immersion `f :
X ⟶ Y` into a
locally Noetherian target `Y` and any coherent `𝒪_X`-module `M`, every higher direct image
`R^q f_* M` is coherent on `Y`. -/
theorem isCoherent_higherDirectImage_of_isClosedImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent :=
  f.isCoherent_higherDirectImage_of_isFinite M q

/-- **Base case 2b (identity morphism, under standard Lean axioms)**: on a locally Noetherian
scheme `X`, every
higher direct image `R^q (𝟙 X)_* M` of a coherent `𝒪_X`-module `M` is coherent on `X`. -/
theorem isCoherent_higherDirectImage_id
    {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((Scheme.Hom.higherDirectImage (𝟙 X) q).obj M).IsCoherent :=
  Scheme.Hom.isCoherent_higherDirectImage_of_isFinite (𝟙 X) M q

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- **Under standard Lean axioms, finite-morphism cohomology finiteness**: if `X ⟶ Spec R` is a
finite morphism over a
Noetherian ring `R` and `M` is a coherent `𝒪_X`-module, then `H^q(X, M)` is a finitely generated
`R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isFinite
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsFinite (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have : (((X ↘ Spec (.of R)).higherDirectImage q).obj M).IsCoherent :=
    (X ↘ Spec (.of R)).isCoherent_higherDirectImage_of_isFinite M q
  exact moduleFinite_cohomology_of_isCoherent_higherDirectImage M q

end AlgebraicGeometry.Scheme.Modules

namespace Module.Basis

/-- **Base case 3 (projective spaces `ℙ^{n+1}_R`, under standard Lean axioms)**: for any
commutative ring `R`, any
free `R`-module `M` with a finite basis `b : Module.Basis κ R M` of cardinality `n + 2`, every
twist `m : ℤ`, and every degree `q : ℕ`, the cohomology `H^q(ℙ^{n+1}_R, 𝒪(m))` is a finitely
generated `R`-module. -/
theorem moduleFinite_cohomology_twistingSheaf_of_card_eq
    {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    {κ : Type*} [Fintype κ] (b : Module.Basis κ R M) {n : ℕ} (hn : Fintype.card κ = n + 2)
    (m : ℤ) (q : ℕ) :
    Module.Finite R
      (Cohomology (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) q) :=
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  b.finite_cohomology_twistingSheaf m q

end Module.Basis

namespace AlgebraicGeometry

/-- **Concrete `ℙ¹_ℚ` base-case witness (under standard Lean axioms)**: every cohomology group
`H^q(ℙ¹_ℚ, 𝒪(m))` is
a finite-dimensional `ℚ`-vector space. -/
theorem finiteDimensional_cohomology_projectiveLine_twistingSheaf_rat (m : ℤ) (q : ℕ) :
    FiniteDimensional ℚ
      (Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) m) q) :=
  (Pi.basisFun ℚ (Fin 2)).moduleFinite_cohomology_twistingSheaf_of_card_eq
    (n := 0) (Fintype.card_fin 2) m q

/-- **Concrete `ℙ²_ℚ` base-case and `[Nontrivial]` witness (under standard Lean axioms)**: every
cohomology group
`H^q(ℙ²_ℚ, 𝒪(m))` is finite-dimensional over `ℚ`, and `H⁰(ℙ²_ℚ, 𝒪(1))` is nontrivial of
`ℚ`-dimension `3`. -/
theorem projectivePlane_rat_finiteDimensional_and_nontrivial_witness :
    let 𝒜₂ := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 3 → ℚ)
    (∀ (m : ℤ) (q : ℕ), FiniteDimensional ℚ (Cohomology (Proj.twistingSheaf 𝒜₂ m) q)) ∧
      Nontrivial (Cohomology (Proj.twistingSheaf 𝒜₂ 1) 0) ∧
      Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜₂ 1) 0) = 3 :=
  ⟨fun m q ↦ (Pi.basisFun ℚ (Fin 3)).moduleFinite_cohomology_twistingSheaf_of_card_eq
      (n := 1) (Fintype.card_fin 3) m q,
    nontrivial_cohomology_zero_projectivePlane_one,
    finrank_cohomology_zero_projectivePlane_one⟩

end AlgebraicGeometry

end BaseCases

/-! ### Section 3 — Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

namespace AlgebraicGeometry

private lemma not_moduleFinite_mvPolynomial_fin_one (k : Type u) [Field k] :
    ¬ Module.Finite k (MvPolynomial (Fin 1) k) := fun _ ↦
  Polynomial.not_finite (R := k)
    (Module.Finite.equiv (MvPolynomial.uniqueAlgEquiv (Fin 1) (R := k)).toLinearEquiv)

/-- **Sharpness counterexample 1 (dropping properness, under standard Lean axioms)**: on the
affine line
`𝔸¹_ℚ = Spec ℚ[X₀] ⟶ Spec ℚ`, the structure morphism is not proper, the structure sheaf `𝒪_{𝔸¹_ℚ}`
is coherent, yet `H⁰(𝔸¹_ℚ, 𝒪_{𝔸¹_ℚ})` is not a finite-dimensional `ℚ`-vector space and
`R⁰ (𝔸¹_ℚ ↘ Spec ℚ)_* 𝒪_{𝔸¹_ℚ}` is not coherent on `Spec ℚ`. -/
theorem affineLine_rat_not_isProper_sharpness_witness :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℚ))
    let f : X ⟶ Spec (.of ℚ) := X ↘ Spec (.of ℚ)
    ¬ IsProper f ∧
      (𝟙_ X.Modules).IsCoherent ∧
      ¬ Module.Finite ℚ (Cohomology (𝟙_ X.Modules) 0) ∧
      ¬ FiniteDimensional ℚ (Cohomology (𝟙_ X.Modules) 0) ∧
      ¬ ((f.higherDirectImage 0).obj (𝟙_ X.Modules)).IsCoherent := by
  intro X f
  have hNotProper : ¬ IsProper f := not_isProper_mvPolynomial_of_one_le ℚ le_rfl
  have : IsLocallyNoetherian X := isLocallyNoetherian_Spec.mpr inferInstance
  have hCoh : (𝟙_ X.Modules).IsCoherent := inferInstance
  have hNotFin : ¬ Module.Finite ℚ (Cohomology (𝟙_ X.Modules) 0) := by
    intro hfin
    let eUnit : Cohomology (𝟙_ X.Modules) 0 ≃ₗ[ℚ]
        Cohomology (InvertibleSheaf.trivial X).obj 0 :=
      (Scheme.Modules.trivialCohomologyBaseLinearEquiv ℚ X 0).symm
    let e : Cohomology (𝟙_ X.Modules) 0 ≃ₗ[ℚ] MvPolynomial (Fin 1) ℚ :=
      eUnit.trans (cohomologyZeroTrivialSpecLinearEquiv ℚ (.of (MvPolynomial (Fin 1) ℚ)))
    exact not_moduleFinite_mvPolynomial_fin_one ℚ (Module.Finite.equiv e)
  have hNotCohPush : ¬ ((f.higherDirectImage 0).obj (𝟙_ X.Modules)).IsCoherent := by
    intro hPush
    exact hNotFin
      (@Scheme.Modules.moduleFinite_cohomology_of_isCoherent_higherDirectImage
        ℚ _ X _ _ _ (𝟙_ X.Modules) inferInstance 0 hPush)
  exact ⟨hNotProper, hCoh, hNotFin, hNotFin, hNotCohPush⟩

/-- **Sharpness counterexample 2 (dropping coherence, under standard Lean axioms)**: on the proper
identity morphism
`𝟙 (Spec ℚ) : Spec ℚ ⟶ Spec ℚ` with locally Noetherian target `Spec ℚ`, the infinite-rank free
sheaf `M = tilde (ℕ →₀ ℚ)` is quasi-coherent and not coherent, `H⁰(Spec ℚ, M)` is not a finite
`ℚ`-module, and `R⁰ (𝟙 (Spec ℚ))_* M` is not coherent. -/
theorem spec_rat_nonCoherent_sharpness_witness :
    let Y : Scheme.{0} := Spec (CommRingCat.of ℚ)
    let M : Y.Modules := tilde (ModuleCat.of (CommRingCat.of ℚ) (ℕ →₀ ℚ))
    IsProper (𝟙 Y) ∧
      IsLocallyNoetherian Y ∧
      M.IsQuasicoherent ∧
      ¬ M.IsCoherent ∧
      ¬ Module.Finite ℚ (Cohomology M 0) ∧
      ¬ ((Scheme.Hom.higherDirectImage (𝟙 Y) 0).obj M).IsCoherent := by
  intro Y M
  have hProper : IsProper (𝟙 Y) := inferInstance
  have hLN : IsLocallyNoetherian Y := isLocallyNoetherian_Spec.mpr inferInstance
  obtain ⟨hQC, hNotFT, _, hNotCoh⟩ :=
    Scheme.Modules.tilde_finsupp_nat_quasicoherent_not_isFiniteType ℚ
  have hNotFin : ¬ Module.Finite ℚ (Cohomology M 0) := by
    intro hfin
    have hΓ : Module.Finite ℚ Γ(M, ⊤) :=
      Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℚ Y M)
    have hMod : Module.Finite (CommRingCat.of ℚ) (moduleSpecΓFunctor.obj M) :=
      @Module.Finite.equiv _ _ _ _ _ _ _ _ hΓ
        (specGlobalSectionsLinearEquivModuleSpecΓ ℚ M)
    let eIso : ModuleCat.of (CommRingCat.of ℚ) (ℕ →₀ ℚ) ≅ moduleSpecΓFunctor.obj M :=
      (tilde.toTildeΓNatIso (R := CommRingCat.of ℚ)).app
        (ModuleCat.of (CommRingCat.of ℚ) (ℕ →₀ ℚ))
    have hFinsupp : Module.Finite (CommRingCat.of ℚ) (ModuleCat.of (CommRingCat.of ℚ) (ℕ →₀ ℚ)) :=
      @Module.Finite.equiv _ _ _ _ _ _ _ _ hMod eIso.symm.toLinearEquiv
    exact hNotFT
      ((ModuleCat.isFiniteType_tilde_iff (ModuleCat.of (CommRingCat.of ℚ) (ℕ →₀ ℚ))).mpr hFinsupp)
  have hNotCohPush : ¬ ((Scheme.Hom.higherDirectImage (𝟙 Y) 0).obj M).IsCoherent := by
    intro hPush
    have hIso : (Scheme.Hom.higherDirectImage (𝟙 Y) 0).obj M ≅ M :=
      (Scheme.Hom.higherDirectImageZeroIso (𝟙 Y)).app M ≪≫ (Scheme.Modules.pushforwardId Y).app M
    exact hNotCoh (Scheme.Modules.IsCoherent.of_iso hIso)
  exact ⟨hProper, hLN, hQC, hNotCoh, hNotFin, hNotCohPush⟩

end AlgebraicGeometry

end SharpnessCounterexamples

/-! ### Section 4 — Grothendieck's Proper Coherence Theorem -/

section GrothendieckProperCoherence

private theorem isCoherent_higherDirectImage_of_isProper_spec
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of R)) := ‹IsProper f›
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let P : PresheafOfModulesOfCommRing.{u} (Spec (.of R)).presheaf :=
    (f.higherDirectImagePresheaf q).obj M
  let Ptop : ModuleCat.{u} (CommRingCat.of R) :=
    (specPresheafFunctor.obj P).obj (op ⊤)
  have eIso : (f.higherDirectImage q).obj M ≅ tilde Ptop :=
    ((f.higherDirectImagePresheafSheafificationIso q).app M).symm ≪≫
      AlgebraicGeometry.ProperFiniteness.isoTildeSheafificationOfIsLocalizedModule P
        (isLocalizedModule_higherDirectImagePresheaf_map_basicOpen f M q)
  let eAdd : Ptop ≃+ Scheme.Modules.Cohomology M q :=
    (AddEquiv.ofBijective
      (higherDirectImagePresheafToCohomologyOn f M q ⊤)
      (higherDirectImagePresheafToCohomologyOn_bijective f M q ⊤)).trans
      (Scheme.Modules.cohomologyOnTopLinearEquiv M q).toAddEquiv
  let eTop : Ptop ≃ₗ[R] Scheme.Modules.Cohomology M q :=
    { toFun := eAdd
      invFun := eAdd.symm
      left_inv := eAdd.left_inv
      right_inv := eAdd.right_inv
      map_add' := eAdd.map_add
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_cohomology]
        have htop : restrictGlobalRing (Y := Spec (.of R)) ⊤
            ((Scheme.ΓSpecIso (.of R)).inv r) = (Scheme.ΓSpecIso (.of R)).inv r := by
          change (Spec (.of R)).presheaf.map (⊤ : (Spec (.of R)).Opens).leTop.op _ = _
          have : (⊤ : (Spec (.of R)).Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
          rw [this]
          exact ConcreteCategory.congr_hom ((Spec (.of R)).presheaf.map_id _) _
        have hsmul := higherDirectImagePresheafToCohomologyOn_smul f M q ⊤
          ((Scheme.ΓSpecIso (.of R)).inv r) x
        rw [htop] at hsmul
        have h1 : eAdd (r • x) =
            Scheme.Modules.cohomologyOnTopLinearEquiv M q
              (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r) •
                higherDirectImagePresheafToCohomologyOn f M q ⊤ x) :=
          congrArg (Scheme.Modules.cohomologyOnTopLinearEquiv M q) hsmul
        have h2 : Scheme.Modules.cohomologyOnTopLinearEquiv M q
            (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r) •
              higherDirectImagePresheafToCohomologyOn f M q ⊤ x) =
            Scheme.Modules.baseRingToGlobalSections R X r • eAdd x := by
          have hsmul' := (Scheme.Modules.cohomologyOnTopLinearEquiv M q).map_smul
            (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
            (higherDirectImagePresheafToCohomologyOn f M q ⊤ x)
          have hbase : f.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
              Scheme.Modules.baseRingToGlobalSections R X r := by
            rw [Scheme.Modules.baseRingToGlobalSections_apply]
            rfl
          exact hsmul'.trans (by rw [hbase]; rfl)
        exact h1.trans h2 }
  have : Module.Finite R (Scheme.Modules.Cohomology M q) :=
    AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_of_isProper_spec M q
  have : Module.Finite R Ptop := Module.Finite.equiv eTop.symm
  have : Module.IsCoherent (CommRingCat.of R) Ptop := Module.isCoherent_of_finite
  have : (tilde Ptop).IsCoherent := (Scheme.Modules.tilde_isCoherent_iff Ptop).mpr inferInstance
  exact Scheme.Modules.IsCoherent.of_iso eIso.symm

private def higherDirectImageCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ≅ Z) (q : ℕ) :
    f.higherDirectImage q ⋙ Scheme.Modules.restrictFunctor e.inv ≅
      (f ≫ e.hom).higherDirectImage q :=
  Functor.rightDerivedCompIso
      (Scheme.Modules.pushforward f)
      (Scheme.Modules.restrictFunctor e.inv)
      (𝟭 X.Modules)
      (Scheme.Modules.pushforward (f ≫ e.hom))
      (Functor.isoWhiskerLeft (Scheme.Modules.pushforward f)
          (TauCeti.AlgebraicGeometry.pushforwardIsoRestrictFunctor e).symm ≪≫
        Scheme.Modules.pushforwardComp f e.hom ≪≫
        (Functor.leftUnitor _).symm)
      q ≪≫
    Functor.leftUnitor _

namespace AlgebraicGeometry.Scheme.Hom

/-- **Grothendieck's coherence theorem for higher direct images along proper morphisms**
(EGA III₁, Théorème 3.2.1): if `f : X ⟶ Y` is a proper morphism of schemes with locally Noetherian
target `Y`, then for every coherent `𝒪_X`-module `M` and every `q : ℕ`, the higher direct image
`R^q f_* M` is a coherent `𝒪_Y`-module. -/
theorem isCoherent_higherDirectImage_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsCoherent := by
  refine Scheme.Modules.isCoherent_of_iSup_eq_top _
    (fun U : Y.affineOpens ↦ U.1) (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  have hU : IsAffineOpen U.1 := U.2
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let g : (f ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of Γ(Y, U.1)) := (f ∣_ U.1) ≫ hU.isoSpec.hom
  have : IsProper g := inferInstance
  have : (M.restrict (f ⁻¹ᵁ U.1).ι).IsCoherent := inferInstance
  have : ((g.higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U.1).ι)).IsCoherent :=
    isCoherent_higherDirectImage_of_isProper_spec (R := Γ(Y, U.1)) g
      (M.restrict (f ⁻¹ᵁ U.1).ι) q
  have hResSpec :
      ((((f ∣_ U.1).higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U.1).ι)).restrict
        hU.isoSpec.inv).IsCoherent :=
    Scheme.Modules.IsCoherent.of_iso
      ((higherDirectImageCompIso (f ∣_ U.1) hU.isoSpec q).app
        (M.restrict (f ⁻¹ᵁ U.1).ι)).symm
  have hResU :
      (((f ∣_ U.1).higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U.1).ι)).IsCoherent :=
    (Scheme.Modules.isCoherent_restrict_iff_of_isIso _ hU.isoSpec.inv).mp hResSpec
  exact Scheme.Modules.IsCoherent.of_iso (hM := hResU)
    ((f.higherDirectImageRestrictIso U.1 q).app M).symm

end AlgebraicGeometry.Scheme.Hom

end GrothendieckProperCoherence

/-! ### Section 5 — Standard Consequences (under standard Lean axioms) -/

section ProperFinitenessCorollaries

namespace AlgebraicGeometry.Scheme.Hom

/-- **Coherence of proper pushforward**: for a proper morphism `f : X ⟶ Y` into a locally
Noetherian target `Y` and any coherent `𝒪_X`-module `M`, the direct image `f_* M` is coherent. -/
theorem isCoherent_pushforward_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] :
    ((Scheme.Modules.pushforward f).obj M).IsCoherent :=
  have : ((f.higherDirectImage 0).obj M).IsCoherent :=
    f.isCoherent_higherDirectImage_of_isProper M 0
  Scheme.Modules.IsCoherent.of_iso ((f.higherDirectImageZeroIso).app M)

/-- Every higher direct image `R^q f_* M` of a coherent sheaf along a proper morphism into a
locally Noetherian scheme is of finite presentation. -/
theorem isFinitePresentation_higherDirectImage_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsFinitePresentation :=
  have : ((f.higherDirectImage q).obj M).IsCoherent :=
    f.isCoherent_higherDirectImage_of_isProper M q
  inferInstance

/-- Every higher direct image `R^q f_* M` of a coherent sheaf along a proper morphism into a
locally Noetherian scheme is quasi-coherent. -/
theorem isQuasicoherent_higherDirectImage_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsQuasicoherent :=
  have : ((f.higherDirectImage q).obj M).IsCoherent :=
    f.isCoherent_higherDirectImage_of_isProper M q
  inferInstance

/-- Every higher direct image `R^q f_* M` of a coherent sheaf along a proper morphism into a
locally Noetherian scheme is of finite type. -/
theorem isFiniteType_higherDirectImage_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsFiniteType :=
  have : ((f.higherDirectImage q).obj M).IsCoherent :=
    f.isCoherent_higherDirectImage_of_isProper M q
  inferInstance

/-- **Coherence of higher direct images for projective schemes over Noetherian rings**: if `X` is
projective over a Noetherian ring `R`, then every higher direct image `R^q (X ↘ Spec R)_* M` of a
coherent `𝒪_X`-module `M` is coherent on `Spec R`. -/
theorem isCoherent_higherDirectImage_of_isProjectiveOver
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    (((X ↘ Spec (.of R)).higherDirectImage q).obj M).IsCoherent := by
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  exact (X ↘ Spec (.of R)).isCoherent_higherDirectImage_of_isProper M q

/-- **Uniform vanishing and coherence along proper morphisms over Noetherian quasi-compact bases**:
for a proper morphism `f : X ⟶ Y` into a quasi-compact locally Noetherian target `Y`, there is a
bound `N : ℕ` depending only on `f` such that for every coherent `M : X.Modules` and every `q : ℕ`,
`R^q f_* M` is coherent and vanishes for `q ≥ N`. -/
theorem exists_isZero_higherDirectImage_and_isCoherent_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y] [CompactSpace Y] :
    ∃ N : ℕ, ∀ (M : X.Modules) [M.IsCoherent] (q : ℕ),
      ((f.higherDirectImage q).obj M).IsCoherent ∧
        (N ≤ q → IsZero ((f.higherDirectImage q).obj M)) := by
  obtain ⟨N, hN⟩ := f.exists_isZero_higherDirectImage
  exact ⟨N, fun M _ q ↦ ⟨f.isCoherent_higherDirectImage_of_isProper M q, hN M q⟩⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- **Finiteness of coherent cohomology over a Noetherian base**: for a proper scheme `X` over a
Noetherian ring `R` and any coherent `𝒪_X`-module `M`, the cohomology `H^q(X, M)` is a finitely
generated `R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have : (((X ↘ Spec (.of R)).higherDirectImage q).obj M).IsCoherent :=
    (X ↘ Spec (.of R)).isCoherent_higherDirectImage_of_isProper M q
  exact moduleFinite_cohomology_of_isCoherent_higherDirectImage M q

/-- **Finite-dimensionality of coherent cohomology over a field**: for a proper scheme `X` over a
field `k` and any coherent `𝒪_X`-module `M`, the cohomology `H^q(X, M)` is a finite-dimensional
`k`-vector space for every `q : ℕ`. -/
theorem finiteDimensional_cohomology_of_isProper
    {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    FiniteDimensional k (Cohomology M q) :=
  moduleFinite_cohomology_of_isProper M q

/-- **Finiteness of global sections of coherent sheaves over a Noetherian base**: for a proper
scheme `X` over a Noetherian ring `R` and any coherent `𝒪_X`-module `M`, `Γ(M, ⊤)` is a finitely
generated `R`-module. -/
theorem moduleFinite_globalSections_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent] :
    Module.Finite R Γ(M, ⊤) :=
  have : Module.Finite R (Cohomology M 0) := moduleFinite_cohomology_of_isProper M 0
  Module.Finite.equiv (cohomologyZeroBaseLinearEquiv R X M)

/-- **Finite-dimensionality of global sections of coherent sheaves over a field**: for a proper
scheme `X` over a field `k` and any coherent `𝒪_X`-module `M`, `Γ(M, ⊤)` is a finite-dimensional
`k`-vector space. -/
theorem finiteDimensional_globalSections_of_isProper
    {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsCoherent] :
    FiniteDimensional k Γ(M, ⊤) :=
  moduleFinite_globalSections_of_isProper M

/-- **Finiteness of coherent cohomology on projective schemes over Noetherian rings**: if `X` is
projective over a Noetherian ring `R` and `M` is coherent on `X`, then `H^q(X, M)` is a finitely
generated `R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isProjectiveOver
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) :=
  moduleFinite_cohomology_of_isProper M q

/-- **Finite-dimensionality of coherent cohomology on projective schemes over fields**: if `X` is
projective over a field `k` and `M` is coherent on `X`, then `H^q(X, M)` is a finite-dimensional
`k`-vector space for every `q : ℕ`. -/
theorem finiteDimensional_cohomology_of_isProjectiveOver
    {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    FiniteDimensional k (Cohomology M q) :=
  finiteDimensional_cohomology_of_isProper M q

/-- **Finite-dimensionality of vector-bundle cohomology on proper `k`-schemes**: for any proper
scheme `X` over a field `k` and any finite locally free sheaf `E : FiniteLocallyFreeSheaf X`, the
cohomology `H^q(X, E)` is finite-dimensional over `k` for every `q : ℕ`. -/
theorem finiteDimensional_cohomology_finiteLocallyFree_of_isProper
    {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (E : FiniteLocallyFreeSheaf X) (q : ℕ) :
    FiniteDimensional k (Cohomology E.obj q) := by
  have : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact finiteDimensional_cohomology_of_isProper E.obj q

/-- **Finite-dimensionality of line-bundle cohomology on proper `k`-schemes**: for any proper
scheme `X` over a field `k` and any invertible sheaf `L : InvertibleSheaf X`, the cohomology
`H^q(X, L)` is finite-dimensional over `k` for every `q : ℕ`. -/
theorem finiteDimensional_cohomology_invertibleSheaf_of_isProper
    {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (q : ℕ) :
    FiniteDimensional k (Cohomology L.obj q) :=
  finiteDimensional_cohomology_finiteLocallyFree_of_isProper
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) q

end AlgebraicGeometry.Scheme.Modules

end ProperFinitenessCorollaries

end
