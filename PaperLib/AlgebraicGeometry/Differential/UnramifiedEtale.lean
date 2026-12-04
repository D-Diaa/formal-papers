module

public import PaperLib.AlgebraicGeometry.Differential.Basic
public import TauCeti.AlgebraicGeometry.Modules.Annihilator
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Differential Criteria for Formally Unramified, Unramified, and Étale Morphisms

Building on `PaperLib.AlgebraicGeometry.Differential.Defs` and
`PaperLib.AlgebraicGeometry.Differential.Basic`, this module establishes the differential
characterizations of formally unramified, unramified, and étale morphisms of schemes, the
closedness and affine Fitting/annihilator descriptions of the differential support, the openness
and universal maximality of the unramified locus, and explicit counterexample witnesses showing the
irredundancy of flatness, finite presentation, and vanishing differentials in the étale criterion:

1. **Formally unramified and unramified morphisms**: for an arbitrary morphism of schemes
   `f : X ⟶ S`, `FormallyUnramified f` holds if and only if `Limits.IsZero f.differentials`
   (equivalently every stalk `(Ω_{X/S})_x` is a subsingleton, every section module
   `Γ(f.differentials, U)` is a subsingleton, `(f.stalkMap x).hom.FormallyUnramified` holds at
   every `x : X`, or `f.universalDerivation = 0`). Consequently,
   `TauCeti.AlgebraicGeometry.Unramified f` holds if and only if `LocallyOfFiniteType f` and
   `Limits.IsZero f.differentials`.
2. **Differential support, annihilator and zeroth Fitting ideals, and unramified locus**: the
   stalkwise support
   `f.differentialSupport = {x : X | Nontrivial (f.differentials.presheaf.stalk x)}`
   coincides for arbitrary `f` with `f.ramificationLocus`. When `LocallyOfFiniteType f`,
   `f.differentialSupport` equals the support of both `f.differentials.annihilator` and
   `f.differentials.fittingIdeal _ 0`, hence is closed in `X`, and on affine open charts
   `U ≤ f ⁻¹ᵁ V` agrees inside `U` with the zero loci of both `Ann_{Γ(X, U)}(Ω[Γ(X, U)/Γ(S, V)])`
   and `Fitt_0(Ω[Γ(X, U)/Γ(S, V)])`. Its open complement `f.unramifiedLocus` is the largest open
   subscheme of `X` whose composition with `f` is unramified.
3. **Étale differential criteria and irredundancy witnesses**: for arbitrary `f : X ⟶ S`, the four
   conditions `Etale f`, `SmoothOfRelativeDimension 0 f`,
   `Smooth f ∧ Limits.IsZero f.differentials`, and
   `Flat f ∧ LocallyOfFinitePresentation f ∧ Limits.IsZero f.differentials` are equivalent
   (`etale_tfae`), and none of the three conditions in the flat finitely presented differential
   criterion can be omitted.

## Main declarations

All declarations below live in the namespace `AlgebraicGeometry.Scheme.Hom`:

* `AlgebraicGeometry.Scheme.Hom.isZero_differentials_iff_forall_subsingleton_sections`,
  `AlgebraicGeometry.Scheme.Hom.isZero_differentials_iff_forall_subsingleton_stalk`,
  `AlgebraicGeometry.Scheme.Hom.isZero_differentials_iff_universalDerivation_eq_zero`, and
  `AlgebraicGeometry.Scheme.Hom.isZero_differentials_iff_forall_subsingleton_derivation`:
  equivalent sectionwise, stalkwise, and derivation characterizations of `IsZero f.differentials`.
* `AlgebraicGeometry.Scheme.Hom.formallyUnramified_stalkMap_iff_subsingleton_stalk`,
  `AlgebraicGeometry.Scheme.Hom.formallyUnramified_iff_isZero_differentials`,
  `AlgebraicGeometry.Scheme.Hom.formallyUnramified_iff_universalDerivation_eq_zero`,
  `AlgebraicGeometry.Scheme.Hom.formallyUnramified_iff_forall_subsingleton_stalk`,
  `AlgebraicGeometry.Scheme.Hom.formallyUnramified_iff_forall_stalkMap`, and
  `AlgebraicGeometry.Scheme.Hom.unramified_iff_locallyOfFiniteType_and_isZero_differentials`:
  differential characterizations of formal unramifiedness and unramifiedness.
* `AlgebraicGeometry.Scheme.Hom.differentialSupport`,
  `AlgebraicGeometry.Scheme.Hom.differentialAnnihilator`,
  `AlgebraicGeometry.Scheme.Hom.differentialFittingIdeal`,
  `AlgebraicGeometry.Scheme.Hom.support_annihilator_differentials`,
  `AlgebraicGeometry.Scheme.Hom.support_fittingIdeal_zero_differentials`,
  `AlgebraicGeometry.Scheme.Hom.isClosed_differentialSupport`,
  `AlgebraicGeometry.Scheme.Hom.mem_differentialSupport_iff_mem_zeroLocus_annihilator`, and
  `AlgebraicGeometry.Scheme.Hom.mem_differentialSupport_iff_mem_zeroLocus_fittingIdeal_zero`:
  support of `Ω_{X/S}`, comparison with `ramificationLocus`, closedness, and affine zero-locus
  descriptions via annihilators and zeroth Fitting ideals.
* `AlgebraicGeometry.Scheme.Hom.unramifiedLocus`,
  `AlgebraicGeometry.Scheme.Hom.instUnramifiedCompUnramifiedLocus`,
  `AlgebraicGeometry.Scheme.Hom.unramified_ι_comp_iff`, and
  `AlgebraicGeometry.Scheme.Hom.unramified_comp_iff_opensRange_le`: the open unramified locus and
  its universal maximality property among open subschemes and open immersions.
* `AlgebraicGeometry.Scheme.Hom.etale_iff_smooth_and_isZero_differentials`,
  `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_zero_iff_smooth_and_isZero_differentials`,
  `Scheme.Hom.etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials`,
  and `AlgebraicGeometry.Scheme.Hom.etale_tfae`: differential characterizations of étale morphisms.
* `AlgebraicGeometry.Scheme.Hom.specEvalZeroHom`,
  `AlgebraicGeometry.Scheme.Hom.specEvalZeroHom_irredundancy`,
  `AlgebraicGeometry.Scheme.Hom.specEvalZeroHom_irredundancy_rat`,
  `AlgebraicGeometry.Scheme.Hom.specAlgebraMap_int_rat_irredundancy`,
  `AlgebraicGeometry.Scheme.Hom.specAlgebraMap_polynomial_irredundancy`,
  `AlgebraicGeometry.Scheme.Hom.specAlgebraMap_polynomial_rat_irredundancy`, and
  `AlgebraicGeometry.Scheme.Hom.specAlgebraMap_localizationAway_two_int_witness`: irredundancy
  counterexamples and nontrivial positive étale witness.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

/-! ### Part 1: Differential characterizations of formal unramifiedness and unramifiedness -/

section UnramifiedCriteria

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The sheaf of relative differentials `Ω_{X/S}` is zero in `X.Modules` if and only if its module
of sections `Γ(f.differentials, U)` over every open `U : X.Opens` is a subsingleton. -/
theorem isZero_differentials_iff_forall_subsingleton_sections :
    IsZero f.differentials ↔ ∀ U : X.Opens, Subsingleton Γ(f.differentials, U) := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro hid U
    refine subsingleton_of_forall_eq 0 fun s ↦ ?_
    have hs := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app U) hid) s
    simpa using hs
  · intro hsub
    ext U s
    exact Subsingleton.elim _ _

/-- The sheaf of relative differentials `Ω_{X/S}` is zero in `X.Modules` if and only if its stalk
`f.differentials.presheaf.stalk x` is a subsingleton at every point `x : X`. -/
theorem isZero_differentials_iff_forall_subsingleton_stalk :
    IsZero f.differentials ↔ ∀ x : X, Subsingleton (f.differentials.presheaf.stalk x) := by
  rw [isZero_differentials_iff_forall_subsingleton_sections]
  constructor
  · intro hsub x
    refine subsingleton_of_forall_eq 0 fun g ↦ ?_
    obtain ⟨U, hxU, s, rfl⟩ := f.differentials.presheaf.exists_germ_eq g
    have hs : s = 0 := @Subsingleton.elim _ (hsub U) s 0
    rw [hs, map_zero]
  · intro hstalk U
    refine ⟨fun s t ↦ ?_⟩
    exact TopCat.Presheaf.section_ext ⟨f.differentials.presheaf, f.differentials.isSheaf⟩ U s t
      fun x _ ↦ @Subsingleton.elim _ (hstalk x) _ _

/-- The sheaf of relative differentials `Ω_{X/S}` is zero in `X.Modules` if and only if the
universal derivation `f.universalDerivation` vanishes. -/
theorem isZero_differentials_iff_universalDerivation_eq_zero :
    IsZero f.differentials ↔ f.universalDerivation = 0 := by
  constructor
  · intro hz
    have hsub := (isZero_differentials_iff_forall_subsingleton_sections f).mp hz
    ext U a
    exact @Subsingleton.elim _ (hsub U) _ _
  · intro hd
    rw [IsZero.iff_id_eq_zero]
    ext U a
    have hda : f.universalDerivation.d a = 0 := by
      rw [hd, Derivation.zero_d]
    rw [hda, map_zero, map_zero]

/-- The sheaf of relative differentials `Ω_{X/S}` is zero in `X.Modules` if and only if every
module of relative derivations `f.Derivation M` (`M : X.Modules`) is a subsingleton. -/
theorem isZero_differentials_iff_forall_subsingleton_derivation :
    IsZero f.differentials ↔ ∀ M : X.Modules, Subsingleton (f.Derivation M) := by
  constructor
  · intro hz M
    have _ : Subsingleton (f.differentials ⟶ M) := ⟨fun g₁ g₂ ↦ hz.eq_of_src g₁ g₂⟩
    exact (f.differentialsHomEquiv M).symm.injective.subsingleton
  · intro hsub
    rw [IsZero.iff_id_eq_zero]
    apply (f.differentialsHomEquiv f.differentials).injective
    exact @Subsingleton.elim _ (hsub f.differentials) _ _

/-- For any morphism of schemes `f : X ⟶ S` and any point `x : X`, the stalk ring homomorphism
`(f.stalkMap x).hom : 𝒪_{S, f(x)} →+* 𝒪_{X, x}` is formally unramified if and only if the stalk
`f.differentials.presheaf.stalk x` is a subsingleton. -/
theorem formallyUnramified_stalkMap_iff_subsingleton_stalk (x : X) :
    (f.stalkMap x).hom.FormallyUnramified ↔
      Subsingleton (f.differentials.presheaf.stalk x) := by
  let _ : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  rw [RingHom.FormallyUnramified, Algebra.formallyUnramified_iff]
  exact (f.differentialsStalkEquiv x).symm.toEquiv.subsingleton_congr

/-- Over an affine open `U` of `X` mapping into an affine open `V` of `S`, the induced ring
homomorphism `(f.appLE V U e).hom : Γ(S, V) →+* Γ(X, U)` is formally unramified if and only if the
section module `Γ(f.differentials, U)` is a subsingleton. -/
theorem formallyUnramified_appLE_iff_subsingleton_sections {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (f.appLE V U e).hom.FormallyUnramified ↔ Subsingleton Γ(f.differentials, U) := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  rw [RingHom.FormallyUnramified, Algebra.formallyUnramified_iff]
  exact (f.differentialsAppLEEquiv hV hU e).toEquiv.subsingleton_congr

/-- An arbitrary morphism of schemes `f : X ⟶ S` is formally unramified if and only if its sheaf
of relative differentials `Ω_{X/S}` is zero in `X.Modules`. -/
theorem formallyUnramified_iff_isZero_differentials :
    FormallyUnramified f ↔ IsZero f.differentials := by
  constructor
  · intro hf
    rw [isZero_differentials_iff_forall_subsingleton_stalk]
    intro x
    exact (f.formallyUnramified_stalkMap_iff_subsingleton_stalk x).mp
      (FormallyUnramified.stalkMap f x)
  · intro hz
    have hsec := (isZero_differentials_iff_forall_subsingleton_sections f).mp hz
    refine ⟨fun {V} hV {U} hU e ↦ ?_⟩
    exact (f.formallyUnramified_appLE_iff_subsingleton_sections hV hU e).mpr (hsec U)

/-- If `f : X ⟶ S` is formally unramified, then `Ω_{X/S}` is zero in `X.Modules`. -/
theorem isZero_differentials_of_formallyUnramified [FormallyUnramified f] :
    IsZero f.differentials :=
  (f.formallyUnramified_iff_isZero_differentials).mp inferInstance

/-- If `f : X ⟶ S` is formally unramified, then `Γ(f.differentials, U)` is a subsingleton for
every open `U : X.Opens`. -/
theorem subsingleton_sections_differentials_of_formallyUnramified [FormallyUnramified f]
    (U : X.Opens) : Subsingleton Γ(f.differentials, U) :=
  (isZero_differentials_iff_forall_subsingleton_sections f).mp
    (f.isZero_differentials_of_formallyUnramified) U

/-- If `f : X ⟶ S` is formally unramified, then the stalk `f.differentials.presheaf.stalk x` is a
subsingleton at every point `x : X`. -/
theorem subsingleton_stalk_differentials_of_formallyUnramified [FormallyUnramified f] (x : X) :
    Subsingleton (f.differentials.presheaf.stalk x) :=
  (isZero_differentials_iff_forall_subsingleton_stalk f).mp
    (f.isZero_differentials_of_formallyUnramified) x

/-- If `f : X ⟶ S` is formally unramified, then `f.universalDerivation = 0`. -/
@[simp, grind =]
lemma universalDerivation_eq_zero_of_formallyUnramified [FormallyUnramified f] :
    f.universalDerivation = 0 :=
  (isZero_differentials_iff_universalDerivation_eq_zero f).mp
    (f.isZero_differentials_of_formallyUnramified)

/-- An arbitrary morphism of schemes `f : X ⟶ S` is formally unramified if and only if its
universal derivation `f.universalDerivation` vanishes. -/
theorem formallyUnramified_iff_universalDerivation_eq_zero :
    FormallyUnramified f ↔ f.universalDerivation = 0 :=
  (f.formallyUnramified_iff_isZero_differentials).trans
    (isZero_differentials_iff_universalDerivation_eq_zero f)

/-- An arbitrary morphism of schemes `f : X ⟶ S` is formally unramified if and only if the stalk
`f.differentials.presheaf.stalk x` is a subsingleton at every point `x : X`. -/
theorem formallyUnramified_iff_forall_subsingleton_stalk :
    FormallyUnramified f ↔ ∀ x : X, Subsingleton (f.differentials.presheaf.stalk x) :=
  (f.formallyUnramified_iff_isZero_differentials).trans
    (isZero_differentials_iff_forall_subsingleton_stalk f)

/-- An arbitrary morphism of schemes `f : X ⟶ S` is formally unramified if and only if the stalk
homomorphism `(f.stalkMap x).hom` is formally unramified at every point `x : X`. -/
theorem formallyUnramified_iff_forall_stalkMap :
    FormallyUnramified f ↔ ∀ x : X, (f.stalkMap x).hom.FormallyUnramified := by
  rw [f.formallyUnramified_iff_forall_subsingleton_stalk]
  exact forall_congr' fun x ↦ (f.formallyUnramified_stalkMap_iff_subsingleton_stalk x).symm

/-- An arbitrary morphism of schemes `f : X ⟶ S` is unramified (locally of finite type and
formally unramified) if and only if `f` is locally of finite type and `Ω_{X/S}` is zero. -/
theorem unramified_iff_locallyOfFiniteType_and_isZero_differentials :
    TauCeti.AlgebraicGeometry.Unramified f ↔ LocallyOfFiniteType f ∧ IsZero f.differentials := by
  rw [TauCeti.AlgebraicGeometry.unramified_iff, f.formallyUnramified_iff_isZero_differentials]

/-- An arbitrary morphism of schemes `f : X ⟶ S` is unramified if and only if `f` is locally of
finite type and `f.universalDerivation = 0`. -/
theorem unramified_iff_locallyOfFiniteType_and_universalDerivation_eq_zero :
    TauCeti.AlgebraicGeometry.Unramified f ↔
      LocallyOfFiniteType f ∧ f.universalDerivation = 0 := by
  rw [f.unramified_iff_locallyOfFiniteType_and_isZero_differentials,
    isZero_differentials_iff_universalDerivation_eq_zero]

/-- If `f : X ⟶ S` is unramified, then `Ω_{X/S}` is zero in `X.Modules`. -/
theorem isZero_differentials_of_unramified [TauCeti.AlgebraicGeometry.Unramified f] :
    IsZero f.differentials :=
  f.isZero_differentials_of_formallyUnramified

end UnramifiedCriteria

/-! ### Part 2: Differential support, Fitting and annihilator ideals, and the unramified locus -/

section DifferentialSupport

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The support `Supp(Ω_{X/S})` of the sheaf of relative differentials of a morphism of schemes
`f : X ⟶ S`, consisting of all points `x : X` at which the stalk `(Ω_{X/S})_x` is nontrivial. -/
def differentialSupport : Set X :=
  {x : X | Nontrivial (f.differentials.presheaf.stalk x)}

/-- Definitional unfolding of `f.differentialSupport` as the set of points with nontrivial
differential stalk. -/
lemma differentialSupport_def :
    f.differentialSupport = {x : X | Nontrivial (f.differentials.presheaf.stalk x)} := by
  rfl

/-- A point `x : X` lies in `f.differentialSupport` if and only if the stalk
`f.differentials.presheaf.stalk x` is nontrivial. -/
@[simp, grind =]
lemma mem_differentialSupport_iff {x : X} :
    x ∈ f.differentialSupport ↔ Nontrivial (f.differentials.presheaf.stalk x) := by
  rfl

/-- A point `x : X` lies in `f.differentialSupport` if and only if the stalk ring homomorphism
`(f.stalkMap x).hom : 𝒪_{S, f(x)} →+* 𝒪_{X, x}` is not formally unramified. -/
theorem mem_differentialSupport_iff_not_formallyUnramified_stalkMap (x : X) :
    x ∈ f.differentialSupport ↔ ¬ (f.stalkMap x).hom.FormallyUnramified := by
  rw [mem_differentialSupport_iff, f.formallyUnramified_stalkMap_iff_subsingleton_stalk x,
    not_subsingleton_iff_nontrivial]

/-- For any morphism of schemes `f : X ⟶ S`, the support `f.differentialSupport` coincides with
the set of points `x : X` at which `(f.stalkMap x).hom` is not formally unramified. -/
theorem differentialSupport_eq_setOf_not_formallyUnramified_stalkMap :
    f.differentialSupport = {x : X | ¬ (f.stalkMap x).hom.FormallyUnramified} := by
  ext x
  exact f.mem_differentialSupport_iff_not_formallyUnramified_stalkMap x

/-- For any morphism of schemes `f : X ⟶ S`, the differential support `f.differentialSupport`
equals `f.ramificationLocus`. -/
theorem differentialSupport_eq_ramificationLocus :
    f.differentialSupport = f.ramificationLocus := by
  ext x
  rw [f.mem_differentialSupport_iff_not_formallyUnramified_stalkMap x, mem_ramificationLocus_iff]

/-- The differential support `f.differentialSupport` is empty if and only if `f` is formally
unramified. -/
theorem differentialSupport_eq_empty_iff_formallyUnramified :
    f.differentialSupport = ∅ ↔ FormallyUnramified f := by
  rw [Set.eq_empty_iff_forall_notMem, f.formallyUnramified_iff_forall_subsingleton_stalk]
  exact forall_congr' fun x ↦ by rw [mem_differentialSupport_iff, not_nontrivial_iff_subsingleton]

/-- If `f : X ⟶ S` is formally unramified, then its differential support `f.differentialSupport`
is empty. -/
@[simp, grind =]
lemma differentialSupport_eq_empty_of_formallyUnramified [FormallyUnramified f] :
    f.differentialSupport = ∅ :=
  (f.differentialSupport_eq_empty_iff_formallyUnramified).mpr inferInstance

/-- Over an affine open `U` of `X` mapping into an affine open `V` of `S`, the annihilator ideal
of `CommRingCat.KaehlerDifferential (f.appLE V U e)` in `Γ(X, U)` agrees with the annihilator
ideal of `Γ(f.differentials, U)`. -/
theorem annihilator_kaehlerDifferential_appLE_eq {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    Module.annihilator Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) =
      Module.annihilator Γ(X, U) Γ(f.differentials, U) :=
  (f.differentialsAppLEEquiv hV hU e).annihilator_eq

end DifferentialSupport

section LocallyOfFiniteTypeSupport

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]

/-- If `f : X ⟶ S` is locally of finite type, then over every affine open `U : X.affineOpens` the
section module `Γ(f.differentials, U)` is finitely generated over `Γ(X, U)`. -/
instance instFiniteSectionsDifferentialsAffineOpens (U : X.affineOpens) :
    Module.Finite Γ(X, U) Γ(f.differentials, U) :=
  f.differentials.finite_sections_of_isAffineOpen U.1 U.2

/-- If `f : X ⟶ S` is locally of finite type, then over any affine open `U` of `X` mapping into an
affine open `V` of `S`, the Kähler differential module
`CommRingCat.KaehlerDifferential (f.appLE V U e)` is finitely generated over `Γ(X, U)`. -/
theorem finite_kaehlerDifferential_appLE {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    Module.Finite Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have _ : Algebra.FiniteType Γ(S, V) Γ(X, U) :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE hV hU e)
  exact inferInstanceAs (Module.Finite Γ(X, U) Ω[Γ(X, U)⁄Γ(S, V)])

/-- Affine-open typeclass specialization of `finite_kaehlerDifferential_appLE`. -/
instance instFiniteKaehlerDifferentialAppLEAffineOpens (V : S.affineOpens) (U : X.affineOpens)
    (e : U.1 ≤ f ⁻¹ᵁ V.1) :
    Module.Finite Γ(X, U.1) (CommRingCat.KaehlerDifferential (f.appLE V.1 U.1 e)) :=
  f.finite_kaehlerDifferential_appLE V.2 U.2 e

/-- The annihilator ideal sheaf `Ann_{𝒪_X}(Ω_{X/S})` of `f.differentials` for a morphism
`f : X ⟶ S` locally of finite type. -/
def differentialAnnihilator : X.IdealSheafData :=
  f.differentials.annihilator
    (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2)

/-- Definitional unfolding of `f.differentialAnnihilator` as the annihilator ideal sheaf of
`f.differentials`. -/
lemma differentialAnnihilator_def :
    f.differentialAnnihilator =
      f.differentials.annihilator
        (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2) := by
  rfl

/-- Over an affine open `U : X.affineOpens`, the ideal of `f.differentialAnnihilator` is the
module annihilator `Module.annihilator Γ(X, U) Γ(f.differentials, U)`. -/
@[simp, grind =]
lemma differentialAnnihilator_ideal (U : X.affineOpens) :
    f.differentialAnnihilator.ideal U = Module.annihilator Γ(X, U) Γ(f.differentials, U) := by
  rw [differentialAnnihilator_def, Scheme.Modules.annihilator_ideal]

/-- The `k`-th Fitting ideal sheaf `Fitt_k(Ω_{X/S})` of `f.differentials` for a morphism
`f : X ⟶ S` locally of finite type. -/
def differentialFittingIdeal (k : ℕ) : X.IdealSheafData :=
  f.differentials.fittingIdeal
    (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2) k

/-- Definitional unfolding of `f.differentialFittingIdeal k` as the `k`-th Fitting ideal sheaf
of `f.differentials`. -/
lemma differentialFittingIdeal_def (k : ℕ) :
    f.differentialFittingIdeal k =
      f.differentials.fittingIdeal
        (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2) k := by
  rfl

/-- Over an affine open `U : X.affineOpens`, the ideal of `f.differentialFittingIdeal k` is
`TauCeti.fittingIdeal Γ(X, U) Γ(f.differentials, U) k`. -/
@[simp, grind =]
lemma differentialFittingIdeal_ideal (k : ℕ) (U : X.affineOpens) :
    (f.differentialFittingIdeal k).ideal U =
      TauCeti.fittingIdeal Γ(X, U) Γ(f.differentials, U) k := by
  rw [differentialFittingIdeal_def, Scheme.Modules.fittingIdeal_ideal]

/-- For `f : X ⟶ S` locally of finite type, the support of the annihilator ideal sheaf of
`f.differentials` equals `f.differentialSupport`. -/
theorem support_annihilator_differentials :
    ((f.differentials.annihilator
      (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2)).support : Set X) =
      f.differentialSupport := by
  ext x
  exact f.differentials.mem_support_annihilator_iff_nontrivial_stalk
    (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2)

/-- For `f : X ⟶ S` locally of finite type, the support of `f.differentialAnnihilator` equals
`f.differentialSupport`. -/
@[simp, grind =]
lemma support_differentialAnnihilator :
    (f.differentialAnnihilator.support : Set X) = f.differentialSupport := by
  rw [differentialAnnihilator_def]
  exact f.support_annihilator_differentials

/-- For `f : X ⟶ S` locally of finite type, the support of the zeroth Fitting ideal sheaf of
`f.differentials` equals `f.differentialSupport`. -/
theorem support_fittingIdeal_zero_differentials :
    ((f.differentials.fittingIdeal
      (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2) 0).support : Set X) =
      f.differentialSupport := by
  have hsupp := congrArg SetLike.coe (f.differentials.support_annihilator
    (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2))
  exact hsupp.symm.trans f.support_annihilator_differentials

/-- For `f : X ⟶ S` locally of finite type, the support of `f.differentialFittingIdeal 0` equals
`f.differentialSupport`. -/
@[simp, grind =]
lemma support_differentialFittingIdeal_zero :
    ((f.differentialFittingIdeal 0).support : Set X) = f.differentialSupport := by
  rw [differentialFittingIdeal_def]
  exact f.support_fittingIdeal_zero_differentials

/-- If `f : X ⟶ S` is locally of finite type, then `f.differentialSupport` is closed in `X`. -/
theorem isClosed_differentialSupport : IsClosed f.differentialSupport :=
  f.differentials.isClosed_setOf_nontrivial_stalk
    (fun U ↦ f.differentials.finite_sections_of_isAffineOpen U.1 U.2)

/-- Over an affine open `U` of `X` mapping into an affine open `V` of `S`, the `k`-th Fitting ideal
of `CommRingCat.KaehlerDifferential (f.appLE V U e)` in `Γ(X, U)` agrees with the `k`-th Fitting
ideal of `Γ(f.differentials, U)`. -/
theorem fittingIdeal_kaehlerDifferential_appLE_eq {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) (k : ℕ) :
    @TauCeti.fittingIdeal Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) _ _ _
      (f.finite_kaehlerDifferential_appLE hV hU e) k =
      @TauCeti.fittingIdeal Γ(X, U) Γ(f.differentials, U) _ _ _
        (f.finite_differentials_sections hV hU e) k := by
  let _ : Module.Finite Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) :=
    f.finite_kaehlerDifferential_appLE hV hU e
  let _ : Module.Finite Γ(X, U) Γ(f.differentials, U) :=
    f.finite_differentials_sections hV hU e
  exact TauCeti.fittingIdeal_congr (f.differentialsAppLEEquiv hV hU e) k

/-- Affine chart annihilator formula for `f.differentialSupport`: for affine opens `V ⊆ S` and
`U ⊆ f⁻¹(V)` and any point `x ∈ U`, `x ∈ f.differentialSupport` holds if and only if `x` lies in
the zero locus of `Module.annihilator Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e))`
on `U`. -/
theorem mem_differentialSupport_iff_mem_zeroLocus_annihilator {V : S.Opens} (hV : IsAffineOpen V)
    {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) {x : X} (hx : x ∈ U) :
    x ∈ f.differentialSupport ↔
      x ∈ X.zeroLocus (U := U)
        (Module.annihilator Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e))) := by
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [← f.support_differentialAnnihilator, SetLike.mem_coe,
    Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hx, differentialAnnihilator_ideal,
    f.annihilator_kaehlerDifferential_appLE_eq hV hU e]

/-- Affine chart zeroth Fitting ideal formula for `f.differentialSupport`: for affine opens
`V ⊆ S` and `U ⊆ f⁻¹(V)` and any point `x ∈ U`, `x ∈ f.differentialSupport` holds if and only if
`x` lies in `X.zeroLocus (U := U) (Fitt_0(Ω[Γ(X, U)/Γ(S, V)]))`. -/
theorem mem_differentialSupport_iff_mem_zeroLocus_fittingIdeal_zero {V : S.Opens}
    (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    {x : X} (hx : x ∈ U) :
    x ∈ f.differentialSupport ↔
      x ∈ X.zeroLocus (U := U)
        (@TauCeti.fittingIdeal Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) _ _ _
          (f.finite_kaehlerDifferential_appLE hV hU e) 0) := by
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [← f.support_differentialFittingIdeal_zero, SetLike.mem_coe,
    Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hx, differentialFittingIdeal_ideal,
    f.fittingIdeal_kaehlerDifferential_appLE_eq hV hU e 0]

/-- Specialization of `mem_differentialSupport_iff_mem_zeroLocus_fittingIdeal_zero` to bundled
affine opens `V : S.affineOpens` and `U : X.affineOpens`. -/
theorem mem_differentialSupport_iff_mem_zeroLocus_fittingIdeal_zero_affineOpens
    (V : S.affineOpens) (U : X.affineOpens) (e : U.1 ≤ f ⁻¹ᵁ V.1) {x : X} (hx : x ∈ U.1) :
    x ∈ f.differentialSupport ↔
      x ∈ X.zeroLocus (U := U.1)
        (TauCeti.fittingIdeal Γ(X, U.1) (CommRingCat.KaehlerDifferential (f.appLE V.1 U.1 e)) 0) :=
  f.mem_differentialSupport_iff_mem_zeroLocus_fittingIdeal_zero V.2 U.2 e hx

/-- Set-intersection form of the affine chart annihilator description: on affine opens `V ⊆ S` and
`U ⊆ f⁻¹(V)`, `f.differentialSupport ∩ U` agrees inside `U` with the zero locus of
`Ann_{Γ(X, U)}(Ω[Γ(X, U)/Γ(S, V)])`. -/
theorem differentialSupport_inter_eq_zeroLocus_annihilator_inter {V : S.Opens}
    (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    f.differentialSupport ∩ (U : Set X) =
      X.zeroLocus (U := U)
        (Module.annihilator Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e))) ∩
        (U : Set X) := by
  ext x
  exact and_congr_left fun hx ↦ f.mem_differentialSupport_iff_mem_zeroLocus_annihilator hV hU e hx

/-- Set-intersection form of the affine chart zeroth Fitting ideal description: on affine opens
`V ⊆ S` and `U ⊆ f⁻¹(V)`, `f.differentialSupport ∩ U` agrees inside `U` with the zero locus of
`Fitt_0(Ω[Γ(X, U)/Γ(S, V)])`. -/
theorem differentialSupport_inter_eq_zeroLocus_fittingIdeal_zero_inter {V : S.Opens}
    (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    f.differentialSupport ∩ (U : Set X) =
      X.zeroLocus (U := U)
        (@TauCeti.fittingIdeal Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) _ _ _
          (f.finite_kaehlerDifferential_appLE hV hU e) 0) ∩
        (U : Set X) := by
  ext x
  exact and_congr_left fun hx ↦
    f.mem_differentialSupport_iff_mem_zeroLocus_fittingIdeal_zero hV hU e hx

/-! ### The open unramified locus and its universal maximality property -/

/-- The unramified locus `U_{\mathrm{unr}}(f)` of a morphism of schemes `f : X ⟶ S` locally of
finite type, defined as the open complement of `f.differentialSupport`. -/
def unramifiedLocus : X.Opens :=
  ⟨f.differentialSupportᶜ, f.isClosed_differentialSupport.isOpen_compl⟩

/-- Definitional unfolding of `f.unramifiedLocus` as the open complement of
`f.differentialSupport`. -/
lemma unramifiedLocus_def :
    f.unramifiedLocus = ⟨f.differentialSupportᶜ, f.isClosed_differentialSupport.isOpen_compl⟩ := by
  rfl

/-- The underlying set of `f.unramifiedLocus` is the complement `f.differentialSupportᶜ`. -/
lemma coe_unramifiedLocus :
    (f.unramifiedLocus : Set X) = f.differentialSupportᶜ := by
  rfl

/-- A point `x : X` lies in `f.unramifiedLocus` if and only if the stalk
`f.differentials.presheaf.stalk x` is a subsingleton. -/
@[simp, grind =]
lemma mem_unramifiedLocus_iff {x : X} :
    x ∈ f.unramifiedLocus ↔ Subsingleton (f.differentials.presheaf.stalk x) := by
  change x ∈ f.differentialSupportᶜ ↔ _
  rw [Set.mem_compl_iff, mem_differentialSupport_iff, not_nontrivial_iff_subsingleton]

/-- A point `x : X` lies in `f.unramifiedLocus` if and only if the stalk map `(f.stalkMap x).hom`
is formally unramified. -/
theorem mem_unramifiedLocus_iff_formallyUnramified_stalkMap (x : X) :
    x ∈ f.unramifiedLocus ↔ (f.stalkMap x).hom.FormallyUnramified := by
  rw [mem_unramifiedLocus_iff, f.formallyUnramified_stalkMap_iff_subsingleton_stalk x]

/-- Universal maximality of `f.unramifiedLocus` along open immersions: for any open immersion
`u : W ⟶ X`, `u ≫ f` is unramified if and only if `u.opensRange ≤ f.unramifiedLocus`. -/
theorem unramified_comp_iff_opensRange_le {W : Scheme.{u}} (u : W ⟶ X) [IsOpenImmersion u] :
    TauCeti.AlgebraicGeometry.Unramified (u ≫ f) ↔ u.opensRange ≤ f.unramifiedLocus := by
  have hft : LocallyOfFiniteType (u ≫ f) := inferInstance
  rw [TauCeti.AlgebraicGeometry.unramified_iff, and_iff_right hft,
    (u ≫ f).formallyUnramified_iff_forall_stalkMap]
  constructor
  · intro hu x hx
    obtain ⟨y, rfl⟩ : x ∈ Set.range u := hx
    rw [f.mem_unramifiedLocus_iff_formallyUnramified_stalkMap (u y)]
    exact (RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff u f y).mp
      (hu y)
  · intro hle y
    have huy : u y ∈ f.unramifiedLocus := hle ⟨y, rfl⟩
    rw [RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff u f y]
    exact (f.mem_unramifiedLocus_iff_formallyUnramified_stalkMap (u y)).mp huy

/-- Universal maximality of `f.unramifiedLocus` among open subschemes: for any open subscheme
`W : X.Opens`, the restricted morphism `W.ι ≫ f` is unramified if and only if
`W ≤ f.unramifiedLocus`. -/
theorem unramified_ι_comp_iff (W : X.Opens) :
    TauCeti.AlgebraicGeometry.Unramified (W.ι ≫ f) ↔ W ≤ f.unramifiedLocus := by
  rw [f.unramified_comp_iff_opensRange_le W.ι, Scheme.Opens.opensRange_ι]

/-- The restriction `f.unramifiedLocus.ι ≫ f` of a locally finite-type morphism `f : X ⟶ S` to
its unramified locus is unramified. -/
instance instUnramifiedCompUnramifiedLocus :
    TauCeti.AlgebraicGeometry.Unramified (f.unramifiedLocus.ι ≫ f) :=
  (f.unramified_ι_comp_iff f.unramifiedLocus).mpr le_rfl

/-- For `f : X ⟶ S` locally of finite type, `f.unramifiedLocus = ⊤` holds if and only if `f` is
unramified. -/
theorem unramifiedLocus_eq_top_iff :
    f.unramifiedLocus = ⊤ ↔ TauCeti.AlgebraicGeometry.Unramified f := by
  have hft : LocallyOfFiniteType f := inferInstance
  rw [SetLike.ext'_iff, coe_unramifiedLocus, TopologicalSpace.Opens.coe_top,
    ← Set.compl_empty, compl_inj_iff, f.differentialSupport_eq_empty_iff_formallyUnramified,
    TauCeti.AlgebraicGeometry.unramified_iff, and_iff_right hft]

end LocallyOfFiniteTypeSupport

/-- If `f : X ⟶ S` is unramified, then its unramified locus `f.unramifiedLocus` is `⊤`. -/
@[simp, grind =]
lemma unramifiedLocus_eq_top {X S : Scheme.{u}} (f : X ⟶ S)
    [TauCeti.AlgebraicGeometry.Unramified f] :
    f.unramifiedLocus = ⊤ :=
  (f.unramifiedLocus_eq_top_iff).mpr inferInstance

/-! ### Part 3: Differential characterizations of étale morphisms -/

section EtaleCriteria

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- If `f : X ⟶ S` is étale, then `Ω_{X/S}` is zero in `X.Modules`. -/
theorem isZero_differentials_of_etale [Etale f] :
    IsZero f.differentials :=
  f.isZero_differentials_of_formallyUnramified

/-- An arbitrary morphism of schemes `f : X ⟶ S` is étale if and only if `f` is flat, locally of
finite presentation, and `Ω_{X/S}` is zero in `X.Modules`. -/
theorem etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials :
    Etale f ↔ Flat f ∧ LocallyOfFinitePresentation f ∧ IsZero f.differentials := by
  rw [Etale.iff_flat_and_formallyUnramified, f.formallyUnramified_iff_isZero_differentials]
  tauto

/-- Constructor for `Etale f` from flatness, local finite presentation, and vanishing of
`f.differentials`. -/
theorem etale_of_flat_of_locallyOfFinitePresentation_of_isZero_differentials
    [Flat f] [LocallyOfFinitePresentation f] (hz : IsZero f.differentials) :
    Etale f :=
  (f.etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials).mpr
    ⟨inferInstance, inferInstance, hz⟩

/-- An arbitrary morphism of schemes `f : X ⟶ S` is étale if and only if `f` is smooth and
`Ω_{X/S}` is zero in `X.Modules`. -/
theorem etale_iff_smooth_and_isZero_differentials :
    Etale f ↔ Smooth f ∧ IsZero f.differentials := by
  constructor
  · intro _
    exact ⟨inferInstance, f.isZero_differentials_of_etale⟩
  · rintro ⟨_, hz⟩
    exact f.etale_of_flat_of_locallyOfFinitePresentation_of_isZero_differentials hz

/-- An arbitrary morphism of schemes `f : X ⟶ S` is smooth of relative dimension `0` if and only
if `f` is smooth and `Ω_{X/S}` is zero in `X.Modules`. -/
theorem smoothOfRelativeDimension_zero_iff_smooth_and_isZero_differentials :
    SmoothOfRelativeDimension 0 f ↔ Smooth f ∧ IsZero f.differentials :=
  (Etale.iff_smoothOfRelativeDimension_zero f).symm.trans
    f.etale_iff_smooth_and_isZero_differentials

/-- Four-way equivalence characterizing étale morphisms of schemes `f : X ⟶ S`:
1. `Etale f`;
2. `SmoothOfRelativeDimension 0 f`;
3. `Smooth f ∧ IsZero f.differentials`;
4. `Flat f ∧ LocallyOfFinitePresentation f ∧ IsZero f.differentials`. -/
theorem etale_tfae :
    List.TFAE
      [Etale f,
       SmoothOfRelativeDimension 0 f,
       Smooth f ∧ IsZero f.differentials,
       Flat f ∧ LocallyOfFinitePresentation f ∧ IsZero f.differentials] := by
  tfae_have 1 ↔ 2 := Etale.iff_smoothOfRelativeDimension_zero f
  tfae_have 1 ↔ 3 := f.etale_iff_smooth_and_isZero_differentials
  tfae_have 1 ↔ 4 := f.etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials
  tfae_finish

end EtaleCriteria

/-! ### Part 4: Irredundancy counterexamples and nontrivial étale witness -/

section IrredundancyWitnesses

open Polynomial

/-- The closed immersion `Spec K ⟶ Spec K[X]` induced by evaluation at `0 : K`
(`Polynomial.evalRingHom 0`), cutting out the origin of the affine line over a field `K`. -/
def specEvalZeroHom (K : Type u) [Field K] :
    Spec (.of K) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))

/-- Definitional unfolding of `specEvalZeroHom K` as
`Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))`. -/
lemma specEvalZeroHom_def (K : Type u) [Field K] :
    specEvalZeroHom K = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) := by
  rfl

/-- Over any field `K`, the origin inclusion `specEvalZeroHom K : Spec K ⟶ Spec K[X]` is locally
of finite presentation. -/
theorem locallyOfFinitePresentation_specEvalZeroHom (K : Type u) [Field K] :
    LocallyOfFinitePresentation (specEvalZeroHom K) := by
  rw [specEvalZeroHom_def, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.FinitePresentation.of_surjective _
    (fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩) (IsNoetherian.noetherian _)

/-- Over any field `K`, the origin inclusion `specEvalZeroHom K : Spec K ⟶ Spec K[X]` is formally
unramified. -/
theorem formallyUnramified_specEvalZeroHom (K : Type u) [Field K] :
    FormallyUnramified (specEvalZeroHom K) := by
  rw [specEvalZeroHom_def, HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
  exact RingHom.FormallyUnramified.of_surjective fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩

/-- Over any field `K`, the sheaf of relative differentials of `specEvalZeroHom K` is zero. -/
theorem isZero_differentials_specEvalZeroHom (K : Type u) [Field K] :
    IsZero (specEvalZeroHom K).differentials :=
  have _ : FormallyUnramified (specEvalZeroHom K) := formallyUnramified_specEvalZeroHom K
  (specEvalZeroHom K).isZero_differentials_of_formallyUnramified

/-- Over any field `K`, the origin inclusion `specEvalZeroHom K : Spec K ⟶ Spec K[X]` is not
flat, because `X ∈ K[X]` is a non-zero-divisor annihilating `1 ∈ K`. -/
theorem not_flat_specEvalZeroHom (K : Type u) [Field K] :
    ¬ Flat (specEvalZeroHom K) := by
  rw [specEvalZeroHom_def, HasRingHomProperty.Spec_iff (P := @Flat)]
  intro hflat
  let _ : Algebra K[X] K := (Polynomial.evalRingHom (0 : K)).toAlgebra
  have _ : Module.Flat K[X] K := hflat
  have hreg : IsSMulRegular K (Polynomial.X : K[X]) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  have hsmul : (Polynomial.X : K[X]) • (1 : K) = (Polynomial.X : K[X]) • (0 : K) := by
    change Polynomial.eval (0 : K) Polynomial.X * 1 = Polynomial.eval (0 : K) Polynomial.X * 0
    simp
  exact one_ne_zero (hreg hsmul)

/-- Over any field `K`, the origin inclusion `specEvalZeroHom K : Spec K ⟶ Spec K[X]` is not
étale. -/
theorem not_etale_specEvalZeroHom (K : Type u) [Field K] :
    ¬ Etale (specEvalZeroHom K) := by
  rw [etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials]
  exact fun h ↦ not_flat_specEvalZeroHom K h.1

/-- First irredundancy witness over an arbitrary field `K` (flatness cannot be dropped):
`specEvalZeroHom K : Spec K ⟶ Spec K[X]` has nonempty source, is locally of finite presentation,
and has zero differentials, yet is neither flat nor étale. -/
theorem specEvalZeroHom_irredundancy (K : Type u) [Field K] :
    Nonempty (Spec (.of K)) ∧
      LocallyOfFinitePresentation (specEvalZeroHom K) ∧
      IsZero (specEvalZeroHom K).differentials ∧
      ¬ Flat (specEvalZeroHom K) ∧
      ¬ Etale (specEvalZeroHom K) :=
  ⟨inferInstance, locallyOfFinitePresentation_specEvalZeroHom K,
    isZero_differentials_specEvalZeroHom K, not_flat_specEvalZeroHom K,
    not_etale_specEvalZeroHom K⟩

/-- Specialization of `specEvalZeroHom_irredundancy` to `ℚ`. -/
theorem specEvalZeroHom_irredundancy_rat :
    Nonempty (Spec (.of ℚ)) ∧
      LocallyOfFinitePresentation (specEvalZeroHom ℚ) ∧
      IsZero (specEvalZeroHom ℚ).differentials ∧
      ¬ Flat (specEvalZeroHom ℚ) ∧
      ¬ Etale (specEvalZeroHom ℚ) :=
  specEvalZeroHom_irredundancy ℚ

private lemma flat_specAlgebraMap_int_rat :
    Flat (Spec.algebraMap ℤ ℚ) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change (algebraMap ℤ ℚ).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

private lemma formallyUnramified_specAlgebraMap_int_rat :
    FormallyUnramified (Spec.algebraMap ℤ ℚ) := by
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
  change (algebraMap ℤ ℚ).FormallyUnramified
  rw [RingHom.formallyUnramified_algebraMap]
  exact Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors ℤ)

/-- The sheaf of relative differentials of `Spec ℚ ⟶ Spec ℤ` is zero. -/
theorem isZero_differentials_specAlgebraMap_int_rat :
    IsZero (Spec.algebraMap ℤ ℚ).differentials :=
  have _ : FormallyUnramified (Spec.algebraMap ℤ ℚ) := formallyUnramified_specAlgebraMap_int_rat
  (Spec.algebraMap ℤ ℚ).isZero_differentials_of_formallyUnramified

private lemma not_locallyOfFiniteType_specAlgebraMap_int_rat :
    ¬ LocallyOfFiniteType (Spec.algebraMap ℤ ℚ) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change ¬ (algebraMap ℤ ℚ).FiniteType
  rw [RingHom.finiteType_algebraMap]
  intro hft
  obtain ⟨s, hs⟩ := hft.out
  set D : ℕ := ∏ q ∈ s, q.den with hD_def
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
  let R : Subalgebra ℤ ℚ :=
    { carrier := {x : ℚ | ∃ k : ℕ, ∃ m : ℤ, x * (D : ℚ) ^ k = m}
      mul_mem' := by
        rintro a b ⟨k₁, m₁, h₁⟩ ⟨k₂, m₂, h₂⟩
        refine ⟨k₁ + k₂, m₁ * m₂, ?_⟩
        push_cast
        calc a * b * (D : ℚ) ^ (k₁ + k₂)
            = (a * (D : ℚ) ^ k₁) * (b * (D : ℚ) ^ k₂) := by rw [pow_add]; ring
          _ = (m₁ : ℚ) * (m₂ : ℚ) := by rw [h₁, h₂]
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨k₁, m₁, h₁⟩ ⟨k₂, m₂, h₂⟩
        refine ⟨k₁ + k₂, m₁ * (D : ℤ) ^ k₂ + m₂ * (D : ℤ) ^ k₁, ?_⟩
        push_cast
        calc (a + b) * (D : ℚ) ^ (k₁ + k₂)
            = a * (D : ℚ) ^ k₁ * (D : ℚ) ^ k₂ + b * (D : ℚ) ^ k₂ * (D : ℚ) ^ k₁ := by
                rw [pow_add]; ring
          _ = (m₁ : ℚ) * (D : ℚ) ^ k₂ + (m₂ : ℚ) * (D : ℚ) ^ k₁ := by rw [h₁, h₂]
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun z ↦ ⟨0, z, by simp⟩ }
  have hsR : (s : Set ℚ) ⊆ R := by
    intro q hq
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) hq
    refine ⟨1, q.num * (c : ℤ), ?_⟩
    rw [pow_one, ← hD_def] at *
    rw [hc]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have htop : R = ⊤ := top_unique (hs ▸ Algebra.adjoin_le hsR)
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (D + 1)
  have hp_mem : ((p : ℚ)⁻¹ : ℚ) ∈ R := by rw [htop]; trivial
  obtain ⟨k, m, hkm⟩ := hp_mem
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hcast : ((D ^ k : ℕ) : ℚ) = ((m * (p : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (D : ℚ) ^ k = (D : ℚ) ^ k * (p : ℚ)⁻¹ * (p : ℚ) := by
          rw [inv_mul_cancel_right₀ hp_ne]
      _ = (p : ℚ)⁻¹ * (D : ℚ) ^ k * (p : ℚ) := by ring
      _ = (m : ℚ) * (p : ℚ) := by rw [hkm]
  have heq_int : (D : ℤ) ^ k = m * (p : ℤ) := by exact_mod_cast hcast
  have hdvd_int : (p : ℤ) ∣ (D : ℤ) ^ k := ⟨m, by linarith⟩
  have hdvd_nat : p ∣ D ^ k := Int.ofNat_dvd.mp (by simpa using hdvd_int)
  have hdvd : p ∣ D := hp_prime.dvd_of_dvd_pow hdvd_nat
  exact absurd (Nat.le_of_dvd hD_pos hdvd) (by omega)

private lemma not_locallyOfFinitePresentation_specAlgebraMap_int_rat :
    ¬ LocallyOfFinitePresentation (Spec.algebraMap ℤ ℚ) := by
  intro _
  exact not_locallyOfFiniteType_specAlgebraMap_int_rat inferInstance

private lemma not_etale_specAlgebraMap_int_rat :
    ¬ Etale (Spec.algebraMap ℤ ℚ) := by
  rw [etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials]
  exact fun h ↦ not_locallyOfFinitePresentation_specAlgebraMap_int_rat h.2.1

/-- Second irredundancy witness (local finite presentation cannot be dropped): the localization
morphism `Spec ℚ ⟶ Spec ℤ` has nonempty source, is flat, and has zero differentials, yet is
neither locally of finite presentation nor étale. -/
theorem specAlgebraMap_int_rat_irredundancy :
    Nonempty (Spec (.of ℚ)) ∧
      Flat (Spec.algebraMap ℤ ℚ) ∧
      IsZero (Spec.algebraMap ℤ ℚ).differentials ∧
      ¬ LocallyOfFinitePresentation (Spec.algebraMap ℤ ℚ) ∧
      ¬ Etale (Spec.algebraMap ℤ ℚ) :=
  ⟨inferInstance, flat_specAlgebraMap_int_rat, isZero_differentials_specAlgebraMap_int_rat,
    not_locallyOfFinitePresentation_specAlgebraMap_int_rat, not_etale_specAlgebraMap_int_rat⟩

private lemma flat_specAlgebraMap_polynomial (K : Type u) [Field K] :
    Flat (Spec.algebraMap K (Polynomial K)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change (algebraMap K (Polynomial K)).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

private lemma locallyOfFinitePresentation_specAlgebraMap_polynomial (K : Type u) [Field K] :
    LocallyOfFinitePresentation (Spec.algebraMap K (Polynomial K)) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  change (algebraMap K (Polynomial K)).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]
  infer_instance

/-- Over any field `K`, the global sections of `Ω_{𝔸¹_K / K}` are nontrivial. -/
theorem nontrivial_sections_differentials_specAlgebraMap_polynomial (K : Type u) [Field K] :
    Nontrivial Γ((Spec.algebraMap K (Polynomial K)).differentials, ⊤) :=
  nontrivial_sections_differentials_spec_polynomial K

/-- Over any field `K`, the sheaf of relative differentials of `Spec K[X] ⟶ Spec K` is nonzero. -/
theorem not_isZero_differentials_specAlgebraMap_polynomial (K : Type u) [Field K] :
    ¬ IsZero (Spec.algebraMap K (Polynomial K)).differentials := by
  rw [isZero_differentials_iff_forall_subsingleton_sections]
  intro hsub
  have _ : Nontrivial Γ((Spec.algebraMap K (Polynomial K)).differentials, ⊤) :=
    nontrivial_sections_differentials_specAlgebraMap_polynomial K
  exact not_subsingleton _ (hsub ⊤)

/-- Over any field `K`, the affine line projection `Spec K[X] ⟶ Spec K` has nonempty
differential support. -/
theorem differentialSupport_nonempty_specAlgebraMap_polynomial (K : Type u) [Field K] :
    (Spec.algebraMap K (Polynomial K)).differentialSupport.Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  have _ : FormallyUnramified (Spec.algebraMap K (Polynomial K)) :=
    ((Spec.algebraMap K (Polynomial K)).differentialSupport_eq_empty_iff_formallyUnramified).mp
      hemp
  exact not_isZero_differentials_specAlgebraMap_polynomial K
    (Spec.algebraMap K (Polynomial K)).isZero_differentials_of_formallyUnramified

private lemma not_etale_specAlgebraMap_polynomial (K : Type u) [Field K] :
    ¬ Etale (Spec.algebraMap K (Polynomial K)) := by
  rw [etale_iff_flat_and_locallyOfFinitePresentation_and_isZero_differentials]
  exact fun h ↦ not_isZero_differentials_specAlgebraMap_polynomial K h.2.2

/-- Third irredundancy witness over an arbitrary field `K` (vanishing of `Ω_{X/S}` cannot be
dropped): the affine line `Spec K[X] ⟶ Spec K` has nonempty source, is flat, and is locally of
finite presentation, yet its sheaf of differentials is nonzero and it is not étale. -/
theorem specAlgebraMap_polynomial_irredundancy (K : Type u) [Field K] :
    Nonempty (Spec (.of (Polynomial K))) ∧
      Flat (Spec.algebraMap K (Polynomial K)) ∧
      LocallyOfFinitePresentation (Spec.algebraMap K (Polynomial K)) ∧
      ¬ IsZero (Spec.algebraMap K (Polynomial K)).differentials ∧
      ¬ Etale (Spec.algebraMap K (Polynomial K)) :=
  ⟨inferInstance, flat_specAlgebraMap_polynomial K,
    locallyOfFinitePresentation_specAlgebraMap_polynomial K,
    not_isZero_differentials_specAlgebraMap_polynomial K,
    not_etale_specAlgebraMap_polynomial K⟩

/-- Specialization of `specAlgebraMap_polynomial_irredundancy` to `ℚ`. -/
theorem specAlgebraMap_polynomial_rat_irredundancy :
    Nonempty (Spec (.of (Polynomial ℚ))) ∧
      Flat (Spec.algebraMap ℚ (Polynomial ℚ)) ∧
      LocallyOfFinitePresentation (Spec.algebraMap ℚ (Polynomial ℚ)) ∧
      ¬ IsZero (Spec.algebraMap ℚ (Polynomial ℚ)).differentials ∧
      ¬ Etale (Spec.algebraMap ℚ (Polynomial ℚ)) :=
  specAlgebraMap_polynomial_irredundancy ℚ

private lemma nontrivial_localizationAway_two_int :
    Nontrivial (Localization.Away (2 : ℤ)) := by
  have hu : IsUnit (algebraMap ℤ ℚ 2) := isUnit_iff_ne_zero.mpr (by norm_num)
  exact (IsLocalization.Away.lift (2 : ℤ) hu).domain_nontrivial

private lemma etale_specAlgebraMap_localizationAway_two_int :
    Etale (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) := by
  rw [Etale.iff_flat_and_formallyUnramified]
  refine ⟨?_, ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap ℤ (Localization.Away (2 : ℤ))).Flat
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat (Localization.Away (2 : ℤ)) (Submonoid.powers (2 : ℤ))
  · rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
    change (algebraMap ℤ (Localization.Away (2 : ℤ))).FormallyUnramified
    rw [RingHom.formallyUnramified_algebraMap]
    exact Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (2 : ℤ))
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    change (algebraMap ℤ (Localization.Away (2 : ℤ))).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    exact IsLocalization.Away.finitePresentation (2 : ℤ)

/-- The sheaf of relative differentials of `Spec ℤ[1/2] ⟶ Spec ℤ` is zero. -/
theorem isZero_differentials_specAlgebraMap_localizationAway_two_int :
    IsZero (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))).differentials :=
  have _ : Etale (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) :=
    etale_specAlgebraMap_localizationAway_two_int
  (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))).isZero_differentials_of_etale

private lemma not_isIso_specAlgebraMap_localizationAway_two_int :
    ¬ IsIso (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) := by
  intro hiso
  let f := Spec.algebraMap ℤ (Localization.Away (2 : ℤ))
  have hsurj : Function.Surjective f.base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso f))).surjective
  have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  obtain ⟨q, hq⟩ := hsurj ⟨Ideal.span {(2 : ℤ)}, hp2⟩
  have hmem : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (Localization.Away (2 : ℤ))) q.asIdeal := by
    have hq_eq : PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (2 : ℤ))) q =
        ⟨Ideal.span {(2 : ℤ)}, hp2⟩ := hq
    have hideal : Ideal.comap (algebraMap ℤ (Localization.Away (2 : ℤ))) q.asIdeal =
        Ideal.span {(2 : ℤ)} := congrArg PrimeSpectrum.asIdeal hq_eq
    rw [hideal]
    exact Ideal.mem_span_singleton_self (2 : ℤ)
  have hu : IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) 2) :=
    IsLocalization.Away.algebraMap_isUnit (2 : ℤ)
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hmem hu)

/-- Positive nontrivial étale witness: the principal open localization `Spec ℤ[1/2] ⟶ Spec ℤ` has
nonempty source with nontrivial global sections, is étale with zero sheaf of relative
differentials, and is not an isomorphism. -/
theorem specAlgebraMap_localizationAway_two_int_witness :
    Nonempty (Spec (.of (Localization.Away (2 : ℤ)))) ∧
      Nontrivial Γ(Spec (.of (Localization.Away (2 : ℤ))), ⊤) ∧
      Etale (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) ∧
      IsZero (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))).differentials ∧
      ¬ IsIso (Spec.algebraMap ℤ (Localization.Away (2 : ℤ))) := by
  have _ : Nontrivial (Localization.Away (2 : ℤ)) := nontrivial_localizationAway_two_int
  have htop : Nontrivial Γ(Spec (.of (Localization.Away (2 : ℤ))), ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away (2 : ℤ)))).commRingCatIsoToRingEquiv.toEquiv
      |>.nontrivial
  exact ⟨inferInstance, htop, etale_specAlgebraMap_localizationAway_two_int,
    isZero_differentials_specAlgebraMap_localizationAway_two_int,
    not_isIso_specAlgebraMap_localizationAway_two_int⟩

end IrredundancyWitnesses

end

end AlgebraicGeometry.Scheme.Hom
