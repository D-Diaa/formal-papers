module

public import PaperLib.AlgebraicGeometry.Morphisms.CofinitePlace
public import TauCeti.AlgebraicGeometry.Birational.RationalMap

import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Valuation-Ring Stalks and Properness Upgrade of Almost-Global Sections

Under standard Lean axioms, this module establishes valuation-ring stalks on Dedekind spectra and
upgrades generic, dense-open, and almost-global sections to unique global sections along
universally closed separated finite-type (in particular, proper) scheme morphisms over separated
integral bases whose local rings are valuation rings:

- **Valuation-ring stalks on Dedekind spectra**
  (`isDiscreteValuationRing_stalk_Spec_of_ne_bot`,
  `valuationRing_stalk_Spec_of_isDedekindDomain`): for any Dedekind domain $R$ (including fields)
  and any prime ideal $\mathfrak{p} \in \mathrm{Spec}\,R$, the stalk
  $\mathcal{O}_{\mathrm{Spec}\,R,\mathfrak{p}} \cong R_{\mathfrak{p}}$ is a discrete valuation ring
  when $\mathfrak{p} \ne (0)$ and the fraction field when $\mathfrak{p} = (0)$, hence a valuation
  ring at every point of $\mathrm{Spec}\,R$.
- **Valuative extension of generic, dense-open, and almost-global sections**
  (`sectionOfFunctionField`, `existsUnique_section_of_valuationRing_stalk`,
  `tfae_solvability_of_valuationRing_stalk`, `tfae_almostGlobal_of_valuationRing_stalk`): when $S$
  is a separated integral scheme whose stalks $\mathcal{O}_{S,s}$ are valuation rings and
  $f : X \to S$ is universally closed, locally of finite type, and separated (or proper), every
  generic point $\varphi : \mathrm{Spec}\,K(S) \to X$ over $S$ extends uniquely to a global section
  $\sigma : S \to X$ of $f$ (`TauCeti`'s `Scheme.homOfFunctionField`), collapsing global sections,
  Zariski-local splittings, dense-open sections, and generic points into a four-way equivalence, and
  including almost-global sections whenever nonempty opens of $S$ have finite complement.
- **Dedekind-domain properness upgrade and arithmetic witnesses**
  (`tfae_solvability_of_isProper_Spec_dedekindDomain`,
  `hasGlobalSection_iff_hasAlmostGlobalSection_of_isProper_Spec_dedekindDomain`,
  `hasGlobalSection_iff_hasPointOver_fractionRing_of_isProper_Spec_dedekindDomain`,
  `isProper_Spec_algebraMap_int_adjoinRoot_X_sub_one`,
  `isProper_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two`,
  `not_hasAlmostGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two`): for any Dedekind
  domain $R$ with fraction field $K = \mathrm{Frac}(R)$ and any proper morphism
  $f : X \to \mathrm{Spec}\,R$, global, Zariski-locally split, almost-global, dense-open, and
  $K$-rational solvability are equivalent, witnessed both positively and negatively by finite
  (hence proper) affine schemes over the nontrivial base $\mathrm{Spec}\,\mathbb{Z}$.

## Main definitions

- `PaperLib.AlgebraicGeometry.Morphisms.sectionOfFunctionField`: unique valuative extension of a
  generic point $\mathrm{Spec}\,K(S) \to X$ over $S$ to a global section $S \to X$.

## Main results

All public declarations live in `namespace PaperLib.AlgebraicGeometry.Morphisms`:

- `isDiscreteValuationRing_stalk_Spec_of_ne_bot`,
  `valuationRing_stalk_Spec_of_isDedekindDomain`: discrete-valuation-ring stalks at nonzero primes
  and valuation-ring stalks everywhere on $\mathrm{Spec}\,R$ for any Dedekind domain $R$.
- `sectionOfFunctionField_comp`, `fromSpecStalk_genericPoint_sectionOfFunctionField`,
  `eq_sectionOfFunctionField_iff`, `existsUnique_section_of_valuationRing_stalk`: unique valuative
  extension of a generic point $\mathrm{Spec}\,K(S) \to X$ over $S$ to a global section $S \to X$.
- `tfae_solvability_of_valuationRing_stalk`,
  `hasGlobalSection_iff_isLocallySplit_of_valuationRing_stalk`,
  `hasGlobalSection_iff_hasDenseOpenSection_of_valuationRing_stalk`,
  `hasGlobalSection_iff_hasPointOver_genericPoint_of_valuationRing_stalk`,
  `tfae_almostGlobal_of_valuationRing_stalk`,
  `hasGlobalSection_iff_hasAlmostGlobalSection_of_valuationRing_stalk`: four-way and five-way
  solvability equivalences under valuation-ring stalks (applying directly to any `[IsProper f]`
  via typeclass synthesis).
- `existsUnique_section_of_isProper_Spec_dedekindDomain`,
  `tfae_solvability_of_isProper_Spec_dedekindDomain`,
  `hasGlobalSection_iff_isLocallySplit_of_isProper_Spec_dedekindDomain`,
  `hasGlobalSection_iff_hasAlmostGlobalSection_of_isProper_Spec_dedekindDomain`,
  `hasGlobalSection_iff_hasDenseOpenSection_of_isProper_Spec_dedekindDomain`,
  `hasGlobalSection_iff_hasPointOver_fractionRing_of_isProper_Spec_dedekindDomain`: five-way
  solvability equivalence for proper morphisms over $\mathrm{Spec}\,R$.
- `isProper_Spec_algebraMap_int_self`, `isProper_Spec_algebraMap_int_adjoinRoot_X_sub_one`,
  `hasGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sub_one`,
  `isProper_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two`,
  `not_hasPointOver_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two_rat`,
  `not_hasAlmostGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two`,
  `not_hasGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two`: nontrivial positive and
  negative proper arithmetic witnesses over $\mathrm{Spec}\,\mathbb{Z}$.

## References

- [Q. Liu, *Algebraic Geometry and Arithmetic Curves*][liu_2002], Oxford University Press, 2002,
  doi:10.1093/oso/9780198502845.001.0001.
- [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Grundlehren der mathematischen
  Wissenschaften 322, Springer, 1999, doi:10.1007/978-3-662-03983-0.
- [R. Hartshorne, *Algebraic Geometry*][hartshorne_1977], Graduate Texts in Mathematics 52,
  Springer, 1977, doi:10.1007/978-1-4757-3849-0.
- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : II. Étude globale
  élémentaire de quelques classes de morphismes*][ega_ii_1961], Publications Mathématiques de
  l'IHÉS, 1961, doi:10.1007/bf02699291.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

/-! ### 1. Valuation-ring stalks on Dedekind spectra -/

section DedekindStalks

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- At every nonzero prime ideal $\mathfrak{p} \ne (0)$ of a Dedekind domain $R$, the stalk
$\mathcal{O}_{\mathrm{Spec}\,R, \mathfrak{p}}$ is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_Spec_of_ne_bot (x : Spec (.of R))
    (hx : (x : PrimeSpectrum R).asIdeal ≠ ⊥) :
    IsDiscreteValuationRing ((Spec (.of R)).presheaf.stalk x) := by
  let : Algebra R ((Spec (.of R)).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra R x
  have : (x : PrimeSpectrum R).asIdeal.IsPrime := (x : PrimeSpectrum R).isPrime
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk x)
      (x : PrimeSpectrum R).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hx _

/-- **Valuation-ring stalks of Dedekind spectra**: for every Dedekind domain $R$ (including a field)
and every point $x \in \mathrm{Spec}\,R$, the stalk $\mathcal{O}_{\mathrm{Spec}\,R, x}$ is a
valuation ring: the function field of $\mathrm{Spec}\,R$ when $x$ is the generic point $(0)$, and a
discrete valuation ring when $x \ne (0)$. -/
theorem valuationRing_stalk_Spec_of_isDedekindDomain (x : Spec (.of R)) :
    ValuationRing ((Spec (.of R)).presheaf.stalk x) := by
  by_cases hx : x = genericPoint (Spec (.of R))
  · subst hx
    exact inferInstanceAs (ValuationRing (Spec (.of R)).functionField)
  · have hx_bot : (x : PrimeSpectrum R).asIdeal ≠ ⊥ := by
      intro hbot
      apply hx
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hbot
    have : IsDiscreteValuationRing ((Spec (.of R)).presheaf.stalk x) :=
      isDiscreteValuationRing_stalk_Spec_of_ne_bot x hx_bot
    infer_instance

end DedekindStalks

/-! ### 2. Valuative extension of generic, dense-open, and almost-global sections -/

section ValuativeExtension

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegral S] [S.IsSeparated]

section UniversallyClosed

variable [UniversallyClosed f] [LocallyOfFiniteType f] [IsSeparated f]

/-- **Valuative global section extension**: if $S$ is a separated integral scheme whose local rings
are valuation rings and $f : X \to S$ is universally closed, locally of finite type, and separated,
any generic point $\varphi : \mathrm{Spec}\,K(S) \to X$ over $S$ extends to a global section
$S \to X$ of $f$. -/
noncomputable def sectionOfFunctionField (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (φ : Spec S.functionField ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S)) : S ⟶ X :=
  let oX : X.Over S := ⟨f⟩
  @Scheme.homOfFunctionField S X S inferInstance oX _ _ ‹UniversallyClosed f›
    ‹LocallyOfFiniteType f› ‹IsSeparated f› hval φ (hφ.trans (Category.comp_id _).symm)

/-- Definitional equality expressing `sectionOfFunctionField` via `Scheme.homOfFunctionField`. -/
lemma sectionOfFunctionField_def (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (φ : Spec S.functionField ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S)) :
    sectionOfFunctionField f hval φ hφ =
      (let oX : X.Over S := ⟨f⟩
       @Scheme.homOfFunctionField S X S inferInstance oX _ _ ‹UniversallyClosed f›
         ‹LocallyOfFiniteType f› ‹IsSeparated f› hval φ
         (hφ.trans (Category.comp_id _).symm)) := by
  rfl

/-- `sectionOfFunctionField` is a global section of $f : X \to S$. -/
@[reassoc (attr := simp)]
theorem sectionOfFunctionField_comp (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (φ : Spec S.functionField ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S)) :
    sectionOfFunctionField f hval φ hφ ≫ f = 𝟙 S := by
  let oX : X.Over S := ⟨f⟩
  exact (@Scheme.isOver_homOfFunctionField S X S inferInstance oX _ _ ‹UniversallyClosed f›
    ‹LocallyOfFiniteType f› ‹IsSeparated f› hval φ
    (hφ.trans (Category.comp_id _).symm)).comp_over

/-- Restricting `sectionOfFunctionField` along `S.fromSpecStalk (genericPoint S)` recovers
$\varphi$. -/
@[reassoc (attr := simp)]
theorem fromSpecStalk_genericPoint_sectionOfFunctionField
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (φ : Spec S.functionField ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S)) :
    S.fromSpecStalk (genericPoint S) ≫ sectionOfFunctionField f hval φ hφ = φ := by
  let oX : X.Over S := ⟨f⟩
  exact @Scheme.fromSpecStalk_homOfFunctionField S X S inferInstance oX _ _
    ‹UniversallyClosed f› ‹LocallyOfFiniteType f› ‹IsSeparated f› hval φ
    (hφ.trans (Category.comp_id _).symm)

/-- A global section $\sigma : S \to X$ of $f$ equals `sectionOfFunctionField f hval φ hφ` if and
only if its restriction to the generic point of $S$ equals $\varphi$. -/
theorem eq_sectionOfFunctionField_iff (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (φ : Spec S.functionField ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S))
    {σ : S ⟶ X} (hσ : σ ≫ f = 𝟙 S) :
    σ = sectionOfFunctionField f hval φ hφ ↔ S.fromSpecStalk (genericPoint S) ≫ σ = φ := by
  let oX : X.Over S := ⟨f⟩
  have hOver : @Scheme.Hom.IsOver S X σ S inferInstance oX := ⟨hσ⟩
  exact @Scheme.eq_homOfFunctionField_iff S X S inferInstance oX _ _
    ‹UniversallyClosed f› ‹LocallyOfFiniteType f› ‹IsSeparated f› hval φ
    (hφ.trans (Category.comp_id _).symm) σ hOver

/-- **Existence and uniqueness of valuatively extended sections**: over a separated integral scheme
$S$ whose stalks are valuation rings, any generic point $\varphi : \mathrm{Spec}\,K(S) \to X$ over
$S$ of a universally closed, locally finite-type, separated morphism $f : X \to S$ extends to a
unique global section $\sigma : S \to X$ satisfying $\sigma \gg f = \mathrm{id}_S$ and
$j_\eta \gg \sigma = \varphi$. -/
theorem existsUnique_section_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (φ : Spec S.functionField ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S)) :
    ∃! σ : S ⟶ X, σ ≫ f = 𝟙 S ∧ S.fromSpecStalk (genericPoint S) ≫ σ = φ :=
  ⟨sectionOfFunctionField f hval φ hφ,
    ⟨sectionOfFunctionField_comp f hval φ hφ,
      fromSpecStalk_genericPoint_sectionOfFunctionField f hval φ hφ⟩,
    fun _ ⟨hσf, hσφ⟩ ↦ (eq_sectionOfFunctionField_iff f hval φ hφ hσf).mpr hσφ⟩

/-- **Four-way solvability equivalence under valuation-ring stalks**: when $S$ is a separated
integral scheme with valuation-ring stalks and $f : X \to S$ is universally closed, locally of
finite type, and separated, the following are equivalent:
1. $f$ admits a global section (`HasGlobalSection f`);
2. $f$ is Zariski-locally split (`IsLocallySplit f`);
3. $f$ admits a dense-open section (`HasDenseOpenSection f`);
4. $f$ admits a generic point over $S$ (`HasPointOver f (S.fromSpecStalk (genericPoint S))`). -/
theorem tfae_solvability_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s)) :
    List.TFAE
      [HasGlobalSection f,
       IsLocallySplit f,
       HasDenseOpenSection f,
       HasPointOver f (S.fromSpecStalk (genericPoint S))] := by
  tfae_have 1 → 2 := fun h ↦ h.isLocallySplit
  tfae_have 2 → 3
  | hloc => by
    rw [isLocallySplit_iff] at hloc
    obtain ⟨U, hηU, hUs⟩ := hloc (genericPoint S)
    exact (hasDenseOpenSection_iff_exists_nonempty f).mpr ⟨U, ⟨⟨genericPoint S, hηU⟩⟩, hUs⟩
  tfae_have 3 → 4
  | hdense => by
    obtain ⟨U, hUne, hUs⟩ := (hasDenseOpenSection_iff_exists_nonempty f).mp hdense
    rw [hasSectionOn_iff] at hUs
    obtain ⟨s, hs⟩ := hUs
    have hηU : genericPoint S ∈ U :=
      ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr (by simpa using hUne)
    exact hasPointOver_fromSpecStalk_of_open_section hs hηU
  tfae_have 4 → 1
  | hgen => by
    rw [hasPointOver_iff] at hgen
    obtain ⟨φ, hφ⟩ := hgen
    exact (hasGlobalSection_iff f).mpr
      ⟨sectionOfFunctionField f hval φ hφ, sectionOfFunctionField_comp f hval φ hφ⟩
  tfae_finish

/-- Over a separated integral scheme $S$ with valuation-ring stalks, a universally closed, locally
finite-type, separated morphism $f : X \to S$ admits a global section if and only if it is
Zariski-locally split. -/
theorem hasGlobalSection_iff_isLocallySplit_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s)) :
    HasGlobalSection f ↔ IsLocallySplit f :=
  (tfae_solvability_of_valuationRing_stalk f hval).out 1 2

/-- Over a separated integral scheme $S$ with valuation-ring stalks, a universally closed, locally
finite-type, separated morphism $f : X \to S$ admits a global section if and only if it admits a
dense-open section. -/
theorem hasGlobalSection_iff_hasDenseOpenSection_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s)) :
    HasGlobalSection f ↔ HasDenseOpenSection f :=
  (tfae_solvability_of_valuationRing_stalk f hval).out 1 3

/-- Over a separated integral scheme $S$ with valuation-ring stalks, a universally closed, locally
finite-type, separated morphism $f : X \to S$ admits a global section if and only if it admits a
generic point $\mathrm{Spec}\,K(S) \to X$ over $S$. -/
theorem hasGlobalSection_iff_hasPointOver_genericPoint_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s)) :
    HasGlobalSection f ↔ HasPointOver f (S.fromSpecStalk (genericPoint S)) :=
  (tfae_solvability_of_valuationRing_stalk f hval).out 1 4

/-- **Five-way solvability equivalence on cofinite-open bases**: if moreover every nonempty open
subscheme of $S$ has finite complement, then global solvability, Zariski-local splitting,
almost-global solvability, dense-open solvability, and generic solvability of $f : X \to S$ are all
equivalent. -/
theorem tfae_almostGlobal_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (hfin : ∀ U : S.Opens, Nonempty U → (U : Set S)ᶜ.Finite) :
    List.TFAE
      [HasGlobalSection f,
       IsLocallySplit f,
       HasAlmostGlobalSection f,
       HasDenseOpenSection f,
       HasPointOver f (S.fromSpecStalk (genericPoint S))] := by
  have h4 := tfae_solvability_of_valuationRing_stalk f hval
  tfae_have 1 → 2 := h4.out 1 2 |>.mp
  tfae_have 2 → 4 := h4.out 2 3 |>.mp
  tfae_have 4 → 3
  | hdense => by
    rw [hasDenseOpenSection_iff] at hdense
    obtain ⟨U, hUd, hUs⟩ := hdense
    exact (hasAlmostGlobalSection_iff f).mpr
      ⟨U, hUd, hfin U (nonempty_subtype.mpr hUd.nonempty), hUs⟩
  tfae_have 3 → 5 := fun halm ↦ (h4.out 3 4).mp halm.hasDenseOpenSection
  tfae_have 5 → 1 := h4.out 4 1 |>.mp
  tfae_finish

/-- When $S$ is a separated integral scheme with valuation-ring stalks whose nonempty opens have
finite complement, a universally closed, locally finite-type, separated morphism $f : X \to S$
admits a global section if and only if it admits an almost-global section. -/
theorem hasGlobalSection_iff_hasAlmostGlobalSection_of_valuationRing_stalk
    (hval : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (hfin : ∀ U : S.Opens, Nonempty U → (U : Set S)ᶜ.Finite) :
    HasGlobalSection f ↔ HasAlmostGlobalSection f :=
  (tfae_almostGlobal_of_valuationRing_stalk f hval hfin).out 1 3

end UniversallyClosed

end ValuativeExtension

/-! ### 3. Properness upgrade over Dedekind spectra and arithmetic witnesses -/

section DedekindProper

private lemma exists_iso_spec_fractionRing_fromSpecStalk
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ iso : Spec (.of K) ≅ Spec (Spec (.of R)).functionField,
      iso.hom ≫ (Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R))) =
        Spec.algebraMap R K := by
  let Rc : CommRingCat.{u} := .of R
  let S : Scheme.{u} := Spec Rc
  have : Nonempty (⊤ : S.Opens) := ⟨⟨genericPoint S, trivial⟩⟩
  let : IsFractionRing Γ(S, ⊤) S.functionField :=
    functionField_isFractionRing_of_isAffineOpen S ⊤ (isAffineOpen_top S)
  let eR : R ≃+* Γ(S, ⊤) := (Scheme.ΓSpecIso Rc).symm.commRingCatIsoToRingEquiv
  let α : Rc ⟶ S.functionField := (Scheme.ΓSpecIso Rc).inv ≫ S.germToFunctionField ⊤
  let : Algebra R S.functionField := α.hom.toAlgebra
  have : IsFractionRing R S.functionField := by
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun z ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have hr' : eR r ∈ nonZeroDivisors Γ(S, ⊤) := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        exact (map_ne_zero_iff eR eR.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr)
      exact IsLocalization.map_units S.functionField ⟨eR r, hr'⟩
    · obtain ⟨⟨g, s, hs⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Γ(S, ⊤)) z
      have hs' : eR.symm s ∈ nonZeroDivisors R := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        exact (map_ne_zero_iff eR.symm eR.symm.injective).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp hs)
      refine ⟨⟨eR.symm g, eR.symm s, hs'⟩, ?_⟩
      change z * (S.germToFunctionField ⊤) ((Scheme.ΓSpecIso Rc).inv (eR.symm s)) =
        (S.germToFunctionField ⊤) ((Scheme.ΓSpecIso Rc).inv (eR.symm g))
      have hs_eq : (Scheme.ΓSpecIso Rc).inv (eR.symm s) = s := eR.apply_symm_apply s
      have hg_eq : (Scheme.ΓSpecIso Rc).inv (eR.symm g) = g := eR.apply_symm_apply g
      rw [hs_eq, hg_eq]
      exact hz
    · have hab' : algebraMap Γ(S, ⊤) S.functionField (eR a) =
          algebraMap Γ(S, ⊤) S.functionField (eR b) := hab
      obtain ⟨⟨c, hc⟩, hc'⟩ :=
        (IsLocalization.eq_iff_exists (nonZeroDivisors Γ(S, ⊤)) S.functionField).mp hab'
      have hc0 : eR.symm c ∈ nonZeroDivisors R := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        exact (map_ne_zero_iff eR.symm eR.symm.injective).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp hc)
      refine ⟨⟨eR.symm c, hc0⟩, eR.injective ?_⟩
      rw [map_mul, map_mul, eR.apply_symm_apply]
      exact hc'
  let e : S.functionField ≃ₐ[R] K := IsLocalization.algEquiv (nonZeroDivisors R) S.functionField K
  let h1 : S.functionField ⟶ .of K := CommRingCat.ofHom e.toRingHom
  let h2 : .of K ⟶ S.functionField := CommRingCat.ofHom e.symm.toRingHom
  refine ⟨{ hom := Spec.map h1
            inv := Spec.map h2
            hom_inv_id := by
              rw [← Spec.map_comp]
              have hc : h2 ≫ h1 = 𝟙 (CommRingCat.of K) := by
                ext x
                exact e.apply_symm_apply x
              rw [hc, Spec.map_id]
            inv_hom_id := by
              rw [← Spec.map_comp]
              have hc : h1 ≫ h2 = 𝟙 S.functionField := by
                ext x
                exact e.symm_apply_apply x
              rw [hc, Spec.map_id] }, ?_⟩
  change Spec.map h1 ≫ S.fromSpecStalk (genericPoint S) = Spec.algebraMap R K
  rw [Spec.fromSpecStalk_eq, ← Spec.map_comp]
  congr 1
  ext r
  exact e.commutes r

private lemma hasPointOver_fractionRing_iff_genericPoint
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    HasPointOver f (Spec.algebraMap R K) ↔
      HasPointOver f ((Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R)))) := by
  obtain ⟨iso, hiso⟩ := exists_iso_spec_fractionRing_fromSpecStalk (R := R) (K := K)
  constructor
  · intro hf
    have h := hf.comp_left iso.inv
    rwa [← hiso, Iso.inv_hom_id_assoc] at h
  · intro hf
    rw [← hiso]
    exact hf.comp_left iso.hom

variable {R K : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]

/-- For any Dedekind domain $R$ (including a field) with fraction field $K = \mathrm{Frac}(R)$ and
any proper morphism $f : X \to \mathrm{Spec}\,R$, every $K$-point
$\psi : \mathrm{Spec}\,K \to X$ over $\mathrm{Spec}\,R$ extends to a unique global section
$\sigma : \mathrm{Spec}\,R \to X$ satisfying $\sigma \gg f = \mathrm{id}_{\mathrm{Spec}\,R}$ and
$\mathrm{Spec}(\mathrm{algebraMap}\,R\,K) \gg \sigma = \psi$. -/
theorem existsUnique_section_of_isProper_Spec_dedekindDomain
    (ψ : Spec (.of K) ⟶ X) (hψ : ψ ≫ f = Spec.algebraMap R K) :
    ∃! σ : Spec (.of R) ⟶ X,
      σ ≫ f = 𝟙 (Spec (.of R)) ∧ Spec.algebraMap R K ≫ σ = ψ := by
  obtain ⟨iso, hiso⟩ := exists_iso_spec_fractionRing_fromSpecStalk (R := R) (K := K)
  have hφ : (iso.inv ≫ ψ) ≫ f = (Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R))) := by
    rw [Category.assoc, hψ, ← hiso, Iso.inv_hom_id_assoc]
  obtain ⟨σ, ⟨hσf, hσφ⟩, huniq⟩ := existsUnique_section_of_valuationRing_stalk f
    valuationRing_stalk_Spec_of_isDedekindDomain (iso.inv ≫ ψ) hφ
  refine ⟨σ, ⟨hσf, ?_⟩, fun σ' ⟨hσ'f, hσ'ψ⟩ ↦ huniq σ' ⟨hσ'f, ?_⟩⟩
  · rw [← hiso, Category.assoc, hσφ, Iso.hom_inv_id_assoc]
  · rw [Iso.eq_inv_comp, ← Category.assoc, hiso, hσ'ψ]

/-- **Equivalence of global, almost-global, and generic solvability over Dedekind domains**: for any
Dedekind domain $R$ (including a field) with fraction field $K = \mathrm{Frac}(R)$ and any proper
morphism $f : X \to \mathrm{Spec}\,R$, the five conditions `HasGlobalSection f`,
`IsLocallySplit f`, `HasAlmostGlobalSection f`, `HasDenseOpenSection f`, and
`HasPointOver f (Spec.algebraMap R K)` are equivalent. -/
theorem tfae_solvability_of_isProper_Spec_dedekindDomain :
    List.TFAE
      [HasGlobalSection f,
       IsLocallySplit f,
       HasAlmostGlobalSection f,
       HasDenseOpenSection f,
       HasPointOver f (Spec.algebraMap R K)] := by
  have h5 := tfae_almostGlobal_of_valuationRing_stalk f
    valuationRing_stalk_Spec_of_isDedekindDomain
    fun _ hU ↦ compl_finite_of_nonempty_opens_Spec_dedekindDomain hU
  have hK := hasPointOver_fractionRing_iff_genericPoint (K := K) f
  tfae_have 1 → 2 := h5.out 1 2 |>.mp
  tfae_have 2 → 3 := h5.out 2 3 |>.mp
  tfae_have 3 → 4 := h5.out 3 4 |>.mp
  tfae_have 4 → 5 := fun h ↦ hK.mpr ((h5.out 4 5).mp h)
  tfae_have 5 → 1 := fun h ↦ (h5.out 5 1).mp (hK.mp h)
  tfae_finish

/-- Over a Dedekind domain $R$, a proper morphism $f : X \to \mathrm{Spec}\,R$ admits a global
section if and only if it is Zariski-locally split. -/
theorem hasGlobalSection_iff_isLocallySplit_of_isProper_Spec_dedekindDomain :
    HasGlobalSection f ↔ IsLocallySplit f :=
  (tfae_solvability_of_isProper_Spec_dedekindDomain (K := FractionRing R) f).out 1 2

/-- Over a Dedekind domain $R$, a proper morphism $f : X \to \mathrm{Spec}\,R$ admits a global
section if and only if it admits an almost-global section. -/
theorem hasGlobalSection_iff_hasAlmostGlobalSection_of_isProper_Spec_dedekindDomain :
    HasGlobalSection f ↔ HasAlmostGlobalSection f :=
  (tfae_solvability_of_isProper_Spec_dedekindDomain (K := FractionRing R) f).out 1 3

/-- Over a Dedekind domain $R$, a proper morphism $f : X \to \mathrm{Spec}\,R$ admits a global
section if and only if it admits a dense-open section. -/
theorem hasGlobalSection_iff_hasDenseOpenSection_of_isProper_Spec_dedekindDomain :
    HasGlobalSection f ↔ HasDenseOpenSection f :=
  (tfae_solvability_of_isProper_Spec_dedekindDomain (K := FractionRing R) f).out 1 4

/-- Over a Dedekind domain $R$ with fraction field $K = \mathrm{Frac}(R)$, a proper morphism
$f : X \to \mathrm{Spec}\,R$ admits a global section if and only if it admits a $K$-point
$\mathrm{Spec}\,K \to X$ over $\mathrm{Spec}\,R$. -/
theorem hasGlobalSection_iff_hasPointOver_fractionRing_of_isProper_Spec_dedekindDomain :
    HasGlobalSection f ↔ HasPointOver f (Spec.algebraMap R K) :=
  (tfae_solvability_of_isProper_Spec_dedekindDomain (K := K) f).out 1 5

end DedekindProper

section ArithmeticWitnesses

private lemma isProper_Spec_algebraMap_adjoinRoot_of_monic {R : Type u} [CommRing R] {P : R[X]}
    (hP : P.Monic) :
    IsProper (Spec.algebraMap R (AdjoinRoot P)) := by
  have : Module.Finite R (AdjoinRoot P) := hP.finite_adjoinRoot
  exact (IsProper.SpecMap_iff
    (CommRingCat.ofHom (algebraMap R (AdjoinRoot P)))).mpr
      (RingHom.finite_algebraMap.mpr inferInstance)

/-- Positive properness witness on the nontrivial Dedekind base $\mathrm{Spec}\,\mathbb{Z}$:
the identity structure morphism $\mathrm{Spec}\,\mathbb{Z} \to \mathrm{Spec}\,\mathbb{Z}$ is
proper. -/
theorem isProper_Spec_algebraMap_int_self :
    IsProper (Spec.algebraMap ℤ ℤ) := by
  have hid : Spec.algebraMap ℤ ℤ = 𝟙 (Spec (.of ℤ)) := Spec.map_id (.of ℤ)
  rw [hid]
  infer_instance

/-- Positive finite (hence proper) witness over the nontrivial base $\mathrm{Spec}\,\mathbb{Z}$:
the monic linear quotient $\mathrm{Spec}(\mathbb{Z}[X]/(X - 1)) \to \mathrm{Spec}\,\mathbb{Z}$ is
proper. -/
theorem isProper_Spec_algebraMap_int_adjoinRoot_X_sub_one :
    IsProper (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X - 1 : ℤ[X]))) :=
  isProper_Spec_algebraMap_adjoinRoot_of_monic (by simpa using Polynomial.monic_X_sub_C (1 : ℤ))

/-- Positive solvability witness over the nontrivial base $\mathrm{Spec}\,\mathbb{Z}$: the proper
morphism $\mathrm{Spec}(\mathbb{Z}[X]/(X - 1)) \to \mathrm{Spec}\,\mathbb{Z}$ admits a global
section. -/
theorem hasGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sub_one :
    HasGlobalSection (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X - 1 : ℤ[X]))) := by
  rw [hasGlobalSection_iff, ← hasPointOver_id_iff, hasPointOver_id_Spec_algebraMap_adjoinRoot_iff]
  exact ⟨1, by simp⟩

/-- Negative finite (hence proper) witness over the nontrivial base $\mathrm{Spec}\,\mathbb{Z}$:
the quadratic integral scheme $\mathrm{Spec}(\mathbb{Z}[X]/(X^2 - 2)) \to
\mathrm{Spec}\,\mathbb{Z}$ is proper. -/
theorem isProper_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two :
    IsProper (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 - 2 : ℤ[X]))) :=
  isProper_Spec_algebraMap_adjoinRoot_of_monic
    (by simpa using Polynomial.monic_X_pow_sub_C (2 : ℤ) two_ne_zero)

/-- Negative generic-point witness over $\mathrm{Spec}\,\mathbb{Z}$: the proper morphism
$\mathrm{Spec}(\mathbb{Z}[X]/(X^2 - 2)) \to \mathrm{Spec}\,\mathbb{Z}$ admits no $\mathbb{Q}$-point
over $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_hasPointOver_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two_rat :
    ¬ HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 - 2 : ℤ[X])))
      (Spec.algebraMap ℤ ℚ) := by
  rw [hasPointOver_Spec_algebraMap_adjoinRoot_iff]
  rintro ⟨q, hq⟩
  have hmonic : (Polynomial.X ^ 2 - 2 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (2 : ℤ) two_ne_zero
  obtain ⟨n, rfl⟩ := isInteger_of_is_root_of_monic hmonic hq
  have hn : (n : ℚ) ^ 2 - 2 = 0 := by
    simpa [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] using hq
  have hn' : n ^ 2 = 2 := by exact_mod_cast sub_eq_zero.mp hn
  have hle : n ≤ 1 := by nlinarith
  have hge : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- Negative almost-global witness over $\mathrm{Spec}\,\mathbb{Z}$: the proper morphism
$\mathrm{Spec}(\mathbb{Z}[X]/(X^2 - 2)) \to \mathrm{Spec}\,\mathbb{Z}$ admits no almost-global
section. -/
theorem not_hasAlmostGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two :
    ¬ HasAlmostGlobalSection (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 - 2 : ℤ[X]))) := by
  have : IsProper (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 - 2 : ℤ[X]))) :=
    isProper_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two
  rw [← hasGlobalSection_iff_hasAlmostGlobalSection_of_isProper_Spec_dedekindDomain,
    hasGlobalSection_iff_hasPointOver_fractionRing_of_isProper_Spec_dedekindDomain (K := ℚ)]
  exact not_hasPointOver_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two_rat

/-- Negative global-section witness over $\mathrm{Spec}\,\mathbb{Z}$: the proper morphism
$\mathrm{Spec}(\mathbb{Z}[X]/(X^2 - 2)) \to \mathrm{Spec}\,\mathbb{Z}$ admits no global section. -/
theorem not_hasGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two :
    ¬ HasGlobalSection (Spec.algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 - 2 : ℤ[X]))) :=
  fun h ↦ not_hasAlmostGlobalSection_Spec_algebraMap_int_adjoinRoot_X_sq_sub_two
    h.hasAlmostGlobalSection

end ArithmeticWitnesses

end PaperLib.AlgebraicGeometry.Morphisms
