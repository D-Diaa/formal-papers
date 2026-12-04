module

public import PaperLib.AlgebraicGeometry.Morphisms.CofinitePlace
public import PaperLib.RingTheory.Invariant.GoingDown
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.SpreadingOut

import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Spreading Out Stalk and Generic Points and the Cuspidal Non-Extension Counterexample

Under standard Lean axioms, this module develops spreading out of stalk, generic, and
fraction-field points to open, dense-open, and almost-global sections on locally-of-finite-type
morphisms, together with the cuspidal cubic counterexample over a non-normal one-dimensional base:

- **Stalk and generic-point spreading out** (`exists_isSectionOn_of_fromSpecStalk`,
  `hasPointOver_fromSpecStalk_iff_exists_hasSectionOn`,
  `hasEverywherePointOver_fromSpecStalk_iff_isLocallySplit`,
  `hasPointOver_genericPoint_iff_hasDenseOpenSection`): Zariski stalks $\mathcal{O}_{S,s}$ are
  filtered colimits of sections over open neighborhoods of $s$, so when $f : X \to S$ is locally
  of finite type and $S$ has locally injective germ maps at $s$, any stalk point
  $\mathrm{Spec}\,\mathcal{O}_{S,s} \to X$ over $S$ spreads out to an open section around $s$.
- **Integral, cofinite-closed, and Dedekind spreading out**
  (`hasPointOver_Spec_algebraMap_fractionRing_iff_genericPoint`,
  `hasPointOver_fractionRing_iff_hasAlmostGlobalSection`,
  `hasAlmostGlobalSection_iff_exists_basicOpen_Spec_dedekindDomain`,
  `hasCofinitePointOver_fromSpecStalk_of_hasPointOver_fractionRing`): over Dedekind spectra
  $\mathrm{Spec}\,R$, $K$-rational solvability coincides with almost-global solvability and
  principal basic-open sections on $D(d)$ ($d \ne 0$), yielding cofinite stalk and residue-field
  solvability.
- **Cuspidal curve non-extension counterexample** (`cuspidalSqGen`, `cuspidalCubeGen`,
  `cuspidalOriginPrime`, `cuspidalAwayAlgHom`, `isProper_Spec_algebraMap_cuspidalSubalgebra`,
  `hasAlmostGlobalSection_Spec_algebraMap_cuspidalSubalgebra`,
  `not_hasGlobalSection_Spec_algebraMap_cuspidalSubalgebra`): the normalization
  $\mathrm{Spec}\,\mathbb{Q}[X] \to \mathrm{Spec}\,\mathbb{Q}[X^2, X^3]$ is finite (hence
  proper) over a one-dimensional non-normal integral base and splits over the dense open $D(X^2)$
  with singleton complement $\{\mathfrak{m}_0\}$, yet admits no global section.

## Main definitions

All public declarations live in `namespace PaperLib.AlgebraicGeometry.Morphisms`:

- `cuspidalSqGen`, `cuspidalCubeGen`: the degree-$2$ and degree-$3$ generators $X^2, X^3$ of
  `Polynomial.cuspidalSubalgebra`.
- `cuspidalOriginPrime`: the singular origin maximal prime
  $\mathfrak{m}_0 = \{p \in \mathbb{Q}[X^2, X^3] \mid p(0) = 0\}$.
- `cuspidalAwayAlgHom`: the explicit retraction
  $\mathbb{Q}[X] \to \mathbb{Q}[X^2, X^3][1/X^2]$ sending $X \mapsto X^3 / X^2$.

## Main results

- `HasSectionOn.hasPointOver_fromSpecStalk`, `HasSectionOn.hasPointOver_fromSpecResidueField`,
  `IsLocallySplit.hasEverywherePointOver_fromSpecStalk`,
  `IsLocallySplit.hasEverywherePointOver_fromSpecResidueField`,
  `HasDenseOpenSection.hasPointOver_genericPoint`,
  `HasAlmostGlobalSection.hasCofinitePointOver_fromSpecStalk`,
  `HasAlmostGlobalSection.hasCofinitePointOver_fromSpecResidueField`,
  `hasAlmostGlobalSection_iff_hasDenseOpenSection_of_compl_finite`:
  open, dense-open, locally split, and almost-global bridges to stalk and residue-field points.
- `exists_isSectionOn_of_fromSpecStalk`, `hasPointOver_fromSpecStalk_iff_exists_hasSectionOn`,
  `hasEverywherePointOver_fromSpecStalk_iff_isLocallySplit`:
  stalk spreading out and global stalk-to-Zariski-local equivalence.
- `exists_isSectionOn_dense_of_fromSpecStalk_genericPoint`,
  `hasPointOver_genericPoint_iff_hasDenseOpenSection`,
  `hasPointOver_genericPoint_iff_hasAlmostGlobalSection_of_compl_finite`:
  generic-point spreading out on integral schemes.
- `hasDenseOpenSection_iff_exists_basicOpen_Spec_domain`,
  `hasPointOver_Spec_algebraMap_fractionRing_iff_genericPoint`,
  `hasPointOver_fractionRing_iff_hasDenseOpenSection`,
  `hasPointOver_fractionRing_iff_exists_basicOpen`,
  `hasAlmostGlobalSection_iff_hasDenseOpenSection_Spec_dedekindDomain`,
  `hasAlmostGlobalSection_iff_exists_basicOpen_Spec_dedekindDomain`,
  `hasPointOver_fractionRing_iff_hasAlmostGlobalSection`,
  `hasCofinitePointOver_fromSpecStalk_of_hasPointOver_fractionRing`,
  `hasCofinitePointOver_fromSpecResidueField_of_hasPointOver_fractionRing`:
  domain and Dedekind-spectrum fraction-field spreading out and cofinite local solvability.
- `instModuleFiniteCuspidalSubalgebra`, `zeroLocus_cuspidalSqGen`,
  `isEmpty_algHom_cuspidalSubalgebra`, `isFinite_Spec_algebraMap_cuspidalSubalgebra`,
  `isProper_Spec_algebraMap_cuspidalSubalgebra`,
  `hasSectionOn_basicOpen_Spec_algebraMap_cuspidalSubalgebra`,
  `hasAlmostGlobalSection_Spec_algebraMap_cuspidalSubalgebra`,
  `not_hasGlobalSection_Spec_algebraMap_cuspidalSubalgebra`:
  finiteness, properness, almost-global solvability over $D(X^2)$, and global non-solvability of
  the cuspidal normalization morphism.

## References

- [Q. Liu, *Algebraic Geometry and Arithmetic Curves*][liu_2002], Oxford University Press, 2002,
  doi:10.1093/oso/9780198502845.001.0001.
- [S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*][bosch_lutkebohmert_raynaud_1990],
  Springer, 1990, doi:10.1007/978-3-642-51438-8.
- [R. Hartshorne, *Algebraic Geometry*][hartshorne_1977], Graduate Texts in Mathematics 52,
  Springer, 1977, doi:10.1007/978-1-4757-3849-0.
- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Troisième partie*][ega_iv_3_1966], Publications
  Mathématiques de l'IHÉS 28 (1966), 5–255, doi:10.1007/bf02684343.
- [B. Poonen, *Rational Points on Varieties*][poonen_2017], Graduate Studies in Mathematics 186,
  American Mathematical Society, 2017, doi:10.1090/gsm/186.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped Polynomial

namespace PaperLib.AlgebraicGeometry.Morphisms

/-! ### 1. Spreading out stalk, generic, and fraction-field points -/

universe u

section OpenSectionPointBridges

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- An open section of `f : X ⟶ S` on `U : S.Opens` induces a stalk point
`Spec 𝒪_{S,s} ⟶ X` over `S` at every `s ∈ U`. -/
theorem HasSectionOn.hasPointOver_fromSpecStalk {U : S.Opens} {s : S} (hs : s ∈ U)
    (hf : HasSectionOn f U) :
    HasPointOver f (S.fromSpecStalk s) := by
  rw [hasSectionOn_iff] at hf
  rcases hf with ⟨σ, hσ⟩
  exact hasPointOver_fromSpecStalk_of_open_section hσ hs

/-- An open section of `f : X ⟶ S` on `U : S.Opens` induces a residue-field point
`Spec κ(s) ⟶ X` over `S` at every `s ∈ U`. -/
theorem HasSectionOn.hasPointOver_fromSpecResidueField {U : S.Opens} {s : S} (hs : s ∈ U)
    (hf : HasSectionOn f U) :
    HasPointOver f (S.fromSpecResidueField s) :=
  (hf.hasPointOver_fromSpecStalk hs).fromSpecResidueField_of_fromSpecStalk

/-- Every Zariski-locally split morphism `f : X ⟶ S` admits stalk points over `S` at all points of
`S`. -/
theorem IsLocallySplit.hasEverywherePointOver_fromSpecStalk (hf : IsLocallySplit f) :
    HasEverywherePointOver f S.fromSpecStalk := by
  rw [isLocallySplit_iff] at hf
  rw [hasEverywherePointOver_iff]
  intro s
  obtain ⟨U, hsU, hUs⟩ := hf s
  exact hUs.hasPointOver_fromSpecStalk hsU

/-- Every Zariski-locally split morphism `f : X ⟶ S` admits residue-field points over `S` at all
points of `S`. -/
theorem IsLocallySplit.hasEverywherePointOver_fromSpecResidueField (hf : IsLocallySplit f) :
    HasEverywherePointOver f S.fromSpecResidueField := by
  rw [hasEverywherePointOver_iff]
  intro s
  have hstalk := hf.hasEverywherePointOver_fromSpecStalk
  rw [hasEverywherePointOver_iff] at hstalk
  exact (hstalk s).fromSpecResidueField_of_fromSpecStalk

/-- Over an irreducible base scheme `S`, a dense-open section of `f : X ⟶ S` restricts to a point
over the generic stalk `Spec 𝒪_{S,η}`. -/
theorem HasDenseOpenSection.hasPointOver_genericPoint [IrreducibleSpace S]
    (hf : HasDenseOpenSection f) :
    HasPointOver f (S.fromSpecStalk (genericPoint S)) := by
  rw [hasDenseOpenSection_iff_exists_nonempty] at hf
  rcases hf with ⟨U, hUne, hUs⟩
  have hη : genericPoint S ∈ U :=
    ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr (by simpa using hUne)
  exact hUs.hasPointOver_fromSpecStalk hη

/-- An almost-global section of `f : X ⟶ S` induces stalk points over `S` at cofinitely many points
of `S`. -/
theorem HasAlmostGlobalSection.hasCofinitePointOver_fromSpecStalk
    (hf : HasAlmostGlobalSection f) :
    HasCofinitePointOver f S.fromSpecStalk := by
  rw [hasAlmostGlobalSection_iff] at hf
  rcases hf with ⟨U, -, hUfin, hUs⟩
  rw [hasSectionOn_iff] at hUs
  rcases hUs with ⟨σ, hσ⟩
  exact hasCofinitePointOver_fromSpecStalk_of_open_section hUfin hσ

/-- An almost-global section of `f : X ⟶ S` induces residue-field points over `S` at cofinitely
many points of `S`. -/
theorem HasAlmostGlobalSection.hasCofinitePointOver_fromSpecResidueField
    (hf : HasAlmostGlobalSection f) :
    HasCofinitePointOver f S.fromSpecResidueField := by
  rw [hasAlmostGlobalSection_iff] at hf
  rcases hf with ⟨U, -, hUfin, hUs⟩
  rw [hasSectionOn_iff] at hUs
  rcases hUs with ⟨σ, hσ⟩
  exact hasCofinitePointOver_fromSpecResidueField_of_open_section hUfin hσ

/-- On any base scheme `S` in which every nonempty open subset has finite complement, almost-global
solvability and dense-open solvability of `f : X ⟶ S` are equivalent. -/
theorem hasAlmostGlobalSection_iff_hasDenseOpenSection_of_compl_finite
    (hfin : ∀ U : S.Opens, Nonempty U → (U : Set S)ᶜ.Finite) :
    HasAlmostGlobalSection f ↔ HasDenseOpenSection f := by
  refine ⟨HasAlmostGlobalSection.hasDenseOpenSection, fun hf ↦ ?_⟩
  rw [hasDenseOpenSection_iff] at hf
  rcases hf with ⟨U, hUd, hUs⟩
  rw [hasAlmostGlobalSection_iff]
  refine ⟨U, hUd, ?_, hUs⟩
  by_cases hUne : Nonempty U
  · exact hfin U hUne
  · have : IsEmpty S := ⟨fun s ↦ by
      have : Nonempty S := ⟨s⟩
      obtain ⟨x, hx⟩ := hUd.nonempty
      exact hUne ⟨⟨x, hx⟩⟩⟩
    exact Set.toFinite _

end OpenSectionPointBridges

section StalkSpreadingOut

variable {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f]

/-- **Stalk-to-open spreading out**: if `f : X ⟶ S` is locally of finite type and `S` is
germ-injective at `s ∈ S`, then any stalk point `φ : Spec 𝒪_{S,s} ⟶ X` over `S` extends to an open
section `σ : U.toScheme ⟶ X` of `f` on some open neighborhood `U ∋ s` satisfying
`U.fromSpecStalkOfMem s hsU ≫ σ = φ`. -/
theorem exists_isSectionOn_of_fromSpecStalk {s : S} [S.IsGermInjectiveAt s]
    (φ : Spec (S.presheaf.stalk s) ⟶ X) (hφ : φ ≫ f = S.fromSpecStalk s) :
    ∃ (U : S.Opens) (hsU : s ∈ U) (σ : U.toScheme ⟶ X),
      IsSectionOn f U σ ∧ U.fromSpecStalkOfMem s hsU ≫ σ = φ := by
  obtain ⟨U, hsU, σ, hφ_eq, hσ_sec⟩ :=
    spread_out_of_isGermInjective' (𝟙 S) f φ (by rw [Category.comp_id]; exact hφ)
  exact ⟨U, hsU, σ, (isSectionOn_iff f U σ).mpr (by simpa using hσ_sec), hφ_eq.symm⟩

/-- For a locally-of-finite-type morphism `f : X ⟶ S` and a point `s : S` at which `S` is
germ-injective, `f` admits a stalk point `Spec 𝒪_{S,s} ⟶ X` over `S` if and only if `f` admits a
section over some open neighborhood `U : S.Opens` of `s`. -/
theorem hasPointOver_fromSpecStalk_iff_exists_hasSectionOn {s : S} [S.IsGermInjectiveAt s] :
    HasPointOver f (S.fromSpecStalk s) ↔ ∃ U : S.Opens, s ∈ U ∧ HasSectionOn f U := by
  constructor
  · rw [hasPointOver_iff]
    rintro ⟨φ, hφ⟩
    obtain ⟨U, hsU, σ, hσ, -⟩ := exists_isSectionOn_of_fromSpecStalk φ hφ
    exact ⟨U, hsU, (hasSectionOn_iff f U).mpr ⟨σ, hσ.comp_eq⟩⟩
  · rintro ⟨U, hsU, hUs⟩
    exact hUs.hasPointOver_fromSpecStalk hsU

/-- **Global stalk-to-Zariski-local equivalence**: over a germ-injective base scheme `S`, a
locally-of-finite-type morphism `f : X ⟶ S` admits stalk points everywhere on `S` if and only if
`f` is Zariski-locally split. -/
theorem hasEverywherePointOver_fromSpecStalk_iff_isLocallySplit [S.IsGermInjective] :
    HasEverywherePointOver f S.fromSpecStalk ↔ IsLocallySplit f := by
  rw [hasEverywherePointOver_iff, isLocallySplit_iff]
  exact forall_congr' fun _ ↦ hasPointOver_fromSpecStalk_iff_exists_hasSectionOn

end StalkSpreadingOut

section GenericSpreadingOut

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsIntegral S] [LocallyOfFiniteType f]

/-- Over an integral base scheme `S`, any generic point `φ : Spec 𝒪_{S,η} ⟶ X` of a
locally-of-finite-type morphism `f : X ⟶ S` spreads out to a section `σ` on a dense open
subscheme `U ⊆ S` containing `genericPoint S` with `U.fromSpecStalkOfMem (genericPoint S) hη ≫ σ =
φ`. -/
theorem exists_isSectionOn_dense_of_fromSpecStalk_genericPoint
    (φ : Spec (S.presheaf.stalk (genericPoint S)) ⟶ X)
    (hφ : φ ≫ f = S.fromSpecStalk (genericPoint S)) :
    ∃ (U : S.Opens) (hη : genericPoint S ∈ U) (σ : U.toScheme ⟶ X),
      Dense (U : Set S) ∧ IsSectionOn f U σ ∧
        U.fromSpecStalkOfMem (genericPoint S) hη ≫ σ = φ := by
  obtain ⟨U, hη, σ, hσ, hφ_eq⟩ := exists_isSectionOn_of_fromSpecStalk φ hφ
  exact ⟨U, hη, σ, U.isOpen.dense ⟨genericPoint S, hη⟩, hσ, hφ_eq⟩

/-- **Generic-to-dense-open spreading out**: over an integral scheme `S`, a locally-of-finite-type
morphism `f : X ⟶ S` admits a generic point `Spec 𝒪_{S,η} ⟶ X` over `S` if and only if `f` admits a
dense-open section. -/
theorem hasPointOver_genericPoint_iff_hasDenseOpenSection :
    HasPointOver f (S.fromSpecStalk (genericPoint S)) ↔ HasDenseOpenSection f := by
  rw [hasPointOver_fromSpecStalk_iff_exists_hasSectionOn, hasDenseOpenSection_iff_exists_nonempty]
  refine exists_congr fun U ↦ and_congr_left fun _ ↦ ?_
  exact ((genericPoint_spec S).mem_open_set_iff U.isOpen).trans (by simp [Set.Nonempty])

/-- Over an integral scheme `S` whose nonempty open subsets all have finite complement, a
locally-of-finite-type morphism `f : X ⟶ S` admits a generic point `Spec 𝒪_{S,η} ⟶ X` over `S` if
and only if `f` admits an almost-global section. -/
theorem hasPointOver_genericPoint_iff_hasAlmostGlobalSection_of_compl_finite
    (hfin : ∀ U : S.Opens, Nonempty U → (U : Set S)ᶜ.Finite) :
    HasPointOver f (S.fromSpecStalk (genericPoint S)) ↔ HasAlmostGlobalSection f :=
  hasPointOver_genericPoint_iff_hasDenseOpenSection.trans
    (hasAlmostGlobalSection_iff_hasDenseOpenSection_of_compl_finite hfin).symm

end GenericSpreadingOut

section DomainAndDedekindSpreadingOut

/-- Over the spectrum of any integral domain `R`, a morphism `f : X ⟶ Spec R` admits a dense-open
section if and only if it admits a section over `PrimeSpectrum.basicOpen d` for some nonzero
`d : R`. -/
theorem hasDenseOpenSection_iff_exists_basicOpen_Spec_domain
    {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} :
    HasDenseOpenSection f ↔ ∃ d : R, d ≠ 0 ∧ HasSectionOn f (PrimeSpectrum.basicOpen d) := by
  have : IsDomain (CommRingCat.of R) := ‹IsDomain R›
  have : IsIntegral (Spec (.of R)) := (affine_isIntegral_iff (.of R)).mpr inferInstance
  rw [hasDenseOpenSection_iff_exists_nonempty]
  constructor
  · rintro ⟨U, ⟨⟨x, hxU⟩⟩, hUs⟩
    let V : TopologicalSpace.Opens (PrimeSpectrum R) := U
    have hxV : (x : PrimeSpectrum R) ∈ V := hxU
    obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hxV
    have hd : d ≠ 0 := by
      rintro rfl
      rw [PrimeSpectrum.basicOpen_zero] at hxd
      exact hxd
    exact ⟨d, hd, hUs.mono hdU⟩
  · rintro ⟨d, hd, hds⟩
    have hbot : (⊥ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen d := by
      change d ∉ (⊥ : Ideal R)
      simpa using hd
    exact ⟨PrimeSpectrum.basicOpen d, ⟨⟨(⊥ : PrimeSpectrum R), hbot⟩⟩, hds⟩

/-- For any integral domain `R` with fraction field `K`, a morphism `f : X ⟶ Spec R` admits a
`K`-point `Spec K ⟶ X` over `Spec R` if and only if it admits a point over the generic stalk
`Spec 𝒪_{Spec R, η} ⟶ Spec R`. -/
theorem hasPointOver_Spec_algebraMap_fractionRing_iff_genericPoint
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} :
    HasPointOver f (Spec.algebraMap R K) ↔
      HasPointOver f ((Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R)))) := by
  have : IsDomain (CommRingCat.of R) := ‹IsDomain R›
  have : IsIntegral (Spec (.of R)) := (affine_isIntegral_iff (.of R)).mpr inferInstance
  have : Nonempty (⊤ : (Spec (.of R)).Opens) := ⟨⟨genericPoint (Spec (.of R)), trivial⟩⟩
  let α : CommRingCat.of R ⟶ (Spec (.of R)).functionField :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).germToFunctionField ⊤
  let _ : Algebra R (Spec (.of R)).functionField := α.hom.toAlgebra
  have hα_inj : Function.Injective α.hom :=
    ((Spec (.of R)).germToFunctionField_injective ⊤).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1
  have hfrac_top : IsFractionRing Γ(Spec (.of R), ⊤) (Spec (.of R)).functionField :=
    functionField_isFractionRing_of_isAffineOpen (Spec (.of R)) ⊤ (isAffineOpen_top _)
  have hloc : IsFractionRing R (Spec (.of R)).functionField := by
    refine ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by simpa using hα_inj hxy⟩⟩
    · rw [isUnit_iff_ne_zero]
      intro h0
      exact nonZeroDivisors.ne_zero y.2 (hα_inj (h0.trans (map_zero α.hom).symm))
    · obtain ⟨p, hbc⟩ := @IsLocalization.surj _ _ (nonZeroDivisors Γ(Spec (.of R), ⊤))
        (Spec (.of R)).functionField _ _ hfrac_top z
      let r₁ : R := (Scheme.ΓSpecIso (.of R)).hom p.1
      let r₂ : R := (Scheme.ΓSpecIso (.of R)).hom p.2
      have hr₂ : r₂ ∈ nonZeroDivisors R := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro hr0
        apply nonZeroDivisors.ne_zero p.2.2
        have hb : (Scheme.ΓSpecIso (.of R)).inv r₂ = p.2.1 := by simp [r₂]
        rw [← hb, hr0, map_zero]
      refine ⟨(r₁, ⟨r₂, hr₂⟩), ?_⟩
      change z * α r₂ = α r₁
      have hb1 : (Scheme.ΓSpecIso (.of R)).inv r₁ = p.1 := by simp [r₁]
      have hb2 : (Scheme.ΓSpecIso (.of R)).inv r₂ = p.2.1 := by simp [r₂]
      simpa [α, hb1, hb2, RingHom.algebraMap_toAlgebra] using hbc
  let e : K ≃ₐ[R] (Spec (.of R)).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors R) K (Spec (.of R)).functionField
  have he1 : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.algebraMap R K =
      (Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R))) := by
    rw [Spec.fromSpecStalk_eq, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext r
    exact e.commutes r
  have he2 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      (Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R))) =
      Spec.algebraMap R K := by
    rw [Spec.fromSpecStalk_eq, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext r
    exact e.symm.commutes r
  exact ⟨fun hf ↦ he1 ▸ hf.comp_left _, fun hf ↦ he2 ▸ hf.comp_left _⟩

/-- Over an integral domain `R` with fraction field `K`, a locally-of-finite-type morphism
`f : X ⟶ Spec R` admits a `K`-point over `Spec R` if and only if it admits a dense-open section. -/
theorem hasPointOver_fractionRing_iff_hasDenseOpenSection
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [LocallyOfFiniteType f] :
    HasPointOver f (Spec.algebraMap R K) ↔ HasDenseOpenSection f := by
  have : IsDomain (CommRingCat.of R) := ‹IsDomain R›
  have : IsIntegral (Spec (.of R)) := (affine_isIntegral_iff (.of R)).mpr inferInstance
  exact hasPointOver_Spec_algebraMap_fractionRing_iff_genericPoint.trans
    hasPointOver_genericPoint_iff_hasDenseOpenSection

/-- Over an integral domain `R` with fraction field `K` (in particular, any Dedekind domain), a
locally-of-finite-type morphism `f : X ⟶ Spec R` admits a `K`-point over `Spec R` if and only if it
admits a section over `PrimeSpectrum.basicOpen d` for some `d ≠ 0` in `R`. -/
theorem hasPointOver_fractionRing_iff_exists_basicOpen
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [LocallyOfFiniteType f] :
    HasPointOver f (Spec.algebraMap R K) ↔
      ∃ d : R, d ≠ 0 ∧ HasSectionOn f (PrimeSpectrum.basicOpen d) :=
  (hasPointOver_fractionRing_iff_hasDenseOpenSection (K := K)).trans
    hasDenseOpenSection_iff_exists_basicOpen_Spec_domain

/-- Over the spectrum of a Dedekind domain `R` (including fields), almost-global solvability and
dense-open solvability of any morphism `f : X ⟶ Spec R` coincide. -/
theorem hasAlmostGlobalSection_iff_hasDenseOpenSection_Spec_dedekindDomain
    {R : Type u} [CommRing R] [IsDedekindDomain R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} :
    HasAlmostGlobalSection f ↔ HasDenseOpenSection f :=
  hasAlmostGlobalSection_iff_hasDenseOpenSection_of_compl_finite fun _ hU ↦
    compl_finite_of_nonempty_opens_Spec_dedekindDomain hU

/-- Over the spectrum of a Dedekind domain `R` (including fields), a morphism `f : X ⟶ Spec R`
admits an almost-global section if and only if it admits a section over `PrimeSpectrum.basicOpen d`
for some nonzero `d : R`. -/
theorem hasAlmostGlobalSection_iff_exists_basicOpen_Spec_dedekindDomain
    {R : Type u} [CommRing R] [IsDedekindDomain R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} :
    HasAlmostGlobalSection f ↔ ∃ d : R, d ≠ 0 ∧ HasSectionOn f (PrimeSpectrum.basicOpen d) :=
  hasAlmostGlobalSection_iff_hasDenseOpenSection_Spec_dedekindDomain.trans
    hasDenseOpenSection_iff_exists_basicOpen_Spec_domain

/-- **Spreading out over Dedekind spectra**: for a Dedekind domain `R` (including fields) with
fraction field `K`, a locally-of-finite-type morphism `f : X ⟶ Spec R` admits a `K`-point
`Spec K ⟶ X` over `Spec R` if and only if `f` admits an almost-global section. -/
theorem hasPointOver_fractionRing_iff_hasAlmostGlobalSection
    {R K : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [LocallyOfFiniteType f] :
    HasPointOver f (Spec.algebraMap R K) ↔ HasAlmostGlobalSection f :=
  (hasPointOver_fractionRing_iff_hasDenseOpenSection (K := K)).trans
    hasAlmostGlobalSection_iff_hasDenseOpenSection_Spec_dedekindDomain.symm

/-- Over a Dedekind domain `R` with fraction field `K`, any `K`-point of a locally-of-finite-type
morphism `f : X ⟶ Spec R` spreads out to stalk points at cofinitely many primes of `Spec R`. -/
theorem hasCofinitePointOver_fromSpecStalk_of_hasPointOver_fractionRing
    {R K : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [LocallyOfFiniteType f]
    (hf : HasPointOver f (Spec.algebraMap R K)) :
    HasCofinitePointOver f (Spec (.of R)).fromSpecStalk :=
  (hasPointOver_fractionRing_iff_hasAlmostGlobalSection.mp hf).hasCofinitePointOver_fromSpecStalk

/-- Over a Dedekind domain `R` with fraction field `K`, any `K`-point of a locally-of-finite-type
morphism `f : X ⟶ Spec R` spreads out to residue-field points at cofinitely many primes of
`Spec R`. -/
theorem hasCofinitePointOver_fromSpecResidueField_of_hasPointOver_fractionRing
    {R K : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [LocallyOfFiniteType f]
    (hf : HasPointOver f (Spec.algebraMap R K)) :
    HasCofinitePointOver f (Spec (.of R)).fromSpecResidueField :=
  (hasPointOver_fractionRing_iff_hasAlmostGlobalSection.mp
    hf).hasCofinitePointOver_fromSpecResidueField

end DomainAndDedekindSpreadingOut

/-! ### 2. Cuspidal curve counterexample over a non-normal base -/

section CuspidalCurve

open Polynomial

/-- `ℚ[X]` is finitely generated as a module over `cuspidalSubalgebra`, spanned by `{1, X}`. -/
instance instModuleFiniteCuspidalSubalgebra : Module.Finite cuspidalSubalgebra ℚ[X] := by
  refine ⟨⟨{1, X}, eq_top_iff.mpr fun p _ ↦ ?_⟩⟩
  let q : ℚ[X] := p - C (p.coeff 1) * X
  have hq : q ∈ cuspidalSubalgebra := by simp [q]
  have hc : C (p.coeff 1) ∈ cuspidalSubalgebra := by simp
  have hdecomp : (⟨q, hq⟩ : cuspidalSubalgebra) • (1 : ℚ[X]) +
      (⟨C (p.coeff 1), hc⟩ : cuspidalSubalgebra) • (X : ℚ[X]) = p := by
    change q * 1 + C (p.coeff 1) * X = p
    simp [q]
  rw [← hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The degree-$2$ generator $X^2 \in \mathbb{Q}[X^2, X^3]$ of `cuspidalSubalgebra`. -/
noncomputable def cuspidalSqGen : cuspidalSubalgebra :=
  ⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩

/-- Definitional equality for `cuspidalSqGen`. -/
lemma cuspidalSqGen_def :
    cuspidalSqGen = ⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩ := by
  rfl

/-- Coercion of `cuspidalSqGen` to `ℚ[X]` is `X ^ 2`. -/
@[simp, grind =]
lemma coe_cuspidalSqGen : (cuspidalSqGen : ℚ[X]) = X ^ 2 := by
  rfl

/-- The generator `cuspidalSqGen` is nonzero in `cuspidalSubalgebra`. -/
theorem cuspidalSqGen_ne_zero : cuspidalSqGen ≠ 0 := by
  intro h0
  exact pow_ne_zero 2 (X_ne_zero (R := ℚ)) (congrArg Subtype.val h0)

/-- The degree-$3$ generator $X^3 \in \mathbb{Q}[X^2, X^3]$ of `cuspidalSubalgebra`. -/
noncomputable def cuspidalCubeGen : cuspidalSubalgebra :=
  ⟨X ^ 3, X_pow_mem_cuspidalSubalgebra (by decide)⟩

/-- Definitional equality for `cuspidalCubeGen`. -/
lemma cuspidalCubeGen_def :
    cuspidalCubeGen = ⟨X ^ 3, X_pow_mem_cuspidalSubalgebra (by decide)⟩ := by
  rfl

/-- Coercion of `cuspidalCubeGen` to `ℚ[X]` is `X ^ 3`. -/
@[simp, grind =]
lemma coe_cuspidalCubeGen : (cuspidalCubeGen : ℚ[X]) = X ^ 3 := by
  rfl

private lemma isMaximal_ker_eval_zero_cuspidalSubalgebra :
    (RingHom.ker ((evalRingHom (0 : ℚ)).comp cuspidalSubalgebra.val.toRingHom)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective
    ((evalRingHom (0 : ℚ)).comp cuspidalSubalgebra.val.toRingHom)
    fun q ↦ ⟨⟨C q, by simp⟩, by simp⟩

/-- The singular origin maximal prime ideal $\mathfrak{m}_0 = \{p \in R \mid p(0) = 0\}$ of
`Spec cuspidalSubalgebra`. -/
noncomputable def cuspidalOriginPrime : PrimeSpectrum cuspidalSubalgebra where
  asIdeal := RingHom.ker ((evalRingHom (0 : ℚ)).comp cuspidalSubalgebra.val.toRingHom)
  isPrime := isMaximal_ker_eval_zero_cuspidalSubalgebra.isPrime

/-- Definitional equality for the underlying ideal of `cuspidalOriginPrime`. -/
lemma cuspidalOriginPrime_def :
    cuspidalOriginPrime.asIdeal =
      RingHom.ker ((evalRingHom (0 : ℚ)).comp cuspidalSubalgebra.val.toRingHom) := by
  rfl

/-- Membership in `cuspidalOriginPrime.asIdeal` is vanishing at `0 : ℚ`. -/
@[simp, grind =]
lemma mem_asIdeal_cuspidalOriginPrime_iff {p : cuspidalSubalgebra} :
    p ∈ cuspidalOriginPrime.asIdeal ↔ p.1.eval 0 = 0 := by
  rfl

/-- The singular origin ideal `cuspidalOriginPrime.asIdeal` is maximal in `cuspidalSubalgebra`. -/
theorem isMaximal_asIdeal_cuspidalOriginPrime : cuspidalOriginPrime.asIdeal.IsMaximal :=
  isMaximal_ker_eval_zero_cuspidalSubalgebra

/-- In `Spec cuspidalSubalgebra`, the Zariski vanishing locus $V(X^2)$ consists solely of the
singular origin prime $\mathfrak{m}_0$. -/
theorem zeroLocus_cuspidalSqGen :
    PrimeSpectrum.zeroLocus ({cuspidalSqGen} : Set cuspidalSubalgebra) =
      {cuspidalOriginPrime} := by
  refine Set.Subset.antisymm (fun 𝔭 h𝔭 ↦ ?_) ?_
  · rw [Set.mem_singleton_iff]
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h𝔭
    have hcube_sq : cuspidalCubeGen ^ 2 = cuspidalSqGen ^ 3 :=
      Subtype.ext (by simp; ring)
    have hcube : cuspidalCubeGen ∈ 𝔭.asIdeal := by
      apply 𝔭.isPrime.mem_of_pow_mem 2
      rw [hcube_sq]
      exact Ideal.pow_mem_of_mem _ h𝔭 3 (by decide)
    have hle : cuspidalOriginPrime.asIdeal ≤ 𝔭.asIdeal := by
      intro f hf
      have hf0 : f.1.coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero]
        exact hf
      have hf1 : f.1.coeff 1 = 0 := mem_cuspidalSubalgebra_iff.mp f.2
      let h : ℚ[X] := f.1.divX.divX
      have hg1 : f.1 = X * f.1.divX := by
        have := X_mul_divX_add f.1
        simpa [hf0] using this.symm
      have hg2 : f.1.divX = X * h := by
        have hdiv0 : f.1.divX.coeff 0 = 0 := by rw [coeff_divX, zero_add, hf1]
        have := X_mul_divX_add f.1.divX
        simpa [hdiv0, h] using this.symm
      let q : ℚ[X] := h - C (h.coeff 1) * X
      have hq : q ∈ cuspidalSubalgebra := by simp [q]
      have hfeq : f = cuspidalSqGen * ⟨q, hq⟩ + ⟨C (h.coeff 1), by simp⟩ * cuspidalCubeGen := by
        apply Subtype.ext
        change f.1 = X ^ 2 * q + C (h.coeff 1) * X ^ 3
        rw [hg1, hg2]
        simp only [q]
        ring
      rw [hfeq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h𝔭) (Ideal.mul_mem_left _ _ hcube)
    exact PrimeSpectrum.ext
      (isMaximal_asIdeal_cuspidalOriginPrime.eq_of_le 𝔭.isPrime.ne_top hle).symm
  · rw [Set.singleton_subset_iff, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    simp

private noncomputable def cuspidalRatio : Localization.Away cuspidalSqGen :=
  algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen *
    IsLocalization.Away.invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen

private lemma cuspidalRatio_pow_eq :
    ∀ {n : ℕ} (hn : n ≠ 1),
      cuspidalRatio ^ n =
        algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)
          ⟨X ^ n, X_pow_mem_cuspidalSubalgebra hn⟩ := by
  intro n hn
  match n with
  | 0 => exact (map_one (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen))).symm
  | 1 => exact False.elim (hn rfl)
  | 2 =>
    have hinv : algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen *
        IsLocalization.Away.invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen = 1 := by
      simp
    have hrel : (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)
        cuspidalCubeGen) ^ 2 =
        (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen) ^ 3 := by
      rw [← map_pow, ← map_pow]
      congr 1
      exact Subtype.ext (by simp; ring)
    calc cuspidalRatio ^ 2
        = (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen) ^ 2 *
            (IsLocalization.Away.invSelf
              (S := Localization.Away cuspidalSqGen) cuspidalSqGen) ^ 2 := mul_pow _ _ 2
      _ = (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen) ^ 3 *
            (IsLocalization.Away.invSelf
              (S := Localization.Away cuspidalSqGen) cuspidalSqGen) ^ 2 := by rw [hrel]
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen *
            (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen *
              IsLocalization.Away.invSelf
                (S := Localization.Away cuspidalSqGen) cuspidalSqGen) ^ 2 := by ring
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen := by
        rw [hinv, one_pow, mul_one]
  | 3 =>
    have hinv : algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen *
        IsLocalization.Away.invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen = 1 := by
      simp
    have h2 := cuspidalRatio_pow_eq (n := 2) (by decide)
    calc cuspidalRatio ^ 3 = cuspidalRatio ^ 2 * cuspidalRatio := by ring
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen *
          (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen *
            IsLocalization.Away.invSelf
              (S := Localization.Away cuspidalSqGen) cuspidalSqGen) := by rw [h2]; rfl
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen *
          (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalSqGen *
            IsLocalization.Away.invSelf
              (S := Localization.Away cuspidalSqGen) cuspidalSqGen) := by ring
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen := by
        rw [hinv, mul_one]
  | m + 4 =>
    have hm := cuspidalRatio_pow_eq (n := m + 2) (by omega)
    have h2 := cuspidalRatio_pow_eq (n := 2) (by decide)
    calc cuspidalRatio ^ (m + 4) = cuspidalRatio ^ (m + 2) * cuspidalRatio ^ 2 := by ring
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)
            ⟨X ^ (m + 2), X_pow_mem_cuspidalSubalgebra (by omega)⟩ *
          algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)
            ⟨X ^ 2, X_pow_mem_cuspidalSubalgebra (by decide)⟩ := by rw [hm, h2]
      _ = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)
            ⟨X ^ (m + 4), X_pow_mem_cuspidalSubalgebra (by omega)⟩ := by
        rw [← map_mul]
        congr 1
        exact Subtype.ext (by simp; ring)

/-- The explicit `cuspidalSubalgebra`-algebra homomorphism
$\mathbb{Q}[X] \to R[1/X^2]$ sending $X \mapsto X^3 / X^2$. -/
noncomputable def cuspidalAwayAlgHom :
    ℚ[X] →ₐ[cuspidalSubalgebra] Localization.Away cuspidalSqGen where
  toRingHom :=
    eval₂RingHom
      ((algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)).comp
        (algebraMap ℚ cuspidalSubalgebra))
      (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen *
        IsLocalization.Away.invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen)
  commutes' r := by
    let ψ : ℚ[X] →+* Localization.Away cuspidalSqGen :=
      eval₂RingHom
        ((algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)).comp
          (algebraMap ℚ cuspidalSubalgebra))
        cuspidalRatio
    have hr_coeff : r.1.coeff 1 = 0 := mem_cuspidalSubalgebra_iff.mp r.2
    have hdecomp : r = ∑ i ∈ r.1.support.attach,
        (⟨C (r.1.coeff i.1) * X ^ i.1, by
          have hi1 : i.1 ≠ 1 := fun h1 ↦ (mem_support_iff.mp i.2) (h1 ▸ hr_coeff)
          exact cuspidalSubalgebra.mul_mem (cuspidalSubalgebra.algebraMap_mem _)
            (X_pow_mem_cuspidalSubalgebra hi1)⟩ : cuspidalSubalgebra) := by
      apply Subtype.ext
      change r.1 = cuspidalSubalgebra.val (∑ i ∈ r.1.support.attach, _)
      conv_lhs => rw [r.1.as_sum_support_C_mul_X_pow]
      rw [map_sum, ← Finset.sum_attach]
      rfl
    have hr1 : r.1 = ∑ i ∈ r.1.support.attach, C (r.1.coeff i.1) * X ^ i.1 := by
      conv_lhs => rw [r.1.as_sum_support_C_mul_X_pow]
      rw [← Finset.sum_attach]
    change ψ r.1 = algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) r
    conv_lhs => rw [hr1]
    conv_rhs => rw [hdecomp]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.1 ≠ 1 := fun h1 ↦ (mem_support_iff.mp i.2) (h1 ▸ hr_coeff)
    have hX : ψ X = cuspidalRatio := by simp [ψ]
    have hC : ψ (C (r.1.coeff i.1)) =
        algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)
          ⟨C (r.1.coeff i.1), by simp⟩ := by
      simp [ψ]
      rfl
    rw [map_mul, map_pow, hX, cuspidalRatio_pow_eq hi1, hC, ← map_mul]
    rfl

/-- Definitional equality for the underlying ring homomorphism of `cuspidalAwayAlgHom`. -/
lemma cuspidalAwayAlgHom_def :
    (cuspidalAwayAlgHom : ℚ[X] →+* Localization.Away cuspidalSqGen) =
      eval₂RingHom
        ((algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen)).comp
          (algebraMap ℚ cuspidalSubalgebra))
        (algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen *
          IsLocalization.Away.invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen) := by
  rfl

/-- `cuspidalAwayAlgHom` sends `X` to $X^3 \cdot (X^2)^{-1}$ in `Localization.Away cuspidalSqGen`.
-/
@[simp, grind =]
lemma cuspidalAwayAlgHom_X :
    cuspidalAwayAlgHom X =
      algebraMap cuspidalSubalgebra (Localization.Away cuspidalSqGen) cuspidalCubeGen *
        IsLocalization.Away.invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen := by
  simp [cuspidalAwayAlgHom]

/-- There exists no `cuspidalSubalgebra`-algebra retraction `ℚ[X] →ₐ[cuspidalSubalgebra]
cuspidalSubalgebra`, since any such homomorphism maps `X` to a square root `±X` of `X ^ 2` inside
`cuspidalSubalgebra`. -/
theorem isEmpty_algHom_cuspidalSubalgebra :
    IsEmpty (ℚ[X] →ₐ[cuspidalSubalgebra] cuspidalSubalgebra) := by
  refine ⟨fun φ ↦ ?_⟩
  have hsq_sub : φ X ^ 2 = cuspidalSqGen := by
    rw [← map_pow]
    exact φ.commutes cuspidalSqGen
  have hsq : ((φ X : cuspidalSubalgebra) : ℚ[X]) ^ 2 = X ^ 2 := by
    simpa using congrArg Subtype.val hsq_sub
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hmem := (φ X).2
    rw [hpos] at hmem
    exact X_notMem_cuspidalSubalgebra hmem
  · have hmem : ((φ X : cuspidalSubalgebra) : ℚ[X]).coeff 1 = 0 :=
      mem_cuspidalSubalgebra_iff.mp (φ X).2
    rw [hneg, coeff_neg, coeff_X_one] at hmem
    norm_num at hmem

/-- The affine cuspidal curve `Spec cuspidalSubalgebra` is nontrivial, containing the distinct
generic point `(0)` and singular origin `cuspidalOriginPrime`. -/
instance instNontrivialSpecCuspidalSubalgebra :
    Nontrivial (Spec (.of cuspidalSubalgebra)) := by
  refine ⟨(⊥ : PrimeSpectrum cuspidalSubalgebra), cuspidalOriginPrime, fun h ↦ ?_⟩
  have hmem : cuspidalSqGen ∈ (⊥ : PrimeSpectrum cuspidalSubalgebra).asIdeal := by
    rw [congrArg PrimeSpectrum.asIdeal h, mem_asIdeal_cuspidalOriginPrime_iff]
    simp
  exact cuspidalSqGen_ne_zero (Ideal.mem_bot.mp hmem)

/-- The normalization morphism `Spec ℚ[X] ⟶ Spec cuspidalSubalgebra` of the plane cuspidal cubic is
a finite morphism of schemes. -/
theorem isFinite_Spec_algebraMap_cuspidalSubalgebra :
    IsFinite (Spec.algebraMap cuspidalSubalgebra ℚ[X]) := by
  rw [Spec.algebraMap, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  infer_instance

/-- The normalization morphism `Spec ℚ[X] ⟶ Spec cuspidalSubalgebra` of the plane cuspidal cubic is
proper. -/
theorem isProper_Spec_algebraMap_cuspidalSubalgebra :
    IsProper (Spec.algebraMap cuspidalSubalgebra ℚ[X]) := by
  have := isFinite_Spec_algebraMap_cuspidalSubalgebra
  infer_instance

/-- The cuspidal normalization morphism `Spec ℚ[X] ⟶ Spec cuspidalSubalgebra` admits an open
section over the punctured curve `PrimeSpectrum.basicOpen cuspidalSqGen`. -/
theorem hasSectionOn_basicOpen_Spec_algebraMap_cuspidalSubalgebra :
    HasSectionOn (Spec.algebraMap cuspidalSubalgebra ℚ[X])
      (PrimeSpectrum.basicOpen cuspidalSqGen) :=
  (hasSectionOn_basicOpen_Spec_algebraMap_iff cuspidalSqGen).mpr ⟨cuspidalAwayAlgHom⟩

/-- The finite (hence proper) cuspidal normalization morphism `Spec ℚ[X] ⟶ Spec cuspidalSubalgebra`
admits an almost-global section (over the dense open $D(X^2)$ with singleton complement
$\{\mathfrak{m}_0\}$). -/
theorem hasAlmostGlobalSection_Spec_algebraMap_cuspidalSubalgebra :
    HasAlmostGlobalSection (Spec.algebraMap cuspidalSubalgebra ℚ[X]) := by
  have : IsDomain (CommRingCat.of cuspidalSubalgebra) :=
    inferInstanceAs (IsDomain cuspidalSubalgebra)
  have : IsIntegral (Spec (.of cuspidalSubalgebra)) :=
    (affine_isIntegral_iff (.of cuspidalSubalgebra)).mpr inferInstance
  let U : (Spec (.of cuspidalSubalgebra)).Opens :=
    PrimeSpectrum.basicOpen cuspidalSqGen
  have hbot : (⊥ : PrimeSpectrum cuspidalSubalgebra) ∈ U := by
    change cuspidalSqGen ∉ (⊥ : Ideal cuspidalSubalgebra)
    simpa using cuspidalSqGen_ne_zero
  have hd : Dense (U : Set (Spec (.of cuspidalSubalgebra))) :=
    U.isOpen.dense ⟨(⊥ : PrimeSpectrum cuspidalSubalgebra), hbot⟩
  have hfin : (U : Set (Spec (.of cuspidalSubalgebra)))ᶜ.Finite := by
    change (PrimeSpectrum.basicOpen cuspidalSqGen :
      Set (PrimeSpectrum cuspidalSubalgebra))ᶜ.Finite
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl, zeroLocus_cuspidalSqGen]
    exact Set.finite_singleton cuspidalOriginPrime
  rw [hasAlmostGlobalSection_iff]
  exact ⟨U, hd, hfin, hasSectionOn_basicOpen_Spec_algebraMap_cuspidalSubalgebra⟩

/-- Despite being finite (hence proper) and admitting an almost-global section, the cuspidal
normalization morphism `Spec ℚ[X] ⟶ Spec cuspidalSubalgebra` over the non-normal base
`Spec cuspidalSubalgebra` admits no global section. -/
theorem not_hasGlobalSection_Spec_algebraMap_cuspidalSubalgebra :
    ¬ HasGlobalSection (Spec.algebraMap cuspidalSubalgebra ℚ[X]) := by
  rw [hasGlobalSection_Spec_algebraMap_iff]
  rintro ⟨φ⟩
  exact isEmpty_algHom_cuspidalSubalgebra.false φ

end CuspidalCurve

end PaperLib.AlgebraicGeometry.Morphisms
