module

public import Mathlib.AlgebraicGeometry.Birational.Birational

import PaperLib.AlgebraicGeometry.OpenImmersion.OpenSubscheme
import PaperLib.AlgebraicGeometry.OpenImmersion.PrincipalOpen
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Complementary Closed Immersions, Clopen Decompositions, and the Punctured Affine Line

This module characterizes clopen immersions on schemes and affine spectra, establishes the
complementary partition and empty fiber product of principal open and principal closed immersions,
proves the categorical coproduct decomposition of $\mathrm{Spec}(R)$ along an idempotent element,
and constructs the punctured affine line $\mathbb{G}_{m, K}$ and boundary immersion witnesses over
any field $K$.

## Main declarations

- `AlgebraicGeometry.IsOpenImmersion.isClosedImmersion_iff_isClosed_range`,
  `AlgebraicGeometry.IsOpenImmersion.isClosedImmersion_iff_isIso_of_connectedSpace`: clopen
  criteria for open immersions in general and into connected targets.
- `AlgebraicGeometry.instIsClosedImmersionSpecAlgebraMapQuotient`,
  `AlgebraicGeometry.range_specAlgebraMap_quotient`,
  `AlgebraicGeometry.isOpenImmersion_specAlgebraMap_quotient_iff`,
  `AlgebraicGeometry.not_isOpenImmersion_specAlgebraMap_quotient_span_singleton`,
  `AlgebraicGeometry.isClosedImmersion_specAlgebraMap_iff_of_isLocalizationAway`: closed immersion
  instance, zero-locus range, and idempotent clopen characterizations on $\mathrm{Spec}(R)$.
- `PrimeSpectrum.isCompl_basicOpen_zeroLocus_span_singleton`,
  `AlgebraicGeometry.isCompl_range_specAlgebraMap_quotient`,
  `AlgebraicGeometry.isEmpty_pullback_specAlgebraMap_quotient`: complementary ranges and empty
  scheme-theoretic fiber product of $\mathrm{Spec}(S)$ and $\mathrm{Spec}(R / (f))$.
- `AlgebraicGeometry.isClosedImmersion_specAlgebraMap_of_isIdempotentElem`,
  `AlgebraicGeometry.isOpenImmersion_specAlgebraMap_quotient_of_isIdempotentElem`,
  `AlgebraicGeometry.nonempty_isColimit_binaryCofan_specAlgebraMap_of_isIdempotentElem`,
  `AlgebraicGeometry.coprodSpecIsoOfIsIdempotentElem`,
  `AlgebraicGeometry.coprodSpecIsoOfIsIdempotentElem_def`,
  `AlgebraicGeometry.inl_coprodSpecIsoOfIsIdempotentElem_hom`,
  `AlgebraicGeometry.inr_coprodSpecIsoOfIsIdempotentElem_hom`: clopen immersions and categorical
  coproduct splitting $\mathrm{Spec}(S) \amalg \mathrm{Spec}(R / (e)) \cong \mathrm{Spec}(R)$.
- `AlgebraicGeometry.instSmoothOfRelativeDimensionOneSpecPolynomial`,
  `AlgebraicGeometry.instSmoothSpecPolynomial`,
  `AlgebraicGeometry.instGeometricallyIntegralSpecPolynomial`,
  `AlgebraicGeometry.instIsRationalOverSpecPolynomial`: smoothness of relative dimension $1$,
  geometric integrality, and $K$-rationality of $\mathrm{Spec}(K[X]) \to \mathrm{Spec}(K)$.
- `AlgebraicGeometry.puncturedAffineLine`, `AlgebraicGeometry.puncturedAffineLine_def`,
  `AlgebraicGeometry.puncturedAffineLineι`, `AlgebraicGeometry.puncturedAffineLineι_def`,
  `AlgebraicGeometry.puncturedAffineLineHom`, `AlgebraicGeometry.puncturedAffineLineHom_def`,
  `AlgebraicGeometry.affineLineOriginι`, `AlgebraicGeometry.affineLineOriginι_def`: the punctured
  affine line $\mathbb{G}_{m, K}$, its principal open immersion, its $K$-structure morphism, and
  the origin closed immersion.
- `AlgebraicGeometry.instIsOpenImmersionPuncturedAffineLineι`,
  `AlgebraicGeometry.instNontrivialPuncturedAffineLine`,
  `AlgebraicGeometry.instSmoothPuncturedAffineLineHom`,
  `AlgebraicGeometry.instGeometricallyIntegralPuncturedAffineLineHom`,
  `AlgebraicGeometry.instIsDominantPuncturedAffineLineι`,
  `AlgebraicGeometry.birationalOver_puncturedAffineLine`,
  `AlgebraicGeometry.instIsRationalOverPuncturedAffineLineHom`,
  `AlgebraicGeometry.not_isClosedImmersion_puncturedAffineLineι`,
  `AlgebraicGeometry.instIsClosedImmersionAffineLineOriginι`,
  `AlgebraicGeometry.not_isOpenImmersion_affineLineOriginι`,
  `AlgebraicGeometry.isCompl_range_puncturedAffineLineι_affineLineOriginι`,
  `AlgebraicGeometry.isEmpty_pullback_puncturedAffineLineι_affineLineOriginι`: geometric,
  birational, and complement properties of $\mathbb{G}_{m, K}$ and the origin on
  $\mathrm{Spec}(K[X])$.
- `AlgebraicGeometry.isClosedImmersion_specAlgebraMap_dualNumber_reduction`,
  `AlgebraicGeometry.surjective_specAlgebraMap_dualNumber_reduction`,
  `AlgebraicGeometry.isOpen_range_specAlgebraMap_dualNumber_reduction`,
  `AlgebraicGeometry.not_isOpenImmersion_specAlgebraMap_dualNumber_reduction`,
  `AlgebraicGeometry.nontrivial_spec_prod_field`,
  `AlgebraicGeometry.isIdempotentElem_fst_one_zero`,
  `AlgebraicGeometry.isProperClopenImmersion_specAlgebraMap_prod_localizationAway`,
  `AlgebraicGeometry.isProperClopenImmersion_specAlgebraMap_prod_quotient`: boundary witnesses on
  $K[X] / (X^2)$ and $K \times K$.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open scoped Polynomial

namespace PrimeSpectrum

/-- Over any commutative semiring $R$ and any $f \in R$, the distinguished basic open $D(f)$ and the
principal zero locus $\mathcal{V}((f))$ form a complementary partition of $\mathrm{Spec}(R)$. -/
theorem isCompl_basicOpen_zeroLocus_span_singleton {R : Type*} [CommSemiring R] (f : R) :
    IsCompl (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))
      (PrimeSpectrum.zeroLocus (Ideal.span ({f} : Set R) : Set R)) := by
  rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact isCompl_compl.symm

end PrimeSpectrum

namespace AlgebraicGeometry

universe u

/-! ### Clopen criteria, complementary principal immersions, and idempotent coproducts -/

/-- An open immersion $j : U \to X$ of schemes is a closed immersion if and only if its
set-theoretic range is closed in $X$. -/
theorem IsOpenImmersion.isClosedImmersion_iff_isClosed_range {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : IsClosedImmersion j ↔ IsClosed (Set.range j) :=
  ⟨fun _ ↦ j.isClosedEmbedding.isClosed_range, IsClosedImmersion.of_isPreimmersion j⟩

/-- An open immersion $j : U \to X$ from a nonempty scheme $U$ into a connected scheme $X$ is a
closed immersion if and only if $j$ is an isomorphism of schemes. -/
theorem IsOpenImmersion.isClosedImmersion_iff_isIso_of_connectedSpace {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] [ConnectedSpace X] :
    IsClosedImmersion j ↔ IsIso j := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have hclopen : IsClopen (Set.range j) :=
    ⟨j.isClosedEmbedding.isClosed_range, j.isOpenEmbedding.isOpen_range⟩
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top j
    (Opens.ext (hclopen.eq_univ (Set.range_nonempty j)))

/-- For any ideal $I$ of a commutative ring $R$, `Spec.algebraMap R (R ⧸ I)` is a closed immersion
of schemes. -/
instance instIsClosedImmersionSpecAlgebraMapQuotient {R : Type u} [CommRing R] (I : Ideal R) :
    IsClosedImmersion (Spec.algebraMap R (R ⧸ I)) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of R) I

/-- The set-theoretic range of `Spec.algebraMap R (R ⧸ I)` in $\mathrm{Spec}(R)$ is the Zariski
zero locus $\mathcal{V}(I)$. -/
theorem range_specAlgebraMap_quotient {R : Type u} [CommRing R] (I : Ideal R) :
    Set.range (Spec.algebraMap R (R ⧸ I)) =
      (PrimeSpectrum.zeroLocus (I : Set R) : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.range_comap_quotientMk_eq_zeroLocus I

/-- The closed immersion `Spec.algebraMap R (R ⧸ I)` is an open immersion if and only if $I$ is
generated by an idempotent element $e \in R$. -/
theorem isOpenImmersion_specAlgebraMap_quotient_iff {R : Type u} [CommRing R] (I : Ideal R) :
    IsOpenImmersion (Spec.algebraMap R (R ⧸ I)) ↔
      ∃ e : R, IsIdempotentElem e ∧ I = Ideal.span {e} := by
  rw [Spec.algebraMap,
    isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom (algebraMap R (R ⧸ I)))
      Ideal.Quotient.mk_surjective]
  simp only [CommRingCat.hom_ofHom, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

/-- Over an integral domain $R$, for every nonzero non-unit element $f \in R$, the principal closed
immersion `Spec.algebraMap R (R ⧸ Ideal.span {f})` is not an open immersion. -/
theorem not_isOpenImmersion_specAlgebraMap_quotient_span_singleton {R : Type u} [CommRing R]
    [IsDomain R] {f : R} (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) :
    ¬ IsOpenImmersion (Spec.algebraMap R (R ⧸ Ideal.span ({f} : Set R))) := by
  rw [isOpenImmersion_specAlgebraMap_quotient_iff]
  rintro ⟨e, he, hspan⟩
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · apply hf0
    have hfmem : f ∈ Ideal.span ({(0 : R)} : Set R) := hspan ▸ Ideal.mem_span_singleton_self f
    rwa [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hfmem
  · apply hfu
    have h1mem : (1 : R) ∈ Ideal.span ({f} : Set R) :=
      hspan.symm ▸ Ideal.mem_span_singleton_self 1
    exact isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp h1mem)

/-- For any $f \in R$ and localization $S$ away from $f$, the principal open immersion
`Spec.algebraMap R S` is a closed immersion if and only if $D(f) = D(e)$ for some idempotent
element $e \in R$. -/
theorem isClosedImmersion_specAlgebraMap_iff_of_isLocalizationAway {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] (f : R) [IsLocalization.Away f S] :
    IsClosedImmersion (Spec.algebraMap R S) ↔
      ∃ e : R, IsIdempotentElem e ∧ PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen e := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization f
  rw [IsOpenImmersion.isClosedImmersion_iff_isClosed_range,
    range_specAlgebraMap_of_isLocalizationAway S f]
  refine ⟨fun hclosed ↦ ?_, ?_⟩
  · obtain ⟨e, he, heq⟩ :=
      PrimeSpectrum.isClopen_iff.mp ⟨hclosed, (PrimeSpectrum.basicOpen f).isOpen⟩
    exact ⟨e, he, Opens.ext heq⟩
  · rintro ⟨e, he, heq⟩
    exact (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, congrArg SetLike.coe heq⟩).isClosed

/-- For any $f \in R$ and localization $S$ away from $f$, the set-theoretic ranges of
`Spec.algebraMap R S` and `Spec.algebraMap R (R ⧸ Ideal.span {f})` are complementary in
$\mathrm{Spec}(R)$. -/
theorem isCompl_range_specAlgebraMap_quotient {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] :
    IsCompl (Set.range (Spec.algebraMap R S))
      (Set.range (Spec.algebraMap R (R ⧸ Ideal.span ({f} : Set R)))) := by
  rw [range_specAlgebraMap_of_isLocalizationAway S f, range_specAlgebraMap_quotient]
  exact PrimeSpectrum.isCompl_basicOpen_zeroLocus_span_singleton f

/-- The scheme-theoretic fiber product of `Spec.algebraMap R S` (for $S$ a localization away from
$f$) and `Spec.algebraMap R (R ⧸ Ideal.span {f})` over $\mathrm{Spec}(R)$ is empty. -/
theorem isEmpty_pullback_specAlgebraMap_quotient {R : Type u} [CommRing R] (S : Type u)
    [CommRing S] [Algebra R S] (f : R) [IsLocalization.Away f S] :
    IsEmpty ↥(pullback (Spec.algebraMap R S)
      (Spec.algebraMap R (R ⧸ Ideal.span ({f} : Set R)))) :=
  Scheme.isEmpty_pullback _ _ (isCompl_range_specAlgebraMap_quotient S f).disjoint

section Idempotent

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {e : R} (he : IsIdempotentElem e) [IsLocalization.Away e S]

include he in
/-- When $e \in R$ is idempotent and $S$ is a localization away from $e$, `Spec.algebraMap R S` is a
closed immersion. -/
theorem isClosedImmersion_specAlgebraMap_of_isIdempotentElem :
    IsClosedImmersion (Spec.algebraMap R S) :=
  (isClosedImmersion_specAlgebraMap_iff_of_isLocalizationAway S e).mpr ⟨e, he, rfl⟩

include he in
/-- When $e \in R$ is idempotent, `Spec.algebraMap R (R ⧸ Ideal.span {e})` is an open
immersion. -/
theorem isOpenImmersion_specAlgebraMap_quotient_of_isIdempotentElem :
    IsOpenImmersion (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R))) :=
  (isOpenImmersion_specAlgebraMap_quotient_iff _).mpr ⟨e, he, rfl⟩

include he in
/-- When $e \in R$ is idempotent and $S$ is a localization away from $e$, the clopen immersions
`Spec.algebraMap R S` and `Spec.algebraMap R (R ⧸ Ideal.span {e})` exhibit $\mathrm{Spec}(R)$ as a
binary coproduct in the category of schemes. -/
theorem nonempty_isColimit_binaryCofan_specAlgebraMap_of_isIdempotentElem :
    Nonempty (IsColimit (BinaryCofan.mk (Spec.algebraMap R S)
      (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R))))) := by
  have : IsOpenImmersion (Spec.algebraMap R S) := IsOpenImmersion.of_isLocalization e
  have : IsOpenImmersion (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R))) :=
    isOpenImmersion_specAlgebraMap_quotient_of_isIdempotentElem he
  apply nonempty_isColimit_binaryCofanMk_of_isCompl
  have hcompl := isCompl_range_specAlgebraMap_quotient S e
  refine ⟨disjoint_iff.mpr (Opens.ext ?_), codisjoint_iff.mpr (Opens.ext ?_)⟩
  · simpa only [Opens.coe_inf, Opens.coe_bot, Scheme.Hom.coe_opensRange] using
      Set.disjoint_iff_inter_eq_empty.mp hcompl.disjoint
  · simpa only [Opens.coe_sup, Opens.coe_top, Scheme.Hom.coe_opensRange, Set.top_eq_univ] using
      hcompl.sup_eq_top

/-- Canonical scheme isomorphism
$\mathrm{Spec}(S) \amalg \mathrm{Spec}(R / (e)) \cong \mathrm{Spec}(R)$ induced by an idempotent
element $e \in R$ and a localization $S$ of $R$ away from $e$. -/
noncomputable def coprodSpecIsoOfIsIdempotentElem :
    Spec (.of S) ⨿ Spec (.of (R ⧸ Ideal.span ({e} : Set R))) ≅ Spec (.of R) :=
  let hc := (nonempty_isColimit_binaryCofan_specAlgebraMap_of_isIdempotentElem S he).some
  have : IsIso (coprod.desc (Spec.algebraMap R S)
      (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R)))) := by
    have heq : coprod.desc (Spec.algebraMap R S)
        (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R))) =
        ((coprodIsCoprod _ _).coconePointUniqueUpToIso hc).hom := by
      ext1
      · exact (coprod.inl_desc _ _).trans
          ((IsColimit.comp_coconePointUniqueUpToIso_hom (coprodIsCoprod _ _) hc
            ⟨WalkingPair.left⟩).symm)
      · exact (coprod.inr_desc _ _).trans
          ((IsColimit.comp_coconePointUniqueUpToIso_hom (coprodIsCoprod _ _) hc
            ⟨WalkingPair.right⟩).symm)
    rw [heq]
    infer_instance
  asIso (coprod.desc (Spec.algebraMap R S)
    (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R))))

/-- The forward morphism of `coprodSpecIsoOfIsIdempotentElem S he` is `coprod.desc` of the
principal open and principal closed immersions. -/
theorem coprodSpecIsoOfIsIdempotentElem_def :
    (coprodSpecIsoOfIsIdempotentElem S he).hom =
      coprod.desc (Spec.algebraMap R S)
        (Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R))) :=
  rfl

/-- Composing `coprod.inl` with `(coprodSpecIsoOfIsIdempotentElem S he).hom` recovers
`Spec.algebraMap R S`. -/
@[reassoc (attr := simp)]
theorem inl_coprodSpecIsoOfIsIdempotentElem_hom :
    coprod.inl ≫ (coprodSpecIsoOfIsIdempotentElem S he).hom = Spec.algebraMap R S :=
  coprod.inl_desc _ _

/-- Composing `coprod.inr` with `(coprodSpecIsoOfIsIdempotentElem S he).hom` recovers
`Spec.algebraMap R (R ⧸ Ideal.span {e})`. -/
@[reassoc (attr := simp)]
theorem inr_coprodSpecIsoOfIsIdempotentElem_hom :
    coprod.inr ≫ (coprodSpecIsoOfIsIdempotentElem S he).hom =
      Spec.algebraMap R (R ⧸ Ideal.span ({e} : Set R)) :=
  coprod.inr_desc _ _

end Idempotent

/-! ### The punctured affine line and boundary immersion witnesses -/

section PuncturedAffineLine

variable (K : Type u) [Field K]

private noncomputable def specPolynomialIsoAffineLine :
    Spec (.of K[X]) ≅ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
  Scheme.Spec.mapIso
      (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).symm

private lemma specPolynomialIsoAffineLine_hom_over :
    (specPolynomialIsoAffineLine K).hom ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K) =
      Spec.algebraMap K K[X] := by
  simp only [specPolynomialIsoAffineLine, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Scheme.Spec_map, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).commutes r

/-- Over any field $K$, the structure morphism `Spec.algebraMap K K[X]` of the affine line is smooth
of relative dimension $1$. -/
scoped instance instSmoothOfRelativeDimensionOneSpecPolynomial :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K K[X]) := by
  rw [← specPolynomialIsoAffineLine_hom_over K]
  let f := (specPolynomialIsoAffineLine K).hom ≫
    𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)
  have : SmoothOfRelativeDimension (0 + 1) f := inferInstance
  simpa only [zero_add] using this

/-- Over any field $K$, the structure morphism `Spec.algebraMap K K[X]` of the affine line is
smooth. -/
scoped instance instSmoothSpecPolynomial : Smooth (Spec.algebraMap K K[X]) :=
  (instSmoothOfRelativeDimensionOneSpecPolynomial K).smooth

/-- Over any field $K$, the structure morphism `Spec.algebraMap K K[X]` of the affine line is
geometrically integral. -/
scoped instance instGeometricallyIntegralSpecPolynomial :
    GeometricallyIntegral (Spec.algebraMap K K[X]) := by
  rw [← specPolynomialIsoAffineLine_hom_over K]
  exact GeometricallyIntegral.comp_of_isOpenImmersion_of_subsingleton
    (specPolynomialIsoAffineLine K).hom _

/-- Over any field $K$, $\mathrm{Spec}(K[X])$ is rational over $\mathrm{Spec}(K)$ via
`Spec.algebraMap K K[X]`. -/
scoped instance instIsRationalOverSpecPolynomial :
    Scheme.IsRationalOver (Spec.algebraMap K K[X]) := by
  rw [← specPolynomialIsoAffineLine_hom_over K]
  have : Nonempty (Spec (.of K[X])) := (nontrivial_Spec_polynomial_field K).to_nonempty
  exact IsOpenImmersion.isRationalOver_of_irreducibleSpace (specPolynomialIsoAffineLine K).hom _

/-- The punctured affine line $\mathbb{G}_{m, K} := \mathrm{Spec}(K[X, X^{-1}])$ over a field
$K$. -/
noncomputable def puncturedAffineLine : Scheme.{u} :=
  Spec (.of (Localization.Away (Polynomial.X : K[X])))

/-- Definitional unfolding of `AlgebraicGeometry.puncturedAffineLine`. -/
theorem puncturedAffineLine_def :
    puncturedAffineLine K = Spec (.of (Localization.Away (Polynomial.X : K[X]))) :=
  rfl

/-- Canonical principal open immersion $\mathbb{G}_{m, K} \hookrightarrow \mathrm{Spec}(K[X])$ of
the punctured affine line into the affine line. -/
noncomputable def puncturedAffineLineι : puncturedAffineLine K ⟶ Spec (.of K[X]) :=
  Spec.algebraMap K[X] (Localization.Away (Polynomial.X : K[X]))

/-- Definitional unfolding of `AlgebraicGeometry.puncturedAffineLineι`. -/
theorem puncturedAffineLineι_def :
    puncturedAffineLineι K = Spec.algebraMap K[X] (Localization.Away (Polynomial.X : K[X])) :=
  rfl

/-- Structure morphism $\mathbb{G}_{m, K} \to \mathrm{Spec}(K)$ of the punctured affine line over
$K$. -/
noncomputable def puncturedAffineLineHom : puncturedAffineLine K ⟶ Spec (.of K) :=
  puncturedAffineLineι K ≫ Spec.algebraMap K K[X]

/-- Definitional unfolding of `AlgebraicGeometry.puncturedAffineLineHom`. -/
theorem puncturedAffineLineHom_def :
    puncturedAffineLineHom K = puncturedAffineLineι K ≫ Spec.algebraMap K K[X] :=
  rfl

/-- Principal closed immersion $\mathrm{Spec}(K[X] / (X)) \hookrightarrow \mathrm{Spec}(K[X])$ of
the origin into the affine line over $K$. -/
noncomputable def affineLineOriginι :
    Spec (.of (K[X] ⧸ Ideal.span ({Polynomial.X} : Set K[X]))) ⟶ Spec (.of K[X]) :=
  Spec.algebraMap K[X] (K[X] ⧸ Ideal.span ({Polynomial.X} : Set K[X]))

/-- Definitional unfolding of `AlgebraicGeometry.affineLineOriginι`. -/
theorem affineLineOriginι_def :
    affineLineOriginι K = Spec.algebraMap K[X] (K[X] ⧸ Ideal.span ({Polynomial.X} : Set K[X])) :=
  rfl

/-- `puncturedAffineLineι K` is an open immersion of schemes. -/
instance instIsOpenImmersionPuncturedAffineLineι : IsOpenImmersion (puncturedAffineLineι K) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : K[X])

/-- Over any field $K$, the punctured affine line $\mathbb{G}_{m, K}$ has at least two distinct
scheme points. -/
instance instNontrivialPuncturedAffineLine : Nontrivial (puncturedAffineLine K) := by
  have : Nontrivial
      (Scheme.Opens.toScheme (X := Spec (.of K[X]))
        (PrimeSpectrum.basicOpen (Polynomial.X : K[X]))) :=
    nontrivial_basicOpen_X K
  exact (basicOpenIsoSpecLocalizationAway
    (Localization.Away (Polynomial.X : K[X]))
    (Polynomial.X : K[X])).hom.homeomorph.injective.nontrivial

/-- Over any field $K$, the structure morphism `puncturedAffineLineHom K` of the punctured affine
line is smooth. -/
instance instSmoothPuncturedAffineLineHom : Smooth (puncturedAffineLineHom K) :=
  MorphismProperty.comp_mem @Smooth (puncturedAffineLineι K) (Spec.algebraMap K K[X])
    inferInstance inferInstance

/-- Over any field $K$, the structure morphism `puncturedAffineLineHom K` of the punctured affine
line is geometrically integral. -/
instance instGeometricallyIntegralPuncturedAffineLineHom :
    GeometricallyIntegral (puncturedAffineLineHom K) :=
  geometricallyIntegral_of_isOpenImmersion (puncturedAffineLineι K) (Spec.algebraMap K K[X])

/-- Over any field $K$, `puncturedAffineLineι K` is a dominant morphism into
$\mathrm{Spec}(K[X])$. -/
instance instIsDominantPuncturedAffineLineι : IsDominant (puncturedAffineLineι K) :=
  IsOpenImmersion.isDominant (puncturedAffineLineι K)

/-- Over any field $K$, the punctured affine line is birational over $\mathrm{Spec}(K)$ to
$\mathrm{Spec}(K[X])$. -/
theorem birationalOver_puncturedAffineLine :
    Scheme.BirationalOver (puncturedAffineLineHom K) (Spec.algebraMap K K[X]) :=
  IsOpenImmersion.birationalOver_of_irreducibleSpace (puncturedAffineLineι K)
    (Spec.algebraMap K K[X]) (puncturedAffineLineHom K) rfl

/-- Over any field $K$, the punctured affine line is rational over $\mathrm{Spec}(K)$. -/
instance instIsRationalOverPuncturedAffineLineHom :
    Scheme.IsRationalOver (puncturedAffineLineHom K) :=
  (birationalOver_puncturedAffineLine K).isRationalOver _ (Spec.algebraMap K K[X])

/-- Over any field $K$, `puncturedAffineLineι K` is not a closed immersion. -/
theorem not_isClosedImmersion_puncturedAffineLineι :
    ¬ IsClosedImmersion (puncturedAffineLineι K) := by
  rw [IsOpenImmersion.isClosedImmersion_iff_isIso_of_connectedSpace]
  intro hIso
  have hSurj : Surjective (puncturedAffineLineι K) := inferInstance
  let pX : Spec (.of K[X]) := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := K))).mpr Polynomial.prime_X⟩
  obtain ⟨u, hu⟩ := hSurj.surj pX
  have hmem : pX ∈
      (PrimeSpectrum.basicOpen (Polynomial.X : K[X]) : Set (PrimeSpectrum K[X])) := by
    rw [← range_specAlgebraMap_of_isLocalizationAway
      (Localization.Away (Polynomial.X : K[X])) (Polynomial.X : K[X])]
    exact ⟨u, hu⟩
  exact hmem (Ideal.mem_span_singleton_self Polynomial.X)

/-- `affineLineOriginι K` is a closed immersion of schemes. -/
instance instIsClosedImmersionAffineLineOriginι : IsClosedImmersion (affineLineOriginι K) :=
  instIsClosedImmersionSpecAlgebraMapQuotient (Ideal.span ({Polynomial.X} : Set K[X]))

/-- Over any field $K$, the origin closed immersion `affineLineOriginι K` is not an open
immersion. -/
theorem not_isOpenImmersion_affineLineOriginι : ¬ IsOpenImmersion (affineLineOriginι K) :=
  not_isOpenImmersion_specAlgebraMap_quotient_span_singleton
    Polynomial.X_ne_zero Polynomial.not_isUnit_X

/-- On $\mathrm{Spec}(K[X])$, the set-theoretic ranges of `puncturedAffineLineι K` and
`affineLineOriginι K` form a complementary partition. -/
theorem isCompl_range_puncturedAffineLineι_affineLineOriginι :
    IsCompl (Set.range (puncturedAffineLineι K)) (Set.range (affineLineOriginι K)) :=
  isCompl_range_specAlgebraMap_quotient
    (Localization.Away (Polynomial.X : K[X])) (Polynomial.X : K[X])

/-- The scheme-theoretic fiber product of `puncturedAffineLineι K` and `affineLineOriginι K` over
$\mathrm{Spec}(K[X])$ is empty. -/
theorem isEmpty_pullback_puncturedAffineLineι_affineLineOriginι :
    IsEmpty ↥(pullback (puncturedAffineLineι K) (affineLineOriginι K)) :=
  isEmpty_pullback_specAlgebraMap_quotient
    (Localization.Away (Polynomial.X : K[X])) (Polynomial.X : K[X])

/-! ### Dual-number and split-product boundary immersion witnesses -/

/-- On the dual-number ring $A = K[X] / (X^2)$ with $\overline{X} = X + (X^2)$, the reduction
morphism $\mathrm{Spec}(A / (\overline{X})) \hookrightarrow \mathrm{Spec}(A)$ is a closed
immersion. -/
theorem isClosedImmersion_specAlgebraMap_dualNumber_reduction :
    let A := K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}
    let xbar : A := Ideal.Quotient.mk _ Polynomial.X
    IsClosedImmersion (Spec.algebraMap A (A ⧸ Ideal.span ({xbar} : Set A))) := by
  intro A xbar
  infer_instance

/-- On the dual-number ring $A = K[X] / (X^2)$ with $\overline{X} = X + (X^2)$, the reduction
closed immersion $\mathrm{Spec}(A / (\overline{X})) \hookrightarrow \mathrm{Spec}(A)$ is
surjective. -/
theorem surjective_specAlgebraMap_dualNumber_reduction :
    let A := K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}
    let xbar : A := Ideal.Quotient.mk _ Polynomial.X
    Surjective (Spec.algebraMap A (A ⧸ Ideal.span ({xbar} : Set A))) := by
  intro A xbar
  refine ⟨fun p ↦ ?_⟩
  let q : PrimeSpectrum A := p
  have hxbar2 : xbar ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hmem : q ∈ PrimeSpectrum.zeroLocus (Ideal.span ({xbar} : Set A) : Set A) := by
    rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact q.isPrime.mem_of_pow_mem 2 (hxbar2.symm ▸ q.asIdeal.zero_mem)
  rwa [← range_specAlgebraMap_quotient (Ideal.span ({xbar} : Set A))] at hmem

/-- On the dual-number ring $A = K[X] / (X^2)$ with $\overline{X} = X + (X^2)$, the reduction
closed immersion $\mathrm{Spec}(A / (\overline{X})) \hookrightarrow \mathrm{Spec}(A)$ has open
set-theoretic range in $\mathrm{Spec}(A)$. -/
theorem isOpen_range_specAlgebraMap_dualNumber_reduction :
    let A := K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}
    let xbar : A := Ideal.Quotient.mk _ Polynomial.X
    IsOpen (Set.range (Spec.algebraMap A (A ⧸ Ideal.span ({xbar} : Set A)))) := by
  intro A xbar
  have hsurj : Surjective (Spec.algebraMap A (A ⧸ Ideal.span ({xbar} : Set A))) :=
    surjective_specAlgebraMap_dualNumber_reduction K
  rw [Set.range_eq_univ.mpr hsurj.surj]
  exact isOpen_univ

/-- On the dual-number ring $A = K[X] / (X^2)$ with $\overline{X} = X + (X^2)$, the surjective
closed immersion $\mathrm{Spec}(A / (\overline{X})) \hookrightarrow \mathrm{Spec}(A)$ is not an open
immersion. -/
theorem not_isOpenImmersion_specAlgebraMap_dualNumber_reduction :
    let A := K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}
    let xbar : A := Ideal.Quotient.mk _ Polynomial.X
    ¬ IsOpenImmersion (Spec.algebraMap A (A ⧸ Ideal.span ({xbar} : Set A))) := by
  intro A xbar hOpen
  obtain ⟨e, he, hspan⟩ := (isOpenImmersion_specAlgebraMap_quotient_iff _).mp hOpen
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective e
  let ev0 : A →+* K :=
    Ideal.Quotient.lift (Ideal.span {(Polynomial.X : K[X]) ^ 2}) (Polynomial.evalRingHom 0)
      (fun f hf ↦ by
        rcases Ideal.mem_span_singleton.mp hf with ⟨q, rfl⟩
        simp)
  have hker : ∀ a ∈ RingHom.ker ev0, IsNilpotent a := by
    rintro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf0 : Polynomial.IsRoot f 0 := ha
    have hdvd : Polynomial.X ∣ f := by
      simpa only [map_zero, sub_zero] using Polynomial.dvd_iff_isRoot.mpr hf0
    rcases hdvd with ⟨g, rfl⟩
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mul_pow]
    exact Ideal.mem_span_singleton.mpr ⟨g ^ 2, rfl⟩
  have hev : IsIdempotentElem (ev0 (Ideal.Quotient.mk _ p)) := he.map ev0
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hev with h0 | h1
  · have hzero : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : K[X]) ^ 2}) p = 0 :=
      eq_of_isNilpotent_sub_of_isIdempotentElem he IsIdempotentElem.zero
        (by simpa only [sub_zero] using hker _ h0)
    have hxmem : xbar ∈ Ideal.span ({(0 : A)} : Set A) := by
      rw [← hzero, ← hspan]
      exact Ideal.mem_span_singleton_self xbar
    rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hxmem
    have hdvd : ((Polynomial.X : K[X]) ^ 2) ∣ Polynomial.X :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hxmem)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    simp at hdeg
  · have hone : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : K[X]) ^ 2}) p = 1 :=
      eq_of_isNilpotent_sub_of_isIdempotentElem he IsIdempotentElem.one
        (hker _ (by rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]))
    have h1mem : (1 : A) ∈ Ideal.span ({xbar} : Set A) := by
      rw [hspan, hone]
      exact Ideal.mem_span_singleton_self 1
    rcases Ideal.mem_span_singleton.mp h1mem with ⟨c, hc⟩
    have hev1 := congrArg ev0 hc
    have hx0 : ev0 xbar = 0 := by
      change Polynomial.eval 0 Polynomial.X = 0
      exact Polynomial.eval_X
    rw [map_mul, hx0, zero_mul, map_one] at hev1
    exact one_ne_zero hev1

/-- Over any field $K$, $\mathrm{Spec}(K \times K)$ has at least two distinct scheme points. -/
theorem nontrivial_spec_prod_field : Nontrivial (Spec (.of (K × K))) := by
  let p₁ : Spec (.of (K × K)) := PrimeSpectrum.comap (RingHom.fst K K) (⊥ : PrimeSpectrum K)
  let p₂ : Spec (.of (K × K)) := PrimeSpectrum.comap (RingHom.snd K K) (⊥ : PrimeSpectrum K)
  refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
  have hp₁ : ((1 : K), (0 : K)) ∉ p₁.asIdeal := fun hm ↦ one_ne_zero (Ideal.mem_bot.mp hm)
  have hp₂ : ((1 : K), (0 : K)) ∈ p₂.asIdeal := Ideal.mem_bot.mpr rfl
  exact hp₁ (h ▸ hp₂)

/-- On $K \times K$, the element $e = (1, 0)$ is idempotent. -/
theorem isIdempotentElem_fst_one_zero : IsIdempotentElem ((1 : K), (0 : K)) := by
  ext <;> simp

/-- On $B = K \times K$ at the idempotent $e = (1, 0)$, the principal localization morphism
$\mathrm{Spec}(B_e) \hookrightarrow \mathrm{Spec}(B)$ has nonempty source, is not surjective, and is
both an open immersion and a closed immersion. -/
theorem isProperClopenImmersion_specAlgebraMap_prod_localizationAway :
    let e : K × K := (1, 0)
    Nonempty (Spec (.of (Localization.Away e))) ∧
      ¬ Surjective (Spec.algebraMap (K × K) (Localization.Away e)) ∧
      IsOpenImmersion (Spec.algebraMap (K × K) (Localization.Away e)) ∧
      IsClosedImmersion (Spec.algebraMap (K × K) (Localization.Away e)) := by
  intro e
  let p₁ : PrimeSpectrum (K × K) := PrimeSpectrum.comap (RingHom.fst K K) (⊥ : PrimeSpectrum K)
  let p₂ : PrimeSpectrum (K × K) := PrimeSpectrum.comap (RingHom.snd K K) (⊥ : PrimeSpectrum K)
  have hp₁ : p₁ ∈ PrimeSpectrum.basicOpen e := fun h ↦ one_ne_zero (Ideal.mem_bot.mp h)
  have hp₂ : p₂ ∉ PrimeSpectrum.basicOpen e := fun h ↦ h (Ideal.mem_bot.mpr rfl)
  have hne : Nonempty (Spec (.of (Localization.Away e))) :=
    ⟨(PrimeSpectrum.localizationAwayHomeomorphBasicOpen
      (Localization.Away e) e).symm ⟨p₁, hp₁⟩⟩
  refine ⟨hne, fun hSurj ↦ ?_, IsOpenImmersion.of_isLocalization e,
    isClosedImmersion_specAlgebraMap_of_isIdempotentElem
      (Localization.Away e) (isIdempotentElem_fst_one_zero K)⟩
  obtain ⟨u, hu⟩ := hSurj.surj p₂
  have hmem : p₂ ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (K × K))) := by
    rw [← range_specAlgebraMap_of_isLocalizationAway (Localization.Away e) e]
    exact ⟨u, hu⟩
  exact hp₂ hmem

/-- On $B = K \times K$ at the idempotent $e = (1, 0)$, the principal quotient morphism
$\mathrm{Spec}(B / (e)) \hookrightarrow \mathrm{Spec}(B)$ has nonempty source, is not surjective,
and is both an open immersion and a closed immersion. -/
theorem isProperClopenImmersion_specAlgebraMap_prod_quotient :
    let e : K × K := (1, 0)
    let I : Ideal (K × K) := Ideal.span {e}
    Nonempty (Spec (.of ((K × K) ⧸ I))) ∧
      ¬ Surjective (Spec.algebraMap (K × K) ((K × K) ⧸ I)) ∧
      IsOpenImmersion (Spec.algebraMap (K × K) ((K × K) ⧸ I)) ∧
      IsClosedImmersion (Spec.algebraMap (K × K) ((K × K) ⧸ I)) := by
  intro e I
  let p₁ : PrimeSpectrum (K × K) := PrimeSpectrum.comap (RingHom.fst K K) (⊥ : PrimeSpectrum K)
  let p₂ : PrimeSpectrum (K × K) := PrimeSpectrum.comap (RingHom.snd K K) (⊥ : PrimeSpectrum K)
  have hp₁ : p₁ ∉ PrimeSpectrum.zeroLocus (I : Set (K × K)) := by
    rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact fun h ↦ one_ne_zero (Ideal.mem_bot.mp h)
  have hp₂ : p₂ ∈ PrimeSpectrum.zeroLocus (I : Set (K × K)) := by
    rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact Ideal.mem_bot.mpr rfl
  have hne : Nonempty (Spec (.of ((K × K) ⧸ I))) :=
    ⟨(PrimeSpectrum.quotientHomeomorphZeroLocus I).symm ⟨p₂, hp₂⟩⟩
  refine ⟨hne, fun hSurj ↦ ?_,
    isOpenImmersion_specAlgebraMap_quotient_of_isIdempotentElem (isIdempotentElem_fst_one_zero K),
    inferInstance⟩
  obtain ⟨u, hu⟩ := hSurj.surj p₁
  have hmem : p₁ ∈ PrimeSpectrum.zeroLocus (I : Set (K × K)) := by
    rw [← range_specAlgebraMap_quotient I]
    exact ⟨u, hu⟩
  exact hp₁ hmem

end PuncturedAffineLine

end AlgebraicGeometry
