module

public import PaperLib.AlgebraicGeometry.Scheme.ConfigSpace.RanSpace
public import PaperLib.AlgebraicGeometry.Scheme.ConfigSpace.RelativePower
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Scheme-Theoretic Surjection Strata, Pullback Intersections, and Projective Line Hierarchy

For a morphism of schemes $f : X \longrightarrow S$ and a finite marking type $I$, indexing
relative configuration powers by `CategoryTheory.SurjectionQuotient` unifies single-cluster screens
with multi-cluster collision diagonals. Each $q \in Q(I)$ determines the surjection configuration
power `PaperLib.AlgebraicGeometry.surjectionConfigSpace f q` ($X^q_S = X^{I / {\sim_q}}_S$) over
$S$, with boundary isomorphisms $X^\top_S \cong X^I_S$ and $X^\bot_S \cong X$ (for nonempty $I$),
transition diagonals `PaperLib.AlgebraicGeometry.surjectionConfigMap f h` assembling into a functor
$Q(I) \to \mathrm{Over}(S)$, categorical pullback squares $X^{q_1 \sqcap q_2}_S \cong X^{q_1}_S
\times_{X^\top_S} X^{q_2}_S$, an inf-to-sup homomorphism $\mathcal{I}_{q_1 \sqcap q_2} =
\mathcal{I}_{q_1} \sqcup \mathcal{I}_{q_2}$ on diagonal ideal sheaves over separated morphisms,
natural projections to `PaperLib.AlgebraicGeometry.RanSpace X`, and the strict ideal-sheaf
hierarchy on `TauCeti.AlgebraicGeometry.projectiveLine K` over any field $K$.

## Main definitions

* `PaperLib.AlgebraicGeometry.surjectionConfigOver`,
  `PaperLib.AlgebraicGeometry.surjectionConfigSpace`,
  `PaperLib.AlgebraicGeometry.surjectionConfigHom`,
  `PaperLib.AlgebraicGeometry.surjectionConfigBlockProj`,
  `PaperLib.AlgebraicGeometry.surjectionConfigProj`,
  `PaperLib.AlgebraicGeometry.surjectionConfigLift`: relative surjection configuration powers
  $X^q_S$ in `Over S`, projections, and universal lift.
* `PaperLib.AlgebraicGeometry.surjectionConfigTopIso`,
  `PaperLib.AlgebraicGeometry.surjectionConfigBotIso`: canonical isomorphisms $X^\top_S \cong X^I_S$
  and $X^\bot_S \cong X$.
* `PaperLib.AlgebraicGeometry.surjectionConfigMap`,
  `PaperLib.AlgebraicGeometry.surjectionConfigFunctor`,
  `PaperLib.AlgebraicGeometry.surjectionDiagonal`: transition diagonals, covariant functor
  $Q(I) \to \mathrm{Over}(S)$, and canonical diagonals into $X^\top_S$.
* `PaperLib.AlgebraicGeometry.surjectionTopTuple`,
  `PaperLib.AlgebraicGeometry.surjectionDiagIdeal`: $T$-point coordinate tuples and diagonal ideal
  sheaves $\mathcal{I}_q = \ker(\Delta^{(q)})$.
* `PaperLib.AlgebraicGeometry.surjectionPointConfig`,
  `PaperLib.AlgebraicGeometry.surjectionPointToRan`,
  `PaperLib.AlgebraicGeometry.surjectionConfigBaseMap`: pointwise configuration tuples, Ran-space
  point projections, and covariant base-map pushforwards.
* `PaperLib.AlgebraicGeometry.projectiveLineChartPoint`,
  `PaperLib.AlgebraicGeometry.projectiveLineTripleSection`: $K$-rational chart sections and
  ordered triple sections of $\mathbb{P}^1_K$.

## Main results

* `PaperLib.AlgebraicGeometry.surjectionConfigSpace_hom_ext_block`,
  `PaperLib.AlgebraicGeometry.surjectionConfigSpace_hom_ext`: blockwise and marking-wise coordinate
  extensionality for morphisms into $X^q_S$.
* `PaperLib.AlgebraicGeometry.instIsSeparatedSurjectionConfigHom`,
  `PaperLib.AlgebraicGeometry.instSmoothSurjectionConfigHom`,
  `PaperLib.AlgebraicGeometry.instIsProperSurjectionConfigHom`,
  `PaperLib.AlgebraicGeometry.instFlatSurjectionConfigHom`,
  `PaperLib.AlgebraicGeometry.instLocallyOfFiniteTypeSurjectionConfigHom`: permanence of morphism
  properties from $f$ to $f_q$.
* `PaperLib.AlgebraicGeometry.instMonoSurjectionConfigMap`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_surjectionConfigMap`,
  `PaperLib.AlgebraicGeometry.instMonoSurjectionDiagonal`,
  `PaperLib.AlgebraicGeometry.instIsClosedImmersionSurjectionDiagonal`: monomorphicity and
  closed-immersion theorems for transition and canonical diagonals.
* `PaperLib.AlgebraicGeometry.exists_factor_surjectionDiagonal_iff`,
  `PaperLib.AlgebraicGeometry.isPullback_surjectionConfigMap_inf`: functor-of-points factorization
  and categorical pullback square for $X^{q_1 \sqcap q_2}_S$.
* `PaperLib.AlgebraicGeometry.surjectionDiagIdeal_top`,
  `PaperLib.AlgebraicGeometry.surjectionDiagIdeal_anti`,
  `PaperLib.AlgebraicGeometry.surjectionDiagIdeal_inf`: antitone law and inf-to-sup semilattice
  homomorphism for diagonal ideal sheaves over separated morphisms.
* `PaperLib.AlgebraicGeometry.surjectionPointConfig_mem_closedConfigDiag`,
  `PaperLib.AlgebraicGeometry.surjectionPointToRan_map`,
  `PaperLib.AlgebraicGeometry.map_surjectionPointToRan`,
  `PaperLib.AlgebraicGeometry.map_surjectionPointToRan_baseMap`: Ran-space invariance along
  transition diagonals and base-map naturality.
* `PaperLib.AlgebraicGeometry.projectiveLineChartPoint_ne_of_ne`,
  `PaperLib.AlgebraicGeometry.bot_lt_surjectionDiagIdeal_fin3TwoBlockQuotient_projectiveLine`,
  `PaperLib.AlgebraicGeometry.surjectionDiagIdeal_fin3TwoBlockQuotient_lt_bot_projectiveLine`,
  `PaperLib.AlgebraicGeometry.surjectionDiagIdeal_bot_lt_top_projectiveLine`,
  `PaperLib.AlgebraicGeometry.surjectionDiagIdeal_twoBlock_sup_eq_bot_ideal_projectiveLine`:
  strict diagonal ideal-sheaf hierarchy on $(\mathbb{P}^1_K)^\top_{\mathrm{Spec}(K)}$.

## References

* W. Fulton and R. MacPherson, *A Compactification of Configuration Spaces*,
  Annals of Mathematics (1994), `doi:10.2307/2946631`.
* A. Beilinson and V. Drinfeld, *Chiral Algebras*, American Mathematical Society (2004),
  `doi:10.1090/coll/051`.
-/

public section

open CategoryTheory Limits

universe u

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### 1. Scheme-Theoretic Surjection Configuration Powers and Functoriality -/

section SurjectionConfigPowers

/-- Relative configuration object $X^q_S \in \mathrm{Over}(S)$ associated to a scheme morphism
$f : X \longrightarrow S$ and a surjection quotient $q \in Q(I)$ on a finite marking type $I$,
defined as `PaperLib.AlgebraicGeometry.relConfigOver f q.Carrier`. -/
@[expose] noncomputable def surjectionConfigOver {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Finite I] (q : SurjectionQuotient I) : Over S :=
  relConfigOver f q.Carrier

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigOver`. -/
lemma surjectionConfigOver_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionConfigOver f q = relConfigOver f q.Carrier := rfl

/-- Underlying scheme $X^q_S = X^{I / {\sim_q}}_S$ of $q$-quotient configurations of a morphism
$f : X \longrightarrow S$ for $q \in Q(I)$, defined as
`PaperLib.AlgebraicGeometry.relConfigSpace f q.Carrier`. -/
@[expose] noncomputable def surjectionConfigSpace {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) : Scheme.{u} :=
  relConfigSpace f q.Carrier

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigSpace`. -/
lemma surjectionConfigSpace_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionConfigSpace f q = relConfigSpace f q.Carrier := rfl

/-- Structure morphism $f_q : X^q_S \longrightarrow S$ of
`PaperLib.AlgebraicGeometry.surjectionConfigSpace f q`. -/
@[expose] noncomputable def surjectionConfigHom {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) : surjectionConfigSpace f q ⟶ S :=
  relConfigHom f q.Carrier

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigHom`. -/
lemma surjectionConfigHom_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionConfigHom f q = relConfigHom f q.Carrier := rfl

/-- Block coordinate projection $\mathrm{pr}_c : X^q_S \longrightarrow X$ indexed by an equivalence
class $c \in I / {\sim_q}$. -/
@[expose] noncomputable def surjectionConfigBlockProj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) (c : q.Carrier) : surjectionConfigSpace f q ⟶ X :=
  relConfigProj f q.Carrier c

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigBlockProj`. -/
lemma surjectionConfigBlockProj_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (c : q.Carrier) :
    surjectionConfigBlockProj f q c = relConfigProj f q.Carrier c := rfl

/-- Every block projection `surjectionConfigBlockProj f q c` commutes with the structure
morphisms to $S$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigBlockProj_comp {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (c : q.Carrier) :
    surjectionConfigBlockProj f q c ≫ f = surjectionConfigHom f q :=
  relConfigProj_comp f q.Carrier c

/-- Marking coordinate projection $\mathrm{pr}_{q, i} : X^q_S \longrightarrow X$ evaluated at the
equivalence class $\pi_q(i) \in I / {\sim_q}$ of $i \in I$. -/
@[expose] noncomputable def surjectionConfigProj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) (i : I) : surjectionConfigSpace f q ⟶ X :=
  surjectionConfigBlockProj f q (q.proj i)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigProj`. -/
lemma surjectionConfigProj_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (i : I) :
    surjectionConfigProj f q i = surjectionConfigBlockProj f q (q.proj i) := rfl

/-- Every marking projection `surjectionConfigProj f q i` commutes with the structure morphisms
to $S$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigProj_comp {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (i : I) :
    surjectionConfigProj f q i ≫ f = surjectionConfigHom f q :=
  surjectionConfigBlockProj_comp f q (q.proj i)

/-- Equivalent markings under $q$ induce equal marking projections from $X^q_S$. -/
lemma surjectionConfigProj_eq_of_rel {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) {i₁ i₂ : I} (h : q.toSetoid i₁ i₂) :
    surjectionConfigProj f q i₁ = surjectionConfigProj f q i₂ := by
  rw [surjectionConfigProj_def, surjectionConfigProj_def, q.proj_eq_iff.mpr h]

/-- Universal lift $T \longrightarrow X^q_S$ from a base morphism $g : T \longrightarrow S$ and a
block-indexed family of $S$-morphisms $b_c : T \longrightarrow X$ ($c \in I / {\sim_q}$). -/
@[expose] noncomputable def surjectionConfigLift {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) (g : T ⟶ S) (b : q.Carrier → (T ⟶ X))
    (hb : ∀ c, b c ≫ f = g) : T ⟶ surjectionConfigSpace f q :=
  relConfigLift f g b hb

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigLift`. -/
lemma surjectionConfigLift_def {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (g : T ⟶ S) (b : q.Carrier → (T ⟶ X))
    (hb : ∀ c, b c ≫ f = g) :
    surjectionConfigLift f q g b hb = relConfigLift f g b hb := rfl

/-- Postcomposing `surjectionConfigLift f q g b hb` with block projection `c` recovers `b c`. -/
@[simp, grind =, reassoc]
lemma surjectionConfigLift_blockProj {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (g : T ⟶ S) (b : q.Carrier → (T ⟶ X))
    (hb : ∀ c, b c ≫ f = g) (c : q.Carrier) :
    surjectionConfigLift f q g b hb ≫ surjectionConfigBlockProj f q c = b c :=
  relConfigLift_proj f g b hb c

/-- Postcomposing `surjectionConfigLift f q g b hb` with marking projection `i` recovers
`b (q.proj i)`. -/
@[simp, grind =, reassoc]
lemma surjectionConfigLift_proj {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (g : T ⟶ S) (b : q.Carrier → (T ⟶ X))
    (hb : ∀ c, b c ≫ f = g) (i : I) :
    surjectionConfigLift f q g b hb ≫ surjectionConfigProj f q i = b (q.proj i) :=
  surjectionConfigLift_blockProj f q g b hb (q.proj i)

/-- Postcomposing `surjectionConfigLift f q g b hb` with `surjectionConfigHom f q` recovers `g`. -/
@[simp, grind =, reassoc]
lemma surjectionConfigLift_hom {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (g : T ⟶ S) (b : q.Carrier → (T ⟶ X))
    (hb : ∀ c, b c ≫ f = g) :
    surjectionConfigLift f q g b hb ≫ surjectionConfigHom f q = g :=
  relConfigLift_hom f g b hb

/-- Blockwise coordinate extensionality for morphisms into
`PaperLib.AlgebraicGeometry.surjectionConfigSpace f q`. -/
theorem surjectionConfigSpace_hom_ext_block {S X T : Scheme.{u}} {f : X ⟶ S} {I : Type*} [Finite I]
    {q : SurjectionQuotient I} {h₁ h₂ : T ⟶ surjectionConfigSpace f q}
    (hS : h₁ ≫ surjectionConfigHom f q = h₂ ≫ surjectionConfigHom f q)
    (hπ : ∀ c : q.Carrier,
      h₁ ≫ surjectionConfigBlockProj f q c = h₂ ≫ surjectionConfigBlockProj f q c) :
    h₁ = h₂ :=
  relConfigSpace_hom_ext hS hπ

/-- Marking-wise coordinate extensionality for morphisms into
`PaperLib.AlgebraicGeometry.surjectionConfigSpace f q`: two morphisms agreeing over $S$ and along
every marking projection `surjectionConfigProj f q i` are equal. -/
theorem surjectionConfigSpace_hom_ext {S X T : Scheme.{u}} {f : X ⟶ S} {I : Type*} [Finite I]
    {q : SurjectionQuotient I} {h₁ h₂ : T ⟶ surjectionConfigSpace f q}
    (hS : h₁ ≫ surjectionConfigHom f q = h₂ ≫ surjectionConfigHom f q)
    (hπ : ∀ i : I, h₁ ≫ surjectionConfigProj f q i = h₂ ≫ surjectionConfigProj f q i) :
    h₁ = h₂ := by
  refine surjectionConfigSpace_hom_ext_block hS fun c ↦ ?_
  obtain ⟨i, rfl⟩ := q.surjective_proj c
  exact hπ i

/-- When $f : X \longrightarrow S$ is separated, `surjectionConfigHom f q` is separated for every
$q \in Q(I)$. -/
instance instIsSeparatedSurjectionConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    IsSeparated (surjectionConfigHom f q) :=
  instIsSeparatedRelConfigHom f q.Carrier

/-- When $f : X \longrightarrow S$ is smooth, `surjectionConfigHom f q` is smooth for every
$q \in Q(I)$. -/
instance instSmoothSurjectionConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    Smooth (surjectionConfigHom f q) :=
  instSmoothRelConfigHom f q.Carrier

/-- When $f : X \longrightarrow S$ is proper, `surjectionConfigHom f q` is proper for every
$q \in Q(I)$. -/
instance instIsProperSurjectionConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    IsProper (surjectionConfigHom f q) :=
  instIsProperRelConfigHom f q.Carrier

/-- When $f : X \longrightarrow S$ is flat, `surjectionConfigHom f q` is flat for every
$q \in Q(I)$. -/
instance instFlatSurjectionConfigHom {S X : Scheme.{u}} (f : X ⟶ S) [Flat f]
    {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    Flat (surjectionConfigHom f q) :=
  instFlatRelConfigHom f q.Carrier

/-- When $f : X \longrightarrow S$ is locally of finite type, `surjectionConfigHom f q` is locally
of finite type for every $q \in Q(I)$. -/
instance instLocallyOfFiniteTypeSurjectionConfigHom {S X : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    LocallyOfFiniteType (surjectionConfigHom f q) :=
  instLocallyOfFiniteTypeRelConfigHom f q.Carrier

/-- Canonical $S$-isomorphism $X^\top_S \cong X^I_S$ induced by the bijection
$\pi_\top : I \xrightarrow{\sim} I / {\sim_\top}$. -/
@[expose] noncomputable def surjectionConfigTopIso {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
  [Finite I] :
    surjectionConfigSpace f (⊤ : SurjectionQuotient I) ≅ relConfigSpace f I :=
  relConfigEquivIso f (SurjectionQuotient.topCarrierEquiv I).symm

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigTopIso`. -/
lemma surjectionConfigTopIso_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    surjectionConfigTopIso f I =
      relConfigEquivIso f (SurjectionQuotient.topCarrierEquiv I).symm := rfl

/-- The forward morphism of `surjectionConfigTopIso f I` intertwines `relConfigProj` with
`surjectionConfigProj`. -/
@[simp, reassoc]
lemma surjectionConfigTopIso_hom_proj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I]
    (i : I) :
    (surjectionConfigTopIso f I).hom ≫ relConfigProj f I i =
      surjectionConfigProj f (⊤ : SurjectionQuotient I) i :=
  relConfigDiag_proj f (SurjectionQuotient.topCarrierEquiv I).symm i

/-- The forward morphism of `surjectionConfigTopIso f I` intertwines `relConfigHom` with
`surjectionConfigHom`. -/
@[simp, reassoc]
lemma surjectionConfigTopIso_hom_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    (surjectionConfigTopIso f I).hom ≫ relConfigHom f I =
      surjectionConfigHom f (⊤ : SurjectionQuotient I) :=
  relConfigDiag_hom f (SurjectionQuotient.topCarrierEquiv I).symm

/-- The inverse of `surjectionConfigTopIso f I` intertwines `surjectionConfigProj` with
`relConfigProj`. -/
@[simp, reassoc]
lemma surjectionConfigTopIso_inv_proj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I]
    (i : I) :
    (surjectionConfigTopIso f I).inv ≫ surjectionConfigProj f (⊤ : SurjectionQuotient I) i =
      relConfigProj f I i :=
  relConfigDiag_proj f (SurjectionQuotient.topCarrierEquiv I).symm.symm
    ((⊤ : SurjectionQuotient I).proj i)

/-- The inverse of `surjectionConfigTopIso f I` intertwines `surjectionConfigHom` with
`relConfigHom`. -/
@[simp, reassoc]
lemma surjectionConfigTopIso_inv_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    (surjectionConfigTopIso f I).inv ≫ surjectionConfigHom f (⊤ : SurjectionQuotient I) =
      relConfigHom f I :=
  relConfigDiag_hom f (SurjectionQuotient.topCarrierEquiv I).symm.symm

/-- Canonical $S$-isomorphism $X^\bot_S \cong X$ over a nonempty finite marking type $I$,
identifying the bottom configuration scheme with $X$ via its singleton quotient carrier. -/
@[expose] noncomputable def surjectionConfigBotIso {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Nonempty I] [Finite I] :
    surjectionConfigSpace f (⊥ : SurjectionQuotient I) ≅ X :=
  let uq : Unique (⊥ : SurjectionQuotient I).Carrier :=
    ⟨⟨(⊥ : SurjectionQuotient I).proj (Classical.arbitrary I)⟩, fun c ↦ Subsingleton.elim c _⟩
  @relConfigUniqueIso _ _ f (⊥ : SurjectionQuotient I).Carrier uq

/-- The forward morphism of `surjectionConfigBotIso f I` equals every marking projection
`surjectionConfigProj f ⊥ i`. -/
lemma surjectionConfigBotIso_hom_eq_proj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Nonempty I] [Finite I] (i : I) :
    (surjectionConfigBotIso f I).hom = surjectionConfigProj f (⊥ : SurjectionQuotient I) i := by
  change relConfigProj f (⊥ : SurjectionQuotient I).Carrier _ =
    surjectionConfigBlockProj f (⊥ : SurjectionQuotient I) ((⊥ : SurjectionQuotient I).proj i)
  rw [surjectionConfigBlockProj_def]
  exact congrArg (relConfigProj f (⊥ : SurjectionQuotient I).Carrier) (Subsingleton.elim _ _)

/-- Composing `(surjectionConfigBotIso f I).inv` with any marking projection gives `𝟙 X`. -/
@[simp, grind =, reassoc]
lemma surjectionConfigBotIso_inv_proj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Nonempty I] [Finite I] (i : I) :
    (surjectionConfigBotIso f I).inv ≫ surjectionConfigProj f (⊥ : SurjectionQuotient I) i =
      𝟙 X := by
  let uq : Unique (⊥ : SurjectionQuotient I).Carrier :=
    ⟨⟨(⊥ : SurjectionQuotient I).proj (Classical.arbitrary I)⟩, fun c ↦ Subsingleton.elim c _⟩
  exact @relConfigUniqueIso_inv_proj _ _ f (⊥ : SurjectionQuotient I).Carrier uq
    ((⊥ : SurjectionQuotient I).proj i)

/-- `surjectionConfigBotIso f I` commutes with the structure morphisms to $S$. -/
@[simp, reassoc]
lemma surjectionConfigBotIso_hom_comp {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Nonempty I] [Finite I] :
    (surjectionConfigBotIso f I).hom ≫ f = surjectionConfigHom f (⊥ : SurjectionQuotient I) := by
  let uq : Unique (⊥ : SurjectionQuotient I).Carrier :=
    ⟨⟨(⊥ : SurjectionQuotient I).proj (Classical.arbitrary I)⟩, fun c ↦ Subsingleton.elim c _⟩
  exact @relConfigUniqueIso_hom_comp _ _ f (⊥ : SurjectionQuotient I).Carrier uq

/-- Composing `(surjectionConfigBotIso f I).inv` with `surjectionConfigHom f ⊥` recovers $f$. -/
@[simp, reassoc]
lemma surjectionConfigBotIso_inv_hom {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Nonempty I] [Finite I] :
    (surjectionConfigBotIso f I).inv ≫ surjectionConfigHom f (⊥ : SurjectionQuotient I) = f := by
  let uq : Unique (⊥ : SurjectionQuotient I).Carrier :=
    ⟨⟨(⊥ : SurjectionQuotient I).proj (Classical.arbitrary I)⟩, fun c ↦ Subsingleton.elim c _⟩
  exact @relConfigUniqueIso_inv_hom _ _ f (⊥ : SurjectionQuotient I).Carrier uq

/-- Transition diagonal morphism $\Delta^{(q_1, q_2)} : X^{q_2}_S \longrightarrow X^{q_1}_S$
induced by a coarsening $q_2 \le q_1$ in `SurjectionQuotient` via
`PaperLib.AlgebraicGeometry.relConfigDiag f (q₁.factorMap h)`. -/
@[expose] noncomputable def surjectionConfigMap {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    surjectionConfigSpace f q₂ ⟶ surjectionConfigSpace f q₁ :=
  relConfigDiag f (q₁.factorMap h)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigMap`. -/
lemma surjectionConfigMap_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    surjectionConfigMap f h = relConfigDiag f (q₁.factorMap h) := rfl

/-- Postcomposing `surjectionConfigMap f h` with block projection `c₁` gives block projection
`q₁.factorMap h c₁`. -/
@[simp, grind =, reassoc]
lemma surjectionConfigMap_blockProj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) (c₁ : q₁.Carrier) :
    surjectionConfigMap f h ≫ surjectionConfigBlockProj f q₁ c₁ =
      surjectionConfigBlockProj f q₂ (q₁.factorMap h c₁) :=
  relConfigDiag_proj f (q₁.factorMap h) c₁

/-- Postcomposing `surjectionConfigMap f h` with the `i`-th marking projection of $X^{q_1}_S$ gives
the `i`-th marking projection of $X^{q_2}_S$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigMap_proj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) (i : I) :
    surjectionConfigMap f h ≫ surjectionConfigProj f q₁ i = surjectionConfigProj f q₂ i := by
  rw [surjectionConfigProj_def, surjectionConfigMap_blockProj, SurjectionQuotient.factorMap_proj,
    surjectionConfigProj_def]

/-- `surjectionConfigMap f h` is a morphism over $S$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigMap_hom {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    surjectionConfigMap f h ≫ surjectionConfigHom f q₁ = surjectionConfigHom f q₂ :=
  relConfigDiag_hom f (q₁.factorMap h)

/-- The transition diagonal for `le_refl q` is the identity morphism on $X^q_S$. -/
@[simp, grind =]
lemma surjectionConfigMap_refl {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionConfigMap f (le_refl q) = 𝟙 (surjectionConfigSpace f q) :=
  surjectionConfigSpace_hom_ext (by simp) fun i ↦ by simp

/-- Composition law for transition diagonals along a chain $q_3 \le q_2 \le q_1$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigMap_trans {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ q₃ : SurjectionQuotient I} (h₁₂ : q₂ ≤ q₁) (h₂₃ : q₃ ≤ q₂) :
    surjectionConfigMap f h₂₃ ≫ surjectionConfigMap f h₁₂ =
      surjectionConfigMap f (h₂₃.trans h₁₂) :=
  surjectionConfigSpace_hom_ext (by simp) fun i ↦ by simp

/-- Covariant functor $X^{(-)}_S : Q(I) \to \mathrm{Over}(S)$ sending each surjection quotient
$q \in Q(I)$ to $X^q_S$ and each coarsening $q_2 \le q_1$ to the transition diagonal
$\Delta^{(q_1, q_2)} : X^{q_2}_S \longrightarrow X^{q_1}_S$. -/
@[expose] noncomputable def surjectionConfigFunctor {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
  [Finite I] :
    SurjectionQuotient I ⥤ Over S where
  obj q := surjectionConfigOver f q
  map h := Over.homMk (surjectionConfigMap f (leOfHom h)) (surjectionConfigMap_hom f (leOfHom h))
  map_id q := Over.OverMorphism.ext (surjectionConfigMap_refl f q)
  map_comp h₁ h₂ := Over.OverMorphism.ext
    (surjectionConfigMap_trans f (leOfHom h₂) (leOfHom h₁)).symm

/-- Object action of `PaperLib.AlgebraicGeometry.surjectionConfigFunctor`. -/
@[simp, grind =]
lemma surjectionConfigFunctor_obj {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I]
    (q : SurjectionQuotient I) :
    (surjectionConfigFunctor f I).obj q = surjectionConfigOver f q := rfl

/-- Underlying scheme morphism of `surjectionConfigFunctor` on a morphism `h : q₂ ⟶ q₁`. -/
@[simp, grind =]
lemma surjectionConfigFunctor_map_left {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I]
    {q₂ q₁ : SurjectionQuotient I} (h : q₂ ⟶ q₁) :
    ((surjectionConfigFunctor f I).map h).left = surjectionConfigMap f (leOfHom h) := rfl

/-- Every transition diagonal `surjectionConfigMap f h` ($q_2 \le q_1$) is unconditionally a
monomorphism in `Scheme`. -/
instance instMonoSurjectionConfigMap {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    Mono (surjectionConfigMap f h) :=
  mono_relConfigDiag f (q₁.surjective_factorMap h)

/-- Over a separated morphism $f : X \longrightarrow S$, every coarsening $q_2 \le q_1$ in $Q(I)$
induces a closed immersion $\Delta^{(q_1, q_2)} : X^{q_2}_S \hookrightarrow X^{q_1}_S$. -/
theorem isClosedImmersion_surjectionConfigMap {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I : Type*} [Finite I] {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    IsClosedImmersion (surjectionConfigMap f h) :=
  isClosedImmersion_relConfigDiag f (q₁.surjective_factorMap h)

/-- Canonical diagonal morphism $\Delta^{(q)} : X^q_S \longrightarrow X^\top_S$ into the top
configuration power $X^\top_S$. -/
@[expose] noncomputable def surjectionDiagonal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionConfigSpace f q ⟶ surjectionConfigSpace f (⊤ : SurjectionQuotient I) :=
  surjectionConfigMap f le_top

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionDiagonal`. -/
lemma surjectionDiagonal_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionDiagonal f q = surjectionConfigMap f le_top := rfl

/-- Postcomposing `surjectionDiagonal f q` with the `i`-th marking projection of $X^\top_S$ gives
`surjectionConfigProj f q i`. -/
@[simp, grind =, reassoc]
lemma surjectionDiagonal_proj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (i : I) :
    surjectionDiagonal f q ≫ surjectionConfigProj f ⊤ i = surjectionConfigProj f q i :=
  surjectionConfigMap_proj f le_top i

/-- `surjectionDiagonal f q` is a morphism over $S$. -/
@[simp, grind =, reassoc]
lemma surjectionDiagonal_hom {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionDiagonal f q ≫ surjectionConfigHom f ⊤ = surjectionConfigHom f q :=
  surjectionConfigMap_hom f le_top

/-- The canonical diagonal of the top quotient $\top \in Q(I)$ is the identity morphism on
$X^\top_S$. -/
@[simp, grind =]
lemma surjectionDiagonal_top {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    surjectionDiagonal f (⊤ : SurjectionQuotient I) =
      𝟙 (surjectionConfigSpace f (⊤ : SurjectionQuotient I)) :=
  surjectionConfigMap_refl f ⊤

/-- Transition diagonals commute with the canonical diagonals into $X^\top_S$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigMap_surjectionDiagonal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    surjectionConfigMap f h ≫ surjectionDiagonal f q₁ = surjectionDiagonal f q₂ :=
  surjectionConfigMap_trans f le_top h

/-- `surjectionDiagonal f q` is unconditionally a monomorphism in `Scheme`. -/
instance instMonoSurjectionDiagonal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) : Mono (surjectionDiagonal f q) :=
  instMonoSurjectionConfigMap f le_top

/-- Over a separated morphism $f : X \longrightarrow S$, every canonical diagonal
`surjectionDiagonal f q` is a closed immersion $X^q_S \hookrightarrow X^\top_S$. -/
instance instIsClosedImmersionSurjectionDiagonal {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    IsClosedImmersion (surjectionDiagonal f q) :=
  isClosedImmersion_surjectionConfigMap f le_top

end SurjectionConfigPowers

/-! ### 2. Pullback Intersections, Ideal Sheaf Semilattice, and Ran Projections -/

section PullbackIdealsAndRan

/-- Coordinate tuple $(\mathrm{pr}_{\top, i} \circ t)_{i \in I} : I \to (T \longrightarrow X)$
associated to a morphism $t : T \longrightarrow X^\top_S$. -/
@[expose] noncomputable def surjectionTopTuple {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (t : T ⟶ surjectionConfigSpace f (⊤ : SurjectionQuotient I)) : I → (T ⟶ X) :=
  fun i ↦ t ≫ surjectionConfigProj f ⊤ i

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionTopTuple`. -/
lemma surjectionTopTuple_def {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (t : T ⟶ surjectionConfigSpace f (⊤ : SurjectionQuotient I)) :
    surjectionTopTuple f t = fun i ↦ t ≫ surjectionConfigProj f ⊤ i := rfl

/-- Evaluation of `surjectionTopTuple f t` at a marking `i : I`. -/
@[simp, grind =]
lemma surjectionTopTuple_apply {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (t : T ⟶ surjectionConfigSpace f (⊤ : SurjectionQuotient I)) (i : I) :
    surjectionTopTuple f t i = t ≫ surjectionConfigProj f ⊤ i := rfl

/-- Functor-of-points factorization characterization for `surjectionDiagonal`: a morphism
$t : T \longrightarrow X^\top_S$ factors through $\Delta^{(q)} : X^q_S \longrightarrow X^\top_S$
if and only if `surjectionTopTuple f t` belongs to `closedConfigDiag (T ⟶ X) q`. -/
theorem exists_factor_surjectionDiagonal_iff {S X T : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] (q : SurjectionQuotient I)
    (t : T ⟶ surjectionConfigSpace f (⊤ : SurjectionQuotient I)) :
    (∃ u : T ⟶ surjectionConfigSpace f q, u ≫ surjectionDiagonal f q = t) ↔
      surjectionTopTuple f t ∈ closedConfigDiag (T ⟶ X) q := by
  have hrelDiag :=
    exists_factor_relConfigDiag_iff f
      ((⊤ : SurjectionQuotient I).surjective_factorMap (le_top : q ≤ ⊤)) t
  change (∃ u : T ⟶ surjectionConfigSpace f q, u ≫ surjectionDiagonal f q = t) ↔
    ∀ c₁ c₂ : (⊤ : SurjectionQuotient I).Carrier,
      (⊤ : SurjectionQuotient I).factorMap (le_top : q ≤ ⊤) c₁ =
        (⊤ : SurjectionQuotient I).factorMap (le_top : q ≤ ⊤) c₂ →
      t ≫ surjectionConfigBlockProj f (⊤ : SurjectionQuotient I) c₁ =
        t ≫ surjectionConfigBlockProj f (⊤ : SurjectionQuotient I) c₂ at hrelDiag
  rw [hrelDiag, mem_closedConfigDiag_iff, SurjectionQuotient.le_iff_toSetoid_le,
    SurjectionQuotient.toSetoid_ofMap, Setoid.le_def]
  constructor
  · intro h i₁ i₂ hrel
    refine h ((⊤ : SurjectionQuotient I).proj i₁) ((⊤ : SurjectionQuotient I).proj i₂) ?_
    rw [SurjectionQuotient.factorMap_proj, SurjectionQuotient.factorMap_proj,
      q.proj_eq_iff.mpr hrel]
  · intro h c₁ c₂ hfac
    obtain ⟨i₁, rfl⟩ := (⊤ : SurjectionQuotient I).surjective_proj c₁
    obtain ⟨i₂, rfl⟩ := (⊤ : SurjectionQuotient I).surjective_proj c₂
    rw [SurjectionQuotient.factorMap_proj, SurjectionQuotient.factorMap_proj,
      q.proj_eq_iff] at hfac
    exact h hfac

private lemma exists_inf_lift {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q₁ q₂ : SurjectionQuotient I)
    (s : PullbackCone (surjectionDiagonal f q₁) (surjectionDiagonal f q₂)) :
    ∃ u : s.pt ⟶ surjectionConfigSpace f (q₁ ⊓ q₂),
      u ≫ surjectionDiagonal f (q₁ ⊓ q₂) = s.fst ≫ surjectionDiagonal f q₁ := by
  let t := s.fst ≫ surjectionDiagonal f q₁
  have ht₁ : surjectionTopTuple f t ∈ closedConfigDiag (s.pt ⟶ X) q₁ :=
    (exists_factor_surjectionDiagonal_iff f q₁ t).mp ⟨s.fst, rfl⟩
  have ht₂ : surjectionTopTuple f t ∈ closedConfigDiag (s.pt ⟶ X) q₂ :=
    (exists_factor_surjectionDiagonal_iff f q₂ t).mp ⟨s.snd, s.condition.symm⟩
  have ht_inf : surjectionTopTuple f t ∈ closedConfigDiag (s.pt ⟶ X) (q₁ ⊓ q₂) := by
    rw [closedConfigDiag_inf]
    exact ⟨ht₁, ht₂⟩
  exact (exists_factor_surjectionDiagonal_iff f (q₁ ⊓ q₂) t).mpr ht_inf

/-- Categorical pullback intersection law: for every morphism $f : X \longrightarrow S$ and all
$q_1, q_2 \in Q(I)$, $X^{q_1 \sqcap q_2}_S$ is the categorical pullback in `Scheme` of
$\Delta^{(q_1)} : X^{q_1}_S \longrightarrow X^\top_S$ and
$\Delta^{(q_2)} : X^{q_2}_S \longrightarrow X^\top_S$. -/
theorem isPullback_surjectionConfigMap_inf {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] (q₁ q₂ : SurjectionQuotient I) :
    IsPullback
      (surjectionConfigMap f (inf_le_left : q₁ ⊓ q₂ ≤ q₁))
      (surjectionConfigMap f (inf_le_right : q₁ ⊓ q₂ ≤ q₂))
      (surjectionDiagonal f q₁)
      (surjectionDiagonal f q₂) := by
  refine ⟨⟨by rw [surjectionConfigMap_surjectionDiagonal, surjectionConfigMap_surjectionDiagonal]⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ (exists_inf_lift f q₁ q₂ s).choose) ?_ ?_ ?_⟩⟩
  · intro s
    apply (cancel_mono (surjectionDiagonal f q₁)).mp
    rw [Category.assoc, surjectionConfigMap_surjectionDiagonal]
    exact (exists_inf_lift f q₁ q₂ s).choose_spec
  · intro s
    apply (cancel_mono (surjectionDiagonal f q₂)).mp
    rw [Category.assoc, surjectionConfigMap_surjectionDiagonal,
      (exists_inf_lift f q₁ q₂ s).choose_spec, s.condition]
  · intro s m hm₁ _
    apply (cancel_mono (surjectionConfigMap f (inf_le_left : q₁ ⊓ q₂ ≤ q₁))).mp
    rw [hm₁]
    apply (cancel_mono (surjectionDiagonal f q₁)).mp
    rw [Category.assoc, surjectionConfigMap_surjectionDiagonal,
      (exists_inf_lift f q₁ q₂ s).choose_spec]

/-- Quasi-coherent diagonal ideal sheaf $\mathcal{I}_q := \ker(\Delta^{(q)})$ on $X^\top_S$
associated to a surjection quotient $q \in Q(I)$. -/
@[expose] noncomputable def surjectionDiagIdeal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) :
    (surjectionConfigSpace f (⊤ : SurjectionQuotient I)).IdealSheafData :=
  (surjectionDiagonal f q).ker

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionDiagIdeal`. -/
lemma surjectionDiagIdeal_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) :
    surjectionDiagIdeal f q = (surjectionDiagonal f q).ker := rfl

/-- The diagonal ideal sheaf of the top quotient $\top \in Q(I)$ is $\bot$. -/
@[simp, grind =]
theorem surjectionDiagIdeal_top {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    surjectionDiagIdeal f (⊤ : SurjectionQuotient I) = ⊥ := by
  let Y := surjectionConfigSpace f (⊤ : SurjectionQuotient I)
  rw [surjectionDiagIdeal_def, surjectionDiagonal_top]
  refine eq_bot_iff.mpr ?_
  have hle := Scheme.Hom.le_ker_comp (⊥ : Y.IdealSheafData).subschemeι (𝟙 Y)
  rwa [Category.comp_id, Scheme.IdealSheafData.ker_subschemeι] at hle

/-- Antitone monotonicity of `surjectionDiagIdeal`: $q_2 \le q_1$ implies
$\mathcal{I}_{q_1} \le \mathcal{I}_{q_2}$. -/
theorem surjectionDiagIdeal_anti {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    surjectionDiagIdeal f q₁ ≤ surjectionDiagIdeal f q₂ := by
  rw [surjectionDiagIdeal_def, surjectionDiagIdeal_def,
    ← surjectionConfigMap_surjectionDiagonal f h]
  exact Scheme.Hom.le_ker_comp (surjectionConfigMap f h) (surjectionDiagonal f q₁)

/-- Over a separated morphism $f : X \longrightarrow S$, `surjectionDiagIdeal` carries infima in
$Q(I)$ to suprema of ideal sheaves:
$\mathcal{I}_{q_1 \sqcap q_2} = \mathcal{I}_{q_1} \sqcup \mathcal{I}_{q_2}$. -/
@[simp]
theorem surjectionDiagIdeal_inf {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I : Type*} [Finite I] (q₁ q₂ : SurjectionQuotient I) :
    surjectionDiagIdeal f (q₁ ⊓ q₂) = surjectionDiagIdeal f q₁ ⊔ surjectionDiagIdeal f q₂ := by
  refine le_antisymm ?_ (sup_le (surjectionDiagIdeal_anti f inf_le_left)
    (surjectionDiagIdeal_anti f inf_le_right))
  let J := surjectionDiagIdeal f q₁ ⊔ surjectionDiagIdeal f q₂
  have hJ₁ : (surjectionDiagonal f q₁).ker ≤ J.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← surjectionDiagIdeal_def]
    exact le_sup_left
  have hJ₂ : (surjectionDiagonal f q₂).ker ≤ J.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← surjectionDiagIdeal_def]
    exact le_sup_right
  let v₁ := IsClosedImmersion.lift (surjectionDiagonal f q₁) J.subschemeι hJ₁
  let v₂ := IsClosedImmersion.lift (surjectionDiagonal f q₂) J.subschemeι hJ₂
  have hv₁ : v₁ ≫ surjectionDiagonal f q₁ = J.subschemeι :=
    IsClosedImmersion.lift_fac (surjectionDiagonal f q₁) J.subschemeι hJ₁
  have hv₂ : v₂ ≫ surjectionDiagonal f q₂ = J.subschemeι :=
    IsClosedImmersion.lift_fac (surjectionDiagonal f q₂) J.subschemeι hJ₂
  let pb := isPullback_surjectionConfigMap_inf f q₁ q₂
  let w := pb.lift v₁ v₂ (hv₁.trans hv₂.symm)
  have hw_diag : w ≫ surjectionDiagonal f (q₁ ⊓ q₂) = J.subschemeι := by
    rw [← surjectionConfigMap_surjectionDiagonal f (inf_le_left : q₁ ⊓ q₂ ≤ q₁),
      ← Category.assoc, pb.lift_fst, hv₁]
  have hle := Scheme.Hom.le_ker_comp w (surjectionDiagonal f (q₁ ⊓ q₂))
  rwa [hw_diag, Scheme.IdealSheafData.ker_subschemeι, ← surjectionDiagIdeal_def] at hle

/-- Pointwise $I$-tuple $(\mathrm{pr}_{q, i}(z))_{i \in I} : I \to X$ associated to a scheme point
$z \in X^q_S$. -/
@[expose] noncomputable def surjectionPointConfig {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
  [Finite I]
    (q : SurjectionQuotient I) (z : surjectionConfigSpace f q) : I → X :=
  fun i ↦ surjectionConfigProj f q i z

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionPointConfig`. -/
lemma surjectionPointConfig_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (z : surjectionConfigSpace f q) :
    surjectionPointConfig f q z = fun i ↦ surjectionConfigProj f q i z := rfl

/-- Evaluation of `surjectionPointConfig f q z` at a marking `i : I`. -/
@[simp, grind =]
lemma surjectionPointConfig_apply {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (q : SurjectionQuotient I) (z : surjectionConfigSpace f q) (i : I) :
    surjectionPointConfig f q z i = surjectionConfigProj f q i z := rfl

/-- For every scheme point $z \in X^q_S$, its pointwise tuple `surjectionPointConfig f q z` lies in
the set-theoretic closed diagonal `closedConfigDiag X q`. -/
theorem surjectionPointConfig_mem_closedConfigDiag {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] (q : SurjectionQuotient I) (z : surjectionConfigSpace f q) :
    surjectionPointConfig f q z ∈ closedConfigDiag X q := by
  rw [mem_closedConfigDiag_iff, SurjectionQuotient.le_iff_toSetoid_le,
    SurjectionQuotient.toSetoid_ofMap, Setoid.le_def]
  intro i₁ i₂ hrel
  simp only [Setoid.ker_def, surjectionPointConfig_apply]
  rw [surjectionConfigProj_eq_of_rel f q hrel]

/-- Pointwise tuples are preserved along transition diagonals `surjectionConfigMap f h`. -/
@[simp, grind =]
lemma surjectionPointConfig_map {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) (z : surjectionConfigSpace f q₂) :
    surjectionPointConfig f q₁ (surjectionConfigMap f h z) = surjectionPointConfig f q₂ z := by
  ext i
  rw [surjectionPointConfig_apply, ← Scheme.Hom.comp_apply, surjectionConfigMap_proj,
    surjectionPointConfig_apply]

/-- Ran-space point projection $\rho_q : X^q_S \to \mathrm{Ran}(X)$ for nonempty finite $I$,
sending $z \in X^q_S$ to $\{\mathrm{pr}_{q, i}(z) \mid i \in I\} \in \mathrm{Ran}(X)$. -/
@[expose] noncomputable def surjectionPointToRan {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Nonempty I] [Finite I] (q : SurjectionQuotient I) (z : surjectionConfigSpace f q) :
    RanSpace X :=
  configToRan (surjectionPointConfig f q z)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionPointToRan`. -/
lemma surjectionPointToRan_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Nonempty I] [Finite I] (q : SurjectionQuotient I) (z : surjectionConfigSpace f q) :
    surjectionPointToRan f q z = configToRan (surjectionPointConfig f q z) := rfl

/-- Invariance of `surjectionPointToRan` along all transition diagonals
$\Delta^{(q_1, q_2)} : X^{q_2}_S \longrightarrow X^{q_1}_S$ ($q_2 \le q_1$). -/
@[simp, grind =]
theorem surjectionPointToRan_map {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Nonempty I] [Finite I] {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁)
    (z : surjectionConfigSpace f q₂) :
    surjectionPointToRan f q₁ (surjectionConfigMap f h z) = surjectionPointToRan f q₂ z := by
  rw [surjectionPointToRan_def, surjectionPointConfig_map, surjectionPointToRan_def]

/-- Covariant pushforward $g^q_S : X^q_S \longrightarrow Y^q_S$ of surjection configuration schemes
induced by an $S$-morphism $g : X \longrightarrow Y$ satisfying $g \gg f_Y = f_X$. -/
@[expose] noncomputable def surjectionConfigBaseMap {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    surjectionConfigSpace fX q ⟶ surjectionConfigSpace fY q :=
  surjectionConfigLift fY q (surjectionConfigHom fX q)
    (fun c ↦ surjectionConfigBlockProj fX q c ≫ g)
    (fun c ↦ by rw [Category.assoc, hg, surjectionConfigBlockProj_comp])

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.surjectionConfigBaseMap`. -/
lemma surjectionConfigBaseMap_def {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    surjectionConfigBaseMap g hg q =
      surjectionConfigLift fY q (surjectionConfigHom fX q)
        (fun c ↦ surjectionConfigBlockProj fX q c ≫ g)
        (fun c ↦ by rw [Category.assoc, hg, surjectionConfigBlockProj_comp]) := rfl

/-- `surjectionConfigBaseMap g hg q` intertwines block projections with $g$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigBaseMap_blockProj {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) {I : Type*} [Finite I] (q : SurjectionQuotient I)
    (c : q.Carrier) :
    surjectionConfigBaseMap g hg q ≫ surjectionConfigBlockProj fY q c =
      surjectionConfigBlockProj fX q c ≫ g :=
  surjectionConfigLift_blockProj fY q _ _ _ c

/-- `surjectionConfigBaseMap g hg q` intertwines marking projections with $g$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigBaseMap_proj {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) {I : Type*} [Finite I] (q : SurjectionQuotient I) (i : I) :
    surjectionConfigBaseMap g hg q ≫ surjectionConfigProj fY q i =
      surjectionConfigProj fX q i ≫ g :=
  surjectionConfigBaseMap_blockProj g hg q (q.proj i)

/-- `surjectionConfigBaseMap g hg q` is a morphism over $S$. -/
@[simp, grind =, reassoc]
lemma surjectionConfigBaseMap_hom {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) {I : Type*} [Finite I] (q : SurjectionQuotient I) :
    surjectionConfigBaseMap g hg q ≫ surjectionConfigHom fY q = surjectionConfigHom fX q :=
  surjectionConfigLift_hom fY q _ _ _

/-- Naturality of `surjectionPointToRan` under `RanSpace.map` along any morphism of schemes
$g : X \longrightarrow Y$. -/
theorem map_surjectionPointToRan {S X Y : Scheme.{u}} (f : X ⟶ S) (g : X ⟶ Y)
    {I : Type*} [Nonempty I] [Finite I] (q : SurjectionQuotient I)
    (z : surjectionConfigSpace f q) :
    (surjectionPointToRan f q z).map g = configToRan (g ∘ surjectionPointConfig f q z) := by
  rw [surjectionPointToRan_def, map_configToRan]

/-- Equivariance of `surjectionPointToRan` with `surjectionConfigBaseMap` along any $S$-morphism
$g : X \longrightarrow Y$: $\mathrm{Ran}(g)(\rho_{X, q}(z)) = \rho_{Y, q}(g^q_S(z))$. -/
theorem map_surjectionPointToRan_baseMap {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (g : X ⟶ Y) (hg : g ≫ fY = fX) {I : Type*} [Nonempty I] [Finite I]
    (q : SurjectionQuotient I) (z : surjectionConfigSpace fX q) :
    (surjectionPointToRan fX q z).map g =
      surjectionPointToRan fY q (surjectionConfigBaseMap g hg q z) := by
  rw [map_surjectionPointToRan, surjectionPointToRan_def]
  congr 1
  ext i
  rw [Function.comp_apply, surjectionPointConfig_apply, surjectionPointConfig_apply,
    ← Scheme.Hom.comp_apply, ← surjectionConfigBaseMap_proj g hg q i, Scheme.Hom.comp_apply]

end PullbackIdealsAndRan

/-! ### 3. Projective Line Hierarchy over a Field -/

section ProjectiveLineHierarchy

/-- $K$-rational chart section $\sigma_c : \mathrm{Spec}(K) \longrightarrow \mathbb{P}^1_K$ over a
field $K$, obtained by composing the evaluation section at $c \in K$ with the zeroth standard
affine chart open immersion `TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι K 0`. -/
@[expose] noncomputable def projectiveLineChartPoint (K : Type u) [Field K] (c : K) :
    Spec (.of K) ⟶ TauCeti.AlgebraicGeometry.projectiveLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι K 0

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projectiveLineChartPoint`. -/
lemma projectiveLineChartPoint_def (K : Type u) [Field K] (c : K) :
    projectiveLineChartPoint K c =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫
        TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι K 0 := rfl

/-- Every $K$-rational chart point `projectiveLineChartPoint K c` is a section of
$\mathbb{P}^1_K \longrightarrow \mathrm{Spec}(K)$. -/
@[simp, grind =, reassoc]
lemma projectiveLineChartPoint_over (K : Type u) [Field K] (c : K) :
    projectiveLineChartPoint K c ≫
      (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  rw [projectiveLineChartPoint_def, Category.assoc,
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over, ← Spec.map_comp,
    ← Spec.map_id (.of K)]
  congr 1
  ext x
  exact Polynomial.eval_C

/-- Distinct scalars $c_1 \neq c_2$ in a field $K$ determine distinct $K$-rational chart sections
$\sigma_{c_1} \neq \sigma_{c_2} : \mathrm{Spec}(K) \longrightarrow \mathbb{P}^1_K$. -/
theorem projectiveLineChartPoint_ne_of_ne (K : Type u) [Field K] {c₁ c₂ : K} (h : c₁ ≠ c₂) :
    projectiveLineChartPoint K c₁ ≠ projectiveLineChartPoint K c₂ := by
  intro heq
  rw [projectiveLineChartPoint_def, projectiveLineChartPoint_def] at heq
  have heq' :
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c₁)) =
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c₂)) :=
    (cancel_mono (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι K 0)).mp heq
  have hx := ConcreteCategory.congr_hom (Spec.map_injective heq') Polynomial.X
  change Polynomial.eval c₁ Polynomial.X = Polynomial.eval c₂ Polynomial.X at hx
  rw [Polynomial.eval_X, Polynomial.eval_X] at hx
  exact h hx

/-- Ordered triple section
$t_c : \mathrm{Spec}(K) \longrightarrow (\mathbb{P}^1_K)^\top_{\mathrm{Spec}(K)}$ on
$I = \mathrm{Fin}\,3$ over a field $K$, characterized over $\mathrm{Spec}(K)$ by
$\mathrm{pr}_{\top, i} \circ t_c = \sigma_{c_i}$. -/
@[expose] noncomputable def projectiveLineTripleSection (K : Type u) [Field K] (c : Fin 3 → K) :
    Spec (.of K) ⟶
      surjectionConfigSpace (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (⊤ : SurjectionQuotient (Fin 3)) :=
  surjectionConfigLift (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
    (⊤ : SurjectionQuotient (Fin 3)) (𝟙 (Spec (.of K)))
    (fun b ↦ projectiveLineChartPoint K (c (SurjectionQuotient.topCarrierEquiv (Fin 3) b)))
    (fun b ↦ projectiveLineChartPoint_over K (c (SurjectionQuotient.topCarrierEquiv (Fin 3) b)))

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projectiveLineTripleSection`. -/
lemma projectiveLineTripleSection_def (K : Type u) [Field K] (c : Fin 3 → K) :
    projectiveLineTripleSection K c =
      surjectionConfigLift (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (⊤ : SurjectionQuotient (Fin 3)) (𝟙 (Spec (.of K)))
        (fun b ↦ projectiveLineChartPoint K (c (SurjectionQuotient.topCarrierEquiv (Fin 3) b)))
        (fun b ↦ projectiveLineChartPoint_over K
          (c (SurjectionQuotient.topCarrierEquiv (Fin 3) b))) := rfl

/-- Postcomposing `projectiveLineTripleSection K c` with the `i`-th marking projection gives
`projectiveLineChartPoint K (c i)`. -/
@[simp, grind =, reassoc]
lemma projectiveLineTripleSection_proj (K : Type u) [Field K] (c : Fin 3 → K) (i : Fin 3) :
    projectiveLineTripleSection K c ≫
      surjectionConfigProj (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (⊤ : SurjectionQuotient (Fin 3)) i =
        projectiveLineChartPoint K (c i) := by
  rw [projectiveLineTripleSection_def, surjectionConfigLift_proj,
    SurjectionQuotient.topCarrierEquiv_proj]

/-- `projectiveLineTripleSection K c` is a section of `surjectionConfigHom` over
$\mathrm{Spec}(K)$. -/
@[simp, grind =, reassoc]
lemma projectiveLineTripleSection_hom (K : Type u) [Field K] (c : Fin 3 → K) :
    projectiveLineTripleSection K c ≫
      surjectionConfigHom (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (⊤ : SurjectionQuotient (Fin 3)) =
        𝟙 (Spec (.of K)) :=
  surjectionConfigLift_hom _ _ _ _ _

/-- Over any field $K$, the two-block surjection diagonal ideal sheaf $\mathcal{I}_{[0, 0, 1]}$ on
$(\mathbb{P}^1_K)^\top_{\mathrm{Spec}(K)}$ satisfies $\bot < \mathcal{I}_{[0, 0, 1]}$, witnessed by
the triple section $(0, 1, 1)$. -/
theorem bot_lt_surjectionDiagIdeal_fin3TwoBlockQuotient_projectiveLine (K : Type u) [Field K] :
    (⊥ : (surjectionConfigSpace
      (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
      (⊤ : SurjectionQuotient (Fin 3))).IdealSheafData) <
      surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        fin3TwoBlockQuotient := by
  let f := (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
  refine lt_of_le_of_ne bot_le fun heq ↦ ?_
  let t := projectiveLineTripleSection K ![0, 1, 1]
  have hnot : ¬ ∃ u, u ≫ surjectionDiagonal f fin3TwoBlockQuotient = t := by
    rw [exists_factor_surjectionDiagonal_iff, mem_closedConfigDiag_iff,
      fin3TwoBlockQuotient_def, SurjectionQuotient.ofMap_le_ofMap_iff_imp]
    intro hall
    have h01 := hall 0 1 rfl
    simp only [t, f, surjectionTopTuple_apply, projectiveLineTripleSection_proj] at h01
    exact projectiveLineChartPoint_ne_of_ne K zero_ne_one h01
  have hle : (surjectionDiagonal f fin3TwoBlockQuotient).ker ≤ t.ker := by
    rw [← surjectionDiagIdeal_def, ← heq]
    exact bot_le
  exact hnot ⟨IsClosedImmersion.lift _ _ hle, IsClosedImmersion.lift_fac _ _ hle⟩

/-- Over any field $K$, the strict coarsening $\bot < [0, 0, 1]$ in $Q(\mathrm{Fin}\,3)$ induces the
strict diagonal ideal-sheaf inclusion $\mathcal{I}_{[0, 0, 1]} < \mathcal{I}_\bot$ on
$(\mathbb{P}^1_K)^\top_{\mathrm{Spec}(K)}$, witnessed by the triple section $(0, 0, 1)$. -/
theorem surjectionDiagIdeal_fin3TwoBlockQuotient_lt_bot_projectiveLine (K : Type u) [Field K] :
    surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
      fin3TwoBlockQuotient <
      surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (⊥ : SurjectionQuotient (Fin 3)) := by
  let f := (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
  refine lt_of_le_of_ne (surjectionDiagIdeal_anti f bot_le) fun heq ↦ ?_
  let t := projectiveLineTripleSection K ![0, 0, 1]
  have hfac : ∃ u, u ≫ surjectionDiagonal f fin3TwoBlockQuotient = t := by
    rw [exists_factor_surjectionDiagonal_iff, mem_closedConfigDiag_iff,
      fin3TwoBlockQuotient_def, SurjectionQuotient.ofMap_le_ofMap_iff_imp]
    intro i₁ i₂ hrel
    simp only [t, f, surjectionTopTuple_apply, projectiveLineTripleSection_proj]
    have hc : (![0, 0, 1] : Fin 3 → K) i₁ = (![0, 0, 1] : Fin 3 → K) i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hrel ⊢
    rw [hc]
  obtain ⟨u, hu⟩ := hfac
  have hle₁ : surjectionDiagIdeal f fin3TwoBlockQuotient ≤ t.ker := by
    rw [surjectionDiagIdeal_def, ← hu]
    exact Scheme.Hom.le_ker_comp u _
  have hnot : ¬ ∃ u, u ≫ surjectionDiagonal f (⊥ : SurjectionQuotient (Fin 3)) = t := by
    rw [exists_factor_surjectionDiagonal_iff, mem_closedConfigDiag_iff,
      SurjectionQuotient.le_iff_toSetoid_le, SurjectionQuotient.toSetoid_ofMap, Setoid.le_def]
    intro hall
    have h02 : surjectionTopTuple f t 0 = surjectionTopTuple f t 2 :=
      hall ((SurjectionQuotient.toSetoid_bot_rel 0 2).mpr trivial)
    simp only [t, f, surjectionTopTuple_apply, projectiveLineTripleSection_proj] at h02
    exact projectiveLineChartPoint_ne_of_ne K zero_ne_one h02
  have hle₂ : (surjectionDiagonal f (⊥ : SurjectionQuotient (Fin 3))).ker ≤ t.ker := by
    rw [← surjectionDiagIdeal_def, ← heq]
    exact hle₁
  exact hnot ⟨IsClosedImmersion.lift _ _ hle₂, IsClosedImmersion.lift_fac _ _ hle₂⟩

/-- Over any field $K$, the small diagonal ideal sheaf $\mathcal{I}_\bot$ on
$(\mathbb{P}^1_K)^\top_{\mathrm{Spec}(K)}$ satisfies $\mathcal{I}_\bot < \top$, witnessed by the
diagonal triple section $(0, 0, 0)$. -/
theorem surjectionDiagIdeal_bot_lt_top_projectiveLine (K : Type u) [Field K] :
    surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
      (⊥ : SurjectionQuotient (Fin 3)) < ⊤ := by
  let f := (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
  refine lt_of_le_of_ne le_top ?_
  let t := projectiveLineTripleSection K ![0, 0, 0]
  have hfac : ∃ u, u ≫ surjectionDiagonal f (⊥ : SurjectionQuotient (Fin 3)) = t := by
    rw [exists_factor_surjectionDiagonal_iff, mem_closedConfigDiag_iff,
      SurjectionQuotient.le_iff_toSetoid_le, SurjectionQuotient.toSetoid_ofMap, Setoid.le_def]
    intro i₁ i₂ _
    simp only [Setoid.ker_def, t, f, surjectionTopTuple_apply, projectiveLineTripleSection_proj]
    have hc : (![0, 0, 0] : Fin 3 → K) i₁ = (![0, 0, 0] : Fin 3 → K) i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> rfl
    rw [hc]
  obtain ⟨u, _⟩ := hfac
  rw [surjectionDiagIdeal_def]
  exact fun htop ↦
    ((Scheme.Hom.ker_eq_top_iff_isEmpty _).mp htop).false (u (Nonempty.some inferInstance))

/-- On $(\mathbb{P}^1_K)^\top_{\mathrm{Spec}(K)}$ over any field $K$, the supremum of the two
incomparable two-block diagonal ideal sheaves $\mathcal{I}_{[0, 0, 1]}$ and
$\mathcal{I}_{[1, 0, 0]}$ equals the small diagonal ideal sheaf $\mathcal{I}_\bot$. -/
theorem surjectionDiagIdeal_twoBlock_sup_eq_bot_ideal_projectiveLine (K : Type u) [Field K] :
    surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
      fin3TwoBlockQuotient ⊔
      surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        fin3TwoBlockQuotient₁₂ =
      surjectionDiagIdeal (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (⊥ : SurjectionQuotient (Fin 3)) := by
  rw [← surjectionDiagIdeal_inf]
  have hinf : fin3TwoBlockQuotient ⊓ fin3TwoBlockQuotient₁₂ = (⊥ : SurjectionQuotient (Fin 3)) := by
    refine eq_bot_iff.mpr ?_
    rw [SurjectionQuotient.le_iff_toSetoid_le, SurjectionQuotient.toSetoid_inf, Setoid.le_def]
    intro i j _
    have h01 : (fin3TwoBlockQuotient ⊓ fin3TwoBlockQuotient₁₂).toSetoid 0 1 := by
      rw [SurjectionQuotient.toSetoid_inf]
      exact (le_sup_left : fin3TwoBlockQuotient.toSetoid ≤ _)
        (by rw [fin3TwoBlockQuotient_def]; simp)
    have h12 : (fin3TwoBlockQuotient ⊓ fin3TwoBlockQuotient₁₂).toSetoid 1 2 := by
      rw [SurjectionQuotient.toSetoid_inf]
      exact (le_sup_right : fin3TwoBlockQuotient₁₂.toSetoid ≤ _)
        (by rw [fin3TwoBlockQuotient₁₂_def]; simp)
    rw [← SurjectionQuotient.toSetoid_inf]
    let r := (fin3TwoBlockQuotient ⊓ fin3TwoBlockQuotient₁₂).toSetoid
    have h02 : r 0 2 := r.trans' h01 h12
    fin_cases i <;> fin_cases j
    · exact r.refl' 0
    · exact h01
    · exact h02
    · exact r.symm' h01
    · exact r.refl' 1
    · exact h12
    · exact r.symm' h02
    · exact r.symm' h12
    · exact r.refl' 2
  rw [hinf]

end ProjectiveLineHierarchy

end PaperLib.AlgebraicGeometry
