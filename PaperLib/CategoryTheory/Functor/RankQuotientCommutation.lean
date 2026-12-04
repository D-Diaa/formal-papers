module

public import PaperLib.CategoryTheory.Functor.BoundedRankAdjunction
public import PaperLib.CategoryTheory.Functor.ProfiniteLinearization
public import PaperLib.CategoryTheory.Functor.RankTower

/-!
# Analytic Rank Preservation, Bounded-Rank Quotient Commutation, and Essential-Image Closure

Building on `PaperLib.CategoryTheory.Functor.BoundedRankAdjunction`,
`PaperLib.CategoryTheory.Functor.ProfiniteLinearization`, and
`PaperLib.CategoryTheory.Functor.RankTower`, this module completes the bridge and commutation
theorems for the bounded-rank profinite presheaf filtration $\beta\langle n\rangle$ ($n \in
\mathbb{N}_\infty$) over a field $\mathbb{F}$:

1. **Analytic preservation and restricted rank endofunctors**: over any field $\mathbb{F}$, both
   $\beta\langle n\rangle$ on `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite` and the dual covariant coreflection
   $\alpha\langle n\rangle^{\mathrm{prof}}$ on `FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ` preserve analyticity,
   inducing restricted endofunctors `CategoryTheory.rankAnalyticProfinitePresheafQuotient` on
   $\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ and
   `CategoryTheory.rankAnalyticProfiniteCoPresheafCoreflection` on $\mathcal{G}_\omega(\mathbb{F})$
   intertwined with the ambient functors along the full-subcategory inclusions.
2. **Commutation of restriction and balanced coend induction with bounded-rank quotients**:
   - Over any field $\mathbb{F}$, `CategoryTheory.boundedRankRestrictionQuotientIso` establishes
     $e_d \circ \beta\langle n\rangle \cong \beta_d\langle n\rangle \circ e_d$ commuting with the
     canonical quotient projections.
   - Over a finite field $\mathbb{F}$, `CategoryTheory.boundedRankInductionQuotientIso` establishes
     $i_d \circ \beta_d\langle n\rangle \cong \beta\langle n\rangle \circ i_d$ commuting with
     $i_d(\pi_d\langle n\rangle_S)$ and $\pi\langle n\rangle_{i_d S}$, so whenever
     $(d : \mathbb{N}_\infty) \le n$ every induced presheaf $i_d S$ is
     $\mathcal{D}_{\le n}(\mathbb{F})$-separated and $\pi\langle n\rangle_{i_d S}$ is an
     isomorphism (`CategoryTheory.boundedRankInductionQuotientIsoOfLE`).
3. **Essential-image closure under rank quotients**: over a finite field $\mathbb{F}$, the counit
   $\varepsilon : i_d \circ e_d \Rightarrow \mathrm{Id}$ of `CategoryTheory.boundedRankAdjunction`
   is an isomorphism on every induced object $i_d S$, and if $\varepsilon_G : i_d(e_d G) \to G$ is
   an isomorphism (equivalently, $G$ lies in the essential image of $i_d$), then
   $\varepsilon_{\beta\langle n\rangle G}$ is an isomorphism for every $n \in \mathbb{N}_\infty$ and
   $\pi\langle n\rangle_G : G \to \beta\langle n\rangle G$ is an isomorphism whenever
   $(d : \mathbb{N}_\infty) \le n$.

## Main declarations

- `CategoryTheory.IsAnalyticProfinitePresheaf.rankQuotient`,
  `CategoryTheory.IsAnalyticProfiniteCoPresheaf.rankCoreflection`,
  `CategoryTheory.rankAnalyticProfinitePresheafQuotient`,
  `CategoryTheory.rankAnalyticProfinitePresheafQuotientLiftIso`,
  `CategoryTheory.rankAnalyticProfiniteCoPresheafCoreflection`,
  `CategoryTheory.rankAnalyticProfiniteCoPresheafCoreflectionLiftIso`:
  preservation of analytic profinite presheaves and copresheaves under $\beta\langle n\rangle$ and
  $\alpha\langle n\rangle^{\mathrm{prof}}$, together with the restricted endofunctors on
  $\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ and $\mathcal{G}_\omega(\mathbb{F})$.
- `CategoryTheory.boundedRankRestrictionQuotientInvApp`,
  `CategoryTheory.boundedRankRestrictionQuotientIso`,
  `CategoryTheory.whiskerRight_pi_comp_boundedRankRestrictionQuotientIso_hom`:
  natural isomorphism $e_d \circ \beta\langle n\rangle \cong \beta_d\langle n\rangle \circ e_d$ over
  any field $\mathbb{F}$ and whiskered projection compatibility.
- `CategoryTheory.boundedRankInductionQuotientAuxIso`,
  `CategoryTheory.boundedRankInductionQuotientHomApp`,
  `CategoryTheory.boundedRankInductionQuotientIso`,
  `CategoryTheory.boundedRankInduction_map_pi_comp_quotientIso_hom`,
  `CategoryTheory.whiskerRight_pi_comp_boundedRankInductionQuotientIso_hom`,
  `CategoryTheory.isIso_rankProfinitePresheafQuotientPi_boundedRankInduction`,
  `CategoryTheory.isSubcategoryProfiniteSeparated_boundedRankInduction_obj`,
  `CategoryTheory.boundedRankInductionQuotientIsoOfLE`:
  natural isomorphism $i_d \circ \beta_d\langle n\rangle \xrightarrow{\sim}
  \beta\langle n\rangle \circ i_d$ over a finite field $\mathbb{F}$ and
  $\mathcal{D}_{\le n}$-separation of $i_d S$ for $(d : \mathbb{N}_\infty) \le n$.
- `CategoryTheory.instIsIsoBoundedRankAdjunctionCounitInductionObj`,
  `CategoryTheory.mem_essImage_boundedRankInduction_iff_isIso_counit`,
  `CategoryTheory.isIso_boundedRankAdjunction_counit_rankQuotient`,
  `CategoryTheory.mem_essImage_boundedRankInduction_rankQuotient`,
  `CategoryTheory.isIso_rankProfinitePresheafQuotientPi_of_isIso_counit`,
  `CategoryTheory.isSubcategoryProfiniteSeparated_of_isIso_counit`:
  invertibility of $\varepsilon_{i_d S}$, essential-image characterization and closure of $i_d$
  under $\beta\langle n\rangle$, and invertibility of $\pi\langle n\rangle_G$ for
  $(d : \mathbb{N}_\infty) \le n$.
-/

@[expose] public section

namespace CategoryTheory

section AnalyticRankFiltrationAndCoreflection

open Opposite

/- Universe `w` parameterizes profinite section spaces independently of the field universe `u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽]

variable {𝔽} in
/-- For every $n \in \mathbb{N}_\infty$, the rank-filtration quotient endofunctor
$\beta\langle n\rangle$ preserves analytic profinite presheaves
($\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$). -/
theorem IsAnalyticProfinitePresheaf.rankQuotient (n : ℕ∞)
    {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (hG : IsAnalyticProfinitePresheaf 𝔽 G) :
    IsAnalyticProfinitePresheaf 𝔽 ((rankProfinitePresheafQuotient 𝔽 n).obj G) := by
  rw [rankProfinitePresheafQuotient_def]
  exact hG.subcategoryQuotient (fgModuleRankLETop 𝔽 n)

/-- Restriction of the rank-filtration endofunctor $\beta\langle n\rangle$ to the full subcategory
$\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ of analytic profinite presheaves. -/
def rankAnalyticProfinitePresheafQuotient (n : ℕ∞) :
    (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory ⥤
      (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory :=
  analyticSubcategoryProfinitePresheafQuotient.{w, u} 𝔽 (fgModuleRankLETop 𝔽 n)

/-- Definitional unfolding of `rankAnalyticProfinitePresheafQuotient`. -/
lemma rankAnalyticProfinitePresheafQuotient_def (n : ℕ∞) :
    rankAnalyticProfinitePresheafQuotient.{w, u} 𝔽 n =
      analyticSubcategoryProfinitePresheafQuotient.{w, u} 𝔽 (fgModuleRankLETop 𝔽 n) := rfl

/-- Underlying profinite presheaf of `(rankAnalyticProfinitePresheafQuotient 𝔽 n).obj G`. -/
@[simp, grind =]
lemma rankAnalyticProfinitePresheafQuotient_obj_obj (n : ℕ∞)
    (G : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory) :
    ((rankAnalyticProfinitePresheafQuotient.{w, u} 𝔽 n).obj G).obj =
      (rankProfinitePresheafQuotient 𝔽 n).obj G.obj := rfl

/-- Underlying natural transformation of `(rankAnalyticProfinitePresheafQuotient 𝔽 n).map η`. -/
@[simp, grind =]
lemma rankAnalyticProfinitePresheafQuotient_map_hom (n : ℕ∞)
    {G₁ G₂ : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory} (η : G₁ ⟶ G₂) :
    ((rankAnalyticProfinitePresheafQuotient.{w, u} 𝔽 n).map η).hom =
      (rankProfinitePresheafQuotient 𝔽 n).map η.hom := rfl

/-- Natural isomorphism intertwining `rankAnalyticProfinitePresheafQuotient 𝔽 n` with
`rankProfinitePresheafQuotient 𝔽 n` along `(analyticProfinitePresheafProp 𝔽).ι`. -/
def rankAnalyticProfinitePresheafQuotientLiftIso (n : ℕ∞) :
    rankAnalyticProfinitePresheafQuotient.{w, u} 𝔽 n ⋙
      (analyticProfinitePresheafProp.{w, u} 𝔽).ι ≅
      (analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙
        rankProfinitePresheafQuotient 𝔽 n :=
  ObjectProperty.liftCompιIso (analyticProfinitePresheafProp.{w, u} 𝔽)
    ((analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙ rankProfinitePresheafQuotient 𝔽 n)
    fun G ↦ G.property.rankQuotient n

/-- Definitional unfolding of `rankAnalyticProfinitePresheafQuotientLiftIso`. -/
lemma rankAnalyticProfinitePresheafQuotientLiftIso_def (n : ℕ∞) :
    rankAnalyticProfinitePresheafQuotientLiftIso.{w, u} 𝔽 n =
      ObjectProperty.liftCompιIso (analyticProfinitePresheafProp.{w, u} 𝔽)
        ((analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙ rankProfinitePresheafQuotient 𝔽 n)
        fun G ↦ G.property.rankQuotient n := rfl

/-- Forward component of `rankAnalyticProfinitePresheafQuotientLiftIso 𝔽 n` at `G`. -/
@[simp, grind =]
lemma rankAnalyticProfinitePresheafQuotientLiftIso_hom_app (n : ℕ∞)
    (G : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory) :
    (rankAnalyticProfinitePresheafQuotientLiftIso.{w, u} 𝔽 n).hom.app G = 𝟙 _ := rfl

/-- Inverse component of `rankAnalyticProfinitePresheafQuotientLiftIso 𝔽 n` at `G`. -/
@[simp, grind =]
lemma rankAnalyticProfinitePresheafQuotientLiftIso_inv_app (n : ℕ∞)
    (G : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory) :
    (rankAnalyticProfinitePresheafQuotientLiftIso.{w, u} 𝔽 n).inv.app G = 𝟙 _ := rfl

variable {𝔽} in
/-- For every $n \in \mathbb{N}_\infty$, the covariant dual rank coreflection
`rankProfiniteCoPresheafCoreflection 𝔽 n` ($\alpha\langle n\rangle^{\mathrm{prof}}$) preserves
analytic profinite copresheaves ($\mathcal{G}_\omega(\mathbb{F})$). -/
theorem IsAnalyticProfiniteCoPresheaf.rankCoreflection (n : ℕ∞)
    {H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ}
    (hH : IsAnalyticProfiniteCoPresheaf 𝔽 H) :
    IsAnalyticProfiniteCoPresheaf 𝔽 ((rankProfiniteCoPresheafCoreflection 𝔽 n).obj H) := by
  rw [rankProfiniteCoPresheafCoreflection_obj, isAnalyticProfiniteCoPresheaf_rightOp_iff]
  have hleft : IsAnalyticProfinitePresheaf 𝔽 H.leftOp :=
    (isAnalyticProfinitePresheaf_leftOp_iff 𝔽 H).mpr hH
  exact hleft.rankQuotient n

/-- Restriction of the covariant dual rank coreflection $\alpha\langle n\rangle^{\mathrm{prof}}$ to
the full subcategory $\mathcal{G}_\omega(\mathbb{F})$ of analytic profinite copresheaves. -/
def rankAnalyticProfiniteCoPresheafCoreflection (n : ℕ∞) :
    (analyticProfiniteCoPresheafProp.{w, u} 𝔽).FullSubcategory ⥤
      (analyticProfiniteCoPresheafProp.{w, u} 𝔽).FullSubcategory :=
  ObjectProperty.lift (analyticProfiniteCoPresheafProp.{w, u} 𝔽)
    ((analyticProfiniteCoPresheafProp.{w, u} 𝔽).ι ⋙ rankProfiniteCoPresheafCoreflection 𝔽 n)
    fun H ↦ H.property.rankCoreflection n

/-- Definitional unfolding of `rankAnalyticProfiniteCoPresheafCoreflection`. -/
lemma rankAnalyticProfiniteCoPresheafCoreflection_def (n : ℕ∞) :
    rankAnalyticProfiniteCoPresheafCoreflection.{w, u} 𝔽 n =
      ObjectProperty.lift (analyticProfiniteCoPresheafProp.{w, u} 𝔽)
        ((analyticProfiniteCoPresheafProp.{w, u} 𝔽).ι ⋙ rankProfiniteCoPresheafCoreflection 𝔽 n)
        fun H ↦ H.property.rankCoreflection n := rfl

/-- Underlying profinite copresheaf of
`(rankAnalyticProfiniteCoPresheafCoreflection 𝔽 n).obj H`. -/
@[simp, grind =]
lemma rankAnalyticProfiniteCoPresheafCoreflection_obj_obj (n : ℕ∞)
    (H : (analyticProfiniteCoPresheafProp.{w, u} 𝔽).FullSubcategory) :
    ((rankAnalyticProfiniteCoPresheafCoreflection.{w, u} 𝔽 n).obj H).obj =
      (rankProfiniteCoPresheafCoreflection 𝔽 n).obj H.obj := rfl

/-- Underlying natural transformation of
`(rankAnalyticProfiniteCoPresheafCoreflection 𝔽 n).map η`. -/
@[simp, grind =]
lemma rankAnalyticProfiniteCoPresheafCoreflection_map_hom (n : ℕ∞)
    {H₁ H₂ : (analyticProfiniteCoPresheafProp.{w, u} 𝔽).FullSubcategory} (η : H₁ ⟶ H₂) :
    ((rankAnalyticProfiniteCoPresheafCoreflection.{w, u} 𝔽 n).map η).hom =
      (rankProfiniteCoPresheafCoreflection 𝔽 n).map η.hom := rfl

/-- Natural isomorphism intertwining `rankAnalyticProfiniteCoPresheafCoreflection 𝔽 n` with
`rankProfiniteCoPresheafCoreflection 𝔽 n` along `(analyticProfiniteCoPresheafProp 𝔽).ι`. -/
def rankAnalyticProfiniteCoPresheafCoreflectionLiftIso (n : ℕ∞) :
    rankAnalyticProfiniteCoPresheafCoreflection.{w, u} 𝔽 n ⋙
      (analyticProfiniteCoPresheafProp.{w, u} 𝔽).ι ≅
      (analyticProfiniteCoPresheafProp.{w, u} 𝔽).ι ⋙
        rankProfiniteCoPresheafCoreflection 𝔽 n :=
  ObjectProperty.liftCompιIso (analyticProfiniteCoPresheafProp.{w, u} 𝔽)
    ((analyticProfiniteCoPresheafProp.{w, u} 𝔽).ι ⋙ rankProfiniteCoPresheafCoreflection 𝔽 n)
    fun H ↦ H.property.rankCoreflection n

/-- Definitional unfolding of `rankAnalyticProfiniteCoPresheafCoreflectionLiftIso`. -/
lemma rankAnalyticProfiniteCoPresheafCoreflectionLiftIso_def (n : ℕ∞) :
    rankAnalyticProfiniteCoPresheafCoreflectionLiftIso.{w, u} 𝔽 n =
      ObjectProperty.liftCompιIso (analyticProfiniteCoPresheafProp.{w, u} 𝔽)
        ((analyticProfiniteCoPresheafProp.{w, u} 𝔽).ι ⋙ rankProfiniteCoPresheafCoreflection 𝔽 n)
        fun H ↦ H.property.rankCoreflection n := rfl

/-- Forward component of `rankAnalyticProfiniteCoPresheafCoreflectionLiftIso 𝔽 n` at `H`. -/
@[simp, grind =]
lemma rankAnalyticProfiniteCoPresheafCoreflectionLiftIso_hom_app (n : ℕ∞)
    (H : (analyticProfiniteCoPresheafProp.{w, u} 𝔽).FullSubcategory) :
    (rankAnalyticProfiniteCoPresheafCoreflectionLiftIso.{w, u} 𝔽 n).hom.app H = 𝟙 _ := rfl

/-- Inverse component of `rankAnalyticProfiniteCoPresheafCoreflectionLiftIso 𝔽 n` at `H`. -/
@[simp, grind =]
lemma rankAnalyticProfiniteCoPresheafCoreflectionLiftIso_inv_app (n : ℕ∞)
    (H : (analyticProfiniteCoPresheafProp.{w, u} 𝔽).FullSubcategory) :
    (rankAnalyticProfiniteCoPresheafCoreflectionLiftIso.{w, u} 𝔽 n).inv.app H = 𝟙 _ := rfl

end AnalyticRankFiltrationAndCoreflection

section RestrictionRankFiltrationIso

open Opposite

/- Universe `w` parameterizes profinite presheaves `G : (FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite.{w}`
over an arbitrary field `𝔽 : Type u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Restricting `(rankProfinitePresheafQuotient 𝔽 n).obj G` to rank at most `d` yields a
`boundedRankSubcatProp 𝔽 d n`-separated profinite presheaf. -/
lemma isSubcategoryProfiniteSeparated_boundedRankRestriction_rankQuotient
    (d : ℕ) (n : ℕ∞) (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsSubcategoryProfiniteSeparated (boundedRankSubcatProp 𝔽 d n)
      ((boundedRankRestriction 𝔽 d).obj ((rankProfinitePresheafQuotient 𝔽 n).obj G)) := by
  rw [isSubcategoryProfiniteSeparated_iff]
  intro U q₁ q₂ hq
  by_cases hnd : n ≤ (d : ℕ∞)
  · have hsep := (isSubcategoryProfiniteSeparated_iff (fgModuleRankLETop 𝔽 n)
      ((rankProfinitePresheafQuotient 𝔽 n).obj G)).mp
      (isSubcategoryProfiniteSeparated_rankProfinitePresheafQuotient_obj 𝔽 n G)
    refine hsep U.obj q₁ q₂ fun W hW w ↦ ?_
    have hWd : fgModuleRankLE 𝔽 d W := by
      rw [fgModuleRankLE_iff]
      exact Nat.cast_le.mp (((fgModuleRankLETop_iff 𝔽 n W).mp hW).trans hnd)
    let Y : (fgModuleRankLE 𝔽 d).FullSubcategory := ⟨W, hWd⟩
    have hY : boundedRankSubcatProp 𝔽 d n Y := (boundedRankSubcatProp_iff 𝔽 d n Y).mpr
      ((fgModuleRankLETop_iff 𝔽 n W).mp hW)
    exact hq (Y := Y) hY (ObjectProperty.homMk w : Y ⟶ U)
  · have hdn : (d : ℕ∞) ≤ n := le_of_lt (lt_of_not_ge hnd)
    have hUn : boundedRankSubcatProp 𝔽 d n U := by
      rw [boundedRankSubcatProp_iff]
      exact (Nat.cast_le.mpr ((fgModuleRankLE_iff 𝔽 d U.obj).mp U.property)).trans hdn
    have hid := hq hUn (𝟙 U)
    rw [op_id, Functor.map_id] at hid
    exact hid

/-- Universal descent morphism $\beta_d\langle n\rangle(e_d G) \to e_d(\beta\langle n\rangle G)$
induced by $e_d(\pi\langle n\rangle_G)$. -/
def boundedRankRestrictionQuotientInvApp (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    (boundedRankProfinitePresheafQuotient 𝔽 d n).obj ((boundedRankRestriction 𝔽 d).obj G) ⟶
      (boundedRankRestriction 𝔽 d).obj ((rankProfinitePresheafQuotient 𝔽 n).obj G) :=
  descSubcategoryProfinitePresheafQuotient
    ((boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G))
    (isSubcategoryProfiniteSeparated_boundedRankRestriction_rankQuotient 𝔽 d n G)

/-- Definitional unfolding of `boundedRankRestrictionQuotientInvApp`. -/
lemma boundedRankRestrictionQuotientInvApp_def (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    boundedRankRestrictionQuotientInvApp 𝔽 d n G =
      descSubcategoryProfinitePresheafQuotient
        ((boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G))
        (isSubcategoryProfiniteSeparated_boundedRankRestriction_rankQuotient 𝔽 d n G) := rfl

/-- Evaluating `boundedRankRestrictionQuotientInvApp 𝔽 d n G` on a quotient class `[x]`. -/
@[simp, grind =]
lemma boundedRankRestrictionQuotientInvApp_app_mk (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    (X : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ)
    (x : ((boundedRankRestriction 𝔽 d).obj G).obj X) :
    (boundedRankRestrictionQuotientInvApp 𝔽 d n G).app X
      (Quotient.mk (subcategoryProfiniteDetectSetoid (boundedRankSubcatProp 𝔽 d n)
        ((boundedRankRestriction 𝔽 d).obj G) (unop X)) x) =
      (((boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G)).app X)
        x := rfl

/-- Precomposing `boundedRankRestrictionQuotientInvApp 𝔽 d n G` with
`(boundedRankProfinitePresheafQuotientPi 𝔽 d n).app (e_d G)` recovers `e_d(π⟨n⟩_G)`. -/
@[reassoc (attr := simp)]
lemma boundedRankProfinitePresheafQuotientPi_comp_invApp (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    (boundedRankProfinitePresheafQuotientPi 𝔽 d n).app ((boundedRankRestriction 𝔽 d).obj G) ≫
      boundedRankRestrictionQuotientInvApp 𝔽 d n G =
      (boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G) := by
  rw [boundedRankProfinitePresheafQuotientPi_def, boundedRankRestrictionQuotientInvApp_def,
    toSubcategoryProfinitePresheafQuotient_comp_desc]

/-- `boundedRankRestrictionQuotientInvApp 𝔽 d n G` is an isomorphism in
$\mathcal{G}\langle d\rangle^{\mathrm{op}}(\mathbb{F})$. -/
instance instIsIsoBoundedRankRestrictionQuotientInvApp (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G) := by
  have hmono : Mono (boundedRankRestrictionQuotientInvApp 𝔽 d n G) := by
    rw [boundedRankRestrictionQuotientInvApp_def, mono_descSubcategoryProfinitePresheafQuotient_iff]
    intro Y hY
    rw [boundedRankRestriction_map_app]
    exact (bijective_rankProfinitePresheafQuotientPi_app_app_of_le 𝔽 G
      ((fgModuleRankLETop_iff 𝔽 n Y.obj).mpr ((boundedRankSubcatProp_iff 𝔽 d n Y).mp hY))).1
  have hinj := (mono_profinitePresheaf_iff_forall_injective _).mp hmono
  have : ∀ X : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ,
      IsIso ((boundedRankRestrictionQuotientInvApp 𝔽 d n G).app X) := fun X ↦ by
    rcases X with ⟨U⟩
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj (op U), ?_⟩
    have hcomp : ∀ x,
        (boundedRankRestrictionQuotientInvApp 𝔽 d n G).app (op U)
          (((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
            ((boundedRankRestriction 𝔽 d).obj G)).app (op U) x) =
          (((rankProfinitePresheafQuotientPi 𝔽 n).app G).app (op U.obj)) x :=
      fun x ↦ ConcreteCategory.congr_hom
        (NatTrans.congr_app (boundedRankProfinitePresheafQuotientPi_comp_invApp 𝔽 d n G) (op U)) x
    refine Function.Surjective.of_comp (g := (((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
        ((boundedRankRestriction 𝔽 d).obj G)).app (op U))) fun y ↦ ?_
    obtain ⟨x, rfl⟩ :=
      surjective_rankProfinitePresheafQuotientPi_app_app 𝔽 n G (op U.obj) y
    exact ⟨x, hcomp x⟩
  exact NatIso.isIso_of_isIso_app _

/-- Naturality of the componentwise isomorphisms `boundedRankRestrictionQuotientInvApp`. -/
lemma boundedRankRestrictionQuotientInvApp_naturality (d : ℕ) (n : ℕ∞)
    {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}} (η : G₁ ⟶ G₂) :
    (boundedRankRestriction 𝔽 d ⋙ boundedRankProfinitePresheafQuotient 𝔽 d n).map η ≫
        (asIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G₂)).hom =
      (asIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G₁)).hom ≫
        (rankProfinitePresheafQuotient 𝔽 n ⋙ boundedRankRestriction 𝔽 d).map η := by
  apply (cancel_epi ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
    ((boundedRankRestriction 𝔽 d).obj G₁))).mp
  have hnat₁ := (boundedRankProfinitePresheafQuotientPi 𝔽 d n).naturality
    ((boundedRankRestriction 𝔽 d).map η)
  simp only [Functor.id_obj, Functor.id_map] at hnat₁
  have hnat₂ := congrArg (fun f ↦ (boundedRankRestriction 𝔽 d).map f)
    ((rankProfinitePresheafQuotientPi 𝔽 n).naturality η)
  simp only [Functor.id_obj, Functor.id_map, Functor.map_comp] at hnat₂
  calc (boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
        ((boundedRankRestriction 𝔽 d).obj G₁) ≫
        ((boundedRankRestriction 𝔽 d ⋙ boundedRankProfinitePresheafQuotient 𝔽 d n).map η ≫
          (asIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G₂)).hom)
      = ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
          ((boundedRankRestriction 𝔽 d).obj G₁) ≫
          (boundedRankProfinitePresheafQuotient 𝔽 d n).map
            ((boundedRankRestriction 𝔽 d).map η)) ≫
          boundedRankRestrictionQuotientInvApp 𝔽 d n G₂ := by simp
    _ = ((boundedRankRestriction 𝔽 d).map η ≫
          (boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
            ((boundedRankRestriction 𝔽 d).obj G₂)) ≫
          boundedRankRestrictionQuotientInvApp 𝔽 d n G₂ := by rw [← hnat₁]
    _ = (boundedRankRestriction 𝔽 d).map η ≫
          (boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G₂) := by
          rw [Category.assoc, boundedRankProfinitePresheafQuotientPi_comp_invApp]
    _ = (boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G₁) ≫
          (rankProfinitePresheafQuotient 𝔽 n ⋙ boundedRankRestriction 𝔽 d).map η := hnat₂
    _ = (boundedRankProfinitePresheafQuotientPi 𝔽 d n).app
          ((boundedRankRestriction 𝔽 d).obj G₁) ≫
          ((asIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G₁)).hom ≫
            (rankProfinitePresheafQuotient 𝔽 n ⋙ boundedRankRestriction 𝔽 d).map η) := by
          rw [← boundedRankProfinitePresheafQuotientPi_comp_invApp, Category.assoc]
          rfl

/-- Natural isomorphism $e_d \circ \beta\langle n\rangle \cong \beta_d\langle n\rangle \circ e_d$
commuting with the canonical quotient projections. -/
noncomputable def boundedRankRestrictionQuotientIso (d : ℕ) (n : ℕ∞) :
    (rankProfinitePresheafQuotient 𝔽 n :
        ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) ⋙ boundedRankRestriction 𝔽 d ≅
      boundedRankRestriction 𝔽 d ⋙ boundedRankProfinitePresheafQuotient 𝔽 d n :=
  (NatIso.ofComponents
    (fun G ↦ asIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G))
    fun {_ _} η ↦ boundedRankRestrictionQuotientInvApp_naturality 𝔽 d n η).symm

/-- Definitional unfolding of `boundedRankRestrictionQuotientIso`. -/
lemma boundedRankRestrictionQuotientIso_def (d : ℕ) (n : ℕ∞) :
    boundedRankRestrictionQuotientIso.{w, u} 𝔽 d n =
      (NatIso.ofComponents
        (fun G ↦ asIso (boundedRankRestrictionQuotientInvApp 𝔽 d n G))
        fun {_ _} η ↦ boundedRankRestrictionQuotientInvApp_naturality 𝔽 d n η).symm := rfl

/-- Inverse component of `boundedRankRestrictionQuotientIso 𝔽 d n` at `G`. -/
@[simp, grind =]
lemma boundedRankRestrictionQuotientIso_inv_app (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    (boundedRankRestrictionQuotientIso 𝔽 d n).inv.app G =
      boundedRankRestrictionQuotientInvApp 𝔽 d n G := rfl

/-- Componentwise projection compatibility for `boundedRankRestrictionQuotientIso 𝔽 d n`. -/
@[reassoc (attr := simp)]
lemma map_pi_comp_boundedRankRestrictionQuotientIso_hom_app (d : ℕ) (n : ℕ∞)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    (boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G) ≫
      (boundedRankRestrictionQuotientIso 𝔽 d n).hom.app G =
      (boundedRankProfinitePresheafQuotientPi 𝔽 d n).app ((boundedRankRestriction 𝔽 d).obj G) := by
  apply (cancel_mono ((boundedRankRestrictionQuotientIso 𝔽 d n).inv.app G)).mp
  rw [Category.assoc, Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, Category.comp_id, boundedRankRestrictionQuotientIso_inv_app,
    boundedRankProfinitePresheafQuotientPi_comp_invApp]

/-- Whiskered projection compatibility:
$e_d(\pi\langle n\rangle) \gg \mathrm{iso} = \pi_d\langle n\rangle_{e_d}$. -/
@[reassoc (attr := simp)]
theorem whiskerRight_pi_comp_boundedRankRestrictionQuotientIso_hom (d : ℕ) (n : ℕ∞) :
    Functor.whiskerRight (rankProfinitePresheafQuotientPi 𝔽 n :
        𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⟶ _) (boundedRankRestriction 𝔽 d) ≫
      (boundedRankRestrictionQuotientIso 𝔽 d n).hom =
      Functor.whiskerLeft (boundedRankRestriction 𝔽 d)
        (boundedRankProfinitePresheafQuotientPi 𝔽 d n) :=
  NatTrans.ext (funext fun G ↦ map_pi_comp_boundedRankRestrictionQuotientIso_hom_app 𝔽 d n G)

end RestrictionRankFiltrationIso

section InductionRankFiltrationComparison

open Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Auxiliary isomorphism $\beta_d\langle n\rangle S \xrightarrow{\sim}
e_d(\beta\langle n\rangle(i_d S))$. -/
noncomputable def boundedRankInductionQuotientAuxIso (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankProfinitePresheafQuotient 𝔽 d n).obj S ≅
      (boundedRankRestriction 𝔽 d).obj
        ((rankProfinitePresheafQuotient 𝔽 n).obj ((boundedRankInduction.{w, u} 𝔽 d).obj S)) :=
  (boundedRankProfinitePresheafQuotient 𝔽 d n).mapIso
      ((boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).app S) ≪≫
    ((boundedRankRestrictionQuotientIso 𝔽 d n).app
      ((boundedRankInduction.{w, u} 𝔽 d).obj S)).symm

/-- Definitional unfolding of `boundedRankInductionQuotientAuxIso`. -/
lemma boundedRankInductionQuotientAuxIso_def (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    boundedRankInductionQuotientAuxIso.{w, u} 𝔽 d n S =
      ((boundedRankProfinitePresheafQuotient 𝔽 d n).mapIso
          ((boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).app S) ≪≫
        ((boundedRankRestrictionQuotientIso 𝔽 d n).app
          ((boundedRankInduction.{w, u} 𝔽 d).obj S)).symm) := rfl

/-- Forward morphism of `boundedRankInductionQuotientAuxIso 𝔽 d n S`. -/
@[simp, grind =]
lemma boundedRankInductionQuotientAuxIso_hom (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInductionQuotientAuxIso.{w, u} 𝔽 d n S).hom =
      (boundedRankProfinitePresheafQuotient 𝔽 d n).map
        ((boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom.app S) ≫
      boundedRankRestrictionQuotientInvApp 𝔽 d n ((boundedRankInduction.{w, u} 𝔽 d).obj S) := rfl

/-- Inverse morphism of `boundedRankInductionQuotientAuxIso 𝔽 d n S`. -/
@[simp, grind =]
lemma boundedRankInductionQuotientAuxIso_inv (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInductionQuotientAuxIso.{w, u} 𝔽 d n S).inv =
      (boundedRankRestrictionQuotientIso 𝔽 d n).hom.app
        ((boundedRankInduction.{w, u} 𝔽 d).obj S) ≫
      (boundedRankProfinitePresheafQuotient 𝔽 d n).map
        ((boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).inv.app S) := rfl

/-- Comparison morphism $\Phi_S : i_d(\beta_d\langle n\rangle S) \to \beta\langle n\rangle(i_d S)$
defined as the adjoint transpose of `boundedRankInductionQuotientAuxIso`. -/
noncomputable def boundedRankInductionQuotientHomApp (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInduction.{w, u} 𝔽 d).obj
      ((boundedRankProfinitePresheafQuotient 𝔽 d n).obj S) ⟶
      (rankProfinitePresheafQuotient 𝔽 n).obj ((boundedRankInduction.{w, u} 𝔽 d).obj S) :=
  (boundedRankInduction.{w, u} 𝔽 d).map (boundedRankInductionQuotientAuxIso.{w, u} 𝔽 d n S).hom ≫
    (boundedRankAdjunction.{w, u} 𝔽 d).counit.app
      ((rankProfinitePresheafQuotient 𝔽 n).obj ((boundedRankInduction.{w, u} 𝔽 d).obj S))

/-- Definitional unfolding of `boundedRankInductionQuotientHomApp`. -/
lemma boundedRankInductionQuotientHomApp_def (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S =
      (boundedRankInduction.{w, u} 𝔽 d).map
          (boundedRankInductionQuotientAuxIso.{w, u} 𝔽 d n S).hom ≫
        (boundedRankAdjunction.{w, u} 𝔽 d).counit.app
          ((rankProfinitePresheafQuotient 𝔽 n).obj ((boundedRankInduction.{w, u} 𝔽 d).obj S)) := rfl

/-- Precomposing `boundedRankInductionQuotientHomApp 𝔽 d n S` with
`(boundedRankInduction 𝔽 d).map (π_d⟨n⟩_S)` recovers `π⟨n⟩_{i_d S}`. -/
@[reassoc (attr := simp)]
lemma boundedRankInduction_map_pi_comp_quotientHomApp (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInduction.{w, u} 𝔽 d).map ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S) ≫
      boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S =
      (rankProfinitePresheafQuotientPi 𝔽 n).app ((boundedRankInduction.{w, u} 𝔽 d).obj S) := by
  let G := (boundedRankInduction.{w, u} 𝔽 d).obj S
  have haux : (boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S ≫
      (boundedRankInductionQuotientAuxIso.{w, u} 𝔽 d n S).hom =
      (boundedRankAdjunction.{w, u} 𝔽 d).unit.app S ≫
        (boundedRankRestriction 𝔽 d).map ((rankProfinitePresheafQuotientPi 𝔽 n).app G) := by
    rw [boundedRankInductionQuotientAuxIso_hom, ← Category.assoc]
    have hnat := (boundedRankProfinitePresheafQuotientPi 𝔽 d n).naturality
      ((boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom.app S)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hnat
    rw [← hnat, Category.assoc, boundedRankProfinitePresheafQuotientPi_comp_invApp,
      boundedRankAdjunction_unit]
  rw [boundedRankInductionQuotientHomApp_def, ← Category.assoc, ← Functor.map_comp, haux,
    Functor.map_comp, Category.assoc]
  have hcounit := (boundedRankAdjunction.{w, u} 𝔽 d).counit.naturality
    ((rankProfinitePresheafQuotientPi 𝔽 n).app G)
  simp only [Functor.comp_map, Functor.id_obj, Functor.id_map] at hcounit
  rw [hcounit, ← Category.assoc, (boundedRankAdjunction.{w, u} 𝔽 d).left_triangle_components S]
  exact Category.id_comp ((rankProfinitePresheafQuotientPi 𝔽 n).app G)

/-- `boundedRankInductionQuotientHomApp 𝔽 d n S` is an isomorphism in
$\mathcal{G}^{\mathrm{op}}(\mathbb{F})$. -/
instance instIsIsoBoundedRankInductionQuotientHomApp (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    IsIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S) := by
  have hmono : Mono (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S) := by
    rw [boundedRankInductionQuotientHomApp_def]
    exact mono_comp _ _
  have hinj := (mono_profinitePresheaf_iff_forall_injective _).mp hmono
  have : ∀ X : (FGModuleCat.{u} 𝔽)ᵒᵖ,
      IsIso ((boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S).app X) := fun X ↦ by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj X, ?_⟩
    have htri := boundedRankInduction_map_pi_comp_quotientHomApp.{w, u} 𝔽 d n S
    refine Function.Surjective.of_comp
      (g := (((boundedRankInduction.{w, u} 𝔽 d).map
        ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S)).app X)) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_rankProfinitePresheafQuotientPi_app_app 𝔽 n
      ((boundedRankInduction.{w, u} 𝔽 d).obj S) X y
    exact ⟨x, ConcreteCategory.congr_hom (NatTrans.congr_app htri X) x⟩
  exact NatIso.isIso_of_isIso_app _

private lemma epi_boundedRankInduction_map_pi_app (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    Epi ((boundedRankInduction.{w, u} 𝔽 d).map
      ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S)) := by
  rw [epi_profinitePresheaf_iff_forall_surjective]
  intro X
  rcases X with ⟨V⟩
  intro q
  refine Quotient.inductionOn q fun p ↦ ?_
  obtain ⟨x, hx⟩ := surjective_boundedRankProfinitePresheafQuotientPi_app_app 𝔽 d n S
    (op (fgModuleFinRankObj 𝔽 d)) p.1
  let u : V ⟶ fgModuleFin 𝔽 d := p.2
  refine ⟨profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S) x u, ?_⟩
  rw [boundedRankInduction_map_app]
  have hmk := profiniteBalancedCoendMapA_mk.{w, u} 𝔽
    ((boundedRankEvalAction 𝔽 d).map ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S))
    V x u
  rw [boundedRankEvalAction_map_hom] at hmk
  exact hmk.trans (congrArg (fun z ↦ profiniteBalancedCoendMk 𝔽 z u) hx)

/-- Naturality of the componentwise isomorphisms `boundedRankInductionQuotientHomApp`. -/
lemma boundedRankInductionQuotientHomApp_naturality (d : ℕ) (n : ℕ∞)
    {S₁ S₂ : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}} (θ : S₁ ⟶ S₂) :
    (boundedRankProfinitePresheafQuotient 𝔽 d n ⋙ boundedRankInduction.{w, u} 𝔽 d).map θ ≫
        (asIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S₂)).hom =
      (asIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S₁)).hom ≫
        (boundedRankInduction.{w, u} 𝔽 d ⋙ rankProfinitePresheafQuotient 𝔽 n).map θ := by
  have : Epi ((boundedRankInduction.{w, u} 𝔽 d).map
      ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S₁)) :=
    epi_boundedRankInduction_map_pi_app 𝔽 d n S₁
  apply (cancel_epi ((boundedRankInduction.{w, u} 𝔽 d).map
    ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S₁))).mp
  have hnat₁ := congrArg (fun f ↦ (boundedRankInduction.{w, u} 𝔽 d).map f)
    ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).naturality θ)
  simp only [Functor.id_obj, Functor.id_map, Functor.map_comp] at hnat₁
  have hnat₂ := (rankProfinitePresheafQuotientPi 𝔽 n).naturality
    ((boundedRankInduction.{w, u} 𝔽 d).map θ)
  simp only [Functor.id_obj, Functor.id_map] at hnat₂
  calc (boundedRankInduction.{w, u} 𝔽 d).map
        ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S₁) ≫
        ((boundedRankProfinitePresheafQuotient 𝔽 d n ⋙ boundedRankInduction.{w, u} 𝔽 d).map θ ≫
          (asIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S₂)).hom)
      = ((boundedRankInduction.{w, u} 𝔽 d).map
          ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S₁) ≫
          (boundedRankInduction.{w, u} 𝔽 d).map
            ((boundedRankProfinitePresheafQuotient 𝔽 d n).map θ)) ≫
          boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S₂ := by simp
    _ = ((boundedRankInduction.{w, u} 𝔽 d).map θ ≫
          (boundedRankInduction.{w, u} 𝔽 d).map
            ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S₂)) ≫
          boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S₂ := by rw [← hnat₁]
    _ = (boundedRankInduction.{w, u} 𝔽 d).map θ ≫
          (rankProfinitePresheafQuotientPi 𝔽 n).app
            ((boundedRankInduction.{w, u} 𝔽 d).obj S₂) := by
          rw [Category.assoc, boundedRankInduction_map_pi_comp_quotientHomApp]
    _ = (rankProfinitePresheafQuotientPi 𝔽 n).app
          ((boundedRankInduction.{w, u} 𝔽 d).obj S₁) ≫
          (rankProfinitePresheafQuotient 𝔽 n).map
            ((boundedRankInduction.{w, u} 𝔽 d).map θ) := hnat₂
    _ = (boundedRankInduction.{w, u} 𝔽 d).map
          ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S₁) ≫
          ((asIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S₁)).hom ≫
            (boundedRankInduction.{w, u} 𝔽 d ⋙ rankProfinitePresheafQuotient 𝔽 n).map θ) := by
          rw [← boundedRankInduction_map_pi_comp_quotientHomApp, Category.assoc]
          rfl

/-- Natural isomorphism $i_d \circ \beta_d\langle n\rangle \xrightarrow{\sim}
\beta\langle n\rangle \circ i_d$ on $\mathcal{G}\langle d\rangle^{\mathrm{op}}(\mathbb{F})$. -/
noncomputable def boundedRankInductionQuotientIso (d : ℕ) (n : ℕ∞) :
    boundedRankProfinitePresheafQuotient 𝔽 d n ⋙ boundedRankInduction.{w, u} 𝔽 d ≅
      boundedRankInduction.{w, u} 𝔽 d ⋙ rankProfinitePresheafQuotient 𝔽 n :=
  NatIso.ofComponents
    (fun S ↦ asIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S))
    fun {_ _} θ ↦ boundedRankInductionQuotientHomApp_naturality.{w, u} 𝔽 d n θ

/-- Definitional unfolding of `boundedRankInductionQuotientIso`. -/
lemma boundedRankInductionQuotientIso_def (d : ℕ) (n : ℕ∞) :
    boundedRankInductionQuotientIso.{w, u} 𝔽 d n =
      NatIso.ofComponents
        (fun S ↦ asIso (boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S))
        fun {_ _} θ ↦ boundedRankInductionQuotientHomApp_naturality.{w, u} 𝔽 d n θ := rfl

/-- Forward component of `boundedRankInductionQuotientIso 𝔽 d n` at `S`. -/
@[simp, grind =]
lemma boundedRankInductionQuotientIso_hom_app (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInductionQuotientIso.{w, u} 𝔽 d n).hom.app S =
      boundedRankInductionQuotientHomApp.{w, u} 𝔽 d n S := rfl

/-- Commutative triangle $i_d(\pi_d\langle n\rangle_S) \gg \Phi_S = \pi\langle n\rangle_{i_d S}$
for `boundedRankInductionQuotientIso`. -/
@[reassoc]
theorem boundedRankInduction_map_pi_comp_quotientIso_hom (d : ℕ) (n : ℕ∞)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInduction.{w, u} 𝔽 d).map ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S) ≫
      (boundedRankInductionQuotientIso.{w, u} 𝔽 d n).hom.app S =
      (rankProfinitePresheafQuotientPi 𝔽 n).app ((boundedRankInduction.{w, u} 𝔽 d).obj S) :=
  boundedRankInduction_map_pi_comp_quotientHomApp.{w, u} 𝔽 d n S

/-- Whiskered projection compatibility:
$i_d(\pi_d\langle n\rangle) \gg \Phi = \pi\langle n\rangle_{i_d}$. -/
@[reassoc (attr := simp)]
theorem whiskerRight_pi_comp_boundedRankInductionQuotientIso_hom (d : ℕ) (n : ℕ∞) :
    Functor.whiskerRight (boundedRankProfinitePresheafQuotientPi 𝔽 d n :
        𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) ⟶ _)
        (boundedRankInduction.{w, u} 𝔽 d) ≫
      (boundedRankInductionQuotientIso.{w, u} 𝔽 d n).hom =
      Functor.whiskerLeft (boundedRankInduction.{w, u} 𝔽 d)
        (rankProfinitePresheafQuotientPi 𝔽 n) :=
  NatTrans.ext (funext fun S ↦ boundedRankInduction_map_pi_comp_quotientIso_hom.{w, u} 𝔽 d n S)

/-- Whenever $(d : \mathbb{N}_\infty) \le n$, the canonical projection
$\pi\langle n\rangle_{i_d S} : i_d S \to \beta\langle n\rangle(i_d S)$ is a natural isomorphism. -/
theorem isIso_rankProfinitePresheafQuotientPi_boundedRankInduction {d : ℕ} {n : ℕ∞}
    (hdn : (d : ℕ∞) ≤ n)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
      ((boundedRankInduction.{w, u} 𝔽 d).obj S)) := by
  have hpiS : IsIso ((boundedRankProfinitePresheafQuotientPi 𝔽 d n).app S) := by
    rw [← isSubcategoryProfiniteSeparated_boundedRankSubcatProp_iff_isIso_pi,
      isSubcategoryProfiniteSeparated_iff]
    intro U x y hxy
    have hUn : boundedRankSubcatProp 𝔽 d n U := by
      rw [boundedRankSubcatProp_iff]
      exact (Nat.cast_le.mpr ((fgModuleRankLE_iff 𝔽 d U.obj).mp U.property)).trans hdn
    simpa using hxy hUn (𝟙 U)
  rw [← boundedRankInduction_map_pi_comp_quotientIso_hom]
  infer_instance

/-- Whenever $(d : \mathbb{N}_\infty) \le n$, the induced profinite presheaf $i_d S$ is
$\mathcal{D}_{\le n}(\mathbb{F})$-separated. -/
theorem isSubcategoryProfiniteSeparated_boundedRankInduction_obj {d : ℕ} {n : ℕ∞}
    (hdn : (d : ℕ∞) ≤ n)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    IsSubcategoryProfiniteSeparated (fgModuleRankLETop 𝔽 n)
      ((boundedRankInduction.{w, u} 𝔽 d).obj S) :=
  (isSubcategoryProfiniteSeparated_fgModuleRankLETop_iff_isIso_pi 𝔽 n
    ((boundedRankInduction.{w, u} 𝔽 d).obj S)).mpr
    (isIso_rankProfinitePresheafQuotientPi_boundedRankInduction.{w, u} 𝔽 hdn S)

/-- Canonical natural isomorphism $i_d \xrightarrow{\sim} i_d \ggg \beta\langle n\rangle$ whenever
$(d : \mathbb{N}_\infty) \le n$. -/
noncomputable def boundedRankInductionQuotientIsoOfLE {d : ℕ} {n : ℕ∞} (hdn : (d : ℕ∞) ≤ n) :
    boundedRankInduction.{w, u} 𝔽 d ≅
      boundedRankInduction.{w, u} 𝔽 d ⋙ rankProfinitePresheafQuotient 𝔽 n :=
  NatIso.ofComponents
    (fun S ↦
      have : IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
          ((boundedRankInduction.{w, u} 𝔽 d).obj S)) :=
        isIso_rankProfinitePresheafQuotientPi_boundedRankInduction.{w, u} 𝔽 hdn S
      asIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
        ((boundedRankInduction.{w, u} 𝔽 d).obj S)))
    fun θ ↦ (rankProfinitePresheafQuotientPi 𝔽 n).naturality
      ((boundedRankInduction.{w, u} 𝔽 d).map θ)

/-- Definitional unfolding of `boundedRankInductionQuotientIsoOfLE`. -/
lemma boundedRankInductionQuotientIsoOfLE_def {d : ℕ} {n : ℕ∞} (hdn : (d : ℕ∞) ≤ n) :
    boundedRankInductionQuotientIsoOfLE.{w, u} 𝔽 hdn =
      NatIso.ofComponents
        (fun S ↦
          have : IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
              ((boundedRankInduction.{w, u} 𝔽 d).obj S)) :=
            isIso_rankProfinitePresheafQuotientPi_boundedRankInduction.{w, u} 𝔽 hdn S
          asIso ((rankProfinitePresheafQuotientPi 𝔽 n).app
            ((boundedRankInduction.{w, u} 𝔽 d).obj S)))
        fun {_ _} θ ↦ (rankProfinitePresheafQuotientPi 𝔽 n).naturality
          ((boundedRankInduction.{w, u} 𝔽 d).map θ) := rfl

/-- Forward component of `boundedRankInductionQuotientIsoOfLE 𝔽 hdn` at `S`. -/
@[simp, grind =]
lemma boundedRankInductionQuotientIsoOfLE_hom_app {d : ℕ} {n : ℕ∞} (hdn : (d : ℕ∞) ≤ n)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInductionQuotientIsoOfLE.{w, u} 𝔽 hdn).hom.app S =
      (rankProfinitePresheafQuotientPi 𝔽 n).app ((boundedRankInduction.{w, u} 𝔽 d).obj S) := rfl

end InductionRankFiltrationComparison

section EssentialImageRankFiltrationClosure

universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- On any profinite presheaf induced via $i_d$, the counit
$\varepsilon_{i_d S} : i_d(e_d(i_d S)) \to i_d S$ of `boundedRankAdjunction 𝔽 d` is an
isomorphism. -/
instance instIsIsoBoundedRankAdjunctionCounitInductionObj (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app
      ((boundedRankInduction.{w, u} 𝔽 d).obj S)) := by
  have htri := (boundedRankAdjunction.{w, u} 𝔽 d).left_triangle_components S
  have : IsIso ((boundedRankInduction.{w, u} 𝔽 d).map
      ((boundedRankAdjunction.{w, u} 𝔽 d).unit.app S)) := inferInstance
  exact IsIso.of_isIso_fac_left (htri.trans (Category.id_comp _).symm)

/-- A profinite presheaf $G$ belongs to the essential image of `boundedRankInduction 𝔽 d` ($i_d$)
if and only if the counit $\varepsilon_G : i_d(e_d G) \to G$ is an isomorphism. -/
theorem mem_essImage_boundedRankInduction_iff_isIso_counit (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInduction.{w, u} 𝔽 d).essImage G ↔
      IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G) := by
  refine ⟨fun ⟨S, ⟨e⟩⟩ ↦ ?_, fun hIso ↦
    ⟨(boundedRankRestriction 𝔽 d).obj G, ⟨@asIso _ _ _ _ _ hIso⟩⟩⟩
  have hnat := (boundedRankAdjunction.{w, u} 𝔽 d).counit.naturality e.hom
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  have : IsIso ((boundedRankInduction.{w, u} 𝔽 d).map
      ((boundedRankRestriction 𝔽 d).map e.hom)) := inferInstance
  have : IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app
      ((boundedRankInduction.{w, u} 𝔽 d).obj S) ≫ e.hom) := inferInstance
  exact IsIso.of_isIso_fac_left hnat

/-- Essential-image closure under $\beta\langle n\rangle$: if $G$ has invertible counit
$\varepsilon_G : i_d(e_d G) \to G$, then $\beta\langle n\rangle G$ also has invertible counit
$\varepsilon_{\beta\langle n\rangle G} : i_d(e_d(\beta\langle n\rangle G)) \to
\beta\langle n\rangle G$ for every $n \in \mathbb{N}_\infty$. -/
theorem isIso_boundedRankAdjunction_counit_rankQuotient {d : ℕ} (n : ℕ∞)
    {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}}
    [IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G)] :
    IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app
      ((rankProfinitePresheafQuotient 𝔽 n).obj G)) := by
  let S := (boundedRankRestriction 𝔽 d).obj G
  let eG : (boundedRankInduction.{w, u} 𝔽 d).obj S ≅ G :=
    asIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G)
  let eQ : (boundedRankInduction.{w, u} 𝔽 d).obj
      ((boundedRankProfinitePresheafQuotient 𝔽 d n).obj S) ≅
      (rankProfinitePresheafQuotient 𝔽 n).obj G :=
    (boundedRankInductionQuotientIso.{w, u} 𝔽 d n).app S ≪≫
      (rankProfinitePresheafQuotient 𝔽 n).mapIso eG
  have hnat := (boundedRankAdjunction.{w, u} 𝔽 d).counit.naturality eQ.hom
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  have : IsIso ((boundedRankInduction.{w, u} 𝔽 d).map
      ((boundedRankRestriction 𝔽 d).map eQ.hom)) := inferInstance
  have : IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app
      ((boundedRankInduction.{w, u} 𝔽 d).obj
        ((boundedRankProfinitePresheafQuotient 𝔽 d n).obj S)) ≫ eQ.hom) := inferInstance
  exact IsIso.of_isIso_fac_left hnat

/-- The essential image of `boundedRankInduction 𝔽 d` is closed under
`rankProfinitePresheafQuotient 𝔽 n` for every $n \in \mathbb{N}_\infty$. -/
theorem mem_essImage_boundedRankInduction_rankQuotient {d : ℕ} (n : ℕ∞)
    {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}}
    (hG : (boundedRankInduction.{w, u} 𝔽 d).essImage G) :
    (boundedRankInduction.{w, u} 𝔽 d).essImage ((rankProfinitePresheafQuotient 𝔽 n).obj G) := by
  rw [mem_essImage_boundedRankInduction_iff_isIso_counit] at hG ⊢
  exact isIso_boundedRankAdjunction_counit_rankQuotient.{w, u} 𝔽 n

/-- Whenever $(d : \mathbb{N}_\infty) \le n$ and $\varepsilon_G : i_d(e_d G) \to G$ is an
isomorphism, the canonical quotient projection $\pi\langle n\rangle_G : G \to
\beta\langle n\rangle G$ is an isomorphism. -/
theorem isIso_rankProfinitePresheafQuotientPi_of_isIso_counit {d : ℕ} {n : ℕ∞}
    (hdn : (d : ℕ∞) ≤ n) {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}}
    [IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G)] :
    IsIso ((rankProfinitePresheafQuotientPi 𝔽 n).app G) := by
  let εG := (boundedRankAdjunction.{w, u} 𝔽 d).counit.app G
  have hnat := (rankProfinitePresheafQuotientPi 𝔽 n).naturality εG
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hnat
  have := isIso_rankProfinitePresheafQuotientPi_boundedRankInduction.{w, u} 𝔽 hdn
    ((boundedRankRestriction 𝔽 d).obj G)
  have : IsIso (((rankProfinitePresheafQuotientPi 𝔽 n).app
      ((boundedRankInduction.{w, u} 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G))) ≫
      (rankProfinitePresheafQuotient 𝔽 n).map εG) := inferInstance
  exact IsIso.of_isIso_fac_left hnat

/-- Whenever $(d : \mathbb{N}_\infty) \le n$ and $\varepsilon_G : i_d(e_d G) \to G$ is an
isomorphism, $G$ is $\mathcal{D}_{\le n}(\mathbb{F})$-separated. -/
theorem isSubcategoryProfiniteSeparated_of_isIso_counit {d : ℕ} {n : ℕ∞}
    (hdn : (d : ℕ∞) ≤ n) {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}}
    [IsIso ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G)] :
    IsSubcategoryProfiniteSeparated (fgModuleRankLETop 𝔽 n) G :=
  (isSubcategoryProfiniteSeparated_fgModuleRankLETop_iff_isIso_pi 𝔽 n G).mpr
    (isIso_rankProfinitePresheafQuotientPi_of_isIso_counit.{w, u} 𝔽 hdn)

end EssentialImageRankFiltrationClosure

end CategoryTheory
