module

public import PaperLib.AlgebraicTopology.Quasicategory.Limit
public import PaperLib.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import PaperLib.CategoryTheory.InfinityCategory.HomotopyAdjunction
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Higher Topos and Higher Algebra Foundations on Quasicategories

Under standard Lean axioms, foundational API for higher category theory, higher topos theory, and
higher algebra on top
of Mathlib, `TauCeti`, and `PaperLib` quasicategories.

## Main declarations

* **Spaces and presheaves**: `SSet.SpacesInftyΔ`, `SSet.SpacesInftyΔ.kanComplex_sHom`,
  `SSet.spacesInfty`, `SSet.spacesInfty.quasicategory`, `SSet.presheafInfty`,
  `SSet.presheafInfty.quasicategory`.
* **Vertex and natural equivalences**: `SSet.AreEquivalentVertices`, `SSet.AreNaturallyEquivalent`,
  and their equivalence, mapping, evaluation, and whiskering APIs.
* **Limits and colimits**: `SSet.HasLimit`, `SSet.HasColimit`, `SSet.PreservesLimit`,
  `SSet.PreservesColimit`, `SSet.CreatesColimit`, `SSet.HasSmallLimits`, `SSet.HasSmallColimits`,
  `SSet.PreservesSmallLimits`, `SSet.PreservesSmallColimits`, `SSet.HasFiniteLimits`,
  `SSet.HasFiniteColimits`, `SSet.PreservesFiniteLimits`, `SSet.PreservesFiniteColimits`.
* **$\infty$-adjunctions and equivalences**: `SSet.IsInfinityAdjunction`, `SSet.IsLeftAdjointMap`,
  `SSet.IsRightAdjointMap`, `SSet.IsCategoricalEquivalenceMap`,
  `SSet.isInfinityAdjunction_nerveMap_of_adjunction`.
* **Accessibility, presentability, $\infty$-topoi, stability, siftedness**: `SSet.IsKappaCompact`,
  `SSet.IsKappaAccessibleFunctor`, `SSet.IsAccessibleFunctor`, `SSet.IsPresentable`,
  `SSet.IsAccessibleLocalization`, `SSet.IsLeftExactAccessibleLocalization`, `SSet.IsInfinityTopos`,
  `SSet.IsZeroVertex`, `SSet.IsPointed`, `SSet.IsPullbackSquare`, `SSet.IsPushoutSquare`,
  `SSet.IsStable`, `SSet.IsExactFunctor`, `SSet.diagonalCoslice`, `SSet.IsSifted`.
* **Base-case and sharpness witnesses**: `SSet.isPointed_stdSimplex_zero`,
  `SSet.isStable_stdSimplex_zero`, `SSet.isSifted_stdSimplex_zero`,
  `SSet.not_isPointed_nerve_discrete_bool`, `SSet.not_isStable_nerve_discrete_bool`,
  `SSet.not_hasSmallColimits_nerve_discrete_bool`, `SSet.not_isPresentable_nerve_discrete_bool`,
  `SSet.not_isSifted_nerve_discrete_bool`, `SSet.exists_nontrivial_areEquivalentVertices_and_not`,
  `SSet.exists_nontrivial_isInfinityAdjunction_and_not`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed EnrichedCategory

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### 1. The $\infty$-category of spaces and presheaves -/

section SpacesInfty

/-- The full simplicial subcategory of `SSet.CoreEnriched` spanned by small Kan complexes
(HTT Definition 1.2.16.1). -/
abbrev SpacesInftyΔ : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun A : CoreEnriched.{u} ↦ KanComplex A.toSSet

/-- The mapping simplicial sets of `SSet.SpacesInftyΔ` are Kan complexes. -/
instance SpacesInftyΔ.kanComplex_sHom (A B : SpacesInftyΔ.{u}) : KanComplex (A ⟶[SSet.{u}] B) :=
  have := B.property
  have : Quasicategory (SimplicialCategory.sHom A.obj.toSSet B.obj.toSSet) :=
    inferInstanceAs (Quasicategory ((ihom A.obj.toSSet).obj B.obj.toSSet))
  core.kanComplex

/-- The simplicial nerve of `SSet.SpacesInftyΔ`, modeling the $\infty$-category of small spaces
$\mathcal{S}$ (HTT Definition 1.2.16.1). -/
noncomputable abbrev spacesInfty : SSet.{u + 1} := SimplicialNerve SpacesInftyΔ.{u}

/-- Propositional unfolding of `SSet.spacesInfty`. -/
lemma spacesInfty_def : spacesInfty.{u} = SimplicialNerve SpacesInftyΔ.{u} := rfl

/-- The $\infty$-category of small spaces `SSet.spacesInfty` is a quasicategory. -/
instance spacesInfty.quasicategory : Quasicategory spacesInfty.{u} :=
  CategoryTheory.SimplicialNerve.quasicategory SpacesInftyΔ.{u}

/-- The presheaf $\infty$-category $\mathcal{P}(C_0) = \mathrm{Fun}(C_0^{\mathrm{op}}, \mathcal{S})$
on a small simplicial set `C₀ : SSet.{u}`. -/
noncomputable abbrev presheafInfty (C₀ : SSet.{u}) : SSet.{u + 1} :=
  (ihom (uliftFunctor.{u + 1, u}.obj C₀.op)).obj spacesInfty.{u}

/-- Propositional unfolding of `SSet.presheafInfty`. -/
lemma presheafInfty_def (C₀ : SSet.{u}) :
    presheafInfty C₀ = (ihom (uliftFunctor.{u + 1, u}.obj C₀.op)).obj spacesInfty.{u} := rfl

/-- For every small simplicial set `C₀`, `SSet.presheafInfty C₀` is a quasicategory. -/
instance presheafInfty.quasicategory (C₀ : SSet.{u}) : Quasicategory (presheafInfty C₀) :=
  inferInstance

end SpacesInfty

/-! ### 2. Vertex and natural equivalence API -/

section EquivalenceAPI

/-- Two vertices `x` and `y` of `C` are equivalent when there exists an equivalence edge
`e : C.Edge x y`. -/
def AreEquivalentVertices (C : SSet.{u}) (x y : C _⦋0⦌) : Prop :=
  Nonempty { e : C.Edge x y // e.IsEquivalence }

@[simp, grind =] lemma areEquivalentVertices_iff (C : SSet.{u}) (x y : C _⦋0⦌) :
    AreEquivalentVertices C x y ↔ ∃ e : C.Edge x y, e.IsEquivalence :=
  ⟨fun ⟨⟨e, he⟩⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨⟨e, he⟩⟩⟩

namespace AreEquivalentVertices

/-- Every vertex is equivalent to itself via the degenerate identity edge. -/
theorem refl (C : SSet.{u}) (x : C _⦋0⦌) : AreEquivalentVertices C x x :=
  ⟨⟨Edge.id x, Edge.isEquivalence_id x⟩⟩

/-- Equal vertices are equivalent. -/
theorem of_eq {C : SSet.{u}} {x y : C _⦋0⦌} (h : x = y) : AreEquivalentVertices C x y :=
  h ▸ refl C x

/-- Vertex equivalence is symmetric via the inverse edge of an `InvStruct`. -/
theorem symm {C : SSet.{u}} {x y : C _⦋0⦌} (h : AreEquivalentVertices C x y) :
    AreEquivalentVertices C y x := by
  obtain ⟨⟨e, he⟩⟩ := h; let I := he.invStruct
  exact ⟨⟨I.inv, Edge.InvStruct.isEquivalence ⟨e, I.invHomId, I.homInvId⟩⟩⟩

/-- Vertex equivalence is transitive in any quasicategory. -/
theorem trans {C : SSet.{u}} [Quasicategory C] {x y z : C _⦋0⦌}
    (h₁ : AreEquivalentVertices C x y) (h₂ : AreEquivalentVertices C y z) :
    AreEquivalentVertices C x z := by
  obtain ⟨⟨e₁, he₁⟩⟩ := h₁; obtain ⟨⟨e₂, he₂⟩⟩ := h₂
  exact ⟨⟨e₁.comp e₂, (Edge.compStruct e₁ e₂).isEquivalence₀₂ he₁ he₂⟩⟩

/-- Any map of simplicial sets preserves equivalence of vertices. -/
theorem map {C D : SSet.{u}} {x y : C _⦋0⦌} (h : AreEquivalentVertices C x y) (F : C ⟶ D) :
    AreEquivalentVertices D (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) :=
  let ⟨⟨e, he⟩⟩ := h; ⟨⟨e.map F, he.map F⟩⟩

end AreEquivalentVertices

/-- Two maps `F G : A ⟶ B` are naturally equivalent when their vertices in `(ihom A).obj B` are
equivalent. -/
def AreNaturallyEquivalent {A B : SSet.{u}} (F G : A ⟶ B) : Prop :=
  AreEquivalentVertices ((ihom A).obj B) ((ihomObj₀Equiv A B).symm F) ((ihomObj₀Equiv A B).symm G)

@[simp, grind =] lemma areNaturallyEquivalent_iff {A B : SSet.{u}} (F G : A ⟶ B) :
    AreNaturallyEquivalent F G ↔
      ∃ e : ((ihom A).obj B).Edge ((ihomObj₀Equiv A B).symm F) ((ihomObj₀Equiv A B).symm G),
        e.IsEquivalence := areEquivalentVertices_iff _ _ _

namespace AreNaturallyEquivalent

/-- Every map of simplicial sets is naturally equivalent to itself. -/
theorem refl {A B : SSet.{u}} (F : A ⟶ B) : AreNaturallyEquivalent F F :=
  AreEquivalentVertices.refl _ _

/-- Equal maps of simplicial sets are naturally equivalent. -/
theorem of_eq {A B : SSet.{u}} {F G : A ⟶ B} (h : F = G) : AreNaturallyEquivalent F G := h ▸ refl F

/-- Natural equivalence of maps of simplicial sets is symmetric. -/
theorem symm {A B : SSet.{u}} {F G : A ⟶ B} (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalent G F := AreEquivalentVertices.symm h

/-- Natural equivalence of maps into a quasicategory is transitive. -/
theorem trans {A B : SSet.{u}} [Quasicategory B] {F G H : A ⟶ B}
    (h₁ : AreNaturallyEquivalent F G) (h₂ : AreNaturallyEquivalent G H) :
    AreNaturallyEquivalent F H := AreEquivalentVertices.trans h₁ h₂

/-- Evaluating a natural equivalence `F ≃ G` at any vertex `a` yields `F(a) ≃ G(a)`. -/
theorem app {A B : SSet.{u}} {F G : A ⟶ B} (h : AreNaturallyEquivalent F G) (a : A _⦋0⦌) :
    AreEquivalentVertices B (F.app (op ⦋0⦌) a) (G.app (op ⦋0⦌) a) := by
  have hm := h.map (evalAt a B)
  rwa [evalAt_app_zero_ihomObj₀Equiv_symm, evalAt_app_zero_ihomObj₀Equiv_symm] at hm

/-- Left whiskering preserves natural equivalence: `F ≃ G` implies `K ≫ F ≃ K ≫ G`. -/
theorem whiskerLeft {A B C : SSet.{u}} (K : A ⟶ B) {F G : B ⟶ C}
    (h : AreNaturallyEquivalent F G) : AreNaturallyEquivalent (K ≫ F) (K ≫ G) := by
  have hm := h.map ((pre K).app C)
  rwa [pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm] at hm

/-- Right whiskering preserves natural equivalence: `F ≃ G` implies `F ≫ H ≃ G ≫ H`. -/
theorem whiskerRight {A B C : SSet.{u}} {F G : A ⟶ B}
    (h : AreNaturallyEquivalent F G) (H : B ⟶ C) : AreNaturallyEquivalent (F ≫ H) (G ≫ H) := by
  have hm := h.map ((ihom A).map H)
  have hcomp (φ : A ⟶ B) : ((ihom A).map H).app (op ⦋0⦌) ((ihomObj₀Equiv A B).symm φ) =
      (ihomObj₀Equiv A C).symm (φ ≫ H) := (ihomObj₀Equiv A C).injective
    (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  rwa [hcomp F, hcomp G] at hm

end AreNaturallyEquivalent

end EquivalenceAPI

/-! ### 3. Small and finite limits/colimits, preservation, and creation -/

section LimitsAndColimits

private lemma slice_isLimit_id_eq {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 K) (𝟙 C) (by simp [h])).app (op ⦋0⦌) c) := by
  subst h; rw [slice.map_id]; simpa using hc

private lemma slice_isLimit_comp_eq {K C D E : SSet.{u}} (p : K ⟶ C) (F : C ⟶ D) (G : D ⟶ E)
    {r : K ⟶ E} (hr : (p ≫ F) ≫ G = r) {c : (slice p) _⦋0⦌}
    (h : slice.IsLimit ((p ≫ F) ≫ G) ((slice.map (𝟙 K) G (Category.id_comp _)).app (op ⦋0⦌)
      ((slice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c))) :
    slice.IsLimit r
      ((slice.map (𝟙 K) (F ≫ G) (by rw [Category.id_comp, ← Category.assoc, hr])).app
        (op ⦋0⦌) c) := by
  subst hr
  have hmap : slice.map (p := p) (𝟙 K) F (Category.id_comp _) ≫
      slice.map (p := p ≫ F) (𝟙 K) G (Category.id_comp _) =
      slice.map (p := p) (𝟙 K) (F ≫ G) (by simp) := by
    rw [slice.map_comp]; exact slice.hom_ext (by simp)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋0⦌)) c) ▸ h

private lemma coslice_isColimit_id_eq {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit q ((coslice.map (𝟙 K) (𝟙 C) (by simp [h])).app (op ⦋0⦌) c) ↔
      coslice.IsColimit p c := by
  subst h; rw [coslice.map_id]; simp

private lemma coslice_isColimit_comp_eq {K C D E : SSet.{u}} (p : K ⟶ C) (F : C ⟶ D) (G : D ⟶ E)
    {r : K ⟶ E} (hr : (p ≫ F) ≫ G = r) {c : (coslice p) _⦋0⦌}
    (h : coslice.IsColimit ((p ≫ F) ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app (op ⦋0⦌)
      ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c))) :
    coslice.IsColimit r
      ((coslice.map (𝟙 K) (F ≫ G) (by rw [Category.id_comp, ← Category.assoc, hr])).app
        (op ⦋0⦌) c) := by
  subst hr
  have hmap : coslice.map (p := p) (𝟙 K) F (Category.id_comp _) ≫
      coslice.map (p := p ≫ F) (𝟙 K) G (Category.id_comp _) =
      coslice.map (p := p) (𝟙 K) (F ≫ G) (by simp) := by
    rw [coslice.map_comp]; exact coslice.hom_ext (by simp)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋0⦌)) c) ▸ h

/-- A diagram `p : K ⟶ C` has a limit when `slice p` admits a limit cone. -/
def HasLimit {K C : SSet.{u}} (p : K ⟶ C) : Prop := ∃ c : (slice p) _⦋0⦌, slice.IsLimit p c

@[simp, grind =] lemma hasLimit_iff {K C : SSet.{u}} (p : K ⟶ C) :
    HasLimit p ↔ ∃ c : (slice p) _⦋0⦌, slice.IsLimit p c := Iff.rfl

/-- A diagram `p : K ⟶ C` has a colimit when `coslice p` admits a colimit cocone. -/
def HasColimit {K C : SSet.{u}} (p : K ⟶ C) : Prop := ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c

@[simp, grind =] lemma hasColimit_iff {K C : SSet.{u}} (p : K ⟶ C) :
    HasColimit p ↔ ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c := Iff.rfl

/-- `F : C ⟶ D` preserves limits of `p : K ⟶ C` when pushing any limit cone along `F` yields a
limit cone over `p ≫ F`. -/
def PreservesLimit {K C D : SSet.{u}} (F : C ⟶ D) (p : K ⟶ C) : Prop :=
  ∀ c : (slice p) _⦋0⦌, slice.IsLimit p c →
    slice.IsLimit (p ≫ F) ((slice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c)

@[simp, grind =] lemma preservesLimit_iff {K C D : SSet.{u}} (F : C ⟶ D) (p : K ⟶ C) :
    PreservesLimit F p ↔ ∀ c : (slice p) _⦋0⦌, slice.IsLimit p c →
      slice.IsLimit (p ≫ F) ((slice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c) := Iff.rfl

/-- The identity map preserves limits of every diagram. -/
theorem PreservesLimit.id {K C : SSet.{u}} (p : K ⟶ C) : PreservesLimit (𝟙 C) p :=
  fun _ hc ↦ slice_isLimit_id_eq (Category.comp_id p).symm hc

/-- Composites of limit-preserving maps preserve limits. -/
theorem PreservesLimit.comp {K C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E} {p : K ⟶ C}
    (hF : PreservesLimit F p) (hG : PreservesLimit G (p ≫ F)) : PreservesLimit (F ≫ G) p :=
  fun c hc ↦ slice_isLimit_comp_eq p F G (Category.assoc p F G) (hG _ (hF c hc))

/-- `F : C ⟶ D` preserves colimits of `p : K ⟶ C` when pushing any colimit cocone along `F` yields
a colimit cocone under `p ≫ F`. -/
def PreservesColimit {K C D : SSet.{u}} (F : C ⟶ D) (p : K ⟶ C) : Prop :=
  ∀ c : (coslice p) _⦋0⦌, coslice.IsColimit p c →
    coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c)

@[simp, grind =] lemma preservesColimit_iff {K C D : SSet.{u}} (F : C ⟶ D) (p : K ⟶ C) :
    PreservesColimit F p ↔ ∀ c : (coslice p) _⦋0⦌, coslice.IsColimit p c →
      coslice.IsColimit (p ≫ F)
        ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c) := Iff.rfl

/-- The identity map preserves colimits of every diagram. -/
theorem PreservesColimit.id {K C : SSet.{u}} (p : K ⟶ C) : PreservesColimit (𝟙 C) p :=
  fun c hc ↦ (coslice_isColimit_id_eq (Category.comp_id p).symm c).2 hc

/-- Composites of colimit-preserving maps preserve colimits. -/
theorem PreservesColimit.comp {K C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E} {p : K ⟶ C}
    (hF : PreservesColimit F p) (hG : PreservesColimit G (p ≫ F)) : PreservesColimit (F ≫ G) p :=
  fun c hc ↦ coslice_isColimit_comp_eq p F G (Category.assoc p F G) (hG _ (hF c hc))

/-- `F : C ⟶ D` creates colimits of `p : K ⟶ C` when colimits of `p ≫ F` lift to colimits of `p`
preserved by `F`, and `F` reflects colimit cocones under `p`. -/
def CreatesColimit {K C D : SSet.{u}} (F : C ⟶ D) (p : K ⟶ C) : Prop :=
  (HasColimit (p ≫ F) → ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c ∧
      coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c)) ∧
  (∀ c : (coslice p) _⦋0⦌,
    coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c) →
      coslice.IsColimit p c)

@[simp, grind =] lemma createsColimit_iff {K C D : SSet.{u}} (F : C ⟶ D) (p : K ⟶ C) :
    CreatesColimit F p ↔
      (HasColimit (p ≫ F) → ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c ∧
        coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c)) ∧
      (∀ c : (coslice p) _⦋0⦌,
        coslice.IsColimit (p ≫ F) ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c) →
          coslice.IsColimit p c) := Iff.rfl

/-- If `F` creates colimits of `p` and `p ≫ F` has a colimit, then `p` has a colimit. -/
theorem CreatesColimit.hasColimit {K C D : SSet.{u}} {F : C ⟶ D} {p : K ⟶ C}
    (hF : CreatesColimit F p) (hD : HasColimit (p ≫ F)) : HasColimit p :=
  let ⟨c, hc, _⟩ := hF.1 hD; ⟨c, hc⟩

/-- If `F : C ⟶ D` into a quasicategory `D` creates colimits of `p` and `p ≫ F` has a colimit,
then `F` preserves colimits of `p`. -/
theorem CreatesColimit.preservesColimit {K C D : SSet.{u}} [Quasicategory D]
    {F : C ⟶ D} {p : K ⟶ C} (hF : CreatesColimit F p) (hD : HasColimit (p ≫ F)) :
    PreservesColimit F p := by
  obtain ⟨c₀, hc₀, hFc₀⟩ := hF.1 hD
  intro c hc
  obtain ⟨e⟩ := hc₀.nonempty_edge c
  exact (coslice.isColimit_iff_of_isEquivalence (p := p ≫ F)
    (e.map (coslice.map (𝟙 K) F (Category.id_comp _))) ((hc₀.isEquivalence hc e).map _)).1 hFc₀

/-- The identity map creates colimits of every diagram. -/
theorem CreatesColimit.id {K C : SSet.{u}} (p : K ⟶ C) : CreatesColimit (𝟙 C) p := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun c hc ↦ (coslice_isColimit_id_eq (Category.comp_id p).symm c).1 hc⟩
  let c' : (coslice p) _⦋0⦌ := (coslice.map (𝟙 K) (𝟙 C) (by simp)).app (op ⦋0⦌) c
  have hc' : coslice.IsColimit p c' := (coslice_isColimit_id_eq (Category.comp_id p) c).2 hc
  exact ⟨c', hc', (coslice_isColimit_id_eq (Category.comp_id p).symm c').2 hc'⟩

/-- `C : SSet.{u + 1}` has all small limits when every `u`-small diagram admits a limit cone. -/
def HasSmallLimits (C : SSet.{u + 1}) : Prop :=
  ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), HasLimit p

@[simp, grind =] lemma hasSmallLimits_iff (C : SSet.{u + 1}) :
    HasSmallLimits C ↔ ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), HasLimit p :=
  Iff.rfl

/-- `C : SSet.{u + 1}` has all small colimits when every `u`-small diagram admits a colimit. -/
def HasSmallColimits (C : SSet.{u + 1}) : Prop :=
  ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), HasColimit p

@[simp, grind =] lemma hasSmallColimits_iff (C : SSet.{u + 1}) :
    HasSmallColimits C ↔ ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), HasColimit p :=
  Iff.rfl

/-- A map `F : C ⟶ D` between large simplicial sets preserves all small limits. -/
def PreservesSmallLimits {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), PreservesLimit F p

@[simp, grind =] lemma preservesSmallLimits_iff {C D : SSet.{u + 1}} (F : C ⟶ D) :
    PreservesSmallLimits F ↔
      ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), PreservesLimit F p := Iff.rfl

/-- The identity map preserves all small limits. -/
theorem PreservesSmallLimits.id (C : SSet.{u + 1}) : PreservesSmallLimits (𝟙 C) :=
  fun _ p ↦ PreservesLimit.id p

/-- Composites of maps preserving small limits preserve small limits. -/
theorem PreservesSmallLimits.comp {C D E : SSet.{u + 1}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesSmallLimits F) (hG : PreservesSmallLimits G) : PreservesSmallLimits (F ≫ G) :=
  fun K p ↦ (hF K p).comp (hG K (p ≫ F))

/-- A map `F : C ⟶ D` between large simplicial sets preserves all small colimits. -/
def PreservesSmallColimits {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), PreservesColimit F p

@[simp, grind =] lemma preservesSmallColimits_iff {C D : SSet.{u + 1}} (F : C ⟶ D) :
    PreservesSmallColimits F ↔
      ∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C), PreservesColimit F p := Iff.rfl

/-- The identity map preserves all small colimits. -/
theorem PreservesSmallColimits.id (C : SSet.{u + 1}) : PreservesSmallColimits (𝟙 C) :=
  fun _ p ↦ PreservesColimit.id p

/-- Composites of maps preserving small colimits preserve small colimits. -/
theorem PreservesSmallColimits.comp {C D E : SSet.{u + 1}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesSmallColimits F) (hG : PreservesSmallColimits G) :
    PreservesSmallColimits (F ≫ G) := fun K p ↦ (hF K p).comp (hG K (p ≫ F))

/-- `C` has all finite limits when every diagram indexed by a finite simplicial set has a limit. -/
def HasFiniteLimits (C : SSet.{u}) : Prop := ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), HasLimit p

@[simp, grind =] lemma hasFiniteLimits_iff (C : SSet.{u}) :
    HasFiniteLimits C ↔ ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), HasLimit p := Iff.rfl

/-- `C` has all finite colimits when every diagram indexed by a finite simplicial set has a
colimit. -/
def HasFiniteColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), HasColimit p

@[simp, grind =] lemma hasFiniteColimits_iff (C : SSet.{u}) :
    HasFiniteColimits C ↔ ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), HasColimit p := Iff.rfl

/-- `F : C ⟶ D` preserves finite limits when it preserves limits of all finite diagrams. -/
def PreservesFiniteLimits {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), PreservesLimit F p

@[simp, grind =] lemma preservesFiniteLimits_iff {C D : SSet.{u}} (F : C ⟶ D) :
    PreservesFiniteLimits F ↔ ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), PreservesLimit F p :=
  Iff.rfl

/-- The identity map preserves all finite limits. -/
theorem PreservesFiniteLimits.id (C : SSet.{u}) : PreservesFiniteLimits (𝟙 C) :=
  fun _ _ p ↦ PreservesLimit.id p

/-- Composites of maps preserving finite limits preserve finite limits. -/
theorem PreservesFiniteLimits.comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesFiniteLimits F) (hG : PreservesFiniteLimits G) :
    PreservesFiniteLimits (F ≫ G) := fun K _ p ↦ (hF K p).comp (hG K (p ≫ F))

/-- `F : C ⟶ D` preserves finite colimits when it preserves colimits of all finite diagrams. -/
def PreservesFiniteColimits {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), PreservesColimit F p

@[simp, grind =] lemma preservesFiniteColimits_iff {C D : SSet.{u}} (F : C ⟶ D) :
    PreservesFiniteColimits F ↔ ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), PreservesColimit F p :=
  Iff.rfl

/-- The identity map preserves all finite colimits. -/
theorem PreservesFiniteColimits.id (C : SSet.{u}) : PreservesFiniteColimits (𝟙 C) :=
  fun _ _ p ↦ PreservesColimit.id p

/-- Composites of maps preserving finite colimits preserve finite colimits. -/
theorem PreservesFiniteColimits.comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesFiniteColimits F) (hG : PreservesFiniteColimits G) :
    PreservesFiniteColimits (F ≫ G) := fun K _ p ↦ (hF K p).comp (hG K (p ≫ F))

end LimitsAndColimits

/-! ### 4. $\infty$-adjunctions and categorical equivalences -/

section AdjunctionsAndEquivalences

/-- Two maps `F : C ⟶ D` and `G : D ⟶ C` between quasicategories form an $\infty$-adjunction
`F ⊣ G` when they underlie a bicategorical adjunction in `SSet.QCat`. -/
def IsInfinityAdjunction {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (G : D ⟶ C) : Prop :=
  Nonempty (Bicategory.Adjunction
    (ObjectProperty.homMk F : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩)
    (ObjectProperty.homMk G : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩))

@[simp, grind =] lemma isInfinityAdjunction_iff {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (F : C ⟶ D) (G : D ⟶ C) :
    IsInfinityAdjunction F G ↔ Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk F : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩)
      (ObjectProperty.homMk G : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩)) := Iff.rfl

/-- The identity of a quasicategory is self-adjoint. -/
theorem isInfinityAdjunction_id (C : SSet.{u}) [Quasicategory C] :
    IsInfinityAdjunction (𝟙 C) (𝟙 C) := ⟨Bicategory.Adjunction.id (⟨C, inferInstance⟩ : QCat.{u})⟩

/-- A map `F : C ⟶ D` of quasicategories is a left adjoint when it admits a right adjoint `G`. -/
def IsLeftAdjointMap {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (F : C ⟶ D) : Prop :=
  ∃ G : D ⟶ C, IsInfinityAdjunction F G

@[simp, grind =] lemma isLeftAdjointMap_iff {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) : IsLeftAdjointMap F ↔ ∃ G : D ⟶ C, IsInfinityAdjunction F G := Iff.rfl

/-- A map `G : D ⟶ C` of quasicategories is a right adjoint when it admits a left adjoint `F`. -/
def IsRightAdjointMap {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (G : D ⟶ C) : Prop :=
  ∃ F : C ⟶ D, IsInfinityAdjunction F G

@[simp, grind =] lemma isRightAdjointMap_iff {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (G : D ⟶ C) : IsRightAdjointMap G ↔ ∃ F : C ⟶ D, IsInfinityAdjunction F G := Iff.rfl

/-- A map `F : C ⟶ D` of quasicategories is a categorical equivalence when it satisfies
`SSet.QCat.IsCategoricalEquivalence`. -/
def IsCategoricalEquivalenceMap {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) : Prop :=
  QCat.IsCategoricalEquivalence
    (ObjectProperty.homMk F : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩)

@[simp, grind =] lemma isCategoricalEquivalenceMap_iff {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (F : C ⟶ D) :
    IsCategoricalEquivalenceMap F ↔ QCat.IsCategoricalEquivalence
      (ObjectProperty.homMk F : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩) := Iff.rfl

/-- The identity of a quasicategory is a categorical equivalence. -/
theorem IsCategoricalEquivalenceMap.id (C : SSet.{u}) [Quasicategory C] :
    IsCategoricalEquivalenceMap (𝟙 C) := QCat.IsCategoricalEquivalence.id ⟨C, inferInstance⟩

/-- Composites of categorical equivalences are categorical equivalences. -/
theorem IsCategoricalEquivalenceMap.comp {C D E : SSet.{u}}
    [Quasicategory C] [Quasicategory D] [Quasicategory E] {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsCategoricalEquivalenceMap F) (hG : IsCategoricalEquivalenceMap G) :
    IsCategoricalEquivalenceMap (F ≫ G) := QCat.IsCategoricalEquivalence.comp hF hG

/-- Every ordinary categorical adjunction `F ⊣ G` lifts on nerves to an $\infty$-adjunction. -/
theorem isInfinityAdjunction_nerveMap_of_adjunction {C D : Type u} [Category.{u} C]
    [Category.{u} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsInfinityAdjunction (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap G) := ⟨adj.toQCat⟩

/-- On nerves of categories, $\infty$-adjunctions coincide with ordinary categorical adjunctions. -/
theorem isInfinityAdjunction_nerveMap_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (G : D ⥤ C) :
    IsInfinityAdjunction (CategoryTheory.nerveMap F) (CategoryTheory.nerveMap G) ↔
      Nonempty (F ⊣ G) := QCat.nonempty_adjunction_homMk_nerveMap_iff F G

/-- On nerves of categories, categorical equivalences coincide with functor equivalences. -/
theorem isCategoricalEquivalenceMap_nerveMap_iff {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) :
    IsCategoricalEquivalenceMap (CategoryTheory.nerveMap F) ↔ F.IsEquivalence :=
  QCat.isCategoricalEquivalence_homMk_nerveMap_iff F

end AdjunctionsAndEquivalences

/-! ### 5. Accessibility, presentability, $\infty$-topoi, stability, and siftedness -/

section AccessibilityAndPresentability

/-- A vertex `x` of a large simplicial set `C` is `κ`-compact (HTT Definition 5.3.4.5 and
Corollary 3.3.4.6) when, for every small `κ`-filtered diagram `p` and colimit cocone `c` under `p`,
the pullback comparison map `K ×_C C_{x/} ⟶ (K ⋆ Δ[0]) ×_C C_{x/}` is a Kan–Quillen weak
equivalence. -/
def IsKappaCompact (κ : Cardinal.{u}) (C : SSet.{u + 1}) (x : C _⦋0⦌) : Prop :=
  ∀ (K : SSet.{u}) [K.IsCardinalFiltered κ] (p : uliftFunctor.{u + 1, u}.obj K ⟶ C)
    (c : (coslice p) _⦋0⦌), coslice.IsColimit p c →
      WeakEquivalence (Limits.pullback.map p (coslice.π (const x : Δ[0] ⟶ C))
        (coslice.objEquiv c).1 (coslice.π (const x : Δ[0] ⟶ C))
        (join.inl _ Δ[0]) (𝟙 _) (𝟙 C)
        (by rw [Category.comp_id, (coslice.objEquiv c).2])
        (by rw [Category.id_comp, Category.comp_id]))

@[simp, grind =] lemma isKappaCompact_iff (κ : Cardinal.{u}) (C : SSet.{u + 1}) (x : C _⦋0⦌) :
    IsKappaCompact κ C x ↔
      ∀ (K : SSet.{u}) [K.IsCardinalFiltered κ] (p : uliftFunctor.{u + 1, u}.obj K ⟶ C)
        (c : (coslice p) _⦋0⦌), coslice.IsColimit p c →
          WeakEquivalence (Limits.pullback.map p (coslice.π (const x : Δ[0] ⟶ C))
            (coslice.objEquiv c).1 (coslice.π (const x : Δ[0] ⟶ C))
            (join.inl _ Δ[0]) (𝟙 _) (𝟙 C)
            (by rw [Category.comp_id, (coslice.objEquiv c).2])
            (by rw [Category.id_comp, Category.comp_id])) := Iff.rfl

/-- `F : C ⟶ D` is `κ`-accessible when `κ` is regular and `F` preserves small `κ`-filtered
colimits. -/
def IsKappaAccessibleFunctor (κ : Cardinal.{u}) {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  κ.IsRegular ∧ ∀ (K : SSet.{u}) [K.IsCardinalFiltered κ] (p : uliftFunctor.{u + 1, u}.obj K ⟶ C),
    PreservesColimit F p

@[simp, grind =] lemma isKappaAccessibleFunctor_iff (κ : Cardinal.{u}) {C D : SSet.{u + 1}}
    (F : C ⟶ D) :
    IsKappaAccessibleFunctor κ F ↔ κ.IsRegular ∧
      ∀ (K : SSet.{u}) [K.IsCardinalFiltered κ] (p : uliftFunctor.{u + 1, u}.obj K ⟶ C),
        PreservesColimit F p := Iff.rfl

/-- Monotonicity of `κ`-accessibility in the regular cardinal `κ`. -/
theorem IsKappaAccessibleFunctor.of_le {κ κ' : Cardinal.{u}} {C D : SSet.{u + 1}} {F : C ⟶ D}
    (hF : IsKappaAccessibleFunctor κ F) (hκ' : κ'.IsRegular) (hle : κ ≤ κ') :
    IsKappaAccessibleFunctor κ' F :=
  ⟨hκ', fun K _ p ↦ have := IsCardinalFiltered.of_le K hle; hF.2 K p⟩

/-- The identity map is `κ`-accessible for every regular cardinal `κ`. -/
theorem IsKappaAccessibleFunctor.id {κ : Cardinal.{u}} (hκ : κ.IsRegular) (C : SSet.{u + 1}) :
    IsKappaAccessibleFunctor κ (𝟙 C) := ⟨hκ, fun _ _ p ↦ PreservesColimit.id p⟩

/-- Composites of `κ`-accessible maps are `κ`-accessible. -/
theorem IsKappaAccessibleFunctor.comp {κ : Cardinal.{u}} {C D E : SSet.{u + 1}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsKappaAccessibleFunctor κ F) (hG : IsKappaAccessibleFunctor κ G) :
    IsKappaAccessibleFunctor κ (F ≫ G) :=
  ⟨hF.1, fun K _ p ↦ (hF.2 K p).comp (hG.2 K (p ≫ F))⟩

/-- `F : C ⟶ D` is accessible when it is `κ`-accessible for some regular cardinal `κ`. -/
def IsAccessibleFunctor {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  ∃ κ : Cardinal.{u}, IsKappaAccessibleFunctor κ F

@[simp, grind =] lemma isAccessibleFunctor_iff {C D : SSet.{u + 1}} (F : C ⟶ D) :
    IsAccessibleFunctor F ↔ ∃ κ : Cardinal.{u}, IsKappaAccessibleFunctor κ F := Iff.rfl

/-- Every map preserving all small colimits is accessible (in fact `ℵ₀`-accessible). -/
theorem PreservesSmallColimits.isAccessibleFunctor {C D : SSet.{u + 1}} {F : C ⟶ D}
    (hF : PreservesSmallColimits F) : IsAccessibleFunctor F :=
  ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun K _ p ↦ hF K p⟩

/-- The identity map is accessible. -/
theorem IsAccessibleFunctor.id (C : SSet.{u + 1}) : IsAccessibleFunctor (𝟙 C) :=
  ⟨Cardinal.aleph0, IsKappaAccessibleFunctor.id Cardinal.isRegular_aleph0 C⟩

/-- Composites of accessible maps are accessible (via the successor of the maximum cardinal). -/
theorem IsAccessibleFunctor.comp {C D E : SSet.{u + 1}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccessibleFunctor F) (hG : IsAccessibleFunctor G) : IsAccessibleFunctor (F ≫ G) := by
  obtain ⟨κ₁, hκ₁⟩ := hF; obtain ⟨κ₂, hκ₂⟩ := hG
  let κ : Cardinal.{u} := Order.succ (max κ₁ κ₂)
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (hκ₁.1.aleph0_le.trans (le_max_left κ₁ κ₂))
  exact ⟨κ, (hκ₁.of_le hκ ((le_max_left κ₁ κ₂).trans (Order.le_succ _))).comp
    (hκ₂.of_le hκ ((le_max_right κ₁ κ₂).trans (Order.le_succ _)))⟩

/-- `C : SSet.{u + 1}` is presentable (Lurie HTT Definition 5.5.0.1 and Theorem 5.5.1.1) when it is
a locally `u`-small quasicategory with small colimits generated under `κ`-filtered colimits by a
`u`-small set of `κ`-compact vertices. -/
def IsPresentable (C : SSet.{u + 1}) : Prop :=
  Quasicategory C ∧ IsLocallySmall.{u} C ∧ HasSmallColimits C ∧
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∃ S : Set (C _⦋0⦌), Small.{u} S ∧ (∀ s ∈ S, IsKappaCompact κ C s) ∧
        ∀ x : C _⦋0⦌, ∃ K : SSet.{u}, K.IsCardinalFiltered κ ∧
          ∃ (p : uliftFunctor.{u + 1, u}.obj K ⟶ C) (c : (coslice p) _⦋0⦌),
            (∀ k : K _⦋0⦌, p.app (op ⦋0⦌) (ULift.up k) ∈ S) ∧
              coslice.IsColimit p c ∧ AreEquivalentVertices C ((coslice.π p).app (op ⦋0⦌) c) x

@[simp, grind =] lemma isPresentable_iff (C : SSet.{u + 1}) :
    IsPresentable C ↔ Quasicategory C ∧ IsLocallySmall.{u} C ∧ HasSmallColimits C ∧
      ∃ κ : Cardinal.{u}, κ.IsRegular ∧
        ∃ S : Set (C _⦋0⦌), Small.{u} S ∧ (∀ s ∈ S, IsKappaCompact κ C s) ∧
          ∀ x : C _⦋0⦌, ∃ K : SSet.{u}, K.IsCardinalFiltered κ ∧
            ∃ (p : uliftFunctor.{u + 1, u}.obj K ⟶ C) (c : (coslice p) _⦋0⦌),
              (∀ k : K _⦋0⦌, p.app (op ⦋0⦌) (ULift.up k) ∈ S) ∧
                coslice.IsColimit p c ∧ AreEquivalentVertices C ((coslice.π p).app (op ⦋0⦌) c) x :=
  Iff.rfl

/-- `D` is an accessible localization of `C` (HTT Definition 5.5.4.15) when there is an
$\infty$-adjunction `L ⊣ i` with `i : D ⟶ C` fully faithful and accessible. -/
def IsAccessibleLocalization (C D : SSet.{u + 1}) : Prop :=
  ∃ (hC : Quasicategory C) (hD : Quasicategory D) (L : C ⟶ D) (i : D ⟶ C),
    @IsInfinityAdjunction C D hC hD L i ∧ IsFullyFaithful i ∧ IsAccessibleFunctor i

@[simp, grind =] lemma isAccessibleLocalization_iff (C D : SSet.{u + 1}) :
    IsAccessibleLocalization C D ↔
      ∃ (hC : Quasicategory C) (hD : Quasicategory D) (L : C ⟶ D) (i : D ⟶ C),
        @IsInfinityAdjunction C D hC hD L i ∧ IsFullyFaithful i ∧ IsAccessibleFunctor i := Iff.rfl

/-- Every quasicategory is an accessible localization of itself via `𝟙 C ⊣ 𝟙 C`. -/
theorem IsAccessibleLocalization.refl (C : SSet.{u + 1}) [Quasicategory C] :
    IsAccessibleLocalization C C :=
  ⟨inferInstance, inferInstance, 𝟙 C, 𝟙 C, isInfinityAdjunction_id C, inferInstance,
    IsAccessibleFunctor.id C⟩

/-- `D` is a left-exact accessible localization of `C` (HTT Definition 6.1.0.4) when there is an
$\infty$-adjunction `L ⊣ i` with `i` fully faithful and accessible and `L` preserving finite
limits. -/
def IsLeftExactAccessibleLocalization (C D : SSet.{u + 1}) : Prop :=
  ∃ (hC : Quasicategory C) (hD : Quasicategory D) (L : C ⟶ D) (i : D ⟶ C),
    @IsInfinityAdjunction C D hC hD L i ∧ IsFullyFaithful i ∧ IsAccessibleFunctor i ∧
      PreservesFiniteLimits L

@[simp, grind =] lemma isLeftExactAccessibleLocalization_iff (C D : SSet.{u + 1}) :
    IsLeftExactAccessibleLocalization C D ↔
      ∃ (hC : Quasicategory C) (hD : Quasicategory D) (L : C ⟶ D) (i : D ⟶ C),
        @IsInfinityAdjunction C D hC hD L i ∧ IsFullyFaithful i ∧ IsAccessibleFunctor i ∧
          PreservesFiniteLimits L := Iff.rfl

/-- Every left-exact accessible localization is an accessible localization. -/
theorem IsLeftExactAccessibleLocalization.isAccessibleLocalization {C D : SSet.{u + 1}}
    (h : IsLeftExactAccessibleLocalization C D) : IsAccessibleLocalization C D :=
  let ⟨hC, hD, L, i, hadj, hff, hacc, _⟩ := h; ⟨hC, hD, L, i, hadj, hff, hacc⟩

/-- Every quasicategory is a left-exact accessible localization of itself via `𝟙 C ⊣ 𝟙 C`. -/
theorem IsLeftExactAccessibleLocalization.refl (C : SSet.{u + 1}) [Quasicategory C] :
    IsLeftExactAccessibleLocalization C C :=
  ⟨inferInstance, inferInstance, 𝟙 C, 𝟙 C, isInfinityAdjunction_id C, inferInstance,
    IsAccessibleFunctor.id C, PreservesFiniteLimits.id C⟩

/-- `X : SSet.{u + 1}` is an $\infty$-topos (HTT Definition 6.1.0.4) when it is a left-exact
accessible localization of `SSet.presheafInfty C₀` for some small quasicategory `C₀`. -/
def IsInfinityTopos (X : SSet.{u + 1}) : Prop :=
  ∃ C₀ : SSet.{u}, Quasicategory C₀ ∧ IsLeftExactAccessibleLocalization (presheafInfty C₀) X

@[simp, grind =] lemma isInfinityTopos_iff (X : SSet.{u + 1}) :
    IsInfinityTopos X ↔ ∃ C₀ : SSet.{u}, Quasicategory C₀ ∧
      IsLeftExactAccessibleLocalization (presheafInfty C₀) X := Iff.rfl

end AccessibilityAndPresentability

section StabilityAndSiftedness

/-- A vertex `z` of a simplicial set `C` is a zero vertex when it is both initial and terminal. -/
def IsZeroVertex (C : SSet.{u}) (z : C _⦋0⦌) : Prop :=
  C.IsInitialVertex z ∧ C.IsTerminalVertex z

@[simp, grind =] lemma isZeroVertex_iff (C : SSet.{u}) (z : C _⦋0⦌) :
    IsZeroVertex C z ↔ C.IsInitialVertex z ∧ C.IsTerminalVertex z := Iff.rfl

/-- A simplicial set `C` is pointed when it admits a zero vertex. -/
def IsPointed (C : SSet.{u}) : Prop := ∃ z : C _⦋0⦌, IsZeroVertex C z

@[simp, grind =] lemma isPointed_iff (C : SSet.{u}) :
    IsPointed C ↔ ∃ z : C _⦋0⦌, IsZeroVertex C z := Iff.rfl

private def pbCoord (i : Fin 3) : Fin 2 × Fin 2 :=
  if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)

private def poCoord (i : Fin 3) : Fin 2 × Fin 2 :=
  if i = 0 then (0, 0) else if i = 1 then (1, 0) else (0, 1)

private lemma pbCoord_mono (s : (Λ[2, 2] : SSet.{u}) _⦋1⦌) :
    (pbCoord (s.1 0)).1 ≤ (pbCoord (s.1 1)).1 ∧ (pbCoord (s.1 0)).2 ≤ (pbCoord (s.1 1)).2 := by
  have hle : s.1 0 ≤ s.1 1 := (stdSimplex.asOrderHom s.1).monotone (by decide)
  obtain ⟨j, hj2, hnot⟩ := (mem_horn_iff_notMem_range s.1 2).1 s.2
  have hne : ¬ (s.1 0 = 0 ∧ s.1 1 = 1) := by
    rintro ⟨h0, h1⟩; fin_cases j; exacts [hnot ⟨0, h0⟩, hnot ⟨1, h1⟩, hj2 rfl]
  generalize s.1 0 = a at hle hne ⊢; generalize s.1 1 = b at hle hne ⊢
  fin_cases a <;> fin_cases b <;> simp_all [pbCoord]

private lemma poCoord_mono (s : (Λ[2, 0] : SSet.{u}) _⦋1⦌) :
    (poCoord (s.1 0)).1 ≤ (poCoord (s.1 1)).1 ∧ (poCoord (s.1 0)).2 ≤ (poCoord (s.1 1)).2 := by
  have hle : s.1 0 ≤ s.1 1 := (stdSimplex.asOrderHom s.1).monotone (by decide)
  obtain ⟨j, hj0, hnot⟩ := (mem_horn_iff_notMem_range s.1 0).1 s.2
  have hne : ¬ (s.1 0 = 1 ∧ s.1 1 = 2) := by
    rintro ⟨h0, h1⟩; fin_cases j; exacts [hj0 rfl, hnot ⟨0, h0⟩, hnot ⟨1, h1⟩]
  generalize s.1 0 = a at hle hne ⊢; generalize s.1 1 = b at hle hne ⊢
  fin_cases a <;> fin_cases b <;> simp_all [poCoord]

private lemma horn_edge_face {n : ℕ} {q : Δ[n] ⟶ Δ[1]} {c : Fin 2} {i : Fin 3}
    (g : (joinFiber q c : SSet.{u}) ⟶ (Λ[2, i] : SSet.{u})) {a b : Fin (n + 1)} (hab : a ≤ b)
    (he : stdSimplex.edge n a b hab ∈ (joinFiber q c).obj (op ⦋1⦌))
    (k : Fin 2) {v : Fin (n + 1)} (hv : yonedaEquiv q v = c)
    (hface : (Δ[n] : SSet.{u}).map (SimplexCategory.δ k).op (stdSimplex.edge n a b hab) =
      stdSimplex.obj₀Equiv.symm v) :
    (g.app (op ⦋1⦌) ⟨_, he⟩).1 ((SimplexCategory.δ k).toOrderHom 0) =
      (g.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm v,
        (obj₀Equiv_symm_mem_joinFiber_iff q c v).2 hv⟩).1 0 := by
  have hn := congrArg (fun z : (Λ[2, i] : SSet.{u}) _⦋0⦌ ↦ z.1 0)
    (NatTrans.naturality_apply g (SimplexCategory.δ k).op ⟨_, he⟩)
  exact hn.symm.trans (congrArg (fun w ↦ (g.app (op ⦋0⦌) w).1 0) (Subtype.ext hface))

private lemma horn_edge_endpoints {n : ℕ} {q : Δ[n] ⟶ Δ[1]} {c : Fin 2} {i : Fin 3}
    (g : (joinFiber q c : SSet.{u}) ⟶ (Λ[2, i] : SSet.{u}))
    {a b : Fin (n + 1)} (hab : a ≤ b) (ha : yonedaEquiv q a = c) (hb : yonedaEquiv q b = c) :
    let he : stdSimplex.edge n a b hab ∈ (joinFiber q c).obj (op ⦋1⦌) :=
      (mem_joinFiber_iff q c _).2 fun t ↦ by fin_cases t <;> simpa [stdSimplex.hom_app_apply]
    (g.app (op ⦋1⦌) ⟨_, he⟩).1 0 = (g.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm a, (obj₀Equiv_symm_mem_joinFiber_iff q c a).2 ha⟩).1 0 ∧
      (g.app (op ⦋1⦌) ⟨_, he⟩).1 1 = (g.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm b, (obj₀Equiv_symm_mem_joinFiber_iff q c b).2 hb⟩).1 0 :=
  ⟨horn_edge_face g hab _ 1 ha (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl),
   horn_edge_face g hab _ 0 hb (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)⟩

private def toSquareOfVertices {X : SSet.{u}}
    (f : ∀ {n : ℕ}, X _⦋n⦌ → Fin (n + 1) → Fin 2 × Fin 2)
    (hmono : ∀ {n : ℕ} (s : X _⦋n⦌) {a b : Fin (n + 1)}, a ≤ b →
      (f s a).1 ≤ (f s b).1 ∧ (f s a).2 ≤ (f s b).2)
    (hnat : ∀ {n m : ℕ} (φ : op ⦋n⦌ ⟶ op ⦋m⦌) (s : X _⦋n⦌) (j : Fin (m + 1)),
      f (X.map φ s) j = f s (φ.unop.toOrderHom j)) :
    X ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app := fun ⟨⟨_⟩⟩ ↦ ↾fun s ↦
    (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun j ↦ (f s j).1, fun _ _ h ↦ (hmono s h).1⟩),
     stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun j ↦ (f s j).2, fun _ _ h ↦ (hmono s h).2⟩))
  naturality := fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ φ ↦ by
    ext s
    exact Prod.ext (stdSimplex.ext _ _ fun j ↦ congrArg Prod.fst (hnat φ s j))
      (stdSimplex.ext _ _ fun j ↦ congrArg Prod.snd (hnat φ s j))

private lemma joinData_precomp_p_apply {A B : SSet.{u}} {n m : ℕ} (φ : op ⦋n⦌ ⟶ op ⦋m⦌)
    (d : (Δ[n] : SSet.{u}).JoinData A B) (j : Fin (m + 1)) :
    yonedaEquiv (d.precomp (SSet.stdSimplex.map φ.unop)).p j =
      yonedaEquiv d.p (φ.unop.toOrderHom j) := by
  rw [JoinData.precomp_p, ← yonedaEquiv_naturality]; rfl

private def pbVertex {n : ℕ} (d : (Δ[n] : SSet.{u}).JoinData Δ[0] (Λ[2, 2] : SSet.{u}))
    (j : Fin (n + 1)) : Fin 2 × Fin 2 :=
  if h : yonedaEquiv d.p j = 1 then
    pbCoord ((d.right.app (op ⦋0⦌)
      ⟨stdSimplex.obj₀Equiv.symm j, (obj₀Equiv_symm_mem_joinFiber_iff d.p 1 j).2 h⟩).1 0)
  else (0, 0)

/-- Canonical comparison map `Δ[0] ⋆ Λ[2, 2] ⟶ Δ[1] ⊗ Δ[1]` sending the cone vertex to `(0, 0)`
and `0, 1, 2` of `Λ[2, 2]` to `(1, 0), (0, 1), (1, 1)`. -/
def pullbackConeToSquare :
    join (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  toSquareOfVertices (fun s ↦ pbVertex (join.objEquiv s))
    (fun s a b hab ↦ by
      dsimp only [pbVertex]; split_ifs with ha hb hb
      · obtain ⟨h0, h1⟩ := horn_edge_endpoints (join.objEquiv s).right hab ha hb
        rw [← h0, ← h1]; exact pbCoord_mono _
      · have hle : yonedaEquiv (join.objEquiv s).p a ≤ yonedaEquiv (join.objEquiv s).p b :=
          (stdSimplex.asOrderHom (yonedaEquiv (join.objEquiv s).p)).monotone hab
        rw [ha] at hle; exact absurd (le_antisymm (Fin.le_last _) hle) hb
      · exact ⟨Fin.zero_le _, Fin.zero_le _⟩
      · exact ⟨le_rfl, le_rfl⟩)
    (fun φ s j ↦ by
      rw [join.objEquiv_map]; have hp := joinData_precomp_p_apply φ (join.objEquiv s) j
      dsimp only [pbVertex]; split_ifs with h₁ h₂ h₂
      · refine congrArg (fun z : (Λ[2, 2] : SSet.{u}) _⦋0⦌ ↦ pbCoord (z.1 0)) ?_
        rw [JoinData.precomp_right_app]; congr 1
      · exact absurd (hp.symm.trans h₁) h₂
      · exact absurd (hp.trans h₂) h₁
      · rfl)

private def poVertex {n : ℕ} (d : (Δ[n] : SSet.{u}).JoinData (Λ[2, 0] : SSet.{u}) Δ[0])
    (j : Fin (n + 1)) : Fin 2 × Fin 2 :=
  if h : yonedaEquiv d.p j = 0 then
    poCoord ((d.left.app (op ⦋0⦌)
      ⟨stdSimplex.obj₀Equiv.symm j, (obj₀Equiv_symm_mem_joinFiber_iff d.p 0 j).2 h⟩).1 0)
  else (1, 1)

/-- Canonical comparison map `Λ[2, 0] ⋆ Δ[0] ⟶ Δ[1] ⊗ Δ[1]` sending `0, 1, 2` of `Λ[2, 0]` to
`(0, 0), (1, 0), (0, 1)` and the cocone vertex to `(1, 1)`. -/
def pushoutCoconeToSquare :
    join (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  toSquareOfVertices (fun s ↦ poVertex (join.objEquiv s))
    (fun s a b hab ↦ by
      dsimp only [poVertex]; split_ifs with ha hb hb
      · obtain ⟨h0, h1⟩ := horn_edge_endpoints (join.objEquiv s).left hab ha hb
        rw [← h0, ← h1]; exact poCoord_mono _
      · exact ⟨Fin.le_last _, Fin.le_last _⟩
      · have hle : yonedaEquiv (join.objEquiv s).p a ≤ yonedaEquiv (join.objEquiv s).p b :=
          (stdSimplex.asOrderHom (yonedaEquiv (join.objEquiv s).p)).monotone hab
        rw [hb] at hle; exact absurd (le_antisymm hle (Fin.zero_le _)) ha
      · exact ⟨le_rfl, le_rfl⟩)
    (fun φ s j ↦ by
      rw [join.objEquiv_map]; have hp := joinData_precomp_p_apply φ (join.objEquiv s) j
      dsimp only [poVertex]; split_ifs with h₁ h₂ h₂
      · refine congrArg (fun z : (Λ[2, 0] : SSet.{u}) _⦋0⦌ ↦ poCoord (z.1 0)) ?_
        rw [JoinData.precomp_left_app]; congr 1
      · exact absurd (hp.symm.trans h₁) h₂
      · exact absurd (hp.trans h₂) h₁
      · rfl)

/-- Pointwise vertex formula for `pullbackConeToSquare`. -/
lemma pullbackConeToSquare_app_apply {n : ℕ}
    (s : (join (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})) _⦋n⦌) (j : Fin (n + 1)) :
    (((pullbackConeToSquare.app (op ⦋n⦌) s).1 j,
      (pullbackConeToSquare.app (op ⦋n⦌) s).2 j) : Fin 2 × Fin 2) =
      if h : yonedaEquiv (join.objEquiv s).p j = 1 then
        let i := ((join.objEquiv s).right.app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm j,
            (obj₀Equiv_symm_mem_joinFiber_iff (join.objEquiv s).p 1 j).2 h⟩).1 0
        if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)
      else (0, 0) := by
  change (pbVertex (join.objEquiv s) j) = _
  simp only [pbVertex, pbCoord]

/-- Pointwise vertex formula for `pushoutCoconeToSquare`. -/
lemma pushoutCoconeToSquare_app_apply {n : ℕ}
    (s : (join (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) _⦋n⦌) (j : Fin (n + 1)) :
    (((pushoutCoconeToSquare.app (op ⦋n⦌) s).1 j,
      (pushoutCoconeToSquare.app (op ⦋n⦌) s).2 j) : Fin 2 × Fin 2) =
      if h : yonedaEquiv (join.objEquiv s).p j = 0 then
        let i := ((join.objEquiv s).left.app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm j,
            (obj₀Equiv_symm_mem_joinFiber_iff (join.objEquiv s).p 0 j).2 h⟩).1 0
        if i = 0 then (0, 0) else if i = 1 then (1, 0) else (0, 1)
      else (1, 1) := by
  change (poVertex (join.objEquiv s) j) = _
  simp only [poVertex, poCoord]

/-- The underlying cospan `Λ[2, 2] ⟶ C` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
@[expose] def cospanOfSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Λ[2, 2] : SSet.{u}) ⟶ C := join.inr Δ[0] (Λ[2, 2] : SSet.{u}) ≫ pullbackConeToSquare ≫ σ

/-- Propositional unfolding of `SSet.cospanOfSquare`. -/
lemma cospanOfSquare_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    cospanOfSquare σ = join.inr Δ[0] (Λ[2, 2] : SSet.{u}) ≫ pullbackConeToSquare ≫ σ := rfl

/-- The cone vertex in `slice (cospanOfSquare σ)` associated to `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
def pullbackConeOfSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (slice (cospanOfSquare σ)) _⦋0⦌ := slice.objEquiv.symm ⟨pullbackConeToSquare ≫ σ, rfl⟩

/-- Propositional unfolding of `SSet.pullbackConeOfSquare`. -/
lemma pullbackConeOfSquare_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    pullbackConeOfSquare σ = slice.objEquiv.symm ⟨pullbackConeToSquare ≫ σ, rfl⟩ := by rfl

/-- `σ : Δ[1] ⊗ Δ[1] ⟶ C` is a pullback square when `pullbackConeOfSquare σ` is a limit cone. -/
def IsPullbackSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
  slice.IsLimit (cospanOfSquare σ) (pullbackConeOfSquare σ)

@[simp, grind =] lemma isPullbackSquare_iff {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔ slice.IsLimit (cospanOfSquare σ) (pullbackConeOfSquare σ) := Iff.rfl

/-- The underlying span `Λ[2, 0] ⟶ C` of a commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
@[expose] def spanOfSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Λ[2, 0] : SSet.{u}) ⟶ C := join.inl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ pushoutCoconeToSquare ≫ σ

/-- Propositional unfolding of `SSet.spanOfSquare`. -/
lemma spanOfSquare_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    spanOfSquare σ = join.inl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ pushoutCoconeToSquare ≫ σ := rfl

/-- The cocone vertex in `coslice (spanOfSquare σ)` associated to `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
noncomputable def pushoutCoconeOfSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (coslice (spanOfSquare σ)) _⦋0⦌ := coslice.objEquiv.symm ⟨pushoutCoconeToSquare ≫ σ, rfl⟩

/-- Propositional unfolding of `SSet.pushoutCoconeOfSquare`. -/
lemma pushoutCoconeOfSquare_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    pushoutCoconeOfSquare σ = coslice.objEquiv.symm ⟨pushoutCoconeToSquare ≫ σ, rfl⟩ := by rfl

/-- `σ : Δ[1] ⊗ Δ[1] ⟶ C` is a pushout square when `pushoutCoconeOfSquare σ` is a colimit. -/
def IsPushoutSquare {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
  coslice.IsColimit (spanOfSquare σ) (pushoutCoconeOfSquare σ)

@[simp, grind =] lemma isPushoutSquare_iff {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ coslice.IsColimit (spanOfSquare σ) (pushoutCoconeOfSquare σ) := Iff.rfl

/-- `C` is a stable $\infty$-category (Lurie HA Definition 1.1.1.9 and Proposition 1.1.3.4) when it
is a pointed quasicategory with finite limits and colimits where pullback and pushout squares
coincide. -/
def IsStable (C : SSet.{u}) : Prop :=
  Quasicategory C ∧ IsPointed C ∧ HasFiniteLimits C ∧ HasFiniteColimits C ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ↔ IsPushoutSquare σ

@[simp, grind =] lemma isStable_iff (C : SSet.{u}) :
    IsStable C ↔ Quasicategory C ∧ IsPointed C ∧ HasFiniteLimits C ∧ HasFiniteColimits C ∧
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ ↔ IsPushoutSquare σ := Iff.rfl

/-- `F : C ⟶ D` is exact when it preserves finite limits and colimits (HA Definition 1.1.4.1). -/
def IsExactFunctor {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  PreservesFiniteLimits F ∧ PreservesFiniteColimits F

@[simp, grind =] lemma isExactFunctor_iff {C D : SSet.{u}} (F : C ⟶ D) :
    IsExactFunctor F ↔ PreservesFiniteLimits F ∧ PreservesFiniteColimits F := Iff.rfl

/-- The identity map is exact. -/
theorem IsExactFunctor.id (C : SSet.{u}) : IsExactFunctor (𝟙 C) :=
  ⟨PreservesFiniteLimits.id C, PreservesFiniteColimits.id C⟩

/-- Composites of exact functors are exact. -/
theorem IsExactFunctor.comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsExactFunctor F) (hG : IsExactFunctor G) : IsExactFunctor (F ≫ G) :=
  ⟨hF.1.comp hG.1, hF.2.comp hG.2⟩

/-- The diagonal coslice `K ×_{K ⊗ K} (K ⊗ K)_{(x, y)/}` for vertices `x y : K _⦋0⦌`. -/
noncomputable def diagonalCoslice (K : SSet.{u}) (x y : K _⦋0⦌) : SSet.{u} :=
  Limits.pullback (lift (𝟙 K) (𝟙 K))
    (coslice.π (const ((x, y) : (K ⊗ K) _⦋0⦌) : Δ[0] ⟶ K ⊗ K))

/-- Propositional unfolding of `SSet.diagonalCoslice`. -/
lemma diagonalCoslice_def (K : SSet.{u}) (x y : K _⦋0⦌) :
    diagonalCoslice K x y = Limits.pullback (lift (𝟙 K) (𝟙 K))
      (coslice.π (const ((x, y) : (K ⊗ K) _⦋0⦌) : Δ[0] ⟶ K ⊗ K)) := by rfl

/-- `K` is a sifted $\infty$-category (Lurie HTT Definition 5.5.8.1 and Theorem 4.1.3.1) when `K`
is a nonempty quasicategory and every diagonal coslice `diagonalCoslice K x y` is weakly
contractible. -/
def IsSifted (K : SSet.{u}) : Prop :=
  Quasicategory K ∧ K.Nonempty ∧ ∀ x y : K _⦋0⦌, IsWeaklyContractible (diagonalCoslice K x y)

@[simp, grind =] lemma isSifted_iff (K : SSet.{u}) :
    IsSifted K ↔ Quasicategory K ∧ K.Nonempty ∧
      ∀ x y : K _⦋0⦌, IsWeaklyContractible (diagonalCoslice K x y) :=
  Iff.rfl

end StabilityAndSiftedness

/-! ### 6. Base-case and sharpness witnesses (under standard Lean axioms) -/

section Witnesses

private noncomputable def isTerminalSliceOfIsTerminal {K X : SSet.{u}} (hX : IsTerminal X)
    (p : K ⟶ X) : IsTerminal (slice p) :=
  IsTerminal.ofUniqueHom (fun _ ↦ slice.homEquiv.symm ⟨hX.from _, hX.hom_ext _ _⟩)
    (fun _ _ ↦ slice.hom_ext (hX.hom_ext _ _))

private noncomputable def isTerminalCosliceOfIsTerminal {K X : SSet.{u}} (hX : IsTerminal X)
    (p : K ⟶ X) : IsTerminal (coslice p) :=
  IsTerminal.ofUniqueHom (fun _ ↦ coslice.homEquiv.symm ⟨hX.from _, hX.hom_ext _ _⟩)
    (fun _ _ ↦ coslice.hom_ext (hX.hom_ext _ _))

private lemma isZeroVertex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (x : X _⦋0⦌) :
    IsZeroVertex X x := by
  let e : (Δ[0] : SSet.{u}) ≅ X := IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ hX
  have hx : e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x :=
    yonedaEquiv.symm.injective (hX.hom_ext _ _)
  exact ⟨hx ▸ (stdSimplex.isInitialVertex_zero 0).map_iso e,
    hx ▸ (stdSimplex.isTerminalVertex_last 0).map_iso e⟩

/-- The standard `0`-simplex `Δ[0]` is pointed. -/
theorem isPointed_stdSimplex_zero : IsPointed (Δ[0] : SSet.{u}) :=
  ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isInitialVertex_zero 0,
    stdSimplex.isTerminalVertex_last 0⟩

/-- The standard `0`-simplex `Δ[0]` is a stable $\infty$-category. -/
theorem isStable_stdSimplex_zero : IsStable (Δ[0] : SSet.{u}) := by
  have hT₀ := stdSimplex.isTerminalObj₀.{u}
  refine ⟨inferInstance, isPointed_stdSimplex_zero, fun _ _ p ↦ ?_, fun _ _ p ↦ ?_, fun _ ↦ ?_⟩
  · let hT := isTerminalSliceOfIsTerminal hT₀ p
    exact ⟨_, (slice.isLimit_iff _).2
      (isZeroVertex_of_isTerminal hT ((hT.from Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).2⟩
  · let hT := isTerminalCosliceOfIsTerminal hT₀ p
    exact ⟨_, (coslice.isColimit_iff _).2
      (isZeroVertex_of_isTerminal hT ((hT.from Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).1⟩
  · exact ⟨fun _ ↦ (coslice.isColimit_iff _).2
        (isZeroVertex_of_isTerminal (isTerminalCosliceOfIsTerminal hT₀ _) _).1,
      fun _ ↦ (slice.isLimit_iff _).2
        (isZeroVertex_of_isTerminal (isTerminalSliceOfIsTerminal hT₀ _) _).2⟩

/-- The standard `0`-simplex `Δ[0]` is sifted. -/
theorem isSifted_stdSimplex_zero : IsSifted (Δ[0] : SSet.{u}) := by
  refine ⟨inferInstance, ⟨stdSimplex.obj₀Equiv.symm 0⟩, fun x y ↦ ?_⟩
  have hT₀ := stdSimplex.isTerminalObj₀.{u}
  have hT_prod : IsTerminal ((Δ[0] : SSet.{u}) ⊗ Δ[0]) :=
    IsTerminal.ofUniqueHom (fun Z ↦ lift (hT₀.from Z) (hT₀.from Z))
      (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hT₀.hom_ext _ _) (hT₀.hom_ext _ _))
  have hT_cosl := isTerminalCosliceOfIsTerminal hT_prod
    (const ((x, y) : ((Δ[0] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌) : Δ[0] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[0])
  have hT_diag : IsTerminal (diagonalCoslice (Δ[0] : SSet.{u}) x y) :=
    IsTerminal.ofUniqueHom (fun Z ↦ Limits.pullback.lift (hT₀.from Z) (hT_cosl.from Z)
      (hT_prod.hom_ext _ _)) (fun _ _ ↦ Limits.pullback.hom_ext (hT₀.hom_ext _ _)
        (hT_cosl.hom_ext _ _))
  exact IsWeaklyContractible.of_iso (IsTerminal.uniqueUpToIso hT₀ hT_diag)

private lemma not_isInitialVertex_nerve_discrete_bool
    (z : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌) :
    ¬ (nerve (Discrete (ULift.{u} Bool))).IsInitialVertex z := by
  intro hz
  obtain ⟨e₀⟩ := hz.nonempty_edge (nerveEquiv.symm (Discrete.mk (ULift.up false)))
  obtain ⟨e₁⟩ := hz.nonempty_edge (nerveEquiv.symm (Discrete.mk (ULift.up true)))
  have h₀ := Discrete.eq_of_hom (nerve.homEquiv e₀)
  have h₁ := Discrete.eq_of_hom (nerve.homEquiv e₁)
  rw [Equiv.apply_symm_apply] at h₀ h₁
  exact Bool.false_ne_true (congrArg ULift.down (h₀.symm.trans h₁))

/-- The nerve of `Discrete (ULift Bool)` is not pointed (it has no initial vertex). -/
theorem not_isPointed_nerve_discrete_bool : ¬ IsPointed (nerve (Discrete (ULift.{u} Bool))) :=
  fun ⟨z, hz, _⟩ ↦ not_isInitialVertex_nerve_discrete_bool z hz

/-- The nerve of `Discrete (ULift Bool)` is not stable. -/
theorem not_isStable_nerve_discrete_bool : ¬ IsStable (nerve (Discrete (ULift.{u} Bool))) :=
  fun h ↦ not_isPointed_nerve_discrete_bool h.2.1

/-- The nerve of `Discrete (ULift Bool)` does not admit all small colimits. -/
theorem not_hasSmallColimits_nerve_discrete_bool :
    ¬ HasSmallColimits (nerve (Discrete (ULift.{u + 1} Bool))) := by
  intro hcolim
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ (uliftFunctor.{u + 1, u}.obj K).Nonempty := fun ⟨v⟩ ↦ v.down.2
  let p : uliftFunctor.{u + 1, u}.obj K ⟶ nerve (Discrete (ULift.{u + 1} Bool)) :=
    (isInitialOfNotNonempty hK).to _
  obtain ⟨c, hc⟩ := hcolim K p
  exact not_isInitialVertex_nerve_discrete_bool _
    ((coslice.isColimit_iff_isInitialVertex_π p hK c).1 hc)

/-- The nerve of `Discrete (ULift Bool)` is not presentable. -/
theorem not_isPresentable_nerve_discrete_bool :
    ¬ IsPresentable (nerve (Discrete (ULift.{u + 1} Bool))) :=
  fun h ↦ not_hasSmallColimits_nerve_discrete_bool h.2.2.1

/-- The nerve of `Discrete (ULift Bool)` is not sifted. -/
theorem not_isSifted_nerve_discrete_bool : ¬ IsSifted (nerve (Discrete (ULift.{u} Bool))) := by
  intro hs
  let B : SSet.{u} := nerve (Discrete (ULift.{u} Bool))
  let x : B _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up false))
  let y : B _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up true))
  let δ : B ⟶ B ⊗ B := lift (𝟙 B) (𝟙 B)
  let πxy : coslice (const ((x, y) : (B ⊗ B) _⦋0⦌) : Δ[0] ⟶ B ⊗ B) ⟶ B ⊗ B := coslice.π _
  obtain ⟨v⟩ := (hs.2.2 x y).nonempty
  let z : B _⦋0⦌ := (Limits.pullback.fst δ πxy).app (op ⦋0⦌) v
  let w := (Limits.pullback.snd δ πxy).app (op ⦋0⦌) v
  let xy : (B ⊗ B) _⦋0⦌ := (x, y); let zz : (B ⊗ B) _⦋0⦌ := (z, z)
  have hcond : πxy.app (op ⦋0⦌) w = zz := by
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.pullback.condition (f := δ) (g := πxy)) (op ⦋0⦌)) v
    change (δ.app (op ⦋0⦌)) z = πxy.app (op ⦋0⦌) w at hc
    exact hc.symm.trans (Prod.ext rfl rfl)
  let e : (B ⊗ B).Edge xy zz := (join.coneEdgeEquiv zz xy)
    ⟨(coslice.objEquiv w).1, (coslice.objEquiv w).2, yonedaEquiv.injective
      (by rw [yonedaEquiv_const, ← coslice.π_app, hcond])⟩
  have h₀ := Discrete.eq_of_hom (nerve.homEquiv (e.map (fst B B)))
  have h₁ := Discrete.eq_of_hom (nerve.homEquiv (e.map (snd B B)))
  change (nerveEquiv x).as = (nerveEquiv z).as at h₀
  change (nerveEquiv y).as = (nerveEquiv z).as at h₁
  rw [Equiv.apply_symm_apply] at h₀ h₁
  exact Bool.false_ne_true (congrArg ULift.down (h₀.trans h₁.symm))

/-- Nontrivial positive and negative witnesses for `SSet.AreEquivalentVertices`. -/
theorem exists_nontrivial_areEquivalentVertices_and_not :
    (Nontrivial (coherentIso.{u} _⦋0⦌) ∧ coherentIso.x₀.{u} ≠ coherentIso.x₁ ∧
      AreEquivalentVertices coherentIso.{u} coherentIso.x₀ coherentIso.x₁) ∧
    (Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧ ¬ AreEquivalentVertices (Δ[1] : SSet.{u})
      (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)) := by
  refine ⟨⟨inferInstance, fun h ↦ ?_, ⟨⟨coherentIso.hom, coherentIso.invStructHom.isEquivalence⟩⟩⟩,
    ⟨inferInstance, fun ⟨⟨e, he⟩⟩ ↦ ?_⟩⟩
  · have h' : WalkingIso.zero.{u} = WalkingIso.one.{u} :=
      congrArg (fun z : ComposableArrows WalkingIso.{u} 0 ↦ z.obj 0) h
    have h'' := congrArg WalkingIso.equivBool h'
    simp [WalkingIso.equivBool, WalkingIso.zero, WalkingIso.one] at h''
  · have hne : Nonempty ((Δ[1] : SSet.{u}).Edge
        (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0)) := ⟨he.invStruct.inv⟩
    rw [stdSimplex.nonempty_edge_iff] at hne; exact absurd hne (by decide)

/-- Nontrivial positive and negative witnesses for `SSet.IsInfinityAdjunction` and
`SSet.IsCategoricalEquivalenceMap`. -/
theorem exists_nontrivial_isInfinityAdjunction_and_not :
    (Nontrivial ((nerve (ULift.{u} (Fin 2))) _⦋0⦌) ∧
      IsInfinityAdjunction
        (CategoryTheory.nerveMap ((Functor.const _).obj (ULift.up (0 : Fin 2))))
        (CategoryTheory.nerveMap ((Functor.const _).obj (ULift.up (1 : Fin 2)))) ∧
      ¬ IsCategoricalEquivalenceMap
        (CategoryTheory.nerveMap
          ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up (0 : Fin 2))))) ∧
    (Nontrivial ((nerve (Discrete (ULift.{u} Bool))) _⦋0⦌) ∧
      ¬ IsInfinityAdjunction
        (CategoryTheory.nerveMap ((Functor.const _).obj (Discrete.mk (ULift.up false))))
        (CategoryTheory.nerveMap
          ((Functor.const (Discrete (ULift.{u} Bool))).obj (Discrete.mk (ULift.up true))))) :=
  ⟨⟨inferInstance, isInfinityAdjunction_nerveMap_of_adjunction QCat.uliftFinTwoConstAdj,
      fun h ↦ QCat.not_isCategoricalEquivalence_nerve_constZero
        ((isCategoricalEquivalenceMap_iff _).1 h)⟩,
   ⟨inferInstance, fun ⟨adj⟩ ↦
      QCat.isEmpty_adjunction_nerve_discrete_constFalse_constTrue.false adj⟩⟩

end Witnesses

end SSet
