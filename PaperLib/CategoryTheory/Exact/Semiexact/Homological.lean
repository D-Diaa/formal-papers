module

public import PaperLib.CategoryTheory.Exact.Semiexact.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Grandis Homological Categories, Cancellation Laws, and the Composition Lemma

Given a category `C` and a morphism property `N : MorphismProperty C`, this module develops the
second and third stages of Marco Grandis's hierarchy of non-additive homological categories:
`ex2`-categories (`PaperLib.CategoryTheory.MorphismProperty.IsEx2`), in which `idealKernels N` and
`idealCokernels N` are closed under composition, and Grandis homological (`ex3`) categories
(`PaperLib.CategoryTheory.MorphismProperty.IsGrandisHomological`), in which compatible
kernel-cokernel pairs admit subquotient homology factorizations.

We establish the behavior of images and coimages under composition with kernels and cokernels,
prove that composition stability of kernels (resp. cokernels) makes the normal comparison morphism
`normalMor N α` an `N`-ideal epimorphism (resp. `N`-ideal monomorphism), prove both unconditional
mono/epi triangle cancellation and guarded composite cancellation for kernels and cokernels (with
specialization to pointed preadditive categories), prove the equivalence between the subquotient
homology axiom (Axiom 4) and pullback/pushout stability of `(idealCokernels, idealKernels)` pairs
(Axiom `4*`) together with the abelian model `(zeroIdeal C)`, establish base change of exact
morphisms and `N`-ideal monomorphy of induced cokernel morphisms along kernel pullbacks, and prove
the six-term Composition Lemma for composable morphisms `f ≫ g`.

## Main declarations

- `PaperLib.CategoryTheory.MorphismProperty.isIdealKernel_im_comp_coker`,
  `PaperLib.CategoryTheory.MorphismProperty.subobject_im_comp_eq`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealCokernel_ker_comp_coim`,
  `PaperLib.CategoryTheory.MorphismProperty.exists_iso_coim_comp`.
- `PaperLib.CategoryTheory.MorphismProperty.isIdealEpi_normalMor`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealMono_normalMor`.
- `PaperLib.CategoryTheory.MorphismProperty.IsEx2`,
  `PaperLib.CategoryTheory.MorphismProperty.IsGrandisHomological`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealExactMor_comp_of_ker_coker_mem`.
- `PaperLib.CategoryTheory.MorphismProperty.IsIdealKernel.of_comp_mono`,
  `PaperLib.CategoryTheory.MorphismProperty.idealKernels_of_comp_mono`,
  `PaperLib.CategoryTheory.MorphismProperty.IsIdealCokernel.of_epi_comp`,
  `PaperLib.CategoryTheory.MorphismProperty.idealCokernels_of_epi_comp`,
  `PaperLib.CategoryTheory.MorphismProperty.idealKernels_of_comp_of_idealEpis_le_epimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.idealCokernels_of_comp_of_idealMonos_le_monomorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.idealKernels_zeroIdeal_of_comp`,
  `PaperLib.CategoryTheory.MorphismProperty.idealCokernels_zeroIdeal_of_comp`.
- `PaperLib.CategoryTheory.MorphismProperty.idealCokernels_snd_of_isPullback`,
  `PaperLib.CategoryTheory.MorphismProperty.idealKernels_inr_of_isPushout`,
  `PaperLib.CategoryTheory.MorphismProperty.isGrandisHomological_iff_pullback_pushout`,
  `PaperLib.CategoryTheory.MorphismProperty.instIsEx2ZeroIdealOfAbelian`,
  `PaperLib.CategoryTheory.MorphismProperty.instIsGrandisHomologicalZeroIdealOfAbelian`.
- `PaperLib.CategoryTheory.MorphismProperty.isIdealExactMor_of_isPullback`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealExactMor_of_isPushout`.
- `PaperLib.CategoryTheory.MorphismProperty.kerMap`,
  `PaperLib.CategoryTheory.MorphismProperty.cokerMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealMono_cokerMap_of_isPullback`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealEpi_kerMap_of_isPushout`.
- `PaperLib.CategoryTheory.MorphismProperty.compKerLeft`,
  `PaperLib.CategoryTheory.MorphismProperty.compKerRight`,
  `PaperLib.CategoryTheory.MorphismProperty.compConnecting`,
  `PaperLib.CategoryTheory.MorphismProperty.compCokerLeft`,
  `PaperLib.CategoryTheory.MorphismProperty.compCokerRight`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealKernel_compKerLeft`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealCokernel_compCokerRight`,
  `PaperLib.CategoryTheory.MorphismProperty.isExactAt_compKerRight_compConnecting`,
  `PaperLib.CategoryTheory.MorphismProperty.isExactAt_compConnecting_compCokerLeft`.

## References

- Marco Grandis, *On the categorical foundations of homological and homotopical algebra*,
  Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- Marco Grandis, *Homological Algebra: The Interplay of Homology with Distributive Lattices
  and Orthodox Semigroups*, World Scientific, Hackensack, NJ, 2012, ISBN 978-981-4407-06-9.
- Marco Grandis, *Homological Algebra in Strongly Non-Abelian Settings*, World Scientific,
  Hackensack, NJ, 2013, ISBN 978-981-4425-91-9.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.

-/

public section

open CategoryTheory Opposite Limits
open CategoryTheory.MorphismProperty (monomorphisms epimorphisms RespectsIso)

namespace PaperLib.CategoryTheory

namespace MorphismProperty

universe v u

/-! ## Images and coimages of composites under composition stability -/

section ImCoimComp
variable {C : Type u} [Category.{v} C] (N : MorphismProperty C) [IsSemiexact N] {X Y Z : C}

/-- When `idealKernels N` is closed under composition and `g` belongs to `idealKernels N`, the
composite `im N f ≫ g` is an `N`-ideal kernel of `coker N (f ≫ g)`. -/
theorem isIdealKernel_im_comp_coker [(idealKernels N).IsStableUnderComposition] (f : X ⟶ Y)
    {g : Y ⟶ Z} (hg : idealKernels N g) :
    IsIdealKernel N (im N f ≫ g) (coker N (f ≫ g)) := by
  obtain ⟨_, _, hk⟩ := (idealKernels N).comp_mem (im N f) g (idealKernels_im N f) hg
  exact IsIdealKernel.isIdealKernel_of_isIdealCokernel hk
    ((isIdealCokernel_im_comp_iff N f g (coker N (f ≫ g))).2 (coker_isIdealCokernel N (f ≫ g)))

/-- Canonical isomorphism identifying `im N (f ≫ g)` with `im N f ≫ g` when `g` belongs to
`idealKernels N` and `idealKernels N` is closed under composition. -/
theorem exists_iso_im_comp [(idealKernels N).IsStableUnderComposition] (f : X ⟶ Y) {g : Y ⟶ Z}
    (hg : idealKernels N g) :
    ∃ e : imObj N (f ≫ g) ≅ imObj N f, e.hom ≫ im N f ≫ g = im N (f ≫ g) := by
  have him := isIdealKernel_im_comp_coker N f hg
  exact ⟨(im_isIdealKernel N (f ≫ g)).uniqueIso him,
    (im_isIdealKernel N (f ≫ g)).uniqueIso_hom_comp him⟩

/-- When `idealKernels N` is closed under composition and `g` belongs to `idealKernels N`, one has
`Subobject.mk (im N (f ≫ g)) = Subobject.mk (im N f ≫ g)` as subobjects of `Z`. -/
theorem subobject_im_comp_eq [(idealKernels N).IsStableUnderComposition] (f : X ⟶ Y) {g : Y ⟶ Z}
    (hg : idealKernels N g) :
    Subobject.mk (im N (f ≫ g)) =
      @Subobject.mk _ _ _ _ (im N f ≫ g) (by have := idealKernels_mono hg; infer_instance) := by
  have : Mono g := idealKernels_mono hg
  obtain ⟨e, he⟩ := exists_iso_im_comp N f hg
  exact Subobject.mk_eq_mk_of_comm _ _ e he

/-- When `idealCokernels N` is closed under composition and `f` belongs to `idealCokernels N`, the
composite `f ≫ coim N g` is an `N`-ideal cokernel of `ker N (f ≫ g)`. -/
theorem isIdealCokernel_ker_comp_coim [(idealCokernels N).IsStableUnderComposition] {f : X ⟶ Y}
    (hf : idealCokernels N f) (g : Y ⟶ Z) :
    IsIdealCokernel N (ker N (f ≫ g)) (f ≫ coim N g) := by
  obtain ⟨_, _, hc⟩ := (idealCokernels N).comp_mem f (coim N g) hf (idealCokernels_coim N g)
  exact IsIdealCokernel.isIdealCokernel_of_isIdealKernel hc
    ((isIdealKernel_comp_coim_iff N f g (ker N (f ≫ g))).2 (ker_isIdealKernel N (f ≫ g)))

/-- Canonical isomorphism identifying `coim N (f ≫ g)` with `f ≫ coim N g` when `f` belongs to
`idealCokernels N` and `idealCokernels N` is closed under composition. -/
theorem exists_iso_coim_comp [(idealCokernels N).IsStableUnderComposition] {f : X ⟶ Y}
    (hf : idealCokernels N f) (g : Y ⟶ Z) :
    ∃ e : coimObj N (f ≫ g) ≅ coimObj N g, coim N (f ≫ g) ≫ e.hom = f ≫ coim N g := by
  have hcoim := isIdealCokernel_ker_comp_coim N hf g
  exact ⟨(coim_isIdealCokernel N (f ≫ g)).uniqueIso hcoim,
    (coim_isIdealCokernel N (f ≫ g)).comp_uniqueIso_hom hcoim⟩

end ImCoimComp

/-! ## Null-epimorphy and null-monomorphy of the normal comparison morphism -/

section NormalComparisonMor
variable {C : Type u} [Category.{v} C]

/-- If `idealKernels N` is closed under composition in a semiexact category `(C, N)`, then the
comparison morphism `normalMor N α : coimObj N α ⟶ imObj N α` is an `N`-ideal epimorphism. -/
theorem isIdealEpi_normalMor (N : MorphismProperty C) [IsSemiexact N]
    [(idealKernels N).IsStableUnderComposition] {A B : C} (α : A ⟶ B) :
    IsIdealEpi N (normalMor N α) := by
  let p : A ⟶ imObj N α := coim N α ≫ normalMor N α
  have hk₀ := isIdealKernel_im_comp_coker N p (idealKernels_im N α)
  rw [coim_normalMor_comp_im N α] at hk₀
  let e := (im_isIdealKernel N α).uniqueIso hk₀
  have h_id : e.hom ≫ im N p = 𝟙 (imObj N α) := (cancel_mono (im N α)).1 (by
    rw [Category.assoc, (im_isIdealKernel N α).uniqueIso_hom_comp hk₀, Category.id_comp])
  have hiso : IsIso (im N p) := by
    have heq : im N p = e.inv := by
      rw [← Category.comp_id e.inv, ← h_id, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    rw [heq]; infer_instance
  exact IsIdealEpi.of_comp
    ((isIdealEpi_iff_coker_mem N p).2 ((im_isIdealKernel N p).mem_iff_isIso.2 hiso))

/-- If `idealCokernels N` is closed under composition in a semiexact category `(C, N)`, then the
comparison morphism `normalMor N α : coimObj N α ⟶ imObj N α` is an `N`-ideal monomorphism. -/
theorem isIdealMono_normalMor (N : MorphismProperty C) [IsSemiexact N]
    [(idealCokernels N).IsStableUnderComposition] {A B : C} (α : A ⟶ B) :
    IsIdealMono N (normalMor N α) := by
  let q : coimObj N α ⟶ B := normalMor N α ≫ im N α
  have hc₀ := isIdealCokernel_ker_comp_coim N (idealCokernels_coim N α) q
  rw [coim_normalMor_im N α] at hc₀
  let e := hc₀.uniqueIso (coim_isIdealCokernel N α)
  have h_id : coim N q ≫ e.hom = 𝟙 (coimObj N α) := (cancel_epi (coim N α)).1 (by
    rw [← Category.assoc, hc₀.comp_uniqueIso_hom (coim_isIdealCokernel N α), Category.comp_id])
  have hiso : IsIso (coim N q) := by
    have heq : coim N q = e.inv := by
      rw [← Category.id_comp e.inv, ← h_id, Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [heq]; infer_instance
  exact IsIdealMono.of_comp
    ((isIdealMono_iff_ker_mem N q).2 ((coim_isIdealCokernel N q).mem_iff_isIso.2 hiso))

end NormalComparisonMor

/-! ## `ex2`-categories and Grandis homological (`ex3`) categories -/

section HomologicalDefs
variable {C : Type u} [Category.{v} C]

/-- Composition stability of `idealCokernels N` transfers to `idealKernels N.op` on `Cᵒᵖ`. -/
instance instIsStableUnderCompositionIdealKernelsOp (N : MorphismProperty C)
    [(idealCokernels N).IsStableUnderComposition] :
    (idealKernels N.op).IsStableUnderComposition where
  comp_mem f g hf hg := by
    change idealKernels N.op (g.unop ≫ f.unop).op; rw [idealKernels_op_iff]
    exact (idealCokernels N).comp_mem g.unop f.unop
      ((idealKernels_op_iff g.unop).1 hg) ((idealKernels_op_iff f.unop).1 hf)

/-- Composition stability of `idealKernels N` transfers to `idealCokernels N.op` on `Cᵒᵖ`. -/
instance instIsStableUnderCompositionIdealCokernelsOp (N : MorphismProperty C)
    [(idealKernels N).IsStableUnderComposition] :
    (idealCokernels N.op).IsStableUnderComposition where
  comp_mem f g hf hg := by
    change idealCokernels N.op (g.unop ≫ f.unop).op; rw [idealCokernels_op_iff]
    exact (idealKernels N).comp_mem g.unop f.unop
      ((idealCokernels_op_iff g.unop).1 hg) ((idealCokernels_op_iff f.unop).1 hf)

/-- `(C, N)` is a Grandis `ex2`-category if it is semiexact and both `idealKernels N` and
`idealCokernels N` are closed under composition. -/
class IsEx2 (N : MorphismProperty C) : Prop extends IsSemiexact N where
  /-- `idealKernels N` is closed under composition. -/
  idealKernels_isStableUnderComposition : (idealKernels N).IsStableUnderComposition
  /-- `idealCokernels N` is closed under composition. -/
  idealCokernels_isStableUnderComposition : (idealCokernels N).IsStableUnderComposition

attribute [instance]
  IsEx2.idealKernels_isStableUnderComposition IsEx2.idealCokernels_isStableUnderComposition

/-- The opposite of an `ex2`-category `(C, N)` is an `ex2`-category `(Cᵒᵖ, N.op)`. -/
instance instIsEx2Op (N : MorphismProperty C) [IsEx2 N] : IsEx2 N.op where
  idealKernels_isStableUnderComposition := inferInstance
  idealCokernels_isStableUnderComposition := inferInstance

/-- `N.op` makes `(Cᵒᵖ, N.op)` semiexact if and only if `N` makes `(C, N)` semiexact. -/
theorem isSemiexact_op_iff {N : MorphismProperty C} : IsSemiexact N.op ↔ IsSemiexact N := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hC : IsClosedIdeal N := isClosedIdeal_op_iff.1 h.toIsClosedIdeal
  have hK : HasIdealKernels N := ⟨fun f ↦ by
    obtain ⟨Q, c, hc⟩ :=
      @HasIdealCokernels.exists_idealCokernel _ _ N.op h.toHasIdealCokernels _ _ f.op
    exact ⟨Q.unop, c.unop, (isIdealCokernel_op_iff c.unop f).1 hc⟩⟩
  have hCo : HasIdealCokernels N := ⟨fun f ↦ by
    obtain ⟨K, k, hk⟩ := @HasIdealKernels.exists_idealKernel _ _ N.op h.toHasIdealKernels _ _ f.op
    exact ⟨K.unop, k.unop, (isIdealKernel_op_iff f k.unop).1 hk⟩⟩
  exact {}

/-- `N.op` makes `(Cᵒᵖ, N.op)` an `ex2`-category if and only if `N` makes `(C, N)` an
`ex2`-category. -/
theorem isEx2_op_iff {N : MorphismProperty C} : IsEx2 N.op ↔ IsEx2 N := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  refine { toIsSemiexact := isSemiexact_op_iff.1 h.toIsSemiexact
           idealKernels_isStableUnderComposition := ⟨fun f g hf hg ↦ ?_⟩
           idealCokernels_isStableUnderComposition := ⟨fun f g hf hg ↦ ?_⟩ }
  · rw [← idealCokernels_op_iff, op_comp]
    exact @CategoryTheory.MorphismProperty.IsStableUnderComposition.comp_mem _ _
      (idealCokernels N.op) h.idealCokernels_isStableUnderComposition _ _ _ g.op f.op
      ((idealCokernels_op_iff g).2 hg) ((idealCokernels_op_iff f).2 hf)
  · rw [← idealKernels_op_iff, op_comp]
    exact @CategoryTheory.MorphismProperty.IsStableUnderComposition.comp_mem _ _
      (idealKernels N.op) h.idealKernels_isStableUnderComposition _ _ _ g.op f.op
      ((idealKernels_op_iff g).2 hg) ((idealKernels_op_iff f).2 hf)

/-- `(C, ⊤)` is canonically an `ex2`-category, as both `idealKernels ⊤` and `idealCokernels ⊤`
coincide with the class of isomorphisms. -/
instance instIsEx2Top : IsEx2 (⊤ : MorphismProperty C) where
  idealKernels_isStableUnderComposition := ⟨fun f g hf hg ↦ by
    have : IsIso f := isIso_of_idealKernels_of_mem hf trivial
    have : IsIso g := isIso_of_idealKernels_of_mem hg trivial
    exact idealKernels_of_isIso (⊤ : MorphismProperty C) (f ≫ g)⟩
  idealCokernels_isStableUnderComposition := ⟨fun f g hf hg ↦ by
    have : IsIso f := isIso_of_idealCokernels_of_isIdealMono hf (fun _ _ _ ↦ trivial)
    have : IsIso g := isIso_of_idealCokernels_of_isIdealMono hg (fun _ _ _ ↦ trivial)
    exact idealCokernels_of_isIso (⊤ : MorphismProperty C) (f ≫ g)⟩

/-- `(C, N)` is a Grandis homological (`ex3`) category if `(C, N)` is an `ex2`-category satisfying
the subquotient homology condition: for every `i` in `idealKernels N` and `q` in
`idealCokernels N` with `N (ker N q ≫ coker N i)`, the composite `i ≫ q` factors as an `N`-ideal
cokernel followed by an `N`-ideal kernel. -/
class IsGrandisHomological (N : MorphismProperty C) : Prop extends IsEx2 N where
  /-- Subquotient homology factorization for compatible `(kernel, cokernel)` pairs. -/
  exists_homologyFactorization :
    ∀ ⦃A B C_obj : C⦄ {i : A ⟶ B} {q : B ⟶ C_obj},
      idealKernels N i → idealCokernels N q → N (ker N q ≫ coker N i) →
        ∃ (H : C) (π : A ⟶ H) (ι : H ⟶ C_obj),
          idealCokernels N π ∧ idealKernels N ι ∧ i ≫ q = π ≫ ι

/-- In a Grandis homological category `(C, N)`, if `i` belongs to `idealKernels N`, `q` belongs to
`idealCokernels N`, and `N (ker N q ≫ coker N i)` holds, then `i ≫ q` is `N`-exact. -/
theorem isIdealExactMor_comp_of_ker_coker_mem {N : MorphismProperty C} [IsGrandisHomological N]
    {A B C_obj : C} {i : A ⟶ B} {q : B ⟶ C_obj}
    (hi : idealKernels N i) (hq : idealCokernels N q) (hmem : N (ker N q ≫ coker N i)) :
    IsIdealExactMor N (i ≫ q) := by
  obtain ⟨H, π, ι, hπ, hι, heq⟩ := IsGrandisHomological.exists_homologyFactorization hi hq hmem
  exact (isIdealExactMor_iff_exists_cokernel_comp_kernel N (i ≫ q)).2 ⟨H, π, ι, hπ, hι, heq.symm⟩

/-- Choice-free invariance of `N (ker N q ≫ coker N i)` across arbitrary `N`-ideal (co)kernels. -/
lemma ker_coker_mem_iff_of_isIdealKernel_of_isIdealCokernel {N : MorphismProperty C} [IsIdeal N]
    [HasIdealKernels N] [HasIdealCokernels N] {A B C_obj K Q : C} {i : A ⟶ B} {q : B ⟶ C_obj}
    {k : K ⟶ B} {c : B ⟶ Q} (hk : IsIdealKernel N k q) (hc : IsIdealCokernel N i c) :
    N (k ≫ c) ↔ N (ker N q ≫ coker N i) := by
  let eK := hk.uniqueIso (ker_isIdealKernel N q)
  let eQ := (coker_isIdealCokernel N i).uniqueIso hc
  exact ⟨fun h ↦ by simpa [eK, eQ, Category.assoc] using IsIdeal.whisker eK.inv h eQ.inv,
    fun h ↦ by simpa [eK, eQ, Category.assoc] using IsIdeal.whisker eK.hom h eQ.hom⟩

/-- The opposite of a Grandis homological category `(C, N)` is Grandis homological
`(Cᵒᵖ, N.op)`. -/
instance instIsGrandisHomologicalOp (N : MorphismProperty C) [IsGrandisHomological N] :
    IsGrandisHomological N.op where
  exists_homologyFactorization {_ _ _} {i q} hi hq hmem := by
    have hk_op : IsIdealKernel N.op (coker N q.unop).op q :=
      (isIdealKernel_op_iff q.unop (coker N q.unop)).2 (coker_isIdealCokernel N q.unop)
    have hc_op : IsIdealCokernel N.op i (ker N i.unop).op :=
      (isIdealCokernel_op_iff (ker N i.unop) i.unop).2 (ker_isIdealKernel N i.unop)
    obtain ⟨H, π, ι, hπ, hι, heq⟩ := IsGrandisHomological.exists_homologyFactorization
      ((idealCokernels_op_iff q.unop).1 hq) ((idealKernels_op_iff i.unop).1 hi)
      ((ker_coker_mem_iff_of_isIdealKernel_of_isIdealCokernel hk_op hc_op).2 hmem)
    refine ⟨Opposite.op H, ι.op, π.op, (idealCokernels_op_iff ι).2 hι,
      (idealKernels_op_iff π).2 hπ, ?_⟩
    change (q.unop ≫ i.unop).op = (π ≫ ι).op; rw [heq]

/-- `N.op` makes `(Cᵒᵖ, N.op)` a Grandis homological category if and only if `N` makes `(C, N)` a
Grandis homological category. -/
theorem isGrandisHomological_op_iff {N : MorphismProperty C} :
    IsGrandisHomological N.op ↔ IsGrandisHomological N := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hE : IsEx2 N := isEx2_op_iff.1 h.toIsEx2
  refine { toIsEx2 := hE
           exists_homologyFactorization := fun {_ _ _} {i q} hi hq hmem ↦ ?_ }
  have hk_op : IsIdealKernel N.op (coker N i).op i.op :=
    (isIdealKernel_op_iff i (coker N i)).2 (coker_isIdealCokernel N i)
  have hc_op : IsIdealCokernel N.op q.op (ker N q).op :=
    (isIdealCokernel_op_iff (ker N q) q).2 (ker_isIdealKernel N q)
  obtain ⟨H, π, ι, hπ, hι, heq⟩ := @IsGrandisHomological.exists_homologyFactorization _ _ N.op h
    _ _ _ q.op i.op ((idealKernels_op_iff q).2 hq) ((idealCokernels_op_iff i).2 hi)
    ((ker_coker_mem_iff_of_isIdealKernel_of_isIdealCokernel hk_op hc_op).1 hmem)
  exact ⟨H.unop, ι.unop, π.unop, (idealKernels_op_iff ι.unop).1 hι,
    (idealCokernels_op_iff π.unop).1 hπ, Quiver.Hom.op_inj heq⟩

/-- `(C, ⊤)` is canonically a Grandis homological category. -/
instance instIsGrandisHomologicalTop : IsGrandisHomological (⊤ : MorphismProperty C) where
  exists_homologyFactorization {A _ _} {i q} hi hq _ := by
    have : IsIso i := isIso_of_idealKernels_of_mem hi trivial
    have : IsIso q := isIso_of_idealCokernels_of_isIdealMono hq (fun _ _ _ ↦ trivial)
    exact ⟨A, 𝟙 A, i ≫ q, (idealCokernels (⊤ : MorphismProperty C)).id_mem A,
      idealKernels_of_isIso (⊤ : MorphismProperty C) (i ≫ q), (Category.id_comp _).symm⟩

end HomologicalDefs

/-! ## Triangle and guarded composite cancellation for kernels and cokernels -/

section Cancellation
variable {C : Type u} [Category.{v} C]

/-- Unconditional mono triangle cancellation: if `α` is a monomorphism and `β ≫ α` is an `N`-ideal
kernel of `g`, then `β` is an `N`-ideal kernel of `α ≫ g`. -/
theorem IsIdealKernel.of_comp_mono {N : MorphismProperty C}
    {K Y A B : C} {β : K ⟶ Y} {α : Y ⟶ A} [Mono α] {g : A ⟶ B}
    (h : IsIdealKernel N (β ≫ α) g) : IsIdealKernel N β (α ≫ g) := by
  refine ⟨by simpa [Category.assoc] using h.comp_mem, fun W x hx ↦ ?_⟩
  have hx' : N ((x ≫ α) ≫ g) := by simpa [Category.assoc] using hx
  refine ⟨h.lift (x ≫ α) hx', ?_, fun u hu ↦ h.eq_lift hx' ?_⟩
  · dsimp only; exact (cancel_mono α).1 (by rw [Category.assoc, h.lift_comp])
  · dsimp only at hu; rw [← Category.assoc, hu]

/-- If `α` is a monomorphism and `β ≫ α` belongs to `idealKernels N`, then `β` belongs to
`idealKernels N`. -/
theorem idealKernels_of_comp_mono {N : MorphismProperty C} {K Y A : C}
    {β : K ⟶ Y} {α : Y ⟶ A} [Mono α] (h : idealKernels N (β ≫ α)) : idealKernels N β := by
  obtain ⟨B, g, hg⟩ := h; exact ⟨B, α ≫ g, IsIdealKernel.of_comp_mono hg⟩

/-- If `α` and `β ≫ α` belong to `idealKernels N` (for a two-sided ideal `N`), then `β` belongs to
`idealKernels N`. -/
theorem idealKernels_of_comp_idealKernels {N : MorphismProperty C} [IsIdeal N] {K Y A : C}
    {β : K ⟶ Y} {α : Y ⟶ A} (hα : idealKernels N α) (h : idealKernels N (β ≫ α)) :
    idealKernels N β := by
  have := idealKernels_mono hα; exact idealKernels_of_comp_mono h

/-- Unconditional epi triangle cancellation: if `β` is an epimorphism and `β ≫ α` is an `N`-ideal
cokernel of `g`, then `α` is an `N`-ideal cokernel of `g ≫ β`. -/
theorem IsIdealCokernel.of_epi_comp {N : MorphismProperty C}
    {B A Y Q : C} {g : B ⟶ A} {β : A ⟶ Y} [Epi β] {α : Y ⟶ Q}
    (h : IsIdealCokernel N g (β ≫ α)) : IsIdealCokernel N (g ≫ β) α := by
  refine ⟨by simpa [Category.assoc] using h.comp_mem, fun W x hx ↦ ?_⟩
  have hx' : N (g ≫ β ≫ x) := by simpa [Category.assoc] using hx
  refine ⟨h.desc (β ≫ x) hx', ?_, fun u hu ↦ h.eq_desc hx' ?_⟩
  · dsimp only; exact (cancel_epi β).1 (by rw [← Category.assoc, h.comp_desc])
  · dsimp only at hu; rw [Category.assoc, hu]

/-- If `β` is an epimorphism and `β ≫ α` belongs to `idealCokernels N`, then `α` belongs to
`idealCokernels N`. -/
theorem idealCokernels_of_epi_comp {N : MorphismProperty C} {A Y Q : C}
    {β : A ⟶ Y} [Epi β] {α : Y ⟶ Q} (h : idealCokernels N (β ≫ α)) : idealCokernels N α := by
  obtain ⟨B, g, hg⟩ := h; exact ⟨B, g ≫ β, IsIdealCokernel.of_epi_comp hg⟩

/-- If `β` and `β ≫ α` belong to `idealCokernels N` (for a two-sided ideal `N`), then `α` belongs
to `idealCokernels N`. -/
theorem idealCokernels_of_idealCokernels_comp {N : MorphismProperty C} [IsIdeal N] {A Y Q : C}
    {β : A ⟶ Y} {α : Y ⟶ Q} (hβ : idealCokernels N β) (h : idealCokernels N (β ≫ α)) :
    idealCokernels N α := by
  have := idealCokernels_epi hβ; exact idealCokernels_of_epi_comp h

/-- Guarded composite kernel cancellation: in a semiexact category `(C, N)` with `idealKernels N`
closed under composition, if every `N`-ideal epimorphism is an epimorphism (`idealEpis N ≤
epimorphisms C`), then `idealKernels N (β ≫ α)` implies `idealKernels N β`. -/
theorem idealKernels_of_comp_of_idealEpis_le_epimorphisms {N : MorphismProperty C} [IsSemiexact N]
    [(idealKernels N).IsStableUnderComposition] (hepi : idealEpis N ≤ epimorphisms C)
    {X Y Z : C} {β : X ⟶ Y} {α : Y ⟶ Z} (h : idealKernels N (β ≫ α)) : idealKernels N β := by
  let p : X ⟶ imObj N β := coim N β ≫ normalMor N β
  let i : imObj N β ⟶ Y := im N β
  have hp_i : p ≫ i = β := coim_normalMor_comp_im N β
  have hp_idealEpi : IsIdealEpi N p := (isIdealEpi_coim N β).comp (isIdealEpi_normalMor N β)
  have hc_iα : IsIdealCokernel N (i ≫ α) (coker N (β ≫ α)) := by
    refine (isIdealCokernel_comp_left_iff_of_isIdealEpi hp_idealEpi (i ≫ α)
      (coker N (β ≫ α))).1 ?_
    rw [← Category.assoc, hp_i]; exact coker_isIdealCokernel N (β ≫ α)
  have hk_βα : IsIdealKernel N (β ≫ α) (coker N (β ≫ α)) :=
    (idealKernels_iff_isIdealKernel_coker N (β ≫ α)).1 h
  let q : imObj N β ⟶ X := hk_βα.lift (i ≫ α) hc_iα.comp_mem
  have h_mono : Mono (β ≫ α) := idealKernels_mono h
  have hpq : p ≫ q = 𝟙 X := (cancel_mono (β ≫ α)).1 (by
    rw [Category.assoc, hk_βα.lift_comp, ← Category.assoc, hp_i, Category.id_comp])
  have hp_epi : Epi p := (epimorphisms.iff p).1 (hepi p hp_idealEpi)
  have hqp : q ≫ p = 𝟙 (imObj N β) := (cancel_epi p).1 (by
    rw [← Category.assoc, hpq, Category.id_comp, Category.comp_id])
  have hiso_p : IsIso p := ⟨⟨q, hpq, hqp⟩⟩
  rw [← hp_i]; exact RespectsIso.precomp (idealKernels N) p i (idealKernels_im N β)

/-- Guarded composite cokernel cancellation: in a semiexact category `(C, N)` with
`idealCokernels N` closed under composition, if every `N`-ideal monomorphism is a monomorphism
(`idealMonos N ≤ monomorphisms C`), then `idealCokernels N (β ≫ α)` implies `idealCokernels N α`. -/
theorem idealCokernels_of_comp_of_idealMonos_le_monomorphisms {N : MorphismProperty C}
    [IsSemiexact N] [(idealCokernels N).IsStableUnderComposition]
    (hmono : idealMonos N ≤ monomorphisms C) {X Y Z : C} {β : X ⟶ Y} {α : Y ⟶ Z}
    (h : idealCokernels N (β ≫ α)) : idealCokernels N α := by
  have hepi_op : idealEpis N.op ≤ epimorphisms Cᵒᵖ := fun _ _ f hf ↦ by
    rw [epimorphisms.iff]
    have hm : Mono f.unop :=
      (monomorphisms.iff f.unop).1 (hmono f.unop ((isIdealEpi_op_iff f.unop).1 hf))
    exact ⟨fun _ _ hfg ↦ Quiver.Hom.unop_inj ((cancel_mono f.unop).1 (Quiver.Hom.op_inj hfg))⟩
  exact (idealKernels_op_iff α).1
    (idealKernels_of_comp_of_idealEpis_le_epimorphisms hepi_op ((idealKernels_op_iff (β ≫ α)).2 h))

/-- In a pointed preadditive category, `(zeroIdeal C)`-ideal monomorphisms coincide with ordinary
monomorphisms. -/
theorem idealMonos_zeroIdeal_eq_monomorphisms [Preadditive C] [HasZeroObject C] :
    idealMonos (zeroIdeal C) = monomorphisms C := by
  ext X Y f
  simp only [idealMonos_iff, isIdealMono_iff, zeroIdeal_iff_eq_zero, monomorphisms.iff,
    Preadditive.mono_iff_cancel_zero]

/-- In a pointed preadditive category, `idealMonos (zeroIdeal C) ≤ monomorphisms C`. -/
theorem idealMonos_zeroIdeal_le_monomorphisms [Preadditive C] [HasZeroObject C] :
    idealMonos (zeroIdeal C) ≤ monomorphisms C :=
  (idealMonos_zeroIdeal_eq_monomorphisms (C := C)).le

/-- In a pointed preadditive category, `(zeroIdeal C)`-ideal epimorphisms coincide with ordinary
epimorphisms. -/
theorem idealEpis_zeroIdeal_eq_epimorphisms [Preadditive C] [HasZeroObject C] :
    idealEpis (zeroIdeal C) = epimorphisms C := by
  ext X Y f
  simp only [idealEpis_iff, isIdealEpi_iff, zeroIdeal_iff_eq_zero, epimorphisms.iff,
    Preadditive.epi_iff_cancel_zero]

/-- In a pointed preadditive category, `idealEpis (zeroIdeal C) ≤ epimorphisms C`. -/
theorem idealEpis_zeroIdeal_le_epimorphisms [Preadditive C] [HasZeroObject C] :
    idealEpis (zeroIdeal C) ≤ epimorphisms C :=
  (idealEpis_zeroIdeal_eq_epimorphisms (C := C)).le

/-- Composite kernel cancellation in a pointed preadditive category with kernels and cokernels
whose kernels are closed under composition. -/
theorem idealKernels_zeroIdeal_of_comp [Preadditive C] [HasZeroObject C] [HasKernels C]
    [HasCokernels C] [(idealKernels (zeroIdeal C)).IsStableUnderComposition]
    {X Y Z : C} {β : X ⟶ Y} {α : Y ⟶ Z} (h : idealKernels (zeroIdeal C) (β ≫ α)) :
    idealKernels (zeroIdeal C) β :=
  idealKernels_of_comp_of_idealEpis_le_epimorphisms idealEpis_zeroIdeal_le_epimorphisms h

/-- Composite cokernel cancellation in a pointed preadditive category with kernels and cokernels
whose cokernels are closed under composition. -/
theorem idealCokernels_zeroIdeal_of_comp [Preadditive C] [HasZeroObject C] [HasKernels C]
    [HasCokernels C] [(idealCokernels (zeroIdeal C)).IsStableUnderComposition]
    {X Y Z : C} {β : X ⟶ Y} {α : Y ⟶ Z} (h : idealCokernels (zeroIdeal C) (β ≫ α)) :
    idealCokernels (zeroIdeal C) α :=
  idealCokernels_of_comp_of_idealMonos_le_monomorphisms idealMonos_zeroIdeal_le_monomorphisms h

end Cancellation

/-! ## Pullback-pushout characterization (Axiom `4*`) and abelian models -/

section Axiom4Star
variable {C : Type u} [Category.{v} C]

/-- In a Grandis homological category `(C, N)`, pulling back an `N`-ideal kernel `m : Y ⟶ Z` along
an `N`-ideal cokernel `p : X ⟶ Z` yields `m'` in `idealKernels N` and `p'` in
`idealCokernels N`. -/
theorem idealCokernels_snd_of_isPullback {N : MorphismProperty C} [IsGrandisHomological N]
    {P X Y Z : C} {m' : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {m : Y ⟶ Z}
    (hP : IsPullback m' p' p m) (hp : idealCokernels N p) (hm : idealKernels N m) :
    idealKernels N m' ∧ idealCokernels N p' := by
  refine ⟨idealKernels_of_isPullback hP hm, ?_⟩
  have hm_im : IsIdealKernel N m (coker N m) := (idealKernels_iff_isIdealKernel_coker N m).1 hm
  have hP₀ : IsPullback (ker N (p ≫ coker N m))
      (hm_im.lift (ker N (p ≫ coker N m) ≫ p)
        (by rw [Category.assoc]; exact ker_comp_mem N (p ≫ coker N m))) p m :=
    isPullback_ker_comp_coker hm p
  suffices hp₀ : idealCokernels N
      (hm_im.lift (ker N (p ≫ coker N m) ≫ p)
        (by rw [Category.assoc]; exact ker_comp_mem N (p ≫ coker N m))) by
    rw [← hP.isoIsPullback_hom_snd X Y hP₀]
    exact RespectsIso.precomp (idealCokernels N) (hP.isoIsPullback X Y hP₀).hom _ hp₀
  let P₀ := kerObj N (p ≫ coker N m)
  let m₀ : P₀ ⟶ X := ker N (p ≫ coker N m)
  let p₀ : P₀ ⟶ Y := hm_im.lift (m₀ ≫ p)
    (by rw [Category.assoc]; exact ker_comp_mem N (p ≫ coker N m))
  have hp₀_m : p₀ ≫ m = m₀ ≫ p := hm_im.lift_comp _ _
  have hk_mem : N (ker N p ≫ p ≫ coker N m) := by
    rw [← Category.assoc]; exact IsIdeal.postcomp (ker_comp_mem N p) (coker N m)
  have hker_coker : N (ker N p ≫ coker N m₀) := by
    rw [← kerLift_ker N (p ≫ coker N m) (ker N p) hk_mem, Category.assoc]
    exact IsIdeal.precomp _ (comp_coker_mem N m₀)
  obtain ⟨H, π, ι, hπ, hι, hm₀p⟩ :=
    IsGrandisHomological.exists_homologyFactorization (idealKernels_ker N _) hp hker_coker
  have hι_mem : N (ι ≫ coker N m) := (idealCokernels_le_idealEpis N π hπ).cancel_left (by
    rw [← Category.assoc, ← hm₀p, ← hp₀_m, Category.assoc]
    exact IsIdeal.precomp p₀ (comp_coker_mem N m))
  let j : H ⟶ Y := hm_im.lift ι hι_mem
  have hj_m : j ≫ m = ι := hm_im.lift_comp ι hι_mem
  have h_mono_m : Mono m := idealKernels_mono hm
  have hπj : π ≫ j = p₀ := (cancel_mono m).1 (by rw [Category.assoc, hj_m, ← hm₀p, hp₀_m])
  let c : Z ⟶ cokerObj N ι := coker N ι
  have hι_im : IsIdealKernel N ι c := (idealKernels_iff_isIdealKernel_coker N ι).1 hι
  have hm₀_pc : IsIdealKernel N m₀ (p ≫ c) := by
    have hmem_eq : ∀ {W : C} (f : W ⟶ X), N (f ≫ p ≫ c) ↔ N (f ≫ p ≫ coker N m) := fun f ↦ by
      refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
      · have hf' : N ((f ≫ p) ≫ c) := by simpa [Category.assoc] using hf
        have hfp : f ≫ p = (hι_im.lift (f ≫ p) hf' ≫ j) ≫ m := by
          rw [Category.assoc, hj_m, hι_im.lift_comp]
        rw [← Category.assoc, hfp, Category.assoc]
        exact IsIdeal.precomp _ (comp_coker_mem N m)
      · have h1 : f ≫ p ≫ c = kerLift N (p ≫ coker N m) f hf ≫ (m₀ ≫ p) ≫ c := by
          simp [m₀, Category.assoc]
        rw [h1, hm₀p, Category.assoc]
        exact IsIdeal.precomp _ (IsIdeal.precomp π (comp_coker_mem N ι))
    simpa only [isIdealKernel_iff, hmem_eq] using ker_isIdealKernel N (p ≫ coker N m)
  obtain ⟨_, _, hpc_cok⟩ := (idealCokernels N).comp_mem p c hp (idealCokernels_coker N ι)
  obtain ⟨_, _, hpm_cok⟩ := (idealCokernels N).comp_mem p (coker N m) hp (idealCokernels_coker N m)
  have hc₁ : IsIdealCokernel N m₀ (p ≫ coker N m) :=
    IsIdealCokernel.isIdealCokernel_of_isIdealKernel hpm_cok (ker_isIdealKernel N (p ≫ coker N m))
  have hc₂ : IsIdealCokernel N m₀ (p ≫ c) :=
    IsIdealCokernel.isIdealCokernel_of_isIdealKernel hpc_cok hm₀_pc
  let θ := hc₁.uniqueIso hc₂
  have h_epi_p : Epi p := idealCokernels_epi hp
  have hθ : coker N m ≫ θ.hom = c := (cancel_epi p).1 (by
    rw [← Category.assoc, hc₁.comp_uniqueIso_hom hc₂])
  have hmc : N (m ≫ c) := by rw [← hθ, ← Category.assoc]; exact IsIdeal.postcomp hm_im.comp_mem _
  let s : Y ⟶ H := hι_im.lift m hmc
  have hsj : s ≫ j = 𝟙 Y := (cancel_mono m).1 (by
    rw [Category.assoc, hj_m, hι_im.lift_comp, Category.id_comp])
  have h_mono_ι : Mono ι := idealKernels_mono hι
  have hjs : j ≫ s = 𝟙 H := (cancel_mono ι).1 (by
    rw [Category.assoc, hι_im.lift_comp, hj_m, Category.id_comp])
  have hiso_j : IsIso j := ⟨⟨s, hjs, hsj⟩⟩
  change idealCokernels N p₀; rw [← hπj]
  exact RespectsIso.postcomp (idealCokernels N) j π hπ

/-- In a Grandis homological category `(C, N)`, pushing out an `N`-ideal cokernel `q : X ⟶ Z` along
an `N`-ideal kernel `i : X ⟶ Y` yields `q'` in `idealCokernels N` and `i'` in `idealKernels N`. -/
theorem idealKernels_inr_of_isPushout {N : MorphismProperty C} [IsGrandisHomological N]
    {X Y Z Q : C} {i : X ⟶ Y} {q : X ⟶ Z} {q' : Y ⟶ Q} {i' : Z ⟶ Q}
    (hPO : IsPushout i q q' i') (hi : idealKernels N i) (hq : idealCokernels N q) :
    idealCokernels N q' ∧ idealKernels N i' := by
  have hP_op := idealCokernels_snd_of_isPullback hPO.op.flip
    ((idealCokernels_op_iff i).2 hi) ((idealKernels_op_iff q).2 hq)
  exact ⟨(idealKernels_op_iff q').1 hP_op.1, (idealCokernels_op_iff i').1 hP_op.2⟩

/-- Equivalence of `IsGrandisHomological` (subquotient homology factorization) and stability of
`(idealCokernels, idealKernels)` under both pullbacks and pushouts in any `ex2`-category
`(C, N)`. -/
theorem isGrandisHomological_iff_pullback_pushout (N : MorphismProperty C) [IsEx2 N] :
    IsGrandisHomological N ↔
      (∀ ⦃P X Y Z : C⦄ {m' : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {m : Y ⟶ Z},
        IsPullback m' p' p m → idealCokernels N p → idealKernels N m →
          idealKernels N m' ∧ idealCokernels N p') ∧
      (∀ ⦃X Y Z Q : C⦄ {i : X ⟶ Y} {q : X ⟶ Z} {q' : Y ⟶ Q} {i' : Z ⟶ Q},
        IsPushout i q q' i' → idealKernels N i → idealCokernels N q →
          idealCokernels N q' ∧ idealKernels N i') := by
  refine ⟨fun h ↦
      ⟨fun _ _ _ _ {_ _ _ _} hP hp hm ↦
        @idealCokernels_snd_of_isPullback _ _ N h _ _ _ _ _ _ _ _ hP hp hm,
       fun _ _ _ _ {_ _ _ _} hPO hi hq ↦
        @idealKernels_inr_of_isPushout _ _ N h _ _ _ _ _ _ _ _ hPO hi hq⟩,
    fun ⟨_, hPO_ax⟩ ↦ ⟨fun {A B C_obj} {i q} hi hq hmem ↦ ?_⟩⟩
  have hi_im : IsIdealKernel N i (coker N i) := (idealKernels_iff_isIdealKernel_coker N i).1 hi
  let j : kerObj N q ⟶ A := hi_im.lift (ker N q) hmem
  have hq_ker : IsIdealCokernel N (j ≫ i) q := by
    rw [hi_im.lift_comp]; exact (idealCokernels_iff_isIdealCokernel_ker N q).1 hq
  have hπ_ker : IsIdealCokernel N j (coker N j) := coker_isIdealCokernel N j
  let ι : cokerObj N j ⟶ C_obj := hπ_ker.desc (i ≫ q)
    (by rw [← Category.assoc]; exact hq_ker.comp_mem)
  exact ⟨cokerObj N j, coker N j, ι, idealCokernels_coker N j,
    (hPO_ax (IsIdealCokernel.isPushout hπ_ker hq_ker).flip hi (idealCokernels_coker N j)).2,
    (hπ_ker.comp_desc (i ≫ q) _).symm⟩

/-- In an abelian category `C`, `idealKernels (zeroIdeal C)` coincides with `monomorphisms C`. -/
theorem idealKernels_zeroIdeal_eq_monomorphisms [Abelian C] :
    idealKernels (zeroIdeal C) = monomorphisms C := by
  ext X Y k; rw [monomorphisms.iff]
  refine ⟨fun hk ↦ idealKernels_mono hk, fun hk ↦ ?_⟩
  let nm := normalMonoOfMono k
  exact ⟨_, nm.g, (isIdealKernel_zeroIdeal_iff k nm.g).2 ⟨nm.w, ⟨nm.isLimit⟩⟩⟩

/-- In an abelian category `C`, `idealCokernels (zeroIdeal C)` coincides with `epimorphisms C`. -/
theorem idealCokernels_zeroIdeal_eq_epimorphisms [Abelian C] :
    idealCokernels (zeroIdeal C) = epimorphisms C := by
  ext X Y c; rw [epimorphisms.iff]
  refine ⟨fun hc ↦ idealCokernels_epi hc, fun hc ↦ ?_⟩
  let ne := normalEpiOfEpi c
  exact ⟨_, ne.g, (isIdealCokernel_zeroIdeal_iff ne.g c).2 ⟨ne.w, ⟨ne.isColimit⟩⟩⟩

/-- Every abelian category `C` equipped with `zeroIdeal C` is an `ex2`-category. -/
instance instIsEx2ZeroIdealOfAbelian [Abelian C] : IsEx2 (zeroIdeal C) where
  idealKernels_isStableUnderComposition := by
    rw [idealKernels_zeroIdeal_eq_monomorphisms]; infer_instance
  idealCokernels_isStableUnderComposition := by
    rw [idealCokernels_zeroIdeal_eq_epimorphisms]; infer_instance

/-- Every morphism in an abelian category `C` is `(zeroIdeal C)`-exact. -/
theorem isIdealExactMor_zeroIdeal_of_abelian [Abelian C] {X Y : C} (f : X ⟶ Y) :
    IsIdealExactMor (zeroIdeal C) f := by
  have hk : IsIdealKernel (zeroIdeal C) (kernel.ι f) f :=
    (isIdealKernel_zeroIdeal_iff _ _).2 ⟨kernel.condition f, ⟨kernelIsKernel f⟩⟩
  have hcoim : IsIdealCokernel (zeroIdeal C) (kernel.ι f) (Abelian.coimage.π f) :=
    (isIdealCokernel_zeroIdeal_iff _ _).2
      ⟨cokernel.condition (kernel.ι f), ⟨cokernelIsCokernel (kernel.ι f)⟩⟩
  have hc : IsIdealCokernel (zeroIdeal C) f (cokernel.π f) :=
    (isIdealCokernel_zeroIdeal_iff _ _).2 ⟨cokernel.condition f, ⟨cokernelIsCokernel f⟩⟩
  have him : IsIdealKernel (zeroIdeal C) (Abelian.image.ι f) (cokernel.π f) :=
    (isIdealKernel_zeroIdeal_iff _ _).2
      ⟨kernel.condition (cokernel.π f), ⟨kernelIsKernel (cokernel.π f)⟩⟩
  exact (isIdealExactMor_iff_of_normalFactorization (m := Abelian.coimageImageComparison f)
    hk hcoim hc him (Abelian.coimage_image_factorisation f)).1 inferInstance

/-- Every abelian category `C` equipped with `zeroIdeal C` is a Grandis homological (`ex3`)
category. -/
instance instIsGrandisHomologicalZeroIdealOfAbelian [Abelian C] :
    IsGrandisHomological (zeroIdeal C) where
  exists_homologyFactorization {_ _ _} {i q} _ _ _ := by
    obtain ⟨H, π, ι, hπ, hι, hfac⟩ :=
      (isIdealExactMor_iff_exists_cokernel_comp_kernel (zeroIdeal C) (i ≫ q)).1
        (isIdealExactMor_zeroIdeal_of_abelian (i ≫ q))
    exact ⟨H, π, ι, hπ, hι, hfac.symm⟩

end Axiom4Star

/-! ## Base change along kernels and cobase change along cokernels of exact morphisms -/

section BaseChangeExact
variable {C : Type u} [Category.{v} C]

/-- In a Grandis homological category `(C, N)`, pulling back an `N`-exact morphism `β` along an
`N`-ideal kernel `f` produces an `N`-exact morphism `α` whose image `im N α` is a pullback of
`im N β` along `f`. -/
theorem isIdealExactMor_of_isPullback {N : MorphismProperty C} [IsGrandisHomological N]
    {A B C_obj D : C} {α : A ⟶ B} {g : A ⟶ C_obj} {f : B ⟶ D} {β : C_obj ⟶ D}
    (hP : IsPullback α g f β) (hf : idealKernels N f) (hβ : IsIdealExactMor N β) :
    IsIdealExactMor N α ∧ ∃ h : imObj N α ⟶ imObj N β, IsPullback (im N α) h f (im N β) := by
  have hiso_β : IsIso (normalMor N β) := hβ.isIso_normalMor
  let π_β : C_obj ⟶ imObj N β := coim N β ≫ normalMor N β
  have hπ_β : idealCokernels N π_β :=
    RespectsIso.postcomp (idealCokernels N) (normalMor N β) (coim N β) (idealCokernels_coim N β)
  have hβ_fac : π_β ≫ im N β = β := coim_normalMor_comp_im N β
  obtain ⟨M, α₁, h₀, hα₁, hP_right⟩ := exists_isPullback_of_idealKernels (idealKernels_im N β) f
  have hh₀ : idealKernels N h₀ := idealKernels_of_isPullback hP_right.flip hf
  have hw_lift : α ≫ f = (g ≫ π_β) ≫ im N β := by rw [Category.assoc, hβ_fac, hP.w]
  let α₀ : A ⟶ M := hP_right.lift α (g ≫ π_β) hw_lift
  have hα₀_α₁ : α₀ ≫ α₁ = α := hP_right.lift_fst α (g ≫ π_β) hw_lift
  have hα₀_h₀ : α₀ ≫ h₀ = g ≫ π_β := hP_right.lift_snd α (g ≫ π_β) hw_lift
  have hP_outer : IsPullback (α₀ ≫ α₁) g f (π_β ≫ im N β) := by rwa [hα₀_α₁, hβ_fac]
  have hP_left : IsPullback α₀ g h₀ π_β := hP_outer.of_right hα₀_h₀ hP_right
  have hα₀ : idealCokernels N α₀ := (idealCokernels_snd_of_isPullback hP_left.flip hπ_β hh₀).2
  obtain ⟨hex_α, _, him_α₁⟩ := isIdealExactMor_of_idealCokernels_comp_idealKernels hα₀ hα₁
  rw [hα₀_α₁] at hex_α him_α₁
  let e : imObj N α ≅ M := (im_isIdealKernel N α).uniqueIso him_α₁
  have hP_top : IsPullback (im N α) e.hom (𝟙 B) α₁ :=
    IsPullback.of_vert_isIso ⟨by
      rw [Category.comp_id, (im_isIdealKernel N α).uniqueIso_hom_comp him_α₁]⟩
  exact ⟨hex_α, e.hom ≫ h₀, by simpa [Category.id_comp] using hP_top.paste_vert hP_right⟩

/-- Dual cobase change of exact morphisms: in a Grandis homological category `(C, N)`, pushing out
an `N`-exact morphism `α` along an `N`-ideal cokernel `g` produces an `N`-exact morphism `β` whose
coimage `coim N β` is a pushout of `coim N α` along `g`. -/
theorem isIdealExactMor_of_isPushout {N : MorphismProperty C} [IsGrandisHomological N]
    {A B C_obj D : C} {α : A ⟶ B} {g : A ⟶ C_obj} {f : B ⟶ D} {β : C_obj ⟶ D}
    (hPO : IsPushout α g f β) (hg : idealCokernels N g) (hα : IsIdealExactMor N α) :
    IsIdealExactMor N β ∧
      ∃ h : coimObj N α ⟶ coimObj N β, IsPushout (coim N α) g h (coim N β) := by
  obtain ⟨hex_op, h_op, hP_op⟩ := isIdealExactMor_of_isPullback hPO.op
    ((idealKernels_op_iff g).2 hg) ((isIdealExactMor_op_iff α).2 hα)
  have hc_op : ∀ {X Y : C} (u : X ⟶ Y), IsIdealKernel N.op (coim N u).op (coker N.op u.op) :=
    fun u ↦ by
      have hk_u := (isIdealCokernel_op_iff (ker N u) u).2 (ker_isIdealKernel N u)
      refine (isIdealKernel_comp_iso_iff (coim N u).op (coker N.op u.op)
        ((coker_isIdealCokernel N.op u.op).uniqueIso hk_u)).1 ?_
      rw [(coker_isIdealCokernel N.op u.op).comp_uniqueIso_hom hk_u, isIdealKernel_op_iff]
      exact coim_isIdealCokernel N u
  let eβ := (hc_op β).uniqueIso (im_isIdealKernel N.op β.op)
  let eα := (im_isIdealKernel N.op α.op).uniqueIso (hc_op α)
  have hP_top : IsPullback (coim N β).op eβ.hom (𝟙 (Opposite.op C_obj)) (im N.op β.op) :=
    IsPullback.of_vert_isIso ⟨by
      rw [Category.comp_id, (hc_op β).uniqueIso_hom_comp (im_isIdealKernel N.op β.op)]⟩
  have hP_bot : IsPullback (im N.op α.op) eα.hom (𝟙 (Opposite.op A)) (coim N α).op :=
    IsPullback.of_vert_isIso ⟨by
      rw [Category.comp_id, (im_isIdealKernel N.op α.op).uniqueIso_hom_comp (hc_op α)]⟩
  have hP_mid : IsPullback (coim N β).op (eβ.hom ≫ h_op) g.op (im N.op α.op) := by
    simpa [Category.id_comp] using hP_top.paste_vert hP_op
  have hP_all : IsPullback (coim N β).op (eβ.hom ≫ h_op ≫ eα.hom) g.op (coim N α).op := by
    simpa [Category.comp_id, Category.assoc] using hP_mid.paste_vert hP_bot
  exact ⟨(isIdealExactMor_op_iff β).1 hex_op, (eβ.hom ≫ h_op ≫ eα.hom).unop, hP_all.unop⟩

end BaseChangeExact

/-! ## Induced morphisms on (co)kernels and null-monomorphy on kernel pullbacks -/

section InducedKerCoker
variable {C : Type u} [Category.{v} C]

section InducedDefs
variable (N : MorphismProperty C) [IsIdeal N] {A B C_obj D : C}
  {α : A ⟶ B} {β : C_obj ⟶ D} {g : A ⟶ C_obj} {f : B ⟶ D}

/-- Morphism on chosen `N`-ideal kernels induced by a commutative square `α ≫ f = g ≫ β`, uniquely
determined by `kerMap N hsq ≫ ker N β = ker N α ≫ g`. -/
@[expose] noncomputable def kerMap [HasIdealKernels N] (hsq : α ≫ f = g ≫ β) :
    kerObj N α ⟶ kerObj N β :=
  kerLift N β (ker N α ≫ g)
    (by rw [Category.assoc, ← hsq, ← Category.assoc]; exact IsIdeal.postcomp (ker_comp_mem N α) f)

lemma kerMap_def [HasIdealKernels N] (hsq : α ≫ f = g ≫ β) :
    kerMap N hsq = kerLift N β (ker N α ≫ g)
      (by rw [Category.assoc, ← hsq, ← Category.assoc]
          exact IsIdeal.postcomp (ker_comp_mem N α) f) := rfl

@[reassoc (attr := simp)] lemma kerMap_ker [HasIdealKernels N] (hsq : α ≫ f = g ≫ β) :
    kerMap N hsq ≫ ker N β = ker N α ≫ g := kerLift_ker N β (ker N α ≫ g) _

/-- Uniqueness characterization of `kerMap N hsq`. -/
lemma eq_kerMap [HasIdealKernels N] (hsq : α ≫ f = g ≫ β) {u : kerObj N α ⟶ kerObj N β}
    (hu : u ≫ ker N β = ker N α ≫ g) : u = kerMap N hsq := eq_kerLift N _ hu

/-- Morphism on chosen `N`-ideal cokernels induced by a commutative square `α ≫ f = g ≫ β`,
uniquely determined by `coker N α ≫ cokerMap N hsq = f ≫ coker N β`. -/
@[expose] noncomputable def cokerMap [HasIdealCokernels N] (hsq : α ≫ f = g ≫ β) :
    cokerObj N α ⟶ cokerObj N β :=
  cokerDesc N α (f ≫ coker N β)
    (by rw [← Category.assoc, hsq, Category.assoc]; exact IsIdeal.precomp g (comp_coker_mem N β))

lemma cokerMap_def [HasIdealCokernels N] (hsq : α ≫ f = g ≫ β) :
    cokerMap N hsq = cokerDesc N α (f ≫ coker N β)
      (by rw [← Category.assoc, hsq, Category.assoc]
          exact IsIdeal.precomp g (comp_coker_mem N β)) := rfl

@[reassoc (attr := simp)] lemma coker_cokerMap [HasIdealCokernels N] (hsq : α ≫ f = g ≫ β) :
    coker N α ≫ cokerMap N hsq = f ≫ coker N β := coker_cokerDesc N α (f ≫ coker N β) _

/-- Uniqueness characterization of `cokerMap N hsq`. -/
lemma eq_cokerMap [HasIdealCokernels N] (hsq : α ≫ f = g ≫ β) {u : cokerObj N α ⟶ cokerObj N β}
    (hu : coker N α ≫ u = f ≫ coker N β) : u = cokerMap N hsq := eq_cokerDesc N _ hu

end InducedDefs

/-- In a Grandis homological category `(C, N)`, if `IsPullback α g f β` is a pullback square with
`f` in `idealKernels N` and `β` exact, then the induced morphism on cokernels `cokerMap N hP.w` is
an `N`-ideal monomorphism. -/
theorem isIdealMono_cokerMap_of_isPullback {N : MorphismProperty C} [IsGrandisHomological N]
    {A B C_obj D : C} {α : A ⟶ B} {g : A ⟶ C_obj} {f : B ⟶ D} {β : C_obj ⟶ D}
    (hP : IsPullback α g f β) (hf : idealKernels N f) (hβ : IsIdealExactMor N β) :
    IsIdealMono N (cokerMap N hP.w) := by
  obtain ⟨_, h, hP_im⟩ := isIdealExactMor_of_isPullback hP hf hβ
  intro X x hx
  have him_x_mem : N (im N x ≫ cokerMap N hP.w) := by
    rw [← coker_cokerDesc N x (cokerMap N hP.w) hx, ← Category.assoc]
    exact IsIdeal.postcomp (im_coker_mem N x) _
  obtain ⟨P, y, γ, _, hP_x⟩ :=
    exists_isPullback_of_idealKernels (idealKernels_im N x) (coker N α)
  have hγ_epi : IsIdealEpi N γ := idealCokernels_le_idealEpis N γ
    (idealCokernels_snd_of_isPullback hP_x (idealCokernels_coker N α) (idealKernels_im N x)).2
  have hyf_mem : N ((y ≫ f) ≫ coker N β) := by
    rw [Category.assoc, ← coker_cokerMap N hP.w, ← Category.assoc, hP_x.w, Category.assoc]
    exact IsIdeal.precomp γ him_x_mem
  let z : P ⟶ imObj N β := (im_isIdealKernel N β).lift (y ≫ f) hyf_mem
  have hz : y ≫ f = z ≫ im N β := ((im_isIdealKernel N β).lift_comp (y ≫ f) hyf_mem).symm
  let t : P ⟶ imObj N α := hP_im.lift y z hz
  have him_x_null : N (im N x) := hγ_epi.cancel_left (by
    rw [← hP_x.w, ← hP_im.lift_fst y z hz, Category.assoc]
    exact IsIdeal.precomp t (im_coker_mem N α))
  rw [← coim_normalMor_comp_im N x]
  exact IsIdeal.precomp (coim N x ≫ normalMor N x) him_x_null

/-- Dual null-epimorphy on pushouts along cokernels: in a Grandis homological category `(C, N)`, if
`IsPushout α g f β` is a pushout square with `g` in `idealCokernels N` and `α` exact, then the
induced morphism on kernels `kerMap N hPO.w` is an `N`-ideal epimorphism. -/
theorem isIdealEpi_kerMap_of_isPushout {N : MorphismProperty C} [IsGrandisHomological N]
    {A B C_obj D : C} {α : A ⟶ B} {g : A ⟶ C_obj} {f : B ⟶ D} {β : C_obj ⟶ D}
    (hPO : IsPushout α g f β) (hg : idealCokernels N g) (hα : IsIdealExactMor N α) :
    IsIdealEpi N (kerMap N hPO.w) := by
  have hmono_op : IsIdealMono N.op (cokerMap N.op hPO.op.w) :=
    isIdealMono_cokerMap_of_isPullback hPO.op
      ((idealKernels_op_iff g).2 hg) ((isIdealExactMor_op_iff α).2 hα)
  have hc_β := (isIdealCokernel_op_iff (ker N β) β).2 (ker_isIdealKernel N β)
  have hc_α := (isIdealCokernel_op_iff (ker N α) α).2 (ker_isIdealKernel N α)
  let eβ := hc_β.uniqueIso (coker_isIdealCokernel N.op β.op)
  let eα := hc_α.uniqueIso (coker_isIdealCokernel N.op α.op)
  have hcomm : (kerMap N hPO.w).op = eβ.hom ≫ cokerMap N.op hPO.op.w ≫ eα.inv :=
    hc_β.hom_ext (by
      rw [← Category.assoc, hc_β.comp_uniqueIso_hom (coker_isIdealCokernel N.op β.op),
        ← Category.assoc, coker_cokerMap N.op hPO.op.w, Category.assoc,
        hc_α.comp_uniqueIso_inv (coker_isIdealCokernel N.op α.op)]
      exact Quiver.Hom.unop_inj (kerMap_ker N hPO.w))
  refine (isIdealMono_op_iff (kerMap N hPO.w)).1 ?_
  rw [hcomm]
  exact (isIdealMono_of_isIso N.op eβ.hom).comp
    (hmono_op.comp (isIdealMono_of_isIso N.op eα.inv))

end InducedKerCoker

/-! ## The six-term Composition Lemma -/

section CompositionLemma
variable {C : Type u} [Category.{v} C]

section CompDefs
variable (N : MorphismProperty C) {A B C_obj : C}

/-- First morphism `φ : kerObj N f ⟶ kerObj N (f ≫ g)` of the six-term composition sequence,
uniquely determined by `compKerLeft N f g ≫ ker N (f ≫ g) = ker N f`. -/
@[expose] noncomputable def compKerLeft [IsIdeal N] [HasIdealKernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : kerObj N f ⟶ kerObj N (f ≫ g) :=
  kerLift N (f ≫ g) (ker N f)
    (by rw [← Category.assoc]; exact IsIdeal.postcomp (ker_comp_mem N f) g)

lemma compKerLeft_def [IsIdeal N] [HasIdealKernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    compKerLeft N f g = kerLift N (f ≫ g) (ker N f)
      (by rw [← Category.assoc]; exact IsIdeal.postcomp (ker_comp_mem N f) g) := rfl

@[reassoc (attr := simp)] lemma compKerLeft_ker [IsIdeal N] [HasIdealKernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : compKerLeft N f g ≫ ker N (f ≫ g) = ker N f :=
  kerLift_ker N (f ≫ g) (ker N f) _

/-- Uniqueness characterization of `compKerLeft N f g`. -/
lemma eq_compKerLeft [IsIdeal N] [HasIdealKernels N] (f : A ⟶ B) (g : B ⟶ C_obj)
    {u : kerObj N f ⟶ kerObj N (f ≫ g)} (hu : u ≫ ker N (f ≫ g) = ker N f) :
    u = compKerLeft N f g := eq_kerLift N _ hu

/-- Second morphism `ψ : kerObj N (f ≫ g) ⟶ kerObj N g` of the six-term composition sequence,
uniquely determined by `compKerRight N f g ≫ ker N g = ker N (f ≫ g) ≫ f`. -/
@[expose] noncomputable def compKerRight [HasIdealKernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    kerObj N (f ≫ g) ⟶ kerObj N g :=
  kerLift N g (ker N (f ≫ g) ≫ f) (by rw [Category.assoc]; exact ker_comp_mem N (f ≫ g))

lemma compKerRight_def [HasIdealKernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    compKerRight N f g = kerLift N g (ker N (f ≫ g) ≫ f)
      (by rw [Category.assoc]; exact ker_comp_mem N (f ≫ g)) := rfl

@[reassoc (attr := simp)] lemma compKerRight_ker [HasIdealKernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : compKerRight N f g ≫ ker N g = ker N (f ≫ g) ≫ f :=
  kerLift_ker N g (ker N (f ≫ g) ≫ f) _

/-- Uniqueness characterization of `compKerRight N f g`. -/
lemma eq_compKerRight [HasIdealKernels N] (f : A ⟶ B) (g : B ⟶ C_obj)
    {u : kerObj N (f ≫ g) ⟶ kerObj N g} (hu : u ≫ ker N g = ker N (f ≫ g) ≫ f) :
    u = compKerRight N f g := eq_kerLift N _ hu

/-- Connecting morphism `χ := ker N g ≫ coker N f : kerObj N g ⟶ cokerObj N f` of the six-term
composition sequence. -/
@[expose] noncomputable def compConnecting [HasIdealKernels N] [HasIdealCokernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : kerObj N g ⟶ cokerObj N f := ker N g ≫ coker N f

lemma compConnecting_def [HasIdealKernels N] [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    compConnecting N f g = ker N g ≫ coker N f := rfl

/-- Fourth morphism `ε : cokerObj N f ⟶ cokerObj N (f ≫ g)` of the six-term composition sequence,
uniquely determined by `coker N f ≫ compCokerLeft N f g = g ≫ coker N (f ≫ g)`. -/
@[expose] noncomputable def compCokerLeft [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    cokerObj N f ⟶ cokerObj N (f ≫ g) :=
  cokerDesc N f (g ≫ coker N (f ≫ g)) (by rw [← Category.assoc]; exact comp_coker_mem N (f ≫ g))

lemma compCokerLeft_def [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    compCokerLeft N f g = cokerDesc N f (g ≫ coker N (f ≫ g))
      (by rw [← Category.assoc]; exact comp_coker_mem N (f ≫ g)) := rfl

@[reassoc (attr := simp)] lemma coker_compCokerLeft [HasIdealCokernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : coker N f ≫ compCokerLeft N f g = g ≫ coker N (f ≫ g) :=
  coker_cokerDesc N f (g ≫ coker N (f ≫ g)) _

/-- Uniqueness characterization of `compCokerLeft N f g`. -/
lemma eq_compCokerLeft [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj)
    {u : cokerObj N f ⟶ cokerObj N (f ≫ g)} (hu : coker N f ≫ u = g ≫ coker N (f ≫ g)) :
    u = compCokerLeft N f g := eq_cokerDesc N _ hu

/-- Fifth morphism `ω : cokerObj N (f ≫ g) ⟶ cokerObj N g` of the six-term composition sequence,
uniquely determined by `coker N (f ≫ g) ≫ compCokerRight N f g = coker N g`. -/
@[expose] noncomputable def compCokerRight [IsIdeal N] [HasIdealCokernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : cokerObj N (f ≫ g) ⟶ cokerObj N g :=
  cokerDesc N (f ≫ g) (coker N g)
    (by rw [Category.assoc]; exact IsIdeal.precomp f (comp_coker_mem N g))

lemma compCokerRight_def [IsIdeal N] [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    compCokerRight N f g = cokerDesc N (f ≫ g) (coker N g)
      (by rw [Category.assoc]; exact IsIdeal.precomp f (comp_coker_mem N g)) := rfl

@[reassoc (attr := simp)] lemma coker_compCokerRight [IsIdeal N] [HasIdealCokernels N] (f : A ⟶ B)
    (g : B ⟶ C_obj) : coker N (f ≫ g) ≫ compCokerRight N f g = coker N g :=
  coker_cokerDesc N (f ≫ g) (coker N g) _

/-- Uniqueness characterization of `compCokerRight N f g`. -/
lemma eq_compCokerRight [IsIdeal N] [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj)
    {u : cokerObj N (f ≫ g) ⟶ cokerObj N g} (hu : coker N (f ≫ g) ≫ u = coker N g) :
    u = compCokerRight N f g := eq_cokerDesc N _ hu

/-- `(ker N (f ≫ g), compKerRight N f g)` forms a pullback square of `(f, ker N g)`. -/
theorem isPullback_compKerRight [IsIdeal N] [HasIdealKernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsPullback (ker N (f ≫ g)) (compKerRight N f g) f (ker N g) :=
  IsIdealKernel.isPullback (ker_isIdealKernel N g) (ker_isIdealKernel N (f ≫ g))

/-- `(compCokerLeft N f g, coker N (f ≫ g))` forms a pushout square of `(coker N f, g)`. -/
theorem isPushout_compCokerLeft [IsIdeal N] [HasIdealCokernels N] (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsPushout (coker N f) g (compCokerLeft N f g) (coker N (f ≫ g)) :=
  IsIdealCokernel.isPushout (coker_isIdealCokernel N f) (coker_isIdealCokernel N (f ≫ g))

end CompDefs

section SemiexactComposition

/-- Any `N`-ideal kernel pair `(f, g)` in a semiexact category is `N`-exact at the middle object. -/
theorem IsIdealKernel.isExactAt {N : MorphismProperty C} [IsSemiexact N] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hk : IsIdealKernel N f g) : IsExactAt N f g := by
  have hk_cok := IsIdealKernel.isIdealKernel_of_isIdealCokernel hk (coker_isIdealCokernel N f)
  rw [isExactAt_iff, ← (im_isIdealKernel N f).uniqueIso_hom_comp hk_cok]
  exact (isIdealKernel_iso_comp_iff ((im_isIdealKernel N f).uniqueIso hk_cok) f g).2 hk

/-- Any `N`-ideal cokernel pair `(f, g)` in a semiexact category is `N`-exact at the middle
object. -/
theorem IsIdealCokernel.isExactAt {N : MorphismProperty C} [IsSemiexact N] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hc : IsIdealCokernel N f g) : IsExactAt N f g := by
  have hc_ker := IsIdealCokernel.isIdealCokernel_of_isIdealKernel hc (ker_isIdealKernel N g)
  rw [isExactAt_iff_isIdealCokernel_coim N, ← hc_ker.comp_uniqueIso_hom (coim_isIdealCokernel N g)]
  exact (isIdealCokernel_comp_iso_iff f g (hc_ker.uniqueIso (coim_isIdealCokernel N g))).2 hc

section
variable (N : MorphismProperty C) [IsSemiexact N]

/-- First null-sequence relation: `N (compKerLeft N f g ≫ compKerRight N f g)`. -/
theorem compKerLeft_compKerRight_mem {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    N (compKerLeft N f g ≫ compKerRight N f g) :=
  (isIdealMono_ker N g).cancel_right (by
    rw [Category.assoc, compKerRight_ker, compKerLeft_ker_assoc]; exact ker_comp_mem N f)

/-- Second null-sequence relation: `N (compKerRight N f g ≫ compConnecting N f g)`. -/
theorem compKerRight_compConnecting_mem {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    N (compKerRight N f g ≫ compConnecting N f g) := by
  rw [compConnecting_def, ← Category.assoc, compKerRight_ker, Category.assoc]
  exact IsIdeal.precomp (ker N (f ≫ g)) (comp_coker_mem N f)

/-- Third null-sequence relation: `N (compConnecting N f g ≫ compCokerLeft N f g)`. -/
theorem compConnecting_compCokerLeft_mem {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    N (compConnecting N f g ≫ compCokerLeft N f g) := by
  rw [compConnecting_def, Category.assoc, coker_compCokerLeft, ← Category.assoc]
  exact IsIdeal.postcomp (ker_comp_mem N g) (coker N (f ≫ g))

/-- Fourth null-sequence relation: `N (compCokerLeft N f g ≫ compCokerRight N f g)`. -/
theorem compCokerLeft_compCokerRight_mem {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    N (compCokerLeft N f g ≫ compCokerRight N f g) :=
  (isIdealEpi_coker N f).cancel_left (by
    rw [← Category.assoc, coker_compCokerLeft, Category.assoc, coker_compCokerRight]
    exact comp_coker_mem N g)

/-- In any semiexact category `(C, N)`, `compKerLeft N f g` is an `N`-ideal kernel of
`compKerRight N f g`. -/
theorem isIdealKernel_compKerLeft {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsIdealKernel N (compKerLeft N f g) (compKerRight N f g) := by
  have hk₀ : IsIdealKernel N (compKerLeft N f g ≫ ker N (f ≫ g)) f := by
    rw [compKerLeft_ker]; exact ker_isIdealKernel N f
  have hk₁ : IsIdealKernel N (compKerLeft N f g) (compKerRight N f g ≫ ker N g) := by
    rw [compKerRight_ker]; exact IsIdealKernel.of_comp_mono hk₀
  exact (isIdealKernel_comp_right_iff_of_isIdealMono (isIdealMono_ker N g)
    (compKerRight N f g) (compKerLeft N f g)).1 hk₁

/-- `compKerLeft N f g` belongs to `idealKernels N`. -/
lemma idealKernels_compKerLeft {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    idealKernels N (compKerLeft N f g) :=
  IsIdealKernel.idealKernels (isIdealKernel_compKerLeft N f g)

/-- `compKerLeft N f g` is unconditionally `N`-exact. -/
lemma isIdealExactMor_compKerLeft {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsIdealExactMor N (compKerLeft N f g) :=
  IsIdealKernel.isIdealExactMor (isIdealKernel_compKerLeft N f g)

/-- In any semiexact category `(C, N)`, `compCokerRight N f g` is an `N`-ideal cokernel of
`compCokerLeft N f g`. -/
theorem isIdealCokernel_compCokerRight {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsIdealCokernel N (compCokerLeft N f g) (compCokerRight N f g) := by
  have hc₀ : IsIdealCokernel N g (coker N (f ≫ g) ≫ compCokerRight N f g) := by
    rw [coker_compCokerRight]; exact coker_isIdealCokernel N g
  have hc₁ : IsIdealCokernel N (coker N f ≫ compCokerLeft N f g) (compCokerRight N f g) := by
    rw [coker_compCokerLeft]; exact IsIdealCokernel.of_epi_comp hc₀
  exact (isIdealCokernel_comp_left_iff_of_isIdealEpi (isIdealEpi_coker N f)
    (compCokerLeft N f g) (compCokerRight N f g)).1 hc₁

/-- `compCokerRight N f g` belongs to `idealCokernels N`. -/
lemma idealCokernels_compCokerRight {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    idealCokernels N (compCokerRight N f g) :=
  IsIdealCokernel.idealCokernels (isIdealCokernel_compCokerRight N f g)

/-- `compCokerRight N f g` is unconditionally `N`-exact. -/
lemma isIdealExactMor_compCokerRight {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsIdealExactMor N (compCokerRight N f g) :=
  IsIdealCokernel.isIdealExactMor (isIdealCokernel_compCokerRight N f g)

end

/-- Unconditional exactness of the six-term sequence at `kerObj N f`. -/
theorem isExactAt_mem_compKerLeft {N : MorphismProperty C} [IsSemiexact N]
    {U A B C_obj : C} {f : A ⟶ B} (g : B ⟶ C_obj) {n₀ : U ⟶ kerObj N f} (hn₀ : N n₀) :
    IsExactAt N n₀ (compKerLeft N f g) :=
  (isExactAt_of_mem_left_iff_isIdealMono hn₀ _).2
    (IsIdealKernel.isIdealMono (isIdealKernel_compKerLeft N f g))

/-- Unconditional exactness of the six-term sequence at `kerObj N (f ≫ g)`. -/
theorem isExactAt_compKerLeft_compKerRight (N : MorphismProperty C) [IsSemiexact N]
    {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsExactAt N (compKerLeft N f g) (compKerRight N f g) :=
  IsIdealKernel.isExactAt (isIdealKernel_compKerLeft N f g)

/-- Unconditional exactness of the six-term sequence at `cokerObj N (f ≫ g)`. -/
theorem isExactAt_compCokerLeft_compCokerRight (N : MorphismProperty C) [IsSemiexact N]
    {A B C_obj : C} (f : A ⟶ B) (g : B ⟶ C_obj) :
    IsExactAt N (compCokerLeft N f g) (compCokerRight N f g) :=
  IsIdealCokernel.isExactAt (isIdealCokernel_compCokerRight N f g)

/-- Unconditional exactness of the six-term sequence at `cokerObj N g`. -/
theorem isExactAt_compCokerRight_mem {N : MorphismProperty C} [IsSemiexact N]
    {A B C_obj V : C} (f : A ⟶ B) {g : B ⟶ C_obj} {n₁ : cokerObj N g ⟶ V} (hn₁ : N n₁) :
    IsExactAt N (compCokerRight N f g) n₁ :=
  (isExactAt_of_mem_right_iff_isIdealEpi hn₁ _).2
    (IsIdealCokernel.isIdealEpi (isIdealCokernel_compCokerRight N f g))

end SemiexactComposition

section HomologicalComposition
variable {N : MorphismProperty C} [IsGrandisHomological N] {A B C_obj : C}

/-- In a Grandis homological category `(C, N)`, if `f` is `N`-exact, then `compKerRight N f g` is
`N`-exact. -/
theorem isIdealExactMor_compKerRight {f : A ⟶ B} (g : B ⟶ C_obj) (hf : IsIdealExactMor N f) :
    IsIdealExactMor N (compKerRight N f g) :=
  (isIdealExactMor_of_isPullback
    (isPullback_compKerRight N f g).flip (idealKernels_ker N g) hf).1

/-- In a Grandis homological category `(C, N)`, if `f` is `N`-exact, then the six-term composition
sequence `(compKerRight N f g, compConnecting N f g)` is `N`-exact at `kerObj N g`. -/
theorem isExactAt_compKerRight_compConnecting {f : A ⟶ B} (g : B ⟶ C_obj)
    (hf : IsIdealExactMor N f) : IsExactAt N (compKerRight N f g) (compConnecting N f g) := by
  have hP := (isPullback_compKerRight N f g).flip
  have hmono := isIdealMono_cokerMap_of_isPullback hP (idealKernels_ker N g) hf
  rw [isExactAt_iff, compConnecting_def, ← coker_cokerMap N hP.w]
  exact (isIdealKernel_comp_right_iff_of_isIdealMono hmono
    (coker N (compKerRight N f g)) (im N (compKerRight N f g))).2
      (im_isIdealKernel N (compKerRight N f g))

/-- If `f` is `N`-exact and `N (compConnecting N f g)` holds in a Grandis homological category,
then `compKerRight N f g` belongs to `idealCokernels N`. -/
theorem idealCokernels_compKerRight_of_connecting_mem {f : A ⟶ B} {g : B ⟶ C_obj}
    (hf : IsIdealExactMor N f) (hχ : N (compConnecting N f g)) :
    idealCokernels N (compKerRight N f g) :=
  (idealCokernels_iff_isIdealExactMor_and_isIdealEpi N _).2
    ⟨isIdealExactMor_compKerRight g hf,
      (isExactAt_of_mem_right_iff_isIdealEpi hχ _).1 (isExactAt_compKerRight_compConnecting g hf)⟩

/-- In a Grandis homological category `(C, N)`, if `g` is `N`-exact, then `compCokerLeft N f g` is
`N`-exact. -/
theorem isIdealExactMor_compCokerLeft (f : A ⟶ B) {g : B ⟶ C_obj} (hg : IsIdealExactMor N g) :
    IsIdealExactMor N (compCokerLeft N f g) :=
  (isIdealExactMor_of_isPushout
    (isPushout_compCokerLeft N f g).flip (idealCokernels_coker N f) hg).1

/-- In a Grandis homological category `(C, N)`, if `g` is `N`-exact, then the six-term composition
sequence `(compConnecting N f g, compCokerLeft N f g)` is `N`-exact at `cokerObj N f`. -/
theorem isExactAt_compConnecting_compCokerLeft (f : A ⟶ B) {g : B ⟶ C_obj}
    (hg : IsIdealExactMor N g) : IsExactAt N (compConnecting N f g) (compCokerLeft N f g) := by
  have hPO := (isPushout_compCokerLeft N f g).flip
  have hepi := isIdealEpi_kerMap_of_isPushout hPO (idealCokernels_coker N f) hg
  rw [isExactAt_iff_isIdealCokernel_coim N, compConnecting_def, ← kerMap_ker N hPO.w]
  exact (isIdealCokernel_comp_left_iff_of_isIdealEpi hepi
    (ker N (compCokerLeft N f g)) (coim N (compCokerLeft N f g))).2
      (coim_isIdealCokernel N (compCokerLeft N f g))

/-- If `g` is `N`-exact and `N (compConnecting N f g)` holds in a Grandis homological category,
then `compCokerLeft N f g` belongs to `idealKernels N`. -/
theorem idealKernels_compCokerLeft_of_connecting_mem {f : A ⟶ B} {g : B ⟶ C_obj}
    (hg : IsIdealExactMor N g) (hχ : N (compConnecting N f g)) :
    idealKernels N (compCokerLeft N f g) :=
  (idealKernels_iff_isIdealExactMor_and_isIdealMono N _).2
    ⟨isIdealExactMor_compCokerLeft f hg,
      (isExactAt_of_mem_left_iff_isIdealMono hχ _).1 (isExactAt_compConnecting_compCokerLeft f hg)⟩

end HomologicalComposition

end CompositionLemma

end MorphismProperty

end PaperLib.CategoryTheory
