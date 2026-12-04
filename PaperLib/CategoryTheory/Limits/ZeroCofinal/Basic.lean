module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Zero-Cofinal and Zero-Initial Functors: Definitions, Closure, and Witnesses

This module defines zero-cofinal and zero-initial functors (`CategoryTheory.Functor.IsZeroCofinal`
and `CategoryTheory.Functor.IsZeroInitial`), establishes their morphism-closure characterizations,
opposite-category duality, essential-surjectivity sufficiency, invariance under natural
isomorphism, stability under composition with full functors and Cartesian products, and provides
positive and negative `[Nontrivial]` witnesses.

## Main declarations

- `CategoryTheory.Functor.IsZeroCofinal`, `CategoryTheory.Functor.IsZeroInitial`: zero-cofinal and
  zero-initial functors whose costructured or structured comma categories vanish outside the
  essential image.
- `CategoryTheory.Functor.isZeroCofinal_iff_forall_hom_mem_essImage`,
  `CategoryTheory.Functor.isZeroInitial_iff_forall_hom_mem_essImage`: characterization in terms of
  morphisms out of or into the essential image.
- `CategoryTheory.Functor.isZeroCofinal_op_iff`, `CategoryTheory.Functor.isZeroInitial_op_iff`,
  `CategoryTheory.Functor.IsZeroCofinal.of_essSurj`,
  `CategoryTheory.Functor.IsZeroInitial.of_essSurj`,
  `CategoryTheory.Functor.IsZeroCofinal.of_natIso`,
  `CategoryTheory.Functor.IsZeroInitial.of_natIso`,
  `CategoryTheory.Functor.IsZeroCofinal.comp`, `CategoryTheory.Functor.IsZeroInitial.comp`,
  `CategoryTheory.Functor.IsZeroCofinal.prod`, `CategoryTheory.Functor.IsZeroInitial.prod`:
  duality and closure properties.
- `CategoryTheory.Functor.exists_nontrivial_isZeroCofinal`,
  `CategoryTheory.Functor.exists_nontrivial_not_isZeroCofinal`,
  `CategoryTheory.Functor.exists_nontrivial_isZeroInitial`,
  `CategoryTheory.Functor.exists_nontrivial_not_isZeroInitial`: nontrivial positive and negative
  witnesses.
-/

@[expose] public section

section ZeroCofinalDefs

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]

/-- A functor $G : J \to I$ is zero-cofinal if for every $i \in I$ outside $G.\mathrm{essImage}$,
the comma category `CategoryTheory.CostructuredArrow` of morphisms $G(j) \to i$ is empty. -/
def IsZeroCofinal (G : J ⥤ I) : Prop :=
  ∀ i : I, ¬ G.essImage i → IsEmpty (CostructuredArrow G i)

/-- Dual to `CategoryTheory.Functor.IsZeroCofinal`: $G : J \to I$ is zero-initial if for every
$i \in I$ outside $G.\mathrm{essImage}$, `CategoryTheory.StructuredArrow` at $i$ is empty. -/
def IsZeroInitial (G : J ⥤ I) : Prop :=
  ∀ i : I, ¬ G.essImage i → IsEmpty (StructuredArrow i G)

/-- Untagged definitional unfolding of `CategoryTheory.Functor.IsZeroCofinal`. -/
lemma isZeroCofinal_def (G : J ⥤ I) :
    G.IsZeroCofinal = (∀ i : I, ¬ G.essImage i → IsEmpty (CostructuredArrow G i)) := rfl

/-- Untagged definitional unfolding of `CategoryTheory.Functor.IsZeroInitial`. -/
lemma isZeroInitial_def (G : J ⥤ I) :
    G.IsZeroInitial = (∀ i : I, ¬ G.essImage i → IsEmpty (StructuredArrow i G)) := rfl

/-- Characterization of `CategoryTheory.Functor.IsZeroCofinal` by emptiness of costructured
comma categories outside `G.essImage`. -/
@[simp, grind =]
lemma isZeroCofinal_iff (G : J ⥤ I) :
    G.IsZeroCofinal ↔ ∀ i : I, ¬ G.essImage i → IsEmpty (CostructuredArrow G i) := Iff.rfl

/-- Characterization of `CategoryTheory.Functor.IsZeroInitial` by emptiness of structured comma
categories outside `G.essImage`. -/
@[simp, grind =]
lemma isZeroInitial_iff (G : J ⥤ I) :
    G.IsZeroInitial ↔ ∀ i : I, ¬ G.essImage i → IsEmpty (StructuredArrow i G) := Iff.rfl

/-- If `G : J ⥤ I` is zero-cofinal, then the codomain of any morphism `G.obj j ⟶ i` lies in the
essential image of `G`. -/
lemma IsZeroCofinal.mem_essImage_of_hom {G : J ⥤ I} (hG : G.IsZeroCofinal) {j : J} {i : I}
    (f : G.obj j ⟶ i) : G.essImage i := by
  by_contra hni
  exact (hG i hni).false (CostructuredArrow.mk f)

/-- If `G : J ⥤ I` is zero-initial, then the domain of any morphism `i ⟶ G.obj j` lies in the
essential image of `G`. -/
lemma IsZeroInitial.mem_essImage_of_hom {G : J ⥤ I} (hG : G.IsZeroInitial) {i : I} {j : J}
    (f : i ⟶ G.obj j) : G.essImage i := by
  by_contra hni
  exact (hG i hni).false (StructuredArrow.mk f)

/-- $G$ is zero-cofinal iff every morphism out of $G(j)$ lands in the essential image of $G$. -/
theorem isZeroCofinal_iff_forall_hom_mem_essImage (G : J ⥤ I) :
    G.IsZeroCofinal ↔ ∀ ⦃j : J⦄ ⦃i : I⦄, (G.obj j ⟶ i) → G.essImage i :=
  ⟨fun hG _ _ f ↦ hG.mem_essImage_of_hom f, fun h _ hni ↦ ⟨fun g ↦ hni (h g.hom)⟩⟩

/-- $G$ is zero-initial iff every morphism into $G(j)$ starts in the essential image of $G$. -/
theorem isZeroInitial_iff_forall_hom_mem_essImage (G : J ⥤ I) :
    G.IsZeroInitial ↔ ∀ ⦃i : I⦄ ⦃j : J⦄, (i ⟶ G.obj j) → G.essImage i :=
  ⟨fun hG _ _ f ↦ hG.mem_essImage_of_hom f, fun h _ hni ↦ ⟨fun g ↦ hni (h g.hom)⟩⟩

private lemma op_essImage_op_iff (G : J ⥤ I) (i : I) :
    G.op.essImage (Opposite.op i) ↔ G.essImage i :=
  ⟨fun ⟨j, ⟨e⟩⟩ ↦ ⟨Opposite.unop j, ⟨e.unop.symm⟩⟩,
    fun ⟨j, ⟨e⟩⟩ ↦ ⟨Opposite.op j, ⟨e.op.symm⟩⟩⟩

/-- Passing to opposite categories exchanges `CategoryTheory.Functor.IsZeroCofinal` and
`CategoryTheory.Functor.IsZeroInitial`. -/
@[grind =]
theorem isZeroCofinal_op_iff (G : J ⥤ I) :
    G.op.IsZeroCofinal ↔ G.IsZeroInitial := by
  rw [isZeroCofinal_iff_forall_hom_mem_essImage, isZeroInitial_iff_forall_hom_mem_essImage]
  refine ⟨fun h i _ f ↦ (op_essImage_op_iff G i).mp (h f.op), fun h _ i f ↦ ?_⟩
  rcases i with ⟨i⟩
  exact (op_essImage_op_iff G i).mpr (h f.unop)

/-- Passing to opposite categories exchanges `CategoryTheory.Functor.IsZeroInitial` and
`CategoryTheory.Functor.IsZeroCofinal`. -/
@[grind =]
theorem isZeroInitial_op_iff (G : J ⥤ I) :
    G.op.IsZeroInitial ↔ G.IsZeroCofinal := by
  rw [isZeroInitial_iff_forall_hom_mem_essImage, isZeroCofinal_iff_forall_hom_mem_essImage]
  refine ⟨fun h _ i f ↦ (op_essImage_op_iff G i).mp (h f.op), fun h i _ f ↦ ?_⟩
  rcases i with ⟨i⟩
  exact (op_essImage_op_iff G i).mpr (h f.unop)

/-- Every essentially surjective functor is zero-cofinal because the complement of its essential
image is empty. -/
lemma IsZeroCofinal.of_essSurj (G : J ⥤ I) [G.EssSurj] : G.IsZeroCofinal :=
  fun i hni ↦ (hni (EssSurj.mem_essImage G i)).elim

/-- Every essentially surjective functor is zero-initial because the complement of its essential
image is empty. -/
lemma IsZeroInitial.of_essSurj (G : J ⥤ I) [G.EssSurj] : G.IsZeroInitial :=
  fun i hni ↦ (hni (EssSurj.mem_essImage G i)).elim

end CategoryTheory.Functor

end ZeroCofinalDefs

section ZeroCofinalClosure

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

/-- Zero-cofinality of a functor is preserved under natural isomorphism. -/
lemma IsZeroCofinal.of_natIso {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
    {G₁ G₂ : J ⥤ I} (hG₁ : G₁.IsZeroCofinal) (e : G₁ ≅ G₂) : G₂.IsZeroCofinal := by
  rw [isZeroCofinal_iff_forall_hom_mem_essImage] at hG₁ ⊢
  exact fun j _ f ↦ essImage.ofNatIso e (hG₁ (e.hom.app j ≫ f))

/-- Naturally isomorphic functors `G₁ ≅ G₂` are simultaneously zero-cofinal. -/
lemma isZeroCofinal_iff_of_natIso {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
    {G₁ G₂ : J ⥤ I} (e : G₁ ≅ G₂) : G₁.IsZeroCofinal ↔ G₂.IsZeroCofinal :=
  ⟨fun h ↦ h.of_natIso e, fun h ↦ h.of_natIso e.symm⟩

/-- Zero-initiality of a functor is preserved under natural isomorphism. -/
lemma IsZeroInitial.of_natIso {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
    {G₁ G₂ : J ⥤ I} (hG₁ : G₁.IsZeroInitial) (e : G₁ ≅ G₂) : G₂.IsZeroInitial := by
  rw [isZeroInitial_iff_forall_hom_mem_essImage] at hG₁ ⊢
  exact fun _ j f ↦ essImage.ofNatIso e (hG₁ (f ≫ e.inv.app j))

/-- Naturally isomorphic functors `G₁ ≅ G₂` are simultaneously zero-initial. -/
lemma isZeroInitial_iff_of_natIso {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
    {G₁ G₂ : J ⥤ I} (e : G₁ ≅ G₂) : G₁.IsZeroInitial ↔ G₂.IsZeroInitial :=
  ⟨fun h ↦ h.of_natIso e, fun h ↦ h.of_natIso e.symm⟩

/-- Composition of zero-cofinal functors $G : J \to K$ and $H : K \to I$ is zero-cofinal when $H$
is full. -/
theorem IsZeroCofinal.comp {J : Type u₁} [Category.{v₁} J] {K : Type u₂} [Category.{v₂} K]
    {I : Type u₃} [Category.{v₃} I] {G : J ⥤ K} {H : K ⥤ I} [H.Full]
    (hG : G.IsZeroCofinal) (hH : H.IsZeroCofinal) : (G ⋙ H).IsZeroCofinal := by
  rw [isZeroCofinal_iff_forall_hom_mem_essImage]
  intro j i f
  obtain ⟨k, ⟨ek⟩⟩ := hH.mem_essImage_of_hom f
  obtain ⟨j', ⟨ej'⟩⟩ := hG.mem_essImage_of_hom (H.preimage (f ≫ ek.inv))
  exact ⟨j', ⟨H.mapIso ej' ≪≫ ek⟩⟩

/-- Composition of zero-initial functors $G : J \to K$ and $H : K \to I$ is zero-initial when $H$
is full. -/
theorem IsZeroInitial.comp {J : Type u₁} [Category.{v₁} J] {K : Type u₂} [Category.{v₂} K]
    {I : Type u₃} [Category.{v₃} I] {G : J ⥤ K} {H : K ⥤ I} [H.Full]
    (hG : G.IsZeroInitial) (hH : H.IsZeroInitial) : (G ⋙ H).IsZeroInitial := by
  rw [isZeroInitial_iff_forall_hom_mem_essImage]
  intro i j f
  obtain ⟨k, ⟨ek⟩⟩ := hH.mem_essImage_of_hom f
  obtain ⟨j', ⟨ej'⟩⟩ := hG.mem_essImage_of_hom (H.preimage (ek.hom ≫ f))
  exact ⟨j', ⟨H.mapIso ej' ≪≫ ek⟩⟩

/-- Cartesian product of two zero-cofinal functors is zero-cofinal. -/
theorem IsZeroCofinal.prod {J₁ : Type u₁} [Category.{v₁} J₁] {I₁ : Type u₂} [Category.{v₂} I₁]
    {J₂ : Type u₃} [Category.{v₃} J₂] {I₂ : Type u₄} [Category.{v₄} I₂]
    {G₁ : J₁ ⥤ I₁} {G₂ : J₂ ⥤ I₂}
    (h₁ : G₁.IsZeroCofinal) (h₂ : G₂.IsZeroCofinal) : (G₁.prod G₂).IsZeroCofinal := by
  rw [isZeroCofinal_iff_forall_hom_mem_essImage]
  intro j i f
  obtain ⟨j₁', ⟨e₁⟩⟩ := h₁.mem_essImage_of_hom f.1
  obtain ⟨j₂', ⟨e₂⟩⟩ := h₂.mem_essImage_of_hom f.2
  exact ⟨(j₁', j₂'), ⟨Iso.prod e₁ e₂ ≪≫ prod.etaIso i⟩⟩

/-- Cartesian product of two zero-initial functors is zero-initial. -/
theorem IsZeroInitial.prod {J₁ : Type u₁} [Category.{v₁} J₁] {I₁ : Type u₂} [Category.{v₂} I₁]
    {J₂ : Type u₃} [Category.{v₃} J₂] {I₂ : Type u₄} [Category.{v₄} I₂]
    {G₁ : J₁ ⥤ I₁} {G₂ : J₂ ⥤ I₂}
    (h₁ : G₁.IsZeroInitial) (h₂ : G₂.IsZeroInitial) : (G₁.prod G₂).IsZeroInitial := by
  rw [isZeroInitial_iff_forall_hom_mem_essImage]
  intro i j f
  obtain ⟨j₁', ⟨e₁⟩⟩ := h₁.mem_essImage_of_hom f.1
  obtain ⟨j₂', ⟨e₂⟩⟩ := h₂.mem_essImage_of_hom f.2
  exact ⟨(j₁', j₂'), ⟨Iso.prod e₁ e₂ ≪≫ prod.etaIso i⟩⟩

end CategoryTheory.Functor

end ZeroCofinalClosure

section ZeroCofinalWitnesses

open CategoryTheory

namespace CategoryTheory.Functor

private def boolFalseIncl : {x : Bool // x = false} ⥤ Bool :=
  Monotone.functor (fun _ _ h ↦ Subtype.mk_le_mk.mp h)

private lemma full_boolFalseIncl : boolFalseIncl.Full where
  map_surjective f := ⟨homOfLE (Subtype.mk_le_mk.mpr (leOfHom f)), rfl⟩

private lemma faithful_boolFalseIncl : boolFalseIncl.Faithful where
  map_injective _ := Subsingleton.elim _ _

private lemma not_essSurj_boolFalseIncl : ¬ boolFalseIncl.EssSurj := by
  intro hsurj
  obtain ⟨j, ⟨iso⟩⟩ := hsurj.mem_essImage true
  have hle : true ≤ j.1 := leOfHom iso.inv
  rw [j.2] at hle
  exact absurd hle (by decide)

private lemma not_essSurj_boolFalseIncl_op : ¬ boolFalseIncl.op.EssSurj := by
  intro hsurj
  apply not_essSurj_boolFalseIncl
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨j, ⟨iso⟩⟩ := hsurj.mem_essImage (Opposite.op y)
  exact ⟨Opposite.unop j, ⟨iso.unop.symm⟩⟩

private lemma isZeroInitial_boolFalseIncl : boolFalseIncl.IsZeroInitial := by
  rw [isZeroInitial_iff_forall_hom_mem_essImage]
  intro i j f
  have hle : i ≤ j.1 := leOfHom f
  rw [j.2] at hle
  have hi : i = false := by cases i <;> first | rfl | exact absurd hle (by decide)
  subst hi
  exact ⟨⟨false, rfl⟩, ⟨Iso.refl _⟩⟩

private lemma not_isZeroCofinal_boolFalseIncl : ¬ boolFalseIncl.IsZeroCofinal := by
  intro hG
  obtain ⟨j, ⟨iso⟩⟩ :=
    hG.mem_essImage_of_hom (j := ⟨false, rfl⟩) (i := true) (homOfLE (Bool.false_le true))
  have hle : true ≤ j.1 := leOfHom iso.inv
  rw [j.2] at hle
  exact absurd hle (by decide)

private lemma nontrivial_boolOp : Nontrivial Boolᵒᵖ :=
  ⟨Opposite.op false, Opposite.op true, fun h ↦ Bool.false_ne_true (Opposite.op_injective h)⟩

/-- Positive nontrivial witness for `CategoryTheory.Functor.IsZeroCofinal`: there exists a fully
faithful, non-essentially surjective functor into a nontrivial category that is zero-cofinal. -/
theorem exists_nontrivial_isZeroCofinal :
    ∃ (J I : Type) (catJ : SmallCategory J) (catI : SmallCategory I), Nontrivial I ∧
      ∃ G : @Functor J catJ I catI, G.Full ∧ G.Faithful ∧ ¬ G.EssSurj ∧ G.IsZeroCofinal := by
  have := full_boolFalseIncl
  have := faithful_boolFalseIncl
  exact ⟨({x : Bool // x = false})ᵒᵖ, Boolᵒᵖ, inferInstance, inferInstance, nontrivial_boolOp,
    boolFalseIncl.op, inferInstance, inferInstance, not_essSurj_boolFalseIncl_op,
    (isZeroCofinal_op_iff _).mpr isZeroInitial_boolFalseIncl⟩

/-- Negative nontrivial witness for `CategoryTheory.Functor.IsZeroCofinal`: there exists a fully
faithful, non-essentially surjective functor into a nontrivial category that is not zero-cofinal. -/
theorem exists_nontrivial_not_isZeroCofinal :
    ∃ (J I : Type) (catJ : SmallCategory J) (catI : SmallCategory I), Nontrivial I ∧
      ∃ G : @Functor J catJ I catI, G.Full ∧ G.Faithful ∧ ¬ G.EssSurj ∧ ¬ G.IsZeroCofinal :=
  ⟨{x : Bool // x = false}, Bool, inferInstance, inferInstance, inferInstance,
    boolFalseIncl, full_boolFalseIncl, faithful_boolFalseIncl, not_essSurj_boolFalseIncl,
    not_isZeroCofinal_boolFalseIncl⟩

/-- Positive nontrivial witness for `CategoryTheory.Functor.IsZeroInitial`: there exists a fully
faithful, non-essentially surjective functor into a nontrivial category that is zero-initial. -/
theorem exists_nontrivial_isZeroInitial :
    ∃ (J I : Type) (catJ : SmallCategory J) (catI : SmallCategory I), Nontrivial I ∧
      ∃ G : @Functor J catJ I catI, G.Full ∧ G.Faithful ∧ ¬ G.EssSurj ∧ G.IsZeroInitial :=
  ⟨{x : Bool // x = false}, Bool, inferInstance, inferInstance, inferInstance,
    boolFalseIncl, full_boolFalseIncl, faithful_boolFalseIncl, not_essSurj_boolFalseIncl,
    isZeroInitial_boolFalseIncl⟩

/-- Negative nontrivial witness for `CategoryTheory.Functor.IsZeroInitial`: there exists a fully
faithful, non-essentially surjective functor into a nontrivial category that is not zero-initial. -/
theorem exists_nontrivial_not_isZeroInitial :
    ∃ (J I : Type) (catJ : SmallCategory J) (catI : SmallCategory I), Nontrivial I ∧
      ∃ G : @Functor J catJ I catI, G.Full ∧ G.Faithful ∧ ¬ G.EssSurj ∧ ¬ G.IsZeroInitial := by
  have := full_boolFalseIncl
  have := faithful_boolFalseIncl
  exact ⟨({x : Bool // x = false})ᵒᵖ, Boolᵒᵖ, inferInstance, inferInstance, nontrivial_boolOp,
    boolFalseIncl.op, inferInstance, inferInstance, not_essSurj_boolFalseIncl_op,
    fun hG ↦ not_isZeroCofinal_boolFalseIncl ((isZeroInitial_op_iff _).mp hG)⟩

end CategoryTheory.Functor

end ZeroCofinalWitnesses
