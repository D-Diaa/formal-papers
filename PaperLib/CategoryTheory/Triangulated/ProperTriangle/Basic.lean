module

public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import TauCeti.CategoryTheory.Triangulated.Prod

/-!
# Proper Classes of Triangles, Octahedral Base Change, and Relative Projectives/Injectives

Beligiannis's theory of proper classes of triangles in pretriangulated and triangulated categories:
product triangulated structure, split triangles and binary biproducts, octahedral base/cobase
change, saturation equivalence, proper classes (`split`, `all`, `prod`), relative
$\mathrm{Hom}$-exactness, relative projectives/injectives, and Beligiannis's recognition theorem.

## Main declarations

* `PaperLib.CategoryTheory.Pretriangulated.isTriangulated_prod`: product triangulated theorem on
  `C × D`.
* `PaperLib.CategoryTheory.Triangulated.IsSplitTriangle`,
  `PaperLib.CategoryTheory.Triangulated.isSplitTriangle_tfae`,
  `PaperLib.CategoryTheory.Triangulated.splitTriangles`,
  `PaperLib.CategoryTheory.Triangulated.biproductTriangle`,
  `PaperLib.CategoryTheory.Triangulated.biproductTriangle_distinguished`: split triangles and
  biproducts.
* `PaperLib.CategoryTheory.Triangulated.BaseChangeDiagram`,
  `PaperLib.CategoryTheory.Triangulated.exists_baseChange`,
  `PaperLib.CategoryTheory.Triangulated.CobaseChangeDiagram`,
  `PaperLib.CategoryTheory.Triangulated.exists_cobaseChange`,
  `PaperLib.CategoryTheory.Triangulated.isBaseChangeSaturated_iff_isCobaseChangeSaturated`:
  base/cobase change.
* `PaperLib.CategoryTheory.Triangulated.ProperClass`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.split`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.all`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.prod`: proper classes of triangles, order
  bounds, and products.
* `PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact`,
  `PaperLib.CategoryTheory.Triangulated.IsCovariantHomExact`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.projective`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.injective`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.HasEnoughProjectives`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.HasEnoughInjectives`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.mem_iff_isCovariantHomExact_projective`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.mem_iff_isContravariantHomExact_injective`:
  relative projectives/injectives and recognition theorem.

## References

* A. Beligiannis, *Relative Homological Algebra and Purity in Triangulated Categories*,
  J. Algebra 227 (2000), no. 1, 268–361, doi:10.1006/jabr.1999.8237.
* J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque 239 (1996).
* A. Neeman, *Triangulated Categories*, Annals of Mathematics Studies 148, Princeton University
  Press, 2001, doi:10.1515/9781400837212.
* D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  LMS Lecture Note Series 119, Cambridge University Press, 1988, doi:10.1017/cbo9780511629228.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer-Verlag, Berlin, 2006, doi:10.1007/3-540-27950-4.
-/

public section

universe v u v₁ u₁ v₂ u₂

namespace PaperLib.CategoryTheory.Pretriangulated

section ProdTriangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  ZeroObject

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The product of two triangulated categories is triangulated for the componentwise
shift and pretriangulated structure. -/
theorem isTriangulated_prod [IsTriangulated C] [IsTriangulated D] :
    IsTriangulated (C × D) :=
  { octahedron_axiom := fun {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm
        {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ ↦ by
      let o₁ := _root_.CategoryTheory.Triangulated.someOctahedron
        (congrArg _root_.Prod.fst comm) h₁₂.1 h₂₃.1 h₁₃.1
      let o₂ := _root_.CategoryTheory.Triangulated.someOctahedron
        (congrArg _root_.Prod.snd comm) h₁₂.2 h₂₃.2 h₁₃.2
      refine ⟨{
        m₁ := (o₁.m₁, o₂.m₁), m₃ := (o₁.m₃, o₂.m₃)
        comm₁ := Prod.hom_ext o₁.comm₁ o₂.comm₁
        comm₂ := Prod.hom_ext (by simpa using o₁.comm₂) (by simpa using o₂.comm₂)
        comm₃ := Prod.hom_ext o₁.comm₃ o₂.comm₃
        comm₄ := Prod.hom_ext (by simpa using o₁.comm₄) (by simpa using o₂.comm₄)
        mem := ⟨isomorphic_distinguished _ o₁.mem _ (Triangle.isoMk _ _ (Iso.refl _)
            (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)),
          isomorphic_distinguished _ o₂.mem _ (Triangle.isoMk _ _ (Iso.refl _)
            (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp))⟩ }⟩ }

end ProdTriangulated

end PaperLib.CategoryTheory.Pretriangulated

namespace PaperLib.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated Preadditive ZeroObject

section SplitAndBiproduct

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A triangle `T` is a **split triangle** if it is distinguished and its connecting morphism
`T.mor₃` vanishes. -/
@[expose] def IsSplitTriangle (T : Triangle C) : Prop := T ∈ distTriang C ∧ T.mor₃ = 0

/-- Definitional unfolding of `IsSplitTriangle`. -/
theorem isSplitTriangle_def (T : Triangle C) :
    IsSplitTriangle T ↔ T ∈ distTriang C ∧ T.mor₃ = 0 := Iff.rfl

/-- A triangle is split iff it is distinguished and its connecting morphism vanishes. -/
@[grind =] theorem isSplitTriangle_iff (T : Triangle C) :
    IsSplitTriangle T ↔ T ∈ distTriang C ∧ T.mor₃ = 0 := Iff.rfl

lemma IsSplitTriangle.distinguished {T : Triangle C} (h : IsSplitTriangle T) :
    T ∈ distTriang C := h.1

lemma IsSplitTriangle.mor₃_eq_zero {T : Triangle C} (h : IsSplitTriangle T) : T.mor₃ = 0 := h.2

/-- Five equivalent characterizations of a split distinguished triangle. -/
theorem isSplitTriangle_tfae {T : Triangle C} (hT : T ∈ distTriang C) :
    List.TFAE [IsSplitTriangle T, IsSplitMono T.mor₁, IsSplitEpi T.mor₂, T.mor₃ = 0,
      Nonempty (T ≅ binaryBiproductTriangle T.obj₁ T.obj₃)] := by
  tfae_have 1 ↔ 4 := ⟨fun h ↦ h.2, fun h ↦ ⟨hT, h⟩⟩
  tfae_have 4 → 2 := fun h ↦ have : Mono T.mor₁ := T.mono₁ hT h; isSplitMono_of_mono T.mor₁
  tfae_have 2 → 4 := fun _ ↦ T.mor₃_eq_zero_of_mono₁ hT inferInstance
  tfae_have 4 → 3 := fun h ↦ have : Epi T.mor₂ := T.epi₂ hT h; isSplitEpi_of_epi T.mor₂
  tfae_have 3 → 4 := fun _ ↦ T.mor₃_eq_zero_of_epi₂ hT inferInstance
  tfae_have 4 → 5 := fun h ↦ by
    obtain ⟨e, he₁, he₂⟩ := exists_iso_binaryBiproduct_of_distTriang T hT h
    exact ⟨Triangle.isoMk T (binaryBiproductTriangle T.obj₁ T.obj₃) (Iso.refl _) e (Iso.refl _)
      (by dsimp [binaryBiproductTriangle]; rw [Category.id_comp, he₁])
      (by dsimp [binaryBiproductTriangle]; rw [Category.comp_id, he₂])
      (by dsimp [binaryBiproductTriangle]; rw [h, zero_comp, comp_zero])⟩
  tfae_have 5 → 4 := fun ⟨e⟩ ↦ by
    have hcomm := e.hom.comm₃; dsimp [binaryBiproductTriangle] at hcomm
    rw [comp_zero] at hcomm
    exact (IsIso.comp_right_eq_zero _ ((shiftFunctor C (1 : ℤ)).map e.hom.hom₁)).mp hcomm
  tfae_finish

lemma isSplitTriangle_iff_mor₃_eq_zero {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitTriangle T ↔ T.mor₃ = 0 := (isSplitTriangle_tfae hT).out 1 4

lemma isSplitTriangle_iff_isSplitMono_mor₁ {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitTriangle T ↔ IsSplitMono T.mor₁ := (isSplitTriangle_tfae hT).out 1 2

lemma isSplitTriangle_iff_isSplitEpi_mor₂ {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitTriangle T ↔ IsSplitEpi T.mor₂ := (isSplitTriangle_tfae hT).out 1 3

lemma isSplitTriangle_iff_nonempty_iso_binaryBiproduct {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitTriangle T ↔ Nonempty (T ≅ binaryBiproductTriangle T.obj₁ T.obj₃) :=
  (isSplitTriangle_tfae hT).out 1 5

lemma isSplitMono_mor₁_iff_isSplitEpi_mor₂ {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitMono T.mor₁ ↔ IsSplitEpi T.mor₂ := (isSplitTriangle_tfae hT).out 2 3

lemma isSplitMono_mor₁_iff_mor₃_eq_zero {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitMono T.mor₁ ↔ T.mor₃ = 0 := (isSplitTriangle_tfae hT).out 2 4

lemma isSplitEpi_mor₂_iff_mor₃_eq_zero {T : Triangle C} (hT : T ∈ distTriang C) :
    IsSplitEpi T.mor₂ ↔ T.mor₃ = 0 := (isSplitTriangle_tfae hT).out 3 4

lemma mor₃_eq_zero_iff_nonempty_iso_binaryBiproduct {T : Triangle C} (hT : T ∈ distTriang C) :
    T.mor₃ = 0 ↔ Nonempty (T ≅ binaryBiproductTriangle T.obj₁ T.obj₃) :=
  (isSplitTriangle_tfae hT).out 4 5

variable (C) in
/-- The set of all split distinguished triangles in `C`. -/
def splitTriangles : Set (Triangle C) := {T | IsSplitTriangle T}

@[simp] lemma mem_splitTriangles_iff (T : Triangle C) :
    T ∈ splitTriangles C ↔ IsSplitTriangle T := Iff.rfl

lemma contractibleTriangle_mem_splitTriangles (X : C) :
    contractibleTriangle X ∈ splitTriangles C := ⟨contractible_distinguished X, rfl⟩

lemma contractible₁_mem_splitTriangles (X : C) :
    Triangle.mk (0 : 0 ⟶ X) (𝟙 X) 0 ∈ splitTriangles C := ⟨contractible_distinguished₁ X, rfl⟩

lemma binaryBiproductTriangle_mem_splitTriangles (X₁ X₂ : C) :
    binaryBiproductTriangle X₁ X₂ ∈ splitTriangles C :=
  ⟨binaryBiproductTriangle_distinguished X₁ X₂, rfl⟩

lemma IsSplitTriangle.of_iso {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂) (h : IsSplitTriangle T₁) :
    IsSplitTriangle T₂ :=
  ⟨isomorphic_distinguished _ h.1 _ e.symm, (IsIso.comp_right_eq_zero _
    ((shiftFunctor C (1 : ℤ)).map e.inv.hom₁)).mp (by rw [e.inv.comm₃, h.2, comp_zero])⟩

lemma IsSplitTriangle.shift {T : Triangle C} (h : IsSplitTriangle T) (n : ℤ) :
    IsSplitTriangle ((Triangle.shiftFunctor C n).obj T) :=
  ⟨Triangle.shift_distinguished T h.1 n, by
    dsimp [Triangle.shiftFunctor]; rw [h.2, Functor.map_zero]; simp; rfl⟩

/-- The binary biproduct of two triangles `T₁` and `T₂` in `C`. -/
@[expose, simps!] noncomputable def biproductTriangle (T₁ T₂ : Triangle C) : Triangle C :=
  Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
    (biprod.map T₁.mor₃ T₂.mor₃ ≫ biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧'))

private noncomputable def biprodIsoBoolPi {X₁ X₂ : C} (G : Bool → C)
    (h₁ : X₁ ≅ G true) (h₂ : X₂ ≅ G false) : X₁ ⊞ X₂ ≅ ∏ᶜ G where
  hom := Pi.lift fun b ↦ match b with
    | true => (biprod.fst : X₁ ⊞ X₂ ⟶ X₁) ≫ h₁.hom
    | false => (biprod.snd : X₁ ⊞ X₂ ⟶ X₂) ≫ h₂.hom
  inv := biprod.lift (Pi.π G true ≫ h₁.inv) (Pi.π G false ≫ h₂.inv)
  hom_inv_id := by apply biprod.hom_ext <;> simp
  inv_hom_id := by ext b; cases b <;> simp

/-- The binary biproduct of two distinguished triangles is distinguished. -/
theorem biproductTriangle_distinguished {T₁ T₂ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) :
    biproductTriangle T₁ T₂ ∈ distTriang C := by
  let F : Bool → Triangle C := fun b ↦ match b with | true => T₁ | false => T₂
  have hF : productTriangle F ∈ distTriang C :=
    productTriangle_distinguished F fun b ↦ by cases b <;> assumption
  refine isomorphic_distinguished _ hF _ (Triangle.isoMk _ _
    (biprodIsoBoolPi (X₁ := T₁.obj₁) (X₂ := T₂.obj₁) (fun b ↦ (F b).obj₁) (Iso.refl _) (Iso.refl _))
    (biprodIsoBoolPi (X₁ := T₁.obj₂) (X₂ := T₂.obj₂) (fun b ↦ (F b).obj₂) (Iso.refl _) (Iso.refl _))
    (biprodIsoBoolPi (X₁ := T₁.obj₃) (X₂ := T₂.obj₃) (fun b ↦ (F b).obj₃) (Iso.refl _) (Iso.refl _))
    ?_ ?_ ?_)
  · apply Pi.hom_ext; intro b; dsimp [productTriangle, biproductTriangle, biprodIsoBoolPi]
    simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Pi.map_π]
    cases b <;> dsimp [F] <;> simp
  · apply Pi.hom_ext; intro b; dsimp [productTriangle, biproductTriangle, biprodIsoBoolPi]
    simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Pi.map_π]
    cases b <;> dsimp [F] <;> simp
  · dsimp [productTriangle, biproductTriangle, biprodIsoBoolPi]
    rw [Category.assoc, ← cancel_mono (piComparison (shiftFunctor C (1 : ℤ)) fun b ↦ (F b).obj₁)]
    apply Pi.hom_ext; intro b
    simp only [Category.assoc, piComparison_comp_π, ← Functor.map_comp,
      limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    rw [← piComparison_comp_π]; simp only [IsIso.inv_hom_id_assoc]
    apply biprod.hom_ext' <;> cases b <;>
      simp [F, biprod.inl_desc_assoc, biprod.inr_desc_assoc, ← Functor.map_comp]

lemma IsSplitTriangle.biproduct {T₁ T₂ : Triangle C}
    (h₁ : IsSplitTriangle T₁) (h₂ : IsSplitTriangle T₂) :
    IsSplitTriangle (biproductTriangle T₁ T₂) :=
  ⟨biproductTriangle_distinguished h₁.1 h₂.1, by
    have h0 : biprod.map (0 : T₁.obj₃ ⟶ T₁.obj₁⟦(1 : ℤ)⟧)
        (0 : T₂.obj₃ ⟶ T₂.obj₁⟦(1 : ℤ)⟧) = 0 := by apply biprod.hom_ext' <;> simp
    rw [biproductTriangle_mor₃, h₁.2, h₂.2, h0, zero_comp]; rfl⟩

end SplitAndBiproduct

section BaseCobaseChange

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An octahedral base-change diagram of a distinguished triangle `A --f--> B --g--> Z --h--> A⟦1⟧`
along a morphism `ε : E ⟶ Z`. -/
structure BaseChangeDiagram {A B Z E : C} (f : A ⟶ B) (g : B ⟶ Z)
    (h : Z ⟶ A⟦(1 : ℤ)⟧) (ε : E ⟶ Z) where
  /-- Middle object of the vertical distinguished triangles. -/ M : C
  /-- Pullback vertex of the base-changed triangle. -/ G : C
  /-- Vertical morphism `M ⟶ G`. -/ α : M ⟶ G
  /-- Base-changed morphism `G ⟶ B`. -/ β : G ⟶ B
  /-- Connecting morphism `B ⟶ M⟦1⟧`. -/ γ : B ⟶ M⟦(1 : ℤ)⟧
  /-- Kernel-like morphism `M ⟶ E`. -/ δ : M ⟶ E
  /-- Connecting morphism `Z ⟶ M⟦1⟧`. -/ ζ : Z ⟶ M⟦(1 : ℤ)⟧
  /-- First morphism `A ⟶ G` of the base-changed triangle. -/ f' : A ⟶ G
  /-- Second morphism `G ⟶ E` of the base-changed triangle. -/ g' : G ⟶ E
  /-- Vertical right distinguished triangle `M ⟶ E ⟶ Z ⟶ M⟦1⟧`. -/
  vert_right : Triangle.mk δ ε ζ ∈ distTriang C
  /-- Vertical left distinguished triangle `M ⟶ G ⟶ B ⟶ M⟦1⟧`. -/
  vert_left : Triangle.mk α β γ ∈ distTriang C
  /-- Horizontal base-changed distinguished triangle `A ⟶ G ⟶ E ⟶ A⟦1⟧`. -/
  horiz_top : Triangle.mk f' g' (ε ≫ h) ∈ distTriang C
  /-- Commutativity `α ≫ g' = δ`. -/ comm_α : α ≫ g' = δ
  /-- Commutativity `f' ≫ β = f`. -/ comm_f' : f' ≫ β = f
  /-- Commutativity `β ≫ g = g' ≫ ε`. -/ comm_β : β ≫ g = g' ≫ ε
  /-- Compatibility `γ = g ≫ ζ`. -/ comm_γ : γ = g ≫ ζ
  /-- Shifted commutativity `ζ ≫ (-α⟦1⟧') = h ≫ f'⟦1⟧'`. -/
  comm_ζ : ζ ≫ (-α⟦(1 : ℤ)⟧') = h ≫ f'⟦(1 : ℤ)⟧'

attribute [reassoc] BaseChangeDiagram.comm_α BaseChangeDiagram.comm_f' BaseChangeDiagram.comm_β
  BaseChangeDiagram.comm_ζ

/-- In a triangulated category, every distinguished triangle admits an octahedral base-change
diagram along any morphism `ε : E ⟶ Z`. -/
theorem exists_baseChange [IsTriangulated C] {A B Z E : C}
    {f : A ⟶ B} {g : B ⟶ Z} {h : Z ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (ε : E ⟶ Z) :
    Nonempty (BaseChangeDiagram f g h ε) := by
  obtain ⟨M, δ, ζ, hε⟩ := distinguished_cocone_triangle₁ ε
  obtain ⟨G, f', g', hh'⟩ := distinguished_cocone_triangle₂ (ε ≫ h)
  let o := _root_.CategoryTheory.Triangulated.someOctahedron' (comm := rfl) hε
    (rot_of_distTriang _ hT) (rot_of_distTriang _ hh')
  refine ⟨⟨M, G, o.m₁, o.m₃, g ≫ ζ, δ, ζ, f', g', hε, o.mem, hh', o.comm₁, ?_, o.comm₄, rfl, ?_⟩⟩
  · apply (shiftFunctor C (1 : ℤ)).map_injective
    have hc := o.comm₃; dsimp at hc; rw [neg_comp, ← Functor.map_comp, neg_inj] at hc; exact hc
  · have hc := o.comm₂; dsimp at hc; rw [comp_neg, hc, comp_neg, neg_neg]

/-- An octahedral cobase-change diagram of a distinguished triangle
`A --f--> B --g--> Z --h--> A⟦1⟧` along a morphism `α : A ⟶ D`. -/
structure CobaseChangeDiagram {A B Z D : C} (f : A ⟶ B) (g : B ⟶ Z)
    (h : Z ⟶ A⟦(1 : ℤ)⟧) (α : A ⟶ D) where
  /-- Third vertex `Q` of the vertical distinguished triangles. -/ Q : C
  /-- Pushout vertex `F` of the cobase-changed triangle. -/ F : C
  /-- Vertical morphism `D ⟶ Q`. -/ η : D ⟶ Q
  /-- Vertical connecting morphism `Q ⟶ A⟦1⟧`. -/ θ : Q ⟶ A⟦(1 : ℤ)⟧
  /-- Cobase-changed morphism `B ⟶ F`. -/ β : B ⟶ F
  /-- Vertical morphism `F ⟶ Q`. -/ υ : F ⟶ Q
  /-- Vertical connecting morphism `Q ⟶ B⟦1⟧`. -/ ω : Q ⟶ B⟦(1 : ℤ)⟧
  /-- First morphism `D ⟶ F` of the cobase-changed triangle. -/ f' : D ⟶ F
  /-- Second morphism `F ⟶ Z` of the cobase-changed triangle. -/ g' : F ⟶ Z
  /-- Vertical left distinguished triangle `A ⟶ D ⟶ Q ⟶ A⟦1⟧`. -/
  vert_left : Triangle.mk α η θ ∈ distTriang C
  /-- Vertical right distinguished triangle `B ⟶ F ⟶ Q ⟶ B⟦1⟧`. -/
  vert_right : Triangle.mk β υ ω ∈ distTriang C
  /-- Horizontal cobase-changed distinguished triangle `D ⟶ F ⟶ Z ⟶ D⟦1⟧`. -/
  horiz_bot : Triangle.mk f' g' (h ≫ α⟦(1 : ℤ)⟧') ∈ distTriang C
  /-- Commutativity `α ≫ f' = f ≫ β`. -/ comm_α : α ≫ f' = f ≫ β
  /-- Commutativity `f' ≫ υ = η`. -/ comm_η : f' ≫ υ = η
  /-- Commutativity `β ≫ g' = g`. -/ comm_β : β ≫ g' = g
  /-- Shifted compatibility `ω = θ ≫ f⟦1⟧'`. -/ comm_ω : ω = θ ≫ f⟦(1 : ℤ)⟧'
  /-- Connecting relation `g' ≫ h = -(υ ≫ θ)`. -/ comm_g' : g' ≫ h = -(υ ≫ θ)

attribute [reassoc] CobaseChangeDiagram.comm_α CobaseChangeDiagram.comm_η CobaseChangeDiagram.comm_β
  CobaseChangeDiagram.comm_g'

/-- In a triangulated category, every distinguished triangle admits an octahedral cobase-change
diagram along any morphism `α : A ⟶ D`. -/
theorem exists_cobaseChange [IsTriangulated C] {A B Z D : C}
    {f : A ⟶ B} {g : B ⟶ Z} {h : Z ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (α : A ⟶ D) :
    Nonempty (CobaseChangeDiagram f g h α) := by
  obtain ⟨N, ζ, η, hα⟩ := distinguished_cocone_triangle₁ α
  obtain ⟨F, β, υ, hζf⟩ := distinguished_cocone_triangle (ζ ≫ f)
  let o := _root_.CategoryTheory.Triangulated.someOctahedron (comm := rfl) hα hT hζf
  refine ⟨⟨N⟦(1 : ℤ)⟧, F, η, -ζ⟦(1 : ℤ)⟧', β, υ, -(ζ ≫ f)⟦(1 : ℤ)⟧', o.m₁, o.m₃,
    rot_of_distTriang _ hα, rot_of_distTriang _ hζf, o.mem, o.comm₁, o.comm₂, o.comm₃,
    by simp, by rw [comp_neg, neg_neg, o.comm₄]⟩⟩

/-- A class of triangles is closed under triangle isomorphisms. -/
def IsTriangleIsoClosed (ξ : Set (Triangle C)) : Prop :=
  ∀ ⦃T₁ T₂ : Triangle C⦄, T₁ ∈ ξ → (T₁ ≅ T₂) → T₂ ∈ ξ

/-- A class of triangles is closed under base change along morphisms into the third vertex. -/
def IsBaseChangeClosed (ξ : Set (Triangle C)) : Prop :=
  ∀ ⦃A B Z E : C⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ Z⦄ ⦃h : Z ⟶ A⟦(1 : ℤ)⟧⦄ (ε : E ⟶ Z),
    Triangle.mk f g h ∈ ξ → ∀ d : BaseChangeDiagram f g h ε, Triangle.mk d.f' d.g' (ε ≫ h) ∈ ξ

/-- A class of triangles is closed under cobase change along morphisms out of the first vertex. -/
def IsCobaseChangeClosed (ξ : Set (Triangle C)) : Prop :=
  ∀ ⦃A B Z D : C⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ Z⦄ ⦃h : Z ⟶ A⟦(1 : ℤ)⟧⦄ (α : A ⟶ D),
    Triangle.mk f g h ∈ ξ → ∀ d : CobaseChangeDiagram f g h α,
      Triangle.mk d.f' d.g' (h ≫ α⟦(1 : ℤ)⟧') ∈ ξ

/-- A class of triangles is saturated under base change. -/
def IsBaseChangeSaturated (ξ : Set (Triangle C)) : Prop :=
  ∀ ⦃A B Z E : C⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ Z⦄ ⦃h : Z ⟶ A⟦(1 : ℤ)⟧⦄ ⦃ε : E ⟶ Z⦄,
    Triangle.mk f g h ∈ distTriang C → ∀ d : BaseChangeDiagram f g h ε,
      Triangle.mk d.δ ε d.ζ ∈ ξ → Triangle.mk d.f' d.g' (ε ≫ h) ∈ ξ → Triangle.mk f g h ∈ ξ

/-- A class of triangles is saturated under cobase change. -/
def IsCobaseChangeSaturated (ξ : Set (Triangle C)) : Prop :=
  ∀ ⦃A B Z D : C⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ Z⦄ ⦃h : Z ⟶ A⟦(1 : ℤ)⟧⦄ ⦃α : A ⟶ D⦄,
    Triangle.mk f g h ∈ distTriang C → ∀ d : CobaseChangeDiagram f g h α,
      Triangle.mk α d.η d.θ ∈ ξ → Triangle.mk d.f' d.g' (h ≫ α⟦(1 : ℤ)⟧') ∈ ξ →
        Triangle.mk f g h ∈ ξ

lemma mem_of_mor₁_eq {ξ : Set (Triangle C)} (hsub : ξ ⊆ distTriang C)
    (hiso : IsTriangleIsoClosed ξ) {A B Z₁ Z₂ : C} {f₁ f₂ : A ⟶ B} {g₁ : B ⟶ Z₁}
    {h₁ : Z₁ ⟶ A⟦(1 : ℤ)⟧} {g₂ : B ⟶ Z₂} {h₂ : Z₂ ⟶ A⟦(1 : ℤ)⟧}
    (hmem : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hdist : Triangle.mk f₂ g₂ h₂ ∈ distTriang C)
    (hmor : f₁ = f₂) : Triangle.mk f₂ g₂ h₂ ∈ ξ :=
  hiso hmem (isoTriangleOfIso₁₂ _ _ (hsub hmem) hdist (Iso.refl A) (Iso.refl B) (by simp [hmor]))

lemma mem_of_mor₂_eq {ξ : Set (Triangle C)} (hsub : ξ ⊆ distTriang C)
    (hiso : IsTriangleIsoClosed ξ) {A₁ A₂ B Z : C} {f₁ : A₁ ⟶ B} {g₁ g₂ : B ⟶ Z}
    {h₁ : Z ⟶ A₁⟦(1 : ℤ)⟧} {f₂ : A₂ ⟶ B} {h₂ : Z ⟶ A₂⟦(1 : ℤ)⟧}
    (hmem : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hdist : Triangle.mk f₂ g₂ h₂ ∈ distTriang C)
    (hmor : g₁ = g₂) : Triangle.mk f₂ g₂ h₂ ∈ ξ := by
  have h₁' := hsub hmem
  obtain ⟨a, ha₁, ha₃⟩ := complete_distinguished_triangle_morphism₁ _ _ h₁' hdist (𝟙 B) (𝟙 Z)
    (by simp [hmor])
  let φ : Triangle.mk f₁ g₁ h₁ ⟶ Triangle.mk f₂ g₂ h₂ := ⟨a, 𝟙 B, 𝟙 Z, ha₁, by simp [hmor], ha₃⟩
  have : IsIso φ.hom₂ := inferInstanceAs (IsIso (𝟙 B))
  have : IsIso φ.hom₃ := inferInstanceAs (IsIso (𝟙 Z))
  have ha : IsIso a := isIso₁_of_isIso₂₃ φ h₁' hdist inferInstance inferInstance
  exact hiso hmem (Triangle.isoMk _ _ (asIso a) (Iso.refl B) (Iso.refl Z)
    (by simpa using ha₁) (by simp [hmor]) (by simpa using ha₃))

lemma mem_of_mor₃_eq {ξ : Set (Triangle C)} (hsub : ξ ⊆ distTriang C)
    (hiso : IsTriangleIsoClosed ξ) {A B₁ B₂ Z : C} {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ Z}
    {h₁ h₂ : Z ⟶ A⟦(1 : ℤ)⟧} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ Z}
    (hmem : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hdist : Triangle.mk f₂ g₂ h₂ ∈ distTriang C)
    (hmor : h₁ = h₂) : Triangle.mk f₂ g₂ h₂ ∈ ξ :=
  hiso hmem (isoTriangleOfIso₁₃ _ _ (hsub hmem) hdist (Iso.refl A) (Iso.refl Z) (by simp [hmor]))

/-- For an isomorphism-, base-change-, and cobase-change-closed class of distinguished triangles in
a triangulated category, base-change saturation is equivalent to cobase-change saturation. -/
theorem isBaseChangeSaturated_iff_isCobaseChangeSaturated [IsTriangulated C]
    {ξ : Set (Triangle C)} (hsub : ξ ⊆ distTriang C) (hiso : IsTriangleIsoClosed ξ)
    (hbc : IsBaseChangeClosed ξ) (hcc : IsCobaseChangeClosed ξ) :
    IsBaseChangeSaturated ξ ↔ IsCobaseChangeSaturated ξ := by
  refine ⟨fun hsat A B Z D f g h α hT d hd_left hd_bot ↦ ?_,
    fun hsat A B Z E f g h ε hT d hd_right hd_top ↦ ?_⟩
  · obtain ⟨d₁⟩ := exists_baseChange hT d.g'; obtain ⟨d₂⟩ := exists_baseChange d.vert_left (-d.υ)
    exact hsat hT d₁ (mem_of_mor₂_eq hsub hiso hd_bot d₁.vert_right rfl)
      (mem_of_mor₃_eq hsub hiso (hbc (-d.υ) hd_left d₂) d₁.horiz_top
        (by rw [d.comm_g', neg_comp]))
  · obtain ⟨d₁⟩ := exists_cobaseChange hT d.f'
    obtain ⟨d₂⟩ := exists_cobaseChange d.vert_right (-d.α)
    exact hsat hT d₁ (mem_of_mor₁_eq hsub hiso hd_top d₁.vert_left rfl)
      (mem_of_mor₃_eq hsub hiso (hcc (-d.α) hd_right d₂) d₁.horiz_bot
        (by rw [Functor.map_neg, d.comm_ζ]))

end BaseCobaseChange

section ProperClassDef

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A **proper class of triangles** in the sense of Beligiannis: a class of distinguished triangles
closed under triangle isomorphisms, containing all split triangles, closed under finite biproducts,
integral shifts, base change, and cobase change, and saturated under base change. -/
structure ProperClass where
  /-- Underlying set of triangles in `C`. -/ carrier : Set (Triangle C)
  /-- Every triangle in the proper class is distinguished. -/
  distinguished' : carrier ⊆ distTriang C
  /-- Closure under triangle isomorphisms. -/ iso_closed' : IsTriangleIsoClosed carrier
  /-- Containment of all split distinguished triangles. -/ split_le' : splitTriangles C ⊆ carrier
  /-- Closure under binary biproducts of triangles. -/
  biproduct_mem' : ∀ ⦃T₁ T₂ : Triangle C⦄, T₁ ∈ carrier → T₂ ∈ carrier →
    biproductTriangle T₁ T₂ ∈ carrier
  /-- Closure under integral shifts of triangles. -/
  shift_mem' : ∀ ⦃T : Triangle C⦄ (n : ℤ), T ∈ carrier →
    (Triangle.shiftFunctor C n).obj T ∈ carrier
  /-- Closure under octahedral base change. -/ baseChange_mem' : IsBaseChangeClosed carrier
  /-- Closure under octahedral cobase change. -/ cobaseChange_mem' : IsCobaseChangeClosed carrier
  /-- Base-change saturation. -/ saturated' : IsBaseChangeSaturated carrier

namespace ProperClass

variable {C}

/-- `ProperClass C` is a `SetLike` collection of triangles in `C`. -/
instance instSetLike : SetLike (ProperClass C) (Triangle C) where
  coe ξ := ξ.carrier
  coe_injective ξ₁ ξ₂ h := by cases ξ₁; cases ξ₂; congr

/-- Two proper classes with the same triangles are equal. -/
@[ext] theorem ext {ξ₁ ξ₂ : ProperClass C} (h : ∀ T : Triangle C, T ∈ ξ₁ ↔ T ∈ ξ₂) :
    ξ₁ = ξ₂ := SetLike.ext h

lemma distinguished (ξ : ProperClass C) {T : Triangle C} (h : T ∈ ξ) : T ∈ distTriang C :=
  ξ.distinguished' h

lemma mem_of_iso (ξ : ProperClass C) {T₁ T₂ : Triangle C} (h : T₁ ∈ ξ) (e : T₁ ≅ T₂) :
    T₂ ∈ ξ := ξ.iso_closed' h e

lemma mem_iff_of_iso (ξ : ProperClass C) {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂) :
    T₁ ∈ ξ ↔ T₂ ∈ ξ := ⟨fun h ↦ ξ.mem_of_iso h e, fun h ↦ ξ.mem_of_iso h e.symm⟩

lemma mem_of_mor₁_eq (ξ : ProperClass C) {A B Z₁ Z₂ : C} {f₁ f₂ : A ⟶ B} {g₁ : B ⟶ Z₁}
    {h₁ : Z₁ ⟶ A⟦(1 : ℤ)⟧} {g₂ : B ⟶ Z₂} {h₂ : Z₂ ⟶ A⟦(1 : ℤ)⟧}
    (hmem : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hdist : Triangle.mk f₂ g₂ h₂ ∈ distTriang C)
    (hmor : f₁ = f₂) : Triangle.mk f₂ g₂ h₂ ∈ ξ :=
  PaperLib.CategoryTheory.Triangulated.mem_of_mor₁_eq ξ.distinguished' ξ.iso_closed'
    hmem hdist hmor

lemma mem_of_mor₂_eq (ξ : ProperClass C) {A₁ A₂ B Z : C} {f₁ : A₁ ⟶ B} {g₁ g₂ : B ⟶ Z}
    {h₁ : Z ⟶ A₁⟦(1 : ℤ)⟧} {f₂ : A₂ ⟶ B} {h₂ : Z ⟶ A₂⟦(1 : ℤ)⟧}
    (hmem : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hdist : Triangle.mk f₂ g₂ h₂ ∈ distTriang C)
    (hmor : g₁ = g₂) : Triangle.mk f₂ g₂ h₂ ∈ ξ :=
  PaperLib.CategoryTheory.Triangulated.mem_of_mor₂_eq ξ.distinguished' ξ.iso_closed'
    hmem hdist hmor

lemma mem_of_mor₃_eq (ξ : ProperClass C) {A B₁ B₂ Z : C} {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ Z}
    {h₁ h₂ : Z ⟶ A⟦(1 : ℤ)⟧} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ Z}
    (hmem : Triangle.mk f₁ g₁ h₁ ∈ ξ) (hdist : Triangle.mk f₂ g₂ h₂ ∈ distTriang C)
    (hmor : h₁ = h₂) : Triangle.mk f₂ g₂ h₂ ∈ ξ :=
  PaperLib.CategoryTheory.Triangulated.mem_of_mor₃_eq ξ.distinguished' ξ.iso_closed'
    hmem hdist hmor

lemma split_mem (ξ : ProperClass C) {T : Triangle C} (h : IsSplitTriangle T) : T ∈ ξ :=
  ξ.split_le' h

lemma contractible_mem (ξ : ProperClass C) (X : C) : contractibleTriangle X ∈ ξ :=
  ξ.split_mem (contractibleTriangle_mem_splitTriangles X)

lemma contractible₁_mem (ξ : ProperClass C) (X : C) :
    Triangle.mk (0 : 0 ⟶ X) (𝟙 X) 0 ∈ ξ := ξ.split_mem (contractible₁_mem_splitTriangles X)

lemma binaryBiproduct_mem (ξ : ProperClass C) (X₁ X₂ : C) :
    binaryBiproductTriangle X₁ X₂ ∈ ξ :=
  ξ.split_mem (binaryBiproductTriangle_mem_splitTriangles X₁ X₂)

lemma biproduct_mem (ξ : ProperClass C) {T₁ T₂ : Triangle C} (h₁ : T₁ ∈ ξ) (h₂ : T₂ ∈ ξ) :
    biproductTriangle T₁ T₂ ∈ ξ := ξ.biproduct_mem' h₁ h₂

lemma shift_mem (ξ : ProperClass C) {T : Triangle C} (n : ℤ) (h : T ∈ ξ) :
    (Triangle.shiftFunctor C n).obj T ∈ ξ := ξ.shift_mem' n h

lemma shift_mem_iff (ξ : ProperClass C) (T : Triangle C) (n : ℤ) :
    (Triangle.shiftFunctor C n).obj T ∈ ξ ↔ T ∈ ξ :=
  ⟨fun h ↦ ξ.mem_of_iso (ξ.shift_mem (-n) h) ((shiftEquiv (Triangle C) n).unitIso.symm.app T),
   ξ.shift_mem n⟩

lemma baseChange_mem (ξ : ProperClass C) {A B Z E : C} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} (ε : E ⟶ Z) (hmem : Triangle.mk f g h ∈ ξ)
    (d : BaseChangeDiagram f g h ε) : Triangle.mk d.f' d.g' (ε ≫ h) ∈ ξ :=
  ξ.baseChange_mem' ε hmem d

lemma cobaseChange_mem (ξ : ProperClass C) {A B Z D : C} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} (α : A ⟶ D) (hmem : Triangle.mk f g h ∈ ξ)
    (d : CobaseChangeDiagram f g h α) : Triangle.mk d.f' d.g' (h ≫ α⟦(1 : ℤ)⟧') ∈ ξ :=
  ξ.cobaseChange_mem' α hmem d

lemma saturated (ξ : ProperClass C) {A B Z E : C} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} {ε : E ⟶ Z} (hT : Triangle.mk f g h ∈ distTriang C)
    (d : BaseChangeDiagram f g h ε) (hright : Triangle.mk d.δ ε d.ζ ∈ ξ)
    (htop : Triangle.mk d.f' d.g' (ε ≫ h) ∈ ξ) : Triangle.mk f g h ∈ ξ :=
  ξ.saturated' hT d hright htop

/-- Every proper class in a triangulated category is saturated under cobase change. -/
theorem cobaseChange_saturated [IsTriangulated C] (ξ : ProperClass C) :
    IsCobaseChangeSaturated (ξ : Set (Triangle C)) :=
  (isBaseChangeSaturated_iff_isCobaseChangeSaturated ξ.distinguished' ξ.iso_closed'
    ξ.baseChange_mem' ξ.cobaseChange_mem').mp ξ.saturated'

/-- Inclusion partial order on proper classes of triangles in `C`. -/
instance : PartialOrder (ProperClass C) :=
  PartialOrder.lift (fun ξ : ProperClass C ↦ (ξ : Set (Triangle C))) SetLike.coe_injective

lemma le_def {ξ₁ ξ₂ : ProperClass C} : ξ₁ ≤ ξ₂ ↔ ∀ T : Triangle C, T ∈ ξ₁ → T ∈ ξ₂ := Iff.rfl

variable (C) in
/-- The minimum proper class of triangles on `C`, consisting of all split distinguished
triangles. -/
@[expose] def split : ProperClass C where
  carrier := splitTriangles C
  distinguished' := by intro _ h; exact h.1
  iso_closed' := by intro _ _ h e; exact h.of_iso e
  split_le' := Set.Subset.rfl
  biproduct_mem' := by intro _ _ h₁ h₂; exact h₁.biproduct h₂
  shift_mem' := by intro _ n h; exact h.shift n
  baseChange_mem' := by
    intro _ _ _ _ _ _ h₃ ε h d
    exact ⟨d.horiz_top, by have hz : h₃ = 0 := h.2; change ε ≫ h₃ = 0; rw [hz, comp_zero]⟩
  cobaseChange_mem' := by
    intro _ _ _ _ _ _ h₃ α h d
    exact ⟨d.horiz_bot, by
      have hz : h₃ = 0 := h.2; change h₃ ≫ α⟦(1 : ℤ)⟧' = 0; rw [hz, zero_comp]⟩
  saturated' := by
    intro _ _ _ _ _ _ _ ε hT d hright htop
    refine ⟨hT, ?_⟩
    have : Epi ε := (Triangle.mk d.δ ε d.ζ).epi₂ d.vert_right hright.2
    rw [← cancel_epi ε, comp_zero]; exact htop.2

variable (C) in
/-- The maximum proper class of triangles on `C`, consisting of all distinguished triangles. -/
@[expose] def all : ProperClass C where
  carrier := distTriang C
  distinguished' := Set.Subset.rfl
  iso_closed' := by intro _ _ h e; exact isomorphic_distinguished _ h _ e.symm
  split_le' := by intro _ h; exact h.1
  biproduct_mem' := by intro _ _ h₁ h₂; exact biproductTriangle_distinguished h₁ h₂
  shift_mem' := by intro _ n h; exact Triangle.shift_distinguished _ h n
  baseChange_mem' := by intro _ _ _ _ _ _ _ _ _ d; exact d.horiz_top
  cobaseChange_mem' := by intro _ _ _ _ _ _ _ _ _ d; exact d.horiz_bot
  saturated' := by intro _ _ _ _ _ _ _ _ hT _ _ _; exact hT

/-- `ProperClass.split C` is the bottom proper class. -/
instance instOrderBot : OrderBot (ProperClass C) where
  bot := split C
  bot_le ξ _ h := ξ.split_mem ((mem_splitTriangles_iff _).mp h)

/-- `ProperClass.all C` is the top proper class. -/
instance instOrderTop : OrderTop (ProperClass C) where
  top := all C
  le_top ξ _ h := ξ.distinguished h

@[simp] lemma coe_bot : ((⊥ : ProperClass C) : Set (Triangle C)) = splitTriangles C := rfl

lemma mem_bot_iff (T : Triangle C) : T ∈ (⊥ : ProperClass C) ↔ IsSplitTriangle T := Iff.rfl

lemma split_le (ξ : ProperClass C) : split C ≤ ξ := bot_le

@[simp] lemma coe_top : ((⊤ : ProperClass C) : Set (Triangle C)) = distTriang C := rfl

lemma mem_top_iff (T : Triangle C) : T ∈ (⊤ : ProperClass C) ↔ T ∈ distTriang C := Iff.rfl

lemma le_all (ξ : ProperClass C) : ξ ≤ all C := le_top

end ProperClass

end ProperClassDef

section ProdProperClass

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A functor that is additive and commutes with shifts preserves binary biproducts of triangles
up to canonical isomorphism. -/
noncomputable def Functor.mapTriangleBiproductIso {E : Type u₂} [Category.{v₂} E] [HasZeroObject E]
    [Preadditive E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (F : C ⥤ E) [F.Additive] [F.CommShift ℤ] (T₁ T₂ : Triangle C) :
    F.mapTriangle.obj (biproductTriangle T₁ T₂) ≅
      biproductTriangle (F.mapTriangle.obj T₁) (F.mapTriangle.obj T₂) := by
  let mkIso (X Y : C) : F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y :=
    { hom := F.biprodComparison X Y
      inv := F.biprodComparison' X Y
      hom_inv_id := by
        rw [Functor.biprodComparison, Functor.biprodComparison', biprod.lift_desc,
          ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      inv_hom_id := F.biprodComparison'_comp_biprodComparison X Y }
  let mkShiftIso (X Y : E) : (X ⊞ Y)⟦(1 : ℤ)⟧ ≅ X⟦(1 : ℤ)⟧ ⊞ Y⟦(1 : ℤ)⟧ :=
    { hom := (shiftFunctor E (1 : ℤ)).biprodComparison X Y
      inv := (shiftFunctor E (1 : ℤ)).biprodComparison' X Y
      hom_inv_id := by
        rw [Functor.biprodComparison, Functor.biprodComparison', biprod.lift_desc,
          ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
          _root_.CategoryTheory.Functor.map_id]
      inv_hom_id := (shiftFunctor E (1 : ℤ)).biprodComparison'_comp_biprodComparison X Y }
  refine Triangle.isoMk _ _ (mkIso T₁.obj₁ T₂.obj₁) (mkIso T₁.obj₂ T₂.obj₂)
    (mkIso T₁.obj₃ T₂.obj₃) ?_ ?_ ?_
  · dsimp [biproductTriangle, mkIso]; apply biprod.hom_ext
    · rw [Category.assoc, Functor.biprodComparison_fst, ← F.map_comp, biprod.map_fst, F.map_comp,
        Category.assoc, biprod.map_fst, Functor.biprodComparison_fst_assoc]
    · rw [Category.assoc, Functor.biprodComparison_snd, ← F.map_comp, biprod.map_snd, F.map_comp,
        Category.assoc, biprod.map_snd, Functor.biprodComparison_snd_assoc]
  · dsimp [biproductTriangle, mkIso]; apply biprod.hom_ext
    · rw [Category.assoc, Functor.biprodComparison_fst, ← F.map_comp, biprod.map_fst, F.map_comp,
        Category.assoc, biprod.map_fst, Functor.biprodComparison_fst_assoc]
    · rw [Category.assoc, Functor.biprodComparison_snd, ← F.map_comp, biprod.map_snd, F.map_comp,
        Category.assoc, biprod.map_snd, Functor.biprodComparison_snd_assoc]
  · dsimp [biproductTriangle, mkIso]
    rw [← Category.assoc]
    have hhom : ((mkIso T₁.obj₃ T₂.obj₃).inv ≫
          ((F.map (biprod.map T₁.mor₃ T₂.mor₃ ≫
              biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧')) ≫
            (F.commShiftIso (1 : ℤ)).hom.app (T₁.obj₁ ⊞ T₂.obj₁)) ≫
            (F.biprodComparison T₁.obj₁ T₂.obj₁)⟦(1 : ℤ)⟧')) ≫
          (mkShiftIso (F.obj T₁.obj₁) (F.obj T₂.obj₁)).hom =
        (biprod.map (F.map T₁.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T₁.obj₁)
            (F.map T₂.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T₂.obj₁) ≫
          biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧')) ≫
          (mkShiftIso (F.obj T₁.obj₁) (F.obj T₂.obj₁)).hom := by
      dsimp [mkIso, mkShiftIso]
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp only [Category.assoc, Functor.biprodComparison, Functor.biprodComparison',
          biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
          biprod.inr_map_assoc, biprod.lift_fst, biprod.lift_snd, ← F.commShiftIso_hom_naturality,
          ← Functor.map_comp_assoc, ← Functor.map_comp, biprod.inl_fst, biprod.inl_snd,
          biprod.inr_fst, biprod.inr_snd, Functor.map_zero, comp_zero] <;> simp
    have hcomp := congrArg (· ≫ (mkShiftIso (F.obj T₁.obj₁) (F.obj T₂.obj₁)).inv) hhom
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hcomp
    have hcomp2 := congrArg ((mkIso T₁.obj₃ T₂.obj₃).hom ≫ ·) hcomp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hcomp2
    simpa [Category.assoc] using hcomp2

/-- Canonical isomorphism identifying `(Prod.fst C D).mapTriangle.obj (Triangle.mk f g h)` with
`Triangle.mk f.1 g.1 h.1`. -/
noncomputable def mapTriangleMkIsoFst {A B Z : C × D} (f : A ⟶ B) (g : B ⟶ Z)
    (h : Z ⟶ A⟦(1 : ℤ)⟧) :
    (_root_.CategoryTheory.Prod.fst C D).mapTriangle.obj (Triangle.mk f g h) ≅
      Triangle.mk f.1 g.1 h.1 :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)

/-- Canonical isomorphism identifying `(Prod.snd C D).mapTriangle.obj (Triangle.mk f g h)` with
`Triangle.mk f.2 g.2 h.2`. -/
noncomputable def mapTriangleMkIsoSnd {A B Z : C × D} (f : A ⟶ B) (g : B ⟶ Z)
    (h : Z ⟶ A⟦(1 : ℤ)⟧) :
    (_root_.CategoryTheory.Prod.snd C D).mapTriangle.obj (Triangle.mk f g h) ≅
      Triangle.mk f.2 g.2 h.2 :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)

/-- First-coordinate projection of a base-change diagram in `C × D`. -/
abbrev BaseChangeDiagram.fst {A B Z E : C × D} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} {ε : E ⟶ Z} (d : BaseChangeDiagram f g h ε) :
    BaseChangeDiagram f.1 g.1 h.1 ε.1 :=
  ⟨d.M.1, d.G.1, d.α.1, d.β.1, d.γ.1, d.δ.1, d.ζ.1, d.f'.1, d.g'.1,
    isomorphic_distinguished _ d.vert_right.1 _ (mapTriangleMkIsoFst d.δ ε d.ζ).symm,
    isomorphic_distinguished _ d.vert_left.1 _ (mapTriangleMkIsoFst d.α d.β d.γ).symm,
    isomorphic_distinguished _ d.horiz_top.1 _ (mapTriangleMkIsoFst d.f' d.g' (ε ≫ h)).symm,
    congrArg _root_.Prod.fst d.comm_α, congrArg _root_.Prod.fst d.comm_f',
    congrArg _root_.Prod.fst d.comm_β, congrArg _root_.Prod.fst d.comm_γ,
    congrArg _root_.Prod.fst d.comm_ζ⟩

/-- Second-coordinate projection of a base-change diagram in `C × D`. -/
abbrev BaseChangeDiagram.snd {A B Z E : C × D} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} {ε : E ⟶ Z} (d : BaseChangeDiagram f g h ε) :
    BaseChangeDiagram f.2 g.2 h.2 ε.2 :=
  ⟨d.M.2, d.G.2, d.α.2, d.β.2, d.γ.2, d.δ.2, d.ζ.2, d.f'.2, d.g'.2,
    isomorphic_distinguished _ d.vert_right.2 _ (mapTriangleMkIsoSnd d.δ ε d.ζ).symm,
    isomorphic_distinguished _ d.vert_left.2 _ (mapTriangleMkIsoSnd d.α d.β d.γ).symm,
    isomorphic_distinguished _ d.horiz_top.2 _ (mapTriangleMkIsoSnd d.f' d.g' (ε ≫ h)).symm,
    congrArg _root_.Prod.snd d.comm_α, congrArg _root_.Prod.snd d.comm_f',
    congrArg _root_.Prod.snd d.comm_β, congrArg _root_.Prod.snd d.comm_γ,
    congrArg _root_.Prod.snd d.comm_ζ⟩

/-- First-coordinate projection of a cobase-change diagram in `C × D`. -/
abbrev CobaseChangeDiagram.fst {A B Z E : C × D} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} {α : A ⟶ E} (d : CobaseChangeDiagram f g h α) :
    CobaseChangeDiagram f.1 g.1 h.1 α.1 :=
  ⟨d.Q.1, d.F.1, d.η.1, d.θ.1, d.β.1, d.υ.1, d.ω.1, d.f'.1, d.g'.1,
    isomorphic_distinguished _ d.vert_left.1 _ (mapTriangleMkIsoFst α d.η d.θ).symm,
    isomorphic_distinguished _ d.vert_right.1 _ (mapTriangleMkIsoFst d.β d.υ d.ω).symm,
    isomorphic_distinguished _ d.horiz_bot.1 _ (mapTriangleMkIsoFst d.f' d.g' (h ≫ α⟦1⟧')).symm,
    congrArg _root_.Prod.fst d.comm_α, congrArg _root_.Prod.fst d.comm_η,
    congrArg _root_.Prod.fst d.comm_β, congrArg _root_.Prod.fst d.comm_ω,
    congrArg _root_.Prod.fst d.comm_g'⟩

/-- Second-coordinate projection of a cobase-change diagram in `C × D`. -/
abbrev CobaseChangeDiagram.snd {A B Z E : C × D} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} {α : A ⟶ E} (d : CobaseChangeDiagram f g h α) :
    CobaseChangeDiagram f.2 g.2 h.2 α.2 :=
  ⟨d.Q.2, d.F.2, d.η.2, d.θ.2, d.β.2, d.υ.2, d.ω.2, d.f'.2, d.g'.2,
    isomorphic_distinguished _ d.vert_left.2 _ (mapTriangleMkIsoSnd α d.η d.θ).symm,
    isomorphic_distinguished _ d.vert_right.2 _ (mapTriangleMkIsoSnd d.β d.υ d.ω).symm,
    isomorphic_distinguished _ d.horiz_bot.2 _ (mapTriangleMkIsoSnd d.f' d.g' (h ≫ α⟦1⟧')).symm,
    congrArg _root_.Prod.snd d.comm_α, congrArg _root_.Prod.snd d.comm_η,
    congrArg _root_.Prod.snd d.comm_β, congrArg _root_.Prod.snd d.comm_ω,
    congrArg _root_.Prod.snd d.comm_g'⟩

/-- The product of two proper classes `ξ₁` on `C` and `ξ₂` on `D`, consisting of triangles in
`C × D` whose projections lie in `ξ₁` and `ξ₂`. -/
def ProperClass.prod (ξ₁ : ProperClass C) (ξ₂ : ProperClass D) : ProperClass (C × D) where
  carrier := {T | (_root_.CategoryTheory.Prod.fst C D).mapTriangle.obj T ∈ ξ₁ ∧
    (_root_.CategoryTheory.Prod.snd C D).mapTriangle.obj T ∈ ξ₂}
  distinguished' _ h := ⟨ξ₁.distinguished h.1, ξ₂.distinguished h.2⟩
  iso_closed' _ _ h e :=
    ⟨ξ₁.mem_of_iso h.1 ((_root_.CategoryTheory.Prod.fst C D).mapTriangle.mapIso e),
     ξ₂.mem_of_iso h.2 ((_root_.CategoryTheory.Prod.snd C D).mapTriangle.mapIso e)⟩
  split_le' _ h :=
    ⟨ξ₁.split_mem ⟨h.1.1, by dsimp; rw [h.2, Prod.fst_zero, zero_comp]⟩,
     ξ₂.split_mem ⟨h.1.2, by dsimp; rw [h.2, Prod.snd_zero, zero_comp]⟩⟩
  biproduct_mem' _ _ h₁ h₂ :=
    ⟨ξ₁.mem_of_iso (ξ₁.biproduct_mem h₁.1 h₂.1)
        (Functor.mapTriangleBiproductIso (_root_.CategoryTheory.Prod.fst C D) _ _).symm,
     ξ₂.mem_of_iso (ξ₂.biproduct_mem h₁.2 h₂.2)
        (Functor.mapTriangleBiproductIso (_root_.CategoryTheory.Prod.snd C D) _ _).symm⟩
  shift_mem' T n h :=
    ⟨ξ₁.mem_of_iso (ξ₁.shift_mem n h.1)
        (((_root_.CategoryTheory.Prod.fst C D).mapTriangleCommShiftIso n).app T).symm,
     ξ₂.mem_of_iso (ξ₂.shift_mem n h.2)
        (((_root_.CategoryTheory.Prod.snd C D).mapTriangleCommShiftIso n).app T).symm⟩
  baseChange_mem' {_ _ _ _ f g h} ε hmem d :=
    ⟨ξ₁.mem_of_iso (ξ₁.baseChange_mem ε.1
        (ξ₁.mem_of_iso hmem.1 (mapTriangleMkIsoFst f g h)) d.fst)
        (mapTriangleMkIsoFst d.f' d.g' (ε ≫ h)).symm,
     ξ₂.mem_of_iso (ξ₂.baseChange_mem ε.2
        (ξ₂.mem_of_iso hmem.2 (mapTriangleMkIsoSnd f g h)) d.snd)
        (mapTriangleMkIsoSnd d.f' d.g' (ε ≫ h)).symm⟩
  cobaseChange_mem' {_ _ _ _ f g h} α hmem d :=
    ⟨ξ₁.mem_of_iso (ξ₁.cobaseChange_mem α.1
        (ξ₁.mem_of_iso hmem.1 (mapTriangleMkIsoFst f g h)) d.fst)
        (mapTriangleMkIsoFst d.f' d.g' (h ≫ α⟦(1 : ℤ)⟧')).symm,
     ξ₂.mem_of_iso (ξ₂.cobaseChange_mem α.2
        (ξ₂.mem_of_iso hmem.2 (mapTriangleMkIsoSnd f g h)) d.snd)
        (mapTriangleMkIsoSnd d.f' d.g' (h ≫ α⟦(1 : ℤ)⟧')).symm⟩
  saturated' {_ _ _ _ f g h ε} hT d hright htop :=
    ⟨ξ₁.mem_of_iso (ξ₁.saturated
        (isomorphic_distinguished _ hT.1 _ (mapTriangleMkIsoFst f g h).symm) d.fst
        (ξ₁.mem_of_iso hright.1 (mapTriangleMkIsoFst d.δ ε d.ζ))
        (ξ₁.mem_of_iso htop.1 (mapTriangleMkIsoFst d.f' d.g' (ε ≫ h))))
        (mapTriangleMkIsoFst f g h).symm,
     ξ₂.mem_of_iso (ξ₂.saturated
        (isomorphic_distinguished _ hT.2 _ (mapTriangleMkIsoSnd f g h).symm) d.snd
        (ξ₂.mem_of_iso hright.2 (mapTriangleMkIsoSnd d.δ ε d.ζ))
        (ξ₂.mem_of_iso htop.2 (mapTriangleMkIsoSnd d.f' d.g' (ε ≫ h))))
        (mapTriangleMkIsoSnd f g h).symm⟩

@[simp] lemma ProperClass.mem_prod_iff (ξ₁ : ProperClass C) (ξ₂ : ProperClass D)
    (T : Triangle (C × D)) : T ∈ ξ₁.prod ξ₂ ↔
      (_root_.CategoryTheory.Prod.fst C D).mapTriangle.obj T ∈ ξ₁ ∧
      (_root_.CategoryTheory.Prod.snd C D).mapTriangle.obj T ∈ ξ₂ := Iff.rfl

end ProdProperClass

section HomExactDefs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- A triangle `T` is **contravariantly `Hom`-exact at `X`** if `Hom(-, X)` sends `T` to a short
exact sequence `0 ⟶ Hom(T.obj₃, X) ⟶ Hom(T.obj₂, X) ⟶ Hom(T.obj₁, X) ⟶ 0`. -/
@[expose] def IsContravariantHomExactAt (X : C) (T : Triangle C) : Prop :=
  Function.Injective (fun φ : T.obj₃ ⟶ X ↦ T.mor₂ ≫ φ) ∧
    (∀ φ : T.obj₂ ⟶ X, T.mor₁ ≫ φ = 0 ↔ ∃ ψ : T.obj₃ ⟶ X, T.mor₂ ≫ ψ = φ) ∧
    Function.Surjective (fun φ : T.obj₂ ⟶ X ↦ T.mor₁ ≫ φ)

/-- A triangle `T` is **covariantly `Hom`-exact at `X`** if `Hom(X, -)` sends `T` to a short
exact sequence `0 ⟶ Hom(X, T.obj₁) ⟶ Hom(X, T.obj₂) ⟶ Hom(X, T.obj₃) ⟶ 0`. -/
@[expose] def IsCovariantHomExactAt (X : C) (T : Triangle C) : Prop :=
  Function.Injective (fun φ : X ⟶ T.obj₁ ↦ φ ≫ T.mor₁) ∧
    (∀ φ : X ⟶ T.obj₂, φ ≫ T.mor₂ = 0 ↔ ∃ ψ : X ⟶ T.obj₁, ψ ≫ T.mor₁ = φ) ∧
    Function.Surjective (fun φ : X ⟶ T.obj₂ ↦ φ ≫ T.mor₂)

/-- A triangle `T` is **contravariantly `𝒳`-`Hom`-exact** if it is contravariantly `Hom`-exact
at every object satisfying `𝒳`. -/
@[expose] def IsContravariantHomExact (𝒳 : ObjectProperty C) (T : Triangle C) : Prop :=
  ∀ ⦃X : C⦄, 𝒳 X → IsContravariantHomExactAt X T

/-- A triangle `T` is **covariantly `𝒳`-`Hom`-exact** if it is covariantly `Hom`-exact at every
object satisfying `𝒳`. -/
@[expose] def IsCovariantHomExact (𝒳 : ObjectProperty C) (T : Triangle C) : Prop :=
  ∀ ⦃X : C⦄, 𝒳 X → IsCovariantHomExactAt X T

lemma IsContravariantHomExact.mono {𝒳 𝒴 : ObjectProperty C} (hXY : 𝒳 ≤ 𝒴) {T : Triangle C}
    (h : IsContravariantHomExact 𝒴 T) : IsContravariantHomExact 𝒳 T := fun _ hX ↦ h (hXY _ hX)

lemma IsCovariantHomExact.mono {𝒳 𝒴 : ObjectProperty C} (hXY : 𝒳 ≤ 𝒴) {T : Triangle C}
    (h : IsCovariantHomExact 𝒴 T) : IsCovariantHomExact 𝒳 T := fun _ hX ↦ h (hXY _ hX)

lemma IsContravariantHomExactAt.of_iso {X : C} {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂)
    (h : IsContravariantHomExactAt X T₁) : IsContravariantHomExactAt X T₂ := by
  rcases h with ⟨hi, hex, hs⟩
  refine ⟨fun φ₁ φ₂ hφ ↦ (cancel_epi e.hom.hom₃).mp (hi (by
      dsimp at hφ ⊢; rw [e.hom.comm₂_assoc, hφ, e.hom.comm₂_assoc])),
    fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := (hex (e.hom.hom₂ ≫ φ)).mp (by rw [e.hom.comm₁_assoc, hφ, comp_zero])
    exact ⟨e.inv.hom₃ ≫ ψ, by
      rw [← cancel_epi e.hom.hom₂, ← e.hom.comm₂_assoc, e.hom_inv_id_triangle_hom₃_assoc, hψ]⟩
  · have h0 := (hex (e.hom.hom₂ ≫ φ)).mpr ⟨e.hom.hom₃ ≫ ψ, by rw [e.hom.comm₂_assoc, hψ]⟩
    rw [e.hom.comm₁_assoc] at h0
    exact (cancel_epi e.hom.hom₁).mp (by simpa using h0)
  · obtain ⟨φ, hφ⟩ := hs (e.hom.hom₁ ≫ u)
    exact ⟨e.inv.hom₂ ≫ φ, by
      dsimp at hφ ⊢
      rw [← cancel_epi e.hom.hom₁, ← e.hom.comm₁_assoc, e.hom_inv_id_triangle_hom₂_assoc, hφ]⟩

lemma IsCovariantHomExactAt.of_iso {X : C} {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂)
    (h : IsCovariantHomExactAt X T₁) : IsCovariantHomExactAt X T₂ := by
  rcases h with ⟨hi, hex, hs⟩
  refine ⟨fun φ₁ φ₂ hφ ↦ (cancel_mono e.inv.hom₁).mp (hi (by
      dsimp at hφ ⊢; rw [Category.assoc, ← e.inv.comm₁, ← Category.assoc, hφ,
        Category.assoc, e.inv.comm₁, ← Category.assoc])),
    fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩, fun s ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := (hex (φ ≫ e.inv.hom₂)).mp
      (by rw [Category.assoc, ← e.inv.comm₂, reassoc_of% hφ, zero_comp])
    exact ⟨ψ ≫ e.hom.hom₁, by
      rw [Category.assoc, ← e.hom.comm₁, reassoc_of% hψ, e.inv_hom_id_triangle_hom₂,
        Category.comp_id]⟩
  · have h0 := (hex (φ ≫ e.inv.hom₂)).mpr
      ⟨ψ ≫ e.inv.hom₁, by rw [Category.assoc, ← e.inv.comm₁, ← Category.assoc, hψ]⟩
    rw [Category.assoc, ← e.inv.comm₂, ← Category.assoc] at h0
    exact (cancel_mono e.inv.hom₃).mp (by simpa using h0)
  · obtain ⟨φ, hφ⟩ := hs (s ≫ e.inv.hom₃)
    exact ⟨φ ≫ e.hom.hom₂, by
      dsimp at hφ ⊢
      rw [Category.assoc, ← e.hom.comm₂, reassoc_of% hφ, e.inv_hom_id_triangle_hom₃,
        Category.comp_id]⟩

lemma IsContravariantHomExact.of_iso {𝒳 : ObjectProperty C} {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂)
    (h : IsContravariantHomExact 𝒳 T₁) : IsContravariantHomExact 𝒳 T₂ := fun _ hX ↦ (h hX).of_iso e

lemma isContravariantHomExact_iff_of_iso {𝒳 : ObjectProperty C} {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂) :
    IsContravariantHomExact 𝒳 T₁ ↔ IsContravariantHomExact 𝒳 T₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

lemma IsCovariantHomExact.of_iso {𝒳 : ObjectProperty C} {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂)
    (h : IsCovariantHomExact 𝒳 T₁) : IsCovariantHomExact 𝒳 T₂ := fun _ hX ↦ (h hX).of_iso e

lemma isCovariantHomExact_iff_of_iso {𝒳 : ObjectProperty C} {T₁ T₂ : Triangle C} (e : T₁ ≅ T₂) :
    IsCovariantHomExact 𝒳 T₁ ↔ IsCovariantHomExact 𝒳 T₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end HomExactDefs

section HomExactDist

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma isContravariantHomExactAt_iff_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (X : C) : IsContravariantHomExactAt X T ↔
      Function.Injective (fun φ : T.obj₃ ⟶ X ↦ T.mor₂ ≫ φ) ∧
      Function.Surjective (fun φ : T.obj₂ ⟶ X ↦ T.mor₁ ≫ φ) :=
  ⟨fun ⟨hi, _, hs⟩ ↦ ⟨hi, hs⟩, fun ⟨hi, hs⟩ ↦
    ⟨hi, fun φ ↦ ⟨fun hφ ↦ have ⟨ψ, hψ⟩ := T.yoneda_exact₂ hT φ hφ; ⟨ψ, hψ.symm⟩,
      fun ⟨ψ, hψ⟩ ↦ by rw [← hψ, comp_distTriang_mor_zero₁₂_assoc _ hT, zero_comp]⟩, hs⟩⟩

lemma isCovariantHomExactAt_iff_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (X : C) : IsCovariantHomExactAt X T ↔
      Function.Injective (fun φ : X ⟶ T.obj₁ ↦ φ ≫ T.mor₁) ∧
      Function.Surjective (fun φ : X ⟶ T.obj₂ ↦ φ ≫ T.mor₂) :=
  ⟨fun ⟨hi, _, hs⟩ ↦ ⟨hi, hs⟩, fun ⟨hi, hs⟩ ↦
    ⟨hi, fun φ ↦ ⟨fun hφ ↦ have ⟨ψ, hψ⟩ := T.coyoneda_exact₂ hT φ hφ; ⟨ψ, hψ.symm⟩,
      fun ⟨ψ, hψ⟩ ↦ by rw [← hψ, Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]⟩,
      hs⟩⟩

lemma isContravariantHomExactAt_iff_zero_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (X : C) : IsContravariantHomExactAt X T ↔
      (∀ ψ : T.obj₁⟦(1 : ℤ)⟧ ⟶ X, T.mor₃ ≫ ψ = 0) ∧
      (∀ ψ : T.obj₁⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧, T.mor₃ ≫ ψ = 0) := by
  rw [isContravariantHomExactAt_iff_of_distTriang hT]
  refine ⟨fun ⟨hi, hs⟩ ↦ ⟨fun ψ ↦ hi (by dsimp; rw [comp_distTriang_mor_zero₂₃_assoc _ hT,
      zero_comp, comp_zero]), fun ψ ↦ ?_⟩, fun ⟨hz₁, hz₂⟩ ↦ ⟨fun φ₁ φ₂ hφ ↦ ?_, fun u ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := (shiftFunctor C (1 : ℤ)).map_surjective ψ
    obtain ⟨φ, rfl⟩ := hs u
    rw [← hu, Functor.map_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
  · dsimp only at hφ
    obtain ⟨ψ, hψ⟩ := T.yoneda_exact₃ hT (φ₁ - φ₂) (by rw [comp_sub, hφ, sub_self])
    rw [hz₁ ψ] at hψ; exact sub_eq_zero.mp hψ
  · obtain ⟨φ, hφ₁, -⟩ := complete_distinguished_triangle_morphism₂ T (contractibleTriangle X)
      hT (contractible_distinguished X) u (0 : T.obj₃ ⟶ (0 : C))
      (by change T.mor₃ ≫ u⟦(1 : ℤ)⟧' = (0 : T.obj₃ ⟶ (0 : C)) ≫ 0
          rw [comp_zero]; exact hz₂ (u⟦(1 : ℤ)⟧'))
    exact ⟨φ, hφ₁.trans (Category.comp_id _)⟩

lemma isCovariantHomExactAt_iff_zero_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (X : C) : IsCovariantHomExactAt X T ↔
      (∀ ψ : X ⟶ T.obj₃, ψ ≫ T.mor₃ = 0) ∧
      (∀ ψ : X⟦(1 : ℤ)⟧ ⟶ T.obj₃, ψ ≫ T.mor₃ = 0) := by
  rw [isCovariantHomExactAt_iff_of_distTriang hT]
  refine ⟨fun ⟨hi, hs⟩ ↦ ⟨fun ψ ↦ ?_, fun ψ ↦ ?_⟩, fun ⟨hz₁, hz₂⟩ ↦ ⟨fun φ₁ φ₂ hφ ↦ ?_, fun s ↦ ?_⟩⟩
  · obtain ⟨φ, rfl⟩ := hs ψ; rw [Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero]
  · let φ : X ⟶ T.obj₁ := (shiftFunctor C (1 : ℤ)).preimage (ψ ≫ T.mor₃)
    have hφ : φ ≫ T.mor₁ = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, Functor.map_zero, Functor.map_preimage,
        Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, comp_zero])
    have hzero : φ = 0 := hi (by dsimp; rw [hφ, zero_comp])
    rw [← (shiftFunctor C (1 : ℤ)).map_preimage (ψ ≫ T.mor₃)]
    change φ⟦(1 : ℤ)⟧' = 0; rw [hzero, Functor.map_zero]
  · dsimp only at hφ
    have hshift : (φ₁ - φ₂)⟦(1 : ℤ)⟧' ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
      rw [← Functor.map_comp, sub_comp, hφ, sub_self, Functor.map_zero]
    obtain ⟨ψ, hψ⟩ := T.coyoneda_exact₁ hT ((φ₁ - φ₂)⟦(1 : ℤ)⟧') hshift
    rw [hz₂ ψ] at hψ
    exact sub_eq_zero.mp ((shiftFunctor C (1 : ℤ)).map_injective (by simpa using hψ))
  · obtain ⟨φ, hφ⟩ := T.coyoneda_exact₃ hT s (hz₁ s); exact ⟨φ, hφ.symm⟩

lemma isContravariantHomExact_iff_zero {𝒳 : ObjectProperty C} [𝒳.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) : IsContravariantHomExact 𝒳 T ↔
      ∀ ⦃X : C⦄, 𝒳 X → ∀ ψ : T.obj₁⟦(1 : ℤ)⟧ ⟶ X, T.mor₃ ≫ ψ = 0 :=
  ⟨fun h X hX ψ ↦ ((isContravariantHomExactAt_iff_zero_of_distTriang hT X).mp (h hX)).1 ψ,
   fun h X hX ↦ (isContravariantHomExactAt_iff_zero_of_distTriang hT X).mpr
      ⟨h hX, fun ψ ↦ h (𝒳.le_shift (1 : ℤ) X hX) ψ⟩⟩

lemma isCovariantHomExact_iff_zero {𝒳 : ObjectProperty C} [𝒳.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) :
    IsCovariantHomExact 𝒳 T ↔ ∀ ⦃X : C⦄, 𝒳 X → ∀ ψ : X ⟶ T.obj₃, ψ ≫ T.mor₃ = 0 :=
  ⟨fun h X hX ψ ↦ ((isCovariantHomExactAt_iff_zero_of_distTriang hT X).mp (h hX)).1 ψ,
   fun h X hX ↦ (isCovariantHomExactAt_iff_zero_of_distTriang hT X).mpr
      ⟨h hX, fun ψ ↦ h (𝒳.le_shift (1 : ℤ) X hX) ψ⟩⟩

lemma IsSplitTriangle.isContravariantHomExact {T : Triangle C} (h : IsSplitTriangle T)
    (𝒳 : ObjectProperty C) : IsContravariantHomExact 𝒳 T := fun X _ ↦
  (isContravariantHomExactAt_iff_zero_of_distTriang h.1 X).mpr
    ⟨fun _ ↦ by rw [h.2, zero_comp], fun _ ↦ by rw [h.2, zero_comp]⟩

lemma IsSplitTriangle.isCovariantHomExact {T : Triangle C} (h : IsSplitTriangle T)
    (𝒳 : ObjectProperty C) : IsCovariantHomExact 𝒳 T := fun X _ ↦
  (isCovariantHomExactAt_iff_zero_of_distTriang h.1 X).mpr
    ⟨fun _ ↦ by rw [h.2, comp_zero], fun _ ↦ by rw [h.2, comp_zero]⟩

end HomExactDist

section RelativeProjInj

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ProperClass

omit [HasZeroObject C] [Pretriangulated C] in
private lemma comp_shift_mor₃_of_forall {T : Triangle C} {n : ℤ} {P : C}
    (h : ∀ ψ : P ⟶ ((Triangle.shiftFunctor C (-n)).obj T).obj₃,
      ψ ≫ ((Triangle.shiftFunctor C (-n)).obj T).mor₃ = 0)
    (ψ : P⟦n⟧ ⟶ T.obj₃) : ψ ≫ T.mor₃ = 0 := by
  have h₀ := h ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).inv.app P ≫ ψ⟦(-n)⟧')
  dsimp [Triangle.shiftFunctor] at h₀
  change _ = (0 : P ⟶ T.obj₁⟦(-n)⟧⟦(1 : ℤ)⟧) at h₀
  rw [Linear.comp_units_smul, Category.assoc] at h₀
  have h₁ := congrArg ((-n).negOnePow⁻¹ • ·) h₀
  rw [inv_smul_smul, Units.smul_def, zsmul_zero, IsIso.comp_left_eq_zero,
    ← Category.assoc, IsIso.comp_right_eq_zero, ← Functor.map_comp, Functor.map_eq_zero_iff] at h₁
  exact h₁

omit [HasZeroObject C] [Pretriangulated C] in
private lemma mor₃_comp_shift_of_forall {T : Triangle C} {n : ℤ} {I : C}
    (h : ∀ ψ : ((Triangle.shiftFunctor C (-n)).obj T).obj₁⟦(1 : ℤ)⟧ ⟶ I,
      ((Triangle.shiftFunctor C (-n)).obj T).mor₃ ≫ ψ = 0)
    (ψ : T.obj₁⟦(1 : ℤ)⟧ ⟶ I⟦n⟧) : T.mor₃ ≫ ψ = 0 := by
  have h₀ := h ((shiftFunctorComm C (1 : ℤ) (-n)).inv.app T.obj₁ ≫
    ψ⟦(-n)⟧' ≫ (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app I)
  dsimp [Triangle.shiftFunctor] at h₀
  change _ = (0 : T.obj₃⟦(-n)⟧ ⟶ I) at h₀
  rw [Linear.units_smul_comp, Category.assoc, Iso.hom_inv_id_app_assoc,
    ← Category.assoc, ← Functor.map_comp] at h₀
  have h₁ := congrArg ((-n).negOnePow⁻¹ • ·) h₀
  rw [inv_smul_smul, Units.smul_def, zsmul_zero, IsIso.comp_right_eq_zero,
    Functor.map_eq_zero_iff] at h₁
  exact h₁

/-- The property of **$\xi$-projective objects**: objects `P` such that `Hom(P, -)` sends every
triangle in `ξ` to a short exact sequence. -/
@[expose] def projective (ξ : ProperClass C) : ObjectProperty C :=
  fun P ↦ ∀ ⦃T : Triangle C⦄, T ∈ ξ → IsCovariantHomExactAt P T

/-- The property of **$\xi$-injective objects**: objects `I` such that `Hom(-, I)` sends every
triangle in `ξ` to a short exact sequence. -/
@[expose] def injective (ξ : ProperClass C) : ObjectProperty C :=
  fun I ↦ ∀ ⦃T : Triangle C⦄, T ∈ ξ → IsContravariantHomExactAt I T

/-- Characterization of `ξ.projective` by vanishing of `ψ ≫ T.mor₃` for all `T ∈ ξ`. -/
theorem projective_iff_mor₃_comp_zero (ξ : ProperClass C) (P : C) :
    ξ.projective P ↔ ∀ ⦃T : Triangle C⦄, T ∈ ξ → ∀ ψ : P ⟶ T.obj₃, ψ ≫ T.mor₃ = 0 :=
  ⟨fun hP _ hT ψ ↦
    ((isCovariantHomExactAt_iff_zero_of_distTriang (ξ.distinguished hT) P).mp (hP hT)).1 ψ,
   fun h _ hT ↦ (isCovariantHomExactAt_iff_zero_of_distTriang (ξ.distinguished hT) P).mpr
    ⟨h hT, fun ψ ↦ comp_shift_mor₃_of_forall (n := (1 : ℤ)) (h (ξ.shift_mem (-1 : ℤ) hT)) ψ⟩⟩

/-- Characterization of `ξ.injective` by vanishing of `T.mor₃ ≫ ψ` for all `T ∈ ξ`. -/
theorem injective_iff_comp_mor₃_zero (ξ : ProperClass C) (I : C) :
    ξ.injective I ↔ ∀ ⦃T : Triangle C⦄, T ∈ ξ → ∀ ψ : T.obj₁⟦(1 : ℤ)⟧ ⟶ I, T.mor₃ ≫ ψ = 0 :=
  ⟨fun hI _ hT ψ ↦
    ((isContravariantHomExactAt_iff_zero_of_distTriang (ξ.distinguished hT) I).mp (hI hT)).1 ψ,
   fun h _ hT ↦ (isContravariantHomExactAt_iff_zero_of_distTriang (ξ.distinguished hT) I).mpr
    ⟨h hT, fun ψ ↦ mor₃_comp_shift_of_forall (n := (1 : ℤ)) (h (ξ.shift_mem (-1 : ℤ) hT)) ψ⟩⟩

/-- `ξ.projective` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsProjective (ξ : ProperClass C) :
    ξ.projective.IsClosedUnderIsomorphisms where
  of_iso e hX := (ξ.projective_iff_mor₃_comp_zero _).mpr fun _ hT ψ ↦ by
    have hz := ((ξ.projective_iff_mor₃_comp_zero _).mp hX) hT (e.hom ≫ ψ)
    rw [← cancel_epi e.hom, comp_zero, ← Category.assoc, hz]

/-- `ξ.injective` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsInjective (ξ : ProperClass C) :
    ξ.injective.IsClosedUnderIsomorphisms where
  of_iso e hX := (ξ.injective_iff_comp_mor₃_zero _).mpr fun _ hT ψ ↦ by
    have hz := ((ξ.injective_iff_comp_mor₃_zero _).mp hX) hT (ψ ≫ e.inv)
    rw [← cancel_mono e.inv, zero_comp, Category.assoc, hz]

/-- `ξ.projective` is stable under integral shifts. -/
instance instIsStableUnderShiftProjective (ξ : ProperClass C) :
    ξ.projective.IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift P hP := (ξ.projective_iff_mor₃_comp_zero _).mpr fun _ hT ψ ↦
        comp_shift_mor₃_of_forall ((ξ.projective_iff_mor₃_comp_zero P).mp hP (ξ.shift_mem (-n) hT))
          ψ }

/-- `ξ.injective` is stable under integral shifts. -/
instance instIsStableUnderShiftInjective (ξ : ProperClass C) :
    ξ.injective.IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift I hI := (ξ.injective_iff_comp_mor₃_zero _).mpr fun _ hT ψ ↦
        mor₃_comp_shift_of_forall ((ξ.injective_iff_comp_mor₃_zero I).mp hI (ξ.shift_mem (-n) hT))
          ψ }

/-- `ξ.projective` is closed under retracts (direct summands). -/
instance instIsStableUnderRetractsProjective (ξ : ProperClass C) :
    ξ.projective.IsStableUnderRetracts where
  of_retract r hY := (ξ.projective_iff_mor₃_comp_zero _).mpr fun T hT ψ ↦ by
    have hz := ((ξ.projective_iff_mor₃_comp_zero _).mp hY) hT (r.r ≫ ψ)
    have h₁ : (r.i ≫ r.r) ≫ ψ ≫ T.mor₃ = 0 := by
      calc (r.i ≫ r.r) ≫ ψ ≫ T.mor₃ = r.i ≫ ((r.r ≫ ψ) ≫ T.mor₃) := by simp [Category.assoc]
        _ = 0 := by rw [hz, comp_zero]
    rwa [r.retract, Category.id_comp] at h₁

/-- `ξ.injective` is closed under retracts (direct summands). -/
instance instIsStableUnderRetractsInjective (ξ : ProperClass C) :
    ξ.injective.IsStableUnderRetracts where
  of_retract r hY := (ξ.injective_iff_comp_mor₃_zero _).mpr fun T hT ψ ↦ by
    have hz := ((ξ.injective_iff_comp_mor₃_zero _).mp hY) hT (ψ ≫ r.i)
    have h₁ : (T.mor₃ ≫ ψ ≫ r.i) ≫ r.r = 0 := by rw [hz, zero_comp]
    rwa [Category.assoc, Category.assoc, r.retract, Category.comp_id] at h₁

lemma projective_of_isZero (ξ : ProperClass C) {Z : C} (hZ : IsZero Z) : ξ.projective Z :=
  (ξ.projective_iff_mor₃_comp_zero Z).mpr fun _ _ _ ↦ hZ.eq_of_src _ _

lemma injective_of_isZero (ξ : ProperClass C) {Z : C} (hZ : IsZero Z) : ξ.injective Z :=
  (ξ.injective_iff_comp_mor₃_zero Z).mpr fun _ _ _ ↦ hZ.eq_of_tgt _ _

lemma zero_mem_projective (ξ : ProperClass C) : ξ.projective (0 : C) :=
  ξ.projective_of_isZero (isZero_zero C)

lemma zero_mem_injective (ξ : ProperClass C) : ξ.injective (0 : C) :=
  ξ.injective_of_isZero (isZero_zero C)

/-- `ξ.projective` contains the zero object of `C`. -/
instance instContainsZeroProjective (ξ : ProperClass C) : ξ.projective.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, ξ.zero_mem_projective⟩

/-- `ξ.injective` contains the zero object of `C`. -/
instance instContainsZeroInjective (ξ : ProperClass C) : ξ.injective.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, ξ.zero_mem_injective⟩

lemma biprod_mem_projective (ξ : ProperClass C) {P₁ P₂ : C}
    (h₁ : ξ.projective P₁) (h₂ : ξ.projective P₂) : ξ.projective (P₁ ⊞ P₂) :=
  (ξ.projective_iff_mor₃_comp_zero _).mpr fun _ hT _ ↦ by
    apply biprod.hom_ext'
    · rw [comp_zero, ← Category.assoc]; exact ((ξ.projective_iff_mor₃_comp_zero P₁).mp h₁) hT _
    · rw [comp_zero, ← Category.assoc]; exact ((ξ.projective_iff_mor₃_comp_zero P₂).mp h₂) hT _

lemma biprod_mem_injective (ξ : ProperClass C) {I₁ I₂ : C}
    (h₁ : ξ.injective I₁) (h₂ : ξ.injective I₂) : ξ.injective (I₁ ⊞ I₂) :=
  (ξ.injective_iff_comp_mor₃_zero _).mpr fun _ hT _ ↦ by
    apply biprod.hom_ext
    · rw [zero_comp, Category.assoc]; exact ((ξ.injective_iff_comp_mor₃_zero I₁).mp h₁) hT _
    · rw [zero_comp, Category.assoc]; exact ((ξ.injective_iff_comp_mor₃_zero I₂).mp h₂) hT _

lemma projective_of_retract (ξ : ProperClass C) {P Q : C} (r : Retract P Q)
    (hQ : ξ.projective Q) : ξ.projective P := ξ.projective.prop_of_retract r hQ

lemma injective_of_retract (ξ : ProperClass C) {I J : C} (r : Retract I J)
    (hJ : ξ.injective J) : ξ.injective I := ξ.injective.prop_of_retract r hJ

lemma biprod_projective_iff (ξ : ProperClass C) (P₁ P₂ : C) :
    ξ.projective (P₁ ⊞ P₂) ↔ ξ.projective P₁ ∧ ξ.projective P₂ :=
  ⟨fun h ↦ ⟨ξ.projective_of_retract (BinaryBiproduct.bicone P₁ P₂).retract_left h,
    ξ.projective_of_retract (BinaryBiproduct.bicone P₁ P₂).retract_right h⟩,
   fun ⟨h₁, h₂⟩ ↦ ξ.biprod_mem_projective h₁ h₂⟩

lemma biprod_injective_iff (ξ : ProperClass C) (I₁ I₂ : C) :
    ξ.injective (I₁ ⊞ I₂) ↔ ξ.injective I₁ ∧ ξ.injective I₂ :=
  ⟨fun h ↦ ⟨ξ.injective_of_retract (BinaryBiproduct.bicone I₁ I₂).retract_left h,
    ξ.injective_of_retract (BinaryBiproduct.bicone I₁ I₂).retract_right h⟩,
   fun ⟨h₁, h₂⟩ ↦ ξ.biprod_mem_injective h₁ h₂⟩

/-- A proper class `ξ` has **enough `ξ`-projectives** if every object `X` admits a triangle
`K ⟶ P ⟶ X ⟶ K⟦1⟧` in `ξ` with `P` `ξ`-projective. -/
class HasEnoughProjectives (ξ : ProperClass C) : Prop where
  /-- Every object admits a `ξ`-projective presentation triangle in `ξ`. -/
  exists_triangle : ∀ X : C, ∃ (P K : C) (p : P ⟶ X) (f : K ⟶ P) (h : X ⟶ K⟦(1 : ℤ)⟧),
    Triangle.mk f p h ∈ ξ ∧ ξ.projective P

/-- A proper class `ξ` has **enough `ξ`-injectives** if every object `X` admits a triangle
`X ⟶ I ⟶ Q ⟶ X⟦1⟧` in `ξ` with `I` `ξ`-injective. -/
class HasEnoughInjectives (ξ : ProperClass C) : Prop where
  /-- Every object admits a `ξ`-injective copresentation triangle in `ξ`. -/
  exists_triangle : ∀ X : C, ∃ (I Q : C) (i : X ⟶ I) (g : I ⟶ Q) (h : Q ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk i g h ∈ ξ ∧ ξ.injective I

/-- For the split proper class, every object is `split`-projective. -/
lemma projective_split : (split C).projective = ⊤ := by
  ext P; exact iff_true_intro <| ((split C).projective_iff_mor₃_comp_zero P).mpr fun _ hT _ ↦ by
    rw [hT.2, comp_zero]

/-- For the split proper class, every object is `split`-injective. -/
lemma injective_split : (split C).injective = ⊤ := by
  ext I; exact iff_true_intro <| ((split C).injective_iff_comp_mor₃_zero I).mpr fun _ hT _ ↦ by
    rw [hT.2, zero_comp]

/-- `ProperClass.split C` always has enough `split`-projectives. -/
instance instHasEnoughProjectivesSplit : (split C).HasEnoughProjectives where
  exists_triangle X := ⟨X, 0, 𝟙 X, 0, 0, contractible₁_mem_splitTriangles X, by
    rw [projective_split]; trivial⟩

/-- `ProperClass.split C` always has enough `split`-injectives. -/
instance instHasEnoughInjectivesSplit : (split C).HasEnoughInjectives where
  exists_triangle X := ⟨X, 0, 𝟙 X, 0, 0, contractibleTriangle_mem_splitTriangles X, by
    rw [injective_split]; trivial⟩

/-- For the maximal proper class `all C`, the `all`-projective objects are precisely zero
objects. -/
lemma projective_all : (all C).projective = IsZero := by
  ext P; refine ⟨fun hP ↦ ?_, fun hP ↦ (all C).projective_of_isZero hP⟩
  have hz : 𝟙 (P⟦(1 : ℤ)⟧) ≫ 𝟙 (P⟦(1 : ℤ)⟧) = 0 :=
    ((all C).projective_iff_mor₃_comp_zero _).mp ((all C).projective.le_shift (1 : ℤ) P hP)
      (contractible_distinguished₂ P) (𝟙 _)
  rw [Category.id_comp, ← IsZero.iff_id_eq_zero] at hz
  exact ((shiftFunctor C (-1 : ℤ)).map_isZero hz).of_iso (shiftShiftNeg P 1).symm

/-- For the maximal proper class `all C`, the `all`-injective objects are precisely zero
objects. -/
lemma injective_all : (all C).injective = IsZero := by
  ext I; refine ⟨fun hI ↦ ?_, fun hI ↦ (all C).injective_of_isZero hI⟩
  have hz : 𝟙 (I⟦(1 : ℤ)⟧) ≫ 𝟙 (I⟦(1 : ℤ)⟧) = 0 :=
    ((all C).injective_iff_comp_mor₃_zero _).mp ((all C).injective.le_shift (1 : ℤ) I hI)
      (contractible_distinguished₂ I) (𝟙 _)
  rw [Category.id_comp, ← IsZero.iff_id_eq_zero] at hz
  exact ((shiftFunctor C (-1 : ℤ)).map_isZero hz).of_iso (shiftShiftNeg I 1).symm

/-- `ProperClass.all C` always has enough `all`-projectives. -/
instance instHasEnoughProjectivesAll : (all C).HasEnoughProjectives where
  exists_triangle X := by
    refine ⟨0, X⟦(-1 : ℤ)⟧, 0, 0,
      (shiftFunctorCompIsoId C (-1) 1 (neg_add_cancel 1)).inv.app X, ?_,
      (all C).zero_mem_projective⟩
    exact isomorphic_distinguished _ (contractible_distinguished₂ (X⟦(-1 : ℤ)⟧)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
        ((shiftFunctorCompIsoId C (-1) 1 (neg_add_cancel 1)).app X).symm
        (by simp) (by simp) (by simp))

/-- `ProperClass.all C` always has enough `all`-injectives. -/
instance instHasEnoughInjectivesAll : (all C).HasEnoughInjectives where
  exists_triangle X := ⟨0, X⟦(1 : ℤ)⟧, 0, 0, 𝟙 (X⟦(1 : ℤ)⟧),
    contractible_distinguished₂ X, (all C).zero_mem_injective⟩

/-- Beligiannis's **projective recognition theorem** ([Be00, Lemma 4.2]): when `C` is
triangulated and `ξ` has enough `ξ`-projectives, a distinguished triangle belongs to `ξ` if and
only if it is covariantly `ξ.projective`-`Hom`-exact. -/
theorem mem_iff_isCovariantHomExact_projective [IsTriangulated C] (ξ : ProperClass C)
    [ξ.HasEnoughProjectives] {T : Triangle C} (hT : T ∈ distTriang C) :
    T ∈ ξ ↔ IsCovariantHomExact ξ.projective T := by
  refine ⟨fun h _ hP ↦ hP h, fun hex ↦ ?_⟩
  obtain ⟨P, K, p, f, h_p, hPK, hP⟩ := HasEnoughProjectives.exists_triangle (ξ := ξ) T.obj₃
  have hT_mk : Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C := hT
  obtain ⟨d⟩ := exists_baseChange hT_mk p
  have hd_right : Triangle.mk d.δ p d.ζ ∈ ξ := ξ.mem_of_mor₂_eq hPK d.vert_right rfl
  have hp_zero : p ≫ T.mor₃ = 0 := ((isCovariantHomExact_iff_zero hT).mp hex) hP p
  exact ξ.saturated hT_mk d hd_right (ξ.split_mem ⟨d.horiz_top, hp_zero⟩)

/-- Beligiannis's **injective recognition theorem** (dual to [Be00, Lemma 4.2]): when `C` is
triangulated and `ξ` has enough `ξ`-injectives, a distinguished triangle belongs to `ξ` if and
only if it is contravariantly `ξ.injective`-`Hom`-exact. -/
theorem mem_iff_isContravariantHomExact_injective [IsTriangulated C] (ξ : ProperClass C)
    [ξ.HasEnoughInjectives] {T : Triangle C} (hT : T ∈ distTriang C) :
    T ∈ ξ ↔ IsContravariantHomExact ξ.injective T := by
  refine ⟨fun h _ hI ↦ hI h, fun hex ↦ ?_⟩
  obtain ⟨I, Q, i, g, h_i, hIQ, hI⟩ := HasEnoughInjectives.exists_triangle (ξ := ξ) T.obj₁
  have hT_mk : Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C := hT
  obtain ⟨d⟩ := exists_cobaseChange hT_mk i
  have hd_left : Triangle.mk i d.η d.θ ∈ ξ := ξ.mem_of_mor₁_eq hIQ d.vert_left rfl
  have hi_zero : T.mor₃ ≫ i⟦(1 : ℤ)⟧' = 0 :=
    ((isContravariantHomExact_iff_zero hT).mp hex) (ξ.injective.le_shift (1 : ℤ) I hI) (i⟦(1 : ℤ)⟧')
  exact ξ.cobaseChange_saturated hT_mk d hd_left (ξ.split_mem ⟨d.horiz_bot, hi_zero⟩)

end ProperClass

end RelativeProjInj

section ProdProjInj

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private noncomputable def padLeftTriangle (T : Triangle C) : Triangle (C × D) :=
  @Triangle.mk (C × D) _ _ (T.obj₁, (0 : D)) (T.obj₂, (0 : D)) (T.obj₃, (0 : D))
    (T.mor₁, 𝟙 (0 : D)) (T.mor₂, (0 : (0 : D) ⟶ 0))
    (T.mor₃, (0 : (0 : D) ⟶ ((0 : D)⟦(1 : ℤ)⟧)))

private noncomputable def padRightTriangle (T : Triangle D) : Triangle (C × D) :=
  @Triangle.mk (C × D) _ _ ((0 : C), T.obj₁) ((0 : C), T.obj₂) ((0 : C), T.obj₃)
    (𝟙 (0 : C), T.mor₁) ((0 : (0 : C) ⟶ 0), T.mor₂)
    ((0 : (0 : C) ⟶ ((0 : C)⟦(1 : ℤ)⟧)), T.mor₃)

private lemma padLeftTriangle_mem (ξ₁ : ProperClass C) (ξ₂ : ProperClass D) {T : Triangle C}
    (hT : T ∈ ξ₁) : padLeftTriangle (D := D) T ∈ ξ₁.prod ξ₂ := by
  rw [ProperClass.mem_prod_iff]
  refine ⟨ξ₁.mem_of_iso hT ?_, ξ₂.mem_of_iso (ξ₂.contractible_mem (0 : D)) ?_⟩
  · exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [padLeftTriangle]) (by simp [padLeftTriangle]) (by simp [padLeftTriangle])
  · exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((isZero_zero D).eq_of_src _ _) ((isZero_zero D).eq_of_src _ _)
      ((isZero_zero D).eq_of_src _ _)

private lemma padRightTriangle_mem (ξ₁ : ProperClass C) (ξ₂ : ProperClass D) {T : Triangle D}
    (hT : T ∈ ξ₂) : padRightTriangle (C := C) T ∈ ξ₁.prod ξ₂ := by
  rw [ProperClass.mem_prod_iff]
  refine ⟨ξ₁.mem_of_iso (ξ₁.contractible_mem (0 : C)) ?_, ξ₂.mem_of_iso hT ?_⟩
  · exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
      ((isZero_zero C).eq_of_src _ _)
  · exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [padRightTriangle]) (by simp [padRightTriangle]) (by simp [padRightTriangle])

lemma ProperClass.projective_prod_iff (ξ₁ : ProperClass C) (ξ₂ : ProperClass D) (P : C × D) :
    (ξ₁.prod ξ₂).projective P ↔ ξ₁.projective P.1 ∧ ξ₂.projective P.2 := by
  rw [ProperClass.projective_iff_mor₃_comp_zero, ProperClass.projective_iff_mor₃_comp_zero,
    ProperClass.projective_iff_mor₃_comp_zero]
  refine ⟨fun h ↦ ⟨fun T₁ hT₁ ψ₁ ↦ ?_, fun T₂ hT₂ ψ₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ T hT ψ ↦ ?_⟩
  · exact congrArg _root_.Prod.fst (h (padLeftTriangle_mem ξ₁ ξ₂ hT₁) (ψ₁, (0 : P.2 ⟶ (0 : D))))
  · exact congrArg _root_.Prod.snd (h (padRightTriangle_mem ξ₁ ξ₂ hT₂) ((0 : P.1 ⟶ (0 : C)), ψ₂))
  · rw [ProperClass.mem_prod_iff] at hT
    exact Prod.hom_ext (by simpa using h₁ hT.1 ψ.1) (by simpa using h₂ hT.2 ψ.2)

lemma ProperClass.injective_prod_iff (ξ₁ : ProperClass C) (ξ₂ : ProperClass D) (I : C × D) :
    (ξ₁.prod ξ₂).injective I ↔ ξ₁.injective I.1 ∧ ξ₂.injective I.2 := by
  rw [ProperClass.injective_iff_comp_mor₃_zero, ProperClass.injective_iff_comp_mor₃_zero,
    ProperClass.injective_iff_comp_mor₃_zero]
  refine ⟨fun h ↦ ⟨fun T₁ hT₁ ψ₁ ↦ ?_, fun T₂ hT₂ ψ₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ T hT ψ ↦ ?_⟩
  · exact congrArg _root_.Prod.fst
      (h (padLeftTriangle_mem ξ₁ ξ₂ hT₁) (ψ₁, (0 : (0 : D)⟦(1 : ℤ)⟧ ⟶ I.2)))
  · exact congrArg _root_.Prod.snd
      (h (padRightTriangle_mem ξ₁ ξ₂ hT₂) ((0 : (0 : C)⟦(1 : ℤ)⟧ ⟶ I.1), ψ₂))
  · rw [ProperClass.mem_prod_iff] at hT
    exact Prod.hom_ext (by simpa using h₁ hT.1 ψ.1) (by simpa using h₂ hT.2 ψ.2)

/-- A product proper class `ξ₁.prod ξ₂` has enough projectives whenever `ξ₁` and `ξ₂` do. -/
instance ProperClass.instHasEnoughProjectivesProd (ξ₁ : ProperClass C) (ξ₂ : ProperClass D)
    [ξ₁.HasEnoughProjectives] [ξ₂.HasEnoughProjectives] :
    (ξ₁.prod ξ₂).HasEnoughProjectives where
  exists_triangle X := by
    obtain ⟨P₁, K₁, p₁, f₁, h₁, hT₁, hP₁⟩ := HasEnoughProjectives.exists_triangle (ξ := ξ₁) X.1
    obtain ⟨P₂, K₂, p₂, f₂, h₂, hT₂, hP₂⟩ := HasEnoughProjectives.exists_triangle (ξ := ξ₂) X.2
    refine ⟨(P₁, P₂), (K₁, K₂), (p₁, p₂), (f₁, f₂), (h₁, h₂), ?_,
      (ProperClass.projective_prod_iff ξ₁ ξ₂ (P₁, P₂)).mpr ⟨hP₁, hP₂⟩⟩
    rw [ProperClass.mem_prod_iff]
    exact ⟨ξ₁.mem_of_iso hT₁ (mapTriangleMkIsoFst (A := (K₁, K₂)) (B := (P₁, P₂))
        (Z := X) (f₁, f₂) (p₁, p₂) (h₁, h₂)).symm,
      ξ₂.mem_of_iso hT₂ (mapTriangleMkIsoSnd (A := (K₁, K₂)) (B := (P₁, P₂))
        (Z := X) (f₁, f₂) (p₁, p₂) (h₁, h₂)).symm⟩

/-- A product proper class `ξ₁.prod ξ₂` has enough injectives whenever `ξ₁` and `ξ₂` do. -/
instance ProperClass.instHasEnoughInjectivesProd (ξ₁ : ProperClass C) (ξ₂ : ProperClass D)
    [ξ₁.HasEnoughInjectives] [ξ₂.HasEnoughInjectives] :
    (ξ₁.prod ξ₂).HasEnoughInjectives where
  exists_triangle X := by
    obtain ⟨I₁, Q₁, i₁, g₁, h₁, hT₁, hI₁⟩ := HasEnoughInjectives.exists_triangle (ξ := ξ₁) X.1
    obtain ⟨I₂, Q₂, i₂, g₂, h₂, hT₂, hI₂⟩ := HasEnoughInjectives.exists_triangle (ξ := ξ₂) X.2
    refine ⟨(I₁, I₂), (Q₁, Q₂), (i₁, i₂), (g₁, g₂), (h₁, h₂), ?_,
      (ProperClass.injective_prod_iff ξ₁ ξ₂ (I₁, I₂)).mpr ⟨hI₁, hI₂⟩⟩
    rw [ProperClass.mem_prod_iff]
    exact ⟨ξ₁.mem_of_iso hT₁ (mapTriangleMkIsoFst (A := X) (B := (I₁, I₂))
        (Z := (Q₁, Q₂)) (i₁, i₂) (g₁, g₂) (h₁, h₂)).symm,
      ξ₂.mem_of_iso hT₂ (mapTriangleMkIsoSnd (A := X) (B := (I₁, I₂))
        (Z := (Q₁, Q₂)) (i₁, i₂) (g₁, g₂) (h₁, h₂)).symm⟩

end ProdProjInj

end PaperLib.CategoryTheory.Triangulated
