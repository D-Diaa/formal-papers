module

public import PaperLib.CategoryTheory.Accessible.Pro.Movable
public import PaperLib.Topology.FixedPoint.EquivariantRetract.Defs
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import Mathlib.Analysis.Complex.Circle

import PaperLib.Topology.FixedPoint.EquivariantRetract.CompactLieQuotient

/-!
# Equivariant Shape Theory and Morita's Pro-$G$-ANR Bridge

Mardešić–Antonyan equivariant shape theory for topological $G$-spaces, proved with standard Lean
axioms on top of `PaperLib.MulAction.TopGSpace`, `PaperLib.TopologicalSpace.IsEquivariantANR`,
`PaperLib.CategoryTheory.EquivariantHomotopyCat`, `PaperLib.CategoryTheory.EquivariantANRCat`,
`PaperLib.CategoryTheory.IsAssociatedInverseSystem`, and `TauCeti.Pro`.

## References

- S. Antonian and S. Mardešić, *Equivariant shape*, Fund. Math. **127** (1987), no. 3, 213–224.
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972.
- S. Mardešić, *Shapes for topological spaces*, General Topology and its Applications **3**
  (1973), no. 3, 265–282.
- S. Mardešić and J. Segal, *Shape Theory — The Inverse System Approach*, North-Holland, 1982.
- K. Morita, *On shapes of topological spaces*, Fund. Math. **86** (1975), no. 3, 251–259.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology

universe u v w

/-! ### 1. Universe Lifts and $G$-ANR Category Helpers -/

namespace PaperLib.MulAction.TopGSpace

/-- Universe-lift a topological $G$-space to `Type (max u₀ w₀)` via `ULift`. -/
def ulift.{w₀, u₀, v₀} (G : Type v₀) (X : Type u₀) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    PaperLib.MulAction.TopGSpace.{max u₀ w₀, v₀} G where
  carrier := ULift.{w₀} X
  str := ULift.topologicalSpace
  action :=
    { smul := fun g x ↦ ULift.up (g • x.down)
      one_smul := fun x ↦ by cases x; simp
      mul_smul := fun g₁ g₂ x ↦ by cases x; simp [mul_smul] }
  cont :=
    { continuous_smul := continuous_induced_rng.mpr (continuous_smul.comp (continuous_fst.prodMk
        ((continuous_induced_dom (f := ULift.down)).comp continuous_snd))) }

/-- Canonical $G$-equivariant homeomorphism `X ≃ₜ_G ulift.{w₀} G X`. -/
def equivariantHomeomorphULift.{w₀, u₀, v₀} (G : Type v₀) (X : Type u₀) [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    EquivariantHomeomorph G X (ulift.{w₀} G X) where
  toFun x := ULift.up x
  invFun x := x.down
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom
  map_smul' _ _ := rfl

end PaperLib.MulAction.TopGSpace

namespace PaperLib.CategoryTheory.EquivariantHomotopyCat

section IsoEquiv
variable {G : Type v} [Group G] [TopologicalSpace G] {P Q : Type u} [TopologicalSpace P]
  [TopologicalSpace Q] [MulAction G P] [MulAction G Q] [ContinuousSMul G P] [ContinuousSMul G Q]

/-- An equivariant homotopy equivalence induces an isomorphism in
`PaperLib.CategoryTheory.EquivariantHomotopyCat G`. -/
def isoOfEquivariantHomotopyEquiv (e : EquivariantHomotopyEquiv G P Q) :
    (⟨PaperLib.MulAction.TopGSpace.of G P⟩ :
        PaperLib.CategoryTheory.EquivariantHomotopyCat.{u, v} G) ≅
      ⟨PaperLib.MulAction.TopGSpace.of G Q⟩ where
  hom := PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk e.toFun
  inv := PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk e.invFun
  hom_inv_id := by
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
      ← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_id,
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff]
    exact e.left_inv
  inv_hom_id := by
    rw [← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
      ← PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_id,
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff]
    exact e.right_inv

@[simp, grind =] theorem isoOfEquivariantHomotopyEquiv_hom (e : EquivariantHomotopyEquiv G P Q) :
    (isoOfEquivariantHomotopyEquiv e).hom =
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk e.toFun := by rfl

@[simp, grind =] theorem isoOfEquivariantHomotopyEquiv_inv (e : EquivariantHomotopyEquiv G P Q) :
    (isoOfEquivariantHomotopyEquiv e).inv =
      PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk e.invFun := by rfl

/-- An isomorphism in `PaperLib.CategoryTheory.EquivariantHomotopyCat G` yields an
`EquivariantHomotopyEquiv`. -/
def equivariantHomotopyEquivOfIso
    (e : (⟨PaperLib.MulAction.TopGSpace.of G P⟩ :
        PaperLib.CategoryTheory.EquivariantHomotopyCat.{u, v} G) ≅
      ⟨PaperLib.MulAction.TopGSpace.of G Q⟩) : EquivariantHomotopyEquiv G P Q :=
  let f : EquivariantMap G P Q := Quotient.out (s := EquivariantMap.homotopicSetoid G P Q) e.hom
  let g : EquivariantMap G Q P := Quotient.out (s := EquivariantMap.homotopicSetoid G Q P) e.inv
  have hf : PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk f = e.hom := Quotient.out_eq e.hom
  have hg : PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk g = e.inv := Quotient.out_eq e.inv
  { toFun := f, invFun := g
    left_inv := (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff
      (X := ⟨PaperLib.MulAction.TopGSpace.of G P⟩)
      (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) _ _).mp <| by
        rw [PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp
          (X := ⟨PaperLib.MulAction.TopGSpace.of G P⟩)
          (Y := ⟨PaperLib.MulAction.TopGSpace.of G Q⟩)
          (Z := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f g, hf, hg, e.hom_inv_id]; rfl
    right_inv := (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff
      (X := ⟨PaperLib.MulAction.TopGSpace.of G Q⟩)
      (Y := ⟨PaperLib.MulAction.TopGSpace.of G Q⟩) _ _).mp <| by
        rw [PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp
          (X := ⟨PaperLib.MulAction.TopGSpace.of G Q⟩)
          (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩)
          (Z := ⟨PaperLib.MulAction.TopGSpace.of G Q⟩) g f, hg, hf, e.inv_hom_id]; rfl }

/-- Two $G$-spaces are isomorphic in `PaperLib.CategoryTheory.EquivariantHomotopyCat G` iff they
are $G$-homotopy equivalent. -/
theorem nonempty_iso_iff_nonempty_equivariantHomotopyEquiv :
    Nonempty ((⟨PaperLib.MulAction.TopGSpace.of G P⟩ :
        PaperLib.CategoryTheory.EquivariantHomotopyCat.{u, v} G) ≅
        ⟨PaperLib.MulAction.TopGSpace.of G Q⟩) ↔ Nonempty (EquivariantHomotopyEquiv G P Q) :=
  ⟨fun ⟨e⟩ ↦ ⟨equivariantHomotopyEquivOfIso e⟩, fun ⟨e⟩ ↦ ⟨isoOfEquivariantHomotopyEquiv e⟩⟩

end IsoEquiv

end PaperLib.CategoryTheory.EquivariantHomotopyCat

namespace PaperLib.CategoryTheory.EquivariantANRCat

section
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Package a $G$-ANR space in `Type (max u v)` as an object of
`PaperLib.CategoryTheory.EquivariantANRCat G`. -/
@[expose, implicit_reducible]
def of (P : Type (max u v)) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G :=
  ⟨⟨PaperLib.MulAction.TopGSpace.of G P⟩, hP⟩

@[simp, grind =] theorem of_obj (P : Type (max u v)) [TopologicalSpace P] [MulAction G P]
    [ContinuousSMul G P] (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    (of P hP).obj = ⟨PaperLib.MulAction.TopGSpace.of G P⟩ := rfl

theorem of_toTopGSpace (A : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    of A.obj.toTopGSpace A.property = A := rfl

instance instInhabited : Inhabited (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :=
  let _ : ContinuousSMul G PUnit.{max u v + 1} := ⟨continuous_const⟩
  ⟨of PUnit.{max u v + 1} (PaperLib.TopologicalSpace.isEquivariantAR_punit G).isEquivariantANR⟩

end

/-- Canonical full and faithful inclusion
`PaperLib.CategoryTheory.EquivariantANRCat G ⥤ PaperLib.CategoryTheory.EquivariantHomotopyCat G`. -/
@[expose, implicit_reducible]
def inclusion (G : Type v) [Group G] [TopologicalSpace G] :
    PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G ⥤
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G :=
  (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G).ι

/-- Witness that `EquivariantANRCat.inclusion G` is fully faithful. -/
def fullyFaithfulInclusion (G : Type v) [Group G] [TopologicalSpace G] :
    (inclusion.{u, v} G).FullyFaithful := ObjectProperty.fullyFaithfulι _

section
variable {G : Type v} [Group G] [TopologicalSpace G]

instance instFullInclusion : (inclusion.{u, v} G).Full :=
  inferInstanceAs (ObjectProperty.ι _).Full

instance instFaithfulInclusion : (inclusion.{u, v} G).Faithful :=
  inferInstanceAs (ObjectProperty.ι _).Faithful

@[simp, grind =] theorem inclusion_obj (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    (inclusion G).obj P = P.obj := rfl

@[simp, grind =] theorem inclusion_map {P Q : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    (f : P ⟶ Q) :
    (inclusion G).map f = f.hom := rfl

end

end PaperLib.CategoryTheory.EquivariantANRCat

/-! ### 2. Mardešić's Equivariant Shape Category -/

namespace PaperLib.CategoryTheory

/-- The covariant $G$-ANR homotopy-probe functor $P \mapsto [X, P]^G$. -/
@[expose, implicit_reducible]
def anrEquivariantHomotopyFunctor (G : Type v) [Group G] [TopologicalSpace G]
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) :
    PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G ⥤ Type (max u v) :=
  EquivariantANRCat.inclusion G ⋙ coyoneda.obj (op X)

theorem anrEquivariantHomotopyFunctor_def (G : Type v) [Group G] [TopologicalSpace G]
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) :
    anrEquivariantHomotopyFunctor G X = EquivariantANRCat.inclusion G ⋙ coyoneda.obj (op X) := rfl

@[simp, grind =] theorem anrEquivariantHomotopyFunctor_obj {G : Type v} [Group G]
    [TopologicalSpace G] (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G)
    (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    (anrEquivariantHomotopyFunctor G X).obj P = (X ⟶ P.obj) :=
  rfl

@[grind =] theorem anrEquivariantHomotopyFunctor_map_apply {G : Type v} [Group G]
    [TopologicalSpace G] (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G)
    {P Q : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G} (f : P ⟶ Q) (g : X ⟶ P.obj) :
    (anrEquivariantHomotopyFunctor G X).map f g = g ≫ f.hom := rfl

/-- Mardešić's equivariant shape category $\mathbf{Sh}_G$ for a topological group $G$. -/
structure EquivariantShapeCat (G : Type v) [Group G] [TopologicalSpace G] :
    Type (max u v + 1) where
  /-- View an object of `PaperLib.CategoryTheory.EquivariantHomotopyCat G` as an object of
  `EquivariantShapeCat G`. -/
  of ::
  /-- Underlying object of `PaperLib.CategoryTheory.EquivariantHomotopyCat G`. -/
  as : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G

namespace EquivariantShapeCat

section Category
variable {G : Type v} [Group G] [TopologicalSpace G]

instance instInhabited : Inhabited (EquivariantShapeCat.{u, v} G) :=
  ⟨of (default : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G).obj⟩

@[simp, grind =] theorem of_as (X : EquivariantShapeCat.{u, v} G) : of X.as = X := rfl

/-- A morphism $X \to Y$ in `EquivariantShapeCat G`. -/
@[ext] structure Hom (X Y : EquivariantShapeCat.{u, v} G) : Type (max u v + 1) where
  /-- Construct an equivariant shape morphism from a natural transformation. -/
  mk ::
  /-- Underlying natural transformation on `anrEquivariantHomotopyFunctor`. -/
  toNatTrans : anrEquivariantHomotopyFunctor G Y.as ⟶ anrEquivariantHomotopyFunctor G X.as

instance instCategory : Category.{max u v + 1} (EquivariantShapeCat.{u, v} G) where
  Hom := Hom
  id X := ⟨𝟙 (anrEquivariantHomotopyFunctor G X.as)⟩
  comp α β := ⟨β.toNatTrans ≫ α.toNatTrans⟩
  id_comp _ := Hom.ext (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm

/-- Extensionality of morphisms in `EquivariantShapeCat G`. -/
@[ext] theorem hom_ext {X Y : EquivariantShapeCat.{u, v} G} {α β : X ⟶ Y}
    (h : α.toNatTrans = β.toNatTrans) : α = β := Hom.ext h

/-- Pointwise extensionality of morphisms in `EquivariantShapeCat G` across all $G$-ANRs. -/
theorem hom_ext_app {X Y : EquivariantShapeCat.{u, v} G} {α β : X ⟶ Y}
    (h : ∀ (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)
        (g : (anrEquivariantHomotopyFunctor G Y.as).obj P),
      α.toNatTrans.app P g = β.toNatTrans.app P g) : α = β :=
  Hom.ext <| NatTrans.ext <| funext fun P ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext (h P)

@[simp, grind =] theorem id_toNatTrans (X : EquivariantShapeCat.{u, v} G) :
    (𝟙 X : X ⟶ X).toNatTrans = 𝟙 (anrEquivariantHomotopyFunctor G X.as) := rfl

@[simp, grind =] theorem comp_toNatTrans {X Y Z : EquivariantShapeCat.{u, v} G}
    (α : X ⟶ Y) (β : Y ⟶ Z) : (α ≫ β).toNatTrans = β.toNatTrans ≫ α.toNatTrans := rfl

/-- Equivalence `(X ⟶ Y) ≃ (anrEquivariantHomotopyFunctor G Y.as ⟶ ...)`. -/
def homEquivNatTrans (X Y : EquivariantShapeCat.{u, v} G) :
    (X ⟶ Y) ≃ (anrEquivariantHomotopyFunctor G Y.as ⟶ anrEquivariantHomotopyFunctor G X.as) where
  toFun := Hom.toNatTrans
  invFun := Hom.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem homEquivNatTrans_apply {X Y : EquivariantShapeCat.{u, v} G}
    (α : X ⟶ Y) : homEquivNatTrans X Y α = α.toNatTrans := by rfl

@[simp, grind =] theorem homEquivNatTrans_symm_apply {X Y : EquivariantShapeCat.{u, v} G}
    (τ : anrEquivariantHomotopyFunctor G Y.as ⟶ anrEquivariantHomotopyFunctor G X.as) :
    ((homEquivNatTrans X Y).symm τ).toNatTrans = τ := by rfl

section QuotientApp
variable {X Y Z : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}

/-- Action of an equivariant shape morphism $\alpha : X \to Y$ on `[Y, P]^G → [X, P]^G`. -/
def quotientApp (α : of X ⟶ of Y) (P : Type (max u v)) [TopologicalSpace P] [MulAction G P]
    [ContinuousSMul G P] (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    EquivariantHomotopyClasses G Y.toTopGSpace P → EquivariantHomotopyClasses G X.toTopGSpace P :=
  fun q ↦ α.toNatTrans.app (EquivariantANRCat.of P hP) q

theorem quotientApp_def (α : of X ⟶ of Y) (P : Type (max u v)) [TopologicalSpace P]
    [MulAction G P] [ContinuousSMul G P] (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (q : EquivariantHomotopyClasses G Y.toTopGSpace P) :
    quotientApp α P hP q = α.toNatTrans.app (EquivariantANRCat.of P hP) q := by rfl

@[simp, grind =] theorem quotientApp_id
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G)
    (P : Type (max u v)) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) : quotientApp (𝟙 (of X)) P hP = id := by
  rfl

@[simp, grind =] theorem quotientApp_comp (α : of X ⟶ of Y) (β : of Y ⟶ of Z)
    (P : Type (max u v)) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    quotientApp (α ≫ β) P hP = quotientApp α P hP ∘ quotientApp β P hP := by rfl

@[simp, grind =] theorem quotientApp_comp_apply (α : of X ⟶ of Y) (β : of Y ⟶ of Z)
    (P : Type (max u v)) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (q : EquivariantHomotopyClasses G Z.toTopGSpace P) :
    quotientApp (α ≫ β) P hP q = quotientApp α P hP (quotientApp β P hP q) := by rfl

/-- Naturality of `quotientApp` with respect to equivariant maps between $G$-ANRs. -/
theorem quotientApp_naturality (α : of X ⟶ of Y) {P Q : Type (max u v)} [TopologicalSpace P]
    [TopologicalSpace Q] [MulAction G P] [MulAction G Q] [ContinuousSMul G P] [ContinuousSMul G Q]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (hQ : PaperLib.TopologicalSpace.IsEquivariantANR G Q)
    (φ : EquivariantMap G P Q) (q : EquivariantHomotopyClasses G Y.toTopGSpace P) :
    quotientApp α Q hQ (EquivariantHomotopyClasses.postcomp φ q) =
      EquivariantHomotopyClasses.postcomp φ (quotientApp α P hP q) := by
  induction q using EquivariantHomotopyClasses.ind with | h g =>
  exact types_congr_hom (α.toNatTrans.naturality (ObjectProperty.homMk
    (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk φ) :
      EquivariantANRCat.of P hP ⟶ EquivariantANRCat.of Q hQ))
    (EquivariantHomotopyClasses.mk g)

/-- Shape morphisms agreeing on `quotientApp` for every $G$-ANR are equal. -/
theorem hom_ext_quotientApp {α β : of X ⟶ of Y}
    (h : ∀ {P : Type (max u v)} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
      (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P),
      quotientApp α P hP = quotientApp β P hP) : α = β :=
  hom_ext_app fun A g ↦ congrFun (h A.property) g

end QuotientApp

end Category

/-- Canonical functor `PaperLib.CategoryTheory.EquivariantHomotopyCat G ⥤ EquivariantShapeCat G`.
-/
@[expose, implicit_reducible]
def fromEquivariantHomotopyCat (G : Type v) [Group G] [TopologicalSpace G] :
    PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G ⥤ EquivariantShapeCat.{u, v} G
    where
  obj X := of X
  map f := ⟨Functor.whiskerLeft (EquivariantANRCat.inclusion G) (coyoneda.map f.op)⟩
  map_id _ := hom_ext_app fun _ g ↦ Category.id_comp g
  map_comp f₁ f₂ := hom_ext_app fun _ g ↦ Category.assoc f₁ f₂ g

section Category
variable {G : Type v} [Group G] [TopologicalSpace G]

@[simp, grind =] theorem fromEquivariantHomotopyCat_obj
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) :
    (fromEquivariantHomotopyCat G).obj X = of X := rfl

@[grind =] theorem fromEquivariantHomotopyCat_map_toNatTrans_app
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G} (f : X ⟶ Y)
    (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) (g : Y ⟶ P.obj) :
    ((fromEquivariantHomotopyCat G).map f).toNatTrans.app P g = f ≫ g := rfl

@[simp, grind =] theorem quotientApp_fromEquivariantHomotopyCat_map
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) (P : Type (max u v)) [TopologicalSpace P]
    [MulAction G P] [ContinuousSMul G P] (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    quotientApp ((fromEquivariantHomotopyCat G).map
        (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk f)) P hP =
      EquivariantHomotopyClasses.precomp f := by
  ext q; induction q using EquivariantHomotopyClasses.ind with | h _ => rfl

/-- Lift a continuous $G$-equivariant map `f` to an equivariant shape morphism `of X ⟶ of Y`. -/
def homOfEquivariantMap {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) : of X ⟶ of Y :=
  (fromEquivariantHomotopyCat G).map (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk f)

theorem homOfEquivariantMap_def
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) :
    homOfEquivariantMap f =
      (fromEquivariantHomotopyCat G).map
        (PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk f) := by rfl

@[simp, grind =] theorem homOfEquivariantMap_id
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) :
    homOfEquivariantMap (EquivariantMap.id G X.toTopGSpace) = 𝟙 (of X) := by
  rw [homOfEquivariantMap_def, PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_id,
    _root_.CategoryTheory.Functor.map_id]; rfl

@[simp, grind =] theorem homOfEquivariantMap_comp
    {X Y Z : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace)
    (g : EquivariantMap G Y.toTopGSpace Z.toTopGSpace) :
    homOfEquivariantMap (g.comp f) = homOfEquivariantMap f ≫ homOfEquivariantMap g := by
  rw [homOfEquivariantMap_def, PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_comp,
    Functor.map_comp]; rfl

/-- $G$-equivariantly homotopic maps induce equal morphisms in `EquivariantShapeCat G`. -/
theorem homOfEquivariantMap_eq_of_equivariantHomotopic
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    {f g : EquivariantMap G X.toTopGSpace Y.toTopGSpace} (h : EquivariantHomotopic f g) :
    homOfEquivariantMap f = homOfEquivariantMap g := by
  rw [homOfEquivariantMap_def, homOfEquivariantMap_def]
  exact congrArg (fromEquivariantHomotopyCat G).map
    ((PaperLib.CategoryTheory.EquivariantHomotopyCat.homMk_eq_iff f g).mpr h)

@[simp, grind =] theorem quotientApp_homOfEquivariantMap
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    (f : EquivariantMap G X.toTopGSpace Y.toTopGSpace) (P : Type (max u v)) [TopologicalSpace P]
    [MulAction G P] [ContinuousSMul G P] (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    quotientApp (homOfEquivariantMap f) P hP = EquivariantHomotopyClasses.precomp f := by
  rw [homOfEquivariantMap_def]; exact quotientApp_fromEquivariantHomotopyCat_map f P hP

section IsoLifts
variable {X Y : Type (max u v)} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- An equivariant homotopy equivalence induces an isomorphism in `EquivariantShapeCat G`. -/
def isoOfEquivariantHomotopyEquiv (e : EquivariantHomotopyEquiv G X Y) :
    of ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ≅ of ⟨PaperLib.MulAction.TopGSpace.of G Y⟩ :=
  (fromEquivariantHomotopyCat G).mapIso (EquivariantHomotopyCat.isoOfEquivariantHomotopyEquiv e)

@[simp, grind =] theorem isoOfEquivariantHomotopyEquiv_hom (e : EquivariantHomotopyEquiv G X Y) :
    (isoOfEquivariantHomotopyEquiv e).hom = homOfEquivariantMap e.toFun := by rfl

@[simp, grind =] theorem isoOfEquivariantHomotopyEquiv_inv (e : EquivariantHomotopyEquiv G X Y) :
    (isoOfEquivariantHomotopyEquiv e).inv = homOfEquivariantMap e.invFun := by rfl

/-- An equivariant homeomorphism induces an isomorphism in `EquivariantShapeCat G`. -/
def isoOfEquivariantHomeomorph (e : EquivariantHomeomorph G X Y) :
    of ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ≅ of ⟨PaperLib.MulAction.TopGSpace.of G Y⟩ :=
  isoOfEquivariantHomotopyEquiv (EquivariantHomotopyEquiv.ofEquivariantHomeomorph e)

@[simp, grind =] theorem isoOfEquivariantHomeomorph_hom (e : EquivariantHomeomorph G X Y) :
    (isoOfEquivariantHomeomorph e).hom = homOfEquivariantMap e.toEquivariantMap := by rfl

@[simp, grind =] theorem isoOfEquivariantHomeomorph_inv (e : EquivariantHomeomorph G X Y) :
    (isoOfEquivariantHomeomorph e).inv = homOfEquivariantMap e.symm.toEquivariantMap := by rfl

end IsoLifts

/-- A morphism in `EquivariantShapeCat G` is an isomorphism iff its natural transformation is. -/
theorem isIso_iff_isIso_toNatTrans {X Y : EquivariantShapeCat.{u, v} G} (α : X ⟶ Y) :
    IsIso α ↔ IsIso α.toNatTrans :=
  ⟨fun ⟨⟨β, hαβ, hβα⟩⟩ ↦ ⟨⟨β.toNatTrans, congrArg Hom.toNatTrans hβα,
      congrArg Hom.toNatTrans hαβ⟩⟩, fun ⟨⟨τ, h1, h2⟩⟩ ↦ ⟨⟨⟨τ⟩, Hom.ext h2, Hom.ext h1⟩⟩⟩

/-- **Mardešić's equivariant shape equivalence criterion**: `α : X ⟶ Y` is an isomorphism iff
`quotientApp α P hP : [Y, P]^G → [X, P]^G` is bijective for every $G$-ANR $P$. -/
theorem isIso_iff_forall_bijective_quotientApp
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G} (α : of X ⟶ of Y) :
    IsIso α ↔ ∀ (P : Type (max u v)) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
      (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P),
        Function.Bijective (quotientApp α P hP) := by
  rw [isIso_iff_isIso_toNatTrans, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h P _ _ _ hP ↦ ?_, fun h A ↦ ?_⟩
  · change Function.Bijective (α.toNatTrans.app (EquivariantANRCat.of P hP))
    exact (isIso_iff_bijective _).mp (h (EquivariantANRCat.of P hP))
  · exact (isIso_iff_bijective _).mpr (h A.obj.toTopGSpace A.property)

/-! ### 3. Mardešić's Equivariant Yoneda Theorem on $G$-ANRs -/

/-- **Mardešić's equivariant Yoneda theorem**: shape morphisms `X ⟶ P` into a $G$-ANR $P$
correspond bijectively to equivariant homotopy classes `[X, P]^G`. -/
def homToEquivariantANREquiv (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G)
    (P : Type (max u v)) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    (of X ⟶ of ⟨PaperLib.MulAction.TopGSpace.of G P⟩) ≃
      EquivariantHomotopyClasses G X.toTopGSpace P where
  toFun α := quotientApp α P hP
    (EquivariantHomotopyClasses.mk (EquivariantMap.id G (PaperLib.MulAction.TopGSpace.of G P)))
  invFun q := (fromEquivariantHomotopyCat G).map (q : X ⟶ ⟨PaperLib.MulAction.TopGSpace.of G P⟩)
  left_inv α := by
    dsimp only
    obtain ⟨f, hf⟩ := Quotient.exists_rep (quotientApp α P hP
      (EquivariantHomotopyClasses.mk (EquivariantMap.id G (PaperLib.MulAction.TopGSpace.of G P))))
    change EquivariantHomotopyClasses.mk f = _ at hf
    rw [← hf]; change homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f = α
    refine hom_ext_quotientApp fun {Q} _ _ _ hQ ↦ ?_
    ext q; induction q using EquivariantHomotopyClasses.ind with | h φ =>
    have hl : quotientApp
          (homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f) Q hQ
          (EquivariantHomotopyClasses.mk φ) =
        EquivariantHomotopyClasses.postcomp φ (EquivariantHomotopyClasses.mk f) := by
      rw [quotientApp_homOfEquivariantMap]; rfl
    rw [hl, hf, ← quotientApp_naturality α hP hQ φ]; rfl
  right_inv q := by
    dsimp only; induction q using EquivariantHomotopyClasses.ind with | h f =>
    change quotientApp (homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f) P hP
      (EquivariantHomotopyClasses.mk (EquivariantMap.id G P)) = EquivariantHomotopyClasses.mk f
    rw [quotientApp_homOfEquivariantMap]; rfl

@[simp, grind =] theorem homToEquivariantANREquiv_apply
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) (P : Type (max u v))
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (α : of X ⟶ of ⟨PaperLib.MulAction.TopGSpace.of G P⟩) :
    homToEquivariantANREquiv X P hP α =
      quotientApp α P hP (EquivariantHomotopyClasses.mk (EquivariantMap.id G P)) := by rfl

@[simp, grind =] theorem homToEquivariantANREquiv_symm_mk
    (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) (P : Type (max u v))
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (f : EquivariantMap G X.toTopGSpace P) :
    (homToEquivariantANREquiv X P hP).symm (EquivariantHomotopyClasses.mk f) =
      homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f := by rfl

@[grind =] theorem homToEquivariantANREquiv_homOfEquivariantMap
    {X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G} {P : Type (max u v)}
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (f : EquivariantMap G X.toTopGSpace P) :
    homToEquivariantANREquiv X P hP
        (homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f) =
      EquivariantHomotopyClasses.mk f := by
  rw [homToEquivariantANREquiv_apply, quotientApp_homOfEquivariantMap]; rfl

/-- Every shape morphism `X ⟶ P` into a $G$-ANR $P$ is induced by a $G$-equivariant map. -/
theorem exists_homOfEquivariantMap_eq_of_isEquivariantANR
    {X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G} {P : Type (max u v)}
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (α : of X ⟶ of ⟨PaperLib.MulAction.TopGSpace.of G P⟩) :
    ∃ f : EquivariantMap G X.toTopGSpace P,
      homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f = α := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep (homToEquivariantANREquiv X P hP α)
  refine ⟨f, ?_⟩; change EquivariantHomotopyClasses.mk f = _ at hf
  rw [← homToEquivariantANREquiv_symm_mk X P hP f, hf, Equiv.symm_apply_apply]

/-- Two continuous $G$-equivariant maps into a $G$-ANR $P$ induce equal shape morphisms iff
they are $G$-equivariantly homotopic. -/
theorem homOfEquivariantMap_eq_iff
    {X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G} {P : Type (max u v)}
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) (f g : EquivariantMap G X.toTopGSpace P) :
    homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) f =
        homOfEquivariantMap (Y := ⟨PaperLib.MulAction.TopGSpace.of G P⟩) g ↔
      EquivariantHomotopic f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ homOfEquivariantMap_eq_of_equivariantHomotopic h⟩
  have heq := congrArg (homToEquivariantANREquiv X P hP) h
  rw [homToEquivariantANREquiv_homOfEquivariantMap, homToEquivariantANREquiv_homOfEquivariantMap]
    at heq
  exact EquivariantHomotopyClasses.mk_eq_mk_iff.mp heq

end Category

/-- Canonical embedding `PaperLib.CategoryTheory.EquivariantANRCat G ⥤ EquivariantShapeCat G`. -/
@[expose, implicit_reducible]
def fromEquivariantANRCat (G : Type v) [Group G] [TopologicalSpace G] :
    PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G ⥤ EquivariantShapeCat.{u, v} G :=
  EquivariantANRCat.inclusion G ⋙ fromEquivariantHomotopyCat G

/-- Full faithfulness of
`fromEquivariantANRCat : PaperLib.CategoryTheory.EquivariantANRCat G ⥤ EquivariantShapeCat G`. -/
def fullyFaithfulOnEquivariantANR (G : Type v) [Group G] [TopologicalSpace G] :
    (fromEquivariantANRCat.{u, v} G).FullyFaithful where
  preimage {A B} α := ObjectProperty.homMk (α.toNatTrans.app B (𝟙 B.obj) : A.obj ⟶ B.obj)
  map_preimage {_ B} α := hom_ext_app fun P h ↦
    (types_congr_hom (α.toNatTrans.naturality (ObjectProperty.homMk h : B ⟶ P))
      (𝟙 B.obj)).symm.trans (congrArg (α.toNatTrans.app P) (Category.id_comp h))
  preimage_map {_ _} f := InducedCategory.hom_ext (Category.comp_id f.hom)

section ANRInstances
variable {G : Type v} [Group G] [TopologicalSpace G]

@[simp, grind =] theorem fromEquivariantANRCat_obj
    (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    (fromEquivariantANRCat G).obj P = of P.obj := rfl

@[simp, grind =] theorem fromEquivariantANRCat_map
    {P Q : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G} (f : P ⟶ Q) :
    (fromEquivariantANRCat G).map f = (fromEquivariantHomotopyCat G).map f.hom := rfl

instance instFullFromEquivariantANRCat : (fromEquivariantANRCat.{u, v} G).Full :=
  (fullyFaithfulOnEquivariantANR G).full

instance instFaithfulFromEquivariantANRCat : (fromEquivariantANRCat.{u, v} G).Faithful :=
  (fullyFaithfulOnEquivariantANR G).faithful

/-- Two $G$-ANR spaces are isomorphic in `EquivariantShapeCat G` iff they are $G$-equivariantly
homotopy equivalent. -/
theorem nonempty_iso_iff_nonempty_equivariantHomotopy_of_anr
    {P Q : Type (max u v)} [TopologicalSpace P] [TopologicalSpace Q] [MulAction G P]
    [MulAction G Q] [ContinuousSMul G P] [ContinuousSMul G Q]
    (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P)
    (hQ : PaperLib.TopologicalSpace.IsEquivariantANR G Q) :
    Nonempty (of ⟨PaperLib.MulAction.TopGSpace.of G P⟩ ≅
        of ⟨PaperLib.MulAction.TopGSpace.of G Q⟩) ↔
      Nonempty (EquivariantHomotopyEquiv G P Q) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨isoOfEquivariantHomotopyEquiv e⟩⟩
  let eANR : EquivariantANRCat.of P hP ≅ EquivariantANRCat.of Q hQ :=
    (fullyFaithfulOnEquivariantANR G).preimageIso e
  exact EquivariantHomotopyCat.nonempty_iso_iff_nonempty_equivariantHomotopyEquiv.mp
    ⟨(EquivariantANRCat.inclusion G).mapIso eANR⟩

end ANRInstances

end EquivariantShapeCat

/-! ### 4. Morita's Pro-$G$-ANR Expansion Bridge & `IsAssociatedInverseSystem` -/

namespace IsAssociatedInverseSystem

section ProBridge
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Rescale `F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat G` to `AsSmall.{max u v} Λᵒᵖ`.
-/
@[expose, implicit_reducible]
def asSmallDiagram {Λ : Type w} [Preorder Λ]
    (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    AsSmall.{max u v} Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G :=
  AsSmall.down ⋙ F

section Colimit
variable {X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
  {Λ : Type w} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]
  {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj}
  (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)

/-- Filtered colimit cocone exhibiting `unopUnop _ ⋙ anrEquivariantHomotopyFunctor G X` as the
colimit of `(asSmallDiagram F).op ⋙ yoneda`. -/
def cocone : Cocone ((asSmallDiagram F).op ⋙ yoneda) where
  pt := unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙
    anrEquivariantHomotopyFunctor G X
  ι :=
    { app j :=
        { app Q := TypeCat.ofHom fun φ ↦ p (AsSmall.down.obj j.unop).unop ≫ φ.unop.hom
          naturality _ _ ψ := by ext φ; exact (Category.assoc _ φ.unop.hom _).symm }
      naturality j₁ j₂ a := by
        ext Q φ
        have hle : (AsSmall.down.obj j₁.unop).unop ≤ (AsSmall.down.obj j₂.unop).unop :=
          leOfHom (AsSmall.down.map a.unop).unop
        have ha : (homOfLE hle).op = AsSmall.down.map a.unop := Subsingleton.elim _ _
        change p (AsSmall.down.obj j₂.unop).unop ≫
            ((F.map (AsSmall.down.map a.unop)).hom ≫ φ.unop.hom) =
          p (AsSmall.down.obj j₁.unop).unop ≫ φ.unop.hom
        rw [← Category.assoc, ← ha]; exact congrArg (· ≫ φ.unop.hom) (hX.1 hle) }

/-- `IsAssociatedInverseSystem.cocone hX` is a colimit cocone by
`Types.FilteredColimit.isColimitOf'`. -/
def isColimitCocone : IsColimit (cocone hX) := by
  refine evaluationJointlyReflectsColimits _ fun Q ↦
    Types.FilteredColimit.isColimitOf' _ _ (fun g ↦ ?_) (fun j φ₁ φ₂ hφ ↦ ?_)
  · obtain ⟨k, fk, hfk⟩ := hX.2.1 Q.unop.unop g
    exact ⟨op (AsSmall.up.obj (op k)), fk.op, hfk.symm⟩
  · obtain ⟨k', hk', hkeq⟩ :=
      hX.2.2 (AsSmall.down.obj j.unop).unop Q.unop.unop φ₁.unop φ₂.unop hφ
    exact ⟨op (AsSmall.up.obj (op k')), (AsSmall.up.map (homOfLE hk').op).op,
      Quiver.Hom.unop_inj hkeq⟩

end Colimit

section NatIso
variable {X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}

/-- Natural isomorphism identifying `unopUnop _ ⋙ anrEquivariantHomotopyFunctor G X` with the
ind-presheaf attached to `TauCeti.Pro.mk (asSmallDiagram F)`. -/
def natIsoIndInclusion {Λ : Type (max u v)} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj}
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙
        anrEquivariantHomotopyFunctor G X ≅
      (Ind.inclusion (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)ᵒᵖ).obj
        (TauCeti.Pro.mk (asSmallDiagram F)).unop :=
  IsColimit.coconePointUniqueUpToIso (isColimitCocone hX)
      (colimit.isColimit ((asSmallDiagram F).op ⋙ yoneda)) ≪≫
    (Ind.limCompInclusion.app (asSmallDiagram F).op).symm

/-- Natural isomorphism identifying `anrEquivariantHomotopyFunctor G X` with the ind-presheaf
attached to `TauCeti.Pro.mk (asSmallDiagram F)`. -/
def anrEquivariantHomotopyFunctorIso {Λ : Type (max u v)} [Preorder Λ] [IsDirectedOrder Λ]
    [Nonempty Λ] {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj}
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    anrEquivariantHomotopyFunctor G X ≅
      opOp (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙
        (Ind.inclusion (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)ᵒᵖ).obj
          (TauCeti.Pro.mk (asSmallDiagram F)).unop :=
  Functor.isoWhiskerLeft (opOp (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
    (natIsoIndInclusion hX)

/-- Type-`0` variant of `natIsoIndInclusion` (including `ℕ`-indexed inverse sequences). -/
def natIsoIndInclusionOfTypeZero {Λ : Type} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj}
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙
        anrEquivariantHomotopyFunctor G X ≅
      (Ind.inclusion (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)ᵒᵖ).obj
        (TauCeti.Pro.mk (asSmallDiagram F)).unop :=
  IsColimit.coconePointUniqueUpToIso (isColimitCocone hX)
      (colimit.isColimit ((asSmallDiagram F).op ⋙ yoneda)) ≪≫
    (Ind.limCompInclusion.app (asSmallDiagram F).op).symm

end NatIso

/-- **Sequential telescoping**: strictly monotone reindexing preserves
`PaperLib.CategoryTheory.IsAssociatedInverseSystem` over `ℕᵒᵖ`. -/
theorem telescope {C : Type*} [Category* C] {P : ObjectProperty C} {X : C}
    {F : ℕᵒᵖ ⥤ P.FullSubcategory} {p : ∀ k : ℕ, X ⟶ (F.obj (op k)).obj}
    (hF : PaperLib.CategoryTheory.IsAssociatedInverseSystem P X F p) {m : ℕ → ℕ}
    (hm : StrictMono m) :
    PaperLib.CategoryTheory.IsAssociatedInverseSystem P X (hm.monotone.functor.op ⋙ F)
      (fun k ↦ p (m k)) := by
  refine ⟨fun k₁ k₂ h ↦ hF.1 (hm.monotone h), fun Q f ↦ ?_, fun k Q fk gk heq ↦ ?_⟩
  · obtain ⟨n, fn, hfn⟩ := hF.2.1 Q f
    refine ⟨n, F.map (homOfLE (hm.id_le n)).op ≫ fn, ?_⟩
    rw [Functor.map_comp, ← Category.assoc]
    have hcomp : p (m n) ≫ P.ι.map (F.map (homOfLE (hm.id_le n)).op) = p n := hF.1 (hm.id_le n)
    change (p (m n) ≫ P.ι.map (F.map (homOfLE (hm.id_le n)).op)) ≫ P.ι.map fn = f
    rw [hcomp, hfn]
  · obtain ⟨n, hmn, hn⟩ := hF.2.2 (m k) Q fk gk heq
    have hkn : k ≤ n := (hm.id_le k).trans hmn
    have hfac : homOfLE (hm.monotone hkn) = homOfLE hmn ≫ homOfLE (hm.id_le n) :=
      Subsingleton.elim _ _
    refine ⟨n, hkn, ?_⟩
    change F.map (homOfLE (hm.monotone hkn)).op ≫ fk = F.map (homOfLE (hm.monotone hkn)).op ≫ gk
    rw [hfac, op_comp, Functor.map_comp, Category.assoc, Category.assoc, hn]

end ProBridge

end IsAssociatedInverseSystem

namespace EquivariantANRCat

section ConstSeq
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Constant inverse sequence `ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat G` at a $G$-ANR
object `P`. -/
@[expose, implicit_reducible]
def constSeq (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G :=
  (Functor.const ℕᵒᵖ).obj P

@[simp, grind =] theorem constSeq_obj (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)
    (k : ℕᵒᵖ) :
    (constSeq P).obj k = P := rfl

@[simp, grind =] theorem constSeq_map (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)
    {k₁ k₂ : ℕᵒᵖ} (f : k₁ ⟶ k₂) : (constSeq P).map f = 𝟙 P := rfl

/-- The constant inverse sequence `constSeq P` is associated with `P.obj`. -/
theorem isAssociatedInverseSystem_constSeq
    (P : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) P.obj
      (constSeq P) (fun _ ↦ 𝟙 P.obj) := by
  refine ⟨fun _ _ _ ↦ Category.comp_id _,
    fun Q f ↦ ⟨0, ObjectProperty.homMk f, Category.id_comp f⟩,
    fun k Q fk gk heq ↦ ⟨k, le_rfl, ?_⟩⟩
  have hhom : (fk.hom : P.obj ⟶ Q.obj) = gk.hom :=
    (Category.id_comp _).symm.trans (heq.trans (Category.id_comp _))
  exact (Category.id_comp fk).trans
    ((InducedCategory.hom_ext hhom).trans (Category.id_comp gk).symm)

end ConstSeq

end EquivariantANRCat

namespace EquivariantShapeCat

private def natTransUnopUnopEquiv {G : Type v} [Group G] [TopologicalSpace G]
    (A B : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G ⥤ Type (max u v)) :
    (A ⟶ B) ≃ (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙ A ⟶
      unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙ B) where
  toFun τ := Functor.whiskerLeft (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)) τ
  invFun σ := Functor.whiskerLeft (opOp (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)) σ
  left_inv _ := rfl
  right_inv _ := rfl

namespace IsAssociatedInverseSystem

section ProHelper
variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
  {P Q R : TauCeti.Pro (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)}

private abbrev ProIso (X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G)
    (P : TauCeti.Pro (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)) :=
  unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙
      anrEquivariantHomotopyFunctor G X ≅
    (Ind.inclusion (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)ᵒᵖ).obj P.unop

private def homEquivProOfIso (isoX : ProIso X P) (isoY : ProIso Y Q) : (of X ⟶ of Y) ≃ (P ⟶ Q) :=
  (homEquivNatTrans (of X) (of Y)).trans <| (natTransUnopUnopEquiv _ _).trans <|
    (Iso.homCongr isoY isoX).trans <|
      Ind.inclusion.fullyFaithful.homEquiv.symm.trans (CategoryTheory.opEquiv P Q).symm

private theorem homEquivProOfIso_apply (isoX : ProIso X P) (isoY : ProIso Y Q)
    (α : of X ⟶ of Y) :
    homEquivProOfIso isoX isoY α = (Ind.inclusion.fullyFaithful.preimage (isoY.inv ≫
      Functor.whiskerLeft (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
        α.toNatTrans ≫ isoX.hom)).op :=
  rfl

private theorem homEquivProOfIso_id (isoX : ProIso X P) :
    homEquivProOfIso isoX isoX (𝟙 (of X)) = 𝟙 P := by
  have hw : Functor.whiskerLeft
        (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
        (𝟙 (of X) : of X ⟶ of X).toNatTrans =
      𝟙 (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) ⋙
        anrEquivariantHomotopyFunctor G X) := rfl
  rw [homEquivProOfIso_apply, hw, Category.id_comp, Iso.inv_hom_id,
    Functor.FullyFaithful.preimage_id, op_id]

private theorem homEquivProOfIso_comp (isoX : ProIso X P) (isoY : ProIso Y Q) (isoZ : ProIso Z R)
    (α : of X ⟶ of Y) (β : of Y ⟶ of Z) :
    homEquivProOfIso isoX isoZ (α ≫ β) =
      homEquivProOfIso isoX isoY α ≫ homEquivProOfIso isoY isoZ β := by
  have hw : Functor.whiskerLeft
        (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)) (α ≫ β).toNatTrans =
      Functor.whiskerLeft (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
          β.toNatTrans ≫
        Functor.whiskerLeft (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
          α.toNatTrans :=
    Functor.whiskerLeft_comp _ β.toNatTrans α.toNatTrans
  rw [homEquivProOfIso_apply, homEquivProOfIso_apply, homEquivProOfIso_apply, hw,
    ← op_comp, ← Functor.FullyFaithful.preimage_comp]
  congr 2; simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def isoEquivProOfIso (isoX : ProIso X P) (isoY : ProIso Y Q) :
    (of X ≅ of Y) ≃ (P ≅ Q) where
  toFun e :=
    { hom := homEquivProOfIso isoX isoY e.hom, inv := homEquivProOfIso isoY isoX e.inv
      hom_inv_id := by rw [← homEquivProOfIso_comp isoX isoY, e.hom_inv_id, homEquivProOfIso_id]
      inv_hom_id := by rw [← homEquivProOfIso_comp isoY isoX, e.inv_hom_id, homEquivProOfIso_id] }
  invFun e :=
    { hom := (homEquivProOfIso isoX isoY).symm e.hom
      inv := (homEquivProOfIso isoY isoX).symm e.inv
      hom_inv_id := (homEquivProOfIso isoX isoX).injective <| by
        rw [homEquivProOfIso_comp isoX isoY isoX, homEquivProOfIso_id,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.hom_inv_id]
      inv_hom_id := (homEquivProOfIso isoY isoY).injective <| by
        rw [homEquivProOfIso_comp isoY isoX isoY, homEquivProOfIso_id,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.inv_hom_id] }
  left_inv e := Iso.ext ((homEquivProOfIso isoX isoY).symm_apply_apply e.hom)
  right_inv e := Iso.ext ((homEquivProOfIso isoX isoY).apply_symm_apply e.hom)

end ProHelper

section HomEquiv
variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
  {Λ₁ Λ₂ : Type (max u v)} [Preorder Λ₁] [IsDirectedOrder Λ₁] [Nonempty Λ₁]
  [Preorder Λ₂] [IsDirectedOrder Λ₂] [Nonempty Λ₂]
  {F : Λ₁ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {p : ∀ k : Λ₁, X ⟶ (F.obj (op k)).obj}
  {H : Λ₂ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {q : ∀ k : Λ₂, Y ⟶ (H.obj (op k)).obj}

section TwoSystems
variable
  (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)
  (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y H q)

/-- **Morita–Mardešić–Segal pro-$G$-ANR representation of equivariant shape morphisms**. -/
def homEquivPro :
    (of X ⟶ of Y) ≃
      (TauCeti.Pro.mk (AsSmall.down ⋙ F) ⟶ TauCeti.Pro.mk (AsSmall.down ⋙ H)) :=
  homEquivProOfIso (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hX)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hY)

theorem homEquivPro_apply (α : of X ⟶ of Y) :
    homEquivPro hX hY α =
      (Ind.inclusion.fullyFaithful.preimage
        ((CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hY).inv ≫
          Functor.whiskerLeft (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
            α.toNatTrans ≫
          (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hX).hom)).op := by rfl

/-- Pro-$G$-ANR shape isomorphism equivalence induced by `homEquivPro`. -/
def isoEquivPro :
    (of X ≅ of Y) ≃
      (TauCeti.Pro.mk (AsSmall.down ⋙ F) ≅ TauCeti.Pro.mk (AsSmall.down ⋙ H)) :=
  isoEquivProOfIso (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hX)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hY)

@[simp, grind =] theorem isoEquivPro_hom (e : of X ≅ of Y) :
    (isoEquivPro hX hY e).hom = homEquivPro hX hY e.hom := by rfl

@[simp, grind =] theorem isoEquivPro_inv (e : of X ≅ of Y) :
    (isoEquivPro hX hY e).inv = homEquivPro hY hX e.inv := by rfl

end TwoSystems

@[simp, grind =] theorem homEquivPro_id (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    homEquivPro hX hX (𝟙 (of X)) = 𝟙 (TauCeti.Pro.mk (AsSmall.down ⋙ F)) :=
  homEquivProOfIso_id (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hX)

theorem homEquivPro_comp {Λ₃ : Type (max u v)} [Preorder Λ₃] [IsDirectedOrder Λ₃] [Nonempty Λ₃]
    {K : Λ₃ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {r : ∀ k : Λ₃, Z ⟶ (K.obj (op k)).obj}
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)
    (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y H q)
    (hZ : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Z K r)
    (α : of X ⟶ of Y) (β : of Y ⟶ of Z) :
    homEquivPro hX hZ (α ≫ β) = homEquivPro hX hY α ≫ homEquivPro hY hZ β :=
  homEquivProOfIso_comp (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hX)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hY)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusion hZ) α β

end HomEquiv

section HomEquivTypeZero
variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
  {Λ₁ Λ₂ : Type} [Preorder Λ₁] [IsDirectedOrder Λ₁] [Nonempty Λ₁]
  [Preorder Λ₂] [IsDirectedOrder Λ₂] [Nonempty Λ₂]
  {F : Λ₁ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {p : ∀ k : Λ₁, X ⟶ (F.obj (op k)).obj}
  {H : Λ₂ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {q : ∀ k : Λ₂, Y ⟶ (H.obj (op k)).obj}

section TwoSystemsTypeZero
variable
  (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)
  (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y H q)

/-- Type-`0` variant of `homEquivPro` for inverse systems indexed by `Λ₁ Λ₂ : Type`. -/
def homEquivProOfTypeZero :
    (of X ⟶ of Y) ≃
      (TauCeti.Pro.mk (AsSmall.down ⋙ F) ⟶ TauCeti.Pro.mk (AsSmall.down ⋙ H)) :=
  homEquivProOfIso (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hX)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hY)

theorem homEquivProOfTypeZero_apply (α : of X ⟶ of Y) :
    homEquivProOfTypeZero hX hY α =
      (Ind.inclusion.fullyFaithful.preimage
        ((CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hY).inv ≫
          Functor.whiskerLeft (unopUnop (PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G))
            α.toNatTrans ≫
          (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero
            hX).hom)).op := by
  rfl

/-- Pro-$G$-ANR shape isomorphism equivalence induced by `homEquivProOfTypeZero`. -/
def isoEquivProOfTypeZero :
    (of X ≅ of Y) ≃
      (TauCeti.Pro.mk (AsSmall.down ⋙ F) ≅ TauCeti.Pro.mk (AsSmall.down ⋙ H)) :=
  isoEquivProOfIso (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hX)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hY)

@[simp, grind =] theorem isoEquivProOfTypeZero_hom (e : of X ≅ of Y) :
    (isoEquivProOfTypeZero hX hY e).hom = homEquivProOfTypeZero hX hY e.hom := by rfl

@[simp, grind =] theorem isoEquivProOfTypeZero_inv (e : of X ≅ of Y) :
    (isoEquivProOfTypeZero hX hY e).inv = homEquivProOfTypeZero hY hX e.inv := by rfl

end TwoSystemsTypeZero

@[simp, grind =] theorem homEquivProOfTypeZero_id
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    homEquivProOfTypeZero hX hX (𝟙 (of X)) = 𝟙 (TauCeti.Pro.mk (AsSmall.down ⋙ F)) :=
  homEquivProOfIso_id (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hX)

theorem homEquivProOfTypeZero_comp {Λ₃ : Type} [Preorder Λ₃] [IsDirectedOrder Λ₃] [Nonempty Λ₃]
    {K : Λ₃ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {r : ∀ k : Λ₃, Z ⟶ (K.obj (op k)).obj}
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)
    (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y H q)
    (hZ : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Z K r)
    (α : of X ⟶ of Y) (β : of Y ⟶ of Z) :
    homEquivProOfTypeZero hX hZ (α ≫ β) =
      homEquivProOfTypeZero hX hY α ≫ homEquivProOfTypeZero hY hZ β :=
  homEquivProOfIso_comp (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hX)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hY)
    (CategoryTheory.IsAssociatedInverseSystem.natIsoIndInclusionOfTypeZero hZ) α β

end HomEquivTypeZero

section HomEquivNat
variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
  {F : ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {p : ∀ k : ℕ, X ⟶ (F.obj (op k)).obj}
  {H : ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
  {q : ∀ k : ℕ, Y ⟶ (H.obj (op k)).obj}

section TwoSystemsNat
variable
  (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)
  (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
    (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y H q)

/-- Specialization of `homEquivProOfTypeZero` to `ℕ`-indexed inverse sequences. -/
def homEquivProNat :
    (of X ⟶ of Y) ≃
      (TauCeti.Pro.mk (AsSmall.down ⋙ F) ⟶ TauCeti.Pro.mk (AsSmall.down ⋙ H)) :=
  homEquivProOfTypeZero hX hY

theorem homEquivProNat_def : homEquivProNat hX hY = homEquivProOfTypeZero hX hY := by rfl

/-- Pro-$G$-ANR shape isomorphism equivalence for `ℕ`-indexed inverse sequences. -/
def isoEquivProNat :
    (of X ≅ of Y) ≃
      (TauCeti.Pro.mk (AsSmall.down ⋙ F) ≅ TauCeti.Pro.mk (AsSmall.down ⋙ H)) :=
  isoEquivProOfTypeZero hX hY

@[simp, grind =] theorem isoEquivProNat_hom (e : of X ≅ of Y) :
    (isoEquivProNat hX hY e).hom = homEquivProNat hX hY e.hom := by rfl

@[simp, grind =] theorem isoEquivProNat_inv (e : of X ≅ of Y) :
    (isoEquivProNat hX hY e).inv = homEquivProNat hY hX e.inv := by rfl

end TwoSystemsNat

@[simp, grind =] theorem homEquivProNat_id (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    homEquivProNat hX hX (𝟙 (of X)) = 𝟙 (TauCeti.Pro.mk (AsSmall.down ⋙ F)) :=
  homEquivProOfTypeZero_id hX

theorem homEquivProNat_comp {K : ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {r : ∀ k : ℕ, Z ⟶ (K.obj (op k)).obj}
    (hX : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p)
    (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y H q)
    (hZ : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Z K r)
    (α : of X ⟶ of Y) (β : of Y ⟶ of Z) :
    homEquivProNat hX hZ (α ≫ β) = homEquivProNat hX hY α ≫ homEquivProNat hY hZ β :=
  homEquivProOfTypeZero_comp hX hY hZ α β

end HomEquivNat

end IsAssociatedInverseSystem

/-- **Expansion continuity / uniqueness**: if `(F, p)` is associated with `Y`, then any two
shape morphisms `α β : of X ⟶ of Y` postcomposing equally with every `p k` are equal. -/
theorem hom_ext_of_isAssociatedInverseSystem {G : Type v} [Group G] [TopologicalSpace G]
    {X Y : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G} {Λ : Type w} [Preorder Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, Y ⟶ (F.obj (op k)).obj}
    (hY : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) Y F p)
    {α β : of X ⟶ of Y}
    (h : ∀ k : Λ,
      α ≫ (fromEquivariantHomotopyCat G).map (p k) =
        β ≫ (fromEquivariantHomotopyCat G).map (p k)) : α = β := by
  refine hom_ext_app fun Q g ↦ ?_
  obtain ⟨k, fk, rfl⟩ := hY.2.1 Q g
  have hpk : α.toNatTrans.app (F.obj (op k)) (p k) = β.toNatTrans.app (F.obj (op k)) (p k) := by
    have hα := congrArg (fun γ : of X ⟶ of (F.obj (op k)).obj ↦
      γ.toNatTrans.app (F.obj (op k)) (𝟙 (F.obj (op k)).obj)) (h k)
    change α.toNatTrans.app (F.obj (op k)) (p k ≫ 𝟙 _) =
      β.toNatTrans.app (F.obj (op k)) (p k ≫ 𝟙 _) at hα
    rwa [Category.comp_id] at hα
  exact (types_congr_hom (α.toNatTrans.naturality fk) (p k)).trans
    ((congrArg (· ≫ fk.hom) hpk).trans (types_congr_hom (β.toNatTrans.naturality fk) (p k)).symm)

end EquivariantShapeCat

end PaperLib.CategoryTheory

/-! ### 5. Equivariant Movability and Pro-Isomorphism Invariance -/

namespace PaperLib.TopologicalSpace

open PaperLib.CategoryTheory

/-- Equivariant movability of an inverse system
`F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat G`. -/
def IsEquivariantMovableSystem {G : Type v} [Group G] [TopologicalSpace G]
    {Λ : Type w} [Preorder Λ] (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    Prop :=
  ∀ k : Λ, ∃ (k' : Λ) (hk' : k ≤ k'), ∀ (k'' : Λ) (h'' : k ≤ k''),
    ∃ r : F.obj (op k') ⟶ F.obj (op k''),
      r ≫ F.map (homOfLE h'').op = F.map (homOfLE hk').op

theorem isEquivariantMovableSystem_def {G : Type v} [Group G] [TopologicalSpace G]
    {Λ : Type w} [Preorder Λ] (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    IsEquivariantMovableSystem F =
      (∀ k : Λ, ∃ (k' : Λ) (hk' : k ≤ k'), ∀ (k'' : Λ) (h'' : k ≤ k''),
        ∃ r : F.obj (op k') ⟶ F.obj (op k''),
          r ≫ F.map (homOfLE h'').op = F.map (homOfLE hk').op) := by rfl

@[grind =] theorem isEquivariantMovableSystem_iff {G : Type v} [Group G]
    [TopologicalSpace G] {Λ : Type w} [Preorder Λ]
    (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    IsEquivariantMovableSystem F ↔
      ∀ k : Λ, ∃ (k' : Λ) (hk' : k ≤ k'), ∀ (k'' : Λ) (h'' : k ≤ k''),
        ∃ r : F.obj (op k') ⟶ F.obj (op k''),
          r ≫ F.map (homOfLE h'').op = F.map (homOfLE hk').op := by exact Iff.rfl

private theorem isEquivariantMovableSystem_iff_pro_aux {G : Type v} [Group G]
    [TopologicalSpace G] {Λ : Type w} [Preorder Λ]
    (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    IsEquivariantMovableSystem F ↔
      ∀ i : AsSmall.{max u v} Λᵒᵖ, ∃ (m : AsSmall.{max u v} Λᵒᵖ) (a : m ⟶ i),
        ∀ (j : AsSmall.{max u v} Λᵒᵖ) (b : j ⟶ i),
          ∃ r : F.obj (AsSmall.down.obj m) ⟶ F.obj (AsSmall.down.obj j),
            r ≫ F.map (AsSmall.down.map b) = F.map (AsSmall.down.map a) := by
  refine ⟨fun hF i ↦ ?_, fun hP k ↦ ?_⟩
  · obtain ⟨k', hk', H⟩ := hF (AsSmall.down.obj i).unop
    refine ⟨AsSmall.up.obj (op k'), AsSmall.up.map (homOfLE hk').op, fun j b ↦ ?_⟩
    have hle : (AsSmall.down.obj i).unop ≤ (AsSmall.down.obj j).unop :=
      leOfHom (AsSmall.down.map b).unop
    have hb : (homOfLE hle).op = AsSmall.down.map b := Subsingleton.elim _ _
    obtain ⟨r, hr⟩ := H _ hle; exact ⟨r, by rw [← hb]; exact hr⟩
  · obtain ⟨m, a, ha⟩ := hP (AsSmall.up.obj (op k))
    have hk' : k ≤ (AsSmall.down.obj m).unop := leOfHom (AsSmall.down.map a).unop
    have ha_eq : (homOfLE hk').op = AsSmall.down.map a := Subsingleton.elim _ _
    refine ⟨(AsSmall.down.obj m).unop, hk', fun k'' hk'' ↦ ?_⟩
    obtain ⟨r, hr⟩ := ha (AsSmall.up.obj (op k'')) (AsSmall.up.map (homOfLE hk'').op)
    exact ⟨r, by rw [ha_eq]; exact hr⟩

/-- `IsEquivariantMovableSystem F` (`Λ : Type (max u v)`) coincides with
`PaperLib.CategoryTheory.Pro.IsMovableSystem (AsSmall.down ⋙ F)`. -/
theorem isEquivariantMovableSystem_iff_pro {G : Type v} [Group G] [TopologicalSpace G]
    {Λ : Type (max u v)} [Preorder Λ]
    (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    IsEquivariantMovableSystem F ↔
      PaperLib.CategoryTheory.Pro.IsMovableSystem (AsSmall.down ⋙ F) :=
  isEquivariantMovableSystem_iff_pro_aux F

/-- `IsEquivariantMovableSystem F` (`Λ : Type`) coincides with
`PaperLib.CategoryTheory.Pro.IsMovableSystem (AsSmall.down ⋙ F)`. -/
theorem isEquivariantMovableSystem_iff_pro_typeZero {G : Type v} [Group G] [TopologicalSpace G]
    {Λ : Type} [Preorder Λ]
    (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G) :
    IsEquivariantMovableSystem F ↔
      PaperLib.CategoryTheory.Pro.IsMovableSystem (AsSmall.down ⋙ F) :=
  isEquivariantMovableSystem_iff_pro_aux F

/-- A topological $G$-space `X` is equivariantly movable ($G$-movable) if it admits a movable
associated inverse system in `PaperLib.CategoryTheory.EquivariantANRCat G` indexed by a nonempty
directed preorder. -/
def IsEquivariantMovable.{u₀, v₀} (G : Type v₀) (X : Type (max u₀ v₀))
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : Prop :=
  ∃ (Λ : Type (max u₀ v₀)) (_ : Preorder Λ) (_ : IsDirectedOrder Λ) (_ : Nonempty Λ)
    (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u₀, v₀} G)
    (p : ∀ k : Λ, (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u₀ v₀, v₀} G) ⟶ (F.obj (op k)).obj),
    PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u₀, v₀} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ F p ∧ IsEquivariantMovableSystem F

theorem isEquivariantMovable_def (G : Type v) (X : Type (max u v))
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    IsEquivariantMovable.{u, v} G X =
      (∃ (Λ : Type (max u v)) (_ : Preorder Λ) (_ : IsDirectedOrder Λ) (_ : Nonempty Λ)
        (F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G)
        (p : ∀ k : Λ, (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
          PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ (F.obj (op k)).obj),
        PaperLib.CategoryTheory.IsAssociatedInverseSystem
          (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G)
          ⟨PaperLib.MulAction.TopGSpace.of G X⟩ F p ∧ IsEquivariantMovableSystem F) := by rfl

private theorem map_homOfLE_trans {C : Type*} [Category* C] {Λ : Type*} [Preorder Λ]
    (G : Λᵒᵖ ⥤ C) {a b c : Λ} (hab : a ≤ b) (hbc : b ≤ c) :
    G.map (homOfLE (hab.trans hbc)).op = G.map (homOfLE hbc).op ≫ G.map (homOfLE hab).op := by
  rw [← G.map_comp]; rfl

private theorem isEquivariantMovableSystem_of_iso_systems {G : Type v} [Group G]
    [TopologicalSpace G] {X : PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G}
    {Λ₀ : Type w} [Preorder Λ₀] [IsDirectedOrder Λ₀]
    {F₀ : Λ₀ᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p₀ : ∀ k : Λ₀, X ⟶ (F₀.obj (op k)).obj}
    (hF₀ : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F₀ p₀)
    (hMov₀ : IsEquivariantMovableSystem F₀) {Λ : Type*} [Preorder Λ] [IsDirectedOrder Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, X ⟶ (F.obj (op k)).obj}
    (hF : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G) X F p) :
    IsEquivariantMovableSystem F := by
  intro k
  obtain ⟨i, φ, hφ⟩ := hF₀.2.1 (F.obj (op k)) (p k)
  obtain ⟨m, him, hm⟩ := hMov₀ i
  obtain ⟨j₁, ψ, hψ⟩ := hF.2.1 (F₀.obj (op m)) (p₀ m)
  obtain ⟨k'₀, hkk'₀, hj₁k'₀⟩ := exists_ge_ge k j₁
  have heq₀ : p k'₀ ≫ (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G).ι.map
        (F.map (homOfLE hkk'₀).op) =
      p k'₀ ≫ (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G).ι.map
        (F.map (homOfLE hj₁k'₀).op ≫ ψ ≫ F₀.map (homOfLE him).op ≫ φ) := by
    simp only [Functor.map_comp, ← Category.assoc, hF.1 hkk'₀, hF.1 hj₁k'₀, hψ, hF₀.1 him, hφ]
  obtain ⟨k', hk'₀k', hk'eq⟩ := hF.2.2 k'₀ (F.obj (op k)) _ _ heq₀
  have hbridge : F.map (homOfLE (hj₁k'₀.trans hk'₀k')).op ≫ ψ ≫ F₀.map (homOfLE him).op ≫ φ =
      F.map (homOfLE (hkk'₀.trans hk'₀k')).op := by
    rw [map_homOfLE_trans F hkk'₀ hk'₀k', map_homOfLE_trans F hj₁k'₀ hk'₀k']
    simp only [Category.assoc]; exact hk'eq.symm
  refine ⟨k', hkk'₀.trans hk'₀k', fun k'' hkk'' ↦ ?_⟩
  obtain ⟨i', φ', hφ'⟩ := hF₀.2.1 (F.obj (op k'')) (p k'')
  obtain ⟨i'', hii'', hi'i''⟩ := exists_ge_ge i i'
  have heq₁ : p₀ i'' ≫ (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G).ι.map
        (F₀.map (homOfLE hii'').op ≫ φ) =
      p₀ i'' ≫ (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G).ι.map
        (F₀.map (homOfLE hi'i'').op ≫ φ' ≫ F.map (homOfLE hkk'').op) := by
    simp only [Functor.map_comp, ← Category.assoc, hF₀.1 hii'', hφ, hF₀.1 hi'i'', hφ', hF.1 hkk'']
  obtain ⟨j₀, hi''j₀, hj₀eq⟩ := hF₀.2.2 i'' (F.obj (op k)) _ _ heq₁
  have hsq : F₀.map (homOfLE (hii''.trans hi''j₀)).op ≫ φ =
      F₀.map (homOfLE (hi'i''.trans hi''j₀)).op ≫ φ' ≫ F.map (homOfLE hkk'').op := by
    rw [map_homOfLE_trans F₀ hii'' hi''j₀, map_homOfLE_trans F₀ hi'i'' hi''j₀,
      Category.assoc, Category.assoc]; exact hj₀eq
  obtain ⟨r₀, hr₀⟩ := hm j₀ (hii''.trans hi''j₀)
  refine ⟨F.map (homOfLE (hj₁k'₀.trans hk'₀k')).op ≫ ψ ≫ r₀ ≫
      F₀.map (homOfLE (hi'i''.trans hi''j₀)).op ≫ φ', ?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← hsq,
    ← Category.assoc r₀, hr₀, hbridge]

section MovabilityProps
variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type (max u v)} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Uniqueness direction for $G$-movability (arbitrary index universe `w`)**. -/
theorem IsEquivariantMovable.isEquivariantMovableSystem_of_isAssociatedInverseSystem
    (hX : IsEquivariantMovable.{u, v} G X) {Λ : Type w} [Preorder Λ] [IsDirectedOrder Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ (F.obj (op k)).obj}
    (hF : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ F p) : IsEquivariantMovableSystem F :=
  have ⟨_, _, _, _, _, _, hF₀, hMov₀⟩ := hX
  isEquivariantMovableSystem_of_iso_systems hF₀ hMov₀ hF

/-- **Invariance of $G$-movability (`Λ : Type (max u v)`)**. -/
theorem IsEquivariantMovable.iff_isEquivariantMovableSystem_of_isAssociatedInverseSystem
    {Λ : Type (max u v)} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ (F.obj (op k)).obj}
    (hF : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ F p) :
    IsEquivariantMovable.{u, v} G X ↔ IsEquivariantMovableSystem F :=
  ⟨fun hX ↦ hX.isEquivariantMovableSystem_of_isAssociatedInverseSystem hF,
    fun hMov ↦ ⟨Λ, ‹_›, ‹_›, ‹_›, F, p, hF, hMov⟩⟩

private structure PreorderLift.{w₀} (Λ : Type) : Type w₀ where down : Λ

private instance instPreorderLift (Λ : Type) [Preorder Λ] : Preorder (PreorderLift.{w} Λ) :=
  Preorder.lift PreorderLift.down

/-- **Invariance of $G$-movability (`Λ : Type`, including `ℕ`)**. -/
theorem IsEquivariantMovable.iff_isEquivariantMovableSystem_of_typeZero
    {Λ : Type} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ]
    {F : Λᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : Λ, (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ (F.obj (op k)).obj}
    (hF : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ F p) :
    IsEquivariantMovable.{u, v} G X ↔ IsEquivariantMovableSystem F := by
  refine ⟨fun hX ↦ hX.isEquivariantMovableSystem_of_isAssociatedInverseSystem hF, fun hMov ↦ ?_⟩
  let _ : IsDirectedOrder (PreorderLift.{max u v} Λ) :=
    ⟨fun a b ↦ let ⟨c, hc₁, hc₂⟩ := exists_ge_ge a.down b.down; ⟨⟨c⟩, hc₁, hc₂⟩⟩
  let _ : Nonempty (PreorderLift.{max u v} Λ) := ⟨⟨Classical.arbitrary Λ⟩⟩
  let liftOp : (PreorderLift.{max u v} Λ)ᵒᵖ ⥤ Λᵒᵖ :=
    { obj := fun k ↦ op k.unop.down
      map := fun {a b} f ↦
        let h : b.unop.down ≤ a.unop.down := leOfHom (X := PreorderLift.{max u v} Λ) f.unop
        (homOfLE h).op }
  refine ⟨PreorderLift.{max u v} Λ, inferInstance, inferInstance, inferInstance,
    liftOp ⋙ F, fun k ↦ p k.down, ⟨fun _ _ h ↦ hF.1 h, fun Q f ↦ ?_, fun k Q fk gk heq ↦ ?_⟩,
    fun k ↦ ?_⟩
  · obtain ⟨n, fn, hfn⟩ := hF.2.1 Q f; exact ⟨⟨n⟩, fn, hfn⟩
  · obtain ⟨n, hkn, hn⟩ := hF.2.2 k.down Q fk gk heq; exact ⟨⟨n⟩, hkn, hn⟩
  · obtain ⟨k', hk', H⟩ := hMov k.down; exact ⟨⟨k'⟩, hk', fun k'' hk'' ↦ H k''.down hk''⟩

/-- Specialization of `iff_isEquivariantMovableSystem_of_typeZero` to `ℕ`-indexed towers. -/
theorem IsEquivariantMovable.iff_isEquivariantMovableSystem_nat
    {F : ℕᵒᵖ ⥤ PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G}
    {p : ∀ k : ℕ, (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ (F.obj (op k)).obj}
    (hF : PaperLib.CategoryTheory.IsAssociatedInverseSystem
      (PaperLib.CategoryTheory.isEquivariantANRObjectProperty.{u, v} G)
      ⟨PaperLib.MulAction.TopGSpace.of G X⟩ F p) :
    IsEquivariantMovable.{u, v} G X ↔ IsEquivariantMovableSystem F :=
  IsEquivariantMovable.iff_isEquivariantMovableSystem_of_typeZero hF

/-- Every $G$-ANR space is $G$-movable. -/
theorem IsEquivariantMovable.of_equivariantANR {P : Type (max u v)} [TopologicalSpace P]
    [MulAction G P] [ContinuousSMul G P] (hP : PaperLib.TopologicalSpace.IsEquivariantANR G P) :
    IsEquivariantMovable.{u, v} G P := by
  let A : PaperLib.CategoryTheory.EquivariantANRCat.{u, v} G := EquivariantANRCat.of P hP
  exact (IsEquivariantMovable.iff_isEquivariantMovableSystem_nat
    (EquivariantANRCat.isAssociatedInverseSystem_constSeq A)).mpr fun k ↦
    ⟨k, le_rfl, fun _ _ ↦ ⟨𝟙 A, Category.id_comp _⟩⟩

/-- Equivariant movability is invariant under equivariant shape isomorphisms. -/
theorem IsEquivariantMovable.of_iso {Y : Type (max u v)} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y]
    (e : EquivariantShapeCat.of ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ≅
      EquivariantShapeCat.of ⟨PaperLib.MulAction.TopGSpace.of G Y⟩)
    (hX : IsEquivariantMovable.{u, v} G X) : IsEquivariantMovable.{u, v} G Y := by
  obtain ⟨Λ, _, _, _, F, p, hFp, hMov⟩ := hX
  let q : ∀ k : Λ, (⟨PaperLib.MulAction.TopGSpace.of G Y⟩ :
      PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ (F.obj (op k)).obj :=
    fun k ↦ e.inv.toNatTrans.app (F.obj (op k)) (p k)
  refine ⟨Λ, ‹_›, ‹_›, ‹_›, F, q, ⟨fun k₁ k₂ h ↦ ?_, fun Q g ↦ ?_, fun k Q fk gk heq ↦ ?_⟩, hMov⟩
  · exact (types_congr_hom (e.inv.toNatTrans.naturality (F.map (homOfLE h).op))
      (p k₂)).symm.trans (congrArg (e.inv.toNatTrans.app (F.obj (op k₁))) (hFp.1 h))
  · obtain ⟨k, fk, hfk⟩ := hFp.2.1 Q (e.hom.toNatTrans.app Q g)
    have hlr : e.inv.toNatTrans.app Q (e.hom.toNatTrans.app Q g) = g :=
      congrArg (fun γ ↦ EquivariantShapeCat.Hom.toNatTrans γ |>.app Q g) e.inv_hom_id
    exact ⟨k, fk, (types_congr_hom (e.inv.toNatTrans.naturality fk) (p k)).symm.trans
      ((congrArg (e.inv.toNatTrans.app Q) hfk).trans hlr)⟩
  · have hinv : e.inv.toNatTrans.app Q (p k ≫ fk.hom) = e.inv.toNatTrans.app Q (p k ≫ gk.hom) :=
      (types_congr_hom (e.inv.toNatTrans.naturality fk) (p k)).trans
        (heq.trans (types_congr_hom (e.inv.toNatTrans.naturality gk) (p k)).symm)
    have hl (f₀ : (⟨PaperLib.MulAction.TopGSpace.of G X⟩ :
        PaperLib.CategoryTheory.EquivariantHomotopyCat.{max u v, v} G) ⟶ Q.obj) :
        e.hom.toNatTrans.app Q (e.inv.toNatTrans.app Q f₀) = f₀ :=
      congrArg (fun γ ↦ EquivariantShapeCat.Hom.toNatTrans γ |>.app Q f₀) e.hom_inv_id
    exact hFp.2.2 k Q fk gk ((hl _).symm.trans ((congrArg (e.hom.toNatTrans.app Q) hinv).trans
      (hl _)))

/-- Equivariant shape isomorphisms preserve `IsEquivariantMovable` in both directions. -/
theorem IsEquivariantMovable.iff_of_iso {Y : Type (max u v)} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y]
    (e : EquivariantShapeCat.of ⟨PaperLib.MulAction.TopGSpace.of G X⟩ ≅
      EquivariantShapeCat.of ⟨PaperLib.MulAction.TopGSpace.of G Y⟩) :
    IsEquivariantMovable.{u, v} G X ↔ IsEquivariantMovable.{u, v} G Y :=
  ⟨IsEquivariantMovable.of_iso e, IsEquivariantMovable.of_iso e.symm⟩

end MovabilityProps

end PaperLib.TopologicalSpace

/-! ### 6. Weak Equivariant Shape Comparability and Concrete Witnesses -/

namespace PaperLib.CategoryTheory.EquivariantShapeCat

section WeakCmp
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Two objects in `EquivariantShapeCat G` are weakly comparable if shape morphisms exist in both
directions. -/
def IsWeaklyComparable (X Y : EquivariantShapeCat.{u, v} G) : Prop :=
  Nonempty (X ⟶ Y) ∧ Nonempty (Y ⟶ X)

theorem isWeaklyComparable_def (X Y : EquivariantShapeCat.{u, v} G) :
    IsWeaklyComparable X Y = (Nonempty (X ⟶ Y) ∧ Nonempty (Y ⟶ X)) := by rfl

@[simp, grind =] theorem isWeaklyComparable_iff (X Y : EquivariantShapeCat.{u, v} G) :
    IsWeaklyComparable X Y ↔ Nonempty (X ⟶ Y) ∧ Nonempty (Y ⟶ X) := by exact Iff.rfl

@[refl] theorem IsWeaklyComparable.refl (X : EquivariantShapeCat.{u, v} G) :
    IsWeaklyComparable X X := ⟨⟨𝟙 X⟩, ⟨𝟙 X⟩⟩

@[symm] theorem IsWeaklyComparable.symm {X Y : EquivariantShapeCat.{u, v} G}
    (h : IsWeaklyComparable X Y) : IsWeaklyComparable Y X := ⟨h.2, h.1⟩

@[trans] theorem IsWeaklyComparable.trans {X Y Z : EquivariantShapeCat.{u, v} G}
    (hXY : IsWeaklyComparable X Y) (hYZ : IsWeaklyComparable Y Z) :
    IsWeaklyComparable X Z := ⟨⟨hXY.1.some ≫ hYZ.1.some⟩, ⟨hYZ.2.some ≫ hXY.2.some⟩⟩

theorem isWeaklyComparable_of_iso {X Y : EquivariantShapeCat.{u, v} G} (e : X ≅ Y) :
    IsWeaklyComparable X Y := ⟨⟨e.hom⟩, ⟨e.inv⟩⟩

end WeakCmp

end PaperLib.CategoryTheory.EquivariantShapeCat

namespace PaperLib.TopologicalSpace

open PaperLib.CategoryTheory

/-- Cross-universe weak equivariant shape comparability. -/
def IsWeaklyEquivShapeComparable.{u₁, u₂, v₀} (G : Type v₀) (X : Type u₁) (Y : Type u₂)
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y] : Prop :=
  Nonempty (EquivariantShapeCat.of.{max u₁ u₂, v₀} ⟨MulAction.TopGSpace.ulift.{max u₂ v₀} G X⟩ ⟶
      EquivariantShapeCat.of.{max u₁ u₂, v₀} ⟨MulAction.TopGSpace.ulift.{max u₁ v₀} G Y⟩) ∧
    Nonempty (EquivariantShapeCat.of.{max u₁ u₂, v₀} ⟨MulAction.TopGSpace.ulift.{max u₁ v₀} G Y⟩ ⟶
      EquivariantShapeCat.of.{max u₁ u₂, v₀} ⟨MulAction.TopGSpace.ulift.{max u₂ v₀} G X⟩)

theorem isWeaklyEquivShapeComparable_def (G : Type v) (X : Type u) (Y : Type w)
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y] :
    IsWeaklyEquivShapeComparable G X Y =
      (Nonempty (EquivariantShapeCat.of.{max u w, v} ⟨MulAction.TopGSpace.ulift.{max w v} G X⟩ ⟶
          EquivariantShapeCat.of.{max u w, v} ⟨MulAction.TopGSpace.ulift.{max u v} G Y⟩) ∧
        Nonempty (EquivariantShapeCat.of.{max u w, v} ⟨MulAction.TopGSpace.ulift.{max u v} G Y⟩ ⟶
          EquivariantShapeCat.of.{max u w, v}
            ⟨MulAction.TopGSpace.ulift.{max w v} G X⟩)) := by rfl

/-- In `Type (max u v)`, `IsWeaklyEquivShapeComparable G X Y` reduces to
`EquivariantShapeCat.IsWeaklyComparable` without universe lifting. -/
theorem isWeaklyEquivShapeComparable_iff {G : Type v} {X Y : Type (max u v)}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y] :
    IsWeaklyEquivShapeComparable G X Y ↔
      EquivariantShapeCat.IsWeaklyComparable
        (EquivariantShapeCat.of.{u, v} ⟨PaperLib.MulAction.TopGSpace.of G X⟩)
        (EquivariantShapeCat.of.{u, v} ⟨PaperLib.MulAction.TopGSpace.of G Y⟩) := by
  let eX := EquivariantShapeCat.isoOfEquivariantHomeomorph.{max u v, v}
    (MulAction.TopGSpace.equivariantHomeomorphULift.{max (max u v) v} G X)
  let eY := EquivariantShapeCat.isoOfEquivariantHomeomorph.{max u v, v}
    (MulAction.TopGSpace.equivariantHomeomorphULift.{max (max u v) v} G Y)
  refine ⟨fun ⟨⟨α⟩, ⟨β⟩⟩ ↦ ⟨⟨⟨(eX.hom ≫ α ≫ eY.inv).toNatTrans⟩⟩,
      ⟨⟨(eY.hom ≫ β ≫ eX.inv).toNatTrans⟩⟩⟩,
    fun ⟨⟨α⟩, ⟨β⟩⟩ ↦ ⟨⟨eX.inv ≫ ⟨α.toNatTrans⟩ ≫ eY.hom⟩,
      ⟨eY.inv ≫ ⟨β.toNatTrans⟩ ≫ eX.hom⟩⟩⟩

@[refl] theorem IsWeaklyEquivShapeComparable.refl (G : Type v) (X : Type u)
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    IsWeaklyEquivShapeComparable G X X := ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩

@[symm] theorem IsWeaklyEquivShapeComparable.symm {G : Type v} {X : Type u} {Y : Type w}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    (h : IsWeaklyEquivShapeComparable G X Y) : IsWeaklyEquivShapeComparable G Y X := ⟨h.2, h.1⟩

@[trans] theorem IsWeaklyEquivShapeComparable.trans {G : Type v} {X Y Z : Type u}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z] [ContinuousSMul G X] [ContinuousSMul G Y]
    [ContinuousSMul G Z] (hXY : IsWeaklyEquivShapeComparable G X Y)
    (hYZ : IsWeaklyEquivShapeComparable G Y Z) : IsWeaklyEquivShapeComparable G X Z :=
  ⟨⟨hXY.1.some ≫ hYZ.1.some⟩, ⟨hYZ.2.some ≫ hXY.2.some⟩⟩

end PaperLib.TopologicalSpace

namespace PaperLib.CategoryTheory.EquivariantShapeCat

/-- There is no `Circle`-equivariant shape morphism `PUnit → Circle`. -/
theorem isEmpty_punit_hom_circle :
    IsEmpty (of.{0, 0} ⟨PaperLib.MulAction.TopGSpace.punit Circle⟩ ⟶
      of.{0, 0} ⟨PaperLib.MulAction.TopGSpace.of Circle Circle⟩) := by
  refine ⟨fun α ↦ ?_⟩
  obtain ⟨f, _⟩ := exists_homOfEquivariantMap_eq_of_isEquivariantANR
    (X := ⟨PaperLib.MulAction.TopGSpace.punit Circle⟩)
    PaperLib.TopologicalSpace.isEquivariantANR_circle_self α
  have hfix : ∀ g : Circle, g • f PUnit.unit = f PUnit.unit := fun g ↦ by
    rw [← f.map_smul g (PUnit.unit : PaperLib.MulAction.TopGSpace.punit Circle)]; rfl
  have : Nontrivial Circle :=
    ⟨⟨1, -1, fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv⟩⟩
  obtain ⟨g, hg⟩ := isFixedPointFreeAction_self Circle (f PUnit.unit)
  exact hg (hfix g)

/-- **Domain-authentic non-equivalence witness**: `Circle` and `PUnit` are not isomorphic in
`EquivariantShapeCat Circle`. -/
theorem isEmpty_circle_iso_punit :
    IsEmpty (of.{0, 0} ⟨PaperLib.MulAction.TopGSpace.of Circle Circle⟩ ≅
      of.{0, 0} ⟨PaperLib.MulAction.TopGSpace.punit Circle⟩) :=
  ⟨fun e ↦ isEmpty_punit_hom_circle.false e.inv⟩

/-- `Circle` and `PUnit` (with trivial `Circle`-action) are not weakly `Circle`-shape comparable.
-/
theorem not_isWeaklyEquivShapeComparable_circle_punit :
    ¬ TopologicalSpace.IsWeaklyEquivShapeComparable Circle Circle
      (PaperLib.MulAction.TopGSpace.punit Circle) := by
  intro h; rw [TopologicalSpace.isWeaklyEquivShapeComparable_iff.{0, 0}] at h
  exact isEmpty_punit_hom_circle.false h.2.some

/-- **Domain-authentic movability witness**: `Circle` is `Circle`-movable. -/
theorem isEquivariantMovable_circle :
    TopologicalSpace.IsEquivariantMovable.{0, 0} Circle Circle :=
  TopologicalSpace.IsEquivariantMovable.of_equivariantANR
    PaperLib.TopologicalSpace.isEquivariantANR_circle_self

end PaperLib.CategoryTheory.EquivariantShapeCat

end
