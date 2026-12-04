module

public import PaperLib.Geometry.Diffeology.Algebra
public import PaperLib.Geometry.Manifold.LieGroupoid.Morphism
public import TauCeti.Geometry.Diffeology.Manifold

/-!
# Diffeological Groupoids, Morphisms, Vertex Groups, and Smooth Manifold Bridges

This module develops the theory of **diffeological groupoids**, their smooth morphisms and natural
transformations, vertex diffeological automorphism groups, and the faithful bridge from Lie
groupoids to diffeological groupoids, following Iglesias-Zemmour (*Diffeology*, AMS, 2013, §8.3)
and Baez--Hoffnung (*Convenient Categories of Smooth Spaces*, 2011):

1. **Diffeological groupoids** (`Diffeology.DiffeologicalGroupoid`): groupoids `X₁ ⇉ X₀` over
   diffeological spaces `X₀` and `X₁` with smooth source `src`, target `tgt`, unit `unit`,
   inversion `inv`, and partial multiplication `mul` smooth on the composable subspace
   `{q : X₁ × X₁ // src q.1 = tgt q.2}` with its induced subspace diffeology.
2. **Derived groupoid laws, self-diffeomorphism of inversion, and vertex diffeological groups**:
   derived cancellation and inversion laws (`mul_left_cancel`, `mul_right_cancel`, `inv_inv`,
   `inv_unit`, `inv_mul`), the involutive arrow diffeomorphism `invDDiffeomorph : X₁ ≃ᵈ X₁`,
   `toCategoryGroupoid : CategoryTheory.Groupoid X₀`, and vertex automorphism groups `AutGroup x`
   equipped with `Group` and `IsDiffeologicalGroup` instances under the subspace diffeology.
3. **Smooth morphisms and smooth natural transformations** (`DiffeologicalGroupoid.Morphism`,
   `DiffeologicalGroupoid.SmoothNatTrans`): smooth functors, derived inversion preservation
   (`map_inv`), identity and associative composition, and smooth natural transformations with
   vertical groupoid laws (`vcomp`, `inv`, `toHomGroupoid`).
4. **Canonical constructors, manifold bridge, and irrational-torus witness**: discrete (`discrete`),
   pair (`pair`), one-object group and additive-group diffeological groupoids
   (`ofDiffeologicalGroup`, `ofDiffeologicalAddGroup`), the bridge `ofLieGroupoid` and
   `Morphism.ofLieGroupoid` from boundaryless smooth `LieGroupoid`s with compatible diffeologies,
   and a nontrivial non-discrete, non-coarse diffeological groupoid witness on the irrational torus
   `DiffeologicalTorus √2` whose arrow `D`-topology is indiscrete (`dTopology = ⊤`).

## Main declarations

* `Diffeology.DiffeologicalGroupoid`, `Diffeology.DiffeologicalGroupoid.ComposableSubtype`,
  `Diffeology.DiffeologicalGroupoid.dSmooth_mul_comp`,
  `Diffeology.DiffeologicalGroupoid.invDDiffeomorph`,
  `Diffeology.DiffeologicalGroupoid.toCategoryGroupoid`,
  `Diffeology.DiffeologicalGroupoid.AutGroup`,
  `Diffeology.DiffeologicalGroupoid.instGroupAutGroup`,
  `Diffeology.DiffeologicalGroupoid.instIsDiffeologicalGroupAutGroup`.
* `Diffeology.DiffeologicalGroupoid.Morphism`,
  `Diffeology.DiffeologicalGroupoid.Morphism.id`,
  `Diffeology.DiffeologicalGroupoid.Morphism.comp`,
  `Diffeology.DiffeologicalGroupoid.Morphism.map_inv`,
  `Diffeology.DiffeologicalGroupoid.SmoothNatTrans`,
  `Diffeology.DiffeologicalGroupoid.toHomGroupoid`.
* `Diffeology.DiffeologicalGroupoid.discrete`, `Diffeology.DiffeologicalGroupoid.pair`,
  `Diffeology.DiffeologicalGroupoid.ofDiffeologicalGroup`,
  `Diffeology.DiffeologicalGroupoid.ofDiffeologicalAddGroup`,
  `Diffeology.DiffeologicalGroupoid.ofLieGroupoid`,
  `Diffeology.DiffeologicalGroupoid.Morphism.ofLieGroupoid`,
  `Diffeology.DiffeologicalGroupoid.exists_irrationalTorus_groupoid_witness`.
-/

public section

noncomputable section

open Function Set TauCeti.Diffeology
open scoped ContDiff Manifold Topology

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace Diffeology

/-! ### 1. Diffeological groupoids, derived laws, and vertex diffeological groups -/

/-- A diffeological groupoid `X₁ ⇉ X₀` over diffeological spaces `X₀` (objects) and `X₁` (arrows),
equipped with diffeologically smooth `src`, `tgt`, `unit`, `inv`, and partial multiplication `mul`
smooth on the composable subspace `{q : X₁ × X₁ // src q.1 = tgt q.2}` with its induced subspace
diffeology. -/
structure DiffeologicalGroupoid (X₀ : Type u) (X₁ : Type v)
    [DiffeologicalSpace X₀] [DiffeologicalSpace X₁] where
  /-- Source map `s : X₁ → X₀`. -/
  src : X₁ → X₀
  /-- Target map `t : X₁ → X₀`. -/
  tgt : X₁ → X₀
  /-- Unit map `1 : X₀ → X₁`. -/
  unit : X₀ → X₁
  /-- Inversion map `ι : X₁ → X₁`. -/
  inv : X₁ → X₁
  /-- Partial multiplication `m : X₁ → X₁ → X₁` on composable arrow pairs `src g = tgt h`. -/
  mul : X₁ → X₁ → X₁
  /-- Source of a unit arrow: `src (unit x) = x`. -/
  src_unit (x : X₀) : src (unit x) = x
  /-- Target of a unit arrow: `tgt (unit x) = x`. -/
  tgt_unit (x : X₀) : tgt (unit x) = x
  /-- Source of a composite arrow: `src (mul g h) = src h` when `src g = tgt h`. -/
  src_mul {g h : X₁} (hgh : src g = tgt h) : src (mul g h) = src h
  /-- Target of a composite arrow: `tgt (mul g h) = tgt g` when `src g = tgt h`. -/
  tgt_mul {g h : X₁} (hgh : src g = tgt h) : tgt (mul g h) = tgt g
  /-- Right unit law: `mul g (unit (src g)) = g`. -/
  mul_unit_right (g : X₁) : mul g (unit (src g)) = g
  /-- Left unit law: `mul (unit (tgt g)) g = g`. -/
  mul_unit_left (g : X₁) : mul (unit (tgt g)) g = g
  /-- Associativity of partial multiplication on composable triples. -/
  mul_assoc {g h k : X₁} (hgh : src g = tgt h) (hhk : src h = tgt k) :
    mul (mul g h) k = mul g (mul h k)
  /-- Source of an inverse arrow: `src (inv g) = tgt g`. -/
  src_inv (g : X₁) : src (inv g) = tgt g
  /-- Target of an inverse arrow: `tgt (inv g) = src g`. -/
  tgt_inv (g : X₁) : tgt (inv g) = src g
  /-- Right inverse law: `mul g (inv g) = unit (tgt g)`. -/
  mul_inv_right (g : X₁) : mul g (inv g) = unit (tgt g)
  /-- Left inverse law: `mul (inv g) g = unit (src g)`. -/
  mul_inv_left (g : X₁) : mul (inv g) g = unit (src g)
  /-- Diffeological smoothness of `src`. -/
  dSmooth_src : DSmooth src
  /-- Diffeological smoothness of `tgt`. -/
  dSmooth_tgt : DSmooth tgt
  /-- Diffeological smoothness of `unit`. -/
  dSmooth_unit : DSmooth unit
  /-- Diffeological smoothness of `inv`. -/
  dSmooth_inv : DSmooth inv
  /-- Diffeological smoothness of `mul` on the composable subspace `{q // src q.1 = tgt q.2}`. -/
  dSmooth_mul : DSmooth (fun p : {q : X₁ × X₁ // src q.1 = tgt q.2} ↦ mul p.1.1 p.1.2)

attribute [simp] DiffeologicalGroupoid.src_unit DiffeologicalGroupoid.tgt_unit
  DiffeologicalGroupoid.src_mul DiffeologicalGroupoid.tgt_mul
  DiffeologicalGroupoid.mul_unit_right DiffeologicalGroupoid.mul_unit_left
  DiffeologicalGroupoid.src_inv DiffeologicalGroupoid.tgt_inv
  DiffeologicalGroupoid.mul_inv_right DiffeologicalGroupoid.mul_inv_left

namespace DiffeologicalGroupoid

section BasicTheory

variable {X₀ : Type u} {X₁ : Type v} [DiffeologicalSpace X₀] [DiffeologicalSpace X₁]
  (DG : DiffeologicalGroupoid X₀ X₁)

/-- Subtype of composable arrow pairs `{(g, h) ∈ X₁ × X₁ | src g = tgt h}` carrying the canonical
subspace diffeology. -/
def ComposableSubtype : Type v := {q : X₁ × X₁ // DG.src q.1 = DG.tgt q.2}

/-- Pointwise composite of two diffeologically smooth maps `f, g : Z → X₁` satisfying
`src (f z) = tgt (g z)` is diffeologically smooth. -/
theorem dSmooth_mul_comp {Z : Type*} [DiffeologicalSpace Z] {f g : Z → X₁}
    (hf : DSmooth f) (hg : DSmooth g) (hcomp : ∀ z : Z, DG.src (f z) = DG.tgt (g z)) :
    DSmooth (fun z : Z ↦ DG.mul (f z) (g z)) :=
  DG.dSmooth_mul.comp ((hf.prodMk hg).subtype_mk hcomp)

/-- Injectivity of the unit map `unit : X₀ → X₁`. -/
theorem unit_injective : Injective DG.unit := fun _ _ h ↦ by
  simpa using congrArg DG.src h

/-- Surjectivity of the source map `src : X₁ → X₀`. -/
theorem src_surjective : Surjective DG.src := fun x ↦ ⟨DG.unit x, DG.src_unit x⟩

/-- Surjectivity of the target map `tgt : X₁ → X₀`. -/
theorem tgt_surjective : Surjective DG.tgt := fun x ↦ ⟨DG.unit x, DG.tgt_unit x⟩

/-- Left cancellation for composable arrows in a diffeological groupoid. -/
theorem mul_left_cancel {g h₁ h₂ : X₁} (hgh₁ : DG.src g = DG.tgt h₁)
    (hgh₂ : DG.src g = DG.tgt h₂) (heq : DG.mul g h₁ = DG.mul g h₂) : h₁ = h₂ := by
  have h1 : DG.mul (DG.inv g) (DG.mul g h₁) = DG.mul (DG.inv g) (DG.mul g h₂) :=
    congrArg (DG.mul (DG.inv g)) heq
  rw [← DG.mul_assoc (by simp) hgh₁, ← DG.mul_assoc (by simp) hgh₂,
    DG.mul_inv_left, hgh₁, DG.mul_unit_left, ← hgh₁, hgh₂, DG.mul_unit_left] at h1
  exact h1

/-- Right cancellation for composable arrows in a diffeological groupoid. -/
theorem mul_right_cancel {g₁ g₂ h : X₁} (hg₁h : DG.src g₁ = DG.tgt h)
    (hg₂h : DG.src g₂ = DG.tgt h) (heq : DG.mul g₁ h = DG.mul g₂ h) : g₁ = g₂ := by
  have h1 : DG.mul (DG.mul g₁ h) (DG.inv h) = DG.mul (DG.mul g₂ h) (DG.inv h) :=
    congrArg (fun x ↦ DG.mul x (DG.inv h)) heq
  rw [DG.mul_assoc hg₁h (by simp), DG.mul_assoc hg₂h (by simp),
    DG.mul_inv_right, ← hg₁h, DG.mul_unit_right, hg₁h, ← hg₂h, DG.mul_unit_right] at h1
  exact h1

/-- Involution identity `inv (inv g) = g`. -/
@[simp]
theorem inv_inv (g : X₁) : DG.inv (DG.inv g) = g := by
  refine DG.mul_left_cancel (g := DG.inv g) (by simp) (by simp) ?_
  rw [DG.mul_inv_right, DG.mul_inv_left, DG.tgt_inv]

/-- Inversion fixes unit arrows: `inv (unit x) = unit x`. -/
@[simp]
theorem inv_unit (x : X₀) : DG.inv (DG.unit x) = DG.unit x := by
  refine DG.mul_left_cancel (g := DG.unit x) (by simp) (by simp) ?_
  have h1 : DG.mul (DG.unit x) (DG.inv (DG.unit x)) = DG.unit x := by
    rw [DG.mul_inv_right, DG.tgt_unit]
  have h2 : DG.mul (DG.unit x) (DG.unit x) = DG.unit x := by
    simpa using DG.mul_unit_right (DG.unit x)
  exact h1.trans h2.symm

/-- Anti-multiplicativity of inversion on composable pairs:
`inv (mul g h) = mul (inv h) (inv g)` when `src g = tgt h`. -/
theorem inv_mul {g h : X₁} (hgh : DG.src g = DG.tgt h) :
    DG.inv (DG.mul g h) = DG.mul (DG.inv h) (DG.inv g) := by
  have hc1 : DG.src (DG.inv h) = DG.tgt (DG.inv g) := by rw [DG.src_inv, DG.tgt_inv, hgh]
  have hc2 : DG.src h = DG.tgt (DG.mul (DG.inv h) (DG.inv g)) := by
    rw [DG.tgt_mul hc1, DG.tgt_inv]
  have hc3 : DG.src (DG.mul g h) = DG.tgt (DG.mul (DG.inv h) (DG.inv g)) := by
    rw [DG.src_mul hgh, hc2]
  refine DG.mul_left_cancel (g := DG.mul g h) (by simp [hgh]) hc3 ?_
  rw [DG.mul_inv_right, DG.tgt_mul hgh]
  calc
    DG.unit (DG.tgt g) = DG.mul g (DG.inv g) := (DG.mul_inv_right g).symm
    _ = DG.mul g (DG.mul (DG.unit (DG.tgt (DG.inv g))) (DG.inv g)) := by rw [DG.mul_unit_left]
    _ = DG.mul g (DG.mul (DG.unit (DG.tgt h)) (DG.inv g)) := by rw [DG.tgt_inv, hgh]
    _ = DG.mul g (DG.mul (DG.mul h (DG.inv h)) (DG.inv g)) := by rw [DG.mul_inv_right]
    _ = DG.mul g (DG.mul h (DG.mul (DG.inv h) (DG.inv g))) := by
        rw [DG.mul_assoc (by simp) (by simp [hgh])]
    _ = DG.mul (DG.mul g h) (DG.mul (DG.inv h) (DG.inv g)) := (DG.mul_assoc hgh hc2).symm

/-- Groupoid inversion `inv : X₁ → X₁` packaged as an involutive diffeomorphism `X₁ ≃ᵈ X₁`. -/
def invDDiffeomorph : X₁ ≃ᵈ X₁ where
  toFun := DG.inv
  invFun := DG.inv
  left_inv := DG.inv_inv
  right_inv := DG.inv_inv
  dSmooth_toFun := DG.dSmooth_inv
  dSmooth_invFun := DG.dSmooth_inv

@[simp]
theorem invDDiffeomorph_apply (g : X₁) : DG.invDDiffeomorph g = DG.inv g := by rfl

/-- Underlying `CategoryTheory.Groupoid X₀` of a diffeological groupoid `DG`. -/
@[instance_reducible]
def toCategoryGroupoid : CategoryTheory.Groupoid X₀ where
  Hom x y := {g : X₁ // DG.src g = x ∧ DG.tgt g = y}
  id x := ⟨DG.unit x, DG.src_unit x, DG.tgt_unit x⟩
  comp f k := ⟨DG.mul k.1 f.1,
    by rw [DG.src_mul (k.2.1.trans f.2.2.symm), f.2.1],
    by rw [DG.tgt_mul (k.2.1.trans f.2.2.symm), k.2.2]⟩
  id_comp f := Subtype.ext (by
    change DG.mul f.1 (DG.unit _) = f.1
    have hs : DG.unit (DG.src f.1) = DG.unit _ := congrArg DG.unit f.2.1
    rw [← hs, DG.mul_unit_right])
  comp_id f := Subtype.ext (by
    change DG.mul (DG.unit _) f.1 = f.1
    have ht : DG.unit (DG.tgt f.1) = DG.unit _ := congrArg DG.unit f.2.2
    rw [← ht, DG.mul_unit_left])
  assoc f k l := Subtype.ext (
    (DG.mul_assoc (l.2.1.trans k.2.2.symm) (k.2.1.trans f.2.2.symm)).symm)
  inv f := ⟨DG.inv f.1, by simp [f.2.2], by simp [f.2.1]⟩
  inv_comp f := Subtype.ext (by
    change DG.mul f.1 (DG.inv f.1) = DG.unit _
    rw [DG.mul_inv_right, f.2.2])
  comp_inv f := Subtype.ext (by
    change DG.mul (DG.inv f.1) f.1 = DG.unit _
    rw [DG.mul_inv_left, f.2.1])

/-- The vertex automorphism group `{g : X₁ // src g = x ∧ tgt g = x}` at an object `x : X₀`. -/
abbrev AutGroup (x : X₀) : Type v := {g : X₁ // DG.src g = x ∧ DG.tgt g = x}

/-- Group structure on the vertex automorphism space `DG.AutGroup x`. -/
instance instGroupAutGroup (x : X₀) : Group (DG.AutGroup x) where
  one := ⟨DG.unit x, DG.src_unit x, DG.tgt_unit x⟩
  mul a b := ⟨DG.mul a.1 b.1,
    by rw [DG.src_mul (a.2.1.trans b.2.2.symm), b.2.1],
    by rw [DG.tgt_mul (a.2.1.trans b.2.2.symm), a.2.2]⟩
  inv a := ⟨DG.inv a.1, by rw [DG.src_inv, a.2.2], by rw [DG.tgt_inv, a.2.1]⟩
  mul_assoc a b c := Subtype.ext (DG.mul_assoc (a.2.1.trans b.2.2.symm) (b.2.1.trans c.2.2.symm))
  one_mul a := Subtype.ext (by
    change DG.mul (DG.unit x) a.1 = a.1
    have ht : DG.unit (DG.tgt a.1) = DG.unit x := congrArg DG.unit a.2.2
    rw [← ht, DG.mul_unit_left])
  mul_one a := Subtype.ext (by
    change DG.mul a.1 (DG.unit x) = a.1
    have hs : DG.unit (DG.src a.1) = DG.unit x := congrArg DG.unit a.2.1
    rw [← hs, DG.mul_unit_right])
  inv_mul_cancel a := Subtype.ext (by
    change DG.mul (DG.inv a.1) a.1 = DG.unit x
    rw [DG.mul_inv_left, a.2.1])

/-- Every vertex automorphism group `DG.AutGroup x` of a diffeological groupoid is a diffeological
group under the subspace diffeology. -/
instance instIsDiffeologicalGroupAutGroup (x : X₀) : IsDiffeologicalGroup (DG.AutGroup x) where
  dSmooth_mul := by
    have hmul : DSmooth (fun p : DG.AutGroup x × DG.AutGroup x ↦ DG.mul p.1.1 p.2.1) :=
      DG.dSmooth_mul_comp (dSmooth_subtype_val.comp dSmooth_fst)
        (dSmooth_subtype_val.comp dSmooth_snd) fun p ↦ p.1.2.1.trans p.2.2.2.symm
    exact hmul.subtype_mk fun p ↦ (p.1 * p.2).2
  dSmooth_inv :=
    (DG.dSmooth_inv.comp dSmooth_subtype_val).subtype_mk fun a ↦ a⁻¹.2

end BasicTheory

/-! ### 2. Smooth morphisms and natural transformations of diffeological groupoids -/

section Morphisms

variable {X₀ : Type u₁} {X₁ : Type v₁} [DiffeologicalSpace X₀] [DiffeologicalSpace X₁]
  {Y₀ : Type u₂} {Y₁ : Type v₂} [DiffeologicalSpace Y₀] [DiffeologicalSpace Y₁]

/-- A smooth morphism (functor) between diffeological groupoids `DG₁` and `DG₂`. -/
@[ext]
structure Morphism (DG₁ : DiffeologicalGroupoid X₀ X₁) (DG₂ : DiffeologicalGroupoid Y₀ Y₁) where
  /-- Smooth map on objects `X₀ → Y₀`. -/
  mapObj : X₀ → Y₀
  /-- Smooth map on arrows `X₁ → Y₁`. -/
  mapHom : X₁ → Y₁
  /-- Smoothness of `mapObj`. -/
  dSmooth_mapObj : DSmooth mapObj
  /-- Smoothness of `mapHom`. -/
  dSmooth_mapHom : DSmooth mapHom
  /-- Compatibility with `src`. -/
  map_src (g : X₁) : DG₂.src (mapHom g) = mapObj (DG₁.src g)
  /-- Compatibility with `tgt`. -/
  map_tgt (g : X₁) : DG₂.tgt (mapHom g) = mapObj (DG₁.tgt g)
  /-- Compatibility with `unit`. -/
  map_unit (x : X₀) : mapHom (DG₁.unit x) = DG₂.unit (mapObj x)
  /-- Compatibility with composable multiplication. -/
  map_mul {g h : X₁} (hgh : DG₁.src g = DG₁.tgt h) :
    mapHom (DG₁.mul g h) = DG₂.mul (mapHom g) (mapHom h)

attribute [simp] Morphism.map_src Morphism.map_tgt Morphism.map_unit

namespace Morphism

variable {DG₁ : DiffeologicalGroupoid X₀ X₁} {DG₂ : DiffeologicalGroupoid Y₀ Y₁}

/-- Every smooth morphism of diffeological groupoids commutes with inversion. -/
@[simp]
theorem map_inv (F : DG₁.Morphism DG₂) (g : X₁) :
    F.mapHom (DG₁.inv g) = DG₂.inv (F.mapHom g) := by
  have hc : DG₂.src (F.mapHom g) = DG₂.tgt (F.mapHom (DG₁.inv g)) := by
    rw [F.map_src, F.map_tgt, DG₁.tgt_inv]
  refine DG₂.mul_left_cancel hc (by simp) ?_
  rw [← F.map_mul (by simp), DG₁.mul_inv_right, F.map_unit, DG₂.mul_inv_right, F.map_tgt]

/-- Identity morphism on a diffeological groupoid. -/
def id (DG₁ : DiffeologicalGroupoid X₀ X₁) : DG₁.Morphism DG₁ where
  mapObj := _root_.id
  mapHom := _root_.id
  dSmooth_mapObj := dSmooth_id
  dSmooth_mapHom := dSmooth_id
  map_src _ := rfl
  map_tgt _ := rfl
  map_unit _ := rfl
  map_mul _ := rfl

@[simp]
theorem id_mapObj (DG₁ : DiffeologicalGroupoid X₀ X₁) (x : X₀) :
    (Morphism.id DG₁).mapObj x = x := by rfl

@[simp]
theorem id_mapHom (DG₁ : DiffeologicalGroupoid X₀ X₁) (g : X₁) :
    (Morphism.id DG₁).mapHom g = g := by rfl

/-- Composition of smooth morphisms of diffeological groupoids. -/
def comp {Z₀ : Type u₃} {Z₁ : Type v₃} [DiffeologicalSpace Z₀] [DiffeologicalSpace Z₁]
    {DG₃ : DiffeologicalGroupoid Z₀ Z₁}
    (G : DG₂.Morphism DG₃) (F : DG₁.Morphism DG₂) : DG₁.Morphism DG₃ where
  mapObj x := G.mapObj (F.mapObj x)
  mapHom g := G.mapHom (F.mapHom g)
  dSmooth_mapObj := G.dSmooth_mapObj.comp F.dSmooth_mapObj
  dSmooth_mapHom := G.dSmooth_mapHom.comp F.dSmooth_mapHom
  map_src g := by rw [G.map_src, F.map_src]
  map_tgt g := by rw [G.map_tgt, F.map_tgt]
  map_unit x := by rw [F.map_unit, G.map_unit]
  map_mul {g h} hgh := by
    rw [F.map_mul hgh, G.map_mul (by rw [F.map_src, F.map_tgt, hgh])]

@[simp]
theorem comp_mapObj {Z₀ : Type u₃} {Z₁ : Type v₃} [DiffeologicalSpace Z₀] [DiffeologicalSpace Z₁]
    {DG₃ : DiffeologicalGroupoid Z₀ Z₁}
    (G : DG₂.Morphism DG₃) (F : DG₁.Morphism DG₂) (x : X₀) :
    (G.comp F).mapObj x = G.mapObj (F.mapObj x) := by rfl

@[simp]
theorem comp_mapHom {Z₀ : Type u₃} {Z₁ : Type v₃} [DiffeologicalSpace Z₀] [DiffeologicalSpace Z₁]
    {DG₃ : DiffeologicalGroupoid Z₀ Z₁}
    (G : DG₂.Morphism DG₃) (F : DG₁.Morphism DG₂) (g : X₁) :
    (G.comp F).mapHom g = G.mapHom (F.mapHom g) := by rfl

@[simp]
theorem comp_id (F : DG₁.Morphism DG₂) : F.comp (Morphism.id DG₁) = F := by
  ext <;> rfl

@[simp]
theorem id_comp (F : DG₁.Morphism DG₂) : (Morphism.id DG₂).comp F = F := by
  ext <;> rfl

/-- Associativity of composition of diffeological groupoid morphisms. -/
theorem comp_assoc {Z₀ : Type u₃} {Z₁ : Type v₃} [DiffeologicalSpace Z₀] [DiffeologicalSpace Z₁]
    {W₀ W₁ : Type*} [DiffeologicalSpace W₀] [DiffeologicalSpace W₁]
    {DG₃ : DiffeologicalGroupoid Z₀ Z₁} {DG₄ : DiffeologicalGroupoid W₀ W₁}
    (H : DG₃.Morphism DG₄) (G : DG₂.Morphism DG₃) (F : DG₁.Morphism DG₂) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  ext <;> rfl

end Morphism

/-- A smooth natural transformation `η : F₁ ⇒ F₂` between morphisms `F₁, F₂ : DG₁ → DG₂` of
diffeological groupoids. -/
@[ext]
structure SmoothNatTrans {DG₁ : DiffeologicalGroupoid X₀ X₁} {DG₂ : DiffeologicalGroupoid Y₀ Y₁}
    (F₁ F₂ : DG₁.Morphism DG₂) where
  /-- Smooth component map `X₀ → Y₁`. -/
  app : X₀ → Y₁
  /-- Smoothness of `app`. -/
  dSmooth_app : DSmooth app
  /-- Source condition `src (η x) = F₁ x`. -/
  src_app (x : X₀) : DG₂.src (app x) = F₁.mapObj x
  /-- Target condition `tgt (η x) = F₂ x`. -/
  tgt_app (x : X₀) : DG₂.tgt (app x) = F₂.mapObj x
  /-- Naturality square `mul (F₂ g) (η (src g)) = mul (η (tgt g)) (F₁ g)`. -/
  naturality (g : X₁) :
    DG₂.mul (F₂.mapHom g) (app (DG₁.src g)) = DG₂.mul (app (DG₁.tgt g)) (F₁.mapHom g)

attribute [simp] SmoothNatTrans.src_app SmoothNatTrans.tgt_app

namespace SmoothNatTrans

variable {DG₁ : DiffeologicalGroupoid X₀ X₁} {DG₂ : DiffeologicalGroupoid Y₀ Y₁}

/-- Identity smooth natural transformation `1_F : F ⇒ F`. -/
def id (F : DG₁.Morphism DG₂) : SmoothNatTrans F F where
  app x := DG₂.unit (F.mapObj x)
  dSmooth_app := DG₂.dSmooth_unit.comp F.dSmooth_mapObj
  src_app x := DG₂.src_unit (F.mapObj x)
  tgt_app x := DG₂.tgt_unit (F.mapObj x)
  naturality g := by
    rw [← F.map_src, DG₂.mul_unit_right, ← F.map_tgt, DG₂.mul_unit_left]

@[simp]
theorem id_app (F : DG₁.Morphism DG₂) (x : X₀) :
    (SmoothNatTrans.id F).app x = DG₂.unit (F.mapObj x) := by rfl

/-- Vertical composition `η₂ • η₁` of smooth natural transformations. -/
def vcomp {F₁ F₂ F₃ : DG₁.Morphism DG₂}
    (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) : SmoothNatTrans F₁ F₃ where
  app x := DG₂.mul (η₂.app x) (η₁.app x)
  dSmooth_app := DG₂.dSmooth_mul_comp η₂.dSmooth_app η₁.dSmooth_app fun x ↦ by
    rw [η₂.src_app, η₁.tgt_app]
  src_app x := by rw [DG₂.src_mul (by rw [η₂.src_app, η₁.tgt_app]), η₁.src_app]
  tgt_app x := by rw [DG₂.tgt_mul (by rw [η₂.src_app, η₁.tgt_app]), η₂.tgt_app]
  naturality g := by
    have hc21_s : DG₂.src (η₂.app (DG₁.src g)) = DG₂.tgt (η₁.app (DG₁.src g)) := by
      rw [η₂.src_app, η₁.tgt_app]
    have hc21_t : DG₂.src (η₂.app (DG₁.tgt g)) = DG₂.tgt (η₁.app (DG₁.tgt g)) := by
      rw [η₂.src_app, η₁.tgt_app]
    have hc32 : DG₂.src (F₃.mapHom g) = DG₂.tgt (η₂.app (DG₁.src g)) := by
      rw [F₃.map_src, η₂.tgt_app]
    have hc2_F2 : DG₂.src (η₂.app (DG₁.tgt g)) = DG₂.tgt (F₂.mapHom g) := by
      rw [η₂.src_app, F₂.map_tgt]
    have hcF2_1 : DG₂.src (F₂.mapHom g) = DG₂.tgt (η₁.app (DG₁.src g)) := by
      rw [F₂.map_src, η₁.tgt_app]
    have hc1_F1 : DG₂.src (η₁.app (DG₁.tgt g)) = DG₂.tgt (F₁.mapHom g) := by
      rw [η₁.src_app, F₁.map_tgt]
    rw [← DG₂.mul_assoc hc32 hc21_s, η₂.naturality, DG₂.mul_assoc hc2_F2 hcF2_1,
      η₁.naturality, ← DG₂.mul_assoc hc21_t hc1_F1]

@[simp]
theorem vcomp_app {F₁ F₂ F₃ : DG₁.Morphism DG₂}
    (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) (x : X₀) :
    (η₂.vcomp η₁).app x = DG₂.mul (η₂.app x) (η₁.app x) := by rfl

/-- Pointwise inverse smooth natural transformation `η⁻¹ : F₂ ⇒ F₁`. -/
def inv {F₁ F₂ : DG₁.Morphism DG₂} (η : SmoothNatTrans F₁ F₂) : SmoothNatTrans F₂ F₁ where
  app x := DG₂.inv (η.app x)
  dSmooth_app := DG₂.dSmooth_inv.comp η.dSmooth_app
  src_app x := by rw [DG₂.src_inv, η.tgt_app]
  tgt_app x := by rw [DG₂.tgt_inv, η.src_app]
  naturality g := by
    have hc_left : DG₂.src (η.app (DG₁.tgt g)) =
        DG₂.tgt (DG₂.mul (F₁.mapHom g) (DG₂.inv (η.app (DG₁.src g)))) := by
      rw [DG₂.tgt_mul (by rw [F₁.map_src, DG₂.tgt_inv, η.src_app]), F₁.map_tgt, η.src_app]
    have hc_right : DG₂.src (η.app (DG₁.tgt g)) =
        DG₂.tgt (DG₂.mul (DG₂.inv (η.app (DG₁.tgt g))) (F₂.mapHom g)) := by
      rw [DG₂.tgt_mul (by rw [DG₂.src_inv, η.tgt_app, F₂.map_tgt]), DG₂.tgt_inv]
    refine DG₂.mul_left_cancel hc_left hc_right ?_
    rw [← DG₂.mul_assoc (by rw [η.src_app, F₁.map_tgt])
          (by rw [F₁.map_src, DG₂.tgt_inv, η.src_app]),
        ← η.naturality g,
        DG₂.mul_assoc (by rw [F₂.map_src, η.tgt_app]) (by simp),
        DG₂.mul_inv_right, η.tgt_app, ← F₂.map_src, DG₂.mul_unit_right,
        ← DG₂.mul_assoc (by simp) (by rw [DG₂.src_inv, η.tgt_app, F₂.map_tgt]),
        DG₂.mul_inv_right, η.tgt_app, ← F₂.map_tgt, DG₂.mul_unit_left]

@[simp]
theorem inv_app {F₁ F₂ : DG₁.Morphism DG₂} (η : SmoothNatTrans F₁ F₂) (x : X₀) :
    η.inv.app x = DG₂.inv (η.app x) := by rfl

/-- Associativity of vertical composition of smooth natural transformations. -/
theorem vcomp_assoc {F₁ F₂ F₃ F₄ : DG₁.Morphism DG₂}
    (η₃ : SmoothNatTrans F₃ F₄) (η₂ : SmoothNatTrans F₂ F₃) (η₁ : SmoothNatTrans F₁ F₂) :
    (η₃.vcomp η₂).vcomp η₁ = η₃.vcomp (η₂.vcomp η₁) := by
  ext x
  exact DG₂.mul_assoc (by rw [η₃.src_app, η₂.tgt_app]) (by rw [η₂.src_app, η₁.tgt_app])

@[simp]
theorem id_vcomp {F₁ F₂ : DG₁.Morphism DG₂} (η : SmoothNatTrans F₁ F₂) :
    (SmoothNatTrans.id F₂).vcomp η = η := by
  ext x
  simp only [vcomp_app, id_app, ← η.tgt_app, DG₂.mul_unit_left]

@[simp]
theorem vcomp_id {F₁ F₂ : DG₁.Morphism DG₂} (η : SmoothNatTrans F₁ F₂) :
    η.vcomp (SmoothNatTrans.id F₁) = η := by
  ext x
  simp only [vcomp_app, id_app, ← η.src_app, DG₂.mul_unit_right]

@[simp]
theorem vcomp_inv {F₁ F₂ : DG₁.Morphism DG₂} (η : SmoothNatTrans F₁ F₂) :
    η.vcomp η.inv = SmoothNatTrans.id F₂ := by
  ext x
  simp only [vcomp_app, inv_app, id_app, DG₂.mul_inv_right, η.tgt_app]

@[simp]
theorem inv_vcomp {F₁ F₂ : DG₁.Morphism DG₂} (η : SmoothNatTrans F₁ F₂) :
    η.inv.vcomp η = SmoothNatTrans.id F₁ := by
  ext x
  simp only [vcomp_app, inv_app, id_app, DG₂.mul_inv_left, η.src_app]

end SmoothNatTrans

/-- Smooth morphisms `DG₁ → DG₂` and smooth natural transformations form a
`CategoryTheory.Groupoid`. -/
@[instance_reducible]
def toHomGroupoid (DG₁ : DiffeologicalGroupoid X₀ X₁) (DG₂ : DiffeologicalGroupoid Y₀ Y₁) :
    CategoryTheory.Groupoid (DG₁.Morphism DG₂) where
  Hom F₁ F₂ := SmoothNatTrans F₁ F₂
  id F := SmoothNatTrans.id F
  comp η₁ η₂ := η₂.vcomp η₁
  id_comp η := η.vcomp_id
  comp_id η := η.id_vcomp
  assoc η₁ η₂ η₃ := (η₃.vcomp_assoc η₂ η₁).symm
  inv η := η.inv
  inv_comp η := η.vcomp_inv
  comp_inv η := η.inv_vcomp

end Morphisms

/-! ### 3. Canonical constructors, manifold bridge, and irrational-torus witness -/

section Constructors

/-- Discrete diffeological groupoid `X ⇉ X` on any diffeological space `X`. -/
def discrete (X : Type u) [DiffeologicalSpace X] : DiffeologicalGroupoid X X where
  src x := x
  tgt x := x
  unit x := x
  inv x := x
  mul x _ := x
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul h := h
  tgt_mul _ := rfl
  mul_unit_right _ := rfl
  mul_unit_left _ := rfl
  mul_assoc _ _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right _ := rfl
  mul_inv_left _ := rfl
  dSmooth_src := dSmooth_id
  dSmooth_tgt := dSmooth_id
  dSmooth_unit := dSmooth_id
  dSmooth_inv := dSmooth_id
  dSmooth_mul := dSmooth_fst.comp dSmooth_subtype_val

/-- Pair diffeological groupoid `X × X ⇉ X` on any diffeological space `X`. -/
def pair (X : Type u) [DiffeologicalSpace X] : DiffeologicalGroupoid X (X × X) where
  src p := p.1
  tgt p := p.2
  unit x := (x, x)
  inv p := (p.2, p.1)
  mul p q := (q.1, p.2)
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right _ := rfl
  mul_unit_left _ := rfl
  mul_assoc _ _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right _ := rfl
  mul_inv_left _ := rfl
  dSmooth_src := dSmooth_fst
  dSmooth_tgt := dSmooth_snd
  dSmooth_unit := dSmooth_id.prodMk dSmooth_id
  dSmooth_inv := dSmooth_snd.prodMk dSmooth_fst
  dSmooth_mul :=
    ((dSmooth_fst.comp dSmooth_snd).prodMk (dSmooth_snd.comp dSmooth_fst)).comp
      dSmooth_subtype_val

/-- One-object diffeological groupoid `G ⇉ (Fin 0 → ℝ)` associated to any diffeological
group `G`. -/
def ofDiffeologicalGroup (G : Type u) [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G] :
    DiffeologicalGroupoid (Fin 0 → ℝ) G where
  src _ := 0
  tgt _ := 0
  unit _ := 1
  inv g := g⁻¹
  mul g h := g * h
  src_unit _ := Subsingleton.elim _ _
  tgt_unit _ := Subsingleton.elim _ _
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right := mul_one
  mul_unit_left := one_mul
  mul_assoc _ _ := _root_.mul_assoc _ _ _
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right := mul_inv_cancel
  mul_inv_left := inv_mul_cancel
  dSmooth_src := dSmooth_const
  dSmooth_tgt := dSmooth_const
  dSmooth_unit := dSmooth_const
  dSmooth_inv := Diffeology.dSmooth_inv
  dSmooth_mul := Diffeology.dSmooth_mul.comp dSmooth_subtype_val

/-- One-object diffeological groupoid `A ⇉ (Fin 0 → ℝ)` associated to any diffeological additive
group `A`. -/
def ofDiffeologicalAddGroup (A : Type u) [AddGroup A] [DiffeologicalSpace A]
    [IsDiffeologicalAddGroup A] : DiffeologicalGroupoid (Fin 0 → ℝ) A where
  src _ := 0
  tgt _ := 0
  unit _ := 0
  inv a := -a
  mul a b := a + b
  src_unit _ := Subsingleton.elim _ _
  tgt_unit _ := Subsingleton.elim _ _
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right := add_zero
  mul_unit_left := zero_add
  mul_assoc _ _ := add_assoc _ _ _
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right := add_neg_cancel
  mul_inv_left := neg_add_cancel
  dSmooth_src := dSmooth_const
  dSmooth_tgt := dSmooth_const
  dSmooth_unit := dSmooth_const
  dSmooth_inv := dSmooth_neg
  dSmooth_mul := dSmooth_add.comp dSmooth_subtype_val

/-- Canonical `DiffeologicalGroupoid` induced by any boundaryless smooth real `LieGroupoid` whose
object and arrow manifolds carry manifold-compatible diffeologies (such as `manifoldDiffeology`). -/
def ofLieGroupoid
    {EM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {EG : Type v₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {M : Type u₂} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    [DiffeologicalSpace M] [TauCeti.IsContMDiffCompatible EM M]
    {G : Type v₂} [TopologicalSpace G] [ChartedSpace EG G] [IsManifold 𝓘(ℝ, EG) ∞ G]
    [DiffeologicalSpace G] [TauCeti.IsContMDiffCompatible EG G]
    (LG : LieGroupoid 𝓘(ℝ, EM) 𝓘(ℝ, EG) M G) : DiffeologicalGroupoid M G where
  src := LG.src
  tgt := LG.tgt
  unit := LG.unit
  inv := LG.inv
  mul := LG.mul
  src_unit := LG.src_unit
  tgt_unit := LG.tgt_unit
  src_mul := LG.src_mul
  tgt_mul := LG.tgt_mul
  mul_unit_right := LG.mul_unit_right
  mul_unit_left := LG.mul_unit_left
  mul_assoc := LG.mul_assoc
  src_inv := LG.src_inv
  tgt_inv := LG.tgt_inv
  mul_inv_right := LG.mul_inv_right
  mul_inv_left := LG.mul_inv_left
  dSmooth_src := LG.contMDiff_src.dSmooth
  dSmooth_tgt := LG.contMDiff_tgt.dSmooth
  dSmooth_unit := LG.contMDiff_unit.dSmooth
  dSmooth_inv := LG.contMDiff_inv.dSmooth
  dSmooth_mul := fun _ p hp ↦ by
    have hval := isPlot_prod_iff.mp (isPlot_subtype_iff.mp hp)
    have h1 := TauCeti.isPlot_iff_contMDiff.mp hval.1
    have h2 := TauCeti.isPlot_iff_contMDiff.mp hval.2
    exact TauCeti.isPlot_iff_contMDiff.mpr
      (LG.contMDiffOn_mul.comp_contMDiff (h1.prodMk h2) fun z ↦ (p z).2)

/-- Every smooth `LieGroupoid.Morphism` between boundaryless Lie groupoids with manifold-compatible
diffeologies induces a smooth `DiffeologicalGroupoid.Morphism`. -/
def Morphism.ofLieGroupoid
    {EM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁]
    {EG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
    {M₁ : Type u₂} [TopologicalSpace M₁] [ChartedSpace EM₁ M₁] [IsManifold 𝓘(ℝ, EM₁) ∞ M₁]
    [DiffeologicalSpace M₁] [TauCeti.IsContMDiffCompatible EM₁ M₁]
    {G₁ : Type v₂} [TopologicalSpace G₁] [ChartedSpace EG₁ G₁] [IsManifold 𝓘(ℝ, EG₁) ∞ G₁]
    [DiffeologicalSpace G₁] [TauCeti.IsContMDiffCompatible EG₁ G₁]
    {EM₂ : Type*} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂]
    {EG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace EM₂ M₂] [IsManifold 𝓘(ℝ, EM₂) ∞ M₂]
    [DiffeologicalSpace M₂] [TauCeti.IsContMDiffCompatible EM₂ M₂]
    {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace EG₂ G₂] [IsManifold 𝓘(ℝ, EG₂) ∞ G₂]
    [DiffeologicalSpace G₂] [TauCeti.IsContMDiffCompatible EG₂ G₂]
    {LG₁ : LieGroupoid 𝓘(ℝ, EM₁) 𝓘(ℝ, EG₁) M₁ G₁}
    {LG₂ : LieGroupoid 𝓘(ℝ, EM₂) 𝓘(ℝ, EG₂) M₂ G₂}
    (F : LG₁.Morphism LG₂) : (ofLieGroupoid LG₁).Morphism (ofLieGroupoid LG₂) where
  mapObj := F.mapObj
  mapHom := F.mapHom
  dSmooth_mapObj := F.contMDiff_mapObj.dSmooth
  dSmooth_mapHom := F.contMDiff_mapHom.dSmooth
  map_src := F.map_src
  map_tgt := F.map_tgt
  map_unit := F.map_unit
  map_mul := F.map_mul

/-- Non-manifold witness: the irrational torus `DiffeologicalTorus √2` yields a nontrivial
diffeological groupoid whose arrow diffeology is neither discrete nor coarse, yet whose `D`-topology
is indiscrete (`dTopology = ⊤`), strictly separating diffeological groupoids from Hausdorff Lie
groupoids. -/
theorem exists_irrationalTorus_groupoid_witness :
    ∃ (X₁ : Type) (_ : DiffeologicalSpace X₁)
      (_ : DiffeologicalGroupoid (Fin 0 → ℝ) X₁),
      Nontrivial X₁ ∧ ¬ IsDiscreteDiffeology X₁ ∧ ¬ IsCoarseDiffeology X₁ ∧
      (dTopology : TopologicalSpace X₁) = ⊤ :=
  ⟨DiffeologicalTorus (Real.sqrt 2), inferInstance,
    ofDiffeologicalAddGroup (DiffeologicalTorus (Real.sqrt 2)),
    inferInstance,
    not_isDiscreteDiffeology_diffeologicalTorus (Real.sqrt 2),
    not_isCoarseDiffeology_diffeologicalTorus (Real.sqrt 2),
    (dTopology_diffeologicalTorus_eq_top_iff (Real.sqrt 2)).mpr irrational_sqrt_two⟩

end Constructors

end DiffeologicalGroupoid

end Diffeology
