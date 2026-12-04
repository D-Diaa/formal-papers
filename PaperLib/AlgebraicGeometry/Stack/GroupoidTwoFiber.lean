/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stack.Inertia
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.ConjAct

import Mathlib.Data.ZMod.Basic

/-!
# Classifying Groupoids, Action Groupoids, and 2-Fiber Products

This module develops classifying groupoid functoriality (`SingleObj.mapHom`), action groupoids
$[X/G]$ (`PaperLib.AlgebraicGeometry.ActionGrpd`), conjugation action groupoids $[G/G]$
(`PaperLib.AlgebraicGeometry.conjActionGrpd`) with their canonical equivalence to
`CategoryTheory.InertiaCat (SingleObj G)`, and weak 2-fiber products (iso-comma categories)
$C \times_E^{(2)} D$ (`PaperLib.AlgebraicGeometry.GrpdTwoFiber`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.ActionGrpd`: action groupoid $[X/G]$ of a left action
  $G \curvearrowright X$, with groupoid structure `ActionGrpd.instGroupoid`.
* `PaperLib.AlgebraicGeometry.conjActionGrpd`: conjugation action groupoid $[G/G]$ in `Grpd`.
* `PaperLib.AlgebraicGeometry.conjActionGrpdMap`: induced functor $[H/H] \to [G/G]$ for
  $\varphi : H \to G$.
* `PaperLib.AlgebraicGeometry.classifyingToConjGrpd`: identity-loop functor
  $\mathsf{B}G \to [G/G]$.
* `PaperLib.AlgebraicGeometry.GrpdTwoFiber`: weak 2-fiber product (iso-comma category)
  $C \times_E^{(2)} D$, with groupoid structure `GrpdTwoFiber.instGroupoid`.

## Main results

* `PaperLib.AlgebraicGeometry.singleObjMapHom_faithful`,
  `PaperLib.AlgebraicGeometry.full_singleObjMapHom_iff`,
  `PaperLib.AlgebraicGeometry.not_full_singleObjMapHom_of_ne_top`,
  `PaperLib.AlgebraicGeometry.not_full_singleObjMapHom_bot_zmod2`: faithfulness and fullness
  characterization for subgroup inclusions $\mathsf{B}H \to \mathsf{B}G$.
* `PaperLib.AlgebraicGeometry.conjActionGrpdEquivInertia`: equivalence
  $[G/G] \simeq \mathrm{Inertia}(\mathsf{B}G)$.
* `PaperLib.AlgebraicGeometry.classifyingTwoFiberPointEquivCoset`: equivalence
  $\mathsf{B}H \times_{\mathsf{B}G}^{(2)} \mathrm{pt} \simeq G/H$ as discrete groupoids.
* `PaperLib.AlgebraicGeometry.conjActionTwoFiberPointEquivClassifying`: equivalence
  $[H/H] \times_{[G/G]}^{(2)} \mathsf{B}G \simeq \mathsf{B}H$.

## References

* [M. Olsson, *Algebraic Spaces and Stacks*][olsson2016] (2016), AMS Colloquium Publications 62,
  doi:10.1090/coll/062.
* [S. Mac Lane, *Categories for the Working Mathematician*][maclane1971] (1971), Springer,
  doi:10.1007/978-1-4612-9839-7.
* [G. Laumon and L. Moret-Bailly, *Champs algébriques*][lmb2000] (2000), Springer,
  doi:10.1007/978-3-540-24899-6.

## Tags

classifying groupoid, action groupoid, inertia category, 2-fiber product, iso-comma category
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry

open CategoryTheory

/-! ### 1. Subgroup Functoriality on Classifying Groupoids -/

section ClassifyingGroupoids

/-- For any subgroup $H \le G$, `SingleObj.mapHom H G H.subtype : SingleObj H ⥤ SingleObj G` is
faithful. -/
theorem singleObjMapHom_faithful {G : Type u} [Group G] (H : Subgroup G) :
    (SingleObj.mapHom H G H.subtype).Faithful where
  map_injective h := Subtype.ext h

/-- For a subgroup $H \le G$, `SingleObj.mapHom H G H.subtype` is full iff $H = \top$. -/
theorem full_singleObjMapHom_iff {G : Type u} [Group G] (H : Subgroup G) :
    (SingleObj.mapHom H G H.subtype).Full ↔ H = ⊤ := by
  constructor
  · intro hFull; rw [Subgroup.eq_top_iff']; intro g
    obtain ⟨h, hh⟩ := hFull.map_surjective (X := SingleObj.star H) (Y := SingleObj.star H) g
    exact hh ▸ h.2
  · rintro rfl
    exact ⟨fun g ↦ let g' : G := g; ⟨(⟨g', Subgroup.mem_top g'⟩ : (⊤ : Subgroup G)), rfl⟩⟩

/-- For a proper subgroup $H \ne \top$ of $G$, `SingleObj.mapHom H G H.subtype` is not full. -/
theorem not_full_singleObjMapHom_of_ne_top {G : Type u} [Group G] {H : Subgroup G}
    (hH : H ≠ ⊤) : ¬ (SingleObj.mapHom H G H.subtype).Full :=
  mt (full_singleObjMapHom_iff H).mp hH

/-- Concrete `[Nontrivial]` witness that `SingleObj.mapHom` for `⊥ ≤ Multiplicative (ZMod 2)`
is faithful but not full. -/
theorem not_full_singleObjMapHom_bot_zmod2 :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      (SingleObj.mapHom (⊥ : Subgroup (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))
        (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype).Faithful ∧
      ¬ (SingleObj.mapHom (⊥ : Subgroup (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))
        (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype).Full := by
  refine ⟨inferInstance, singleObjMapHom_faithful ⊥, not_full_singleObjMapHom_of_ne_top ?_⟩
  intro hbot
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
    hbot.symm ▸ Subgroup.mem_top _
  simp [Subgroup.mem_bot] at h1

end ClassifyingGroupoids

/-! ### 2. Action Groupoids and Conjugation Action Groupoids -/

section ActionGroupoids

/-- Action groupoid $[X/G]$ of a left action $G \curvearrowright X$, with objects $X$ and
morphisms $x \to y$ given by $\{g \in G \mid g \cdot x = y\}$. -/
@[ext]
structure ActionGrpd (G : Type u) [Group G] (X : Type u) [MulAction G X] : Type u where
  /-- The underlying point in $X$. -/
  obj : X

namespace ActionGrpd

/-- Groupoid structure on `ActionGrpd G X`. -/
instance instGroupoid (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    Groupoid (ActionGrpd G X) where
  Hom x y := {g : G // g • x.obj = y.obj}
  id x := ⟨1, one_smul G x.obj⟩
  comp f k := ⟨k.1 * f.1, by rw [mul_smul, f.2, k.2]⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f k l := Subtype.ext (mul_assoc l.1 k.1 f.1).symm
  inv f := ⟨f.1⁻¹, by rw [inv_smul_eq_iff, f.2]⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

section ActionGrpdAPI

variable {G : Type u} [Group G] {X : Type u} [MulAction G X]

/-- Extensionality for morphisms in `ActionGrpd G X`. -/
@[ext] lemma hom_ext {x y : ActionGrpd G X} {f k : x ⟶ y} (h : f.1 = k.1) : f = k := Subtype.ext h

/-- Identity morphism in `ActionGrpd G X` has underlying element `1`. -/
@[simp, grind =] lemma id_val (x : ActionGrpd G X) : (𝟙 x : x ⟶ x).1 = 1 := rfl

/-- Composition in `ActionGrpd G X` multiplies underlying group elements in diagram order. -/
@[simp, grind =] lemma comp_val {x y z : ActionGrpd G X} (f : x ⟶ y) (k : y ⟶ z) :
    (f ≫ k).1 = k.1 * f.1 := rfl

/-- Inversion in `ActionGrpd G X` inverts the underlying group element. -/
@[simp, grind =] lemma inv_val {x y : ActionGrpd G X} (f : x ⟶ y) :
    (Groupoid.inv f).1 = f.1⁻¹ := rfl

end ActionGrpdAPI

end ActionGrpd

/-- Conjugation action groupoid $[G/G] = \mathrm{ActionGrpd}(\mathrm{ConjAct}\,G, G)$. -/
@[expose]
def conjActionGrpd (G : Type u) [Group G] : Grpd.{u, u} := Grpd.of (ActionGrpd (ConjAct G) G)

/-- Functor $[H/H] \to [G/G]$ on conjugation action groupoids induced by $\varphi : H \to G$. -/
def conjActionGrpdMap {H G : Type u} [Group H] [Group G] (φ : H →* G) :
    conjActionGrpd H ⟶ conjActionGrpd G where
  obj x := ⟨φ x.obj⟩
  map f := ⟨ConjAct.toConjAct (φ (ConjAct.ofConjAct f.1)), by
    have hf : ConjAct.ofConjAct f.1 * _ * (ConjAct.ofConjAct f.1)⁻¹ = _ :=
      (ConjAct.smul_def f.1 _).symm.trans f.2
    rw [ConjAct.toConjAct_smul, ← map_inv, ← map_mul, ← map_mul, hf]⟩
  map_id _ := ActionGrpd.hom_ext (by
    change ConjAct.toConjAct (φ (ConjAct.ofConjAct 1)) = 1; simp)
  map_comp f k := ActionGrpd.hom_ext (by
    change ConjAct.toConjAct (φ (ConjAct.ofConjAct (k.1 * f.1))) =
      ConjAct.toConjAct (φ (ConjAct.ofConjAct k.1)) *
        ConjAct.toConjAct (φ (ConjAct.ofConjAct f.1)); simp)

/-- Object action of `conjActionGrpdMap`. -/
@[simp, grind =] lemma conjActionGrpdMap_obj {H G : Type u} [Group H] [Group G] (φ : H →* G)
    (x : conjActionGrpd H) : ((conjActionGrpdMap φ).obj x).obj = φ x.obj := by rfl

/-- Morphism action of `conjActionGrpdMap`. -/
@[simp, grind =] lemma conjActionGrpdMap_map_val {H G : Type u} [Group H] [Group G] (φ : H →* G)
    {x y : conjActionGrpd H} (f : x ⟶ y) :
    ((conjActionGrpdMap φ).map f).1 = ConjAct.toConjAct (φ (ConjAct.ofConjAct f.1)) := by rfl

/-- Canonical identity-element inclusion $\mathsf{B}G \to [G/G]$ sending the basepoint to
$1 \in G$ and $g \in G$ to conjugation by $g$. -/
def classifyingToConjGrpd (G : Type u) [Group G] : SingleObj G ⥤ conjActionGrpd G where
  obj _ := ⟨1⟩
  map g := ⟨ConjAct.toConjAct (g : G), by simp⟩
  map_id _ := ActionGrpd.hom_ext (by change ConjAct.toConjAct (1 : G) = 1; simp)
  map_comp g k := ActionGrpd.hom_ext (by
    let g' : G := g; let k' : G := k
    change ConjAct.toConjAct (k' * g') = ConjAct.toConjAct k' * ConjAct.toConjAct g'
    exact ConjAct.toConjAct_mul k' g')

/-- Object action of `classifyingToConjGrpd`. -/
@[simp, grind =] lemma classifyingToConjGrpd_obj (G : Type u) [Group G] (x : SingleObj G) :
    ((classifyingToConjGrpd G).obj x).obj = 1 := by rfl

/-- Morphism action of `classifyingToConjGrpd`. -/
@[simp, grind =] lemma classifyingToConjGrpd_map_val (G : Type u) [Group G]
    {x y : SingleObj G} (g : x ⟶ y) :
    ((classifyingToConjGrpd G).map g).1 = ConjAct.toConjAct (g : G) := by rfl

/-- Conjugation action groupoid $[G/G]$ is equivalent to inertia $\mathrm{Inertia}(\mathsf{B}G)$. -/
def conjActionGrpdEquivInertia (G : Type u) [Group G] :
    ActionGrpd (ConjAct G) G ≌ InertiaCat (SingleObj G) where
  functor :=
    { obj := fun x ↦ ⟨SingleObj.star G, singleObjAutMulEquiv G x.obj⟩
      map := fun {x y} f ↦ ⟨ConjAct.ofConjAct f.1, by
        change ConjAct.ofConjAct f.1 * x.obj = y.obj * ConjAct.ofConjAct f.1
        have hf : ConjAct.ofConjAct f.1 * x.obj * (ConjAct.ofConjAct f.1)⁻¹ = y.obj :=
          (ConjAct.smul_def f.1 x.obj).symm.trans f.2
        exact (eq_mul_inv_iff_mul_eq.mp hf.symm).symm⟩
      map_id := fun _ ↦ InertiaCat.hom_ext ConjAct.ofConjAct_one
      map_comp := fun _ _ ↦ InertiaCat.hom_ext (ConjAct.ofConjAct_mul _ _) }
  inverse :=
    { obj := fun X ↦ ⟨(singleObjAutMulEquiv G).symm X.aut⟩
      map := fun {X Y} φ ↦ ⟨ConjAct.toConjAct φ.hom, by
        change ConjAct.toConjAct φ.hom • X.aut.asIso.hom = Y.aut.asIso.hom
        rw [ConjAct.toConjAct_smul, show φ.hom * X.aut.asIso.hom = Y.aut.asIso.hom * φ.hom from
          φ.comm, mul_inv_cancel_right]⟩
      map_id := fun _ ↦ ActionGrpd.hom_ext ConjAct.toConjAct_one
      map_comp := fun _ _ ↦ ActionGrpd.hom_ext (ConjAct.toConjAct_mul _ _) }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) fun f ↦ ActionGrpd.hom_ext (by
    change 1 * f.1 = ConjAct.toConjAct (ConjAct.ofConjAct f.1) * 1; simp)
  counitIso := NatIso.ofComponents
    (fun X ↦ InertiaCat.isoMk (Iso.refl (SingleObj.star G)) (by
      change X.aut.asIso.hom ≫ 𝟙 _ = 𝟙 _ ≫ X.aut.asIso.hom; simp))
    fun _ ↦ InertiaCat.hom_ext (by simp)
  functor_unitIso_comp _ := InertiaCat.hom_ext (by
    change (1 : G) * ConjAct.ofConjAct (1 : ConjAct G) = 1; simp)

/-- Forward object formula for `conjActionGrpdEquivInertia`. -/
@[simp, grind =] lemma conjActionGrpdEquivInertia_functor_obj_aut (G : Type u) [Group G]
    (x : ActionGrpd (ConjAct G) G) :
    ((conjActionGrpdEquivInertia G).functor.obj x).aut = singleObjAutMulEquiv G x.obj := by rfl

/-- Inverse object formula for `conjActionGrpdEquivInertia`. -/
@[simp, grind =] lemma conjActionGrpdEquivInertia_inverse_obj (G : Type u) [Group G]
    (X : InertiaCat (SingleObj G)) :
    ((conjActionGrpdEquivInertia G).inverse.obj X).obj = X.aut.asIso.hom := by rfl

end ActionGroupoids

/-! ### 3. Weak 2-Fiber Products of Groupoids and Categories -/

section TwoFiber

/-- Weak 2-fiber product (iso-comma category) $C \times_E^{(2)} D$ of $F : C \to E$ and
$G : D \to E$. -/
structure GrpdTwoFiber {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ E) (G : D ⥤ E) where
  /-- Left object in $C$. -/
  left : C
  /-- Right object in $D$. -/
  right : D
  /-- Witnessing isomorphism $F(\mathrm{left}) \cong G(\mathrm{right})$ in $E$. -/
  iso : F.obj left ≅ G.obj right

namespace GrpdTwoFiber

section CategoryAPI

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {F : C ⥤ E} {G : D ⥤ E}

/-- Morphism in `GrpdTwoFiber F G`: component arrows commuting with the witnessing isomorphisms. -/
@[ext]
structure Hom (x y : GrpdTwoFiber F G) where
  /-- Left component morphism in $C$. -/
  left : x.left ⟶ y.left
  /-- Right component morphism in $D$. -/
  right : x.right ⟶ y.right
  /-- Commutativity with the witnessing isomorphisms in $E$. -/
  comm : F.map left ≫ y.iso.hom = x.iso.hom ≫ G.map right := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- Category structure on `GrpdTwoFiber F G`. -/
instance instCategory (F : C ⥤ E) (G : D ⥤ E) : Category (GrpdTwoFiber F G) where
  Hom := Hom
  id x := { left := 𝟙 x.left, right := 𝟙 x.right }
  comp f k := ⟨f.left ≫ k.left, f.right ≫ k.right, by
    rw [F.map_comp, Category.assoc, k.comm, f.comm_assoc, G.map_comp]⟩

/-- Extensionality for morphisms in `GrpdTwoFiber F G`. -/
@[ext] lemma hom_ext {x y : GrpdTwoFiber F G} {f k : x ⟶ y} (hl : f.left = k.left)
    (hr : f.right = k.right) : f = k := Hom.ext hl hr

/-- Left component of the identity in `GrpdTwoFiber F G`. -/
@[simp, grind =] lemma id_left (x : GrpdTwoFiber F G) : Hom.left (𝟙 x) = 𝟙 x.left := rfl

/-- Right component of the identity in `GrpdTwoFiber F G`. -/
@[simp, grind =] lemma id_right (x : GrpdTwoFiber F G) : Hom.right (𝟙 x) = 𝟙 x.right := rfl

/-- Left component of composition in `GrpdTwoFiber F G`. -/
@[simp, grind =] lemma comp_left {x y z : GrpdTwoFiber F G} (f : x ⟶ y) (k : y ⟶ z) :
    (f ≫ k).left = f.left ≫ k.left := rfl

/-- Right component of composition in `GrpdTwoFiber F G`. -/
@[simp, grind =] lemma comp_right {x y z : GrpdTwoFiber F G} (f : x ⟶ y) (k : y ⟶ z) :
    (f ≫ k).right = f.right ≫ k.right := rfl

end CategoryAPI

/-- When $C$ and $D$ are groupoids, `GrpdTwoFiber F G` is a groupoid. -/
instance instGroupoid {C D E : Type*} [Groupoid C] [Groupoid D] [Category* E]
    (F : C ⥤ E) (G : D ⥤ E) : Groupoid (GrpdTwoFiber F G) where
  inv {x y} f := ⟨Groupoid.inv f.left, Groupoid.inv f.right, by
    rw [← Category.id_comp (y.iso.hom ≫ _), ← F.map_id, ← Groupoid.inv_comp f.left, F.map_comp,
      Category.assoc, f.comm_assoc, ← G.map_comp, Groupoid.comp_inv, G.map_id, Category.comp_id]⟩
  inv_comp _ := hom_ext (Groupoid.inv_comp _) (Groupoid.inv_comp _)
  comp_inv _ := hom_ext (Groupoid.comp_inv _) (Groupoid.comp_inv _)

end GrpdTwoFiber

/-- Weak 2-fiber product $\mathsf{B}H \times_{\mathsf{B}G}^{(2)} \mathrm{pt} \simeq G/H$
as discrete groupoids. -/
noncomputable def classifyingTwoFiberPointEquivCoset (G : Type u) [Group G] (H : Subgroup G) :
    GrpdTwoFiber (SingleObj.mapHom H G H.subtype)
      (Functor.fromPUnit.{0} (SingleObj.star G)) ≌ Discrete (G ⧸ H) where
  functor :=
    { obj := fun x ↦ Discrete.mk (QuotientGroup.mk (x.iso.hom : G))
      map := fun {x y} f ↦ Discrete.eqToHom (by
        let gx : G := x.iso.hom; let gy : G := y.iso.hom; let hf : H := f.left
        have hcomm : gy * (hf : G) = gx := by
          have hc : gy * (hf : G) = 1 * gx := f.comm; simpa using hc
        exact (QuotientGroup.eq.mpr (by
          change gy⁻¹ * gx ∈ H; rw [← hcomm, inv_mul_cancel_left]; exact hf.2)).symm) }
  inverse :=
    { obj := fun q ↦ ⟨SingleObj.star H, Discrete.mk PUnit.unit,
        (singleObjAutMulEquiv G q.as.out).asIso⟩
      map := fun {q₁ q₂} e ↦ eqToHom (by
        cases q₁; cases q₂; cases e; rename_i h; cases h; rfl) }
  unitIso := NatIso.ofComponents
    (fun x ↦
      let gx : G := x.iso.hom
      let h : H := ⟨(QuotientGroup.mk (s := H) gx).out⁻¹ * gx,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := H) gx))⟩
      ⟨⟨h, 𝟙 _, by
          change (QuotientGroup.mk (s := H) gx).out *
            ((QuotientGroup.mk (s := H) gx).out⁻¹ * gx) = 1 * gx
          rw [mul_inv_cancel_left, one_mul]⟩,
       ⟨(h⁻¹ : H), 𝟙 _, by
          change gx * ((QuotientGroup.mk (s := H) gx).out⁻¹ * gx)⁻¹ =
            1 * (QuotientGroup.mk (s := H) gx).out
          rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, one_mul]⟩,
       GrpdTwoFiber.hom_ext (inv_mul_cancel h) rfl,
       GrpdTwoFiber.hom_ext (mul_inv_cancel h) rfl⟩)
    fun {x y} f ↦ by
      refine GrpdTwoFiber.hom_ext ?_ rfl; apply Subtype.ext
      let gx : G := x.iso.hom; let gy : G := y.iso.hom; let hf : H := f.left
      have hfx : gy * (hf : G) = gx := by
        have hc : gy * (hf : G) = 1 * gx := f.comm; simpa using hc
      have hq : QuotientGroup.mk (s := H) gx = QuotientGroup.mk (s := H) gy :=
        (QuotientGroup.eq.mpr (by rw [← hfx, inv_mul_cancel_left]; exact hf.2)).symm
      have heq :
          (⟨SingleObj.star H, Discrete.mk PUnit.unit,
            (singleObjAutMulEquiv G (QuotientGroup.mk (s := H) gx).out).asIso⟩ :
            GrpdTwoFiber (SingleObj.mapHom H G H.subtype)
              (Functor.fromPUnit.{0} (SingleObj.star G))) =
          ⟨SingleObj.star H, Discrete.mk PUnit.unit,
            (singleObjAutMulEquiv G (QuotientGroup.mk (s := H) gy).out).asIso⟩ := by rw [hq]
      have hl : ∀ {A B : GrpdTwoFiber (SingleObj.mapHom H G H.subtype)
            (Functor.fromPUnit.{0} (SingleObj.star G))} (p : A = B),
          (eqToHom p).left = eqToHom (congrArg GrpdTwoFiber.left p) := by rintro A _ rfl; rfl
      let hEqL : H := (eqToHom heq).left
      have hl' : hEqL = 1 := (hl heq).trans (eqToHom_refl (SingleObj.star H) rfl)
      change ((QuotientGroup.mk (s := H) gy).out⁻¹ * gy) * (hf : G) =
        (hEqL : G) * ((QuotientGroup.mk (s := H) gx).out⁻¹ * gx)
      rw [hl', OneMemClass.coe_one, one_mul, mul_assoc, hfx, hq]
  counitIso := NatIso.ofComponents
    (fun q ↦ eqToIso (Discrete.ext (QuotientGroup.out_eq' q.as))) fun _ ↦ Subsingleton.elim _ _
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Forward object formula for `classifyingTwoFiberPointEquivCoset`. -/
@[simp, grind =] lemma classifyingTwoFiberPointEquivCoset_functor_obj (G : Type u) [Group G]
    (H : Subgroup G)
    (x : GrpdTwoFiber (SingleObj.mapHom H G H.subtype)
      (Functor.fromPUnit.{0} (SingleObj.star G))) :
    (classifyingTwoFiberPointEquivCoset G H).functor.obj x =
      Discrete.mk (QuotientGroup.mk (s := H) (x.iso.hom : G)) := by rfl

/-- Weak 2-fiber product $[H/H] \times_{[G/G]}^{(2)} \mathsf{B}G \simeq \mathsf{B}H$. -/
def conjActionTwoFiberPointEquivClassifying (G : Type u) [Group G] (H : Subgroup G) :
    GrpdTwoFiber (conjActionGrpdMap H.subtype) (classifyingToConjGrpd G) ≌ SingleObj H where
  functor :=
    { obj := fun _ ↦ SingleObj.star H
      map := fun f ↦ (ConjAct.ofConjAct f.left.1 : H)
      map_id := fun _ ↦ by
        change ConjAct.ofConjAct (1 : ConjAct H) = (1 : H); exact ConjAct.ofConjAct_one
      map_comp := fun f k ↦ by
        change ConjAct.ofConjAct (k.left.1 * f.left.1) =
          ConjAct.ofConjAct k.left.1 * ConjAct.ofConjAct f.left.1
        exact ConjAct.ofConjAct_mul _ _ }
  inverse :=
    { obj := fun _ ↦ ⟨⟨1⟩, SingleObj.star G, Iso.refl (⟨1⟩ : ActionGrpd (ConjAct G) G)⟩
      map := fun k ↦ let k' : H := k;
        ⟨⟨ConjAct.toConjAct k', by simp⟩, (k' : G), ActionGrpd.hom_ext (by
          change 1 * ConjAct.toConjAct (k' : G) = ConjAct.toConjAct (k' : G) * 1; simp)⟩
      map_id := fun _ ↦ GrpdTwoFiber.hom_ext (ActionGrpd.hom_ext (by
        change ConjAct.toConjAct (1 : H) = 1; simp)) rfl
      map_comp := fun k₁ k₂ ↦ let k₁' : H := k₁; let k₂' : H := k₂;
        GrpdTwoFiber.hom_ext (ActionGrpd.hom_ext (by
          change ConjAct.toConjAct (k₂' * k₁') = ConjAct.toConjAct k₂' * ConjAct.toConjAct k₁'
          simp)) rfl }
  unitIso := NatIso.ofComponents
    (fun x ↦
      have hx1 : x.left.obj = 1 := Subtype.ext <| by
        have h : ConjAct.ofConjAct x.iso.hom.1 * (x.left.obj : G) *
            (ConjAct.ofConjAct x.iso.hom.1)⁻¹ = 1 :=
          (ConjAct.smul_def x.iso.hom.1 (x.left.obj : G)).symm.trans x.iso.hom.2
        simpa [mul_assoc] using congrArg (fun a ↦ (ConjAct.ofConjAct x.iso.hom.1)⁻¹ * a *
          ConjAct.ofConjAct x.iso.hom.1) h
      let g : G := ConjAct.ofConjAct x.iso.hom.1
      ⟨⟨⟨1, by change (1 : ConjAct H) • x.left.obj = 1; rw [one_smul]; exact hx1⟩, (g⁻¹ : G),
          ActionGrpd.hom_ext (by
            change 1 * ConjAct.toConjAct (1 : G) =
              ConjAct.toConjAct g⁻¹ * x.iso.hom.1; simp [g])⟩,
       ⟨⟨1, by change (1 : ConjAct H) • (1 : H) = x.left.obj; rw [one_smul]; exact hx1.symm⟩, g,
          ActionGrpd.hom_ext (by
            change x.iso.hom.1 * ConjAct.toConjAct (1 : G) =
              ConjAct.toConjAct g * 1; simp [g])⟩,
       GrpdTwoFiber.hom_ext (ActionGrpd.hom_ext (mul_one 1)) (mul_inv_cancel g),
       GrpdTwoFiber.hom_ext (ActionGrpd.hom_ext (mul_one 1)) (inv_mul_cancel g)⟩)
    fun {x y} f ↦ by
      refine GrpdTwoFiber.hom_ext (ActionGrpd.hom_ext (by
        change 1 * f.left.1 = ConjAct.toConjAct (ConjAct.ofConjAct f.left.1) * 1; simp)) ?_
      let gx : G := ConjAct.ofConjAct x.iso.hom.1; let gy : G := ConjAct.ofConjAct y.iso.hom.1
      let fr : G := f.right; let fl : H := ConjAct.ofConjAct f.left.1
      change gy⁻¹ * fr = (fl : G) * gx⁻¹
      have hcomm : gy * (fl : G) = fr * gx := by
        have hc : y.iso.hom.1 * ConjAct.toConjAct (fl : G) = ConjAct.toConjAct fr * x.iso.hom.1 :=
          congrArg Subtype.val f.comm
        simpa [gx, gy] using congrArg ConjAct.ofConjAct hc
      calc gy⁻¹ * fr = gy⁻¹ * (fr * gx) * gx⁻¹ := by simp [mul_assoc]
        _ = gy⁻¹ * (gy * (fl : G)) * gx⁻¹ := by rw [← hcomm]
        _ = (fl : G) * gx⁻¹ := by rw [inv_mul_cancel_left]
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by change (1 : H) * ConjAct.ofConjAct (1 : ConjAct H) = 1; simp

/-- Forward morphism formula for `conjActionTwoFiberPointEquivClassifying`. -/
@[simp, grind =] lemma conjActionTwoFiberPointEquivClassifying_functor_map (G : Type u) [Group G]
    (H : Subgroup G)
    {x y : GrpdTwoFiber (conjActionGrpdMap H.subtype) (classifyingToConjGrpd G)} (f : x ⟶ y) :
    (conjActionTwoFiberPointEquivClassifying G H).functor.map f =
      ConjAct.ofConjAct f.left.1 := by rfl

end TwoFiber

end PaperLib.AlgebraicGeometry
