/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicZero
public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.FieldPoint

/-!
# Integer-Indexed Degree Subfunctors, Base-Point Twists, and Genus Zero

For a morphism of schemes `f : X ⟶ S` and `n : ℤ`, this module constructs the degree-`n` relative
Picard subfunctor `Pic^n_{X/S}` (`PaperLib.AlgebraicGeometry.relativePicardDegreeSubfunctor`) of
`TauCeti.AlgebraicGeometry.relativePicardPresheaf f`, consisting of classes whose fiber degree
`TauCeti.AlgebraicGeometry.relativePicardFiberDegree f ξ c` equals `n` at every geometric point
`ξ : Spec Ω ⟶ T` with `Ω` algebraically closed. All results are proved unconditionally under
standard Lean axioms.

On a smooth proper curve family `f : X ⟶ S` with geometrically connected fibers, fiber degree
bundles into `PaperLib.AlgebraicGeometry.relativePicardFiberDegreeAddHom f ξ`
(`Additive (Pic_{X/S}(T)) →+ ℤ`), yielding the coset laws on `Pic^n_{X/S}` and the unnormalized
degree-`d` Abel map `PaperLib.AlgebraicGeometry.abelMapOfDegree f d : Div^d_{X/S} ⟶ Pic^d_{X/S}`
(requiring no section of `f`). Given a section `x₀ : S ⟶ X`, twisting by powers of
`PaperLib.AlgebraicGeometry.basePointPicardClass` produces a natural isomorphism
`PaperLib.AlgebraicGeometry.picZeroTwistDegreeIso f hx₀ n : Pic⁰_{X/S} ≅ Pic^n_{X/S}`
intertwining `abelJacobiMapOfDegreeToPicZero f hx₀ d` with `abelMapOfDegree f d`.

In genus zero over a field `K`, `Pic⁰_{X/K}(Spec L)` is trivial over every field extension
`L / K`; on `projectiveLine K`, every `Pic^n_{ℙ¹_K/K}(Spec L)` is uniquely inhabited by `[𝒪(n)]`
and `Pic_{ℙ¹_K/K}(Spec K) ≃+ ℤ`.

## Main definitions

* `PaperLib.AlgebraicGeometry.relativePicardFiberDegreeAddHom`: bundled fiber-degree group
  homomorphism `Additive ((relativePicardPresheaf f).obj T) →+ ℤ`.
* `PaperLib.AlgebraicGeometry.relativePicardDegreeSubfunctor`: the degree-`n` relative Picard
  subfunctor `Pic^n_{X/S}`.
* `PaperLib.AlgebraicGeometry.relativePicardDegreeSubfunctorBaseChangeIso`: base-change natural
  isomorphism `Pic^n_{X'/S'} ≅ (Over.map g).op ⋙ Pic^n_{X/S}`.
* `PaperLib.AlgebraicGeometry.abelMapOfDegree`: unnormalized degree-`d` Abel map
  `Div^d_{X/S} ⟶ Pic^d_{X/S}` requiring no section of `f`.
* `PaperLib.AlgebraicGeometry.basePointPicardClass` and
  `PaperLib.AlgebraicGeometry.picZeroTwistDegreeIso`: base-point class `β_{x₀, T}` and twisting
  natural isomorphism `Pic⁰_{X/S} ≅ Pic^n_{X/S}`.
* `PaperLib.AlgebraicGeometry.projectiveLine.twistingRelativePicardClass`,
  `PaperLib.AlgebraicGeometry.projectiveLine.twistingRelativePicardSpecClass`,
  `PaperLib.AlgebraicGeometry.projectiveLine.uniqueRelativePicardDegreeSubfunctorObj`, and
  `PaperLib.AlgebraicGeometry.projectiveLine.relativePicardSpecAddEquiv`: twisting-sheaf classes,
  degree-`n` singleton classification over field extensions, and `Pic_{ℙ¹_K/K}(Spec K) ≃+ ℤ`.

## Main results

* `PaperLib.AlgebraicGeometry.relativePicardDegreeSubfunctor_zero`,
  `PaperLib.AlgebraicGeometry.relativePicardDegreeSubfunctor_obj_eq_univ_of_isEmpty`, and
  `PaperLib.AlgebraicGeometry.disjoint_relativePicardDegreeSubfunctor_obj`: identification with
  `Pic⁰_{X/S}` at `n = 0`, empty-base behavior, and disjointness of distinct degree cosets over
  nonempty test schemes.
* `PaperLib.AlgebraicGeometry.mul_mem_relativePicardDegreeSubfunctor_obj`,
  `PaperLib.AlgebraicGeometry.inv_mem_relativePicardDegreeSubfunctor_obj`,
  `PaperLib.AlgebraicGeometry.div_mem_relativePicardDegreeSubfunctor_obj`,
  `PaperLib.AlgebraicGeometry.pow_mem_relativePicardDegreeSubfunctor_obj`,
  `PaperLib.AlgebraicGeometry.zpow_mem_relativePicardDegreeSubfunctor_obj`, and
  `PaperLib.AlgebraicGeometry.abelMapOfDegree_app_mul_val`: coset group laws and multiplicativity
  of `abelMapOfDegree`.
* `PaperLib.AlgebraicGeometry.picZeroTwistDegreeIso_zero`,
  `PaperLib.AlgebraicGeometry.picZeroTwistDegreeIso_hom_app_mul`, and
  `PaperLib.AlgebraicGeometry.abelJacobiMapOfDegreeToPicZero_comp_picZeroTwistDegreeIso_hom`:
  normalization, multiplicativity, and intertwining of `abelJacobiMapOfDegreeToPicZero` with
  `abelMapOfDegree`.
* `PaperLib.AlgebraicGeometry.subsingleton_relativePicardDegreeZeroFunctor_obj_of_genus_eq_zero` and
  `PaperLib.AlgebraicGeometry.abelJacobiMap_app_eq_one_of_genus_eq_zero`: collapse of
  `Pic⁰_{X/K}(Spec L)` and the Abel–Jacobi map in genus zero.
* `PaperLib.AlgebraicGeometry.projectiveLine.instGeometricallyConnected` and
  `PaperLib.AlgebraicGeometry.projectiveLine.mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting`
  (geometric connectedness of `ℙ¹_R` and characterization of `Pic^n_{ℙ¹_K/K}(Spec L)` by
  `[𝒪(n)]`).

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  Prop. 6.17; Ch. III, Thm. 5.1 & Prop. 9.3; Ch. IV, §1, ISBN 0-387-90244-9, MR463157.
* [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes*][goertz-wedhorn-2]
  (2023), Springer Studium Mathematik -- Master, Ch. 21, 25, doi:10.1007/978-3-658-43031-3,
  ISBN 978-3-658-43031-3.
* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Springer-Verlag (1990),
  Sections 8.1 and 8.4.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Amer. Math. Soc. (2005), Sections 9.2, 9.3, and 9.5.

## Tags

relative Picard functor, degree subfunctor, Abel map, Abel-Jacobi map, genus zero, projective line
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry Order

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

/-! ### 1. Bundled fiber-degree homomorphism on smooth proper curve families -/

section FiberDegreeAddHom

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-- **Bundled fiber-degree group homomorphism** `Pic_{X/S}(T) →+ ℤ` at a field-valued point `ξ`
on a smooth proper curve family `f` with geometrically connected fibers. -/
def relativePicardFiberDegreeAddHom {T : (Over S)ᵒᵖ} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ T.unop.left) :
    Additive ((relativePicardPresheaf f).obj T) →+ ℤ where
  toFun c := relativePicardFiberDegree f ξ c.toMul
  map_zero' := relativePicardFiberDegree_one f ξ
  map_add' c d := relativePicardFiberDegree_mul_of_smooth f ξ c.toMul d.toMul

/-- Applying `relativePicardFiberDegreeAddHom` evaluates `relativePicardFiberDegree`. -/
@[simp, grind =]
lemma relativePicardFiberDegreeAddHom_apply {T : (Over S)ᵒᵖ} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ T.unop.left) (c : Additive ((relativePicardPresheaf f).obj T)) :
    relativePicardFiberDegreeAddHom f ξ c = relativePicardFiberDegree f ξ c.toMul := by rfl

/-- On a smooth proper geometrically connected curve family, fiber degree turns quotients of
relative Picard classes into differences of integers. -/
lemma relativePicardFiberDegree_div_of_smooth {T : (Over S)ᵒᵖ} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ T.unop.left) (c d : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f ξ (c / d) =
      relativePicardFiberDegree f ξ c - relativePicardFiberDegree f ξ d :=
  map_sub (relativePicardFiberDegreeAddHom f ξ) (Additive.ofMul c) (Additive.ofMul d)

/-- On a smooth proper geometrically connected curve family, fiber degree scales natural-number
powers `c ^ d` by `d`. -/
lemma relativePicardFiberDegree_pow_of_smooth {T : (Over S)ᵒᵖ} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ T.unop.left) (c : (relativePicardPresheaf f).obj T) (d : ℕ) :
    relativePicardFiberDegree f ξ (c ^ d) = d * relativePicardFiberDegree f ξ c := by
  simpa using map_nsmul (relativePicardFiberDegreeAddHom f ξ) d (Additive.ofMul c)

end FiberDegreeAddHom

/-! ### 2. Integer-indexed degree subfunctors and empty/nonempty test-scheme behavior -/

section DegreeSubfunctor

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- **The degree-`n` relative Picard subfunctor `Pic^n_{X/S}`** of `f : X ⟶ S`: sections whose
fiber degree equals `n` at every geometric point `ξ : Spec Ω ⟶ T` (`Ω` algebraically closed). -/
def relativePicardDegreeSubfunctor (n : ℤ) :
    Subfunctor (relativePicardPresheaf f ⋙ forget CommGrpCat) where
  obj T := {c | ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left),
    relativePicardFiberDegree f ξ c = n}
  map φ _ hc Ω _ _ ξ' := (relativePicardFiberDegree_map f φ ξ' _).trans (hc Ω (ξ' ≫ φ.unop.left))

/-- Membership in `Pic^n_{X/S}(T)` is fiber degree `n` at every geometric point of `T`. -/
@[grind =]
lemma mem_relativePicardDegreeSubfunctor_obj_iff {n : ℤ} {T : (Over S)ᵒᵖ}
    {c : (relativePicardPresheaf f).obj T} :
    c ∈ (relativePicardDegreeSubfunctor f n).obj T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left),
        relativePicardFiberDegree f ξ c = n := Iff.rfl

/-- At `n = 0`, `Pic^0_{X/S}` coincides with `relativePicardDegreeZeroSubfunctor f`. -/
@[simp]
theorem relativePicardDegreeSubfunctor_zero :
    relativePicardDegreeSubfunctor f 0 = relativePicardDegreeZeroSubfunctor f := by
  ext T c
  exact (mem_relativePicardDegreeSubfunctor_obj_iff f (c := c)).trans
    (mem_relativePicardDegreeZeroSubfunctor_obj_iff f (c := c)).symm

/-- The identity section `1` of `Pic_{X/S}(T)` lies in `Pic^0_{X/S}(T)` for any morphism `f`. -/
lemma one_mem_relativePicardDegreeSubfunctor_zero_obj (T : (Over S)ᵒᵖ) :
    (1 : (relativePicardPresheaf f).obj T) ∈ (relativePicardDegreeSubfunctor f 0).obj T :=
  fun _ _ _ ξ ↦ relativePicardFiberDegree_one f ξ

/-- **Empty-base guard**: over empty `T`, `(relativePicardDegreeSubfunctor f n).obj T = Set.univ`
for every `n : ℤ`. -/
theorem relativePicardDegreeSubfunctor_obj_eq_univ_of_isEmpty (n : ℤ) (T : (Over S)ᵒᵖ)
    [IsEmpty T.unop.left] :
    (relativePicardDegreeSubfunctor f n).obj T = Set.univ := by
  ext c
  refine ⟨fun _ ↦ trivial, fun _ Ω _ _ ξ ↦ ?_⟩
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  exact IsEmpty.elim inferInstance (ξ x)

/-- Over an empty test scheme `T`, `(relativePicardPresheaf f).obj T` is a subsingleton. -/
theorem subsingleton_relativePicardPresheaf_obj_of_isEmpty (T : (Over S)ᵒᵖ) [IsEmpty T.unop.left] :
    Subsingleton ((relativePicardPresheaf f).obj T) := by
  have : IsEmpty ↥(pullback T.unop.hom f) := Function.isEmpty (pullback.fst T.unop.hom f)
  have : DiscreteTopology ↥(pullback T.unop.hom f) := inferInstance
  refine ⟨fun c d ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective d
  exact congrArg QuotientGroup.mk (Subsingleton.elim a b)

/-- Over an empty test scheme `T`, `Pic^n_{X/S}(T)` equals `{1}` for every `n : ℤ`. -/
theorem relativePicardDegreeSubfunctor_obj_eq_singleton_one_of_isEmpty (n : ℤ) (T : (Over S)ᵒᵖ)
    [IsEmpty T.unop.left] :
    (relativePicardDegreeSubfunctor f n).obj T = {(1 : (relativePicardPresheaf f).obj T)} := by
  have hsub := subsingleton_relativePicardPresheaf_obj_of_isEmpty f T
  rw [relativePicardDegreeSubfunctor_obj_eq_univ_of_isEmpty]
  exact Set.ext fun c ↦ ⟨fun _ ↦ hsub.elim c 1, fun _ ↦ trivial⟩

/-- Over an empty test scheme `T`, `Pic^n_{X/S}(T)` has a unique element (`1`) for all `n : ℤ`. -/
@[instance_reducible]
def uniqueRelativePicardDegreeSubfunctorObjOfIsEmpty (n : ℤ) (T : (Over S)ᵒᵖ)
    [IsEmpty T.unop.left] :
    Unique ((relativePicardDegreeSubfunctor f n).toFunctor.obj T) where
  default := ⟨(1 : (relativePicardPresheaf f).obj T), by
    rw [relativePicardDegreeSubfunctor_obj_eq_univ_of_isEmpty]; trivial⟩
  uniq c := Subtype.ext <|
    (subsingleton_relativePicardPresheaf_obj_of_isEmpty f T).elim
      (c.1 : (relativePicardPresheaf f).obj T) 1

/-- **Disjointness over nonempty test schemes**: if `T` is nonempty and `m ≠ n`, a geometric
point `Spec (AlgebraicClosure (κ(t))) ⟶ T` forces `Pic^m_{X/S}(T)` and `Pic^n_{X/S}(T)` to be
disjoint. -/
theorem disjoint_relativePicardDegreeSubfunctor_obj {m n : ℤ} (hmn : m ≠ n) (T : (Over S)ᵒᵖ)
    [Nonempty T.unop.left] :
    Disjoint ((relativePicardDegreeSubfunctor f m).obj T)
      ((relativePicardDegreeSubfunctor f n).obj T) := by
  rw [Set.disjoint_left]; intro c hcm hcn
  obtain ⟨t⟩ : Nonempty T.unop.left := inferInstance
  let Ω := AlgebraicClosure (T.unop.left.residueField t)
  let ξ : Spec (.of Ω) ⟶ T.unop.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.unop.left.residueField t) Ω)) ≫
      T.unop.left.fromSpecResidueField t
  exact hmn ((hcm Ω ξ).symm.trans (hcn Ω ξ))

end DegreeSubfunctor

-- Sharpness check for `[Nonempty T.unop.left]` in `disjoint_relativePicardDegreeSubfunctor_obj`:
-- over the empty scheme `∅` mapped to `Spec ℚ` via `Scheme.emptyTo`, the smooth proper curve
-- `ℙ¹_ℚ` satisfies `1 ∈ Pic^1(∅) ∧ 1 ∈ Pic^0(∅)`, so `Pic^1(∅)` and `Pic^0(∅)` fail to be
-- disjoint despite `1 ≠ 0`.
example :
    (1 : (relativePicardPresheaf (projectiveLine ℚ ↘ Spec (.of ℚ))).obj
        (Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ)))))) ∈
      (relativePicardDegreeSubfunctor (projectiveLine ℚ ↘ Spec (.of ℚ)) 1).obj
        (Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ))))) ∧
    (1 : (relativePicardPresheaf (projectiveLine ℚ ↘ Spec (.of ℚ))).obj
        (Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ)))))) ∈
      (relativePicardDegreeSubfunctor (projectiveLine ℚ ↘ Spec (.of ℚ)) 0).obj
        (Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ))))) ∧
    ¬ Disjoint
      ((relativePicardDegreeSubfunctor (projectiveLine ℚ ↘ Spec (.of ℚ)) 1).obj
        (Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ))))))
      ((relativePicardDegreeSubfunctor (projectiveLine ℚ ↘ Spec (.of ℚ)) 0).obj
        (Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ)))))) := by
  let f := projectiveLine ℚ ↘ Spec (.of ℚ)
  let T : (Over (Spec (.of ℚ)))ᵒᵖ := Opposite.op (Over.mk (Scheme.emptyTo (Spec (.of ℚ))))
  have : IsEmpty T.unop.left := inferInstanceAs (IsEmpty (∅ : Scheme.{0}))
  have h1 : (1 : (relativePicardPresheaf f).obj T) ∈
      (relativePicardDegreeSubfunctor f 1).obj T := by
    rw [relativePicardDegreeSubfunctor_obj_eq_univ_of_isEmpty]; trivial
  have h0 : (1 : (relativePicardPresheaf f).obj T) ∈
      (relativePicardDegreeSubfunctor f 0).obj T := by
    rw [relativePicardDegreeSubfunctor_obj_eq_univ_of_isEmpty]; trivial
  exact ⟨h1, h0, fun hd ↦ Set.disjoint_left.mp hd h1 h0⟩

/-! ### 3. Base-change invariance of `Pic^n_{X/S}` -/

section BaseChange

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) [QuasiCompact f] [IsSeparated f]

/-- **Base-change comparison preserves and reflects `Pic^n`** for quasi-compact separated `f`. -/
theorem relativePicardPresheafBaseChangeIso_hom_app_mem_degree_iff (n : ℤ) {T : (Over S')ᵒᵖ}
    {c : (relativePicardPresheaf (pullback.fst g f)).obj T} :
    (relativePicardPresheafBaseChangeIso f g).hom.app T c ∈
        (relativePicardDegreeSubfunctor f n).obj ((Over.map g).op.obj T) ↔
      c ∈ (relativePicardDegreeSubfunctor (pullback.fst g f) n).obj T := by
  refine (mem_relativePicardDegreeSubfunctor_obj_iff f).trans
    (Iff.trans ?_ (mem_relativePicardDegreeSubfunctor_obj_iff _).symm)
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun ξ ↦ ?_
  exact Iff.of_eq (congrArg (· = n)
    (relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app f g (T := T) ξ c))

/-- **Base-change natural isomorphism** `Pic^n_{X'/S'} ≅ (Over.map g).op ⋙ Pic^n_{X/S}` for
quasi-compact separated `f : X ⟶ S`, `g : S' ⟶ S`, and `n : ℤ`. -/
def relativePicardDegreeSubfunctorBaseChangeIso (n : ℤ) :
    (relativePicardDegreeSubfunctor (pullback.fst g f) n).toFunctor ≅
      (Over.map g).op ⋙ (relativePicardDegreeSubfunctor f n).toFunctor where
  hom :=
    { app := fun T ↦ TypeCat.ofHom fun c ↦
        ⟨(relativePicardPresheafBaseChangeIso f g).hom.app T c.1,
          (relativePicardPresheafBaseChangeIso_hom_app_mem_degree_iff f g n).mpr c.2⟩
      naturality := fun _ _ φ ↦ by
        ext c; apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((relativePicardPresheafBaseChangeIso f g).hom.naturality φ) c.1 }
  inv :=
    { app := fun T ↦ TypeCat.ofHom fun c ↦
        ⟨(relativePicardPresheafBaseChangeIso f g).inv.app T c.1,
          (relativePicardPresheafBaseChangeIso_hom_app_mem_degree_iff f g n).mp <| by
            rw [Iso.inv_hom_id_app_apply]; exact c.2⟩
      naturality := fun _ _ φ ↦ by
        ext c; apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((relativePicardPresheafBaseChangeIso f g).inv.naturality φ) c.1 }
  hom_inv_id := by
    ext T c; apply Subtype.ext
    change (relativePicardPresheafBaseChangeIso f g).inv.app T
      ((relativePicardPresheafBaseChangeIso f g).hom.app T c.1) = c.1
    exact Iso.hom_inv_id_app_apply (relativePicardPresheafBaseChangeIso f g) T c.1
  inv_hom_id := by
    ext T c; apply Subtype.ext
    change (relativePicardPresheafBaseChangeIso f g).hom.app T
      ((relativePicardPresheafBaseChangeIso f g).inv.app T c.1) = c.1
    exact Iso.inv_hom_id_app_apply (relativePicardPresheafBaseChangeIso f g) T c.1

/-- `relativePicardDegreeSubfunctorBaseChangeIso.hom` commutes with subfunctor inclusions. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeSubfunctorBaseChangeIso_hom_comp_iota (n : ℤ) :
    (relativePicardDegreeSubfunctorBaseChangeIso f g n).hom ≫
        Functor.whiskerLeft (Over.map g).op (relativePicardDegreeSubfunctor f n).ι =
      (relativePicardDegreeSubfunctor (pullback.fst g f) n).ι ≫
        Functor.whiskerRight (relativePicardPresheafBaseChangeIso f g).hom
          (forget CommGrpCat) := by ext T c; rfl

/-- `relativePicardDegreeSubfunctorBaseChangeIso.inv` commutes with subfunctor inclusions. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeSubfunctorBaseChangeIso_inv_comp_iota (n : ℤ) :
    (relativePicardDegreeSubfunctorBaseChangeIso f g n).inv ≫
        (relativePicardDegreeSubfunctor (pullback.fst g f) n).ι =
      Functor.whiskerLeft (Over.map g).op (relativePicardDegreeSubfunctor f n).ι ≫
        Functor.whiskerRight (relativePicardPresheafBaseChangeIso f g).inv
          (forget CommGrpCat) := by ext T c; rfl

/-- Underlying value of `(relativePicardDegreeSubfunctorBaseChangeIso f g n).hom.app T c`. -/
@[grind =]
lemma relativePicardDegreeSubfunctorBaseChangeIso_hom_app_apply_val (n : ℤ) {T : (Over S')ᵒᵖ}
    (c : (relativePicardDegreeSubfunctor (pullback.fst g f) n).toFunctor.obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := {x : ToType ((relativePicardPresheaf (pullback.fst g f)).obj T) //
        x ∈ (relativePicardDegreeSubfunctor (pullback.fst g f) n).obj T})
      (Y := {x : ToType ((relativePicardPresheaf f).obj (Opposite.op ((Over.map g).obj T.unop))) //
        x ∈ (relativePicardDegreeSubfunctor f n).obj (Opposite.op ((Over.map g).obj T.unop))})
      ((relativePicardDegreeSubfunctorBaseChangeIso f g n).hom.app T) c).1 =
      (relativePicardPresheafBaseChangeIso f g).hom.app T c.1 := by rfl

/-- Underlying value of `(relativePicardDegreeSubfunctorBaseChangeIso f g n).inv.app T c`. -/
@[grind =]
lemma relativePicardDegreeSubfunctorBaseChangeIso_inv_app_apply_val (n : ℤ) {T : (Over S')ᵒᵖ}
    (c : ((Over.map g).op ⋙ (relativePicardDegreeSubfunctor f n).toFunctor).obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := {x : ToType ((relativePicardPresheaf f).obj (Opposite.op ((Over.map g).obj T.unop))) //
        x ∈ (relativePicardDegreeSubfunctor f n).obj (Opposite.op ((Over.map g).obj T.unop))})
      (Y := {x : ToType ((relativePicardPresheaf (pullback.fst g f)).obj T) //
        x ∈ (relativePicardDegreeSubfunctor (pullback.fst g f) n).obj T})
      ((relativePicardDegreeSubfunctorBaseChangeIso f g n).inv.app T) c).1 =
      (relativePicardPresheafBaseChangeIso f g).inv.app T c.1 := by rfl

end BaseChange

/-! ### 4. Coset algebra, unnormalized degree-`d` Abel map, and base-point twisting -/

section BasePointGeneral

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- **Base-point relative Picard class** `β_{x₀, T} = [𝒪_{X_T}(Γ_{x_{0,T}})]` attached to a
section `x₀ : S ⟶ X` (`x₀ ≫ f = 𝟙 S`) of a separated morphism `f` smooth of relative dimension
one. -/
def basePointPicardClass {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (T : (Over S)ᵒᵖ) :
    (relativePicardPresheaf f).obj T :=
  (abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop)))

/-- `basePointPicardClass f hx₀ T` is the Abel image of the graph divisor of `basePoint hx₀ T`. -/
theorem basePointPicardClass_eq_abelMap {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (T : (Over S)ᵒᵖ) :
    basePointPicardClass f hx₀ T =
      (abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop))) := by rfl

/-- Pullback in the relative Picard presheaf along any `S`-morphism preserves
`basePointPicardClass`. -/
lemma relativePicardPresheaf_map_basePointPicardClass {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    (relativePicardPresheaf f).map φ (basePointPicardClass f hx₀ T) =
      basePointPicardClass f hx₀ T' := by
  rw [basePointPicardClass_eq_abelMap, basePointPicardClass_eq_abelMap]
  refine ((NatTrans.naturality_apply (abelMap f) φ
    (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop)) :
      ((relativeEffectiveCartierSubfunctor f).toFunctor ⋙
        uliftFunctor.{u + 1}).obj T)).symm).trans ?_
  change (abelMap f).app T'
      (ULift.up ((relativeEffectiveCartierSubfunctor f).toFunctor.map φ
        ((graphDivisor f).app T (basePoint hx₀ T.unop)))) =
    (abelMap f).app T' (ULift.up ((graphDivisor f).app T' (basePoint hx₀ T'.unop)))
  rw [← graphDivisor_app_comp, comp_basePoint hx₀ φ.unop]

end BasePointGeneral

section SmoothCosetAndTwist

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-- **Coset multiplication law**: multiplying classes in `Pic^m_{X/S}(T)` and `Pic^n_{X/S}(T)`
yields a class in `Pic^{m + n}_{X/S}(T)`. -/
lemma mul_mem_relativePicardDegreeSubfunctor_obj {m n : ℤ} {T : (Over S)ᵒᵖ}
    {c c' : (relativePicardPresheaf f).obj T}
    (hc : c ∈ (relativePicardDegreeSubfunctor f m).obj T)
    (hc' : c' ∈ (relativePicardDegreeSubfunctor f n).obj T) :
    c * c' ∈ (relativePicardDegreeSubfunctor f (m + n)).obj T := fun Ω _ _ ξ ↦ by
  rw [relativePicardFiberDegree_mul_of_smooth, hc Ω ξ, hc' Ω ξ]

/-- **Coset inversion law**: inverting a class in `Pic^m_{X/S}(T)` yields a class in
`Pic^{-m}_{X/S}(T)`. -/
lemma inv_mem_relativePicardDegreeSubfunctor_obj {m : ℤ} {T : (Over S)ᵒᵖ}
    {c : (relativePicardPresheaf f).obj T}
    (hc : c ∈ (relativePicardDegreeSubfunctor f m).obj T) :
    c⁻¹ ∈ (relativePicardDegreeSubfunctor f (-m)).obj T := fun Ω _ _ ξ ↦ by
  rw [relativePicardFiberDegree_inv_of_smooth, hc Ω ξ]

/-- **Coset division law**: dividing a class in `Pic^m_{X/S}(T)` by a class in `Pic^n_{X/S}(T)`
yields a class in `Pic^{m - n}_{X/S}(T)`. -/
lemma div_mem_relativePicardDegreeSubfunctor_obj {m n : ℤ} {T : (Over S)ᵒᵖ}
    {c c' : (relativePicardPresheaf f).obj T}
    (hc : c ∈ (relativePicardDegreeSubfunctor f m).obj T)
    (hc' : c' ∈ (relativePicardDegreeSubfunctor f n).obj T) :
    c / c' ∈ (relativePicardDegreeSubfunctor f (m - n)).obj T := fun Ω _ _ ξ ↦ by
  rw [relativePicardFiberDegree_div_of_smooth, hc Ω ξ, hc' Ω ξ]

/-- **Coset natural-power law**: raising a class in `Pic^m_{X/S}(T)` to `d : ℕ` yields a class in
`Pic^{d * m}_{X/S}(T)`. -/
lemma pow_mem_relativePicardDegreeSubfunctor_obj {m : ℤ} {T : (Over S)ᵒᵖ}
    {c : (relativePicardPresheaf f).obj T}
    (hc : c ∈ (relativePicardDegreeSubfunctor f m).obj T) (d : ℕ) :
    c ^ d ∈ (relativePicardDegreeSubfunctor f (d * m)).obj T := fun Ω _ _ ξ ↦ by
  rw [relativePicardFiberDegree_pow_of_smooth, hc Ω ξ]

/-- **Coset integer-power law**: raising a class in `Pic^m_{X/S}(T)` to `k : ℤ` yields a class in
`Pic^{k * m}_{X/S}(T)`. -/
lemma zpow_mem_relativePicardDegreeSubfunctor_obj {m : ℤ} {T : (Over S)ᵒᵖ}
    {c : (relativePicardPresheaf f).obj T}
    (hc : c ∈ (relativePicardDegreeSubfunctor f m).obj T) (k : ℤ) :
    c ^ k ∈ (relativePicardDegreeSubfunctor f (k * m)).obj T := fun Ω _ _ ξ ↦ by
  rw [TauCeti.AlgebraicGeometry.relativePicardFiberDegree_zpow_of_smooth, hc Ω ξ]

/-- On a smooth proper geometrically connected curve family, the Abel image `[𝒪_{X_T}(D)]` of any
relative effective Cartier divisor `D ∈ Div^d_{X/S}(T)` lies in `Pic^d_{X/S}(T)`. -/
theorem abelMap_app_mem_relativePicardDegreeSubfunctor_obj (d : ℕ) {T : (Over S)ᵒᵖ}
    {D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T}
    (hD : D ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj T) :
    (abelMap f).app T (ULift.up D) ∈ (relativePicardDegreeSubfunctor f (d : ℤ)).obj T :=
  fun _ _ _ ξ ↦ relativePicardFiberDegree_abelMap_app_of_mem f ξ hD

/-- The image of the Abel map restricted to `Div^d_{X/S}` lies inside `Pic^d_{X/S}`. -/
theorem range_abelMap_degree_le (d : ℕ) :
    Subfunctor.range
        (Functor.whiskerRight (relativeEffectiveCartierDegreeSubfunctor f d).ι
          uliftFunctor.{u + 1} ≫ abelMap f) ≤
      relativePicardDegreeSubfunctor f (d : ℤ) := by
  rintro T _ ⟨⟨D⟩, rfl⟩
  exact abelMap_app_mem_relativePicardDegreeSubfunctor_obj f d D.2

/-- **The unnormalized Abel map of degree `d`** (`Div^d_{X/S} ⟶ Pic^d_{X/S}`), requiring no
section of `f`. -/
def abelMapOfDegree (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeSubfunctor f (d : ℤ)).toFunctor :=
  Subfunctor.lift _ (range_abelMap_degree_le f d)

/-- `abelMapOfDegree f d` composed with `(Pic^d_{X/S}).ι` restricts `abelMap f` to `Div^d_{X/S}`.
-/
@[reassoc (attr := simp)]
lemma abelMapOfDegree_iota (d : ℕ) :
    abelMapOfDegree f d ≫ (relativePicardDegreeSubfunctor f (d : ℤ)).ι =
      Functor.whiskerRight (relativeEffectiveCartierDegreeSubfunctor f d).ι
        uliftFunctor.{u + 1} ≫ abelMap f := Subfunctor.lift_ι _ _

/-- The underlying relative Picard class of `(abelMapOfDegree f d).app T D` is `(abelMap f).app T`
evaluated on `D`. -/
@[grind =]
lemma abelMapOfDegree_app_apply_val (d : ℕ) {T : (Over S)ᵒᵖ}
    (D : ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} ((relativeEffectiveCartierDegreeSubfunctor f d).obj T))
      (Y := {x : ToType ((relativePicardPresheaf f).obj T) //
        x ∈ (relativePicardDegreeSubfunctor f (d : ℤ)).obj T})
      ((abelMapOfDegree f d).app T) D).1 = (abelMap f).app T (ULift.up D.down.1) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (abelMapOfDegree_iota f d) T) D
  rwa [NatTrans.comp_app, ConcreteCategory.comp_apply] at h

/-- In degree zero, `abelMapOfDegree f 0` takes the trivial value `1` in `Pic_{X/S}(T)`. -/
theorem abelMapOfDegree_zero_app_val {T : (Over S)ᵒᵖ}
    (D : ((relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T) :
    (Subtype.val ((abelMapOfDegree f 0).app T D) : (relativePicardPresheaf f).obj T) = 1 := by
  have hD : D.down.1 = ⟨(⊤ : (pullback T.unop.hom f).IdealSheafData),
      top_mem_relativeEffectiveCartierSubfunctor_obj f T⟩ :=
    Subtype.ext ((mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mp D.down.2)
  change (ConcreteCategory.hom (C := Type (u + 1))
    (X := ULift.{u + 1} ((relativeEffectiveCartierDegreeSubfunctor f 0).obj T))
    (Y := {x : ToType ((relativePicardPresheaf f).obj T) //
      x ∈ (relativePicardDegreeSubfunctor f (0 : ℤ)).obj T})
    ((abelMapOfDegree f 0).app T) D).1 = 1
  rw [abelMapOfDegree_app_apply_val, hD]
  exact abelMap_app_top f T

/-- **Multiplicativity of the unnormalized degree-`d` Abel map** on products of divisors. -/
theorem abelMapOfDegree_app_mul_val {d e : ℕ} {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T)
    (E : (relativeEffectiveCartierDegreeSubfunctor f e).toFunctor.obj T) :
    (Subtype.val ((abelMapOfDegree f (d + e)).app T
        (ULift.up ⟨D.1 * E.1, mul_mem_relativeEffectiveCartierDegreeSubfunctor_obj f D.2 E.2⟩)) :
        (relativePicardPresheaf f).obj T) =
      (Subtype.val ((abelMapOfDegree f d).app T (ULift.up D)) : (relativePicardPresheaf f).obj T) *
        (Subtype.val ((abelMapOfDegree f e).app T (ULift.up E)) :
          (relativePicardPresheaf f).obj T) := by
  refine (abelMapOfDegree_app_apply_val f (d + e) (ULift.up ⟨D.1 * E.1, _⟩ :
    ((relativeEffectiveCartierDegreeSubfunctor f (d + e)).toFunctor ⋙
      uliftFunctor.{u + 1}).obj T)).trans
    ((abelMap_app_mul f T D.1 E.1).trans (congrArg₂ (· * ·) ?_ ?_))
  · exact (abelMapOfDegree_app_apply_val f d (ULift.up D :
      ((relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙ uliftFunctor.{u + 1}).obj T)).symm
  · exact (abelMapOfDegree_app_apply_val f e (ULift.up E :
      ((relativeEffectiveCartierDegreeSubfunctor f e).toFunctor ⋙ uliftFunctor.{u + 1}).obj T)).symm

/-- `basePointPicardClass f hx₀ T` has fiber degree `1`, hence belongs to `Pic^1_{X/S}(T)`. -/
lemma basePointPicardClass_mem_relativePicardDegreeSubfunctor_one {x₀ : S ⟶ X}
    (hx₀ : x₀ ≫ f = 𝟙 S) (T : (Over S)ᵒᵖ) :
    basePointPicardClass f hx₀ T ∈ (relativePicardDegreeSubfunctor f 1).obj T :=
  abelMap_app_mem_relativePicardDegreeSubfunctor_obj f 1
    ((range_graphDivisor f).le T ⟨basePoint hx₀ T.unop, rfl⟩)

/-- For every `n : ℤ`, `basePointPicardClass f hx₀ T ^ n` belongs to `Pic^n_{X/S}(T)`. -/
lemma basePointPicardClass_zpow_mem_relativePicardDegreeSubfunctor {x₀ : S ⟶ X}
    (hx₀ : x₀ ≫ f = 𝟙 S) (n : ℤ) (T : (Over S)ᵒᵖ) :
    basePointPicardClass f hx₀ T ^ n ∈ (relativePicardDegreeSubfunctor f n).obj T := by
  simpa using zpow_mem_relativePicardDegreeSubfunctor_obj f
    (basePointPicardClass_mem_relativePicardDegreeSubfunctor_one f hx₀ T) n

/-- **Base-point twisting natural isomorphism** `Pic⁰_{X/S} ≅ Pic^n_{X/S}`, sending
`c ↦ c · β_{x₀, T}^n` with inverse `c' ↦ c' · β_{x₀, T}^{-n}`. -/
def picZeroTwistDegreeIso {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (n : ℤ) :
    (relativePicardDegreeZeroSubfunctor f).toFunctor ≅
      (relativePicardDegreeSubfunctor f n).toFunctor where
  hom :=
    { app := fun T ↦ TypeCat.ofHom fun c ↦
        ⟨(Subtype.val c : (relativePicardPresheaf f).obj T) * basePointPicardClass f hx₀ T ^ n, by
          have hc0 : (Subtype.val c : (relativePicardPresheaf f).obj T) ∈
              (relativePicardDegreeSubfunctor f 0).obj T := by
            rw [relativePicardDegreeSubfunctor_zero]; exact c.2
          simpa using mul_mem_relativePicardDegreeSubfunctor_obj f hc0
            (basePointPicardClass_zpow_mem_relativePicardDegreeSubfunctor f hx₀ n T)⟩
      naturality := fun T T' φ ↦ by
        ext c; apply Subtype.ext
        change (relativePicardPresheaf f).map φ (Subtype.val c : (relativePicardPresheaf f).obj T) *
            basePointPicardClass f hx₀ T' ^ n =
          (relativePicardPresheaf f).map φ
            ((Subtype.val c : (relativePicardPresheaf f).obj T) * basePointPicardClass f hx₀ T ^ n)
        rw [map_mul, map_zpow, relativePicardPresheaf_map_basePointPicardClass] }
  inv :=
    { app := fun T ↦ TypeCat.ofHom fun c' ↦
        ⟨(Subtype.val c' : (relativePicardPresheaf f).obj T) *
            basePointPicardClass f hx₀ T ^ (-n), by
          rw [← relativePicardDegreeSubfunctor_zero]
          simpa using mul_mem_relativePicardDegreeSubfunctor_obj f
            (c'.2 : (Subtype.val c' : (relativePicardPresheaf f).obj T) ∈ _)
            (basePointPicardClass_zpow_mem_relativePicardDegreeSubfunctor f hx₀ (-n) T)⟩
      naturality := fun T T' φ ↦ by
        ext c'; apply Subtype.ext
        change (relativePicardPresheaf f).map φ
            (Subtype.val c' : (relativePicardPresheaf f).obj T) *
            basePointPicardClass f hx₀ T' ^ (-n) =
          (relativePicardPresheaf f).map φ ((Subtype.val c' : (relativePicardPresheaf f).obj T) *
            basePointPicardClass f hx₀ T ^ (-n))
        rw [map_mul, map_zpow, relativePicardPresheaf_map_basePointPicardClass] }
  hom_inv_id := by
    ext T c; apply Subtype.ext
    change (Subtype.val c : (relativePicardPresheaf f).obj T) * basePointPicardClass f hx₀ T ^ n *
      basePointPicardClass f hx₀ T ^ (-n) = (Subtype.val c : (relativePicardPresheaf f).obj T)
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  inv_hom_id := by
    ext T c'; apply Subtype.ext
    change (Subtype.val c' : (relativePicardPresheaf f).obj T) *
      basePointPicardClass f hx₀ T ^ (-n) * basePointPicardClass f hx₀ T ^ n =
      (Subtype.val c' : (relativePicardPresheaf f).obj T)
    rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- `(picZeroTwistDegreeIso f hx₀ n).hom` multiplies by `basePointPicardClass f hx₀ T ^ n`. -/
@[grind =]
lemma picZeroTwistDegreeIso_hom_app_apply_val {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (n : ℤ)
    {T : (Over S)ᵒᵖ} (c : (relativePicardDegreeZeroSubfunctor f).toFunctor.obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := {x : ToType ((relativePicardPresheaf f).obj T) //
        x ∈ (relativePicardDegreeZeroSubfunctor f).obj T})
      (Y := {x : ToType ((relativePicardPresheaf f).obj T) //
        x ∈ (relativePicardDegreeSubfunctor f n).obj T})
      ((picZeroTwistDegreeIso f hx₀ n).hom.app T) c).1 =
      (Subtype.val c : (relativePicardPresheaf f).obj T) *
        basePointPicardClass f hx₀ T ^ n := by rfl

/-- `(picZeroTwistDegreeIso f hx₀ n).inv` multiplies by `basePointPicardClass f hx₀ T ^ (-n)`. -/
@[grind =]
lemma picZeroTwistDegreeIso_inv_app_apply_val {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (n : ℤ)
    {T : (Over S)ᵒᵖ} (c' : (relativePicardDegreeSubfunctor f n).toFunctor.obj T) :
    (ConcreteCategory.hom (C := Type (u + 1))
      (X := {x : ToType ((relativePicardPresheaf f).obj T) //
        x ∈ (relativePicardDegreeSubfunctor f n).obj T})
      (Y := {x : ToType ((relativePicardPresheaf f).obj T) //
        x ∈ (relativePicardDegreeZeroSubfunctor f).obj T})
      ((picZeroTwistDegreeIso f hx₀ n).inv.app T) c').1 =
      (Subtype.val c' : (relativePicardPresheaf f).obj T) *
        basePointPicardClass f hx₀ T ^ (-n) := by rfl

private lemma eqToIso_subfunctor_hom_app_val
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {G₁ G₂ : Subfunctor F} (h : G₁ = G₂) {T : (Over S)ᵒᵖ}
    (c : G₁.toFunctor.obj T) :
    ((eqToIso (congrArg Subfunctor.toFunctor h)).hom.app T c).1 = c.1 := by cases h; rfl

/-- At `n = 0`, `picZeroTwistDegreeIso f hx₀ 0` is the canonical identification of `Pic⁰_{X/S}`
with `Pic^0_{X/S}`. -/
theorem picZeroTwistDegreeIso_zero {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) :
    picZeroTwistDegreeIso f hx₀ 0 =
      eqToIso (congrArg Subfunctor.toFunctor (relativePicardDegreeSubfunctor_zero f).symm) := by
  ext T c; apply Subtype.ext
  have h1 := picZeroTwistDegreeIso_hom_app_apply_val f hx₀ 0 c
  rw [zpow_zero, mul_one] at h1
  exact h1.trans
    (eqToIso_subfunctor_hom_app_val (relativePicardDegreeSubfunctor_zero f).symm c).symm

/-- **Multiplicativity of base-point twisting across degrees**: for `c, d ∈ Pic⁰_{X/S}(T)`,
`Θ_{x₀, m + n}(c · d) = Θ_{x₀, m}(c) · Θ_{x₀, n}(d)`. -/
theorem picZeroTwistDegreeIso_hom_app_mul {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (m n : ℤ)
    {T : (Over S)ᵒᵖ} (c d : (relativePicardDegreeZeroSubfunctor f).toFunctor.obj T) :
    (Subtype.val ((picZeroTwistDegreeIso f hx₀ (m + n)).hom.app T
        ⟨(Subtype.val c : (relativePicardPresheaf f).obj T) *
            (Subtype.val d : (relativePicardPresheaf f).obj T),
          mul_mem_relativePicardDegreeZeroSubfunctor_obj f c.2 d.2⟩) :
        (relativePicardPresheaf f).obj T) =
      (Subtype.val ((picZeroTwistDegreeIso f hx₀ m).hom.app T c) :
          (relativePicardPresheaf f).obj T) *
        (Subtype.val ((picZeroTwistDegreeIso f hx₀ n).hom.app T d) :
          (relativePicardPresheaf f).obj T) := by
  change (Subtype.val c : (relativePicardPresheaf f).obj T) *
      (Subtype.val d : (relativePicardPresheaf f).obj T) *
      basePointPicardClass f hx₀ T ^ (m + n) =
    ((Subtype.val c : (relativePicardPresheaf f).obj T) * basePointPicardClass f hx₀ T ^ m) *
      ((Subtype.val d : (relativePicardPresheaf f).obj T) * basePointPicardClass f hx₀ T ^ n)
  rw [zpow_add, mul_mul_mul_comm]

/-- **Intertwining of normalized and unnormalized Abel maps**: composing
`abelJacobiMapOfDegreeToPicZero f hx₀ d : Div^d_{X/S} ⟶ Pic⁰_{X/S}` with
`picZeroTwistDegreeIso f hx₀ d` recovers `abelMapOfDegree f d`. -/
@[reassoc (attr := simp)]
theorem abelJacobiMapOfDegreeToPicZero_comp_picZeroTwistDegreeIso_hom {x₀ : S ⟶ X}
    (hx₀ : x₀ ≫ f = 𝟙 S) (d : ℕ) :
    abelJacobiMapOfDegreeToPicZero f hx₀ d ≫ (picZeroTwistDegreeIso f hx₀ (d : ℤ)).hom =
      abelMapOfDegree f d := by
  ext T ⟨D⟩; apply Subtype.ext
  have h1 := abelJacobiMapOfDegreeToPicZero_app_apply_val f hx₀ d (ULift.up D : _)
  have h2 := abelMapOfDegree_app_apply_val f d (ULift.up D : _)
  change (Subtype.val ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T (ULift.up D)) :
        (relativePicardPresheaf f).obj T) *
      basePointPicardClass f hx₀ T ^ (d : ℤ) =
    (Subtype.val ((abelMapOfDegree f d).app T (ULift.up D)) : (relativePicardPresheaf f).obj T)
  rw [h1, h2, abelJacobiMapOfDegree_app_apply, zpow_natCast, basePointPicardClass_eq_abelMap,
    div_mul_cancel]

end SmoothCosetAndTwist

/-! ### 5. Genus-zero collapse over field extensions and the projective line `ℙ¹_K` -/

section GenusZeroAndProjectiveLine

private lemma compactSpace_pullback_mk {S X : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    {L : Type u} [Field L] (ξ : Spec (.of L) ⟶ S) :
    CompactSpace ↥(pullback (Opposite.unop (Opposite.op (Over.mk ξ))).hom f) := by
  let T : (Over S)ᵒᵖ := Opposite.op (Over.mk ξ)
  have : CompactSpace ↥T.unop.left := inferInstanceAs (CompactSpace (Spec (.of L)))
  have : QuasiSeparatedSpace ↥T.unop.left := inferInstanceAs (QuasiSeparatedSpace (Spec (.of L)))
  exact (quasiCompact_iff_compactSpace (pullback.fst T.unop.hom f)).mp inferInstance

private lemma quasiSeparatedSpace_pullback_mk {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {L : Type u} [Field L] (ξ : Spec (.of L) ⟶ S) :
    QuasiSeparatedSpace ↥(pullback (Opposite.unop (Opposite.op (Over.mk ξ))).hom f) := by
  let T : (Over S)ᵒᵖ := Opposite.op (Over.mk ξ)
  have : QuasiSeparatedSpace ↥T.unop.left := inferInstanceAs (QuasiSeparatedSpace (Spec (.of L)))
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst T.unop.hom f)

/-- **Genus-zero collapse of `Pic⁰_{X/K}(Spec L)`** over every field extension `L / K` when
`X.genus K = 0` (requiring no rational point and no separability on `L / K`). -/
theorem subsingleton_relativePicardDegreeZeroFunctor_obj_of_genus_eq_zero {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyConnected (X ↘ Spec (.of K))]
    (hg : have := GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of K))
      have := finiteDimensional_cohomology_one_trivial_of_smooth K X; X.genus K = 0)
    (L : Type u) [Field L] [Algebra K L] :
    Subsingleton ((relativePicardDegreeZeroFunctor (X ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) := by
  let f := X ↘ Spec (.of K)
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let T : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk ξ)
  -- Step 1: reduce subsingletonhood to triviality of every section via the inclusion into `Pic`.
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  suffices h1 : ∀ c : (relativePicardDegreeZeroFunctor f).obj T, c = 1 from
    (h1 c₁).trans (h1 c₂).symm
  intro c
  apply relativePicardDegreeZeroFunctorι_app_injective f T
  rw [map_one]
  -- Step 2: identify `(relativePicardPresheaf f).obj (Spec L)` with `Pic(X_L)` and extract degree
  -- zero.
  have hc_mem := relativePicardDegreeZeroFunctorι_app_mem f c
  let _ : Subsingleton (LineBundleClass T.unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of L))))
  let Y := pullback T.unop.hom f
  let _ : Y.Over (Spec (.of L)) := ⟨pullback.fst T.unop.hom f⟩
  let a := relativePicardPresheafObjMulEquiv f T ((relativePicardDegreeZeroFunctorι f).app T c)
  have hdegL : LineBundleClass.eulerDegree L a = 0 :=
    (mem_relativePicardDegreeZeroSubfunctor_obj_iff_eulerDegree_eq_zero f ξ
      ((relativePicardDegreeZeroFunctorι f).app T c)).mp hc_mem
  -- Step 3: transport smoothness, properness, integrality, and `genus = 0` to `Y = X_L` to get
  -- `a = 1`.
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (f := f)
  have := SmoothOfRelativeDimension.smooth 1 f
  have hpb : IsPullback (pullback.snd T.unop.hom f) (Y ↘ Spec (.of L)) f ξ :=
    (IsPullback.of_hasPullback T.unop.hom f).flip
  have : IsProper (Y ↘ Spec (.of L)) := inferInstanceAs (IsProper (pullback.fst T.unop.hom f))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of L)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst T.unop.hom f))
  have : GeometricallyIntegral (Y ↘ Spec (.of L)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst T.unop.hom f))
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral T.unop.hom _ _ hpb
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of L))
  have := isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of L))
  have : ∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y)) :=
    fun _ ↦ inferInstance
  have hcoheight (y : Y) : coheight y ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y ↘ Spec (.of L))).le
  have := finiteDimensional_cohomology_one_trivial_of_smooth K X
  have := finiteDimensional_cohomology_one_trivial_of_isPullback_of_smooth hpb
  have hgY : Y.genus L = 0 := (genus_eq_of_isPullback_of_smooth hpb).trans hg
  have ha1 : a = 1 := (LineBundleClass.eulerDegree_eq_zero_iff_of_genus_eq_zero hcoheight
    (Y.baseRingToGlobalSections_bijective_of_geometricallyIntegral L).surjective hgY a).mp hdegL
  apply (relativePicardPresheafObjMulEquiv f T).injective
  rw [map_one]
  exact ha1

/-- **Triviality of the Abel–Jacobi map in genus zero** over every field extension `L / K`. -/
theorem abelJacobiMap_app_eq_one_of_genus_eq_zero {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyConnected (X ↘ Spec (.of K))]
    {x₀ : Spec (.of K) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hg : have := GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of K))
      have := finiteDimensional_cohomology_one_trivial_of_smooth K X; X.genus K = 0)
    (L : Type u) [Field L] [Algebra K L]
    (x : (yoneda.obj (Over.mk (X ↘ Spec (.of K))) ⋙ uliftFunctor.{u + 1}).obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) :
    (abelJacobiMap (X ↘ Spec (.of K)) hx₀).app
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))) x = 1 := by
  let f := X ↘ Spec (.of K)
  let T : (Over (Spec (.of K)))ᵒᵖ :=
    Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  let z := (abelJacobiMapToPicZero f hx₀).app T x
  have hz : relativePicardDegreeZeroFunctor.mk f (Subtype.val z) z.2 = 1 :=
    (subsingleton_relativePicardDegreeZeroFunctor_obj_of_genus_eq_zero hg L).elim _ _
  calc (abelJacobiMap f hx₀).app T x = Subtype.val z :=
        (abelJacobiMapToPicZero_app_apply_val f hx₀ x).symm
    _ = (relativePicardDegreeZeroFunctorι f).app T
          (relativePicardDegreeZeroFunctor.mk f (Subtype.val z) z.2) :=
        (relativePicardDegreeZeroFunctorι_app_mk f (Subtype.val z) z.2).symm
    _ = 1 := by rw [hz, map_one]

namespace projectiveLine

/-- **Geometric connectedness of `ℙ¹_R`** over `Spec R` for any commutative ring `R`. -/
scoped instance instGeometricallyConnected (R : Type u) [CommRing R] :
    GeometricallyConnected (projectiveLine R ↘ Spec (.of R)) where
  geometrically_connectedSpace :=
    geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ by
      let _ : Algebra R K := (Spec.preimage x).hom.toAlgebra
      have hpb : IsPullback (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R K)
          (projectiveLine K ↘ Spec (.of K)) (projectiveLine R ↘ Spec (.of R)) x := by
        rw [← Spec.map_preimage x]
        exact TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection R K
      have : IsIntegral (projectiveLine K) := inferInstance
      exact hpb.isoPullback.hom.homeomorph.connectedSpace_iff.mp inferInstance

private lemma isSeparated_terminal_projectiveLine (L : Type u) [Field L] :
    IsSeparated (terminal.from (projectiveLine L)) := by
  rw [← terminal.comp_from (projectiveLine L ↘ Spec (.of L))]; infer_instance

private def twistingLineBundleClass (L : Type u) [Field L] (n : ℤ) :
    LineBundleClass (projectiveLine L) :=
  LineBundleClass.mk <| ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule L (Fin 2 → L)) n)
    inferInstance

private lemma lineBundleClass_eq_pullback_twisting_of_eulerDegree
    {L : Type u} [Field L] {Y : Scheme.{u}} [Y.Over (Spec (.of L))]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (e : Y ⟶ projectiveLine L) [IsIso e]
    (he : e ≫ (projectiveLine L ↘ Spec (.of L)) = Y ↘ Spec (.of L))
    {a : LineBundleClass Y} {n : ℤ} (hdeg : LineBundleClass.eulerDegree L a = n) :
    a = LineBundleClass.pullback e (twistingLineBundleClass L n) := by
  have : CompactSpace (projectiveLine L) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine L ↘ Spec (.of L))
  have := isSeparated_terminal_projectiveLine L
  have hinv : inv e ≫ (Y ↘ Spec (.of L)) = projectiveLine L ↘ Spec (.of L) := by
    rw [IsIso.inv_comp_eq, he]
  have hp1 : LineBundleClass.pullback (inv e) a = twistingLineBundleClass L n := by
    apply (TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv L).injective.comp
      Additive.ofMul.injective
    simp only [Function.comp_apply,
      TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
      LineBundleClass.eulerDegree_pullback_of_isIso _ hinv, hdeg, twistingLineBundleClass,
      LineBundleClass.eulerDegree_mk]
    exact (TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf L n).symm
  calc a = LineBundleClass.pullback (e ≫ inv e) a := by
          rw [IsIso.hom_inv_id, LineBundleClass.pullback_id]
    _ = LineBundleClass.pullback e (LineBundleClass.pullback (inv e) a) :=
          (LineBundleClass.pullback_comp _ _ _).symm
    _ = LineBundleClass.pullback e (twistingLineBundleClass L n) := by rw [hp1]

/-- The relative Picard class in `Pic_{ℙ¹_K/K}(Spec L)` induced by the twisting sheaf `𝒪(n)` on
`ℙ¹_L` along the canonical base-change identification `Spec L ×_{Spec K} ℙ¹_K ≅ ℙ¹_L`. -/
def twistingRelativePicardClass (K L : Type u) [Field K] [Field L] [Algebra K L] (n : ℤ) :
    (relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))) :=
  let hpb := TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection K L
  QuotientGroup.mk <| LineBundleClass.pullback hpb.flip.isoPullback.inv <|
    twistingLineBundleClass L n

/-- Fiber degree of `twistingRelativePicardClass K L n` equals `n` at any `L`-field point. -/
@[simp]
theorem relativePicardFiberDegree_twistingRelativePicardClass (K L : Type u) [Field K] [Field L]
    [Algebra K L] (n : ℤ) {Ω : Type u} [Field Ω] (ζ : Spec (.of Ω) ⟶ Spec (.of L)) :
    relativePicardFiberDegree (projectiveLine K ↘ Spec (.of K))
        (T := Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
        ζ (twistingRelativePicardClass K L n) = n := by
  let f := projectiveLine K ↘ Spec (.of K)
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let T : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk ξ)
  let hpb : IsPullback (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection K L)
      (projectiveLine L ↘ Spec (.of L)) f T.unop.hom :=
    TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection K L
  let Y := pullback T.unop.hom f
  let _ : Y.Over (Spec (.of L)) := ⟨pullback.fst T.unop.hom f⟩
  have : CompactSpace Y := compactSpace_pullback_mk f ξ
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_pullback_mk f ξ
  have : CompactSpace (projectiveLine L) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine L ↘ Spec (.of L))
  have := isSeparated_terminal_projectiveLine L
  have hiso_fst : hpb.flip.isoPullback.hom ≫ (Y ↘ Spec (.of L)) =
      projectiveLine L ↘ Spec (.of L) := hpb.flip.isoPullback_hom_fst
  have hiso_inv_fst : hpb.flip.isoPullback.inv ≫ (projectiveLine L ↘ Spec (.of L)) =
      Y ↘ Spec (.of L) := by rw [Iso.inv_comp_eq, hiso_fst]
  have heq : twistingRelativePicardClass K L n =
      QuotientGroup.mk (LineBundleClass.pullback hpb.flip.isoPullback.inv
        (twistingLineBundleClass L n)) := rfl
  rw [heq, relativePicardFiberDegree_mk_eq_eulerDegree f T.unop.hom ζ,
    LineBundleClass.eulerDegree_pullback_of_isIso _ hiso_inv_fst, twistingLineBundleClass,
    LineBundleClass.eulerDegree_mk]
  exact TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf L n

/-- Membership in `Pic^n_{ℙ¹_K/K}(Spec L)` holds iff the class equals `[𝒪(n)]` on `ℙ¹_L`. -/
theorem mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting (K L : Type u) [Field K] [Field L]
    [Algebra K L] (n : ℤ)
    (c : (relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) :
    c ∈ (relativePicardDegreeSubfunctor (projectiveLine K ↘ Spec (.of K)) n).obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))) ↔
      c = twistingRelativePicardClass K L n := by
  rw [mem_relativePicardDegreeSubfunctor_obj_iff]
  let f := projectiveLine K ↘ Spec (.of K)
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let T : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk ξ)
  let hpb : IsPullback (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection K L)
      (projectiveLine L ↘ Spec (.of L)) f T.unop.hom :=
    TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection K L
  let Y := pullback T.unop.hom f
  let _ : Y.Over (Spec (.of L)) := ⟨pullback.fst T.unop.hom f⟩
  have : CompactSpace Y := compactSpace_pullback_mk f ξ
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_pullback_mk f ξ
  have hiso_fst : hpb.flip.isoPullback.hom ≫ (Y ↘ Spec (.of L)) =
      projectiveLine L ↘ Spec (.of L) := hpb.flip.isoPullback_hom_fst
  refine ⟨fun hc ↦ ?_, ?_⟩
  · -- Step 1: evaluate the fiber degree of `c` at an algebraic closure of `L`, then identify
    -- the line bundle class on `Y` with `[𝒪(n)]` along `Y ≅ ℙ¹_L`.
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have hdegL : LineBundleClass.eulerDegree L a = n :=
      (relativePicardFiberDegree_mk_eq_eulerDegree f T.unop.hom
        (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))) a).symm.trans
        (hc (AlgebraicClosure L) _)
    exact congrArg QuotientGroup.mk <|
      lineBundleClass_eq_pullback_twisting_of_eulerDegree hpb.flip.isoPullback.inv
        (by rw [Iso.inv_comp_eq, hiso_fst]) hdegL
  · rintro rfl Ω _ _ ζ
    exact relativePicardFiberDegree_twistingRelativePicardClass K L n ζ

/-- The twisting class `twistingRelativePicardClass K L n` lies in `Pic^n_{ℙ¹_K/K}(Spec L)`. -/
theorem twistingRelativePicardClass_mem_relativePicardDegreeSubfunctor (K L : Type u)
    [Field K] [Field L] [Algebra K L] (n : ℤ) :
    twistingRelativePicardClass K L n ∈
      (relativePicardDegreeSubfunctor (projectiveLine K ↘ Spec (.of K)) n).obj
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))) :=
  (mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting K L n _).mpr rfl

/-- `twistingRelativePicardClass K L 0` is the trivial relative Picard class `1`. -/
@[simp]
theorem twistingRelativePicardClass_zero (K L : Type u) [Field K] [Field L] [Algebra K L] :
    twistingRelativePicardClass K L 0 = 1 :=
  ((mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting K L 0 1).mp
    (one_mem_relativePicardDegreeSubfunctor_zero_obj (projectiveLine K ↘ Spec (.of K)) _)).symm

/-- Multiplying twisting classes on `ℙ¹_K` adds their twist degrees. -/
theorem twistingRelativePicardClass_add (K L : Type u) [Field K] [Field L] [Algebra K L]
    (m n : ℤ) :
    twistingRelativePicardClass K L (m + n) =
      twistingRelativePicardClass K L m * twistingRelativePicardClass K L n :=
  ((mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting K L (m + n) _).mp
    (mul_mem_relativePicardDegreeSubfunctor_obj (projectiveLine K ↘ Spec (.of K))
      (twistingRelativePicardClass_mem_relativePicardDegreeSubfunctor K L m)
      (twistingRelativePicardClass_mem_relativePicardDegreeSubfunctor K L n))).symm

/-- Negating the twist degree inverts `twistingRelativePicardClass`. -/
theorem twistingRelativePicardClass_neg (K L : Type u) [Field K] [Field L] [Algebra K L] (n : ℤ) :
    twistingRelativePicardClass K L (-n) = (twistingRelativePicardClass K L n)⁻¹ :=
  ((mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting K L (-n) _).mp
    (inv_mem_relativePicardDegreeSubfunctor_obj (projectiveLine K ↘ Spec (.of K))
      (twistingRelativePicardClass_mem_relativePicardDegreeSubfunctor K L n))).symm

/-- **Uniqueness of degree-`n` relative Picard classes on `ℙ¹_K`** over any field extension
`L / K`, uniquely inhabited by `[𝒪(n)]` on `ℙ¹_L` (the singleton `{[𝒪(n)]}`). -/
@[instance_reducible]
def uniqueRelativePicardDegreeSubfunctorObj (K L : Type u) [Field K] [Field L] [Algebra K L]
    (n : ℤ) :
    Unique ((relativePicardDegreeSubfunctor (projectiveLine K ↘ Spec (.of K)) n).toFunctor.obj
      (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) where
  default := ⟨twistingRelativePicardClass K L n,
    (mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting K L n _).mpr rfl⟩
  uniq c := Subtype.ext <|
    (mem_relativePicardDegreeSubfunctor_obj_iff_eq_twisting K L n c.1).mp c.2

/-- The default element of `Pic^n_{ℙ¹_K/K}(Spec L)` is `twistingRelativePicardClass K L n`. -/
lemma uniqueRelativePicardDegreeSubfunctorObj_default_val (K L : Type u) [Field K] [Field L]
    [Algebra K L] (n : ℤ) :
    (Subtype.val (uniqueRelativePicardDegreeSubfunctorObj K L n).default :
      (relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) =
      twistingRelativePicardClass K L n := by rfl

/-- The relative Picard class of `𝒪(n)` on `ℙ¹_K` evaluated at `𝟙 (Spec K)`. -/
def twistingRelativePicardSpecClass (K : Type u) [Field K] (n : ℤ) :
    (relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) :=
  QuotientGroup.mk <| LineBundleClass.pullback
    (pullback.snd (Opposite.unop (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))).hom _)
    (twistingLineBundleClass K n)

/-- Fiber degree of `twistingRelativePicardSpecClass K n` at any `K`-field point equals `n`. -/
@[simp]
theorem relativePicardFiberDegree_twistingRelativePicardSpecClass (K : Type u) [Field K] (n : ℤ)
    {Ω : Type u} [Field Ω] (ζ : Spec (.of Ω) ⟶ Spec (.of K)) :
    relativePicardFiberDegree (projectiveLine K ↘ Spec (.of K))
        (T := Opposite.op (Over.mk (𝟙 (Spec (.of K)))))
        ζ (twistingRelativePicardSpecClass K n) = n := by
  let f := projectiveLine K ↘ Spec (.of K)
  let T : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk (𝟙 (Spec (.of K))))
  let Y := pullback T.unop.hom f
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst T.unop.hom f⟩
  let e : Y ⟶ projectiveLine K := pullback.snd T.unop.hom f
  have : IsIso T.unop.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
  have : IsIso e := inferInstance
  have he : e ≫ f = Y ↘ Spec (.of K) := pullback.condition.symm.trans (Category.comp_id _)
  have : CompactSpace (projectiveLine K) := QuasiCompact.compactSpace_of_compactSpace f
  have := isSeparated_terminal_projectiveLine K
  have : CompactSpace Y := compactSpace_pullback_mk f (𝟙 (Spec (.of K)))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_pullback_mk f (𝟙 (Spec (.of K)))
  have heq : twistingRelativePicardSpecClass K n =
      QuotientGroup.mk (LineBundleClass.pullback e (twistingLineBundleClass K n)) := rfl
  rw [heq, relativePicardFiberDegree_mk_eq_eulerDegree f (𝟙 (Spec (.of K))) ζ,
    LineBundleClass.eulerDegree_pullback_of_isIso (Y := Y) e he, twistingLineBundleClass,
    LineBundleClass.eulerDegree_mk]
  exact TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf K n

/-- **`Pic_{ℙ¹_K/K}(Spec K) ≃+ ℤ`** via fiber degree at `𝟙 (Spec K)`, with inverse `n ↦ [𝒪(n)]`.
-/
def relativePicardSpecAddEquiv (K : Type u) [Field K] :
    Additive ((relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) ≃+ ℤ :=
  let f := projectiveLine K ↘ Spec (.of K)
  let T : (Over (Spec (.of K)))ᵒᵖ := Opposite.op (Over.mk (𝟙 (Spec (.of K))))
  let Y := pullback T.unop.hom f
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst T.unop.hom f⟩
  let e : Y ⟶ projectiveLine K := pullback.snd T.unop.hom f
  have : IsIso T.unop.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
  have : IsIso e := inferInstance
  have he : e ≫ f = Y ↘ Spec (.of K) := pullback.condition.symm.trans (Category.comp_id _)
  have : CompactSpace Y := compactSpace_pullback_mk f (𝟙 (Spec (.of K)))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_pullback_mk f (𝟙 (Spec (.of K)))
  have hL : ∀ c : (relativePicardPresheaf f).obj T,
      twistingRelativePicardSpecClass K (relativePicardFiberDegree f (𝟙 (Spec (.of K))) c) = c := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    set n := relativePicardFiberDegree f (T := T) (𝟙 (Spec (.of K))) (QuotientGroup.mk a)
    have hn : LineBundleClass.eulerDegree K a = n :=
      (relativePicardFiberDegree_mk_eq_eulerDegree f (𝟙 (Spec (.of K)))
        (𝟙 (Spec (.of K))) a).symm
    exact congrArg QuotientGroup.mk
      (lineBundleClass_eq_pullback_twisting_of_eulerDegree e he hn).symm
  { toFun := fun c ↦ relativePicardFiberDegree f (𝟙 (Spec (.of K))) c.toMul
    invFun := fun n ↦ Additive.ofMul (twistingRelativePicardSpecClass K n)
    left_inv := fun c ↦ Additive.toMul.injective (by rw [toMul_ofMul]; exact hL c.toMul)
    right_inv := fun n ↦ by
      dsimp only
      rw [toMul_ofMul]
      exact relativePicardFiberDegree_twistingRelativePicardSpecClass K n (𝟙 (Spec (.of K)))
    map_add' := fun c₁ c₂ ↦ relativePicardFiberDegree_mul_of_smooth f (𝟙 (Spec (.of K)))
      c₁.toMul c₂.toMul }

/-- Applying `projectiveLine.relativePicardSpecAddEquiv K` computes fiber degree at `𝟙 (Spec K)`.
-/
@[simp, grind =]
lemma relativePicardSpecAddEquiv_apply (K : Type u) [Field K]
    (c : Additive ((relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K))))))) :
    relativePicardSpecAddEquiv K c =
      relativePicardFiberDegree (projectiveLine K ↘ Spec (.of K))
        (𝟙 (Spec (.of K))) c.toMul := by rfl

/-- The inverse of `projectiveLine.relativePicardSpecAddEquiv K` sends `n : ℤ` to the relative
Picard class `twistingRelativePicardSpecClass K n` of `𝒪(n)`. -/
@[simp, grind =]
lemma relativePicardSpecAddEquiv_symm_apply (K : Type u) [Field K] (n : ℤ) :
    (relativePicardSpecAddEquiv K).symm n =
      Additive.ofMul (twistingRelativePicardSpecClass K n) := by rfl

/-- `twistingRelativePicardSpecClass K 0` is the trivial relative Picard class `1`. -/
@[simp]
theorem twistingRelativePicardSpecClass_zero (K : Type u) [Field K] :
    twistingRelativePicardSpecClass K 0 = 1 := by
  have h := congrArg Additive.toMul ((relativePicardSpecAddEquiv K).symm.map_zero)
  simpa using h

/-- Multiplying twisting classes at `𝟙 (Spec K)` adds their twist degrees. -/
theorem twistingRelativePicardSpecClass_add (K : Type u) [Field K] (m n : ℤ) :
    twistingRelativePicardSpecClass K (m + n) =
      twistingRelativePicardSpecClass K m * twistingRelativePicardSpecClass K n := by
  have h := congrArg Additive.toMul ((relativePicardSpecAddEquiv K).symm.map_add m n)
  simpa using h

/-- Negating the twist degree inverts `twistingRelativePicardSpecClass`. -/
theorem twistingRelativePicardSpecClass_neg (K : Type u) [Field K] (n : ℤ) :
    twistingRelativePicardSpecClass K (-n) = (twistingRelativePicardSpecClass K n)⁻¹ := by
  have h := congrArg Additive.toMul ((relativePicardSpecAddEquiv K).symm.map_neg n)
  simpa using h

-- Non-vacuity and non-tautology witness on `ℙ¹_ℚ`: `[𝒪(1)] ∈ Pic^1` and `[𝒪(1)] ∉ Pic^0`.
example :
    ∃ c : (relativePicardPresheaf (projectiveLine ℚ ↘ Spec (.of ℚ))).obj
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ))))),
      c ∈ (relativePicardDegreeSubfunctor (projectiveLine ℚ ↘ Spec (.of ℚ)) 1).obj _ ∧
        c ∉ (relativePicardDegreeSubfunctor (projectiveLine ℚ ↘ Spec (.of ℚ)) 0).obj _ := by
  refine ⟨twistingRelativePicardClass ℚ ℚ 1,
    twistingRelativePicardClass_mem_relativePicardDegreeSubfunctor ℚ ℚ 1, fun h0 ↦ ?_⟩
  let T : (Over (Spec (.of ℚ)))ᵒᵖ :=
    Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ))))
  have : Nonempty ↥T.unop.left := inferInstanceAs (Nonempty (Spec (.of ℚ)))
  exact Disjoint.ne_of_mem
    (disjoint_relativePicardDegreeSubfunctor_obj _ (by decide : (1 : ℤ) ≠ 0) T)
    (twistingRelativePicardClass_mem_relativePicardDegreeSubfunctor ℚ ℚ 1) h0 rfl

end projectiveLine

end GenusZeroAndProjectiveLine

end

end PaperLib.AlgebraicGeometry
