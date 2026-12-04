/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Analysis.Complex.Circle
import TauCeti.Topology.Algebra.Group.Units.Real

/-!
# Monoidal Fundamental Groupoids and Homotopy Groups of Topological Groups

Pointwise multiplication on a topological monoid `M` upgrades `_root_.FundamentalGroupoid M` into
a monoidal category (`monoidalCategoryOfMonoid`), into a braided and symmetric monoidal category
when `M` is commutative (`symmetricCategoryOfCommMonoid`), and upgrades continuous monoid
homomorphisms into monoidal and braided functors (`monoidalMapOfMonoidHom`,
`braidedMapOfMonoidHom`).

On any topological group `G` (without connectivity hypotheses), translations and inversion induce
groupoid automorphisms in `Grpd`, hom-set bijections normalizing the source to `1`, and group
isomorphisms at every basepoint `g : G`. Hence `_root_.FundamentalGroup G g` and `π_ (n + 1) G g`
are globally abelian, inversion acts as `α ↦ α⁻¹` on `_root_.FundamentalGroup G 1`, and inner
conjugation acts trivially along the identity path component.

In positive dimensions (`[Nonempty N]`), every generalized loop and boundary-relative homotopy lies
in `pathComponent x`, giving inclusion isomorphisms for any `S ⊇ pathComponent x`, for
`_root_.Subgroup.connectedComponentOfOne G`, and for any subgroup `G₀ ≤ H ≤ G`. Finally, comparing
spheres separates `n = 0` (`S¹`, nontrivial `π_ 1`) from `n ≥ 1` (`S^{n + 2}`, `Subsingleton`
`π_ 1`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.FundamentalGroupoid.monoidalCategoryStructOfMonoid`, `monoidalCategoryOfMonoid`,
  `braidedCategoryOfCommMonoid`, `symmetricCategoryOfCommMonoid`, `coreMonoidalMapOfMonoidHom`,
  `monoidalMapOfMonoidHom`, `braidedMapOfMonoidHom`: monoidal/braided structures and functors.
- `PaperLib.FundamentalGroupoid.homeomorphIso`, `mulLeftIso`, `mulRightIso`, `invIso`,
  `homEquivHomOneLeft`, `homEquivHomOneRight`: groupoid automorphisms and hom-set bijections.
- `PaperLib.FundamentalGroup.mulLeftOneEquiv`, `mulRightOneEquiv`, `commGroupOfIsTopologicalGroup`,
  `conjOneEquiv`: translation, global commutativity, and conjugation automorphisms on `π₁`.
- `PaperLib.HomotopyGroup.commGroupOfIsTopologicalGroup`, `mulLeftOneEquiv`, `conjEquiv`,
  `inclusionMulEquivOfPathComponentSubset`, `connectedComponentOfOneInclusionMulEquiv`,
  `subgroupConnectedComponentOfOneToAmbientMulEquiv`, and
  `PaperLib.Subgroup.connectedComponentOfOneContinuousMulEquiv`: higher homotopy groups,
  conjugation, and identity-component inclusions.

## Main results

- `PaperLib.FundamentalGroup.mul_comm_of_isTopologicalGroup`, `map_inv_eq_inv`,
  `mulLeftOneEquiv_trans_mulRightOneEquiv_symm`,
  `mulLeftOneEquiv_eq_mulRightOneEquiv_of_joined_one`.
- `PaperLib.HomotopyGroup.mul_comm_of_isTopologicalGroup`, `mul_comm_of_isTopologicalGroup_at`,
  `conjEquiv_eq_refl_of_joined_one`, `subgroupConnectedComponentOfOneToAmbientMulEquiv_eq_trans`.
- `PaperLib.GenLoop.range_subset_pathComponent`, `homotopyRel_range_subset_pathComponent`,
  `PaperLib.Subgroup.map_connectedComponentOfOne_eq_of_le`.
- `PaperLib.HomotopyGroup.subsingleton_pi1_sphere`, `subsingleton_pi1_sphere_of_ge`,
  `nontrivial_pi1_circle`, `nontrivial_pi1_sphere_complex`,
  `nontrivial_pi1_sphere_euclidean_fin_two`: sphere simple-connectivity threshold and witnesses.

## References

* [R. Brown, *Topology and groupoids*][brown06] (2006), BookSurge, Deganwy, Chapter 6.
* [R. Brown and C. B. Spencer, *G-groupoids, crossed modules and the fundamental groupoid of a
  topological group*][brownspencer76] (1976), Nederl. Akad. Wetensch. Proc. Ser. A **79** /
  Indag. Math. **38**, 296–302.
* [S. Mac Lane, *Categories for the working mathematician*][maclane78] (1978), Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York–Berlin.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Sections 1.1 and 4.1 (Corollary 4.9), ISBN 0-521-79540-0, Zbl 1044.55001.
* [J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*][serre1951] (1951),
  Ann. of Math. (2) **54**, 425–505, doi:10.2307/1969485.

## Tags

topological group, fundamental groupoid, monoidal category, homotopy group, conjugation,
identity component, sphere
-/

public section

noncomputable section

namespace PaperLib

/-! ### Monoidal and Symmetric Monoidal Fundamental Groupoids of Topological Monoids -/

namespace FundamentalGroupoid

universe u v

open CategoryTheory MonoidalCategory
open _root_.FundamentalGroupoid (fundamentalGroupoidFunctor id_eq_path_refl comp_eq map_map)

/-- Two pointwise equal continuous paths `p : Path a₁ b₁` and `q : Path a₂ b₂` have equal sources
`a₁ = a₂`. -/
theorem eq_source_of_forall_apply_eq {X : Type u} [TopologicalSpace X]
    {a₁ b₁ a₂ b₂ : X} {p : Path a₁ b₁} {q : Path a₂ b₂} (hpq : ∀ t, p t = q t) :
    a₁ = a₂ :=
  p.source.symm.trans ((hpq 0).trans q.source)

/-- Two pointwise equal continuous paths `p : Path a₁ b₁` and `q : Path a₂ b₂` have equal targets
`b₁ = b₂`. -/
theorem eq_target_of_forall_apply_eq {X : Type u} [TopologicalSpace X]
    {a₁ b₁ a₂ b₂ : X} {p : Path a₁ b₁} {q : Path a₂ b₂} (hpq : ∀ t, p t = q t) :
    b₁ = b₂ :=
  p.target.symm.trans ((hpq 1).trans q.target)

/-- **Coherence of equality-transport morphisms under pointwise path identities.** If `p` and `q`
agree at every `t`, then `[p] ≫ eqToHom hb = eqToHom ha ≫ [q]` in `_root_.FundamentalGroupoid X`. -/
theorem eq_comp_eqToHom_of_pointwise {X : Type u} [TopologicalSpace X]
    {a₁ b₁ a₂ b₂ : X} (p : Path a₁ b₁) (q : Path a₂ b₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hpq : ∀ t, p t = q t) :
    (Path.Homotopic.Quotient.mk p :
        _root_.FundamentalGroupoid.mk a₁ ⟶ _root_.FundamentalGroupoid.mk b₁) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk hb) =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk ha) ≫
        (Path.Homotopic.Quotient.mk q :
          _root_.FundamentalGroupoid.mk a₂ ⟶ _root_.FundamentalGroupoid.mk b₂) := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hpq))

section Monoid

variable {M : Type u} [Monoid M] [TopologicalSpace M] [ContinuousMul M]

variable (M) in
/-- Multiplication on a topological monoid `M` as a bundled continuous map `C(M × M, M)`. -/
@[expose] def mulContinuousMap : C(M × M, M) :=
  ⟨fun p ↦ p.1 * p.2, continuous_mul⟩

variable (M) in
/-- Evaluation formula for `FundamentalGroupoid.mulContinuousMap M`. -/
@[simp, grind =]
theorem mulContinuousMap_apply (p : M × M) : mulContinuousMap M p = p.1 * p.2 := rfl

/-- Pointwise product of path homotopy classes in a topological monoid `M`. -/
def pathMul {x₁ y₁ x₂ y₂ : _root_.FundamentalGroupoid M} (p : x₁ ⟶ y₁) (q : x₂ ⟶ y₂) :
    _root_.FundamentalGroupoid.mk (x₁.as * x₂.as) ⟶
      _root_.FundamentalGroupoid.mk (y₁.as * y₂.as) :=
  (Path.Homotopic.prod p q).map (mulContinuousMap M)

/-- Explicit definition of `FundamentalGroupoid.pathMul`. -/
theorem pathMul_def {x₁ y₁ x₂ y₂ : _root_.FundamentalGroupoid M} (p : x₁ ⟶ y₁) (q : x₂ ⟶ y₂) :
    pathMul p q = (Path.Homotopic.prod p q).map (mulContinuousMap M) := by rfl

/-- Pointwise product of two path homotopy classes represented by concrete paths `p` and `q`. -/
@[simp, grind =]
theorem pathMul_mk {a₁ b₁ a₂ b₂ : M} (p : Path a₁ b₁) (q : Path a₂ b₂) :
    pathMul (Path.Homotopic.Quotient.mk p :
        _root_.FundamentalGroupoid.mk a₁ ⟶ _root_.FundamentalGroupoid.mk b₁)
      (Path.Homotopic.Quotient.mk q :
        _root_.FundamentalGroupoid.mk a₂ ⟶ _root_.FundamentalGroupoid.mk b₂) =
      Path.Homotopic.Quotient.mk ((p.prod q).map continuous_mul) := by rfl

/-- Pointwise product of identity morphisms in `_root_.FundamentalGroupoid M` is an identity. -/
@[simp, grind =]
theorem pathMul_id (x y : _root_.FundamentalGroupoid M) :
    pathMul (𝟙 x) (𝟙 y) = 𝟙 (_root_.FundamentalGroupoid.mk (x.as * y.as)) := by
  rcases x with ⟨a⟩
  rcases y with ⟨b⟩
  simp only [id_eq_path_refl, Path.Homotopic.Quotient.mk''_eq_mk, pathMul_mk]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- Interchange of `FundamentalGroupoid.pathMul` with composition. -/
@[reassoc]
theorem pathMul_comp {x₁ y₁ z₁ x₂ y₂ z₂ : _root_.FundamentalGroupoid M}
    (p : x₁ ⟶ y₁) (p' : y₁ ⟶ z₁) (q : x₂ ⟶ y₂) (q' : y₂ ⟶ z₂) :
    pathMul (p ≫ p') (q ≫ q') = pathMul p q ≫ pathMul p' q' := by
  rw [pathMul_def, pathMul_def, pathMul_def, comp_eq, comp_eq,
    ← Path.Homotopic.comp_prod_eq_prod_comp]
  exact (_root_.FundamentalGroupoid.map (mulContinuousMap M)).map_comp
    (X := ⟨(x₁.as, x₂.as)⟩) (Y := ⟨(y₁.as, y₂.as)⟩) (Z := ⟨(z₁.as, z₂.as)⟩)
    (Path.Homotopic.prod p q) (Path.Homotopic.prod p' q')

/-- Pointwise path multiplication sends equality-transport morphisms along `ha` and `hb` to the
equality-transport morphism along `congrArg₂ (· * ·) ha hb`. -/
@[simp, grind =]
theorem pathMul_eqToHom {a a' b b' : M} (ha : a = a') (hb : b = b') :
    pathMul (eqToHom (congrArg _root_.FundamentalGroupoid.mk ha))
        (eqToHom (congrArg _root_.FundamentalGroupoid.mk hb)) =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (congrArg₂ (· * ·) ha hb)) := by
  subst ha hb
  exact pathMul_id _ _

private lemma pathMul_eqToHom_id {a b : M} (h : a = b) (c : M) :
    pathMul (eqToHom (congrArg _root_.FundamentalGroupoid.mk h))
        (𝟙 (_root_.FundamentalGroupoid.mk c)) =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (congrArg (· * c) h)) :=
  pathMul_eqToHom h rfl

private lemma pathMul_id_eqToHom (a : M) {b c : M} (h : b = c) :
    pathMul (𝟙 (_root_.FundamentalGroupoid.mk a))
        (eqToHom (congrArg _root_.FundamentalGroupoid.mk h)) =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (congrArg (a * ·) h)) :=
  pathMul_eqToHom rfl h

private lemma pathMul_id_mk (a : M) {b₁ b₂ : M} (p : Path b₁ b₂) :
    pathMul (𝟙 (_root_.FundamentalGroupoid.mk a))
        (Path.Homotopic.Quotient.mk p :
          _root_.FundamentalGroupoid.mk b₁ ⟶ _root_.FundamentalGroupoid.mk b₂) =
      Path.Homotopic.Quotient.mk (((Path.refl a).prod p).map continuous_mul) := by
  simp only [id_eq_path_refl, Path.Homotopic.Quotient.mk''_eq_mk, pathMul_mk]

private lemma pathMul_mk_id {a₁ a₂ : M} (p : Path a₁ a₂) (b : M) :
    pathMul
        (Path.Homotopic.Quotient.mk p :
          _root_.FundamentalGroupoid.mk a₁ ⟶ _root_.FundamentalGroupoid.mk a₂)
        (𝟙 (_root_.FundamentalGroupoid.mk b)) =
      Path.Homotopic.Quotient.mk ((p.prod (Path.refl b)).map continuous_mul) := by
  simp only [id_eq_path_refl, Path.Homotopic.Quotient.mk''_eq_mk, pathMul_mk]

variable (M)

/-- Monoidal category data on `_root_.FundamentalGroupoid M` via pointwise path multiplication and
equality-transport associator/unitors. -/
@[expose, instance_reducible]
def monoidalCategoryStructOfMonoid : MonoidalCategoryStruct (_root_.FundamentalGroupoid M) where
  tensorObj x y := ⟨x.as * y.as⟩
  whiskerLeft x {_ _} f := pathMul (𝟙 x) f
  whiskerRight {_ _} f y := pathMul f (𝟙 y)
  tensorHom f g := pathMul f g
  tensorUnit := ⟨1⟩
  associator x y z := eqToIso (congrArg _root_.FundamentalGroupoid.mk (mul_assoc x.as y.as z.as))
  leftUnitor x := eqToIso (congrArg _root_.FundamentalGroupoid.mk (one_mul x.as))
  rightUnitor x := eqToIso (congrArg _root_.FundamentalGroupoid.mk (mul_one x.as))

scoped[PaperLib.FundamentalGroupoid] attribute [instance] monoidalCategoryStructOfMonoid

open scoped PaperLib.FundamentalGroupoid

/-- Underlying point of `x ⊗ y` in `_root_.FundamentalGroupoid M`. -/
@[simp, grind =]
theorem tensorObj_as (x y : _root_.FundamentalGroupoid M) : (x ⊗ y).as = x.as * y.as := rfl

/-- Underlying point of the monoidal unit `𝟙_ (_root_.FundamentalGroupoid M)` is `1 : M`. -/
@[simp, grind =]
theorem tensorUnit_as : (𝟙_ (_root_.FundamentalGroupoid M)).as = 1 := rfl

/-- Left whiskering `x ◁ f` equals `pathMul (𝟙 x) f`. -/
@[simp, grind =]
theorem whiskerLeft_eq (x : _root_.FundamentalGroupoid M) {y₁ y₂ : _root_.FundamentalGroupoid M}
    (f : y₁ ⟶ y₂) : (x ◁ f) = pathMul (𝟙 x) f := rfl

/-- Right whiskering `f ▷ y` equals `pathMul f (𝟙 y)`. -/
@[simp, grind =]
theorem whiskerRight_eq {x₁ x₂ : _root_.FundamentalGroupoid M} (f : x₁ ⟶ x₂)
    (y : _root_.FundamentalGroupoid M) : (f ▷ y) = pathMul f (𝟙 y) := rfl

/-- Tensor product of morphisms `f ⊗ₘ g` equals `pathMul f g`. -/
@[simp, grind =]
theorem tensorHom_eq {x₁ y₁ x₂ y₂ : _root_.FundamentalGroupoid M} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    (f ⊗ₘ g) = pathMul f g := rfl

/-- Forward morphism of the associator `α_ x y z`. -/
@[simp, grind =]
theorem associator_hom_eq (x y z : _root_.FundamentalGroupoid M) :
    (α_ x y z).hom = eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_assoc x.as y.as z.as)) :=
  rfl

/-- Inverse morphism of the associator `α_ x y z`. -/
@[simp, grind =]
theorem associator_inv_eq (x y z : _root_.FundamentalGroupoid M) :
    (α_ x y z).inv =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_assoc x.as y.as z.as).symm) := rfl

/-- Forward morphism of the left unitor `λ_ x`. -/
@[simp, grind =]
theorem leftUnitor_hom_eq (x : _root_.FundamentalGroupoid M) :
    (λ_ x).hom = eqToHom (congrArg _root_.FundamentalGroupoid.mk (one_mul x.as)) := rfl

/-- Inverse morphism of the left unitor `λ_ x`. -/
@[simp, grind =]
theorem leftUnitor_inv_eq (x : _root_.FundamentalGroupoid M) :
    (λ_ x).inv = eqToHom (congrArg _root_.FundamentalGroupoid.mk (one_mul x.as).symm) := rfl

/-- Forward morphism of the right unitor `ρ_ x`. -/
@[simp, grind =]
theorem rightUnitor_hom_eq (x : _root_.FundamentalGroupoid M) :
    (ρ_ x).hom = eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_one x.as)) := rfl

/-- Inverse morphism of the right unitor `ρ_ x`. -/
@[simp, grind =]
theorem rightUnitor_inv_eq (x : _root_.FundamentalGroupoid M) :
    (ρ_ x).inv = eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_one x.as).symm) := rfl

/-- **The fundamental groupoid of a topological monoid is a monoidal category** under pointwise
path multiplication. -/
@[expose, instance_reducible]
def monoidalCategoryOfMonoid : MonoidalCategory (_root_.FundamentalGroupoid M) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun x₁ x₂ ↦ pathMul_id x₁ x₂)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ (pathMul_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := by
      rintro ⟨x₁⟩ ⟨x₂⟩ ⟨x₃⟩ ⟨y₁⟩ ⟨y₂⟩ ⟨y₃⟩ f₁ f₂ f₃
      induction f₁ using Path.Homotopic.Quotient.ind with | mk p₁ => ?_
      induction f₂ using Path.Homotopic.Quotient.ind with | mk p₂ => ?_
      induction f₃ using Path.Homotopic.Quotient.ind with | mk p₃ => ?_
      simp only [tensorHom_eq, associator_hom_eq, pathMul_mk]
      exact eq_comp_eqToHom_of_pointwise _ _ (mul_assoc x₁ x₂ x₃) (mul_assoc y₁ y₂ y₃)
        fun t ↦ mul_assoc (p₁ t) (p₂ t) (p₃ t))
    (leftUnitor_naturality := by
      rintro ⟨x⟩ ⟨y⟩ f
      induction f using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [tensorHom_eq, leftUnitor_hom_eq]
      exact (congrArg (· ≫ _) (pathMul_id_mk 1 p)).trans
        (eq_comp_eqToHom_of_pointwise _ _ (one_mul x) (one_mul y) fun t ↦ one_mul (p t)))
    (rightUnitor_naturality := by
      rintro ⟨x⟩ ⟨y⟩ f
      induction f using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [tensorHom_eq, rightUnitor_hom_eq]
      exact (congrArg (· ≫ _) (pathMul_mk_id p 1)).trans
        (eq_comp_eqToHom_of_pointwise _ _ (mul_one x) (mul_one y) fun t ↦ mul_one (p t)))
    (pentagon := by
      rintro ⟨w⟩ ⟨x⟩ ⟨y⟩ ⟨z⟩
      simp only [associator_hom_eq, tensorHom_eq, tensorObj_as]
      rw [pathMul_eqToHom_id (mul_assoc w x y) z, pathMul_id_eqToHom w (mul_assoc x y z),
        eqToHom_trans, eqToHom_trans, eqToHom_trans])
    (triangle := by
      rintro ⟨x⟩ ⟨y⟩
      simp only [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, tensorHom_eq]
      rw [pathMul_id_eqToHom x (one_mul y), pathMul_eqToHom_id (mul_one x) y, eqToHom_trans])

scoped[PaperLib.FundamentalGroupoid] attribute [instance] monoidalCategoryOfMonoid

end Monoid

section CommMonoid

open scoped PaperLib.FundamentalGroupoid

variable (M : Type u) [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]

/-- Braided monoidal structure on `_root_.FundamentalGroupoid M` for a commutative topological
monoid `M`, with braiding given by `eqToIso` along `mul_comm`. -/
@[expose, instance_reducible]
def braidedCategoryOfCommMonoid : BraidedCategory (_root_.FundamentalGroupoid M) where
  braiding x y := eqToIso (congrArg _root_.FundamentalGroupoid.mk (mul_comm x.as y.as))
  braiding_naturality_right := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ f
    induction f using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [whiskerLeft_eq, whiskerRight_eq]
    rw [pathMul_id_mk x p, pathMul_mk_id p x]
    exact eq_comp_eqToHom_of_pointwise _ _ (mul_comm x y) (mul_comm x z) fun t ↦ mul_comm x (p t)
  braiding_naturality_left := by
    rintro ⟨x⟩ ⟨y⟩ f ⟨z⟩
    induction f using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [whiskerLeft_eq, whiskerRight_eq]
    rw [pathMul_mk_id p z, pathMul_id_mk z p]
    exact eq_comp_eqToHom_of_pointwise _ _ (mul_comm x z) (mul_comm y z) fun t ↦ mul_comm (p t) z
  hexagon_forward := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    simp only [associator_hom_eq, whiskerRight_eq, whiskerLeft_eq, eqToIso.hom]
    rw [pathMul_eqToHom_id (mul_comm x y) z, pathMul_id_eqToHom y (mul_comm x z)]
    simp only [eqToHom_trans]
  hexagon_reverse := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    simp only [associator_inv_eq, whiskerRight_eq, whiskerLeft_eq, eqToIso.hom]
    rw [pathMul_id_eqToHom x (mul_comm y z), pathMul_eqToHom_id (mul_comm x z) y]
    simp only [eqToHom_trans]

scoped[PaperLib.FundamentalGroupoid] attribute [instance] braidedCategoryOfCommMonoid

/-- Forward morphism of the braiding `β_ x y`. -/
@[simp, grind =]
theorem braiding_hom_eq (x y : _root_.FundamentalGroupoid M) :
    (β_ x y).hom = eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_comm x.as y.as)) := rfl

/-- Inverse morphism of the braiding `β_ x y`. -/
@[simp, grind =]
theorem braiding_inv_eq (x y : _root_.FundamentalGroupoid M) :
    (β_ x y).inv = eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_comm y.as x.as)) := rfl

/-- **The fundamental groupoid of a commutative topological monoid is symmetric monoidal.** -/
@[expose, instance_reducible]
def symmetricCategoryOfCommMonoid : SymmetricCategory (_root_.FundamentalGroupoid M) where
  symmetry x y := by rw [braiding_hom_eq, braiding_hom_eq, eqToHom_trans, eqToHom_refl]

scoped[PaperLib.FundamentalGroupoid] attribute [instance] symmetricCategoryOfCommMonoid

end CommMonoid

section MonoidHom

open scoped PaperLib.FundamentalGroupoid

variable {M : Type u} {N : Type v} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
  [Monoid N] [TopologicalSpace N] [ContinuousMul N]

/-- `Functor.CoreMonoidal` witness equipping `_root_.FundamentalGroupoid.map ⟨φ, hφ⟩` with unit
and tensorator `eqToIso`s for a continuous monoid homomorphism `φ : M →* N`. -/
@[expose]
def coreMonoidalMapOfMonoidHom (φ : M →* N) (hφ : Continuous φ) :
    (_root_.FundamentalGroupoid.map ⟨φ, hφ⟩).CoreMonoidal where
  εIso := eqToIso (congrArg _root_.FundamentalGroupoid.mk φ.map_one.symm)
  μIso x y := eqToIso (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul x.as y.as).symm)
  μIso_hom_natural_left := by
    rintro ⟨x⟩ ⟨y⟩ f ⟨x'⟩
    induction f using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [whiskerRight_eq, map_map]
    change pathMul ((Path.Homotopic.Quotient.mk p).map ⟨φ, hφ⟩)
        (𝟙 (_root_.FundamentalGroupoid.mk (φ x'))) ≫ _ =
      _ ≫ (pathMul (Path.Homotopic.Quotient.mk p) (𝟙 (_root_.FundamentalGroupoid.mk x'))).map
        ⟨φ, hφ⟩
    rw [← Path.Homotopic.Quotient.mk_map, pathMul_mk_id, pathMul_mk_id,
      ← Path.Homotopic.Quotient.mk_map]
    exact eq_comp_eqToHom_of_pointwise _ _ (φ.map_mul x x').symm (φ.map_mul y x').symm
      fun t ↦ (φ.map_mul (p t) x').symm
  μIso_hom_natural_right := by
    rintro ⟨x⟩ ⟨y⟩ ⟨x'⟩ f
    induction f using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [whiskerLeft_eq, map_map]
    change pathMul (𝟙 (_root_.FundamentalGroupoid.mk (φ x')))
        ((Path.Homotopic.Quotient.mk p).map ⟨φ, hφ⟩) ≫ _ =
      _ ≫ (pathMul (𝟙 (_root_.FundamentalGroupoid.mk x')) (Path.Homotopic.Quotient.mk p)).map
        ⟨φ, hφ⟩
    rw [← Path.Homotopic.Quotient.mk_map, pathMul_id_mk, pathMul_id_mk,
      ← Path.Homotopic.Quotient.mk_map]
    exact eq_comp_eqToHom_of_pointwise _ _ (φ.map_mul x' x).symm (φ.map_mul x' y).symm
      fun t ↦ (φ.map_mul x' (p t)).symm
  associativity := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    simp only [whiskerRight_eq, whiskerLeft_eq, associator_hom_eq, eqToHom_map]
    change pathMul (eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul x y).symm))
          (𝟙 (_root_.FundamentalGroupoid.mk (φ z))) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul (x * y) z).symm) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (congrArg φ (mul_assoc x y z))) =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_assoc (φ x) (φ y) (φ z))) ≫
        pathMul (𝟙 (_root_.FundamentalGroupoid.mk (φ x)))
          (eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul y z).symm)) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul x (y * z)).symm)
    rw [pathMul_eqToHom_id (φ.map_mul x y).symm (φ z),
      pathMul_id_eqToHom (φ x) (φ.map_mul y z).symm]
    simp only [eqToHom_trans]
  left_unitality := by
    rintro ⟨x⟩
    simp only [whiskerRight_eq, leftUnitor_hom_eq, eqToHom_map]
    change eqToHom (congrArg _root_.FundamentalGroupoid.mk (one_mul (φ x))) =
      pathMul (eqToHom (congrArg _root_.FundamentalGroupoid.mk φ.map_one.symm))
          (𝟙 (_root_.FundamentalGroupoid.mk (φ x))) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul 1 x).symm) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (congrArg φ (one_mul x)))
    rw [pathMul_eqToHom_id φ.map_one.symm (φ x)]; simp only [eqToHom_trans]
  right_unitality := by
    rintro ⟨x⟩
    simp only [whiskerLeft_eq, rightUnitor_hom_eq, eqToHom_map]
    change eqToHom (congrArg _root_.FundamentalGroupoid.mk (mul_one (φ x))) =
      pathMul (𝟙 (_root_.FundamentalGroupoid.mk (φ x)))
          (eqToHom (congrArg _root_.FundamentalGroupoid.mk φ.map_one.symm)) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul x 1).symm) ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (congrArg φ (mul_one x)))
    rw [pathMul_id_eqToHom (φ x) φ.map_one.symm]; simp only [eqToHom_trans]

/-- **Every continuous monoid homomorphism induces a monoidal functor between fundamental
groupoids.** -/
@[expose, instance_reducible]
def monoidalMapOfMonoidHom (φ : M →* N) (hφ : Continuous φ) :
    (_root_.FundamentalGroupoid.map ⟨φ, hφ⟩).Monoidal :=
  (coreMonoidalMapOfMonoidHom φ hφ).toMonoidal

/-- Lax unit morphism `ε` of `FundamentalGroupoid.monoidalMapOfMonoidHom φ hφ`. -/
@[simp, grind =]
theorem monoidalMapOfMonoidHom_ε (φ : M →* N) (hφ : Continuous φ) :
    (monoidalMapOfMonoidHom φ hφ).toLaxMonoidal.ε =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk φ.map_one.symm) := rfl

/-- Lax tensorator `μ x y` of `FundamentalGroupoid.monoidalMapOfMonoidHom φ hφ`. -/
@[simp, grind =]
theorem monoidalMapOfMonoidHom_μ (φ : M →* N) (hφ : Continuous φ)
    (x y : _root_.FundamentalGroupoid M) :
    (monoidalMapOfMonoidHom φ hφ).toLaxMonoidal.μ x y =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul x.as y.as).symm) := rfl

/-- Oplax counit morphism `η` of `FundamentalGroupoid.monoidalMapOfMonoidHom φ hφ`. -/
@[simp, grind =]
theorem monoidalMapOfMonoidHom_η (φ : M →* N) (hφ : Continuous φ) :
    (monoidalMapOfMonoidHom φ hφ).toOplaxMonoidal.η =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk φ.map_one) := rfl

/-- Oplax cotensorator `δ x y` of `FundamentalGroupoid.monoidalMapOfMonoidHom φ hφ`. -/
@[simp, grind =]
theorem monoidalMapOfMonoidHom_δ (φ : M →* N) (hφ : Continuous φ)
    (x y : _root_.FundamentalGroupoid M) :
    (monoidalMapOfMonoidHom φ hφ).toOplaxMonoidal.δ x y =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (φ.map_mul x.as y.as)) := rfl

end MonoidHom

section CommMonoidHom

open scoped PaperLib.FundamentalGroupoid

variable {M : Type u} {N : Type v} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
  [CommMonoid N] [TopologicalSpace N] [ContinuousMul N]

/-- Every continuous monoid homomorphism between commutative topological monoids induces a braided
monoidal functor `_root_.FundamentalGroupoid.map ⟨φ, hφ⟩`. -/
@[expose, instance_reducible]
def braidedMapOfMonoidHom (φ : M →* N) (hφ : Continuous φ) :
    (_root_.FundamentalGroupoid.map ⟨φ, hφ⟩).Braided :=
  { toMonoidal := monoidalMapOfMonoidHom φ hφ
    braided := by
      rintro ⟨x⟩ ⟨y⟩
      erw [monoidalMapOfMonoidHom_μ, monoidalMapOfMonoidHom_μ, braiding_hom_eq, braiding_hom_eq]
      rw [eqToHom_map]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm }

end CommMonoidHom

/-! ### Translation Equivalences, Global Commutativity, and Adjoint Action -/

section TopologicalGroup

/-- Any homeomorphism `e : X ≃ₜ Y` induces an isomorphism of bundled fundamental groupoids in
`Grpd`. -/
@[expose]
def homeomorphIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Grpd.of (_root_.FundamentalGroupoid X) ≅ Grpd.of (_root_.FundamentalGroupoid Y) :=
  fundamentalGroupoidFunctor.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)

/-- Forward morphism of `FundamentalGroupoid.homeomorphIso e`. -/
@[simp, grind =]
theorem homeomorphIso_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (homeomorphIso e).hom = _root_.FundamentalGroupoid.map ⟨e, e.continuous⟩ := by rfl

/-- Inverse morphism of `FundamentalGroupoid.homeomorphIso e`. -/
@[simp, grind =]
theorem homeomorphIso_inv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (homeomorphIso e).inv = _root_.FundamentalGroupoid.map ⟨e.symm, e.symm.continuous⟩ := by rfl

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation by `g : G` as an automorphism of `_root_.FundamentalGroupoid G` in `Grpd`. -/
def mulLeftIso (g : G) :
    Grpd.of (_root_.FundamentalGroupoid G) ≅ Grpd.of (_root_.FundamentalGroupoid G) :=
  homeomorphIso (Homeomorph.mulLeft g)

/-- Explicit definition of `FundamentalGroupoid.mulLeftIso`. -/
theorem mulLeftIso_def (g : G) : mulLeftIso g = homeomorphIso (Homeomorph.mulLeft g) := by rfl

/-- Forward morphism of `FundamentalGroupoid.mulLeftIso g`. -/
@[simp, grind =]
theorem mulLeftIso_hom (g : G) :
    (mulLeftIso g).hom = _root_.FundamentalGroupoid.map ⟨(g * ·), continuous_const_mul g⟩ := by
  rw [mulLeftIso_def, homeomorphIso_hom]; congr 1

/-- Inverse morphism of `FundamentalGroupoid.mulLeftIso g`. -/
@[simp, grind =]
theorem mulLeftIso_inv (g : G) :
    (mulLeftIso g).inv =
      _root_.FundamentalGroupoid.map ⟨(g⁻¹ * ·), continuous_const_mul g⁻¹⟩ := by
  rw [mulLeftIso_def, homeomorphIso_inv]; congr 1

/-- Right translation by `g : G` as an automorphism of `_root_.FundamentalGroupoid G` in `Grpd`. -/
def mulRightIso (g : G) :
    Grpd.of (_root_.FundamentalGroupoid G) ≅ Grpd.of (_root_.FundamentalGroupoid G) :=
  homeomorphIso (Homeomorph.mulRight g)

/-- Explicit definition of `FundamentalGroupoid.mulRightIso`. -/
theorem mulRightIso_def (g : G) : mulRightIso g = homeomorphIso (Homeomorph.mulRight g) := by rfl

/-- Forward morphism of `FundamentalGroupoid.mulRightIso g`. -/
@[simp, grind =]
theorem mulRightIso_hom (g : G) :
    (mulRightIso g).hom = _root_.FundamentalGroupoid.map ⟨(· * g), continuous_mul_const g⟩ := by
  rw [mulRightIso_def, homeomorphIso_hom]; congr 1

/-- Inverse morphism of `FundamentalGroupoid.mulRightIso g`. -/
@[simp, grind =]
theorem mulRightIso_inv (g : G) :
    (mulRightIso g).inv =
      _root_.FundamentalGroupoid.map ⟨(· * g⁻¹), continuous_mul_const g⁻¹⟩ := by
  rw [mulRightIso_def, homeomorphIso_inv]; congr 1

variable (G) in
/-- Group inversion as an involutive automorphism of `_root_.FundamentalGroupoid G` in `Grpd`. -/
def invIso :
    Grpd.of (_root_.FundamentalGroupoid G) ≅ Grpd.of (_root_.FundamentalGroupoid G) :=
  homeomorphIso (Homeomorph.inv G)

/-- Explicit definition of `FundamentalGroupoid.invIso`. -/
theorem invIso_def : invIso G = homeomorphIso (Homeomorph.inv G) := by rfl

/-- Forward morphism of `FundamentalGroupoid.invIso G`. -/
@[simp, grind =]
theorem invIso_hom :
    (invIso G).hom = _root_.FundamentalGroupoid.map ⟨Inv.inv, continuous_inv⟩ := by
  rw [invIso_def, homeomorphIso_hom]; congr 1

/-- Inverse morphism of `FundamentalGroupoid.invIso G`. -/
@[simp, grind =]
theorem invIso_inv :
    (invIso G).inv = _root_.FundamentalGroupoid.map ⟨Inv.inv, continuous_inv⟩ := by
  rw [invIso_def, homeomorphIso_inv]; congr 1

omit [Group G] [IsTopologicalGroup G] in
private lemma path_map_cast_comp_eq_self {a b a' b' : G} {f g : C(G, G)}
    {ha : a' = f a} {hb : b' = f b} {ha' : a = g a'} {hb' : b = g b'}
    (hfg : ∀ x, g (f x) = x) (p : Path.Homotopic.Quotient a b) :
    (((p.map f).cast ha hb).map g).cast ha' hb' = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ hfg (γ t)))

/-- Left-translation bijection between path homotopy classes `a ⟶ b` and `1 ⟶ a⁻¹ * b`. -/
def homEquivHomOneLeft (a b : G) :
    (_root_.FundamentalGroupoid.mk a ⟶ _root_.FundamentalGroupoid.mk b) ≃
      (_root_.FundamentalGroupoid.mk (1 : G) ⟶ _root_.FundamentalGroupoid.mk (a⁻¹ * b)) where
  toFun p := (Path.Homotopic.Quotient.map p ⟨(a⁻¹ * ·), continuous_const_mul a⁻¹⟩).cast
    (inv_mul_cancel a).symm rfl
  invFun q := (Path.Homotopic.Quotient.map q ⟨(a * ·), continuous_const_mul a⟩).cast
    (mul_one a).symm (mul_inv_cancel_left a b).symm
  left_inv p := path_map_cast_comp_eq_self (fun x ↦ mul_inv_cancel_left a x) p
  right_inv q := path_map_cast_comp_eq_self (fun x ↦ inv_mul_cancel_left a x) q

/-- Forward evaluation formula for `FundamentalGroupoid.homEquivHomOneLeft a b`. -/
@[simp, grind =]
theorem homEquivHomOneLeft_apply (a b : G)
    (p : _root_.FundamentalGroupoid.mk a ⟶ _root_.FundamentalGroupoid.mk b) :
    homEquivHomOneLeft a b p =
      (Path.Homotopic.Quotient.map p ⟨(a⁻¹ * ·), continuous_const_mul a⁻¹⟩).cast
        (inv_mul_cancel a).symm rfl := by rfl

/-- Inverse evaluation formula for `FundamentalGroupoid.homEquivHomOneLeft a b`. -/
@[simp, grind =]
theorem homEquivHomOneLeft_symm_apply (a b : G)
    (q : _root_.FundamentalGroupoid.mk (1 : G) ⟶ _root_.FundamentalGroupoid.mk (a⁻¹ * b)) :
    (homEquivHomOneLeft a b).symm q =
      (Path.Homotopic.Quotient.map q ⟨(a * ·), continuous_const_mul a⟩).cast
        (mul_one a).symm (mul_inv_cancel_left a b).symm := by rfl

/-- Right-translation bijection between path homotopy classes `a ⟶ b` and `1 ⟶ b * a⁻¹`. -/
def homEquivHomOneRight (a b : G) :
    (_root_.FundamentalGroupoid.mk a ⟶ _root_.FundamentalGroupoid.mk b) ≃
      (_root_.FundamentalGroupoid.mk (1 : G) ⟶ _root_.FundamentalGroupoid.mk (b * a⁻¹)) where
  toFun p := (Path.Homotopic.Quotient.map p ⟨(· * a⁻¹), continuous_mul_const a⁻¹⟩).cast
    (mul_inv_cancel a).symm rfl
  invFun q := (Path.Homotopic.Quotient.map q ⟨(· * a), continuous_mul_const a⟩).cast
    (one_mul a).symm (inv_mul_cancel_right b a).symm
  left_inv p := path_map_cast_comp_eq_self (fun x ↦ inv_mul_cancel_right x a) p
  right_inv q := path_map_cast_comp_eq_self (fun x ↦ mul_inv_cancel_right x a) q

/-- Forward evaluation formula for `FundamentalGroupoid.homEquivHomOneRight a b`. -/
@[simp, grind =]
theorem homEquivHomOneRight_apply (a b : G)
    (p : _root_.FundamentalGroupoid.mk a ⟶ _root_.FundamentalGroupoid.mk b) :
    homEquivHomOneRight a b p =
      (Path.Homotopic.Quotient.map p ⟨(· * a⁻¹), continuous_mul_const a⁻¹⟩).cast
        (mul_inv_cancel a).symm rfl := by rfl

/-- Inverse evaluation formula for `FundamentalGroupoid.homEquivHomOneRight a b`. -/
@[simp, grind =]
theorem homEquivHomOneRight_symm_apply (a b : G)
    (q : _root_.FundamentalGroupoid.mk (1 : G) ⟶ _root_.FundamentalGroupoid.mk (b * a⁻¹)) :
    (homEquivHomOneRight a b).symm q =
      (Path.Homotopic.Quotient.map q ⟨(· * a), continuous_mul_const a⟩).cast
        (one_mul a).symm (inv_mul_cancel_right b a).symm := by rfl

end TopologicalGroup

end FundamentalGroupoid

namespace FundamentalGroup

universe u

open _root_.FundamentalGroup (fromPath mapOfEq mapOfEq_apply mapOfEq_congr mapOfEq_comp
  homeomorphMulEquivOfEq homeomorphMulEquivOfEq_apply homeomorphMulEquivOfEq_symm_apply
  cast_map_prod_mul)

section TopologicalGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation by `g` induces `_root_.FundamentalGroup G 1 ≃* _root_.FundamentalGroup G g`. -/
def mulLeftOneEquiv (g : G) : _root_.FundamentalGroup G 1 ≃* _root_.FundamentalGroup G g :=
  homeomorphMulEquivOfEq (Homeomorph.mulLeft g) (show (Homeomorph.mulLeft g) 1 = g from mul_one g)

/-- Explicit definition of `FundamentalGroup.mulLeftOneEquiv`. -/
theorem mulLeftOneEquiv_def (g : G) :
    mulLeftOneEquiv g =
      homeomorphMulEquivOfEq (Homeomorph.mulLeft g)
        (show (Homeomorph.mulLeft g) 1 = g from mul_one g) := by rfl

/-- Action of `FundamentalGroup.mulLeftOneEquiv g` on a loop `γ` at `1 : G`. -/
@[simp, grind =]
theorem mulLeftOneEquiv_fromPath (g : G) (γ : Path (1 : G) 1) :
    mulLeftOneEquiv g (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.map (continuous_const_mul g)).cast (mul_one g).symm (mul_one g).symm)) := by
  rw [mulLeftOneEquiv, homeomorphMulEquivOfEq_apply, mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]; rfl

/-- Action of `(FundamentalGroup.mulLeftOneEquiv g).symm` on a loop `γ` at `g`. -/
@[simp, grind =]
theorem mulLeftOneEquiv_symm_fromPath (g : G) (γ : Path g g) :
    (mulLeftOneEquiv g).symm (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.map (continuous_const_mul g⁻¹)).cast
          (inv_mul_cancel g).symm (inv_mul_cancel g).symm)) := by
  rw [mulLeftOneEquiv, homeomorphMulEquivOfEq_symm_apply, mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]; rfl

/-- Right translation by `g` induces `_root_.FundamentalGroup G 1 ≃* _root_.FundamentalGroup G g`.
-/
def mulRightOneEquiv (g : G) : _root_.FundamentalGroup G 1 ≃* _root_.FundamentalGroup G g :=
  homeomorphMulEquivOfEq (Homeomorph.mulRight g) (show (Homeomorph.mulRight g) 1 = g from one_mul g)

/-- Explicit definition of `FundamentalGroup.mulRightOneEquiv`. -/
theorem mulRightOneEquiv_def (g : G) :
    mulRightOneEquiv g =
      homeomorphMulEquivOfEq (Homeomorph.mulRight g)
        (show (Homeomorph.mulRight g) 1 = g from one_mul g) := by rfl

/-- Action of `FundamentalGroup.mulRightOneEquiv g` on a loop `γ` at `1 : G`. -/
@[simp, grind =]
theorem mulRightOneEquiv_fromPath (g : G) (γ : Path (1 : G) 1) :
    mulRightOneEquiv g (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.map (continuous_mul_const g)).cast (one_mul g).symm (one_mul g).symm)) := by
  rw [mulRightOneEquiv, homeomorphMulEquivOfEq_apply, mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]; rfl

/-- Action of `(FundamentalGroup.mulRightOneEquiv g).symm` on a loop `γ` at `g`. -/
@[simp, grind =]
theorem mulRightOneEquiv_symm_fromPath (g : G) (γ : Path g g) :
    (mulRightOneEquiv g).symm (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((γ.map (continuous_mul_const g⁻¹)).cast
          (mul_inv_cancel g).symm (mul_inv_cancel g).symm)) := by
  rw [mulRightOneEquiv, homeomorphMulEquivOfEq_symm_apply, mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]; rfl

/-- **Global commutativity of fundamental groups of a topological group.** For any topological
group `G` (even if disconnected) and every basepoint `g : G`, `_root_.FundamentalGroup G g` is
abelian. -/
theorem mul_comm_of_isTopologicalGroup {g : G} (a b : _root_.FundamentalGroup G g) :
    a * b = b * a := by
  apply (mulLeftOneEquiv g).symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- Commutative group structure on `_root_.FundamentalGroup G g` at any `g : G`. -/
@[expose, instance_reducible]
def commGroupOfIsTopologicalGroup (g : G) : CommGroup (_root_.FundamentalGroup G g) :=
  { (inferInstance : Group (_root_.FundamentalGroup G g)) with
    mul_comm := mul_comm_of_isTopologicalGroup }

/-- **Topological group inversion acts as group inversion on `_root_.FundamentalGroup G 1`.** -/
theorem map_inv_eq_inv (α : _root_.FundamentalGroup G 1) :
    mapOfEq ⟨Inv.inv, continuous_inv⟩ inv_one α = α⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← cast_map_prod_mul]
  obtain ⟨α⟩ := α
  induction α using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [mapOfEq_apply]
  ext
  change (((Path.Homotopic.prod
        (((Path.Homotopic.Quotient.mk γ).map ⟨Inv.inv, continuous_inv⟩).cast
          inv_one.symm inv_one.symm)
        (Path.Homotopic.Quotient.mk γ)).map
          ⟨fun x : G × G ↦ x.1 * x.2, continuous_mul⟩).cast
      (mul_one 1).symm (mul_one 1).symm) =
    Path.Homotopic.Quotient.refl 1
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.prod_lift, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_refl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ inv_mul_cancel (γ t)))

/-- Conjugation `x ↦ g * x * g⁻¹` on a topological group `G` as a bundled continuous map. -/
def conjContinuousMap (g : G) : C(G, G) :=
  ⟨fun x ↦ g * x * g⁻¹, by fun_prop⟩

/-- Evaluation formula for `FundamentalGroup.conjContinuousMap g`. -/
@[simp, grind =]
theorem conjContinuousMap_apply (g x : G) : conjContinuousMap g x = g * x * g⁻¹ := by rfl

/-- Conjugation `x ↦ g * x * g⁻¹` on a topological group `G` as a homeomorphism `G ≃ₜ G`. -/
def conjHomeomorph (g : G) : G ≃ₜ G :=
  (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)

/-- Explicit definition of `FundamentalGroup.conjHomeomorph`. -/
theorem conjHomeomorph_def (g : G) :
    conjHomeomorph g = (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹) := by rfl

/-- Evaluation formula for `FundamentalGroup.conjHomeomorph g`. -/
@[simp, grind =]
theorem conjHomeomorph_apply (g x : G) : conjHomeomorph g x = g * x * g⁻¹ := by rfl

/-- Inverse evaluation formula for `FundamentalGroup.conjHomeomorph g`. -/
@[simp, grind =]
theorem conjHomeomorph_symm_apply (g x : G) : (conjHomeomorph g).symm x = g⁻¹ * x * g := by
  change (Homeomorph.mulLeft g).symm ((Homeomorph.mulRight g⁻¹).symm x) = g⁻¹ * x * g
  simp only [Homeomorph.mulRight_symm, Homeomorph.mulLeft_symm, inv_inv, Homeomorph.coe_mulRight,
    Homeomorph.coe_mulLeft, mul_assoc]

/-- Adjoint automorphism of `_root_.FundamentalGroup G 1` induced by conjugation. -/
def conjOneEquiv (g : G) : _root_.FundamentalGroup G 1 ≃* _root_.FundamentalGroup G 1 :=
  homeomorphMulEquivOfEq (conjHomeomorph g) (show conjHomeomorph g 1 = 1 by simp)

/-- Evaluation of `FundamentalGroup.conjOneEquiv g` via `_root_.FundamentalGroup.mapOfEq`. -/
@[simp, grind =]
theorem conjOneEquiv_apply (g : G) (α : _root_.FundamentalGroup G 1) :
    conjOneEquiv g α = mapOfEq (conjContinuousMap g) (by simp) α := by
  rw [conjOneEquiv, homeomorphMulEquivOfEq_apply]
  exact mapOfEq_congr (by ext x; rfl) _ _ α

/-- Action of `FundamentalGroup.conjOneEquiv g` on the class of a loop `γ` at `1 : G`. -/
@[grind =]
theorem conjOneEquiv_fromPath (g : G) (γ : Path (1 : G) 1) :
    conjOneEquiv g (fromPath ⟦γ⟧) =
      fromPath ⟦(γ.map (conjContinuousMap g).continuous).cast (by simp) (by simp)⟧ := by
  rw [conjOneEquiv_apply, mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.mk''_eq_mk, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]

/-- **Adjoint discrepancy**: left then inverse right translation equals `conjOneEquiv g`. -/
theorem mulLeftOneEquiv_trans_mulRightOneEquiv_symm (g : G) :
    (mulLeftOneEquiv g).trans (mulRightOneEquiv g).symm = conjOneEquiv g := by
  ext α : 1
  rw [MulEquiv.trans_apply, mulLeftOneEquiv, mulRightOneEquiv, conjOneEquiv,
    homeomorphMulEquivOfEq_apply, homeomorphMulEquivOfEq_symm_apply, homeomorphMulEquivOfEq_apply,
    mapOfEq_comp]
  exact mapOfEq_congr (by ext x; rfl) _ _ α

/-- **Triviality of the adjoint action on the identity path component.** Whenever `Joined 1 g`,
`conjOneEquiv g = MulEquiv.refl (_root_.FundamentalGroup G 1)`. -/
theorem conjOneEquiv_eq_refl_of_joined_one {g : G} (hg : Joined (1 : G) g) :
    conjOneEquiv g = MulEquiv.refl (_root_.FundamentalGroup G 1) := by
  let γ : Path (1 : G) g := hg.somePath
  have h1 : conjContinuousMap g 1 = 1 := by simp
  ext α : 1
  obtain ⟨p⟩ := α
  induction p using Path.Homotopic.Quotient.ind with | mk δ => ?_
  rw [conjOneEquiv_apply, MulEquiv.refl_apply, mapOfEq_apply]
  ext
  change ((Path.Homotopic.Quotient.mk δ).map (conjContinuousMap g)).cast h1.symm h1.symm =
    Path.Homotopic.Quotient.mk δ
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine (Path.Homotopic.Quotient.eq.mpr ⟨{
    toFun := fun q ↦ γ q.1 * δ q.2 * (γ q.1)⁻¹
    continuous_toFun := by fun_prop
    map_zero_left := fun s ↦ by simp [γ.source]
    map_one_left := fun s ↦ by rw [γ.target]; rfl
    prop' := fun t s hs ↦ by rcases hs with rfl | rfl <;> simp }⟩).symm

/-- **Left and right translation isomorphisms agree along the identity path component.** -/
theorem mulLeftOneEquiv_eq_mulRightOneEquiv_of_joined_one {g : G} (hg : Joined (1 : G) g) :
    mulLeftOneEquiv g = mulRightOneEquiv g := by
  ext α : 1
  apply (mulRightOneEquiv g).symm.injective
  rw [MulEquiv.symm_apply_apply, ← MulEquiv.trans_apply,
    mulLeftOneEquiv_trans_mulRightOneEquiv_symm, conjOneEquiv_eq_refl_of_joined_one hg,
    MulEquiv.refl_apply]

/-- In a path-connected topological group `G`, inner conjugation `conjOneEquiv g` is trivial. -/
theorem conjOneEquiv_eq_refl_of_pathConnected [PathConnectedSpace G] (g : G) :
    conjOneEquiv g = MulEquiv.refl (_root_.FundamentalGroup G 1) :=
  conjOneEquiv_eq_refl_of_joined_one (PathConnectedSpace.joined 1 g)

/-- In a path-connected topological group `G`, left and right translation induce the same
isomorphism `_root_.FundamentalGroup G 1 ≃* _root_.FundamentalGroup G g`. -/
theorem mulLeftOneEquiv_eq_mulRightOneEquiv_of_pathConnected [PathConnectedSpace G] (g : G) :
    mulLeftOneEquiv g = mulRightOneEquiv g :=
  mulLeftOneEquiv_eq_mulRightOneEquiv_of_joined_one (PathConnectedSpace.joined 1 g)

end TopologicalGroup

section Witness

/-- **Non-vacuity witness for topological-group fundamental groups**: `Metric.sphere (0 : ℂ) 1`
is a nontrivial topological group with nontrivial, globally abelian fundamental groups. -/
theorem exists_nontrivial_topologicalGroup_fundamentalGroup :
    ∃ (G : Type) (grp : Group G) (tG : TopologicalSpace G) (_ : @IsTopologicalGroup G tG grp),
      Nontrivial G ∧
        Nontrivial (@_root_.FundamentalGroup G tG (@One.one G grp.toOne)) ∧
        ∀ (g : G) (a b : @_root_.FundamentalGroup G tG g), a * b = b * a := by
  refine ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance,
    ⟨⟨_root_.Circle.homeomorphSphere 1, _root_.Circle.homeomorphSphere (-1),
      _root_.Circle.homeomorphSphere.injective.ne (_root_.Circle.neg_ne_self 1).symm⟩⟩, ?_,
    fun g a b ↦ mul_comm_of_isTopologicalGroup a b⟩
  have : Nontrivial (_root_.FundamentalGroup _root_.Circle 1) :=
    _root_.Circle.nontrivial_fundamentalGroup 1
  exact (homeomorphMulEquivOfEq _root_.Circle.homeomorphSphere
    (Subtype.ext (_root_.Circle.coe_homeomorphSphere_apply 1) :
      _root_.Circle.homeomorphSphere 1 = (1 : Metric.sphere (0 : ℂ) 1))).symm.toEquiv.nontrivial

end Witness

end FundamentalGroup

/-! ### Path-Component Confinement and Identity-Component Subgroup Isomorphisms -/

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace GenLoop

open _root_.GenLoop (apply_mem_pathComponent)

section PathComponent

variable {N X : Type*} [TopologicalSpace X] {x : X}

/-- In positive dimensions (`[Nonempty N]`), the range of `p : Ω^ N X x` lies in
`pathComponent x`. -/
theorem range_subset_pathComponent [Nonempty N] (p : Ω^ N X x) :
    Set.range p ⊆ pathComponent x := by
  rintro _ ⟨t, rfl⟩
  exact apply_mem_pathComponent p t

/-- In positive dimensions (`[Nonempty N]`), the range of `p : Ω^ N X x` lies in
`connectedComponent x`. -/
theorem range_subset_connectedComponent [Nonempty N] (p : Ω^ N X x) :
    Set.range p ⊆ connectedComponent x :=
  (range_subset_pathComponent p).trans (pathComponent_subset_component x)

/-- In positive dimensions (`[Nonempty N]`), every value of a boundary-relative homotopy
`H : HomotopyRel p q (Cube.boundary N)` lies in `pathComponent x`. -/
theorem homotopyRel_apply_mem_pathComponent [Nonempty N] {p q : Ω^ N X x}
    (H : (p : C(I^N, X)).HomotopyRel q (Cube.boundary N)) (z : I × I^N) :
    H z ∈ pathComponent x := by
  obtain ⟨i⟩ := ‹Nonempty N›
  have : PathConnectedSpace I :=
    (Set.projIcc_surjective (zero_le_one : (0 : ℝ) ≤ 1)).pathConnectedSpace continuous_projIcc
  have h0 : H (0, 0) = x :=
    (H.eq_fst 0 ⟨i, Or.inl rfl⟩).trans (_root_.GenLoop.boundary p 0 ⟨i, Or.inl rfl⟩)
  have h := (PathConnectedSpace.joined ((0 : I), (0 : I^N)) z).map H.continuous
  rwa [h0] at h

/-- In positive dimensions (`[Nonempty N]`), the range of a boundary-relative homotopy lies in
`pathComponent x`. -/
theorem homotopyRel_range_subset_pathComponent [Nonempty N] {p q : Ω^ N X x}
    (H : (p : C(I^N, X)).HomotopyRel q (Cube.boundary N)) :
    Set.range H ⊆ pathComponent x := by
  rintro _ ⟨z, rfl⟩
  exact homotopyRel_apply_mem_pathComponent H z

/-- In positive dimensions (`[Nonempty N]`), the range of a boundary-relative homotopy lies in
`connectedComponent x`. -/
theorem homotopyRel_range_subset_connectedComponent [Nonempty N] {p q : Ω^ N X x}
    (H : (p : C(I^N, X)).HomotopyRel q (Cube.boundary N)) :
    Set.range H ⊆ connectedComponent x :=
  (homotopyRel_range_subset_pathComponent H).trans (pathComponent_subset_component x)

end PathComponent

end GenLoop

namespace Subgroup

open _root_.Subgroup (connectedComponentOfOne map_connectedComponentOfOne_le)

section ConnectedComponentOfOne

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `connectedComponentOfOne G ≤ H`, then `connectedComponentOfOne H` maps onto
`connectedComponentOfOne G` under `H.subtype`. -/
theorem map_connectedComponentOfOne_eq_of_le {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) :
    (connectedComponentOfOne H).map H.subtype = connectedComponentOfOne G := by
  refine le_antisymm (map_connectedComponentOfOne_le continuous_subtype_val) ?_
  intro g hg
  have himg :
      (Subtype.val : H → G) '' ((Subtype.val : H → G) ⁻¹' connectedComponent (1 : G)) =
        connectedComponent (1 : G) :=
    Set.image_preimage_eq_iff.mpr fun y hy ↦ by rw [Subtype.range_coe]; exact hH hy
  have hpre : IsPreconnected ((Subtype.val : H → G) ⁻¹' connectedComponent (1 : G)) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      (himg.symm ▸ isPreconnected_connectedComponent)
  have hmem : (⟨g, hH hg⟩ : H) ∈ connectedComponentOfOne H :=
    hpre.subset_connectedComponent
      (show (1 : H) ∈ (Subtype.val : H → G) ⁻¹' connectedComponent 1 from mem_connectedComponent) hg
  exact ⟨⟨g, hH hg⟩, hmem, rfl⟩

/-- Any element of `connectedComponentOfOne H` coerces into `connectedComponentOfOne G` when
`connectedComponentOfOne G ≤ H`. -/
theorem coe_mem_connectedComponentOfOne_of_le {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) {x : H} (hx : x ∈ connectedComponentOfOne H) :
    (x : G) ∈ connectedComponentOfOne G := by
  have hx' : (x : G) ∈ (connectedComponentOfOne H).map H.subtype := ⟨x, hx, rfl⟩
  rwa [map_connectedComponentOfOne_eq_of_le hH] at hx'

/-- Any element of `connectedComponentOfOne G` belongs to `connectedComponentOfOne H` when
`connectedComponentOfOne G ≤ H`. -/
theorem mk_mem_connectedComponentOfOne_of_le {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) {y : G} (hy : y ∈ connectedComponentOfOne G) :
    (⟨y, hH hy⟩ : H) ∈ connectedComponentOfOne H := by
  have hy' : y ∈ (connectedComponentOfOne H).map H.subtype := by
    rw [map_connectedComponentOfOne_eq_of_le hH]
    exact hy
  obtain ⟨⟨z, hzH⟩, hz, hzx⟩ := hy'
  have hEq : (⟨y, hH hy⟩ : H) = ⟨z, hzH⟩ := Subtype.ext hzx.symm
  rwa [hEq]

/-- **Topological-group isomorphism of identity components.** When `connectedComponentOfOne G ≤ H`,
`H.subtype` restricts to `connectedComponentOfOne H ≃ₜ* connectedComponentOfOne G`. -/
@[expose] def connectedComponentOfOneContinuousMulEquiv {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) :
    connectedComponentOfOne H ≃ₜ* connectedComponentOfOne G where
  toFun x := ⟨x.1.1, coe_mem_connectedComponentOfOne_of_le hH x.2⟩
  invFun y := ⟨⟨y.1, hH y.2⟩, mk_mem_connectedComponentOfOne_of_le hH y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Evaluation of `Subgroup.connectedComponentOfOneContinuousMulEquiv`. -/
@[simp, grind =]
theorem coe_connectedComponentOfOneContinuousMulEquiv_apply {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) (x : connectedComponentOfOne H) :
    ((connectedComponentOfOneContinuousMulEquiv hH x : connectedComponentOfOne G) : G) = x := rfl

/-- Inverse evaluation of `Subgroup.connectedComponentOfOneContinuousMulEquiv`. -/
@[simp, grind =]
theorem coe_connectedComponentOfOneContinuousMulEquiv_symm_apply {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) (y : connectedComponentOfOne G) :
    (((connectedComponentOfOneContinuousMulEquiv hH).symm y : connectedComponentOfOne H) : G) =
      y := rfl

end ConnectedComponentOfOne

end Subgroup

/-! ### Higher Homotopy Groups, Inclusions, Sphere Thresholds, and Witnesses -/

namespace HomotopyGroup

open _root_.HomotopyGroup (pi1MulEquivFundamentalGroup homeomorphMulEquivOfEq homeomorphEquivOfEq
  map mapHom bijective_map_subtypeVal_of_pathComponent_subset map_congr map_id_apply map_comp_apply
  map_map_of_comp_eq_id)
open _root_.Subgroup (connectedComponentOfOne coe_connectedComponentOfOne
  map_connectedComponentOfOne_le connectedComponentOfOne_eq_top)

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Commutativity of `π_ (n + 1) G 1` for every `n : ℕ`.** -/
theorem mul_comm_of_isTopologicalGroup {n : ℕ} (a b : π_ (n + 1) G 1) : a * b = b * a := by
  cases n with
  | zero =>
    apply (pi1MulEquivFundamentalGroup (X := G) (x := (1 : G))).injective
    rw [_root_.map_mul, _root_.map_mul]
    exact FundamentalGroup.mul_comm_of_isTopologicalGroup _ _
  | succ k =>
    exact mul_comm a b

variable (G) in
/-- Commutative group structure on `π_ (n + 1) G 1` for every `n : ℕ`. -/
@[expose, instance_reducible]
def commGroupOfIsTopologicalGroup (n : ℕ) : CommGroup (π_ (n + 1) G 1) :=
  { (inferInstance : Group (π_ (n + 1) G 1)) with
    mul_comm := mul_comm_of_isTopologicalGroup }

/-- Left translation by `g : G` induces `_root_.HomotopyGroup N G 1 ≃* _root_.HomotopyGroup N G g`.
-/
@[expose] def mulLeftOneEquiv {N : Type*} [DecidableEq N] [Nonempty N] (g : G) :
    _root_.HomotopyGroup N G 1 ≃* _root_.HomotopyGroup N G g :=
  homeomorphMulEquivOfEq (Homeomorph.mulLeft g) (mul_one g)

/-- Explicit definitional formula for `HomotopyGroup.mulLeftOneEquiv`. -/
theorem mulLeftOneEquiv_def {N : Type*} [DecidableEq N] [Nonempty N] (g : G) :
    mulLeftOneEquiv (N := N) g = homeomorphMulEquivOfEq (Homeomorph.mulLeft g) (mul_one g) := rfl

/-- Evaluation formula for `HomotopyGroup.mulLeftOneEquiv g`. -/
@[simp, grind =]
theorem mulLeftOneEquiv_apply {N : Type*} [DecidableEq N] [Nonempty N] (g : G)
    (α : _root_.HomotopyGroup N G 1) :
    mulLeftOneEquiv g α = map ⟨(g * ·), continuous_const_mul g⟩ (mul_one g) α := rfl

/-- Commutativity of `π_ (n + 1) G g` at an arbitrary basepoint `g : G`. -/
theorem mul_comm_of_isTopologicalGroup_at {n : ℕ} {g : G} (a b : π_ (n + 1) G g) :
    a * b = b * a := by
  apply (mulLeftOneEquiv (N := Fin (n + 1)) g).symm.injective
  rw [_root_.map_mul, _root_.map_mul]
  exact mul_comm_of_isTopologicalGroup _ _

/-- Inner conjugation `x ↦ g * x * g⁻¹` induces an automorphism of `_root_.HomotopyGroup N G 1`. -/
@[expose] def conjEquiv {N : Type*} [DecidableEq N] [Nonempty N] (g : G) :
    _root_.HomotopyGroup N G 1 ≃* _root_.HomotopyGroup N G 1 :=
  homeomorphMulEquivOfEq ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)) (by simp)

/-- Explicit definitional formula for `HomotopyGroup.conjEquiv`. -/
theorem conjEquiv_def {N : Type*} [DecidableEq N] [Nonempty N] (g : G) :
    conjEquiv (N := N) g =
      homeomorphMulEquivOfEq ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)) (by simp) :=
  rfl

/-- Evaluation of `HomotopyGroup.conjEquiv g` via `_root_.HomotopyGroup.map`. -/
@[simp, grind =]
theorem conjEquiv_apply {N : Type*} [DecidableEq N] [Nonempty N] (g : G)
    (α : _root_.HomotopyGroup N G 1) :
    conjEquiv g α = map ⟨fun x ↦ g * x * g⁻¹, by fun_prop⟩ (by simp) α := rfl

/-- Action of `HomotopyGroup.conjEquiv g` on a quotient class `⟦p⟧`. -/
@[simp, grind =]
theorem conjEquiv_mk {N : Type*} [DecidableEq N] [Nonempty N] (g : G) (p : Ω^ N G 1) :
    conjEquiv g (⟦p⟧ : _root_.HomotopyGroup N G 1) =
      ⟦_root_.GenLoop.map ⟨fun x ↦ g * x * g⁻¹, by fun_prop⟩ (by simp) p⟧ := rfl

/-- Conjugation by `1 : G` induces the identity automorphism on `_root_.HomotopyGroup N G 1`. -/
@[simp, grind =]
theorem conjEquiv_one {N : Type*} [DecidableEq N] [Nonempty N] :
    conjEquiv (N := N) (1 : G) = MulEquiv.refl (_root_.HomotopyGroup N G 1) := by
  ext α
  rw [conjEquiv_apply, MulEquiv.refl_apply]
  refine (map_congr ?_ (by simp) rfl α).trans (map_id_apply α)
  ext x; simp

/-- Conjugation by `g * h` composes the conjugation automorphisms in order. -/
theorem conjEquiv_mul {N : Type*} [DecidableEq N] [Nonempty N] (g h : G) :
    conjEquiv (N := N) (g * h) = (conjEquiv (N := N) h).trans (conjEquiv (N := N) g) := by
  ext α
  rw [MulEquiv.trans_apply, conjEquiv_apply, conjEquiv_apply, conjEquiv_apply, map_comp_apply]
  refine map_congr ?_ (by simp) (by simp) α
  ext x; simp [mul_assoc, mul_inv_rev]

/-- Pointwise evaluation of `HomotopyGroup.conjEquiv (g * h)`. -/
@[grind =]
theorem conjEquiv_mul_apply {N : Type*} [DecidableEq N] [Nonempty N] (g h : G)
    (α : _root_.HomotopyGroup N G 1) :
    conjEquiv (g * h) α = conjEquiv g (conjEquiv h α) := by
  rw [conjEquiv_mul, MulEquiv.trans_apply]

/-- The inverse of `HomotopyGroup.conjEquiv g` is `HomotopyGroup.conjEquiv g⁻¹`. -/
@[simp, grind =]
theorem conjEquiv_symm {N : Type*} [DecidableEq N] [Nonempty N] (g : G) :
    (conjEquiv (N := N) g).symm = conjEquiv (N := N) g⁻¹ := by
  ext α
  apply (conjEquiv (N := N) g).injective
  rw [MulEquiv.apply_symm_apply, ← conjEquiv_mul_apply, mul_inv_cancel, conjEquiv_one,
    MulEquiv.refl_apply]

/-- **Triviality of conjugation on the identity path component.** Whenever `Joined 1 g`,
`conjEquiv g = MulEquiv.refl (_root_.HomotopyGroup N G 1)`. -/
theorem conjEquiv_eq_refl_of_joined_one {N : Type*} [DecidableEq N] [Nonempty N]
    {g : G} (hg : Joined (1 : G) g) :
    conjEquiv (N := N) g = MulEquiv.refl (_root_.HomotopyGroup N G 1) := by
  let γ : Path (1 : G) g := hg.somePath
  ext α
  refine Quotient.inductionOn α fun p ↦ ?_
  refine (Quotient.sound (_root_.GenLoop.homotopic_of_continuousMap
    ⟨fun q : I × (I^N) ↦ γ q.1 * p q.2 * (γ q.1)⁻¹, by fun_prop⟩
    (fun z ↦ ?_) (fun z ↦ ?_) (fun t z hz ↦ ?_))).symm
  · change γ 0 * p z * (γ 0)⁻¹ = p z; rw [γ.source, one_mul, inv_one, mul_one]
  · change γ 1 * p z * (γ 1)⁻¹ = _; rw [γ.target, _root_.GenLoop.map_apply]; rfl
  · change γ t * p z * (γ t)⁻¹ = 1; rw [_root_.GenLoop.boundary p z hz, mul_one, mul_inv_cancel]

/-- In a path-connected topological group `G`, conjugation acts trivially on
`_root_.HomotopyGroup N G 1`. -/
theorem conjEquiv_eq_refl_of_pathConnected {N : Type*} [DecidableEq N] [Nonempty N]
    [PathConnectedSpace G] (g : G) :
    conjEquiv (N := N) g = MulEquiv.refl (_root_.HomotopyGroup N G 1) :=
  conjEquiv_eq_refl_of_joined_one (PathConnectedSpace.joined 1 g)

end TopologicalGroup

section Inclusion

variable {N X : Type*} [TopologicalSpace X] [DecidableEq N] [Nonempty N]

/-- **Subspace inclusion isomorphism on positive-dimensional homotopy groups.** If `pathComponent x
⊆ S` and `hx : x ∈ S`, the subtype inclusion induces `_root_.HomotopyGroup N S ⟨x, hx⟩ ≃*
_root_.HomotopyGroup N X x`. -/
@[expose] def inclusionMulEquivOfPathComponentSubset {S : Set X} {x : X} (hx : x ∈ S)
    (hS : pathComponent x ⊆ S) :
    _root_.HomotopyGroup N S ⟨x, hx⟩ ≃* _root_.HomotopyGroup N X x :=
  MulEquiv.ofBijective
    (mapHom ⟨Subtype.val, continuous_subtype_val⟩ rfl)
    (bijective_map_subtypeVal_of_pathComponent_subset (x := (⟨x, hx⟩ : S)) hS rfl)

/-- Explicit definitional formula for `HomotopyGroup.inclusionMulEquivOfPathComponentSubset`. -/
theorem inclusionMulEquivOfPathComponentSubset_def {S : Set X} {x : X} (hx : x ∈ S)
    (hS : pathComponent x ⊆ S) :
    inclusionMulEquivOfPathComponentSubset (N := N) hx hS =
      MulEquiv.ofBijective
        (mapHom ⟨Subtype.val, continuous_subtype_val⟩ rfl)
        (bijective_map_subtypeVal_of_pathComponent_subset (x := (⟨x, hx⟩ : S)) hS rfl) := rfl

/-- Evaluation of `HomotopyGroup.inclusionMulEquivOfPathComponentSubset`. -/
@[simp, grind =]
theorem inclusionMulEquivOfPathComponentSubset_apply {S : Set X} {x : X} (hx : x ∈ S)
    (hS : pathComponent x ⊆ S) (a : _root_.HomotopyGroup N S ⟨x, hx⟩) :
    inclusionMulEquivOfPathComponentSubset hx hS a =
      map ⟨Subtype.val, continuous_subtype_val⟩ rfl a := rfl

/-- Inverse action of `HomotopyGroup.inclusionMulEquivOfPathComponentSubset` on `⟦p⟧`. -/
@[simp, grind =]
theorem inclusionMulEquivOfPathComponentSubset_symm_mk {S : Set X} {x : X} (hx : x ∈ S)
    (hS : pathComponent x ⊆ S) (p : Ω^ N X x) :
    (inclusionMulEquivOfPathComponentSubset (N := N) hx hS).symm
        (⟦p⟧ : _root_.HomotopyGroup N X x) =
      ⟦⟨⟨fun t ↦ ⟨p t, hS (_root_.GenLoop.apply_mem_pathComponent p t)⟩,
          p.1.continuous.subtype_mk _⟩,
        fun t ht ↦ Subtype.ext (_root_.GenLoop.boundary p t ht)⟩⟧ := by
  let q : Ω^ N S ⟨x, hx⟩ :=
    ⟨⟨fun t ↦ ⟨p t, hS (_root_.GenLoop.apply_mem_pathComponent p t)⟩,
        p.1.continuous.subtype_mk _⟩,
      fun t ht ↦ Subtype.ext (_root_.GenLoop.boundary p t ht)⟩
  have hq : inclusionMulEquivOfPathComponentSubset (N := N) hx hS
      (⟦q⟧ : _root_.HomotopyGroup N S ⟨x, hx⟩) = ⟦p⟧ :=
    congrArg (fun r ↦ (⟦r⟧ : _root_.HomotopyGroup N X x)) (_root_.GenLoop.ext _ _ fun t ↦
      _root_.GenLoop.map_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) rfl q t)
  exact (MulEquiv.symm_apply_eq (inclusionMulEquivOfPathComponentSubset (N := N) hx hS)).mpr
    hq.symm

/-- Inclusion isomorphism `_root_.HomotopyGroup N (pathComponent x) ⟨x, _⟩ ≃*
_root_.HomotopyGroup N X x`. -/
@[expose] def pathComponentInclusionMulEquiv (x : X) :
    _root_.HomotopyGroup N (pathComponent x) ⟨x, mem_pathComponent_self x⟩ ≃*
      _root_.HomotopyGroup N X x :=
  inclusionMulEquivOfPathComponentSubset (mem_pathComponent_self x) Set.Subset.rfl

/-- Evaluation of `HomotopyGroup.pathComponentInclusionMulEquiv x`. -/
@[simp, grind =]
theorem pathComponentInclusionMulEquiv_apply (x : X)
    (a : _root_.HomotopyGroup N (pathComponent x) ⟨x, mem_pathComponent_self x⟩) :
    pathComponentInclusionMulEquiv x a = map ⟨Subtype.val, continuous_subtype_val⟩ rfl a := rfl

/-- Inclusion isomorphism `_root_.HomotopyGroup N (connectedComponent x) ⟨x, _⟩ ≃*
_root_.HomotopyGroup N X x`. -/
@[expose] def connectedComponentInclusionMulEquiv (x : X) :
    _root_.HomotopyGroup N (connectedComponent x) ⟨x, mem_connectedComponent⟩ ≃*
      _root_.HomotopyGroup N X x :=
  inclusionMulEquivOfPathComponentSubset mem_connectedComponent (pathComponent_subset_component x)

/-- Evaluation of `HomotopyGroup.connectedComponentInclusionMulEquiv x`. -/
@[simp, grind =]
theorem connectedComponentInclusionMulEquiv_apply (x : X)
    (a : _root_.HomotopyGroup N (connectedComponent x) ⟨x, mem_connectedComponent⟩) :
    connectedComponentInclusionMulEquiv x a = map ⟨Subtype.val, continuous_subtype_val⟩ rfl a := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Identity-component isomorphism on homotopy groups of topological groups.** -/
@[expose] def connectedComponentOfOneInclusionMulEquiv :
    _root_.HomotopyGroup N (connectedComponentOfOne G) 1 ≃* _root_.HomotopyGroup N G 1 :=
  inclusionMulEquivOfPathComponentSubset (_root_.Subgroup.one_mem _)
    (by rw [coe_connectedComponentOfOne]; exact pathComponent_subset_component 1)

/-- Explicit definitional formula for `HomotopyGroup.connectedComponentOfOneInclusionMulEquiv`. -/
theorem connectedComponentOfOneInclusionMulEquiv_def :
    connectedComponentOfOneInclusionMulEquiv (N := N) (G := G) =
      inclusionMulEquivOfPathComponentSubset (_root_.Subgroup.one_mem _)
        (by rw [coe_connectedComponentOfOne]; exact pathComponent_subset_component 1) := rfl

/-- Evaluation of `HomotopyGroup.connectedComponentOfOneInclusionMulEquiv`. -/
@[simp, grind =]
theorem connectedComponentOfOneInclusionMulEquiv_apply
    (a : _root_.HomotopyGroup N (connectedComponentOfOne G) 1) :
    connectedComponentOfOneInclusionMulEquiv a =
      map ⟨Subtype.val, continuous_subtype_val⟩ rfl a := rfl

end Inclusion

section SubgroupInclusion

variable {N G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DecidableEq N] [Nonempty N]

/-- When `connectedComponentOfOne G ≤ H`, the identity components of `H` and `G` have canonically
isomorphic homotopy groups. -/
@[expose] def subgroupConnectedComponentOfOneMulEquiv {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) :
    _root_.HomotopyGroup N (connectedComponentOfOne H) 1 ≃*
      _root_.HomotopyGroup N (connectedComponentOfOne G) 1 :=
  homeomorphMulEquivOfEq
    (Subgroup.connectedComponentOfOneContinuousMulEquiv hH).toHomeomorph (Subtype.ext rfl)

/-- Evaluation of `HomotopyGroup.subgroupConnectedComponentOfOneMulEquiv`. -/
@[simp, grind =]
theorem subgroupConnectedComponentOfOneMulEquiv_apply {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H)
    (a : _root_.HomotopyGroup N (connectedComponentOfOne H) 1) :
    subgroupConnectedComponentOfOneMulEquiv hH a =
      map (y := (1 : connectedComponentOfOne G))
        ⟨(Subgroup.connectedComponentOfOneContinuousMulEquiv hH).toHomeomorph,
          (Subgroup.connectedComponentOfOneContinuousMulEquiv hH).continuous⟩
        (Subtype.ext rfl) a := rfl

/-- When `connectedComponentOfOne G ≤ H`, `H ≤ G` induces `_root_.HomotopyGroup N H 1 ≃*
_root_.HomotopyGroup N G 1`. -/
@[expose] def subgroupInclusionMulEquiv {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) :
    _root_.HomotopyGroup N H 1 ≃* _root_.HomotopyGroup N G 1 :=
  inclusionMulEquivOfPathComponentSubset H.one_mem
    (fun _ hx ↦ hH (pathComponent_subset_component 1 hx))

/-- Evaluation of `HomotopyGroup.subgroupInclusionMulEquiv`. -/
@[simp, grind =]
theorem subgroupInclusionMulEquiv_apply {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) (a : _root_.HomotopyGroup N H 1) :
    subgroupInclusionMulEquiv hH a = map ⟨Subtype.val, continuous_subtype_val⟩ rfl a := rfl

/-- Composite isomorphism `π_ N H₀ 1 ≃* π_ N G 1` when `connectedComponentOfOne G ≤ H`. -/
@[expose] def subgroupConnectedComponentOfOneToAmbientMulEquiv {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) :
    _root_.HomotopyGroup N (connectedComponentOfOne H) 1 ≃* _root_.HomotopyGroup N G 1 :=
  (subgroupConnectedComponentOfOneMulEquiv hH).trans connectedComponentOfOneInclusionMulEquiv

/-- The composite `π_ N H₀ 1 ≃* π_ N G₀ 1 ≃* π_ N G 1` agrees with
`π_ N H₀ 1 ≃* π_ N H 1 ≃* π_ N G 1`. -/
theorem subgroupConnectedComponentOfOneToAmbientMulEquiv_eq_trans {H : _root_.Subgroup G}
    (hH : connectedComponentOfOne G ≤ H) :
    subgroupConnectedComponentOfOneToAmbientMulEquiv (N := N) hH =
      (connectedComponentOfOneInclusionMulEquiv (N := N) (G := H)).trans
        (subgroupInclusionMulEquiv hH) := by
  ext a
  rw [subgroupConnectedComponentOfOneToAmbientMulEquiv, MulEquiv.trans_apply,
    MulEquiv.trans_apply, subgroupConnectedComponentOfOneMulEquiv_apply,
    connectedComponentOfOneInclusionMulEquiv_apply,
    connectedComponentOfOneInclusionMulEquiv_apply, subgroupInclusionMulEquiv_apply,
    map_comp_apply, map_comp_apply]
  exact map_congr (Y := G) (ContinuousMap.ext fun _ ↦ rfl) _ _ a

end SubgroupInclusion

/-! ### Sphere Simple-Connectivity Threshold (`n = 0` vs `n ≥ 1`) and `[Nontrivial]` Witnesses -/

section SphereThreshold

/-- **Simple connectivity of `S^{n+2}` (`n : ℕ`).** -/
theorem subsingleton_pi1_sphere (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :
    Subsingleton (π_ 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) x) :=
  TauCeti.subsingleton_homotopyGroup_sphere_of_lt
    (finrank_euclideanSpace_fin (n := n + 3)) (by simp) x

/-- **Sphere simple-connectivity threshold (`n ≥ 1`).** -/
theorem subsingleton_pi1_sphere_of_ge {n : ℕ} (hn : 1 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    Subsingleton (π_ 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) x) :=
  TauCeti.subsingleton_homotopyGroup_sphere_of_lt
    (finrank_euclideanSpace_fin (n := n + 2)) (by simp; omega) x

/-- **Failure of simple connectivity at `n = 0` (`S¹`).** -/
theorem nontrivial_pi1_circle (x : _root_.Circle) : Nontrivial (π_ 1 _root_.Circle x) :=
  @Equiv.nontrivial _ _
    (pi1MulEquivFundamentalGroup (X := _root_.Circle) (x := x)).toEquiv
    (_root_.Circle.nontrivial_fundamentalGroup x)

/-- The unit circle `Metric.sphere (0 : ℂ) 1` has nontrivial `π_ 1` at every basepoint. -/
theorem nontrivial_pi1_sphere_complex (x : Metric.sphere (0 : ℂ) 1) :
    Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1) x) :=
  @Equiv.nontrivial _ _
    (homeomorphEquivOfEq (N := Fin 1) _root_.Circle.homeomorphSphere
      (_root_.Circle.homeomorphSphere.apply_symm_apply x)).symm
    (nontrivial_pi1_circle (_root_.Circle.homeomorphSphere.symm x))

/-- The Euclidean unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` has nontrivial
`π_ 1` at every basepoint. -/
theorem nontrivial_pi1_sphere_euclidean_fin_two
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Nontrivial (π_ 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x) := by
  let e : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    TauCeti.sphereHomeomorphOfFinrankEq
      (Complex.finrank_real_complex.trans (finrank_euclideanSpace_fin (n := 2)).symm)
  exact @Equiv.nontrivial _ _
    (homeomorphEquivOfEq (N := Fin 1) e (e.apply_symm_apply x)).symm
    (nontrivial_pi1_sphere_complex (e.symm x))

end SphereThreshold

section Witness

private theorem one_ne_neg_one_sphere_complex : (1 : Metric.sphere (0 : ℂ) 1) ≠ -1 := by
  intro h
  have hval := congrArg (fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ)) h
  norm_num at hval

/-- **`[Nontrivial]` witness on `Metric.sphere (0 : ℂ) 1`**: nontrivial topological group with
nontrivial `π_ 1` and abelian `π_ (n + 1)` for all `n : ℕ`. -/
theorem nontrivial_pi1_and_comm_sphere_complex :
    Nontrivial (Metric.sphere (0 : ℂ) 1) ∧
      Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1) 1) ∧
      ∀ (n : ℕ) (a b : π_ (n + 1) (Metric.sphere (0 : ℂ) 1) 1), a * b = b * a :=
  ⟨⟨⟨1, -1, one_ne_neg_one_sphere_complex⟩⟩,
   nontrivial_pi1_sphere_complex 1,
   fun _ a b ↦ mul_comm_of_isTopologicalGroup a b⟩

/-- **Existential `[Nontrivial]` witness for topological-group homotopy groups**. -/
theorem exists_nontrivial_topologicalGroup_homotopyGroup :
    ∃ (G : Type) (grp : Group G) (tG : TopologicalSpace G) (_ : @IsTopologicalGroup G tG grp),
      Nontrivial G ∧
        Nontrivial (@_root_.HomotopyGroup.Pi 1 G tG (@One.one G grp.toOne)) ∧
        ∀ (n : ℕ) (a b : @_root_.HomotopyGroup.Pi (n + 1) G tG (@One.one G grp.toOne)),
          a * b = b * a :=
  ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance,
    nontrivial_pi1_and_comm_sphere_complex⟩

/-- **`[Nontrivial]` witness for the identity-component isomorphism on
`Metric.sphere (0 : ℂ) 1`**. -/
theorem nontrivial_connectedComponentOfOneInclusion_sphere_complex :
    Nontrivial (connectedComponentOfOne (Metric.sphere (0 : ℂ) 1)) ∧
      Nontrivial (π_ 1 (connectedComponentOfOne (Metric.sphere (0 : ℂ) 1)) 1) ∧
      Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1) 1) := by
  have : PathConnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by simp) 0 zero_le_one)
  have hS : Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1) 1) := nontrivial_pi1_sphere_complex 1
  have h0 : Nontrivial (π_ 1 (connectedComponentOfOne (Metric.sphere (0 : ℂ) 1)) 1) :=
    @Equiv.nontrivial _ _
      (connectedComponentOfOneInclusionMulEquiv (N := Fin 1)
        (G := Metric.sphere (0 : ℂ) 1)).toEquiv hS
  have h1 : (1 : connectedComponentOfOne (Metric.sphere (0 : ℂ) 1)) ≠
      ⟨-1, connectedComponentOfOne_eq_top (G := Metric.sphere (0 : ℂ) 1) ▸
        _root_.Subgroup.mem_top _⟩ :=
    fun h ↦ one_ne_neg_one_sphere_complex (congrArg Subtype.val h)
  exact ⟨⟨1, _, h1⟩, h0, hS⟩

/-- **Disconnected `[Nontrivial]` witness for the identity-component isomorphism** on
`Metric.sphere (0 : ℂ) 1 × ℝˣ`. -/
theorem nontrivial_disconnected_connectedComponentOfOneInclusion :
    connectedComponentOfOne (Metric.sphere (0 : ℂ) 1 × ℝˣ) ≠ ⊤ ∧
      Nontrivial (π_ 1 (connectedComponentOfOne (Metric.sphere (0 : ℂ) 1 × ℝˣ)) 1) ∧
      Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1 × ℝˣ) 1) := by
  have hne : connectedComponentOfOne (Metric.sphere (0 : ℂ) 1 × ℝˣ) ≠ ⊤ := by
    intro htop
    have hmem : ((1, -1) : Metric.sphere (0 : ℂ) 1 × ℝˣ) ∈
        connectedComponentOfOne (Metric.sphere (0 : ℂ) 1 × ℝˣ) :=
      htop.symm ▸ _root_.Subgroup.mem_top _
    have h2 : (-1 : ℝˣ) ∈ connectedComponentOfOne ℝˣ :=
      (map_connectedComponentOfOne_le (f := MonoidHom.snd (Metric.sphere (0 : ℂ) 1) ℝˣ)
        continuous_snd) ⟨(1, -1), hmem, rfl⟩
    rw [Units.connectedComponentOfOne_real] at h2
    change (0 : ℝ) < ((-1 : ℝˣ) : ℝ) at h2
    norm_num at h2
  have hretract : Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1 × ℝˣ) 1) := by
    have : Nontrivial (π_ 1 (Metric.sphere (0 : ℂ) 1) 1) := nontrivial_pi1_sphere_complex 1
    let incl : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1 × ℝˣ) :=
      ⟨fun z ↦ (z, 1), by fun_prop⟩
    let proj : C(Metric.sphere (0 : ℂ) 1 × ℝˣ, Metric.sphere (0 : ℂ) 1) :=
      ⟨Prod.fst, continuous_fst⟩
    have hinj : Function.Injective
        (map (N := Fin 1) (x := (1 : Metric.sphere (0 : ℂ) 1)) incl rfl) :=
      fun a b hab ↦ (map_map_of_comp_eq_id proj incl rfl rfl
        (ContinuousMap.ext fun _ ↦ rfl) a).symm.trans
        ((congrArg (map (N := Fin 1) proj rfl) hab).trans
          (map_map_of_comp_eq_id proj incl rfl rfl (ContinuousMap.ext fun _ ↦ rfl) b))
    exact hinj.nontrivial
  exact ⟨hne,
    @Equiv.nontrivial _ _
      (connectedComponentOfOneInclusionMulEquiv (N := Fin 1)
        (G := Metric.sphere (0 : ℂ) 1 × ℝˣ)).toEquiv hretract,
    hretract⟩

example : conjEquiv (N := Fin 2) (-1 : _root_.Circle) = MulEquiv.refl (π_ 2 _root_.Circle 1) :=
  conjEquiv_eq_refl_of_pathConnected (-1 : _root_.Circle)

example (n : ℕ) : CommGroup (π_ (n + 1) (Metric.sphere (0 : ℂ) 1) 1) :=
  commGroupOfIsTopologicalGroup (Metric.sphere (0 : ℂ) 1) n

end Witness

end HomotopyGroup

end PaperLib

end
