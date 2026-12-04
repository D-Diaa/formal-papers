module

public import PaperLib.CategoryTheory.Monoidal.SemigroupObj
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Slice Base-Change Descent and Internal Group Objects of Two-Sided Units

This module develops two categorical constructions for internal semigroup, monoid, and group
objects in Cartesian monoidal categories and slice categories:

1. **Slice base-change `Hom`-isomorphisms and effective-epimorphism unit descent**: postcomposition
   with `pullback.fst f g` identifies slice morphisms into `Over.mk (pullback.snd f g)` with
   slice morphisms into `Over.mk f`, upgrades to a `MulEquiv` of convolution `Hom`-semigroups
   when `Over.mk f` is a `SemigroupObj`, and descends any compatible `MonObj` structure on
   `Over.mk (pullback.snd f g)` along an effective epimorphism `g : S ⟶ X` whenever
   `pullback.fst f g` is an epimorphism.
2. **Internal group object of two-sided units**: the fiber product of `(μ, swap ≫ μ)` along
   `(η, η)` represents `T ↦ (T ⟶ M)ˣ`, carries a canonical `GrpObj` structure making
   `unitsObjVal M` a monoid-object morphism, and for commutative `M` is a commutative group object
   canonically isomorphic to `pullback μ[M] η[M]`.
3. **Separating `[Nontrivial]` witnesses in `Type 0`**: on `(ℤ : Type 0)` under multiplication,
   `(𝟙_ (Type 0) ⟶ PaperLib.CategoryTheory.MonObj.unitsObj ℤ) ≃* ℤˣ` is nontrivial (`-1 ≠ 1`),
   whereas `PaperLib.CategoryTheory.MonObj.unitsObjVal ℤ` is not an isomorphism since `0 : ℤ` is
   not a unit.

## Main definitions

- `PaperLib.CategoryTheory.Over.pullbackHomEquiv`,
  `PaperLib.CategoryTheory.Over.pullbackHomMulEquiv`: slice base-change `Hom`-bijection and
  convolution `Hom`-semigroup isomorphism.
- `PaperLib.CategoryTheory.Over.descendOne`, `PaperLib.CategoryTheory.Over.descendMonObj`:
  effective-epimorphism descent of unit morphisms and `MonObj` structures in slice categories.
- `PaperLib.CategoryTheory.MonObj.yonedaGrpUnits`, `PaperLib.CategoryTheory.MonObj.unitsObj`,
  `PaperLib.CategoryTheory.MonObj.unitsObjVal`, `PaperLib.CategoryTheory.MonObj.unitsObjInvVal`,
  `PaperLib.CategoryTheory.MonObj.unitsObjHomEquiv`,
  `PaperLib.CategoryTheory.MonObj.unitsObjGrpObj`,
  `PaperLib.CategoryTheory.MonObj.unitsObjMulEquiv`,
  `PaperLib.CategoryTheory.MonObj.commUnitsObjIso`: the presheaf of two-sided units, the
  representing internal group object `unitsObj M`, and its simplification for commutative `M`.
- `PaperLib.CategoryTheory.MonObj.ofType`, `PaperLib.CategoryTheory.MonObj.tensorUnitHomMulEquiv`,
  `PaperLib.CategoryTheory.MonObj.unitsObjTypeMulEquiv`: internal `MonObj` structure on a
  multiplicative monoid in `Type u` and global-points identifications.

## Main results

- `PaperLib.CategoryTheory.Over.coequalizes_pullback_one_fst`,
  `PaperLib.CategoryTheory.Over.eq_descendOne_of_comp_left`,
  `PaperLib.CategoryTheory.Over.descendOne_one_mul`,
  `PaperLib.CategoryTheory.Over.descendOne_mul_one`,
  `PaperLib.CategoryTheory.Over.monObjMkPullbackSnd_descendMonObj`: effective-epimorphism descent
  equations and pullback recovery for slice monoid objects.
- `PaperLib.CategoryTheory.MonObj.unitsObjVal_mul_invVal`,
  `PaperLib.CategoryTheory.MonObj.unitsObjInvVal_mul_val`,
  `PaperLib.CategoryTheory.MonObj.isMonHom_unitsObjVal`,
  `PaperLib.CategoryTheory.MonObj.isCommMonObj_unitsObj`: unit identities, monoid-morphism
  property of `unitsObjVal`, and commutativity preservation for `unitsObj`.
- `PaperLib.CategoryTheory.MonObj.unitsObjTypeMulEquiv_symm_neg_one_ne_one_int`,
  `PaperLib.CategoryTheory.MonObj.nontrivial_hom_unitsObj_int`,
  `PaperLib.CategoryTheory.MonObj.nontrivial_unitsObj_int`,
  `PaperLib.CategoryTheory.MonObj.not_isIso_unitsObjVal_int`: nontriviality and non-isomorphism
  witnesses on `(ℤ : Type 0)`.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  DOI `10.1007/978-1-4612-9839-7`, ISBN `0-387-90035-7`.
- Michael Artin, Alexander Grothendieck, and Jean-Louis Verdier,
  *Théorie des Topos et Cohomologie Étale des Schémas (SGA 4), Tome 1*, Springer, 1972,
  DOI `10.1007/bfb0081551`.
- William C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979,
  DOI `10.1007/978-1-4612-6217-6`, ISBN `978-0-387-90421-4`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Limits

/-! ### Slice Base-Change Hom-Semigroup Isomorphism and Effective-Epimorphism Descent -/

namespace Over

open scoped PaperLib.CategoryTheory.SemigroupObj

attribute [local instance] _root_.CategoryTheory.Over.cartesianMonoidalCategory
  _root_.CategoryTheory.Over.braidedCategory

section PullbackHomEquiv

variable {C : Type*} [Category* C] [HasPullbacks C] {X R S Z : C} (f : R ⟶ X)

/-- Universal property of slice base change along `g : S ⟶ X`: morphisms
`Over.mk h ⟶ Over.mk (pullback.snd f g)` in `Over S` correspond bijectively via postcomposition
with `pullback.fst f g` to morphisms `Over.mk zBase ⟶ Over.mk f` in `Over X` whenever
`h ≫ g = zBase`. -/
@[expose]
noncomputable def pullbackHomEquiv (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase) :
    (_root_.CategoryTheory.Over.mk h ⟶ _root_.CategoryTheory.Over.mk (pullback.snd f g)) ≃
      (_root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) where
  toFun m := _root_.CategoryTheory.Over.homMk (U := _root_.CategoryTheory.Over.mk zBase)
      (V := _root_.CategoryTheory.Over.mk f) (m.left ≫ pullback.fst f g) (by
    have hw : m.left ≫ pullback.snd f g = h := _root_.CategoryTheory.Over.w m
    dsimp; rw [Category.assoc, pullback.condition, ← Category.assoc, hw, hh])
  invFun n := _root_.CategoryTheory.Over.homMk (U := _root_.CategoryTheory.Over.mk h)
    (V := _root_.CategoryTheory.Over.mk (pullback.snd f g))
    (pullback.lift n.left h ((_root_.CategoryTheory.Over.w n).trans hh.symm))
    (pullback.lift_snd _ _ _)
  left_inv m := by
    have hw : m.left ≫ pullback.snd f g = h := _root_.CategoryTheory.Over.w m
    ext1; exact pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans hw.symm)
  right_inv n := by ext1; exact pullback.lift_fst _ _ _

@[simp, grind =]
lemma pullbackHomEquiv_apply_left (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase)
    (m : _root_.CategoryTheory.Over.mk h ⟶ _root_.CategoryTheory.Over.mk (pullback.snd f g)) :
    (pullbackHomEquiv f g zBase h hh m).left = m.left ≫ pullback.fst f g := rfl

@[reassoc (attr := simp), grind =]
lemma pullbackHomEquiv_symm_apply_left_fst (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S)
    (hh : h ≫ g = zBase)
    (n : _root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) :
    ((pullbackHomEquiv f g zBase h hh).symm n).left ≫ pullback.fst f g = n.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =]
lemma pullbackHomEquiv_symm_apply_left_snd (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S)
    (hh : h ≫ g = zBase)
    (n : _root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) :
    ((pullbackHomEquiv f g zBase h hh).symm n).left ≫ pullback.snd f g = h :=
  pullback.lift_snd _ _ _

lemma pullbackHomEquiv_def (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase) :
    pullbackHomEquiv f g zBase h hh =
      ⟨(pullbackHomEquiv f g zBase h hh).toFun, (pullbackHomEquiv f g zBase h hh).invFun,
        (pullbackHomEquiv f g zBase h hh).left_inv,
        (pullbackHomEquiv f g zBase h hh).right_inv⟩ := rfl

/-- When `Over.mk f` is an internal semigroup object in `Over X`, `Over.pullbackHomEquiv` upgrades
to a multiplicative equivalence of convolution `Hom`-semigroups. -/
@[expose]
noncomputable def pullbackHomMulEquiv [SemigroupObj (_root_.CategoryTheory.Over.mk f)]
    (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase) :
    (_root_.CategoryTheory.Over.mk h ⟶ _root_.CategoryTheory.Over.mk (pullback.snd f g)) ≃*
      (_root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) where
  toEquiv := pullbackHomEquiv f g zBase h hh
  map_mul' m₁ m₂ := by
    ext1
    have hfst₁ : (lift m₁ m₂).left ≫ pullback.fst (pullback.snd f g) (pullback.snd f g) =
        m₁.left := congrArg _root_.CategoryTheory.Over.Hom.left (lift_fst m₁ m₂)
    have hsnd₁ : (lift m₁ m₂).left ≫ pullback.snd (pullback.snd f g) (pullback.snd f g) =
        m₂.left := congrArg _root_.CategoryTheory.Over.Hom.left (lift_snd m₁ m₂)
    have hfst₂ : (lift (pullbackHomEquiv f g zBase h hh m₁)
        (pullbackHomEquiv f g zBase h hh m₂)).left ≫ pullback.fst f f =
        m₁.left ≫ pullback.fst f g := congrArg _root_.CategoryTheory.Over.Hom.left (lift_fst _ _)
    have hsnd₂ : (lift (pullbackHomEquiv f g zBase h hh m₁)
        (pullbackHomEquiv f g zBase h hh m₂)).left ≫ pullback.snd f f =
        m₂.left ≫ pullback.fst f g := congrArg _root_.CategoryTheory.Over.Hom.left (lift_snd _ _)
    rw [Equiv.toFun_as_coe, pullbackHomEquiv_apply_left, Hom.semigroup_mul_def,
      Hom.semigroup_mul_def, _root_.CategoryTheory.Over.comp_left, Category.assoc,
      semigroupObjMkPullbackSnd_mul_left_fst, ← Category.assoc,
      _root_.CategoryTheory.Over.comp_left]
    exact congrArg (· ≫ _) (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, reassoc_of% hfst₁, hfst₂])
      (by rw [Category.assoc, pullback.lift_snd, reassoc_of% hsnd₁, hsnd₂]))

@[simp, grind =]
lemma pullbackHomMulEquiv_apply [SemigroupObj (_root_.CategoryTheory.Over.mk f)] (g : S ⟶ X)
    (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase)
    (m : _root_.CategoryTheory.Over.mk h ⟶ _root_.CategoryTheory.Over.mk (pullback.snd f g)) :
    pullbackHomMulEquiv f g zBase h hh m = pullbackHomEquiv f g zBase h hh m := rfl

@[simp, grind =]
lemma pullbackHomMulEquiv_symm_apply [SemigroupObj (_root_.CategoryTheory.Over.mk f)]
    (g : S ⟶ X) (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase)
    (n : _root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) :
    (pullbackHomMulEquiv f g zBase h hh).symm n = (pullbackHomEquiv f g zBase h hh).symm n := rfl

@[simp, grind =]
lemma pullbackHomEquiv_mul [SemigroupObj (_root_.CategoryTheory.Over.mk f)] (g : S ⟶ X)
    (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase)
    (m₁ m₂ : _root_.CategoryTheory.Over.mk h ⟶ _root_.CategoryTheory.Over.mk (pullback.snd f g)) :
    pullbackHomEquiv f g zBase h hh (m₁ * m₂) =
      pullbackHomEquiv f g zBase h hh m₁ * pullbackHomEquiv f g zBase h hh m₂ :=
  (pullbackHomMulEquiv f g zBase h hh).map_mul m₁ m₂

@[simp, grind =]
lemma pullbackHomEquiv_symm_mul [SemigroupObj (_root_.CategoryTheory.Over.mk f)] (g : S ⟶ X)
    (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase)
    (n₁ n₂ : _root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) :
    (pullbackHomEquiv f g zBase h hh).symm (n₁ * n₂) =
      (pullbackHomEquiv f g zBase h hh).symm n₁ * (pullbackHomEquiv f g zBase h hh).symm n₂ :=
  (pullbackHomMulEquiv f g zBase h hh).symm.map_mul n₁ n₂

lemma pullbackHomMulEquiv_def [SemigroupObj (_root_.CategoryTheory.Over.mk f)] (g : S ⟶ X)
    (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase) :
    pullbackHomMulEquiv f g zBase h hh =
      ⟨pullbackHomEquiv f g zBase h hh, (pullbackHomMulEquiv f g zBase h hh).map_mul'⟩ := rfl

end PullbackHomEquiv

section EffectiveEpiDescent

variable {C : Type*} [Category* C] [HasPullbacks C] {X R S : C} (f : R ⟶ X)
  [SemigroupObj (_root_.CategoryTheory.Over.mk f)] (g : S ⟶ X)
  [hmon : _root_.CategoryTheory.MonObj (_root_.CategoryTheory.Over.mk (pullback.snd f g))]

private lemma pullbackHomMulEquiv_unit_mul_and_mul_unit
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul)
    {Z : C} (zBase : Z ⟶ X) (h : Z ⟶ S) (hh : h ≫ g = zBase)
    (x : _root_.CategoryTheory.Over.mk zBase ⟶ _root_.CategoryTheory.Over.mk f) :
    pullbackHomMulEquiv f g zBase h hh
        (toUnit (_root_.CategoryTheory.Over.mk h) ≫ hmon.one) * x = x ∧
      x * pullbackHomMulEquiv f g zBase h hh
        (toUnit (_root_.CategoryTheory.Over.mk h) ≫ hmon.one) = x := by
  obtain ⟨m, rfl⟩ := (pullbackHomMulEquiv f g zBase h hh).surjective x
  have hone_l : (toUnit (_root_.CategoryTheory.Over.mk h) ≫ hmon.one) * m = m := by
    have hm := (SemigroupObj.one_mul_iff_toUnit_comp_mul_id
      (X := _root_.CategoryTheory.Over.mk (pullback.snd f g)) hmon.one).mp
      (by rw [← hmul]; exact @_root_.CategoryTheory.MonObj.one_mul _ _ _ _ hmon)
    calc (toUnit (_root_.CategoryTheory.Over.mk h) ≫ hmon.one) * m
        = m ≫ ((toUnit (_root_.CategoryTheory.Over.mk (pullback.snd f g)) ≫ hmon.one) * 𝟙 _) := by
          rw [SemigroupObj.comp_mul, Category.comp_id, ← Category.assoc,
            toUnit_unique (m ≫ toUnit _) (toUnit (_root_.CategoryTheory.Over.mk h))]
      _ = m := by rw [hm, Category.comp_id]
  have hone_r : m * (toUnit (_root_.CategoryTheory.Over.mk h) ≫ hmon.one) = m := by
    have hm := (SemigroupObj.mul_one_iff_id_mul_toUnit_comp
      (X := _root_.CategoryTheory.Over.mk (pullback.snd f g)) hmon.one).mp
      (by rw [← hmul]; exact @_root_.CategoryTheory.MonObj.mul_one _ _ _ _ hmon)
    calc m * (toUnit (_root_.CategoryTheory.Over.mk h) ≫ hmon.one)
        = m ≫ (𝟙 _ * (toUnit (_root_.CategoryTheory.Over.mk (pullback.snd f g)) ≫ hmon.one)) := by
          rw [SemigroupObj.comp_mul, Category.comp_id, ← Category.assoc,
            toUnit_unique (m ≫ toUnit _) (toUnit (_root_.CategoryTheory.Over.mk h))]
      _ = m := by rw [hm, Category.comp_id]
  exact ⟨by rw [← map_mul, hone_l], by rw [← map_mul, hone_r]⟩

/-- If `Over.mk f` is a semigroup object in `Over X` and its base change along `g : S ⟶ X` carries
a `MonObj` structure `hmon` whose multiplication agrees with `semigroupObjMkPullbackSnd`, then
`hmon.one.left ≫ pullback.fst f g` coequalizes every pair `h₁, h₂ : Z ⟶ S` with
`h₁ ≫ g = h₂ ≫ g`. -/
theorem coequalizes_pullback_one_fst
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul)
    {Z : C} (h₁ h₂ : Z ⟶ S) (hh : h₁ ≫ g = h₂ ≫ g) :
    h₁ ≫ (hmon.one.left ≫ pullback.fst f g) = h₂ ≫ (hmon.one.left ≫ pullback.fst f g) := by
  let e₁ := pullbackHomMulEquiv f g (h₁ ≫ g) h₁ rfl
    (toUnit (_root_.CategoryTheory.Over.mk h₁) ≫ hmon.one)
  let e₂ := pullbackHomMulEquiv f g (h₁ ≫ g) h₂ hh.symm
    (toUnit (_root_.CategoryTheory.Over.mk h₂) ≫ hmon.one)
  have he₁ := (pullbackHomMulEquiv_unit_mul_and_mul_unit f g hmul (h₁ ≫ g) h₁ rfl e₂).1
  have he₂ := (pullbackHomMulEquiv_unit_mul_and_mul_unit f g hmul (h₁ ≫ g) h₂ hh.symm e₁).2
  simpa [e₁, e₂, Category.assoc] using
    congrArg _root_.CategoryTheory.Over.Hom.left (he₂.symm.trans he₁)

private lemma descendOne_left_w [EffectiveEpi g]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    EffectiveEpi.desc g (hmon.one.left ≫ pullback.fst f g)
        (coequalizes_pullback_one_fst f g hmul) ≫ f = 𝟙 X := by
  have hw : hmon.one.left ≫ pullback.snd f g = 𝟙 S := _root_.CategoryTheory.Over.w hmon.one
  rw [← cancel_epi g, EffectiveEpi.fac_assoc, Category.assoc, pullback.condition,
    ← Category.assoc, hw, Category.id_comp, Category.comp_id]

/-- Descend the unit morphism `hmon.one` of a base-changed semigroup object
`Over.mk (pullback.snd f g)` along an effective epimorphism `g : S ⟶ X` to a section
`𝟙_ (Over X) ⟶ Over.mk f`. -/
noncomputable def descendOne [EffectiveEpi g]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    𝟙_ (_root_.CategoryTheory.Over X) ⟶ _root_.CategoryTheory.Over.mk f :=
  _root_.CategoryTheory.Over.homMk (U := _root_.CategoryTheory.Over.mk (𝟙 X))
    (V := _root_.CategoryTheory.Over.mk f)
    (EffectiveEpi.desc g (hmon.one.left ≫ pullback.fst f g)
      (coequalizes_pullback_one_fst f g hmul)) (by exact descendOne_left_w f g hmul)

@[reassoc (attr := simp), grind =]
lemma comp_descendOne_left [EffectiveEpi g]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    g ≫ (descendOne f g hmul).left = hmon.one.left ≫ pullback.fst f g :=
  EffectiveEpi.fac g (hmon.one.left ≫ pullback.fst f g) (coequalizes_pullback_one_fst f g hmul)

/-- For a semigroup object `Over.mk f` in `Over X` whose base change along an effective epimorphism
`g : S ⟶ X` carries a compatible `MonObj` structure `hmon`, `descendOne f g hmul` is the unique
morphism `e : 𝟙_ (Over X) ⟶ Over.mk f` satisfying
`g ≫ e.left = hmon.one.left ≫ pullback.fst f g`. -/
theorem eq_descendOne_of_comp_left [EffectiveEpi g]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul)
    {e : 𝟙_ (_root_.CategoryTheory.Over X) ⟶ _root_.CategoryTheory.Over.mk f}
    (he : g ≫ e.left = hmon.one.left ≫ pullback.fst f g) :
    e = descendOne f g hmul := by
  ext1; rw [← cancel_epi g, he, comp_descendOne_left]

lemma descendOne_def [EffectiveEpi g]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    descendOne f g hmul =
      _root_.CategoryTheory.Over.homMk (descendOne f g hmul).left (descendOne f g hmul).w := rfl

private lemma pullbackHomMulEquiv_toUnit_comp_one [EffectiveEpi g]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    pullbackHomMulEquiv f g (pullback.fst f g ≫ f) (pullback.snd f g) pullback.condition.symm
        (toUnit (_root_.CategoryTheory.Over.mk (pullback.snd f g)) ≫ hmon.one) =
      _root_.CategoryTheory.Over.homMk (U := _root_.CategoryTheory.Over.mk (pullback.fst f g ≫ f))
        (V := _root_.CategoryTheory.Over.mk f) (pullback.fst f g) rfl ≫
        (toUnit (_root_.CategoryTheory.Over.mk f) ≫ descendOne f g hmul) := by
  ext1
  have hl : (toUnit (_root_.CategoryTheory.Over.mk (pullback.snd f g))).left = pullback.snd f g :=
    (Category.comp_id _).symm.trans (_root_.CategoryTheory.Over.w _)
  have hr : (toUnit (_root_.CategoryTheory.Over.mk f)).left = f :=
    (Category.comp_id _).symm.trans (_root_.CategoryTheory.Over.w _)
  have hfst : (_root_.CategoryTheory.Over.homMk
      (U := _root_.CategoryTheory.Over.mk (pullback.fst f g ≫ f))
      (V := _root_.CategoryTheory.Over.mk f) (pullback.fst f g) rfl).left = pullback.fst f g :=
    rfl
  rw [pullbackHomMulEquiv_apply, pullbackHomEquiv_apply_left,
    _root_.CategoryTheory.Over.comp_left, _root_.CategoryTheory.Over.comp_left,
    _root_.CategoryTheory.Over.comp_left, hl, hr, hfst, Category.assoc,
    ← comp_descendOne_left f g hmul, ← Category.assoc, ← pullback.condition, Category.assoc]

/-- Left-unit law for `descendOne f g hmul` on `Over.mk f` when `pullback.fst f g` is an
epimorphism. -/
theorem descendOne_one_mul [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    descendOne f g hmul ▷ _root_.CategoryTheory.Over.mk f ≫ SemigroupObj.mul =
      (λ_ (_root_.CategoryTheory.Over.mk f)).hom := by
  let pFst : _root_.CategoryTheory.Over.mk (pullback.fst f g ≫ f) ⟶
      _root_.CategoryTheory.Over.mk f :=
    _root_.CategoryTheory.Over.homMk (U := _root_.CategoryTheory.Over.mk (pullback.fst f g ≫ f))
      (V := _root_.CategoryTheory.Over.mk f) (pullback.fst f g) rfl
  have h1 := (pullbackHomMulEquiv_unit_mul_and_mul_unit f g hmul (pullback.fst f g ≫ f)
    (pullback.snd f g) pullback.condition.symm pFst).1
  rw [pullbackHomMulEquiv_toUnit_comp_one f g hmul] at h1
  have hcomp : pFst ≫ ((toUnit (_root_.CategoryTheory.Over.mk f) ≫ descendOne f g hmul) *
      𝟙 (_root_.CategoryTheory.Over.mk f)) = pFst ≫ 𝟙 (_root_.CategoryTheory.Over.mk f) := by
    rw [Category.comp_id, SemigroupObj.comp_mul, Category.comp_id]; exact h1
  rw [SemigroupObj.one_mul_iff_toUnit_comp_mul_id]
  ext1; rw [← cancel_epi (pullback.fst f g)]
  exact congrArg _root_.CategoryTheory.Over.Hom.left hcomp

/-- Right-unit law for `descendOne f g hmul` on `Over.mk f` when `pullback.fst f g` is an
epimorphism. -/
theorem descendOne_mul_one [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    _root_.CategoryTheory.Over.mk f ◁ descendOne f g hmul ≫ SemigroupObj.mul =
      (ρ_ (_root_.CategoryTheory.Over.mk f)).hom := by
  let pFst : _root_.CategoryTheory.Over.mk (pullback.fst f g ≫ f) ⟶
      _root_.CategoryTheory.Over.mk f :=
    _root_.CategoryTheory.Over.homMk (U := _root_.CategoryTheory.Over.mk (pullback.fst f g ≫ f))
      (V := _root_.CategoryTheory.Over.mk f) (pullback.fst f g) rfl
  have h2 := (pullbackHomMulEquiv_unit_mul_and_mul_unit f g hmul (pullback.fst f g ≫ f)
    (pullback.snd f g) pullback.condition.symm pFst).2
  rw [pullbackHomMulEquiv_toUnit_comp_one f g hmul] at h2
  have hcomp : pFst ≫ (𝟙 (_root_.CategoryTheory.Over.mk f) *
      (toUnit (_root_.CategoryTheory.Over.mk f) ≫ descendOne f g hmul)) =
      pFst ≫ 𝟙 (_root_.CategoryTheory.Over.mk f) := by
    rw [SemigroupObj.comp_mul, Category.comp_id]; exact h2
  rw [SemigroupObj.mul_one_iff_id_mul_toUnit_comp]
  ext1; rw [← cancel_epi (pullback.fst f g)]
  exact congrArg _root_.CategoryTheory.Over.Hom.left hcomp

/-- Descend a compatible `MonObj` structure on `Over.mk (pullback.snd f g)` along an effective
epimorphism `g : S ⟶ X` when `pullback.fst f g` is an epimorphism. -/
@[expose, instance_reducible]
noncomputable def descendMonObj [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    _root_.CategoryTheory.MonObj (_root_.CategoryTheory.Over.mk f) :=
  SemigroupObj.toMonObj (_root_.CategoryTheory.Over.mk f) (descendOne f g hmul)
    (descendOne_one_mul f g hmul) (descendOne_mul_one f g hmul)

lemma descendMonObj_one [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    (descendMonObj f g hmul).one = descendOne f g hmul := rfl

lemma descendMonObj_mul [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    (descendMonObj f g hmul).mul = SemigroupObj.mul := rfl

lemma descendMonObj_def [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    descendMonObj f g hmul =
      ⟨descendOne f g hmul, SemigroupObj.mul, descendOne_one_mul f g hmul,
        descendOne_mul_one f g hmul, SemigroupObj.mul_assoc (_root_.CategoryTheory.Over.mk f)⟩ :=
  rfl

/-- Pulling back `descendMonObj f g hmul` along `g` via `Over.monObjMkPullbackSnd` recovers the
given `MonObj` structure `hmon` on `Over.mk (pullback.snd f g)`. -/
theorem monObjMkPullbackSnd_descendMonObj [EffectiveEpi g] [Epi (pullback.fst f g)]
    (hmul : hmon.mul = (semigroupObjMkPullbackSnd (f := f) (g := g)).mul) :
    @_root_.CategoryTheory.Over.monObjMkPullbackSnd C _ _ X R S f g (descendMonObj f g hmul) =
      hmon := by
  let : _root_.CategoryTheory.MonObj (_root_.CategoryTheory.Over.mk f) := descendMonObj f g hmul
  exact _root_.CategoryTheory.MonObj.ext _ _ hmul.symm

end EffectiveEpiDescent

end Over

/-! ### Internal Group Object of Two-Sided Units -/

namespace MonObj

open _root_.Opposite
open scoped _root_.CategoryTheory.MonObj

section YonedaGrpUnits

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- Presheaf of groups `Cᵒᵖ ⥤ GrpCat` sending `T` to the group `(T.unop ⟶ M)ˣ` of two-sided units
of the Yoneda monoid `T.unop ⟶ M`. -/
@[expose]
noncomputable def yonedaGrpUnits (M : C) [_root_.CategoryTheory.MonObj M] : Cᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (T.unop ⟶ M)ˣ
  map φ := GrpCat.ofHom (Units.map ((yonedaMonObj M).map φ).hom)

@[simp, grind =]
lemma yonedaGrpUnits_obj (M : C) [_root_.CategoryTheory.MonObj M] (T : Cᵒᵖ) :
    (yonedaGrpUnits M).obj T = GrpCat.of (T.unop ⟶ M)ˣ := rfl

@[simp, grind =]
lemma yonedaGrpUnits_map (M : C) [_root_.CategoryTheory.MonObj M] {T₁ T₂ : Cᵒᵖ} (φ : T₁ ⟶ T₂) :
    (yonedaGrpUnits M).map φ = GrpCat.ofHom (Units.map ((yonedaMonObj M).map φ).hom) := rfl

lemma yonedaGrpUnits_def (M : C) [_root_.CategoryTheory.MonObj M] :
    yonedaGrpUnits M =
      { obj := fun T ↦ GrpCat.of (T.unop ⟶ M)ˣ
        map := fun φ ↦ GrpCat.ofHom (Units.map ((yonedaMonObj M).map φ).hom) } := rfl

end YonedaGrpUnits

private lemma commUnitsObj_lift_comp_lift_eq_id {C : Type*} [Category* C] [HasPullbacks C]
    {X Y Z W A : C} {f₁ : X ⟶ Y} {g₁ : Z ⟶ Y} {f₂ : X ⟶ W} {g₂ : Z ⟶ W}
    (h₁ : pullback f₁ g₁ = A)
    (w₁ : pullback.fst f₁ g₁ ≫ f₂ = pullback.snd f₁ g₁ ≫ g₂)
    (w₂ : pullback.fst f₂ g₂ ≫ f₁ = pullback.snd f₂ g₂ ≫ g₁) :
    (h₁ ▸ pullback.lift (pullback.fst f₁ g₁) (pullback.snd f₁ g₁) w₁ : A ⟶ pullback f₂ g₂) ≫
      (h₁ ▸ pullback.lift (pullback.fst f₂ g₂) (pullback.snd f₂ g₂) w₂ : pullback f₂ g₂ ⟶ A) =
      𝟙 A := by
  subst h₁
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

section UnitsObj

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [HasPullbacks C]

/-- The internal object of two-sided units of a monoid object `M` in a Cartesian monoidal category
with pullbacks, constructed as the pullback of `(μ, swap ≫ μ) : M ⊗ M ⟶ M ⊗ M` along
`(η, η) : 𝟙_ C ⟶ M ⊗ M`. -/
@[expose]
noncomputable def unitsObj (M : C) [_root_.CategoryTheory.MonObj M] : C :=
  pullback (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])

lemma unitsObj_def (M : C) [_root_.CategoryTheory.MonObj M] :
    unitsObj M = pullback (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) := rfl

/-- Forward projection morphism `unitsObj M ⟶ M` onto the unit component. -/
@[expose]
noncomputable def unitsObjVal (M : C) [_root_.CategoryTheory.MonObj M] : unitsObj M ⟶ M :=
  pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ fst M M

lemma unitsObjVal_def (M : C) [_root_.CategoryTheory.MonObj M] :
    unitsObjVal M =
      pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ fst M M :=
  rfl

/-- Inverse projection morphism `unitsObj M ⟶ M` onto the two-sided inverse component. -/
@[expose]
noncomputable def unitsObjInvVal (M : C) [_root_.CategoryTheory.MonObj M] : unitsObj M ⟶ M :=
  pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ snd M M

lemma unitsObjInvVal_def (M : C) [_root_.CategoryTheory.MonObj M] :
    unitsObjInvVal M =
      pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ snd M M :=
  rfl

/-- Right-inverse identity `unitsObjVal M * unitsObjInvVal M = 1` in `unitsObj M ⟶ M`. -/
@[simp, grind =]
theorem unitsObjVal_mul_invVal (M : C) [_root_.CategoryTheory.MonObj M] :
    unitsObjVal M * unitsObjInvVal M = 1 := by
  let p₁ : unitsObj M ⟶ M ⊗ M :=
    pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])
  let p₂ : unitsObj M ⟶ 𝟙_ C :=
    pullback.snd (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])
  have hc : p₁ ≫ μ[M] = p₂ ≫ η[M] := by
    have h := pullback.condition (f := lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M]))
      (g := lift η[M] η[M]) =≫ fst M M
    rwa [Category.assoc, lift_fst, Category.assoc, lift_fst] at h
  have hl : lift (unitsObjVal M) (unitsObjInvVal M) = p₁ := by
    apply hom_ext
    · rw [lift_fst]; rfl
    · rw [lift_snd]; rfl
  rw [Hom.mul_def, hl, hc, toUnit_unique p₂ (toUnit (unitsObj M)), Hom.one_def]

/-- Left-inverse identity `unitsObjInvVal M * unitsObjVal M = 1` in `unitsObj M ⟶ M`. -/
@[simp, grind =]
theorem unitsObjInvVal_mul_val (M : C) [_root_.CategoryTheory.MonObj M] :
    unitsObjInvVal M * unitsObjVal M = 1 := by
  let p₁ : unitsObj M ⟶ M ⊗ M :=
    pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])
  let p₂ : unitsObj M ⟶ 𝟙_ C :=
    pullback.snd (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])
  have hc : p₁ ≫ (lift (snd M M) (fst M M) ≫ μ[M]) = p₂ ≫ η[M] := by
    have h := pullback.condition (f := lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M]))
      (g := lift η[M] η[M]) =≫ snd M M
    rwa [Category.assoc, lift_snd, Category.assoc, lift_snd] at h
  have hl : lift (unitsObjInvVal M) (unitsObjVal M) = p₁ ≫ lift (snd M M) (fst M M) := by
    apply hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]; rfl
    · rw [lift_snd, Category.assoc, lift_snd]; rfl
  rw [Hom.mul_def, hl, Category.assoc, hc, toUnit_unique p₂ (toUnit (unitsObj M)), Hom.one_def]

/-- Universal property of `unitsObj M`: morphisms `T ⟶ unitsObj M` correspond bijectively to
two-sided units `(T ⟶ M)ˣ` of the Yoneda monoid `T ⟶ M`. -/
@[expose]
noncomputable def unitsObjHomEquiv {T M : C} [_root_.CategoryTheory.MonObj M] :
    (T ⟶ unitsObj M) ≃ (T ⟶ M)ˣ where
  toFun g := ⟨g ≫ unitsObjVal M, g ≫ unitsObjInvVal M,
    by rw [← _root_.CategoryTheory.MonObj.comp_mul, unitsObjVal_mul_invVal,
      _root_.CategoryTheory.MonObj.comp_one],
    by rw [← _root_.CategoryTheory.MonObj.comp_mul, unitsObjInvVal_mul_val,
      _root_.CategoryTheory.MonObj.comp_one]⟩
  invFun u := pullback.lift (lift u.val u.inv) (toUnit T) (by
    apply hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← Hom.mul_def, Units.val_inv,
        Hom.one_def]
    · have hswap : lift u.val u.inv ≫ lift (snd M M) (fst M M) = lift u.inv u.val := by
        apply hom_ext <;> simp
      rw [Category.assoc, lift_snd, Category.assoc, lift_snd, reassoc_of% hswap, ← Hom.mul_def,
        Units.inv_val, Hom.one_def])
  left_inv g := by
    let p₁ : unitsObj M ⟶ M ⊗ M :=
      pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hom_ext
      · rw [lift_fst]; exact (Category.assoc g p₁ (fst M M)).symm
      · rw [lift_snd]; exact (Category.assoc g p₁ (snd M M)).symm
    · exact toUnit_unique _ _
  right_inv u := by
    ext
    change pullback.lift (lift u.val u.inv) (toUnit T) _ ≫
      (pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ fst M M) =
      u.val
    rw [← Category.assoc, pullback.lift_fst, lift_fst]

@[simp, grind =]
lemma unitsObjHomEquiv_apply_val {T M : C} [_root_.CategoryTheory.MonObj M] (g : T ⟶ unitsObj M) :
    (unitsObjHomEquiv g).val = g ≫ unitsObjVal M := rfl

@[simp, grind =]
lemma unitsObjHomEquiv_apply_val_inv {T M : C} [_root_.CategoryTheory.MonObj M]
    (g : T ⟶ unitsObj M) :
    (((unitsObjHomEquiv g)⁻¹ : (T ⟶ M)ˣ) : T ⟶ M) = g ≫ unitsObjInvVal M := rfl

@[reassoc (attr := simp), grind =]
lemma unitsObjHomEquiv_symm_comp_val {T M : C} [_root_.CategoryTheory.MonObj M]
    (u : (T ⟶ M)ˣ) :
    (unitsObjHomEquiv (T := T) (M := M)).symm u ≫ unitsObjVal M = u.val := by
  change pullback.lift (lift u.val u.inv) (toUnit T) _ ≫
    (pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ fst M M) =
    u.val
  rw [← Category.assoc, pullback.lift_fst, lift_fst]

@[reassoc (attr := simp), grind =]
lemma unitsObjHomEquiv_symm_comp_invVal {T M : C} [_root_.CategoryTheory.MonObj M]
    (u : (T ⟶ M)ˣ) :
    (unitsObjHomEquiv (T := T) (M := M)).symm u ≫ unitsObjInvVal M =
      ((u⁻¹ : (T ⟶ M)ˣ) : T ⟶ M) := by
  change pullback.lift (lift u.val u.inv) (toUnit T) _ ≫
    (pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ snd M M) =
    u.inv
  rw [← Category.assoc, pullback.lift_fst, lift_snd]

lemma unitsObjHomEquiv_def {T M : C} [_root_.CategoryTheory.MonObj M] :
    unitsObjHomEquiv (T := T) (M := M) =
      ⟨(unitsObjHomEquiv (T := T) (M := M)).toFun, (unitsObjHomEquiv (T := T) (M := M)).invFun,
        (unitsObjHomEquiv (T := T) (M := M)).left_inv,
        (unitsObjHomEquiv (T := T) (M := M)).right_inv⟩ := rfl

/-- Canonical `GrpObj` structure on `unitsObj M` induced by Yoneda representability of
`yonedaGrpUnits M`. -/
noncomputable instance unitsObjGrpObj (M : C) [_root_.CategoryTheory.MonObj M] :
    GrpObj (unitsObj M) :=
  GrpObj.ofRepresentableBy (unitsObj M) (yonedaGrpUnits M)
    ⟨unitsObjHomEquiv, fun f g ↦ Units.ext (Category.assoc f g (unitsObjVal M))⟩

lemma unitsObjGrpObj_def (M : C) [_root_.CategoryTheory.MonObj M] :
    unitsObjGrpObj M =
      GrpObj.ofRepresentableBy (unitsObj M) (yonedaGrpUnits M)
        ⟨unitsObjHomEquiv, fun f g ↦ Units.ext (Category.assoc f g (unitsObjVal M))⟩ := rfl

/-- The forward projection `unitsObjVal M : unitsObj M ⟶ M` is a morphism of internal monoid
objects. -/
instance isMonHom_unitsObjVal (M : C) [_root_.CategoryTheory.MonObj M] :
    IsMonHom (unitsObjVal M) where
  one_hom := by
    change unitsObjHomEquiv.symm 1 ≫ unitsObjVal M = η[M]
    rw [unitsObjHomEquiv_symm_comp_val, Units.val_one, Hom.one_def,
      toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  mul_hom := by
    change unitsObjHomEquiv.symm
      (unitsObjHomEquiv (fst (unitsObj M) (unitsObj M)) *
        unitsObjHomEquiv (snd (unitsObj M) (unitsObj M)) :
        (unitsObj M ⊗ unitsObj M ⟶ M)ˣ) ≫ unitsObjVal M =
      (unitsObjVal M ⊗ₘ unitsObjVal M) ≫ μ[M]
    rw [unitsObjHomEquiv_symm_comp_val, Units.val_mul, unitsObjHomEquiv_apply_val,
      unitsObjHomEquiv_apply_val, Hom.mul_def, ← lift_map_assoc, lift_fst_snd, Category.id_comp]

/-- Bundled multiplicative isomorphism `(T ⟶ unitsObj M) ≃* (T ⟶ M)ˣ` under `unitsObjGrpObj M`. -/
@[expose]
noncomputable def unitsObjMulEquiv {T M : C} [_root_.CategoryTheory.MonObj M] :
    (T ⟶ unitsObj M) ≃* (T ⟶ M)ˣ where
  toEquiv := unitsObjHomEquiv
  map_mul' f g := by
    ext
    exact _root_.CategoryTheory.MonObj.mul_comp f g (unitsObjVal M)

@[simp, grind =]
lemma unitsObjMulEquiv_apply {T M : C} [_root_.CategoryTheory.MonObj M] (g : T ⟶ unitsObj M) :
    unitsObjMulEquiv g = unitsObjHomEquiv g := rfl

@[simp, grind =]
lemma unitsObjMulEquiv_symm_apply {T M : C} [_root_.CategoryTheory.MonObj M] (u : (T ⟶ M)ˣ) :
    unitsObjMulEquiv.symm u = unitsObjHomEquiv.symm u := rfl

@[simp, grind =]
lemma unitsObjHomEquiv_mul {T M : C} [_root_.CategoryTheory.MonObj M] (g₁ g₂ : T ⟶ unitsObj M) :
    unitsObjHomEquiv (g₁ * g₂) = unitsObjHomEquiv g₁ * unitsObjHomEquiv g₂ :=
  (unitsObjMulEquiv (T := T) (M := M)).map_mul g₁ g₂

@[simp, grind =]
lemma unitsObjHomEquiv_one {T M : C} [_root_.CategoryTheory.MonObj M] :
    unitsObjHomEquiv (1 : T ⟶ unitsObj M) = 1 :=
  (unitsObjMulEquiv (T := T) (M := M)).map_one

@[simp, grind =]
lemma unitsObjHomEquiv_inv {T M : C} [_root_.CategoryTheory.MonObj M] (g : T ⟶ unitsObj M) :
    unitsObjHomEquiv g⁻¹ = (unitsObjHomEquiv g)⁻¹ :=
  (unitsObjMulEquiv (T := T) (M := M)).map_inv g

@[simp, grind =]
lemma unitsObjHomEquiv_symm_mul {T M : C} [_root_.CategoryTheory.MonObj M] (u₁ u₂ : (T ⟶ M)ˣ) :
    unitsObjHomEquiv.symm (u₁ * u₂) =
      unitsObjHomEquiv.symm u₁ * unitsObjHomEquiv.symm u₂ :=
  (unitsObjMulEquiv (T := T) (M := M)).symm.map_mul u₁ u₂

@[simp, grind =]
lemma unitsObjHomEquiv_symm_one {T M : C} [_root_.CategoryTheory.MonObj M] :
    (unitsObjHomEquiv (T := T) (M := M)).symm 1 = 1 :=
  (unitsObjMulEquiv (T := T) (M := M)).symm.map_one

@[simp, grind =]
lemma unitsObjHomEquiv_symm_inv {T M : C} [_root_.CategoryTheory.MonObj M] (u : (T ⟶ M)ˣ) :
    unitsObjHomEquiv.symm u⁻¹ = (unitsObjHomEquiv.symm u)⁻¹ :=
  (unitsObjMulEquiv (T := T) (M := M)).symm.map_inv u

lemma unitsObjMulEquiv_def {T M : C} [_root_.CategoryTheory.MonObj M] :
    unitsObjMulEquiv (T := T) (M := M) =
      ⟨unitsObjHomEquiv, (unitsObjMulEquiv (T := T) (M := M)).map_mul'⟩ := rfl

/-- When `M` is a commutative monoid object in a braided Cartesian monoidal category, `unitsObj M`
is a commutative group object. -/
instance isCommMonObj_unitsObj [BraidedCategory C] (M : C) [_root_.CategoryTheory.MonObj M]
    [IsCommMonObj M] : IsCommMonObj (unitsObj M) := by
  rw [isCommMonObj_iff_isMulCommutative]
  exact fun T ↦ ⟨⟨fun f g ↦ (unitsObjMulEquiv (T := T) (M := M)).injective
    (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- For a commutative monoid object `M`, `unitsObj M` is canonically isomorphic to the single fiber
`pullback μ[M] η[M]` of multiplication over the neutral element. -/
@[expose]
noncomputable def commUnitsObjIso [BraidedCategory C] (M : C) [_root_.CategoryTheory.MonObj M]
    [IsCommMonObj M] : unitsObj M ≅ pullback μ[M] η[M] where
  hom := pullback.lift
    (pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]))
    (pullback.snd (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M])) (by
      have hc := pullback.condition (f := lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M]))
        (g := lift η[M] η[M]) =≫ fst M M
      rwa [Category.assoc, lift_fst, Category.assoc, lift_fst] at hc)
  inv := pullback.lift (pullback.fst μ[M] η[M]) (pullback.snd μ[M] η[M]) (by
    have hswap : lift (snd M M) (fst M M) = (β_ M M).hom := by apply hom_ext <;> simp
    have hc : pullback.fst μ[M] η[M] ≫ μ[M] = pullback.snd μ[M] η[M] ≫ η[M] := pullback.condition
    apply hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, hc]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, hswap, IsCommMonObj.mul_comm, hc])
  hom_inv_id := by exact commUnitsObj_lift_comp_lift_eq_id (unitsObj_def M).symm _ _
  inv_hom_id := by exact commUnitsObj_lift_comp_lift_eq_id rfl _ _

@[reassoc (attr := simp), grind =]
lemma commUnitsObjIso_hom_fst [BraidedCategory C] (M : C) [_root_.CategoryTheory.MonObj M]
    [IsCommMonObj M] :
    (commUnitsObjIso M).hom ≫ pullback.fst μ[M] η[M] =
      pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =]
lemma commUnitsObjIso_inv_comp_unitsObjVal [BraidedCategory C] (M : C)
    [_root_.CategoryTheory.MonObj M] [IsCommMonObj M] :
    (commUnitsObjIso M).inv ≫ unitsObjVal M = pullback.fst μ[M] η[M] ≫ fst M M := by
  change pullback.lift (pullback.fst μ[M] η[M]) (pullback.snd μ[M] η[M]) _ ≫
    (pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ fst M M) = _
  rw [← Category.assoc, pullback.lift_fst]

@[reassoc (attr := simp), grind =]
lemma commUnitsObjIso_inv_comp_unitsObjInvVal [BraidedCategory C] (M : C)
    [_root_.CategoryTheory.MonObj M] [IsCommMonObj M] :
    (commUnitsObjIso M).inv ≫ unitsObjInvVal M = pullback.fst μ[M] η[M] ≫ snd M M := by
  change pullback.lift (pullback.fst μ[M] η[M]) (pullback.snd μ[M] η[M]) _ ≫
    (pullback.fst (lift μ[M] (lift (snd M M) (fst M M) ≫ μ[M])) (lift η[M] η[M]) ≫ snd M M) = _
  rw [← Category.assoc, pullback.lift_fst]

lemma commUnitsObjIso_def [BraidedCategory C] (M : C) [_root_.CategoryTheory.MonObj M]
    [IsCommMonObj M] :
    commUnitsObjIso M =
      ⟨(commUnitsObjIso M).hom, (commUnitsObjIso M).inv,
        (commUnitsObjIso M).hom_inv_id, (commUnitsObjIso M).inv_hom_id⟩ := rfl

end UnitsObj

/-! ### Multiplicative `MonObj` in `Type` and `[Nontrivial]` Separating Witnesses on `ℤ` -/

section TypeWitnesses

universe u

/-- Canonical internal `MonObj` structure on a multiplicative monoid `M : Type u` in `Type u`. -/
@[expose, instance_reducible]
def ofType (M : Type u) [Monoid M] : _root_.CategoryTheory.MonObj M where
  one := TypeCat.ofHom fun _ ↦ 1
  mul := TypeCat.ofHom fun p ↦ p.1 * p.2
  one_mul := by ext ⟨⟨⟩, x⟩; exact _root_.one_mul x
  mul_one := by ext ⟨x, ⟨⟩⟩; exact _root_.mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.mul_assoc x y z

lemma ofType_one_apply (M : Type u) [Monoid M] (p : 𝟙_ (Type u)) :
    (ofType M).one p = 1 := rfl

lemma ofType_mul_apply (M : Type u) [Monoid M] (p : M ⊗ M) :
    (ofType M).mul p = p.1 * p.2 := rfl

lemma ofType_def (M : Type u) [Monoid M] :
    ofType M =
      ⟨TypeCat.ofHom fun _ ↦ 1, TypeCat.ofHom fun p ↦ p.1 * p.2,
        (ofType M).one_mul, (ofType M).mul_one, (ofType M).mul_assoc⟩ := rfl

attribute [local instance] ofType

/-- Multiplicative isomorphism `(𝟙_ (Type u) ⟶ M) ≃* M` evaluating global points at `PUnit.unit`. -/
@[expose]
def tensorUnitHomMulEquiv (M : Type u) [Monoid M] : (𝟙_ (Type u) ⟶ M) ≃* M where
  toFun f := f PUnit.unit
  invFun m := TypeCat.ofHom fun _ ↦ m
  left_inv f := by ext ⟨⟩; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma tensorUnitHomMulEquiv_apply (M : Type u) [Monoid M] (f : 𝟙_ (Type u) ⟶ M) :
    tensorUnitHomMulEquiv M f = f PUnit.unit := rfl

@[simp, grind =]
lemma tensorUnitHomMulEquiv_symm_apply (M : Type u) [Monoid M] (m : M) (p : 𝟙_ (Type u)) :
    (tensorUnitHomMulEquiv M).symm m p = m := rfl

lemma tensorUnitHomMulEquiv_def (M : Type u) [Monoid M] :
    tensorUnitHomMulEquiv M =
      ⟨⟨fun f ↦ f PUnit.unit, fun m ↦ TypeCat.ofHom fun _ ↦ m,
        (tensorUnitHomMulEquiv M).left_inv, (tensorUnitHomMulEquiv M).right_inv⟩,
        (tensorUnitHomMulEquiv M).map_mul'⟩ := rfl

/-- For any multiplicative monoid `M : Type u` equipped with `MonObj.ofType M`, global points
`𝟙_ (Type u) ⟶ unitsObj M` of `unitsObj M` are multiplicatively isomorphic to `Mˣ`. -/
@[expose]
noncomputable def unitsObjTypeMulEquiv (M : Type u) [Monoid M] :
    (𝟙_ (Type u) ⟶ unitsObj M) ≃* Mˣ :=
  unitsObjMulEquiv.trans (Units.mapEquiv (tensorUnitHomMulEquiv M))

@[simp, grind =]
lemma unitsObjTypeMulEquiv_apply_val (M : Type u) [Monoid M] (g : 𝟙_ (Type u) ⟶ unitsObj M) :
    ((unitsObjTypeMulEquiv M g : Mˣ) : M) = unitsObjVal M (g PUnit.unit) := by
  change (g ≫ unitsObjVal M) PUnit.unit = unitsObjVal M (g PUnit.unit)
  exact _root_.CategoryTheory.comp_apply g (unitsObjVal M) PUnit.unit

@[simp, grind =]
lemma unitsObjVal_unitsObjTypeMulEquiv_symm_apply (M : Type u) [Monoid M] (u : Mˣ)
    (p : 𝟙_ (Type u)) :
    unitsObjVal M ((unitsObjTypeMulEquiv M).symm u p) = (u : M) := by
  rw [← _root_.CategoryTheory.comp_apply]
  change (unitsObjHomEquiv.symm ((Units.mapEquiv (tensorUnitHomMulEquiv M)).symm u) ≫
    unitsObjVal M) p = (u : M)
  rw [unitsObjHomEquiv_symm_comp_val]
  rfl

lemma unitsObjTypeMulEquiv_def (M : Type u) [Monoid M] :
    unitsObjTypeMulEquiv M =
      unitsObjMulEquiv.trans (Units.mapEquiv (tensorUnitHomMulEquiv M)) := rfl

/-- Distinctness of the global points of `MonObj.unitsObj (ℤ : Type 0)` corresponding to `-1 : ℤˣ`
and `1 : ℤˣ`. -/
theorem unitsObjTypeMulEquiv_symm_neg_one_ne_one_int :
    (unitsObjTypeMulEquiv (ℤ : Type 0)).symm (-1) ≠
      (unitsObjTypeMulEquiv (ℤ : Type 0)).symm 1 := by
  intro h
  have h1 : (-1 : ℤˣ) = 1 := (unitsObjTypeMulEquiv (ℤ : Type 0)).symm.injective h
  have hval : (-1 : ℤ) = 1 := congrArg Units.val h1
  omega

/-- Positive `[Nontrivial]` witness: the global-points group `𝟙_ (Type 0) ⟶ MonObj.unitsObj ℤ` of
`(ℤ : Type 0)` under multiplication is nontrivial (`-1 ≠ 1` in `ℤˣ`). -/
theorem nontrivial_hom_unitsObj_int : Nontrivial (𝟙_ (Type 0) ⟶ unitsObj (ℤ : Type 0)) :=
  ⟨⟨(unitsObjTypeMulEquiv (ℤ : Type 0)).symm (-1),
    (unitsObjTypeMulEquiv (ℤ : Type 0)).symm 1,
    unitsObjTypeMulEquiv_symm_neg_one_ne_one_int⟩⟩

/-- Positive `[Nontrivial]` witness: the internal unit group object `MonObj.unitsObj (ℤ : Type 0)`
has at least two distinct elements. -/
theorem nontrivial_unitsObj_int : Nontrivial (unitsObj (ℤ : Type 0)) := by
  refine ⟨⟨(unitsObjTypeMulEquiv (ℤ : Type 0)).symm (-1) PUnit.unit,
    (unitsObjTypeMulEquiv (ℤ : Type 0)).symm 1 PUnit.unit, fun h ↦ ?_⟩⟩
  apply unitsObjTypeMulEquiv_symm_neg_one_ne_one_int
  ext ⟨⟩
  exact h

/-- Separating negative witness: for multiplicative `(ℤ : Type 0)`, `MonObj.unitsObjVal ℤ` is not
an isomorphism in `Type 0` because `0 : ℤ` is not a multiplicative unit. -/
theorem not_isIso_unitsObjVal_int : ¬ IsIso (unitsObjVal (ℤ : Type 0)) := by
  intro h
  let z₀ : 𝟙_ (Type 0) ⟶ (ℤ : Type 0) := TypeCat.ofHom fun _ ↦ 0
  let g : 𝟙_ (Type 0) ⟶ unitsObj (ℤ : Type 0) := z₀ ≫ inv (unitsObjVal (ℤ : Type 0))
  have hg : (unitsObjHomEquiv g).val = z₀ := by
    rw [unitsObjHomEquiv_apply_val, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hmul : (unitsObjHomEquiv g).val * (unitsObjHomEquiv g).inv = 1 :=
    (unitsObjHomEquiv g).val_inv
  rw [hg] at hmul
  have heval : (0 : ℤ) * (unitsObjHomEquiv g).inv PUnit.unit = 1 :=
    congrArg (fun f : 𝟙_ (Type 0) ⟶ ℤ ↦ f PUnit.unit) hmul
  rw [zero_mul] at heval
  exact zero_ne_one heval

end TypeWitnesses

end MonObj

end PaperLib.CategoryTheory
