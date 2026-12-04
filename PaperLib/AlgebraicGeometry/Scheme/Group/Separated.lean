module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import PaperLib.AlgebraicGeometry.Morphisms.RelativeGraph
import Mathlib.AlgebraicGeometry.Group.Smooth
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Connected
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Difference-Shear Pullbacks, Neutral-Section Immersions, and Separatedness of Group Schemes

In any cartesian monoidal category `C`, a group object `G` carries the right-division difference
morphism `PaperLib.CategoryTheory.GrpObj.divHom G : G ⊗ G ⟶ G` (`(x, y) ↦ x / y`) and the
left-division shear automorphism `PaperLib.CategoryTheory.GrpObj.divShearIso G : G ⊗ G ≅ G ⊗ G`
(`(x, y) ↦ (x / y, y)`). These identify the categorical diagonal `lift (𝟙 G) (𝟙 G) : G ⟶ G ⊗ G`
as the pullback of the unit morphism `η[G] : 𝟙_ C ⟶ G` along `divHom G`, identify `η[G]`
conversely as the pullback of the diagonal along `(η[G] ∘ !_G, 𝟙 G)`, and identify the equalizer
of any parallel pair `a, b : X ⟶ G` with the fiber product of `η[G]` along `a / b`.

Specializing to the slice category `Over S` of schemes over an arbitrary base scheme `S`:

1. For any monoid scheme `G : Over S`, the unit section `η[G].left : S ⟶ G.left` is a split
   monomorphism and locally closed immersion, inheriting quasi-compactness from
   `QuasiSeparated G.hom`, closed-immersion (hence proper and affine) structure from
   `IsSeparated G.hom`, and open-immersion structure from `Unramified G.hom`.
2. For any group scheme `G : Over S` and any base-change-stable morphism property `P`, the relative
   diagonal `pullback.diagonal G.hom` satisfies `P` if and only if `η[G].left` satisfies `P`. In
   particular, `G.hom` is separated if and only if `η[G].left` is a closed immersion (equivalently
   `IsClosed (Set.range η[G].left)`), quasi-separated if and only if `η[G].left` is quasi-compact,
   and (when locally of finite type) unramified if and only if `η[G].left` is an open immersion.
3. Over `Spec K` for a field `K`, every group scheme `G` is unconditionally separated (without any
   finiteness assumption) and every section `x : 𝟙_ (Over (Spec (.of K))) ⟶ G` is a closed
   immersion onto a closed singleton; when `G.hom` is locally of finite type, `G.left` is locally
   Noetherian and locally connected with clopen connected identity component
   `PaperLib.AlgebraicGeometry.identityComponentOpen G`; and when `G.hom` is also geometrically
   reduced, `G.hom` is smooth and `G.left` is regular, normal, and reduced (and integral when
   connected, or geometrically integral when geometrically connected).
4. Over `Spec ℤ`, the additive group scheme `𝔾_{a, ℤ}` and the finite constant group scheme
   `(ℤ/2ℤ)_ℤ` furnish domain-authentic `[Nontrivial]` separating witnesses for closed vs. open unit
   sections, unramifiedness, and connectedness.

## Main definitions

* `PaperLib.CategoryTheory.GrpObj.divHom`, `PaperLib.CategoryTheory.GrpObj.divShearIso`,
  `PaperLib.CategoryTheory.GrpObj.isLimitForkOfIsPullbackDiv`: difference morphism, left-division
  shear isomorphism, and equalizer equivalence in cartesian monoidal categories.
* `PaperLib.AlgebraicGeometry.identityComponentOpen`,
  `PaperLib.AlgebraicGeometry.identityComponentUnitLift`: clopen connected identity component of
  a group scheme locally of finite type over a field.

## Main results

* `PaperLib.CategoryTheory.GrpObj.isPullback_diag_divHom`,
  `PaperLib.CategoryTheory.GrpObj.isPullback_one_diag`,
  `PaperLib.CategoryTheory.GrpObj.comp_eq_iff_comp_div_eq_one`,
  `PaperLib.CategoryTheory.GrpObj.isLimit_fork_iff_isPullback_div`: cartesian pullbacks between the
  unit morphism and the diagonal.
* `PaperLib.AlgebraicGeometry.isSplitMono_one_of_monObj`,
  `PaperLib.AlgebraicGeometry.isImmersion_one_of_monObj`,
  `PaperLib.AlgebraicGeometry.quasiCompact_one_of_monObj`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_one_of_monObj`,
  `PaperLib.AlgebraicGeometry.isOpenImmersion_one_of_monObj`: immersion properties of monoid unit
  sections.
* `PaperLib.AlgebraicGeometry.diagonal_morphismProperty_iff_one`,
  `PaperLib.AlgebraicGeometry.isSeparated_iff_isClosedImmersion_one`,
  `PaperLib.AlgebraicGeometry.isSeparated_iff_isClosed_range_one`,
  `PaperLib.AlgebraicGeometry.isSeparated_groupScheme_tfae`,
  `PaperLib.AlgebraicGeometry.quasiSeparated_iff_quasiCompact_one`,
  `PaperLib.AlgebraicGeometry.isOpenImmersion_diagonal_iff_isOpenImmersion_one`,
  `PaperLib.AlgebraicGeometry.unramified_iff_isOpenImmersion_one`: diagonal–unit dictionary for
  group schemes over an arbitrary base.
* `PaperLib.AlgebraicGeometry.isSeparated_of_grpObj_over_field`,
  `PaperLib.AlgebraicGeometry.quasiSeparated_of_grpObj_over_field`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_section_over_field`,
  `PaperLib.AlgebraicGeometry.smooth_of_grpObj_over_field`,
  `PaperLib.AlgebraicGeometry.isRegular_of_grpObj_over_field`,
  `PaperLib.AlgebraicGeometry.isNormalScheme_of_grpObj_over_field`,
  `PaperLib.AlgebraicGeometry.isIntegral_of_grpObj_over_field`,
  `PaperLib.AlgebraicGeometry.geometricallyIntegral_of_grpObj_over_field`: separatedness and
  regularity of group schemes over a field.
* `PaperLib.AlgebraicGeometry.nontrivial_additiveGroup_int`,
  `PaperLib.AlgebraicGeometry.not_isOpenImmersion_one_additiveGroup_int`,
  `PaperLib.AlgebraicGeometry.not_unramified_additiveGroup_int`,
  `PaperLib.AlgebraicGeometry.nontrivial_constantGroup_zmod2_int`,
  `PaperLib.AlgebraicGeometry.isOpenImmersion_one_constantGroup_zmod2_int`,
  `PaperLib.AlgebraicGeometry.not_connectedSpace_constantGroup_zmod2_int`: separating witnesses over
  `Spec ℤ`.

## References

* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Vieweg+Teubner, 2010.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj

namespace PaperLib

/-! ### Categorical difference morphism, shear automorphism, and diagonal pullbacks -/

namespace CategoryTheory.GrpObj

open _root_.CategoryTheory.GrpObj

section DifferenceShear

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The right-division difference morphism `δ_G = fst / snd : G ⊗ G ⟶ G` of a group object `G` in a
cartesian monoidal category, sending a `T`-valued pair `(a, b)` to `a / b = a * b⁻¹`. -/
noncomputable def divHom (G : C) [GrpObj G] : G ⊗ G ⟶ G :=
  fst G G / snd G G

/-- Explicit unfolding equation `divHom G = fst G G / snd G G`. -/
theorem divHom_def (G : C) [GrpObj G] : divHom G = fst G G / snd G G := by rfl

/-- Evaluating `divHom G` on a lifted pair `(a, b) : T ⟶ G ⊗ G` computes `a / b` in `T ⟶ G`. -/
@[reassoc (attr := simp), grind =]
theorem lift_divHom {T : C} (G : C) [GrpObj G] (a b : T ⟶ G) :
    lift a b ≫ divHom G = a / b := by
  simp [divHom_def, GrpObj.comp_div]

/-- Composing the diagonal `lift (𝟙 G) (𝟙 G) : G ⟶ G ⊗ G` with `divHom G` yields the constant unit
morphism `toUnit G ≫ η[G]`. -/
@[reassoc, grind =]
theorem diag_divHom (G : C) [GrpObj G] :
    lift (𝟙 G) (𝟙 G) ≫ divHom G = toUnit G ≫ η[G] := by
  rw [lift_divHom, div_self', Hom.one_def]

/-- The left-division shear automorphism `Σ_G : G ⊗ G ≅ G ⊗ G` over `snd G G` of a group object
`G`, sending `(x, y) ↦ (x / y, y)` with explicit inverse `(u, y) ↦ (u * y, y)`. -/
noncomputable def divShearIso (G : C) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := lift (divHom G) (snd G G)
  inv := lift (fst G G * snd G G) (snd G G)
  hom_inv_id := by
    ext
    · simp [divHom_def, MonObj.comp_mul]
    · simp
  inv_hom_id := by
    ext
    · simp [divHom_def, GrpObj.comp_div]
    · simp

/-- Explicit formula `(divShearIso G).hom = lift (divHom G) (snd G G)`. -/
theorem divShearIso_hom_def (G : C) [GrpObj G] :
    (divShearIso G).hom = lift (divHom G) (snd G G) := by rfl

/-- Explicit formula `(divShearIso G).inv = lift (fst G G * snd G G) (snd G G)`. -/
theorem divShearIso_inv_def (G : C) [GrpObj G] :
    (divShearIso G).inv = lift (fst G G * snd G G) (snd G G) := by rfl

/-- First projection of `(divShearIso G).hom` recovers the difference morphism `divHom G`. -/
@[reassoc (attr := simp), grind =]
theorem divShearIso_hom_fst (G : C) [GrpObj G] :
    (divShearIso G).hom ≫ fst G G = divHom G := by
  rw [divShearIso_hom_def, lift_fst]

/-- Second projection of `(divShearIso G).hom` is `snd G G`. -/
@[reassoc (attr := simp), grind =]
theorem divShearIso_hom_snd (G : C) [GrpObj G] :
    (divShearIso G).hom ≫ snd G G = snd G G := by
  rw [divShearIso_hom_def, lift_snd]

/-- First projection of `(divShearIso G).inv` recovers `fst G G * snd G G`. -/
@[reassoc (attr := simp), grind =]
theorem divShearIso_inv_fst (G : C) [GrpObj G] :
    (divShearIso G).inv ≫ fst G G = fst G G * snd G G := by
  rw [divShearIso_inv_def, lift_fst]

/-- Second projection of `(divShearIso G).inv` is `snd G G`. -/
@[reassoc (attr := simp), grind =]
theorem divShearIso_inv_snd (G : C) [GrpObj G] :
    (divShearIso G).inv ≫ snd G G = snd G G := by
  rw [divShearIso_inv_def, lift_snd]

/-- On `T`-valued points, `(divShearIso G).hom` sends `(a, b)` to `(a / b, b)`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_divShearIso_hom {T : C} (G : C) [GrpObj G] (a b : T ⟶ G) :
    lift a b ≫ (divShearIso G).hom = lift (a / b) b := by
  simp [divShearIso_hom_def]

/-- On `T`-valued points, `(divShearIso G).inv` sends `(u, b)` to `(u * b, b)`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_divShearIso_inv {T : C} (G : C) [GrpObj G] (u b : T ⟶ G) :
    lift u b ≫ (divShearIso G).inv = lift (u * b) b := by
  simp [divShearIso_inv_def, MonObj.comp_mul]

/-- The shear automorphism `divShearIso G` carries the diagonal `lift (𝟙 G) (𝟙 G)` onto the unit
graph `lift (toUnit G ≫ η[G]) (𝟙 G)`. -/
@[reassoc, grind =]
theorem diag_comp_divShearIso_hom (G : C) [GrpObj G] :
    lift (𝟙 G) (𝟙 G) ≫ (divShearIso G).hom = lift (toUnit G ≫ η[G]) (𝟙 G) := by
  rw [lift_comp_divShearIso_hom, div_self', Hom.one_def]

/-- Cartesian square identifying the diagonal `lift (𝟙 G) (𝟙 G) : G ⟶ G ⊗ G` with the pullback of
the unit `η[G] : 𝟙_ C ⟶ G` along the difference morphism `divHom G : G ⊗ G ⟶ G`. -/
theorem isPullback_diag_divHom (G : C) [GrpObj G] :
    IsPullback (lift (𝟙 G) (𝟙 G)) (toUnit G) (divHom G) η[G] where
  w := diag_divHom G
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ s.fst ≫ fst G G)
    (fun s ↦ by
      have hc : (s.fst ≫ fst G G) / (s.fst ≫ snd G G) = 1 := by
        calc (s.fst ≫ fst G G) / (s.fst ≫ snd G G)
            = s.fst ≫ divHom G := (GrpObj.comp_div s.fst (fst G G) (snd G G)).symm
          _ = s.snd ≫ η[G] := s.condition
          _ = toUnit s.pt ≫ η[G] := by rw [toUnit_unique s.snd (toUnit s.pt)]
          _ = 1 := rfl
      have heq : s.fst ≫ fst G G = s.fst ≫ snd G G := div_eq_one.mp hc
      ext
      · simp
      · simp [heq])
    (fun _ ↦ toUnit_unique _ _)
    (fun _ _ hm _ ↦ by simpa using hm =≫ fst G G)⟩

/-- Cartesian square identifying the unit `η[G] : 𝟙_ C ⟶ G` with the pullback of the diagonal
`lift (𝟙 G) (𝟙 G) : G ⟶ G ⊗ G` along the unit graph `lift (toUnit G ≫ η[G]) (𝟙 G) : G ⟶ G ⊗ G`. -/
theorem isPullback_one_diag (G : C) [GrpObj G] :
    IsPullback η[G] η[G] (lift (𝟙 G) (𝟙 G)) (lift (toUnit G ≫ η[G]) (𝟙 G)) where
  w := by ext <;> simp
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ toUnit s.pt)
    (fun s ↦ by
      simpa [← Category.assoc, toUnit_unique (s.snd ≫ toUnit G) (toUnit s.pt)] using
        (s.condition =≫ fst G G).symm)
    (fun s ↦ by
      have h₁ : toUnit s.pt ≫ η[G] = s.fst := by
        simpa [← Category.assoc, toUnit_unique (s.snd ≫ toUnit G) (toUnit s.pt)] using
          (s.condition =≫ fst G G).symm
      have h₂ : s.fst = s.snd := by simpa using s.condition =≫ snd G G
      exact h₁.trans h₂)
    (fun _ _ _ _ ↦ toUnit_unique _ _)⟩

/-- For any parallel pair `a, b : X ⟶ G` into a group object `G`, a morphism `h : T ⟶ X` equalizes
`a` and `b` if and only if `h ≫ (a / b)` is the constant unit morphism `toUnit T ≫ η[G]`. -/
theorem comp_eq_iff_comp_div_eq_one {X G : C} [GrpObj G] (a b : X ⟶ G) {T : C} (h : T ⟶ X) :
    h ≫ a = h ≫ b ↔ h ≫ (a / b) = toUnit T ≫ η[G] := by
  rw [GrpObj.comp_div, ← Hom.one_def, div_eq_one]

/-- A pullback cone realizing `E` as the fiber of `a / b : X ⟶ G` over `η[G] : 𝟙_ C ⟶ G` exhibits
`i : E ⟶ X` as the categorical equalizer of `a` and `b`. -/
noncomputable def isLimitForkOfIsPullbackDiv {E X G : C} [GrpObj G] {a b : X ⟶ G} {i : E ⟶ X}
    (w : i ≫ a = i ≫ b) (hpb : IsPullback i (toUnit E) (a / b) η[G]) :
    IsLimit (Fork.ofι i w) := by
  refine Fork.IsLimit.mk' _ fun s ↦ ?_
  have hs : s.ι ≫ (a / b) = toUnit s.pt ≫ η[G] :=
    (comp_eq_iff_comp_div_eq_one a b s.ι).mp s.condition
  exact ⟨hpb.lift s.ι (toUnit s.pt) hs, hpb.lift_fst s.ι (toUnit s.pt) hs, fun hm ↦
    hpb.hom_ext (hm.trans (hpb.lift_fst s.ι (toUnit s.pt) hs).symm) (toUnit_unique _ _)⟩

/-- Conversely, any equalizer fork `Fork.ofι i w` of `a, b : X ⟶ G` forms a cartesian square over
`η[G] : 𝟙_ C ⟶ G` along the difference morphism `a / b : X ⟶ G`. -/
theorem isPullback_div_of_isLimit_fork {E X G : C} [GrpObj G] {a b : X ⟶ G} {i : E ⟶ X}
    (w : i ≫ a = i ≫ b) (hlim : IsLimit (Fork.ofι i w)) :
    IsPullback i (toUnit E) (a / b) η[G] := by
  have hcond (s : PullbackCone (a / b) η[G]) : s.fst ≫ a = s.fst ≫ b :=
    (comp_eq_iff_comp_div_eq_one a b s.fst).mpr
      (s.condition.trans (by rw [toUnit_unique s.snd (toUnit s.pt)]))
  refine ⟨⟨(comp_eq_iff_comp_div_eq_one a b i).mp w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Fork.IsLimit.lift hlim s.fst (hcond s))
    (fun s ↦ Fork.IsLimit.lift_ι' hlim s.fst (hcond s))
    (fun _ ↦ toUnit_unique _ _)
    (fun s m hm _ ↦ Fork.IsLimit.hom_ext hlim
      (hm.trans (Fork.IsLimit.lift_ι' hlim s.fst (hcond s)).symm))⟩⟩

/-- Equivalence between equalizer limit cones of `a, b : X ⟶ G` and pullback squares of `η[G]`
along the difference morphism `a / b : X ⟶ G`. -/
theorem isLimit_fork_iff_isPullback_div {E X G : C} [GrpObj G] {a b : X ⟶ G} {i : E ⟶ X}
    (w : i ≫ a = i ≫ b) :
    Nonempty (IsLimit (Fork.ofι i w)) ↔ IsPullback i (toUnit E) (a / b) η[G] :=
  ⟨fun ⟨h⟩ ↦ isPullback_div_of_isLimit_fork w h, fun h ↦ ⟨isLimitForkOfIsPullbackDiv w h⟩⟩

end DifferenceShear

end CategoryTheory.GrpObj

/-! ### Neutral-section immersions, diagonal dictionary, and group schemes over fields -/

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

universe u

section MonoidSchemeUnitSection

variable {S : Scheme.{u}}

private lemma isIso_pullback_snd_of_section {X : Scheme.{u}} (s : S ⟶ X) (f : X ⟶ S)
    (hs : s ≫ f = 𝟙 S) : IsIso (pullback.snd (s ≫ f) f) := by
  have h : IsIso (s ≫ f) := hs ▸ inferInstance
  exact (IsPullback.of_hasPullback (s ≫ f) f).isIso_snd_of_isIso

/-- For any monoid scheme `G : Over S`, the unit section `η[G].left : S ⟶ G.left` is a split
monomorphism in `Scheme`, retracted by `G.hom`. -/
scoped instance isSplitMono_one_of_monObj (G : Over S) [MonObj G] : IsSplitMono η[G].left :=
  IsSplitMono.mk' ⟨G.hom, Over.w η[G]⟩

/-- For any monoid scheme `G : Over S`, the unit section `η[G].left : S ⟶ G.left` is a
monomorphism of schemes. -/
theorem mono_one_of_monObj (G : Over S) [MonObj G] : Mono η[G].left := inferInstance

/-- Unconditionally, for any monoid scheme `G : Over S`, the unit section `η[G].left : S ⟶ G.left`
is a locally closed immersion (`IsImmersion`). -/
scoped instance isImmersion_one_of_monObj (G : Over S) [MonObj G] : IsImmersion η[G].left := by
  have heq : η[G].left = η[G].left.graphOver G.hom ≫ pullback.snd (η[G].left ≫ G.hom) G.hom :=
    (η[G].left.graphOver_snd G.hom).symm
  have : IsIso (pullback.snd (η[G].left ≫ G.hom) G.hom) :=
    isIso_pullback_snd_of_section η[G].left G.hom (Over.w η[G])
  rw [heq]
  infer_instance

/-- If a monoid scheme `G : Over S` has quasi-separated structure morphism `G.hom`, its unit
section `η[G].left : S ⟶ G.left` is quasi-compact. -/
scoped instance quasiCompact_one_of_monObj (G : Over S) [MonObj G] [QuasiSeparated G.hom] :
    QuasiCompact η[G].left := by
  have heq : η[G].left = η[G].left.graphOver G.hom ≫ pullback.snd (η[G].left ≫ G.hom) G.hom :=
    (η[G].left.graphOver_snd G.hom).symm
  have : IsIso (pullback.snd (η[G].left ≫ G.hom) G.hom) :=
    isIso_pullback_snd_of_section η[G].left G.hom (Over.w η[G])
  rw [heq]
  infer_instance

/-- If a monoid scheme `G : Over S` has separated structure morphism `G.hom`, its unit section
`η[G].left : S ⟶ G.left` is a closed immersion. -/
scoped instance isClosedImmersion_one_of_monObj (G : Over S) [MonObj G] [IsSeparated G.hom] :
    IsClosedImmersion η[G].left := by
  have heq : η[G].left = η[G].left.graphOver G.hom ≫ pullback.snd (η[G].left ≫ G.hom) G.hom :=
    (η[G].left.graphOver_snd G.hom).symm
  have : IsIso (pullback.snd (η[G].left ≫ G.hom) G.hom) :=
    isIso_pullback_snd_of_section η[G].left G.hom (Over.w η[G])
  rw [heq]
  infer_instance

/-- If a monoid scheme `G : Over S` is separated over `S`, its unit section `η[G].left` is
proper. -/
theorem isProper_one_of_monObj (G : Over S) [MonObj G] [IsSeparated G.hom] :
    IsProper η[G].left := inferInstance

/-- If a monoid scheme `G : Over S` is separated over `S`, its unit section `η[G].left` is an
affine morphism. -/
theorem isAffineHom_one_of_monObj (G : Over S) [MonObj G] [IsSeparated G.hom] :
    IsAffineHom η[G].left := inferInstance

/-- If a monoid scheme `G : Over S` is formally unramified and locally of finite type over `S`, its
unit section `η[G].left : S ⟶ G.left` is an open immersion. -/
scoped instance isOpenImmersion_one_of_monObj (G : Over S) [MonObj G]
    [FormallyUnramified G.hom] [LocallyOfFiniteType G.hom] :
    IsOpenImmersion η[G].left := by
  have heq : η[G].left = η[G].left.graphOver G.hom ≫ pullback.snd (η[G].left ≫ G.hom) G.hom :=
    (η[G].left.graphOver_snd G.hom).symm
  have : IsIso (pullback.snd (η[G].left ≫ G.hom) G.hom) :=
    isIso_pullback_snd_of_section η[G].left G.hom (Over.w η[G])
  rw [heq]
  infer_instance

/-- If a monoid scheme `G : Over S` is unramified (`TauCeti.AlgebraicGeometry.Unramified G.hom`),
its unit section `η[G].left : S ⟶ G.left` is an open immersion. -/
theorem isOpenImmersion_one_of_unramified_monObj (G : Over S) [MonObj G]
    [TauCeti.AlgebraicGeometry.Unramified G.hom] :
    IsOpenImmersion η[G].left := inferInstance

end MonoidSchemeUnitSection

section GroupSchemeDiagonalDictionary

variable {S : Scheme.{u}}

private lemma lift_id_left_eq_diagonal (G : Over S) :
    (lift (𝟙 G) (𝟙 G)).left = pullback.diagonal G.hom := by
  apply pullback.hom_ext <;> simp

/-- For any group scheme `G : Over S`, the relative diagonal `pullback.diagonal G.hom` is the
pullback in `Scheme` of the unit section `η[G].left : S ⟶ G.left` along
`(PaperLib.CategoryTheory.GrpObj.divHom G).left : pullback G.hom G.hom ⟶ G.left`. -/
theorem isPullback_diagonal_divHom_left (G : Over S) [GrpObj G] :
    IsPullback (pullback.diagonal G.hom) G.hom
      (PaperLib.CategoryTheory.GrpObj.divHom G).left η[G].left := by
  simpa only [Over.forget_map, Over.toUnit_left, lift_id_left_eq_diagonal] using
    (PaperLib.CategoryTheory.GrpObj.isPullback_diag_divHom G).map (Over.forget S)

/-- For any group scheme `G : Over S`, the unit section `η[G].left : S ⟶ G.left` is the pullback in
`Scheme` of `pullback.diagonal G.hom` along `(lift (toUnit G ≫ η[G]) (𝟙 G)).left`. -/
theorem isPullback_one_diagonal_left (G : Over S) [GrpObj G] :
    IsPullback η[G].left η[G].left (pullback.diagonal G.hom)
      (lift (toUnit G ≫ η[G]) (𝟙 G)).left := by
  simpa only [Over.forget_map, lift_id_left_eq_diagonal] using
    (PaperLib.CategoryTheory.GrpObj.isPullback_one_diag G).map (Over.forget S)

/-- **Diagonal–unit dictionary for group schemes.** Let `P` be any morphism property of schemes
that is stable under base change, and let `G : Over S` be a group scheme over `S`. Then the
relative diagonal `pullback.diagonal G.hom` satisfies `P` if and only if the unit section
`η[G].left : S ⟶ G.left` satisfies `P`. -/
theorem diagonal_morphismProperty_iff_one (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (G : Over S) [GrpObj G] :
    P (pullback.diagonal G.hom) ↔ P η[G].left :=
  ⟨fun hΔ ↦ P.of_isPullback (isPullback_one_diagonal_left G) hΔ,
    fun he ↦ P.of_isPullback (isPullback_diagonal_divHom_left G).flip he⟩

/-- A group scheme `G : Over S` is separated over `S` if and only if its unit section
`η[G].left : S ⟶ G.left` is a closed immersion. -/
theorem isSeparated_iff_isClosedImmersion_one (G : Over S) [GrpObj G] :
    IsSeparated G.hom ↔ IsClosedImmersion η[G].left :=
  (isSeparated_iff G.hom).trans (diagonal_morphismProperty_iff_one @IsClosedImmersion G)

/-- A group scheme `G : Over S` is separated over `S` if and only if the set-theoretic image
`Set.range η[G].left` of its unit section is closed in `G.left`. -/
theorem isSeparated_iff_isClosed_range_one (G : Over S) [GrpObj G] :
    IsSeparated G.hom ↔ IsClosed (Set.range η[G].left) := by
  rw [isSeparated_iff_isClosedImmersion_one, IsClosedImmersion.iff_isPreimmersion]
  exact ⟨And.right, fun hcl ↦ ⟨inferInstance, hcl⟩⟩

/-- Equivalent characterizations of separatedness of a group scheme `G : Over S`:
`IsSeparated G.hom`, `IsClosedImmersion (pullback.diagonal G.hom)`, `IsClosedImmersion η[G].left`,
and `IsClosed (Set.range η[G].left)`. -/
theorem isSeparated_groupScheme_tfae (G : Over S) [GrpObj G] :
    List.TFAE
      [IsSeparated G.hom,
        IsClosedImmersion (pullback.diagonal G.hom),
        IsClosedImmersion η[G].left,
        IsClosed (Set.range η[G].left)] := by
  tfae_have 1 ↔ 2 := isSeparated_iff G.hom
  tfae_have 1 ↔ 3 := isSeparated_iff_isClosedImmersion_one G
  tfae_have 1 ↔ 4 := isSeparated_iff_isClosed_range_one G
  tfae_finish

/-- A group scheme `G : Over S` is quasi-separated over `S` if and only if its unit section
`η[G].left : S ⟶ G.left` is quasi-compact. -/
theorem quasiSeparated_iff_quasiCompact_one (G : Over S) [GrpObj G] :
    QuasiSeparated G.hom ↔ QuasiCompact η[G].left :=
  (quasiSeparated_iff G.hom).trans (diagonal_morphismProperty_iff_one @QuasiCompact G)

/-- The relative diagonal `pullback.diagonal G.hom` of a group scheme `G : Over S` is an open
immersion if and only if its unit section `η[G].left : S ⟶ G.left` is an open immersion. -/
theorem isOpenImmersion_diagonal_iff_isOpenImmersion_one (G : Over S) [GrpObj G] :
    IsOpenImmersion (pullback.diagonal G.hom) ↔ IsOpenImmersion η[G].left :=
  diagonal_morphismProperty_iff_one @IsOpenImmersion G

/-- A group scheme `G : Over S` locally of finite type over `S` is unramified if and only if its
unit section `η[G].left : S ⟶ G.left` is an open immersion. -/
theorem unramified_iff_isOpenImmersion_one (G : Over S) [GrpObj G] [LocallyOfFiniteType G.hom] :
    TauCeti.AlgebraicGeometry.Unramified G.hom ↔ IsOpenImmersion η[G].left := by
  rw [← isOpenImmersion_diagonal_iff_isOpenImmersion_one]
  refine ⟨fun _ ↦ inferInstance, fun hΔ ↦ ?_⟩
  have : FormallyUnramified G.hom := inferInstance
  exact ⟨⟩

/-- Bundled `Grp (Over S)` form of `isSeparated_iff_isClosedImmersion_one`. -/
theorem Grp.isSeparated_iff_isClosedImmersion_one (G : Grp (Over S)) :
    IsSeparated G.X.hom ↔ IsClosedImmersion η[G.X].left :=
  PaperLib.AlgebraicGeometry.isSeparated_iff_isClosedImmersion_one G.X

/-- Bundled `Grp (Over S)` form of `unramified_iff_isOpenImmersion_one`. -/
theorem Grp.unramified_iff_isOpenImmersion_one (G : Grp (Over S))
    [LocallyOfFiniteType G.X.hom] :
    TauCeti.AlgebraicGeometry.Unramified G.X.hom ↔ IsOpenImmersion η[G.X].left :=
  PaperLib.AlgebraicGeometry.unramified_iff_isOpenImmersion_one G.X

end GroupSchemeDiagonalDictionary

section GroupSchemesOverField

variable {K : Type u} [Field K]

/-- Over a field `K`, every section `x : 𝟙_ (Over (Spec (.of K))) ⟶ X` of a `K`-scheme `X` is a
closed immersion. -/
theorem isClosedImmersion_section_over_field {X : Over (Spec (.of K))}
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : IsClosedImmersion x.left :=
  isClosedImmersion_of_comp_eq_id X.hom x.left (Over.w x)

/-- Over a field `K`, the image point `x.left (IsLocalRing.closedPoint K)` of any `K`-rational
section `x : 𝟙_ (Over (Spec (.of K))) ⟶ X` is a closed singleton in `X.left`. -/
theorem isClosed_singleton_section_over_field {X : Over (Spec (.of K))}
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsClosed ({x.left (IsLocalRing.closedPoint K)} : Set X.left) :=
  TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (Over.w x)

/-- **Every group scheme over a field is separated**, with no finiteness, affineness, or
reducedness assumptions. -/
scoped instance isSeparated_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G] :
    IsSeparated G.hom :=
  (isSeparated_iff_isClosedImmersion_one G).mpr (isClosedImmersion_section_over_field η[G])

/-- Every group scheme over a field is quasi-separated. -/
theorem quasiSeparated_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G] :
    QuasiSeparated G.hom := inferInstance

/-- Bundled `Grp (Over (Spec (.of K)))` separatedness over a field `K`. -/
scoped instance Grp.isSeparated_over_field (G : Grp (Over (Spec (.of K)))) :
    IsSeparated G.X.hom :=
  isSeparated_of_grpObj_over_field G.X

/-- Every scheme locally of finite type over a field `K` (in particular every group scheme locally
of finite type over `K`) is locally Noetherian. -/
scoped instance isLocallyNoetherian_of_over_field (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] : IsLocallyNoetherian X.left :=
  LocallyOfFiniteType.isLocallyNoetherian X.hom

/-- Every scheme locally of finite type over a field `K` (in particular every group scheme locally
of finite type over `K`) has locally connected underlying topological space. -/
scoped instance locallyConnectedSpace_of_over_field (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] : LocallyConnectedSpace X.left :=
  inferInstance

/-- The connected component of the identity `G⁰ ⊆ G` of a group scheme `G` locally of finite type
over a field `K`, equipped with its canonical open-subscheme structure via
`Scheme.connectedComponentOpen`. -/
noncomputable def identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] : G.left.Opens :=
  G.left.connectedComponentOpen (η[G].left (IsLocalRing.closedPoint K))

/-- Explicit unfolding equation for `identityComponentOpen`. -/
theorem identityComponentOpen_def (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    identityComponentOpen G =
      G.left.connectedComponentOpen (η[G].left (IsLocalRing.closedPoint K)) := by rfl

/-- The underlying set of `identityComponentOpen G` is the connected component of the identity. -/
@[simp, grind =]
theorem coe_identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    (identityComponentOpen G : Set G.left) =
      connectedComponent (η[G].left (IsLocalRing.closedPoint K)) := by
  rw [identityComponentOpen_def, Scheme.coe_connectedComponentOpen]

/-- The identity point `η[G].left (IsLocalRing.closedPoint K)` belongs to
`identityComponentOpen G`. -/
theorem mem_identityComponentOpen_one (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    η[G].left (IsLocalRing.closedPoint K) ∈ identityComponentOpen G := by
  rw [← SetLike.mem_coe, coe_identityComponentOpen]
  exact mem_connectedComponent

/-- The underlying set of `identityComponentOpen G` is open in `G.left`. -/
theorem isOpen_identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    IsOpen (identityComponentOpen G : Set G.left) :=
  (identityComponentOpen G).isOpen

/-- The underlying set of `identityComponentOpen G` is closed in `G.left`. -/
theorem isClosed_identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    IsClosed (identityComponentOpen G : Set G.left) := by
  rw [coe_identityComponentOpen]
  exact isClosed_connectedComponent

/-- The connected component of the identity `identityComponentOpen G` is clopen in `G.left`. -/
theorem isClopen_identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    IsClopen (identityComponentOpen G : Set G.left) :=
  ⟨isClosed_identityComponentOpen G, isOpen_identityComponentOpen G⟩

/-- The canonical open inclusion `(identityComponentOpen G).ι : G⁰ ⟶ G` is also a closed
immersion. -/
instance isClosedImmersion_identityComponentOpen_ι (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    IsClosedImmersion (identityComponentOpen G).ι := by
  rw [identityComponentOpen_def]
  infer_instance

/-- The open subscheme `(identityComponentOpen G).toScheme` is connected. -/
instance connectedSpace_identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    ConnectedSpace (identityComponentOpen G).toScheme := by
  rw [identityComponentOpen_def]
  infer_instance

/-- The open subscheme `(identityComponentOpen G).toScheme` is nonempty. -/
theorem nonempty_identityComponentOpen (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    Nonempty (identityComponentOpen G).toScheme :=
  inferInstance

/-- Canonical lift of the unit section `η[G].left : Spec K ⟶ G.left` into the identity-component
open subscheme `(identityComponentOpen G).toScheme`. -/
noncomputable def identityComponentUnitLift (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    Spec (.of K) ⟶ (identityComponentOpen G).toScheme :=
  IsOpenImmersion.lift (identityComponentOpen G).ι η[G].left
    (Set.subset_def.mpr fun _ ⟨(pt : Spec (.of K)), hpt⟩ ↦ by
      subst hpt
      rw [Scheme.Opens.range_ι, coe_identityComponentOpen,
        Subsingleton.elim pt (IsLocalRing.closedPoint K)]
      exact mem_connectedComponent)

/-- Explicit unfolding equation for `identityComponentUnitLift`. -/
theorem identityComponentUnitLift_def (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    identityComponentUnitLift G =
      IsOpenImmersion.lift (identityComponentOpen G).ι η[G].left
        (Set.subset_def.mpr fun _ ⟨(pt : Spec (.of K)), hpt⟩ ↦ by
          subst hpt
          rw [Scheme.Opens.range_ι, coe_identityComponentOpen,
            Subsingleton.elim pt (IsLocalRing.closedPoint K)]
          exact mem_connectedComponent) := by rfl

/-- Composing `identityComponentUnitLift G` with `(identityComponentOpen G).ι` recovers
`η[G].left`. -/
@[reassoc (attr := simp), grind =]
theorem identityComponentUnitLift_ι (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    identityComponentUnitLift G ≫ (identityComponentOpen G).ι = η[G].left := by
  unfold identityComponentUnitLift
  exact IsOpenImmersion.lift_fac _ _ _

/-- A group scheme locally of finite type and geometrically reduced over a field `K` is smooth over
`Spec K`. -/
theorem smooth_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [GeometricallyReduced G.hom] :
    Smooth G.hom := by
  let e : G ≅ Over.mk G.hom := Over.isoMk (Iso.refl G.left) (by simp)
  let : GrpObj (Over.mk G.hom) := GrpObj.ofIso e
  exact smooth_of_grpObj G.hom

/-- A group scheme locally of finite type and geometrically reduced over a field `K` is a regular
scheme (`TauCeti.AlgebraicGeometry.IsRegular G.left`). -/
theorem isRegular_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [GeometricallyReduced G.hom] :
    TauCeti.AlgebraicGeometry.IsRegular G.left :=
  have : Smooth G.hom := smooth_of_grpObj_over_field G
  .of_smooth G.hom

/-- A group scheme locally of finite type and geometrically reduced over a field `K` is a normal
scheme (`TauCeti.AlgebraicGeometry.IsNormalScheme G.left`). -/
theorem isNormalScheme_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [GeometricallyReduced G.hom] :
    TauCeti.AlgebraicGeometry.IsNormalScheme G.left :=
  have := isRegular_of_grpObj_over_field G
  inferInstance

/-- A group scheme locally of finite type and geometrically reduced over a field `K` is reduced. -/
theorem isReduced_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [GeometricallyReduced G.hom] :
    IsReduced G.left :=
  have := isNormalScheme_of_grpObj_over_field G
  inferInstance

/-- A connected group scheme locally of finite type and geometrically reduced over a field `K` is
an integral scheme. -/
theorem isIntegral_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [GeometricallyReduced G.hom] [ConnectedSpace G.left] :
    IsIntegral G.left :=
  have := isRegular_of_grpObj_over_field G
  TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk G.left

/-- A geometrically connected, geometrically reduced group scheme locally of finite type over a
field `K` is geometrically integral over `Spec K`. -/
theorem geometricallyIntegral_of_grpObj_over_field (G : Over (Spec (.of K))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [GeometricallyReduced G.hom] [GeometricallyConnected G.hom] :
    GeometricallyIntegral G.hom := by
  have hsm : Smooth G.hom := smooth_of_grpObj_over_field G
  refine ⟨fun {L} _ y {Z} fst snd hpb ↦ ?_⟩
  have : Smooth snd := MorphismProperty.of_isPullback hpb hsm
  have : TauCeti.AlgebraicGeometry.IsRegular Z := .of_smooth snd
  have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace y fst snd hpb
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk Z

end GroupSchemesOverField

/-! ### Domain-authentic separation witnesses over `Spec ℤ` -/

section SeparationWitnesses

/-- The additive group scheme `𝔾_{a, ℤ}` over `Spec ℤ` has nontrivial underlying carrier. -/
theorem nontrivial_additiveGroup_int :
    Nontrivial (TauCeti.AdditiveGroup.groupScheme ℤ).X.left := by
  rw [TauCeti.AdditiveGroup.groupScheme_X_left]
  let f₀ : SymmetricAlgebra ℤ ℤ →+* ℤ :=
    (MvPolynomial.aeval (fun _ ↦ (0 : ℤ))).toRingHom.comp
      (TauCeti.AdditiveGroup.coordinateAlgEquiv ℤ).toRingHom
  let f₁ : SymmetricAlgebra ℤ ℤ →+* ℤ :=
    (MvPolynomial.aeval (fun _ ↦ (1 : ℤ))).toRingHom.comp
      (TauCeti.AdditiveGroup.coordinateAlgEquiv ℤ).toRingHom
  let p₀ : PrimeSpectrum (SymmetricAlgebra ℤ ℤ) :=
    PrimeSpectrum.comap f₀ ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum (SymmetricAlgebra ℤ ℤ) :=
    PrimeSpectrum.comap f₁ ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : SymmetricAlgebra.ι ℤ ℤ 1 ∈ p₀.asIdeal := by
    change f₀ (SymmetricAlgebra.ι ℤ ℤ 1) = 0
    simp [f₀]
  rw [h] at hmem
  change f₁ (SymmetricAlgebra.ι ℤ ℤ 1) = 0 at hmem
  simp [f₁] at hmem

/-- The structure morphism of `𝔾_{a, ℤ}` over `Spec ℤ` is separated. -/
theorem isSeparated_additiveGroup_int :
    IsSeparated (TauCeti.AdditiveGroup.groupScheme ℤ).X.hom := by
  rw [TauCeti.AdditiveGroup.groupScheme_X_hom]
  infer_instance

/-- The unit section `η[𝔾_{a, ℤ}].left` over `Spec ℤ` is a closed immersion. -/
theorem isClosedImmersion_one_additiveGroup_int :
    IsClosedImmersion η[(TauCeti.AdditiveGroup.groupScheme ℤ).X].left :=
  have := isSeparated_additiveGroup_int
  isClosedImmersion_one_of_monObj (TauCeti.AdditiveGroup.groupScheme ℤ).X

/-- The additive group scheme `𝔾_{a, ℤ}` over `Spec ℤ` is not unramified, since its tangent module
`Derivation ℤ (SymmetricAlgebra ℤ ℤ) ℤ ≃ₗ[ℤ] ℤ` is nontrivial. -/
theorem not_unramified_additiveGroup_int :
    ¬ TauCeti.AlgebraicGeometry.Unramified (TauCeti.AdditiveGroup.groupScheme ℤ).X.hom := by
  intro hunr
  have hspec : TauCeti.AlgebraicGeometry.Unramified
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (SymmetricAlgebra ℤ ℤ)))) := by
    have hcomp : TauCeti.AlgebraicGeometry.Unramified
        (eqToHom (TauCeti.AdditiveGroup.groupScheme_X_left ℤ).symm ≫
          (TauCeti.AdditiveGroup.groupScheme ℤ).X.hom) := inferInstance
    rwa [TauCeti.AdditiveGroup.groupScheme_X_hom, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] at hcomp
  have hfu_spec : FormallyUnramified
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (SymmetricAlgebra ℤ ℤ)))) :=
    hspec.toFormallyUnramified
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
    RingHom.formallyUnramified_algebraMap] at hfu_spec
  have : Subsingleton Ω[SymmetricAlgebra ℤ ℤ⁄ℤ] := hfu_spec.subsingleton_kaehlerDifferential
  have : Subsingleton
      (Derivation ℤ (SymmetricAlgebra ℤ ℤ)
        (TauCeti.Bialgebra.CounitAlgebra ℤ (SymmetricAlgebra ℤ ℤ) ℤ)) :=
    (KaehlerDifferential.linearMapEquivDerivation ℤ (SymmetricAlgebra ℤ ℤ)
      (M := TauCeti.Bialgebra.CounitAlgebra ℤ (SymmetricAlgebra ℤ ℤ) ℤ)).symm.toEquiv.subsingleton
  have : Nontrivial
      (Derivation ℤ (SymmetricAlgebra ℤ ℤ)
        (TauCeti.Bialgebra.CounitAlgebra ℤ (SymmetricAlgebra ℤ ℤ) ℤ)) :=
    (TauCeti.AdditiveGroup.gaTangentLinearEquiv (R := ℤ) (B := ℤ)).toEquiv.nontrivial
  exact false_of_nontrivial_of_subsingleton
    (Derivation ℤ (SymmetricAlgebra ℤ ℤ)
      (TauCeti.Bialgebra.CounitAlgebra ℤ (SymmetricAlgebra ℤ ℤ) ℤ))

/-- The unit section `η[𝔾_{a, ℤ}].left` over `Spec ℤ` is not an open immersion. -/
theorem not_isOpenImmersion_one_additiveGroup_int :
    ¬ IsOpenImmersion η[(TauCeti.AdditiveGroup.groupScheme ℤ).X].left :=
  mt (unramified_iff_isOpenImmersion_one (TauCeti.AdditiveGroup.groupScheme ℤ).X).mpr
    not_unramified_additiveGroup_int

/-- The finite constant group scheme `(ℤ/2ℤ)_ℤ` over `Spec ℤ` has nontrivial underlying carrier. -/
theorem nontrivial_constantGroup_zmod2_int :
    Nontrivial (TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X.left := by
  rw [TauCeti.ConstantGroup.groupScheme_X_left]
  let g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 0
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let p₀ : PrimeSpectrum (TauCeti.ConstantGroup.coordinateRing ℤ (Multiplicative (ZMod 2))) :=
    PrimeSpectrum.comap (TauCeti.ConstantGroup.eval ℤ (Multiplicative (ZMod 2)) g₀).toRingHom
      ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum (TauCeti.ConstantGroup.coordinateRing ℤ (Multiplicative (ZMod 2))) :=
    PrimeSpectrum.comap (TauCeti.ConstantGroup.eval ℤ (Multiplicative (ZMod 2)) g₁).toRingHom
      ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  classical
  let δ₁ := TauCeti.ConstantGroup.delta ℤ (Multiplicative (ZMod 2)) g₁
  have hne : g₀ ≠ g₁ := fun h01 ↦ zero_ne_one (congrArg Multiplicative.toAdd h01)
  have hmem : δ₁ ∈ p₀.asIdeal := by
    change TauCeti.ConstantGroup.eval ℤ (Multiplicative (ZMod 2)) g₀ δ₁ = 0
    simp [δ₁, hne]
  rw [h] at hmem
  change TauCeti.ConstantGroup.eval ℤ (Multiplicative (ZMod 2)) g₁ δ₁ = 0 at hmem
  simp [δ₁] at hmem

/-- The finite constant group scheme `(ℤ/2ℤ)_ℤ` over `Spec ℤ` has separated structure morphism. -/
theorem isSeparated_constantGroup_zmod2_int :
    IsSeparated (TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X.hom := by
  rw [TauCeti.ConstantGroup.groupScheme_X_hom]
  infer_instance

/-- The finite constant group scheme `(ℤ/2ℤ)_ℤ` over `Spec ℤ` has étale structure morphism. -/
theorem etale_constantGroup_zmod2_int :
    Etale (TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X.hom :=
  inferInstance

/-- The unit section of `(ℤ/2ℤ)_ℤ` over `Spec ℤ` is an open immersion. -/
theorem isOpenImmersion_one_constantGroup_zmod2_int :
    IsOpenImmersion η[(TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X].left :=
  inferInstance

/-- The unit section of `(ℤ/2ℤ)_ℤ` over `Spec ℤ` is a closed immersion. -/
theorem isClosedImmersion_one_constantGroup_zmod2_int :
    IsClosedImmersion η[(TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X].left :=
  have := isSeparated_constantGroup_zmod2_int
  isClosedImmersion_one_of_monObj
    (TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X

/-- The finite constant group scheme `(ℤ/2ℤ)_ℤ` over `Spec ℤ` is not connected. -/
theorem not_connectedSpace_constantGroup_zmod2_int :
    ¬ ConnectedSpace
      (TauCeti.ConstantGroup.groupScheme ℤ (Multiplicative (ZMod 2))).X.left := by
  rw [TauCeti.ConstantGroup.groupScheme_X_left]
  intro hconn
  have hconn' : ConnectedSpace
      (PrimeSpectrum (TauCeti.ConstantGroup.coordinateRing ℤ (Multiplicative (ZMod 2)))) := hconn
  let idHom := BialgHom.id ℤ (TauCeti.ConstantGroup.coordinateRing ℤ (Multiplicative (ZMod 2)))
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let p₁ := TauCeti.ConstantGroup.eval ℤ (Multiplicative (ZMod 2)) g₁
  have hp := TauCeti.ConstantGroup.point_comp_eq_one_of_connected
    (Multiplicative (ZMod 2)) hconn' idHom p₁
  have hp' : TauCeti.ConstantGroup.toPoints ℤ (Multiplicative (ZMod 2)) g₁ =
      TauCeti.ConstantGroup.toPoints ℤ (Multiplicative (ZMod 2)) 1 := by
    apply WithConv.ofConv_injective
    rw [TauCeti.ConstantGroup.toPoints_apply, map_one]
    exact congrArg WithConv.ofConv (by simpa [idHom] using hp)
  have heq : g₁ = 1 :=
    TauCeti.ConstantGroup.toPoints_injective (R := ℤ) (G := Multiplicative (ZMod 2)) hp'
  exact one_ne_zero (congrArg Multiplicative.toAdd heq)

end SeparationWitnesses

end AlgebraicGeometry

end PaperLib
