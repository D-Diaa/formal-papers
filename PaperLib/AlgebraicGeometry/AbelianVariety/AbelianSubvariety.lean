module

public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
public import PaperLib.AlgebraicGeometry.AbelianVariety.MordellWeil

import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Closed Subschemes, Translations, and Abelian Subvarieties

Under standard Lean axioms, scheme-theoretic foundations for closed subschemes, translations,
abelian subvarieties,
algebraic and torsion cosets, the Kawamata–Ueno special locus, geometric simplicity, and base
change on `TauCeti.AlgebraicGeometry.AbelianVariety K` using Mathlib's `A.toScheme.IdealSheafData`.

Recall the order-reversing convention for `X Y : A.toScheme.IdealSheafData`: `X ≤ Y` means
`I_X ≤ I_Y`, i.e., `Y.subscheme ⊆ X.subscheme`; thus `⊥` cuts out the full ambient abelian
variety `A` and `⊤` cuts out the empty subscheme `∅`.

## Main declarations

* **Closed subschemes**: `RationalPointsIn`, `pointUnderlying`, `zariskiClosure`, and their lattice
  and support APIs (`rationalPointsIn_{bot,top,antitone,inf,sup,iInf}`).
* **Translations**: `translateOver`, `translateSubscheme`, and their functoriality and support APIs.
* **Abelian subvarieties, cosets, and special locus**: `zeroSubscheme`, `IsAbelianSubvariety`,
  `IsPositiveDimAbelianSubvariety`, `IsAbelianCoset`, `IsTorsionCoset`, `specialLocus`, and
  `IsCosetFree`.
* **Geometric simplicity and base change**: `dim_baseChange`, `IsGeometricallySimple`,
  `baseChangeProj`, `baseChangeRationalPointsMap`, and `baseChangeSubscheme`.
* **Witnesses (under standard Lean axioms)**:
  `exists_rat_elliptic_geometricallySimple_and_cosetFree`
  and
  `exists_rat_product_positiveDimAbelianSubvariety`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

noncomputable section

variable {K : Type u} [Field K]

/-! ### Part 1 — Closed subschemes and rational points -/

section ClosedSubschemes

/-- The set `X(K) ⊆ A(K)` of `K`-rational points lying in `X : A.toScheme.IdealSheafData`. Here
`X ≤ Y` means `Y.subscheme ⊆ X.subscheme` (`⊥` is `A`, `⊤` is `∅`), so `x ∈ X(K)` means
`X ≤ (PointGroup.toPoint x).left.ker`. -/
def RationalPointsIn (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    Set (RationalPoints A) :=
  {x : (RationalPoints A) | X ≤ (PointGroup.toPoint x).left.ker}

/-- Defining formula for `RationalPointsIn A X`. -/
theorem rationalPointsIn_def (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    RationalPointsIn A X = {x : (RationalPoints A) | X ≤ (PointGroup.toPoint x).left.ker} := by
  rw [RationalPointsIn]

/-- Membership criterion for `RationalPointsIn A X`. -/
theorem mem_rationalPointsIn_iff {A : AbelianVariety K} {X : A.toScheme.IdealSheafData}
    {x : (RationalPoints A)} :
    x ∈ RationalPointsIn A X ↔ X ≤ (PointGroup.toPoint x).left.ker := by
  rw [rationalPointsIn_def]; rfl

/-- `x ∈ RationalPointsIn A X` iff `(PointGroup.toPoint x).left` factors through
`X.subschemeι`. -/
theorem mem_rationalPointsIn_iff_exists_factor {A : AbelianVariety K}
    {X : A.toScheme.IdealSheafData} {x : (RationalPoints A)} :
    x ∈ RationalPointsIn A X ↔
      ∃ g : Spec (.of K) ⟶ X.subscheme, g ≫ X.subschemeι = (PointGroup.toPoint x).left := by
  refine ⟨fun hx ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hle : X.subschemeι.ker ≤ (PointGroup.toPoint x).left.ker := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    exact ⟨IsClosedImmersion.lift X.subschemeι (PointGroup.toPoint x).left hle,
      IsClosedImmersion.lift_fac _ _ _⟩
  · rw [mem_rationalPointsIn_iff, ← X.ker_subschemeι, ← hg]
    exact Scheme.Hom.le_ker_comp g X.subschemeι

/-- The ambient ideal sheaf `⊥` cuts out all of `A`, so `RationalPointsIn A ⊥ = Set.univ`. -/
@[simp]
theorem rationalPointsIn_bot (A : AbelianVariety K) : RationalPointsIn A ⊥ = Set.univ := by
  ext x; simp [mem_rationalPointsIn_iff]

/-- The top ideal sheaf `⊤` cuts out `∅`, so `RationalPointsIn A ⊤ = ∅`. -/
@[simp]
theorem rationalPointsIn_top (A : AbelianVariety K) : RationalPointsIn A ⊤ = ∅ := by
  ext x
  simp only [mem_rationalPointsIn_iff, top_le_iff, Set.mem_empty_iff_false, iff_false]
  rw [Scheme.Hom.ker_eq_top_iff_isEmpty]
  exact fun hEmpty ↦ hEmpty.false (IsLocalRing.closedPoint K)

/-- `RationalPointsIn A` is antitone (`X ≤ Y` means `Y.subscheme ⊆ X.subscheme`). -/
theorem rationalPointsIn_antitone (A : AbelianVariety K) : Antitone (RationalPointsIn A) :=
  fun _ _ hXY _ hx ↦ hXY.trans hx

/-- Underlying point of `A.toScheme` obtained by evaluating `(PointGroup.toPoint x).left` at the
unique point of `Spec K`. -/
def pointUnderlying (A : AbelianVariety K) (x : (RationalPoints A)) : A.toScheme :=
  (PointGroup.toPoint x).left (IsLocalRing.closedPoint K)

/-- Defining formula for `pointUnderlying A x`. -/
theorem pointUnderlying_def (A : AbelianVariety K) (x : (RationalPoints A)) :
    pointUnderlying A x = (PointGroup.toPoint x).left (IsLocalRing.closedPoint K) := by
  rw [pointUnderlying]

/-- `x ∈ RationalPointsIn A X` iff `pointUnderlying A x ∈ X.support` (even for non-reduced `X`,
since `Spec K` is reduced). -/
theorem mem_rationalPointsIn_iff_pointUnderlying_mem_support {A : AbelianVariety K}
    {X : A.toScheme.IdealSheafData} {x : (RationalPoints A)} :
    x ∈ RationalPointsIn A X ↔ pointUnderlying A x ∈ X.support := by
  constructor
  · intro hx
    have hsub := Scheme.IdealSheafData.support_antitone (mem_rationalPointsIn_iff.mp hx)
    exact hsub <| by
      rw [pointUnderlying_def]
      exact Scheme.Hom.range_subset_ker_support _ ⟨IsLocalRing.closedPoint K, rfl⟩
  · intro hx
    have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
      inferInstanceAs (Subsingleton (Spec (.of K)))
    have : IsReduced (𝟙_ (Over (Spec (.of K)))).left :=
      inferInstanceAs (IsReduced (Spec (.of K)))
    have hrange : Set.range (PointGroup.toPoint x).left ⊆ (X.support : Set A.toScheme) := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (IsLocalRing.closedPoint K), ← pointUnderlying_def]; exact hx
    have hvan := Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
      (PointGroup.toPoint x).left hrange
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at hvan
    exact mem_rationalPointsIn_iff.mpr (X.le_radical.trans hvan)

private lemma support_inf_eq_sup {S : Scheme.{u}} (I J : S.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  rw [← Scheme.IdealSheafData.support_radical (I ⊓ J), Scheme.IdealSheafData.radical_inf,
    ← Scheme.IdealSheafData.radical_mul, Scheme.IdealSheafData.support_radical,
    Scheme.IdealSheafData.support_mul]

/-- The infimum `X ⊓ Y` cuts out the union, so its `K`-rational points are the union. -/
@[simp]
theorem rationalPointsIn_inf (A : AbelianVariety K) (X Y : A.toScheme.IdealSheafData) :
    RationalPointsIn A (X ⊓ Y) = RationalPointsIn A X ∪ RationalPointsIn A Y := by
  ext x
  simp only [mem_rationalPointsIn_iff_pointUnderlying_mem_support, support_inf_eq_sup,
    Set.mem_union]
  rfl

/-- The supremum `X ⊔ Y` cuts out the intersection. -/
@[simp]
theorem rationalPointsIn_sup (A : AbelianVariety K) (X Y : A.toScheme.IdealSheafData) :
    RationalPointsIn A (X ⊔ Y) = RationalPointsIn A X ∩ RationalPointsIn A Y := by
  ext x; simp only [mem_rationalPointsIn_iff, sup_le_iff, Set.mem_inter_iff]

/-- The `K`-rational points of a finite infimum equal the union of their `K`-rational points. -/
theorem rationalPointsIn_iInf {κ : Type*} [Finite κ] (A : AbelianVariety K)
    (X : κ → A.toScheme.IdealSheafData) :
    RationalPointsIn A (⨅ i : κ, X i) = ⋃ i : κ, RationalPointsIn A (X i) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hfin : ∀ s : Finset κ,
      RationalPointsIn A (⨅ i ∈ s, X i) = ⋃ i ∈ s, RationalPointsIn A (X i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.iInf_insert, rationalPointsIn_inf, ih, Finset.set_biUnion_insert]
  simpa using hfin Finset.univ

/-- The Zariski closure in `A.toScheme` of a set `S ⊆ A(K)` of `K`-rational points. -/
def zariskiClosure (A : AbelianVariety K) (S : Set (RationalPoints A)) : Set A.toScheme :=
  closure (pointUnderlying A '' S)

/-- Defining formula for `zariskiClosure A S`. -/
theorem zariskiClosure_def (A : AbelianVariety K) (S : Set (RationalPoints A)) :
    zariskiClosure A S = closure (pointUnderlying A '' S) := by rw [zariskiClosure]

/-- `zariskiClosure A S` is closed in `A.toScheme`. -/
theorem isClosed_zariskiClosure (A : AbelianVariety K) (S : Set (RationalPoints A)) :
    IsClosed (zariskiClosure A S) := by rw [zariskiClosure_def]; exact isClosed_closure

/-- `zariskiClosure A S ⊆ X.support` if and only if `S ⊆ RationalPointsIn A X`. -/
theorem zariskiClosure_subset_support_iff {A : AbelianVariety K} {S : Set (RationalPoints A)}
    {X : A.toScheme.IdealSheafData} :
    zariskiClosure A S ⊆ (X.support : Set A.toScheme) ↔ S ⊆ RationalPointsIn A X := by
  rw [zariskiClosure_def, X.support.isClosed.closure_subset_iff, Set.image_subset_iff]
  exact ⟨fun h x hx ↦ mem_rationalPointsIn_iff_pointUnderlying_mem_support.mpr (h hx),
    fun h x hx ↦ mem_rationalPointsIn_iff_pointUnderlying_mem_support.mp (h hx)⟩

end ClosedSubschemes

/-! ### Part 2 — Translation automorphisms and translated closed subschemes -/

section Translations

open scoped CategoryTheory.MonObj

private def translateOverHom (A : AbelianVariety K) (x : (RationalPoints A)) :
    A.toOver ⟶ A.toOver :=
  (toUnit A.toOver ≫ PointGroup.toPoint x) * 𝟙 A.toOver

private lemma translateOverHom_zero (A : AbelianVariety K) :
    translateOverHom A 0 = 𝟙 A.toOver := by
  dsimp only [translateOverHom]; rw [PointGroup.toPoint_zero, MonObj.comp_one, _root_.one_mul]

private lemma translateOverHom_comp (A : AbelianVariety K) (x y : (RationalPoints A)) :
    translateOverHom A x ≫ translateOverHom A y = translateOverHom A (x + y) := by
  dsimp only [translateOverHom]
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    isTerminalTensorUnit.hom_ext
      (((toUnit A.toOver ≫ PointGroup.toPoint x) * 𝟙 A.toOver) ≫ toUnit A.toOver)
      (toUnit A.toOver),
    ← _root_.mul_assoc, ← MonObj.comp_mul, ← PointGroup.toPoint_add, add_comm y x]

/-- Translation automorphism `t_x : A ≅ A` over `Spec K` given by adding `x : A(K)` via the
commutative group-scheme structure on `A.toOver`. -/
def translateOver (A : AbelianVariety K) (x : (RationalPoints A)) : A.toOver ≅ A.toOver where
  hom := translateOverHom A x
  inv := translateOverHom A (-x)
  hom_inv_id := by rw [translateOverHom_comp, add_neg_cancel, translateOverHom_zero]
  inv_hom_id := by rw [translateOverHom_comp, neg_add_cancel, translateOverHom_zero]

/-- Explicit formula for `(translateOver A x).hom` in `A.toOver ⟶ A.toOver`. -/
theorem translateOver_hom_def (A : AbelianVariety K) (x : (RationalPoints A)) :
    (translateOver A x).hom = (toUnit A.toOver ≫ PointGroup.toPoint x) * 𝟙 A.toOver := by
  dsimp only [translateOver, translateOverHom]

/-- Translating by `0` is the identity automorphism of `A.toOver`. -/
@[simp]
theorem translateOver_zero (A : AbelianVariety K) : translateOver A 0 = Iso.refl A.toOver := by
  apply Iso.ext; rw [translateOver_hom_def]; exact translateOverHom_zero A

/-- Translation by `x + y` equals the composition of translations by `x` and `y`. -/
theorem translateOver_add (A : AbelianVariety K) (x y : (RationalPoints A)) :
    translateOver A (x + y) = translateOver A x ≪≫ translateOver A y := by
  apply Iso.ext
  change translateOverHom A (x + y) = translateOverHom A x ≫ translateOverHom A y
  exact (translateOverHom_comp A x y).symm

/-- The inverse of `translateOver A x` is `(translateOver A (-x)).hom`. -/
@[simp]
theorem translateOver_inv (A : AbelianVariety K) (x : (RationalPoints A)) :
    (translateOver A x).inv = (translateOver A (-x)).hom := by
  dsimp only [translateOver]

/-- Evaluating `translateOver A x` on a `K`-rational point `y` yields `x + y`. -/
@[reassoc (attr := simp)]
theorem comp_translateOver_hom (A : AbelianVariety K) (x y : (RationalPoints A)) :
    PointGroup.toPoint y ≫ (translateOver A x).hom = PointGroup.toPoint (x + y) := by
  rw [translateOver_hom_def, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    isTerminalTensorUnit.hom_ext (PointGroup.toPoint y ≫ toUnit A.toOver) (𝟙 _),
    Category.id_comp, PointGroup.toPoint_add]

/-- Every homomorphism `f : B ⟶ A` of abelian varieties is equivariant for translations. -/
theorem translateOver_hom_comp_toOverHom {A B : AbelianVariety K} (f : B ⟶ A)
    (b : (RationalPoints B)) :
    (translateOver B b).hom ≫ Hom.toOverHom f =
      Hom.toOverHom f ≫ (translateOver A (RationalPoints.map f b)).hom := by
  rw [translateOver_hom_def, translateOver_hom_def, MonObj.mul_comp, MonObj.comp_mul,
    Category.id_comp, Category.comp_id, Category.assoc, ← RationalPoints.toPoint_map,
    ← Category.assoc (Hom.toOverHom f),
    isTerminalTensorUnit.hom_ext (Hom.toOverHom f ≫ toUnit A.toOver) (toUnit B.toOver)]

/-- Translated closed subscheme `x + X` of `X : A.toScheme.IdealSheafData`, defined as the pullback
of `X` along `(translateOver A (-x)).hom.left`. -/
def translateSubscheme (A : AbelianVariety K) (x : (RationalPoints A))
    (X : A.toScheme.IdealSheafData) : A.toScheme.IdealSheafData :=
  X.comap (translateOver A (-x)).hom.left

/-- Defining formula for `translateSubscheme A x X`. -/
theorem translateSubscheme_def (A : AbelianVariety K) (x : (RationalPoints A))
    (X : A.toScheme.IdealSheafData) :
    translateSubscheme A x X = X.comap (translateOver A (-x)).hom.left := by rw [translateSubscheme]

/-- Translating a closed subscheme by `0` leaves it unchanged. -/
@[simp]
theorem translateSubscheme_zero (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    translateSubscheme A 0 X = X := by
  rw [translateSubscheme_def, neg_zero, translateOver_zero]; exact X.comap_id

/-- Translating by `x + y` equals translating first by `y` and then by `x`. -/
theorem translateSubscheme_add (A : AbelianVariety K) (x y : (RationalPoints A))
    (X : A.toScheme.IdealSheafData) :
    translateSubscheme A (x + y) X = translateSubscheme A x (translateSubscheme A y X) := by
  rw [translateSubscheme_def, translateSubscheme_def, translateSubscheme_def, neg_add,
    translateOver_add]
  exact X.comap_comp (translateOver A (-x)).hom.left (translateOver A (-y)).hom.left

/-- Translating `⊥` yields `⊥`. -/
@[simp]
theorem translateSubscheme_bot (A : AbelianVariety K) (x : (RationalPoints A)) :
    translateSubscheme A x ⊥ = ⊥ := by
  rw [translateSubscheme_def]; exact Scheme.IdealSheafData.comap_bot _

/-- Translating `⊤` yields `⊤`. -/
@[simp]
theorem translateSubscheme_top (A : AbelianVariety K) (x : (RationalPoints A)) :
    translateSubscheme A x ⊤ = ⊤ := by
  rw [translateSubscheme_def]; exact Scheme.IdealSheafData.comap_top _

/-- Translation of closed subschemes is monotone in the ideal-sheaf order. -/
theorem translateSubscheme_mono (A : AbelianVariety K) (x : (RationalPoints A)) :
    Monotone (translateSubscheme A x) := fun _ _ h ↦ by
  rw [translateSubscheme_def, translateSubscheme_def]; exact Scheme.IdealSheafData.comap_mono _ h

/-- A `K`-rational point `y` lies in `translateSubscheme A x X` iff `y - x` lies in `X`. -/
@[simp, grind =]
theorem mem_rationalPointsIn_translateSubscheme_iff {A : AbelianVariety K}
    {x y : (RationalPoints A)} {X : A.toScheme.IdealSheafData} :
    y ∈ RationalPointsIn A (translateSubscheme A x X) ↔ y - x ∈ RationalPointsIn A X := by
  rw [mem_rationalPointsIn_iff, mem_rationalPointsIn_iff, translateSubscheme_def,
    ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker]
  have hcomp :
      (PointGroup.toPoint y).left ≫ (translateOver A (-x)).hom.left =
        (PointGroup.toPoint (y - x)).left := by
    simpa only [Over.comp_left, neg_add_eq_sub] using
      congrArg Over.Hom.left (comp_translateOver_hom A (-x) y)
  rw [hcomp]

/-- The support of `translateSubscheme A x X` is the preimage of `X.support` under `-x`. -/
@[simp]
theorem support_translateSubscheme (A : AbelianVariety K) (x : (RationalPoints A))
    (X : A.toScheme.IdealSheafData) :
    (translateSubscheme A x X).support =
      X.support.preimage (translateOver A (-x)).hom.left.continuous := by
  rw [translateSubscheme_def]
  exact Scheme.IdealSheafData.support_comap X (translateOver A (-x)).hom.left

end Translations

/-! ### Part 3 — Abelian subvarieties, cosets, special locus, simplicity, and base change -/

section AbelianSubvarieties

/-- The origin closed subscheme `{0} ⊆ A`, defined as the kernel ideal sheaf of
`1 : trivial K ⟶ A`. -/
def zeroSubscheme (A : AbelianVariety K) : A.toScheme.IdealSheafData :=
  (Hom.toSchemeHom (1 : trivial K ⟶ A)).ker

/-- Defining formula for `zeroSubscheme A`. -/
theorem zeroSubscheme_def (A : AbelianVariety K) :
    zeroSubscheme A = (Hom.toSchemeHom (1 : trivial K ⟶ A)).ker := by rw [zeroSubscheme]

/-- `zeroSubscheme A` coincides with the kernel ideal sheaf of `A.zeroSection`. -/
theorem zeroSubscheme_eq_zeroSection_ker (A : AbelianVariety K) :
    zeroSubscheme A = A.zeroSection.ker := by
  rw [zeroSubscheme_def, Subsingleton.elim (1 : trivial K ⟶ A) (fromTrivial A),
    ← toSchemeHom_fromTrivial A]
  exact (Scheme.Hom.ker_comp_of_isIso (eqToHom (trivial_toScheme K).symm)
    (Hom.toSchemeHom (fromTrivial A))).symm

private lemma toPoint_zero_left (A : AbelianVariety K) :
    (PointGroup.toPoint (0 : (RationalPoints A))).left = A.zeroSection :=
  congrArg Over.Hom.left <| by
    rw [PointGroup.toPoint_zero, CategoryTheory.Hom.one_def,
      isTerminalTensorUnit.hom_ext (toUnit _) (𝟙 _), Category.id_comp]

private lemma toPoint_left_comp_hom (A : AbelianVariety K) (x : (RationalPoints A)) :
    (PointGroup.toPoint x).left ≫ A.toOver.hom = 𝟙 (Spec (.of K)) := by
  simpa only [Over.tensorUnit_hom] using (PointGroup.toPoint x).w

/-- The only `K`-rational point of `zeroSubscheme A` is `0`. -/
@[simp]
theorem rationalPointsIn_zeroSubscheme (A : AbelianVariety K) :
    RationalPointsIn A (zeroSubscheme A) = {0} := by
  ext x
  rw [mem_rationalPointsIn_iff, zeroSubscheme_eq_zeroSection_ker, Set.mem_singleton_iff]
  have : IsClosedImmersion A.zeroSection :=
    A.zeroSection.isClosedImmersion_of_comp_eq_id A.zeroSection_comp_toOver_hom
  rw [Scheme.Hom.ker_le_ker_iff_of_comp_eq_id A.zeroSection (PointGroup.toPoint x).left
    A.zeroSection_comp_toOver_hom (toPoint_left_comp_hom A x)]
  refine ⟨fun h ↦ PointGroup.ext (Over.OverMorphism.ext ?_),
    fun h ↦ by rw [h, toPoint_zero_left]⟩
  rw [toPoint_zero_left]; exact h.symm

/-- The only `K`-rational point of `translateSubscheme A x (zeroSubscheme A)` is `x`. -/
@[simp]
theorem rationalPointsIn_translateSubscheme_zeroSubscheme (A : AbelianVariety K)
    (x : (RationalPoints A)) :
    RationalPointsIn A (translateSubscheme A x (zeroSubscheme A)) = {x} := by
  ext y; simp [sub_eq_zero]

/-- `B : A.toScheme.IdealSheafData` is an **abelian subvariety** of `A` if it is the kernel ideal
sheaf of a closed-immersion homomorphism `j : B' ⟶ A`. -/
def IsAbelianSubvariety (A : AbelianVariety K) (B : A.toScheme.IdealSheafData) : Prop :=
  ∃ (B' : AbelianVariety K) (j : B' ⟶ A),
    IsClosedImmersion (Hom.toSchemeHom j) ∧ B = (Hom.toSchemeHom j).ker

/-- Characterization of `IsAbelianSubvariety A B`. -/
@[grind =]
theorem isAbelianSubvariety_iff (A : AbelianVariety K) (B : A.toScheme.IdealSheafData) :
    IsAbelianSubvariety A B ↔
      ∃ (B' : AbelianVariety K) (j : B' ⟶ A),
        IsClosedImmersion (Hom.toSchemeHom j) ∧ B = (Hom.toSchemeHom j).ker := Iff.rfl

/-- The origin `zeroSubscheme A` is an abelian subvariety of `A`. -/
theorem isAbelianSubvariety_zeroSubscheme (A : AbelianVariety K) :
    IsAbelianSubvariety A (zeroSubscheme A) := by
  have : IsClosedImmersion A.zeroSection :=
    A.zeroSection.isClosedImmersion_of_comp_eq_id A.zeroSection_comp_toOver_hom
  have hci : IsClosedImmersion (Hom.toSchemeHom (1 : trivial K ⟶ A)) := by
    rw [show Hom.toSchemeHom (1 : trivial K ⟶ A) =
        eqToHom (trivial_toScheme K) ≫ A.zeroSection by
      rw [Subsingleton.elim (1 : trivial K ⟶ A) (fromTrivial A), ← toSchemeHom_fromTrivial A,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]]
    infer_instance
  exact ⟨trivial K, 1, hci, zeroSubscheme_def A⟩

/-- The full ambient abelian variety `⊥` is an abelian subvariety of `A`. -/
theorem isAbelianSubvariety_bot (A : AbelianVariety K) : IsAbelianSubvariety A ⊥ :=
  ⟨A, 𝟙 A, by rw [Hom.toSchemeHom_id]; infer_instance,
    by rw [Hom.toSchemeHom_id, Scheme.Hom.ker_eq_bot_of_isIso]⟩

/-- For a closed-immersion homomorphism `j : B' ⟶ A`, `RationalPointsIn A (Hom.toSchemeHom j).ker`
equals `Set.range (RationalPoints.map j)`. -/
theorem rationalPointsIn_ker_eq_range_map {A B' : AbelianVariety K} (j : B' ⟶ A)
    [IsClosedImmersion (Hom.toSchemeHom j)] :
    RationalPointsIn A (Hom.toSchemeHom j).ker = Set.range (RationalPoints.map j) := by
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · let g : Spec (.of K) ⟶ B'.toScheme :=
      IsClosedImmersion.lift (Hom.toSchemeHom j) (PointGroup.toPoint x).left
        (mem_rationalPointsIn_iff.mp hx)
    have hg : g ≫ Hom.toSchemeHom j = (PointGroup.toPoint x).left :=
      IsClosedImmersion.lift_fac _ _ _
    have hgw : g ≫ B'.toOver.hom = (𝟙_ (Over (Spec (.of K)))).hom := by
      rw [← Hom.toSchemeHom_comp_hom j, ← Category.assoc, hg]; exact (PointGroup.toPoint x).w
    refine ⟨PointGroup.ofPoint (Over.homMk g hgw), PointGroup.ext (Over.OverMorphism.ext ?_)⟩
    rw [RationalPoints.toPoint_map, Over.comp_left, PointGroup.toPoint_ofPoint]; exact hg
  · subst hb; rw [mem_rationalPointsIn_iff, RationalPoints.toPoint_map, Over.comp_left]
    exact Scheme.Hom.le_ker_comp (PointGroup.toPoint b).left (Hom.toSchemeHom j)

/-- Every abelian subvariety contains `0 : A(K)`. -/
theorem IsAbelianSubvariety.zero_mem {A : AbelianVariety K} {B : A.toScheme.IdealSheafData}
    (hB : IsAbelianSubvariety A B) : 0 ∈ RationalPointsIn A B := by
  obtain ⟨B', j, _, rfl⟩ := hB
  rw [rationalPointsIn_ker_eq_range_map j]; exact ⟨0, map_zero _⟩

/-- The `K`-rational points of an abelian subvariety are closed under addition. -/
theorem IsAbelianSubvariety.add_mem {A : AbelianVariety K} {B : A.toScheme.IdealSheafData}
    (hB : IsAbelianSubvariety A B) {x y : (RationalPoints A)}
    (hx : x ∈ RationalPointsIn A B) (hy : y ∈ RationalPointsIn A B) :
    x + y ∈ RationalPointsIn A B := by
  obtain ⟨B', j, _, rfl⟩ := hB
  rw [rationalPointsIn_ker_eq_range_map j] at hx hy ⊢
  obtain ⟨bx, rfl⟩ := hx; obtain ⟨by', rfl⟩ := hy; exact ⟨bx + by', map_add _ bx by'⟩

/-- The `K`-rational points of an abelian subvariety are closed under negation. -/
theorem IsAbelianSubvariety.neg_mem {A : AbelianVariety K} {B : A.toScheme.IdealSheafData}
    (hB : IsAbelianSubvariety A B) {x : (RationalPoints A)} (hx : x ∈ RationalPointsIn A B) :
    -x ∈ RationalPointsIn A B := by
  obtain ⟨B', j, _, rfl⟩ := hB
  rw [rationalPointsIn_ker_eq_range_map j] at hx ⊢
  obtain ⟨bx, rfl⟩ := hx; exact ⟨-bx, map_neg _ bx⟩

private lemma comap_eq_map_inv {S : Scheme.{u}} (e : S ≅ S) (I : S.IdealSheafData) :
    I.comap e.hom = I.map e.inv := by
  apply le_antisymm
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp,
      e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  · rw [← Scheme.IdealSheafData.comap_id (I.map e.inv), ← e.hom_inv_id,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ (Scheme.IdealSheafData.comap_map_le _ _)

/-- An abelian subvariety `B` is invariant under translation by any `y ∈ RationalPointsIn A B`. -/
theorem IsAbelianSubvariety.translateSubscheme_eq_self {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B)
    {y : (RationalPoints A)} (hy : y ∈ RationalPointsIn A B) : translateSubscheme A y B = B := by
  obtain ⟨B', j, _, rfl⟩ := hB
  rw [rationalPointsIn_ker_eq_range_map j] at hy; obtain ⟨b, rfl⟩ := hy
  let e : A.toScheme ≅ A.toScheme :=
    (Over.forget (Spec (.of K))).mapIso (translateOver A (-RationalPoints.map j b))
  have he_inv : e.inv = (translateOver A (RationalPoints.map j b)).hom.left := by
    change (translateOver A (-RationalPoints.map j b)).inv.left = _
    rw [translateOver_inv, neg_neg]
  have heq : Hom.toSchemeHom j ≫ (translateOver A (RationalPoints.map j b)).hom.left =
      (translateOver B' b).hom.left ≫ Hom.toSchemeHom j := by
    simpa only [Over.comp_left] using
      (congrArg Over.Hom.left (translateOver_hom_comp_toOverHom j b)).symm
  rw [translateSubscheme_def, show (translateOver A (-RationalPoints.map j b)).hom.left = e.hom
    from rfl, comap_eq_map_inv e, he_inv, Scheme.IdealSheafData.map_ker, heq]
  have : IsIso (translateOver B' b).hom.left :=
    (Over.forget (Spec (.of K))).map_isIso (translateOver B' b).hom
  exact Scheme.Hom.ker_comp_of_isIso (translateOver B' b).hom.left (Hom.toSchemeHom j)

private lemma ker_eq_zeroSubscheme_of_dim_eq_zero {A B' : AbelianVariety K} (j : B' ⟶ A)
    (hdim : B'.dim = 0) : (Hom.toSchemeHom j).ker = zeroSubscheme A := by
  let e : B' ≅ trivial K := ((isZero_iff_dim_eq_zero B').mpr hdim).iso (isZeroTrivial K)
  have hsch :
      Hom.toSchemeHom e.inv ≫ Hom.toSchemeHom j = Hom.toSchemeHom (1 : trivial K ⟶ A) := by
    rw [← Hom.toSchemeHom_comp, Subsingleton.elim (e.inv ≫ j) (1 : trivial K ⟶ A)]
  have : IsIso (Hom.toSchemeHom e.inv) := by rw [← isoToScheme_inv e]; infer_instance
  rw [zeroSubscheme_def, ← hsch, Scheme.Hom.ker_comp_of_isIso]

/-- Every abelian subvariety of a simple abelian variety is either `zeroSubscheme A` or `⊥`. -/
theorem IsAbelianSubvariety.eq_zeroSubscheme_or_eq_bot_of_isSimple {A : AbelianVariety K}
    (hA : IsSimple A) {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) :
    B = zeroSubscheme A ∨ B = ⊥ := by
  obtain ⟨B', j, hci, rfl⟩ := hB
  rcases ((isSimple_iff A).mp hA).2 B' j hci with hdim | hiso
  · exact Or.inl (ker_eq_zeroSubscheme_of_dim_eq_zero j hdim)
  · right
    have : IsIso (Hom.toSchemeHom j) := by
      rw [← asIso_hom j, ← isoToScheme_hom (asIso j)]; infer_instance
    exact Scheme.Hom.ker_eq_bot_of_isIso (Hom.toSchemeHom j)

/-- `B` is a **positive-dimensional abelian subvariety** if it is the kernel ideal sheaf of a
closed-immersion homomorphism `j : B' ⟶ A` from an abelian variety `B'` with `B'.dim ≠ 0`. -/
def IsPositiveDimAbelianSubvariety (A : AbelianVariety K) (B : A.toScheme.IdealSheafData) :
    Prop :=
  ∃ (B' : AbelianVariety K) (j : B' ⟶ A),
    B'.dim ≠ 0 ∧ IsClosedImmersion (Hom.toSchemeHom j) ∧ B = (Hom.toSchemeHom j).ker

/-- Defining formula for `IsPositiveDimAbelianSubvariety A B`. -/
theorem isPositiveDimAbelianSubvariety_def (A : AbelianVariety K) (B : A.toScheme.IdealSheafData) :
    IsPositiveDimAbelianSubvariety A B ↔
      ∃ (B' : AbelianVariety K) (j : B' ⟶ A),
        B'.dim ≠ 0 ∧ IsClosedImmersion (Hom.toSchemeHom j) ∧ B = (Hom.toSchemeHom j).ker :=
  Iff.rfl

/-- Every positive-dimensional abelian subvariety is an abelian subvariety. -/
theorem IsPositiveDimAbelianSubvariety.isAbelianSubvariety {A : AbelianVariety K}
    {B : A.toScheme.IdealSheafData} (hB : IsPositiveDimAbelianSubvariety A B) :
    IsAbelianSubvariety A B := let ⟨B', j, _, hci, hker⟩ := hB; ⟨B', j, hci, hker⟩

/-- `IsPositiveDimAbelianSubvariety A B` iff `IsAbelianSubvariety A B ∧ B ≠ zeroSubscheme A`. -/
theorem isPositiveDimAbelianSubvariety_iff (A : AbelianVariety K) (B : A.toScheme.IdealSheafData) :
    IsPositiveDimAbelianSubvariety A B ↔ IsAbelianSubvariety A B ∧ B ≠ zeroSubscheme A := by
  constructor
  · rintro ⟨B', j, hdim, hci, rfl⟩
    refine ⟨⟨B', j, hci, rfl⟩, fun hzero ↦ hdim ?_⟩
    rw [zeroSubscheme_eq_zeroSection_ker] at hzero
    have : IsClosedImmersion A.zeroSection :=
      A.zeroSection.isClosedImmersion_of_comp_eq_id A.zeroSection_comp_toOver_hom
    let f : Spec (.of K) ⟶ B'.toScheme :=
      IsClosedImmersion.lift (Hom.toSchemeHom j) A.zeroSection hzero.le
    have : IsIso f := IsClosedImmersion.isIso_lift (Hom.toSchemeHom j) A.zeroSection hzero
    have hdim_eq : topologicalKrullDim (Spec (.of K)) = topologicalKrullDim B'.toScheme :=
      (asIso f).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    rw [dim_def, ← hdim_eq, ← trivial_toScheme K, ← dim_def, dim_trivial]
  · rintro ⟨⟨B', j, hci, rfl⟩, hne⟩
    exact ⟨B', j, fun hdim ↦ hne (ker_eq_zeroSubscheme_of_dim_eq_zero j hdim), hci, rfl⟩

/-- When `A.dim ≠ 0`, `⊥` is a positive-dimensional abelian subvariety of `A`. -/
theorem isPositiveDimAbelianSubvariety_bot_of_dim_ne_zero {A : AbelianVariety K}
    (hA : A.dim ≠ 0) : IsPositiveDimAbelianSubvariety A ⊥ :=
  ⟨A, 𝟙 A, hA, by rw [Hom.toSchemeHom_id]; infer_instance,
    by rw [Hom.toSchemeHom_id, Scheme.Hom.ker_eq_bot_of_isIso]⟩

/-- `C` is an **abelian coset** if `C = translateSubscheme A x B` for some `x : A(K)` and abelian
subvariety `B` of `A`. -/
def IsAbelianCoset (A : AbelianVariety K) (C : A.toScheme.IdealSheafData) : Prop :=
  ∃ (x : (RationalPoints A)) (B : A.toScheme.IdealSheafData),
    IsAbelianSubvariety A B ∧ C = translateSubscheme A x B

/-- Characterization of `IsAbelianCoset A C`. -/
@[grind =]
theorem isAbelianCoset_iff (A : AbelianVariety K) (C : A.toScheme.IdealSheafData) :
    IsAbelianCoset A C ↔
      ∃ (x : (RationalPoints A)) (B : A.toScheme.IdealSheafData),
        IsAbelianSubvariety A B ∧ C = translateSubscheme A x B := Iff.rfl

/-- `C` is a **torsion coset** if `C = translateSubscheme A t B` for some
`t ∈ AddCommGroup.torsion A(K)` and abelian subvariety `B` of `A`. -/
def IsTorsionCoset (A : AbelianVariety K) (C : A.toScheme.IdealSheafData) : Prop :=
  ∃ (t : (RationalPoints A)) (B : A.toScheme.IdealSheafData),
    t ∈ AddCommGroup.torsion (RationalPoints A) ∧
      IsAbelianSubvariety A B ∧ C = translateSubscheme A t B

/-- Characterization of `IsTorsionCoset A C`. -/
@[grind =]
theorem isTorsionCoset_iff (A : AbelianVariety K) (C : A.toScheme.IdealSheafData) :
    IsTorsionCoset A C ↔
      ∃ (t : (RationalPoints A)) (B : A.toScheme.IdealSheafData),
        t ∈ AddCommGroup.torsion (RationalPoints A) ∧
          IsAbelianSubvariety A B ∧ C = translateSubscheme A t B := Iff.rfl

/-- Every torsion coset is an abelian coset. -/
theorem IsTorsionCoset.isAbelianCoset {A : AbelianVariety K} {C : A.toScheme.IdealSheafData}
    (hC : IsTorsionCoset A C) : IsAbelianCoset A C :=
  let ⟨t, B, _, hB, h⟩ := hC; ⟨t, B, hB, h⟩

/-- A translate `x + B` of an abelian subvariety `B` is a torsion coset iff its `K`-rational points
meet `AddCommGroup.torsion A(K)`. -/
theorem isTorsionCoset_translateSubscheme_iff {A : AbelianVariety K} {x : (RationalPoints A)}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) :
    IsTorsionCoset A (translateSubscheme A x B) ↔
      (RationalPointsIn A (translateSubscheme A x B) ∩
        (AddCommGroup.torsion (RationalPoints A) : Set (RationalPoints A))).Nonempty := by
  constructor
  · rintro ⟨t, B₁, ht, hB₁, heq⟩
    refine ⟨t, ?_, ht⟩
    rw [heq, mem_rationalPointsIn_translateSubscheme_iff, sub_self]; exact hB₁.zero_mem
  · rintro ⟨t, htx, ht⟩
    rw [mem_rationalPointsIn_translateSubscheme_iff] at htx
    refine ⟨t, B, ht, hB, ?_⟩
    rw [← sub_add_cancel t x, add_comm (t - x) x, translateSubscheme_add,
      hB.translateSubscheme_eq_self htx]

/-- The **Kawamata–Ueno special locus** of `X`: all `x : A(K)` through which `X` contains a
translate `x + B` of a positive-dimensional abelian subvariety `B`. -/
def specialLocus (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) : Set (RationalPoints A) :=
  {x | ∃ B, IsPositiveDimAbelianSubvariety A B ∧ X ≤ translateSubscheme A x B}

/-- Defining formula for `specialLocus A X`. -/
theorem specialLocus_def (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    specialLocus A X =
      {x | ∃ B, IsPositiveDimAbelianSubvariety A B ∧ X ≤ translateSubscheme A x B} := by
  rw [specialLocus]

/-- Membership criterion for `specialLocus A X`. -/
@[grind =]
theorem mem_specialLocus_iff {A : AbelianVariety K} {X : A.toScheme.IdealSheafData}
    {x : (RationalPoints A)} :
    x ∈ specialLocus A X ↔
      ∃ B, IsPositiveDimAbelianSubvariety A B ∧ X ≤ translateSubscheme A x B := by
  rw [specialLocus_def]; rfl

/-- Every point of `specialLocus A X` lies in `RationalPointsIn A X`. -/
theorem specialLocus_subset_rationalPointsIn (A : AbelianVariety K)
    (X : A.toScheme.IdealSheafData) : specialLocus A X ⊆ RationalPointsIn A X := by
  rintro x hx; obtain ⟨B, hB, hle⟩ := mem_specialLocus_iff.mp hx
  exact rationalPointsIn_antitone A hle
    (mem_rationalPointsIn_translateSubscheme_iff.mpr
      (by rw [sub_self]; exact hB.isAbelianSubvariety.zero_mem))

/-- `X` is **coset-free** if it contains no translate of a positive-dimensional abelian subvariety.
-/
def IsCosetFree (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) : Prop :=
  ∀ (x : (RationalPoints A)) (B : A.toScheme.IdealSheafData),
    IsPositiveDimAbelianSubvariety A B → ¬ (X ≤ translateSubscheme A x B)

/-- Characterization of `IsCosetFree A X`. -/
@[grind =]
theorem isCosetFree_iff (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    IsCosetFree A X ↔
      ∀ (x : (RationalPoints A)) (B : A.toScheme.IdealSheafData),
        IsPositiveDimAbelianSubvariety A B → ¬ (X ≤ translateSubscheme A x B) := Iff.rfl

/-- `X` is coset-free if and only if its Kawamata–Ueno special locus is empty. -/
theorem isCosetFree_iff_specialLocus_eq_empty (A : AbelianVariety K)
    (X : A.toScheme.IdealSheafData) : IsCosetFree A X ↔ specialLocus A X = ∅ := by
  simp [isCosetFree_iff, mem_specialLocus_iff, Set.eq_empty_iff_forall_notMem]

/-- Every proper closed subscheme (`X ≠ ⊥`) of a simple abelian variety is coset-free. -/
theorem isCosetFree_of_isSimple_of_ne_bot {A : AbelianVariety K} (hA : IsSimple A)
    {X : A.toScheme.IdealSheafData} (hX : X ≠ ⊥) : IsCosetFree A X := by
  intro x B hB hle
  obtain ⟨hBab, hBne⟩ := (isPositiveDimAbelianSubvariety_iff A B).mp hB
  rcases hBab.eq_zeroSubscheme_or_eq_bot_of_isSimple hA with h0 | hbot
  · exact hBne h0
  · rw [hbot, translateSubscheme_bot, le_bot_iff] at hle; exact hX hle

/-- The origin `zeroSubscheme A` is coset-free on every abelian variety `A`. -/
theorem isCosetFree_zeroSubscheme (A : AbelianVariety K) :
    IsCosetFree A (zeroSubscheme A) := by
  intro x B hB hle
  have hx := specialLocus_subset_rationalPointsIn A (zeroSubscheme A)
    (mem_specialLocus_iff.mpr ⟨B, hB, hle⟩)
  rw [rationalPointsIn_zeroSubscheme, Set.mem_singleton_iff] at hx; subst hx
  rw [translateSubscheme_zero, zeroSubscheme_eq_zeroSection_ker] at hle
  obtain ⟨B', j, hdim, hci, rfl⟩ := hB
  have : IsClosedImmersion A.zeroSection :=
    A.zeroSection.isClosedImmersion_of_comp_eq_id A.zeroSection_comp_toOver_hom
  let g : B'.toScheme ⟶ Spec (.of K) :=
    IsClosedImmersion.lift A.zeroSection (Hom.toSchemeHom j) hle
  have hg : g ≫ A.zeroSection = Hom.toSchemeHom j := IsClosedImmersion.lift_fac _ _ _
  have hsub : Subsingleton B'.toScheme := ⟨fun p q ↦ hci.isClosedEmbedding.injective <| by
    rw [← hg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Subsingleton.elim (g p) (g q)]⟩
  exact hdim ((surjective_zeroSection_iff B').mp
    ((surjective_iff _).mpr fun p ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ p⟩))

/-- The empty subscheme `⊤` is coset-free on every abelian variety `A`. -/
theorem isCosetFree_top (A : AbelianVariety K) : IsCosetFree A ⊤ := fun x B hB hle ↦ by
  have hx := specialLocus_subset_rationalPointsIn A ⊤ (mem_specialLocus_iff.mpr ⟨B, hB, hle⟩)
  rw [rationalPointsIn_top] at hx; exact hx

/-- On any positive-dimensional abelian variety `A`, `⊥` is not coset-free. -/
theorem not_isCosetFree_bot_of_dim_ne_zero {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    ¬ IsCosetFree A ⊥ :=
  fun h ↦ h 0 ⊥ (isPositiveDimAbelianSubvariety_bot_of_dim_ne_zero hA) bot_le

end AbelianSubvarieties

/-! ### Geometric simplicity and field base change -/

section GeometricSimplicity

/-- Base change along any field extension `L / K` preserves `A.dim`. -/
theorem dim_baseChange (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).dim = A.dim := by
  have hnonempty : Nonempty (A.baseChange L).toScheme := ⟨(A.baseChange L).zeroPoint⟩
  rw [baseChange_toScheme] at hnonempty
  rw [baseChange_dim, topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (n := Module.finrank K A.TangentSpace), finrank_tangentSpace_eq_dim A]

/-- `A` over `K` is **geometrically simple** if `A.baseChange Ω` is simple over every
algebraically closed extension `Ω / K` in the same universe. -/
def IsGeometricallySimple (A : AbelianVariety K) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω], IsSimple (A.baseChange Ω)

/-- Characterization of `IsGeometricallySimple A`. -/
@[grind =]
theorem isGeometricallySimple_iff (A : AbelianVariety K) :
    IsGeometricallySimple A ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω], IsSimple (A.baseChange Ω) :=
  Iff.rfl

/-- Geometric simplicity is preserved under isomorphisms of abelian varieties. -/
theorem IsGeometricallySimple.of_iso {A B : AbelianVariety K} (hA : IsGeometricallySimple A)
    (e : A ≅ B) : IsGeometricallySimple B := fun Ω _ _ _ ↦
  IsSimple.of_iso (hA Ω) (eqToIso (baseChangeFunctor_obj Ω A).symm ≪≫
    (baseChangeFunctor Ω).mapIso e ≪≫ eqToIso (baseChangeFunctor_obj Ω B))

/-- Every elliptic curve `W.toAbelianVariety` over any field `K` is geometrically simple. -/
theorem isGeometricallySimple_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    IsGeometricallySimple W.toAbelianVariety := fun Ω _ _ _ ↦
  IsSimple.of_iso (isSimple_toAbelianVariety (W.map (algebraMap K Ω)))
    (W.toAbelianVarietyBaseChangeIso Ω)

variable (K) in
/-- The trivial zero-dimensional abelian variety `trivial K` is not geometrically simple. -/
theorem not_isGeometricallySimple_trivial : ¬ IsGeometricallySimple (trivial K) := fun h ↦
  not_isSimple_trivial (AlgebraicClosure K)
    (IsSimple.of_iso (h (AlgebraicClosure K)) (baseChangeTrivialIso K (AlgebraicClosure K)))

/-- The product `A.prod B` of two positive-dimensional abelian varieties is never geometrically
simple. -/
theorem not_isGeometricallySimple_prod_of_dim_ne_zero {A B : AbelianVariety K}
    (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ IsGeometricallySimple (A.prod B) := by
  intro h
  let Ω := AlgebraicClosure K
  let i : A.baseChange Ω ⟶ (A.prod B).baseChange Ω :=
    Hom.baseChange (AbelianVariety.prod.lift (𝟙 A) 1) Ω
  have hsec : Hom.toSchemeHom i ≫
      Hom.toSchemeHom (Hom.baseChange (AbelianVariety.prod.fst A B) Ω) =
      𝟙 (A.baseChange Ω).toScheme := by
    rw [← Hom.toSchemeHom_comp, ← Hom.baseChange_comp, AbelianVariety.prod.lift_fst,
      Hom.baseChange_id, Hom.toSchemeHom_id]
  have hci : IsClosedImmersion (Hom.toSchemeHom i) :=
    (Hom.toSchemeHom i).isClosedImmersion_of_comp_eq_id hsec
  rcases ((isSimple_iff _).mp (h Ω)).2 (A.baseChange Ω) i hci with h0 | hiso
  · rw [dim_baseChange] at h0; exact hA h0
  · have hdim : (A.baseChange Ω).dim = ((A.prod B).baseChange Ω).dim := dim_eq_of_iso (asIso i)
    rw [dim_baseChange, dim_baseChange, dim_prod, ← finrank_tangentSpace_eq_dim A,
      ← finrank_tangentSpace_eq_dim B] at hdim
    have hnat : Module.finrank K A.TangentSpace =
        Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace := by exact_mod_cast hdim
    exact hB (by rw [← finrank_tangentSpace_eq_dim B, show Module.finrank K B.TangentSpace = 0
      by omega]; rfl)

end GeometricSimplicity

section BaseChange

variable (L : Type u) [Field L] [Algebra K L]

/-- The canonical projection `(A.baseChange L).toScheme ⟶ A.toScheme`. -/
def baseChangeProj (A : AbelianVariety K) : (A.baseChange L).toScheme ⟶ A.toScheme :=
  (eqToHom (baseChange_toOver A L)).left ≫
    pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Defining formula for `baseChangeProj L A`. -/
theorem baseChangeProj_def (A : AbelianVariety K) :
    baseChangeProj L A = (eqToHom (baseChange_toOver A L)).left ≫
      pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [baseChangeProj]

/-- The canonical base-change homomorphism `A(K) →+ A_L(L)` on rational points along `L / K`. -/
def baseChangeRationalPointsMap (A : AbelianVariety K) :
    (RationalPoints A) →+(RationalPoints  (A.baseChange L)) where
  toFun x := PointGroup.ofPoint ((baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))).symm
    (toUnit ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
      (𝟙_ (Over (Spec (.of L))))) ≫ PointGroup.toPoint x))
  map_zero' := PointGroup.ext <| by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_zero, PointGroup.toPoint_zero,
      MonObj.comp_one, map_one]
  map_add' x y := PointGroup.ext <| by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_add, PointGroup.toPoint_add,
      PointGroup.toPoint_ofPoint, PointGroup.toPoint_ofPoint, MonObj.comp_mul, map_mul]

/-- Defining formula for `baseChangeRationalPointsMap L A x`. -/
theorem baseChangeRationalPointsMap_def (A : AbelianVariety K) (x : (RationalPoints A)) :
    baseChangeRationalPointsMap L A x =
      PointGroup.ofPoint ((baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))).symm
        (toUnit ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
          (𝟙_ (Over (Spec (.of L))))) ≫ PointGroup.toPoint x)) := by
  rw [baseChangeRationalPointsMap]; rfl

/-- Characterization of `baseChangeRationalPointsMap` via `baseChangePointMulEquiv`. -/
@[simp]
theorem baseChangePointMulEquiv_baseChangeRationalPointsMap (A : AbelianVariety K)
    (x : (RationalPoints A)) :
    baseChangePointMulEquiv A L (𝟙_ (Over (Spec (.of L))))
        (PointGroup.toPoint (baseChangeRationalPointsMap L A x)) =
      toUnit ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        (𝟙_ (Over (Spec (.of L))))) ≫ PointGroup.toPoint x := by
  rw [baseChangeRationalPointsMap_def, PointGroup.toPoint_ofPoint, MulEquiv.apply_symm_apply]

/-- Composing `baseChangeRationalPointsMap L A x` with `baseChangeProj L A` recovers
`Spec.map (algebraMap K L) ≫ (PointGroup.toPoint x).left`. -/
@[reassoc]
theorem baseChangeRationalPointsMap_comp_baseChangeProj (A : AbelianVariety K)
    (x : (RationalPoints A)) :
    (PointGroup.toPoint (baseChangeRationalPointsMap L A x)).left ≫ baseChangeProj L A =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ (PointGroup.toPoint x).left := by
  have h := baseChangePointMulEquiv_apply_left A L (𝟙_ (Over (Spec (.of L))))
    (PointGroup.toPoint (baseChangeRationalPointsMap L A x))
  rw [baseChangeRationalPointsMap_def, PointGroup.toPoint_ofPoint, MulEquiv.apply_symm_apply,
    Over.comp_left] at h
  have htu : (toUnit ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
      (𝟙_ (Over (Spec (.of L)))))).left = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    have hw := (toUnit ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
      (𝟙_ (Over (Spec (.of L)))))).w
    change _ ≫ 𝟙 (Spec (.of K)) = 𝟙 (Spec (.of L)) ≫ _ at hw
    rwa [Category.comp_id, Category.id_comp] at hw
  rw [htu] at h
  rw [baseChangeProj, ← Category.assoc, ← Over.comp_left, baseChangeRationalPointsMap_def,
    PointGroup.toPoint_ofPoint]
  exact h.symm

/-- The base-change map `A(K) →+ A_L(L)` is injective for every field extension `L / K`. -/
theorem baseChangeRationalPointsMap_injective (A : AbelianVariety K) :
    Function.Injective (baseChangeRationalPointsMap L A) := fun x y hxy ↦
  PointGroup.ext (Over.OverMorphism.ext
    ((cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mp <| by
      rw [← baseChangeRationalPointsMap_comp_baseChangeProj L A x,
        ← baseChangeRationalPointsMap_comp_baseChangeProj L A y, hxy]))

/-- Base change of a closed subscheme `X : A.toScheme.IdealSheafData` along `L / K`. -/
def baseChangeSubscheme (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    (A.baseChange L).toScheme.IdealSheafData := X.comap (baseChangeProj L A)

/-- Defining formula for `baseChangeSubscheme L A X`. -/
theorem baseChangeSubscheme_def (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    baseChangeSubscheme L A X = X.comap (baseChangeProj L A) := by rw [baseChangeSubscheme]

/-- Base change of `⊥` is `⊥`. -/
@[simp]
theorem baseChangeSubscheme_bot (A : AbelianVariety K) : baseChangeSubscheme L A ⊥ = ⊥ := by
  rw [baseChangeSubscheme_def]; exact Scheme.IdealSheafData.comap_bot _

/-- Base change of `⊤` is `⊤`. -/
@[simp]
theorem baseChangeSubscheme_top (A : AbelianVariety K) : baseChangeSubscheme L A ⊤ = ⊤ := by
  rw [baseChangeSubscheme_def]; exact Scheme.IdealSheafData.comap_top _

/-- Base change preserves properness: if `X ≠ ⊥`, then `baseChangeSubscheme L A X ≠ ⊥`. -/
theorem baseChangeSubscheme_ne_bot_of_ne_bot {A : AbelianVariety K}
    {X : A.toScheme.IdealSheafData} (hX : X ≠ ⊥) : baseChangeSubscheme L A X ≠ ⊥ := by
  intro hbot
  have hsupp : X.support.preimage (baseChangeProj L A).continuous = ⊤ := by
    rw [← Scheme.IdealSheafData.support_comap, ← baseChangeSubscheme_def, hbot,
      Scheme.IdealSheafData.support_bot]
  have hSpecRange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap K L))) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ p⟩
  have hFstSurj : Surjective (pullback.fst A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst, hSpecRange,
      Set.preimage_univ]
  have hProjSurj : Surjective (baseChangeProj L A) := by
    rw [baseChangeProj]
    have : IsIso (eqToHom (baseChange_toOver A L)).left :=
      (Over.forget (Spec (.of L))).map_isIso (eqToHom (baseChange_toOver A L))
    infer_instance
  refine hX (Scheme.IdealSheafData.support_eq_top_iff.mp (by
    ext p; refine ⟨fun _ ↦ Set.mem_univ p, fun _ ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (surjective_iff _).mp hProjSurj p
    change q ∈ X.support.preimage (baseChangeProj L A).continuous
    rw [hsupp]; exact Set.mem_univ q))

/-- `baseChangeRationalPointsMap L A x` lies in `baseChangeSubscheme L A X` iff `x` lies in `X`. -/
@[simp, grind =]
theorem mem_rationalPointsIn_baseChangeSubscheme_iff (A : AbelianVariety K)
    (X : A.toScheme.IdealSheafData) (x : (RationalPoints A)) :
    baseChangeRationalPointsMap L A x ∈
        RationalPointsIn (A.baseChange L) (baseChangeSubscheme L A X) ↔
      x ∈ RationalPointsIn A X := by
  rw [mem_rationalPointsIn_iff_pointUnderlying_mem_support,
    mem_rationalPointsIn_iff_pointUnderlying_mem_support, baseChangeSubscheme_def,
    Scheme.IdealSheafData.support_comap]
  change baseChangeProj L A
      (pointUnderlying (A.baseChange L) (baseChangeRationalPointsMap L A x)) ∈ X.support ↔
    pointUnderlying A x ∈ X.support
  suffices baseChangeProj L A
      (pointUnderlying (A.baseChange L) (baseChangeRationalPointsMap L A x)) =
      pointUnderlying A x by rw [this]
  let pL : Spec (.of L) := IsLocalRing.closedPoint L
  let pK : Spec (.of K) := IsLocalRing.closedPoint K
  change baseChangeProj L A
      ((PointGroup.toPoint (baseChangeRationalPointsMap L A x)).left pL) =
    (PointGroup.toPoint x).left pK
  rw [← Scheme.Hom.comp_apply, baseChangeRationalPointsMap_comp_baseChangeProj,
    Scheme.Hom.comp_apply, Subsingleton.elim
      (Spec.map (CommRingCat.ofHom (algebraMap K L)) pL) pK]

end BaseChange

/-! ### Part 4 — Under standard Lean axioms, domain-authentic witnesses -/

section Witnesses

private def ratWitnessCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

private lemma isElliptic_ratWitnessCurve : ratWitnessCurve.IsElliptic :=
  ⟨Ne.isUnit <| by
    norm_num [ratWitnessCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

/-- Under standard Lean axioms, witness over `ℚ`: `E : y² = x³ - x` is `1`-dimensional and
geometrically simple,
`zeroSubscheme E` is coset-free, and `⊥` is not coset-free. -/
theorem exists_rat_elliptic_geometricallySimple_and_cosetFree :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧ IsGeometricallySimple E ∧
      IsCosetFree E (zeroSubscheme E) ∧ ¬ IsCosetFree E ⊥ := by
  have : ratWitnessCurve.IsElliptic := isElliptic_ratWitnessCurve
  let E : AbelianVariety ℚ := ratWitnessCurve.toAbelianVariety
  have hdim : E.dim = 1 := ratWitnessCurve.dim_toAbelianVariety
  exact ⟨E, hdim, isGeometricallySimple_toAbelianVariety ratWitnessCurve,
    isCosetFree_zeroSubscheme E,
    not_isCosetFree_bot_of_dim_ne_zero (by rw [hdim]; exact one_ne_zero)⟩

/-- Under standard Lean axioms, witness on `E.prod E` over `ℚ` for `E : y² = x³ - x`: `{0} × E =
ker (prod.lift 1
(𝟙 E))` is a proper (`≠ ⊥`) positive-dimensional abelian subvariety, is not coset-free, and
`E.prod E` is not geometrically simple. -/
theorem exists_rat_product_positiveDimAbelianSubvariety :
    ∃ (E : AbelianVariety ℚ) (B : (E.prod E).toScheme.IdealSheafData),
      E.dim = 1 ∧ B = (Hom.toSchemeHom (AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E))).ker ∧
      IsPositiveDimAbelianSubvariety (E.prod E) B ∧ B ≠ ⊥ ∧
      ¬ IsCosetFree (E.prod E) B ∧ ¬ IsGeometricallySimple (E.prod E) := by
  have : ratWitnessCurve.IsElliptic := isElliptic_ratWitnessCurve
  let E : AbelianVariety ℚ := ratWitnessCurve.toAbelianVariety
  have hdim : E.dim = 1 := ratWitnessCurve.dim_toAbelianVariety
  have hdim_ne : E.dim ≠ 0 := by rw [hdim]; exact one_ne_zero
  let j : E ⟶ E.prod E := AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E)
  have hci : IsClosedImmersion (Hom.toSchemeHom j) :=
    (Hom.toSchemeHom j).isClosedImmersion_of_comp_eq_id
      (f := Hom.toSchemeHom (AbelianVariety.prod.snd E E)) <| by
      rw [← Hom.toSchemeHom_comp, AbelianVariety.prod.lift_snd, Hom.toSchemeHom_id]
  let B : (E.prod E).toScheme.IdealSheafData := (Hom.toSchemeHom j).ker
  have hpos : IsPositiveDimAbelianSubvariety (E.prod E) B := ⟨E, j, hdim_ne, hci, rfl⟩
  have hne : B ≠ ⊥ := fun hbot ↦ by
    have : IsIso (Hom.toSchemeHom j) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hbot
    have heq : E.dim = (E.prod E).dim :=
      (asIso (Hom.toSchemeHom j)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    rw [dim_prod, hdim] at heq; exact absurd heq (by decide)
  exact ⟨E, B, hdim, rfl, hpos, hne, fun hcf ↦ hcf 0 B hpos (by rw [translateSubscheme_zero]),
    not_isGeometricallySimple_prod_of_dim_ne_zero hdim_ne hdim_ne⟩

end Witnesses

end

end PaperLib.AlgebraicGeometry.AbelianVariety
