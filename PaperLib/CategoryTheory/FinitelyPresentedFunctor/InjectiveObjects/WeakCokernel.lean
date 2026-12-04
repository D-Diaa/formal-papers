module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Triangulated.WeakKernels

/-!
# Weak Colimits, Weak Cokernels, and Weak-Kernel Injective Objects

This module develops weak colimits and weak cokernels (`CategoryTheory.Limits.IsWeakColimit`,
`CategoryTheory.Limits.HasWeakColimit`, `CategoryTheory.Limits.HasWeakCokernel`,
`CategoryTheory.Limits.HasWeakCokernels`), opposite duality between weak kernels and weak
cokernels, weak-kernel injective objects (`CategoryTheory.IsWeakKernelInjective`), their
equivalence with categorical injectivity in abelian categories, and pretriangulated realizations
via distinguished triangles.

## Main declarations

- `CategoryTheory.Limits.IsWeakColimit`, `CategoryTheory.Limits.HasWeakColimit`,
  `CategoryTheory.Limits.HasWeakCokernel`, `CategoryTheory.Limits.HasWeakCokernels`,
  `CategoryTheory.Limits.weakCokernel`: weak colimit and weak cokernel primitives and descent API.
- `CategoryTheory.Limits.hasWeakCokernels_iff_hasWeakKernels_op`,
  `CategoryTheory.Limits.hasWeakKernels_iff_hasWeakCokernels_op`: opposite duality exchanging weak
  cokernels and weak kernels.
- `CategoryTheory.IsWeakKernelInjective`, `CategoryTheory.isWeakKernelInjective_iff`,
  `CategoryTheory.isWeakKernelInjective_iff_weakKernel`,
  `CategoryTheory.isWeakKernelInjective_iff_injective`: weak-kernel injective objects, their
  closure under isomorphisms, retracts, and binary biproducts, and their coincidence with
  categorical injectivity in abelian categories.
- `CategoryTheory.Pretriangulated.isWeakColimitCokernelCoforkOfDistTriangle`,
  `CategoryTheory.Pretriangulated.instHasWeakCokernels`,
  `CategoryTheory.Pretriangulated.exists_isWeakLimit_kernelFork`,
  `CategoryTheory.Pretriangulated.instIsWeakKernelInjective`: weak cokernels and universal
  weak-kernel injectivity in pretriangulated categories.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

universe v u

/-! ### Weak colimits and weak cokernels -/

namespace CategoryTheory.Limits

section WeakColimit

variable {J : Type*} [Category* J] {C : Type*} [Category* C] {F : J ⥤ C}

/-- Every category possessing a zero object is nonempty. -/
scoped instance (priority := 100) instNonemptyOfHasZeroObject [HasZeroObject C] : Nonempty C :=
  ⟨HasZeroObject.zero.choose⟩

/-- A cocone `t` on a functor `F : J ⥤ C` is a *weak colimit cocone* if every cocone `s` on `F`
admits a (not necessarily unique) morphism `t.pt ⟶ s.pt` compatible with the cocone legs. -/
structure IsWeakColimit (t : Cocone F) where
  /-- Chosen factorization from `t.pt` to any cocone point `s.pt`. -/
  desc : ∀ s : Cocone F, t.pt ⟶ s.pt
  /-- The chosen morphism commutes with every leg of the cocones. -/
  fac : ∀ (s : Cocone F) (j : J), t.ι.app j ≫ desc s = s.ι.app j := by cat_disch

attribute [reassoc (attr := simp), grind =] IsWeakColimit.fac

/-- Every colimit cocone is a weak colimit cocone by forgetting uniqueness. -/
def IsColimit.isWeakColimit {t : Cocone F} (l : IsColimit t) : IsWeakColimit t where
  desc := l.desc
  fac := l.fac

/-- If `F` has a colimit `t`, then `t.pt` is a retract of any weak colimit `t'.pt` of `F`. -/
def IsWeakColimit.retractOfIsColimit {t t' : Cocone F} (l : IsColimit t) (l' : IsWeakColimit t') :
    Retract t.pt t'.pt where
  i := l.desc t'
  r := l'.desc t
  retract := l.hom_ext fun j ↦ by rw [reassoc_of% l.fac t' j, l'.fac t j, comp_id]

/-- `WeakColimitCocone F` bundles a cocone on `F` together with evidence that it is weakly
colimiting. -/
structure WeakColimitCocone (F : J ⥤ C) where
  /-- The underlying cocone on `F`. -/
  cocone : Cocone F
  /-- Proof that `cocone` is a weak colimit cocone. -/
  isWeakColimit : IsWeakColimit cocone

/-- Any colimit cocone defines a weak colimit cocone with the same underlying cocone and descents.
-/
def WeakColimitCocone.ofColimitCocone {F : J ⥤ C} (c : ColimitCocone F) :
    WeakColimitCocone F where
  cocone := c.cocone
  isWeakColimit := c.isColimit.isWeakColimit

/-- `HasWeakColimit F` expresses the existence of at least one weak colimit cocone for `F`. -/
class HasWeakColimit (F : J ⥤ C) : Prop where mk' ::
  /-- Existence of some weak colimit cocone for `F`. -/
  exists_weakColimitCocone : Nonempty (WeakColimitCocone F)

/-- Defining equivalence for `HasWeakColimit`. -/
theorem hasWeakColimit_def (F : J ⥤ C) :
    HasWeakColimit F ↔ Nonempty (WeakColimitCocone F) :=
  ⟨fun h ↦ h.exists_weakColimitCocone, fun h ↦ ⟨h⟩⟩

/-- Construct `HasWeakColimit F` from an explicit `WeakColimitCocone F`. -/
theorem HasWeakColimit.mk {F : J ⥤ C} (d : WeakColimitCocone F) : HasWeakColimit F :=
  ⟨Nonempty.intro d⟩

/-- Every functor with a colimit has a weak colimit. -/
instance instHasWeakColimitOfHasColimit (F : J ⥤ C) [HasColimit F] : HasWeakColimit F :=
  HasWeakColimit.mk (WeakColimitCocone.ofColimitCocone (getColimitCocone F))

/-- Extract a chosen `WeakColimitCocone F` from `[HasWeakColimit F]` via choice. -/
@[no_expose]
def getWeakColimitCocone (F : J ⥤ C) [HasWeakColimit F] : WeakColimitCocone F :=
  Classical.choice HasWeakColimit.exists_weakColimitCocone

/-- Arbitrary choice of weak colimit cocone for `F`. -/
def weakColimit.cocone (F : J ⥤ C) [HasWeakColimit F] : Cocone F :=
  (getWeakColimitCocone F).cocone

/-- Defining equation for `weakColimit.cocone`. -/
theorem weakColimit.cocone_def (F : J ⥤ C) [HasWeakColimit F] :
    weakColimit.cocone F = (getWeakColimitCocone F).cocone :=
  rfl

/-- Arbitrary choice of weak colimit object of `F`. -/
def weakColimit (F : J ⥤ C) [HasWeakColimit F] : C :=
  (weakColimit.cocone F).pt

/-- Defining equation for `weakColimit`. -/
theorem weakColimit_def (F : J ⥤ C) [HasWeakColimit F] :
    weakColimit F = (weakColimit.cocone F).pt :=
  rfl

/-- Canonical coprojection from `F.obj j` into `weakColimit F`. -/
def weakColimit.ι (F : J ⥤ C) [HasWeakColimit F] (j : J) : F.obj j ⟶ weakColimit F :=
  (weakColimit.cocone F).ι.app j

/-- Defining equation for `weakColimit.ι`. -/
theorem weakColimit.ι_def (F : J ⥤ C) [HasWeakColimit F] (j : J) :
    weakColimit.ι F j = (weakColimit.cocone F).ι.app j :=
  rfl

/-- The point of the chosen weak colimit cocone `weakColimit.cocone F` is `weakColimit F`. -/
@[simp, grind =]
theorem weakColimit.cocone_pt {F : J ⥤ C} [HasWeakColimit F] :
    (weakColimit.cocone F).pt = weakColimit F :=
  rfl

/-- The legs of the chosen weak colimit cocone `weakColimit.cocone F` are `weakColimit.ι F`. -/
@[simp, grind =]
theorem weakColimit.cocone_ι {F : J ⥤ C} [HasWeakColimit F] :
    (weakColimit.cocone F).ι.app = weakColimit.ι F :=
  rfl

/-- Compatibility of the weak colimit coprojections `weakColimit.ι F` with morphisms in `J`. -/
@[reassoc (attr := simp), grind =]
theorem weakColimit.w (F : J ⥤ C) [HasWeakColimit F] {j j' : J} (f : j ⟶ j') :
    F.map f ≫ weakColimit.ι F j' = weakColimit.ι F j :=
  (weakColimit.cocone F).w f

/-- Evidence that `weakColimit.cocone F` is a weak colimit cocone. -/
def weakColimit.isWeakColimit (F : J ⥤ C) [HasWeakColimit F] :
    IsWeakColimit (weakColimit.cocone F) :=
  (getWeakColimitCocone F).isWeakColimit

/-- Defining equation for `weakColimit.isWeakColimit`. -/
theorem weakColimit.isWeakColimit_def (F : J ⥤ C) [HasWeakColimit F] :
    weakColimit.isWeakColimit F = (getWeakColimitCocone F).isWeakColimit :=
  rfl

/-- Chosen descent morphism from `weakColimit F` to the point of any cocone `c` on `F`. -/
def weakColimit.desc (F : J ⥤ C) [HasWeakColimit F] (c : Cocone F) :
    weakColimit F ⟶ c.pt :=
  (weakColimit.isWeakColimit F).desc c

/-- Defining equation for `weakColimit.desc`. -/
theorem weakColimit.desc_def (F : J ⥤ C) [HasWeakColimit F] (c : Cocone F) :
    weakColimit.desc F c = (weakColimit.isWeakColimit F).desc c :=
  rfl

/-- The descent map of `weakColimit.isWeakColimit F` on a cocone `c` is `weakColimit.desc F c`. -/
@[simp, grind =]
theorem weakColimit.isWeakColimit_desc {F : J ⥤ C} [HasWeakColimit F] (c : Cocone F) :
    (weakColimit.isWeakColimit F).desc c = weakColimit.desc F c :=
  rfl

/-- Precomposing the weak colimit descent `weakColimit.desc F c` with `weakColimit.ι F j` recovers
the cocone leg `c.ι.app j`. -/
@[reassoc (attr := simp), grind =]
theorem weakColimit.ι_desc {F : J ⥤ C} [HasWeakColimit F] (c : Cocone F) (j : J) :
    weakColimit.ι F j ≫ weakColimit.desc F c = c.ι.app j :=
  IsWeakColimit.fac _ c j

/-- Transport `IsWeakColimit` across an isomorphism of cocones. -/
@[simps]
def IsWeakColimit.ofIsoWeakColimit {r t : Cocone F} (P : IsWeakColimit r) (i : r ≅ t) :
    IsWeakColimit t where
  desc s := i.inv.hom ≫ P.desc s

end WeakColimit

section WeakCokernels

variable {C : Type*} [Category* C]

/-- Construct `IsWeakColimit` on a cofork `t : Cofork f g` from descents on coforks. -/
@[simps]
def Cofork.IsWeakColimit.mk {X Y : C} {f g : X ⟶ Y} (t : Cofork f g)
    (desc : ∀ s : Cofork f g, t.pt ⟶ s.pt)
    (fac : ∀ s : Cofork f g, Cofork.π t ≫ desc s = Cofork.π s) : IsWeakColimit t where
  desc := desc
  fac s j := WalkingParallelPair.casesOn j (by simp [fac]) (fac s)

/-- Dependent subtype constructor for `IsWeakColimit` on a cofork `t : Cofork f g`. -/
def Cofork.IsWeakColimit.mk' {X Y : C} {f g : X ⟶ Y} (t : Cofork f g)
    (create : ∀ s : Cofork f g, { l : t.pt ⟶ s.pt // t.π ≫ l = s.π }) :
    IsWeakColimit t :=
  Cofork.IsWeakColimit.mk t (fun s ↦ (create s).1) (fun s ↦ (create s).2)

variable [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)

/-- A morphism `f : X ⟶ Y` has a *weak cokernel* if `parallelPair f 0` has a weak colimit. -/
abbrev HasWeakCokernel : Prop :=
  HasWeakColimit (parallelPair f 0)

/-- Defining equivalence for `HasWeakCokernel`. -/
theorem hasWeakCokernel_def :
    HasWeakCokernel f ↔ HasWeakColimit (parallelPair f 0) :=
  Iff.rfl

variable (C) in
/-- `HasWeakCokernels C` expresses that every morphism in `C` admits a weak cokernel. -/
class HasWeakCokernels : Prop where
  /-- Every morphism `f : X ⟶ Y` in `C` has a weak cokernel. -/
  hasWeakColimit : ∀ {X Y : C} (f : X ⟶ Y), HasWeakCokernel f := by infer_instance

attribute [instance 100] HasWeakCokernels.hasWeakColimit

variable (C) in
/-- Defining equivalence for `HasWeakCokernels`. -/
theorem hasWeakCokernels_def :
    HasWeakCokernels C ↔ ∀ {X Y : C} (f : X ⟶ Y), HasWeakCokernel f :=
  ⟨fun h ↦ h.hasWeakColimit, fun h ↦ ⟨h⟩⟩

/-- Every category with cokernels (in particular, every abelian category) has weak cokernels. -/
instance (priority := 100) hasWeakCokernels_of_hasCokernels [HasCokernels C] :
    HasWeakCokernels C where

section ChosenWeakCokernel

variable [HasWeakCokernel f]

/-- Chosen weak cokernel object of a morphism `f : X ⟶ Y`. -/
def weakCokernel : C :=
  weakColimit (parallelPair f 0)

/-- Defining equation for `weakCokernel`. -/
theorem weakCokernel_def :
    weakCokernel f = weakColimit (parallelPair f 0) :=
  rfl

/-- Canonical projection `Y ⟶ weakCokernel f` into the chosen weak cokernel. -/
def weakCokernel.π : Y ⟶ weakCokernel f :=
  weakColimit.ι (parallelPair f 0) WalkingParallelPair.one

/-- Defining equation for `weakCokernel.π`. -/
theorem weakCokernel.π_def :
    weakCokernel.π f = weakColimit.ι (parallelPair f 0) WalkingParallelPair.one :=
  rfl

/-- The composition `f ≫ weakCokernel.π f` vanishes. -/
@[reassoc (attr := simp), grind =]
theorem weakCokernel.condition : f ≫ weakCokernel.π f = 0 :=
  CokernelCofork.condition (weakColimit.cocone (parallelPair f 0))

/-- The cokernel cofork `CokernelCofork.ofπ (weakCokernel.π f) (weakCokernel.condition f)` is a
weak colimit cocone. -/
def weakCokernelIsWeakCokernel :
    IsWeakColimit (CokernelCofork.ofπ (weakCokernel.π f) (weakCokernel.condition f)) :=
  IsWeakColimit.ofIsoWeakColimit (weakColimit.isWeakColimit (parallelPair f 0))
    (Cofork.ext (Iso.refl _) (comp_id (weakCokernel.π f)))

/-- Any morphism `k : Y ⟶ W` satisfying `f ≫ k = 0` factors (not necessarily uniquely) through
`weakCokernel.π f` via `weakCokernel.desc f k h`. -/
def weakCokernel.desc {W : C} (k : Y ⟶ W) (h : f ≫ k = 0) : weakCokernel f ⟶ W :=
  (weakCokernelIsWeakCokernel f).desc (CokernelCofork.ofπ k h)

/-- Defining equation for `weakCokernel.desc`. -/
theorem weakCokernel.desc_def {W : C} (k : Y ⟶ W) (h : f ≫ k = 0) :
    weakCokernel.desc f k h = (weakCokernelIsWeakCokernel f).desc (CokernelCofork.ofπ k h) :=
  rfl

/-- `weakCokernel.desc` factors `k` across `weakCokernel.π f`. -/
@[reassoc (attr := simp), grind =]
theorem weakCokernel.π_desc {W : C} (k : Y ⟶ W) (h : f ≫ k = 0) :
    weakCokernel.π f ≫ weakCokernel.desc f k h = k :=
  (weakCokernelIsWeakCokernel f).fac (CokernelCofork.ofπ k h) WalkingParallelPair.one

/-- Dependent subtype packaging `weakCokernel.desc f k h` with its factorization identity. -/
def weakCokernel.desc' {W : C} (k : Y ⟶ W) (h : f ≫ k = 0) :
    { l : weakCokernel f ⟶ W // weakCokernel.π f ≫ l = k } :=
  ⟨weakCokernel.desc f k h, weakCokernel.π_desc f k h⟩

end ChosenWeakCokernel

/-- A morphism `f : X ⟶ Y` has a weak kernel in `C` if and only if `f.op : op Y ⟶ op X` has a
weak cokernel in `Cᵒᵖ`. -/
theorem hasWeakKernel_iff_hasWeakCokernel_op {X Y : C} (f : X ⟶ Y) :
    HasWeakKernel f ↔ HasWeakCokernel f.op := by
  constructor
  · rintro ⟨⟨c, hc⟩⟩
    let c' : KernelFork f := c
    have hw : f.op ≫ c'.ι.op = 0 := by
      rw [← op_comp, KernelFork.condition c', op_zero]
    refine HasWeakColimit.mk ⟨CokernelCofork.ofπ c'.ι.op hw,
      Cofork.IsWeakColimit.mk' _ fun s ↦ ?_⟩
    let s' : KernelFork f := KernelFork.ofι s.π.unop (Quiver.Hom.op_inj (by simp))
    exact ⟨(hc.lift s').op, Quiver.Hom.unop_inj (by
      simpa [s'] using hc.fac s' WalkingParallelPair.zero)⟩
  · rintro ⟨⟨c, hc⟩⟩
    let c' : CokernelCofork f.op := c
    have hw : c'.π.unop ≫ f = 0 := Quiver.Hom.op_inj (by simp)
    refine HasWeakLimit.mk ⟨KernelFork.ofι c'.π.unop hw, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    let s' : CokernelCofork f.op := CokernelCofork.ofπ s.ι.op
      (by rw [← op_comp, KernelFork.condition s, op_zero])
    exact ⟨(hc.desc s').unop, Quiver.Hom.op_inj (by
      simpa [s'] using hc.fac s' WalkingParallelPair.one)⟩

/-- A morphism `f : X ⟶ Y` has a weak cokernel in `C` if and only if `f.op : op Y ⟶ op X` has a
weak kernel in `Cᵒᵖ`. -/
theorem hasWeakCokernel_iff_hasWeakKernel_op {X Y : C} (f : X ⟶ Y) :
    HasWeakCokernel f ↔ HasWeakKernel f.op := by
  constructor
  · rintro ⟨⟨c, hc⟩⟩
    let c' : CokernelCofork f := c
    have hw : c'.π.op ≫ f.op = 0 := by
      rw [← op_comp, CokernelCofork.condition c', op_zero]
    refine HasWeakLimit.mk ⟨KernelFork.ofι c'.π.op hw, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    let s' : CokernelCofork f := CokernelCofork.ofπ s.ι.unop (Quiver.Hom.op_inj (by simp))
    exact ⟨(hc.desc s').op, Quiver.Hom.unop_inj (by
      simpa [s'] using hc.fac s' WalkingParallelPair.one)⟩
  · rintro ⟨⟨c, hc⟩⟩
    let c' : KernelFork f.op := c
    have hw : f ≫ c'.ι.unop = 0 := Quiver.Hom.op_inj (by simp)
    refine HasWeakColimit.mk ⟨CokernelCofork.ofπ c'.ι.unop hw,
      Cofork.IsWeakColimit.mk' _ fun s ↦ ?_⟩
    let s' : KernelFork f.op := KernelFork.ofι s.π.op
      (by rw [← op_comp, CokernelCofork.condition s, op_zero])
    exact ⟨(hc.lift s').unop, Quiver.Hom.op_inj (by
      simpa [s'] using hc.fac s' WalkingParallelPair.zero)⟩

variable (C) in
/-- Passing to the opposite category exchanges weak cokernels and weak kernels: `C` has weak
cokernels if and only if `Cᵒᵖ` has weak kernels. -/
theorem hasWeakCokernels_iff_hasWeakKernels_op :
    HasWeakCokernels C ↔ HasWeakKernels Cᵒᵖ := by
  constructor
  · intro _
    exact ⟨fun {X Y} g ↦ (hasWeakCokernel_iff_hasWeakKernel_op g.unop).mp inferInstance⟩
  · intro _
    exact ⟨fun {X Y} f ↦ (hasWeakCokernel_iff_hasWeakKernel_op f).mpr inferInstance⟩

variable (C) in
/-- Passing to the opposite category exchanges weak kernels and weak cokernels: `C` has weak
kernels if and only if `Cᵒᵖ` has weak cokernels. -/
theorem hasWeakKernels_iff_hasWeakCokernels_op :
    HasWeakKernels C ↔ HasWeakCokernels Cᵒᵖ := by
  constructor
  · intro _
    exact ⟨fun {X Y} g ↦ (hasWeakKernel_iff_hasWeakCokernel_op g.unop).mp inferInstance⟩
  · intro _
    exact ⟨fun {X Y} f ↦ (hasWeakKernel_iff_hasWeakCokernel_op f).mpr inferInstance⟩

/-- The opposite of a category with weak cokernels has weak kernels. -/
instance instHasWeakKernelsOpposite [HasWeakCokernels C] : HasWeakKernels Cᵒᵖ :=
  (hasWeakCokernels_iff_hasWeakKernels_op C).mp inferInstance

/-- The opposite of a category with weak kernels has weak cokernels. -/
instance instHasWeakCokernelsOpposite [HasWeakKernels C] : HasWeakCokernels Cᵒᵖ :=
  (hasWeakKernels_iff_hasWeakCokernels_op C).mp inferInstance

end WeakCokernels

end CategoryTheory.Limits

/-! ### Weak-kernel injective objects -/

namespace CategoryTheory

section IsWeakKernelInjective

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object `I` of a preadditive category `C` is *weak-kernel injective* if for every morphism
`f : X ⟶ Y`, every weak kernel fork `c` of `f`, and every morphism `u : X ⟶ I` annihilated by
`c.ι`, `u` extends across `f` as `f ≫ v = u` for some `v : Y ⟶ I`. -/
class IsWeakKernelInjective (I : C) : Prop where
  /-- Morphisms into `I` annihilated by a weak kernel of `f` extend across `f`. -/
  exists_comp_eq :
    ∀ {X Y : C} (f : X ⟶ Y) (c : KernelFork f), IsWeakLimit c →
      ∀ (u : X ⟶ I), c.ι ≫ u = 0 → ∃ v : Y ⟶ I, f ≫ v = u

/-- Defining equivalence for `IsWeakKernelInjective`. -/
theorem isWeakKernelInjective_def (I : C) :
    IsWeakKernelInjective I ↔
      ∀ {X Y : C} (f : X ⟶ Y) (c : KernelFork f), IsWeakLimit c →
        ∀ (u : X ⟶ I), c.ι ≫ u = 0 → ∃ v : Y ⟶ I, f ≫ v = u :=
  ⟨fun h ↦ h.exists_comp_eq, fun h ↦ ⟨h⟩⟩

/-- Explicit morphism characterization of `IsWeakKernelInjective`: every morphism `u : X ⟶ I`
annihilated by a weak kernel `w : W ⟶ X` of `f : X ⟶ Y` extends across `f`. -/
@[grind =]
theorem isWeakKernelInjective_iff (I : C) :
    IsWeakKernelInjective I ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) ⦃W : C⦄ (w : W ⟶ X) (hw : w ≫ f = 0),
        IsWeakLimit (KernelFork.ofι w hw) →
          ∀ (u : X ⟶ I), w ≫ u = 0 → ∃ v : Y ⟶ I, f ≫ v = u := by
  rw [isWeakKernelInjective_def]
  constructor
  · intro h X Y f W w hw hwl u hu
    exact h f (KernelFork.ofι w hw) hwl u hu
  · intro h X Y f c hwl u hu
    exact h f c.ι c.condition
      (IsWeakLimit.ofIsoWeakLimit hwl (Fork.ext (Iso.refl _) (by simp))) u hu

/-- In a preadditive category with weak kernels, `I` is weak-kernel injective if and only if
every morphism `u : X ⟶ I` annihilated by the chosen weak kernel `weakKernel.ι f` extends across
`f : X ⟶ Y`. -/
theorem isWeakKernelInjective_iff_weakKernel [HasWeakKernels C] (I : C) :
    IsWeakKernelInjective I ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (u : X ⟶ I),
        weakKernel.ι f ≫ u = 0 → ∃ v : Y ⟶ I, f ≫ v = u := by
  rw [isWeakKernelInjective_iff]
  constructor
  · intro h X Y f u hu
    exact h f (weakKernel.ι f) (weakKernel.condition f) (weakKernelIsWeakKernel f) u hu
  · intro h X Y f W w hw hwl u hu
    refine h f u ?_
    have ht : hwl.lift (KernelFork.ofι (weakKernel.ι f) (weakKernel.condition f)) ≫ w =
        weakKernel.ι f :=
      hwl.fac (KernelFork.ofι (weakKernel.ι f) (weakKernel.condition f))
        WalkingParallelPair.zero
    rw [← ht, assoc, hu, comp_zero]

/-- Weak-kernel injectivity is invariant under isomorphism. -/
theorem IsWeakKernelInjective.of_iso {I J : C} (e : I ≅ J) (hI : IsWeakKernelInjective I) :
    IsWeakKernelInjective J := by
  rw [isWeakKernelInjective_def] at hI ⊢
  intro X Y f c hc u hu
  obtain ⟨v, hv⟩ := hI f c hc (u ≫ e.inv) (by rw [← assoc, hu, zero_comp])
  exact ⟨v ≫ e.hom, by rw [← assoc, hv, assoc, e.inv_hom_id, comp_id]⟩

/-- Isomorphic objects satisfy `IsWeakKernelInjective` simultaneously. -/
theorem isWeakKernelInjective_iff_of_iso {I J : C} (e : I ≅ J) :
    IsWeakKernelInjective I ↔ IsWeakKernelInjective J :=
  ⟨IsWeakKernelInjective.of_iso e, IsWeakKernelInjective.of_iso e.symm⟩

/-- Retracts of weak-kernel injective objects are weak-kernel injective. -/
theorem IsWeakKernelInjective.of_retract {I J : C} (r : Retract I J)
    (hJ : IsWeakKernelInjective J) : IsWeakKernelInjective I := by
  rw [isWeakKernelInjective_def] at hJ ⊢
  intro X Y f c hc u hu
  obtain ⟨v, hv⟩ := hJ f c hc (u ≫ r.i) (by rw [← assoc, hu, zero_comp])
  exact ⟨v ≫ r.r, by rw [← assoc, hv, assoc, r.retract, comp_id]⟩

/-- A binary biproduct of weak-kernel injective objects is weak-kernel injective. -/
instance instIsWeakKernelInjectiveBiprod {I₁ I₂ : C} [HasBinaryBiproduct I₁ I₂]
    [h₁ : IsWeakKernelInjective I₁] [h₂ : IsWeakKernelInjective I₂] :
    IsWeakKernelInjective (I₁ ⊞ I₂) where
  exists_comp_eq f c hc u hu := by
    obtain ⟨v₁, hv₁⟩ := h₁.exists_comp_eq f c hc (u ≫ biprod.fst)
      (by rw [← assoc, hu, zero_comp])
    obtain ⟨v₂, hv₂⟩ := h₂.exists_comp_eq f c hc (u ≫ biprod.snd)
      (by rw [← assoc, hu, zero_comp])
    refine ⟨biprod.lift v₁ v₂, ?_⟩
    apply biprod.hom_ext <;> simp [hv₁, hv₂]

open ZeroObject in
/-- The zero object of a preadditive category is weak-kernel injective. -/
instance instIsWeakKernelInjectiveZero [HasZeroObject C] : IsWeakKernelInjective (0 : C) where
  exists_comp_eq _ _ _ u _ := ⟨0, (Limits.isZero_zero C).eq_of_tgt _ u⟩

end IsWeakKernelInjective

section AbelianIsWeakKernelInjective

variable {C : Type u} [Category.{v} C] [Abelian C]

open ZeroObject in
/-- In an abelian category `C`, an object `I` is weak-kernel injective if and only if `I` is
injective in `C`. -/
theorem isWeakKernelInjective_iff_injective (I : C) :
    IsWeakKernelInjective I ↔ Injective I := by
  rw [isWeakKernelInjective_iff]
  constructor
  · intro h
    refine ⟨fun {A B} u m hm ↦ ?_⟩
    have hwl : IsWeakLimit (KernelFork.ofι (0 : (0 : C) ⟶ A)
        (zero_comp : (0 : (0 : C) ⟶ A) ≫ m = 0)) :=
      (KernelFork.IsLimit.ofMonoOfIsZero _ hm (Limits.isZero_zero C)).isWeakLimit
    exact h m (0 : (0 : C) ⟶ A) zero_comp hwl u zero_comp
  · intro hI X Y f W w hwf hwl u hu
    have hk : hwl.lift (KernelFork.ofι (kernel.ι f) (kernel.condition f)) ≫ w = kernel.ι f :=
      hwl.fac (KernelFork.ofι (kernel.ι f) (kernel.condition f)) WalkingParallelPair.zero
    have huk : kernel.ι f ≫ u = 0 := by
      rw [← hk, assoc, hu, comp_zero]
    let ubar : Abelian.coimage f ⟶ I := cokernel.desc (kernel.ι f) u huk
    obtain ⟨v, hv⟩ := hI.factors ubar (Abelian.factorThruCoimage f)
    refine ⟨v, ?_⟩
    have hubar : cokernel.π (kernel.ι f) ≫ ubar = u := cokernel.π_desc _ _ _
    rw [← Abelian.coimage.fac f, assoc, hv]
    exact hubar

end AbelianIsWeakKernelInjective

end CategoryTheory

/-! ### Pretriangulated realization of weak cokernels and weak-kernel injectivity -/

namespace CategoryTheory.Pretriangulated

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- For a distinguished triangle `tr` in a pretriangulated category, `tr.mor₂` defines a cokernel
cofork for `tr.mor₁`. -/
def cokernelCoforkOfDistTriangle (tr : Triangle T) (htr : tr ∈ distTriang T) :
    CokernelCofork tr.mor₁ :=
  CokernelCofork.ofπ tr.mor₂ (comp_distTriang_mor_zero₁₂ tr htr)

/-- Defining equation for the projection of `cokernelCoforkOfDistTriangle`. -/
@[simp, grind =]
theorem cokernelCoforkOfDistTriangle_π (tr : Triangle T) (htr : tr ∈ distTriang T) :
    (cokernelCoforkOfDistTriangle tr htr).π = tr.mor₂ :=
  rfl

/-- In a pretriangulated category, the second morphism `tr.mor₂` of any distinguished triangle
`tr` is a weak cokernel of `tr.mor₁`. -/
def isWeakColimitCokernelCoforkOfDistTriangle (tr : Triangle T) (htr : tr ∈ distTriang T) :
    IsWeakColimit (cokernelCoforkOfDistTriangle tr htr) :=
  Cofork.IsWeakColimit.mk' _
    fun s ↦ ⟨_, (tr.yoneda_exact₂ htr s.π (CokernelCofork.condition s)).choose_spec.symm⟩

/-- Every pretriangulated category has weak cokernels. -/
instance instHasWeakCokernels : HasWeakCokernels T where
  hasWeakColimit f := ⟨by
    obtain ⟨Z, g, h, htr⟩ := distinguished_cocone_triangle f
    exact ⟨_, isWeakColimitCokernelCoforkOfDistTriangle _ htr⟩⟩

/-- Every morphism `f : X ⟶ Y` in a pretriangulated category `T` is a weak kernel of its cone
morphism `g : Y ⟶ Z` in a distinguished triangle. -/
theorem exists_isWeakLimit_kernelFork {X Y : T} (f : X ⟶ Y) :
    ∃ (Z : T) (g : Y ⟶ Z) (hg : f ≫ g = 0),
      Nonempty (IsWeakLimit (KernelFork.ofι f hg)) := by
  obtain ⟨Z, g, h, htr⟩ := distinguished_cocone_triangle f
  exact ⟨Z, g, comp_distTriang_mor_zero₁₂ _ htr,
    ⟨isWeakLimitKernelForkOfDistTriangle _ htr⟩⟩

/-- Every object of a pretriangulated category is weak-kernel injective. -/
instance instIsWeakKernelInjective (I : T) : IsWeakKernelInjective I where
  exists_comp_eq f c hc u hu := by
    obtain ⟨W, k, h, htr⟩ := distinguished_cocone_triangle₁ f
    have hfk : k ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ htr
    have ht : hc.lift (KernelFork.ofι k hfk) ≫ c.ι = k :=
      hc.fac (KernelFork.ofι k hfk) WalkingParallelPair.zero
    have huk : k ≫ u = 0 := by
      rw [← ht, assoc, hu, comp_zero]
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ htr u huk
    exact ⟨v, hv.symm⟩

end CategoryTheory.Pretriangulated
