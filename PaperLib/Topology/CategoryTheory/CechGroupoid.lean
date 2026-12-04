module

public import PaperLib.Topology.CategoryTheory.InducedCategory
public import Mathlib.Topology.Sets.OpenCover
public import TauCeti.Data.Set.Prod

/-!
# Kernel-Pair Groupoids and Čech Open-Cover Groupoids

Pulling back the unit groupoid `Discrete B` along a map `p : Y → B` produces the kernel-pair
groupoid `CategoryTheory.KernelPairGroupoid p`, and specializing `p` to the disjoint-union
projection `(Σ i, U i) → B` of an open family `U : ι → Opens B` yields the Čech cover groupoid
`CategoryTheory.CechCoverGroupoid U`. Building directly on
`PaperLib.Topology.CategoryTheory.InducedCategory`, this module establishes:

1. **Kernel-pair groupoids**: algebraic thinness and trivial isotropy (`instUniqueAut`, `homOfEq`,
   `isoOfEq`), arrow fiber-product homeomorphism `KernelPairGroupoid.arrowHomeomorph :
   Quiver.Total (KernelPairGroupoid p) ≃ₜ p.Pullback p`, topological groupoid, topological category,
   Hausdorff proper category, and local-homeomorphism étale category inheritance, plus the
   coarse-space homeomorphism `KernelPairGroupoid.isomorphismClassesHomeomorph` for quotient maps.
2. **Čech cover groupoids**: automatic `TauCeti.IsTopologicalGroupoid`, `IsEtaleCategory`, and
   (for Hausdorff `B`) `IsProperCategory` instances, pairwise-intersection arrow homeomorphism
   `CechCoverGroupoid.arrowHomeomorph : Quiver.Total (CechCoverGroupoid U) ≃ₜ
   Σ p : ι × ι, ↥(U p.1 ⊓ U p.2)`, open-quotient cover projection, coarse-space homeomorphism
   `CechCoverGroupoid.isomorphismClassesHomeomorph`, and a concrete two-ray open cover of `ℝ`.

## Main declarations

* `CategoryTheory.KernelPairGroupoid`, `CategoryTheory.kernelPairGroupoid_def`,
  `CategoryTheory.KernelPairGroupoid.arrowHomeomorph`,
  `CategoryTheory.KernelPairGroupoid.isTopologicalGroupoid`,
  `CategoryTheory.KernelPairGroupoid.isTopologicalCategory`,
  `CategoryTheory.KernelPairGroupoid.isProperCategory`,
  `CategoryTheory.KernelPairGroupoid.isEtaleCategory`,
  `CategoryTheory.KernelPairGroupoid.isomorphismClassesHomeomorph`.
* `CategoryTheory.CechCoverGroupoid`, `CategoryTheory.cechCoverGroupoid_def`,
  `CategoryTheory.CechCoverGroupoid.instIsTopologicalGroupoid`,
  `CategoryTheory.CechCoverGroupoid.instIsEtaleCategory`,
  `CategoryTheory.CechCoverGroupoid.instIsProperCategory`,
  `CategoryTheory.CechCoverGroupoid.arrowHomeomorph`,
  `CategoryTheory.CechCoverGroupoid.isomorphismClassesHomeomorph`.
-/

public section

open CategoryTheory Function Topology

namespace CategoryTheory

/-- The kernel-pair groupoid `Y ×_B Y ⇉ Y` of a map `p : Y → B`, realized canonically as the
induced groupoid `InducedCategory (Discrete B) (Discrete.mk ∘ p)` of the unit groupoid on `B`. -/
@[expose, implicit_reducible]
def KernelPairGroupoid {Y B : Type*} (p : Y → B) : Type _ :=
  InducedCategory (Discrete B) (Discrete.mk ∘ p)

/-- Explicit definition of `CategoryTheory.KernelPairGroupoid`. -/
theorem kernelPairGroupoid_def {Y B : Type*} (p : Y → B) :
    KernelPairGroupoid p = InducedCategory (Discrete B) (Discrete.mk ∘ p) := by rfl

namespace KernelPairGroupoid

section Algebraic

variable {Y B : Type*}

/-- Category structure on `KernelPairGroupoid p` inherited from `InducedCategory`. -/
instance instCategory (p : Y → B) : Category (KernelPairGroupoid p) :=
  inferInstanceAs (Category (InducedCategory (Discrete B) (Discrete.mk ∘ p)))

/-- `IsGroupoid` instance on `KernelPairGroupoid p`. -/
instance instIsGroupoid (p : Y → B) : IsGroupoid (KernelPairGroupoid p) :=
  InducedCategory.isGroupoid (Discrete B) (Discrete.mk ∘ p)

/-- At most one morphism exists between any two objects of `KernelPairGroupoid p`. -/
instance instSubsingletonHom (p : Y → B) (x y : KernelPairGroupoid p) : Subsingleton (x ⟶ y) :=
  InducedCategory.homEquiv.subsingleton

/-- Every object of `KernelPairGroupoid p` has trivial automorphism group `Aut y`. -/
instance instUniqueAut (p : Y → B) (y : KernelPairGroupoid p) : Unique (Aut y) where
  default := 1
  uniq _ := Aut.ext (Iso.ext (Subsingleton.elim _ _))

/-- Every isotropy group `Aut y` in `KernelPairGroupoid p` is a subsingleton. -/
theorem subsingleton_aut (p : Y → B) (y : KernelPairGroupoid p) : Subsingleton (Aut y) :=
  inferInstance

/-- Construct the unique morphism `x ⟶ y` in `KernelPairGroupoid p` from `p x = p y`. -/
@[expose]
def homOfEq {p : Y → B} {x y : KernelPairGroupoid p} (h : p x = p y) : x ⟶ y :=
  InducedCategory.homMk (F := Discrete.mk ∘ p) (X := x) (Y := y) (Discrete.eqToHom h)

/-- Explicit definition of `CategoryTheory.KernelPairGroupoid.homOfEq`. -/
theorem homOfEq_def {p : Y → B} {x y : KernelPairGroupoid p} (h : p x = p y) :
    homOfEq h =
      InducedCategory.homMk (F := Discrete.mk ∘ p) (X := x) (Y := y) (Discrete.eqToHom h) := by rfl

/-- Extract the fiber equality `p x = p y` from a morphism `x ⟶ y` in `KernelPairGroupoid p`. -/
theorem eq_of_hom {p : Y → B} {x y : KernelPairGroupoid p} (φ : x ⟶ y) : p x = p y :=
  Discrete.eq_of_hom φ.hom

/-- Construct the unique isomorphism `x ≅ y` in `KernelPairGroupoid p` from `p x = p y`. -/
@[expose]
def isoOfEq {p : Y → B} {x y : KernelPairGroupoid p} (h : p x = p y) : x ≅ y :=
  InducedCategory.isoMk (F := Discrete.mk ∘ p) (X := x) (Y := y) (Discrete.eqToIso h)

/-- Explicit definition of `CategoryTheory.KernelPairGroupoid.isoOfEq`. -/
theorem isoOfEq_def {p : Y → B} {x y : KernelPairGroupoid p} (h : p x = p y) :
    isoOfEq h =
      InducedCategory.isoMk (F := Discrete.mk ∘ p) (X := x) (Y := y) (Discrete.eqToIso h) := by rfl

@[simp, grind =]
theorem nonempty_hom_iff {p : Y → B} {x y : KernelPairGroupoid p} :
    Nonempty (x ⟶ y) ↔ p x = p y :=
  ⟨fun ⟨φ⟩ ↦ eq_of_hom φ, fun h ↦ ⟨homOfEq h⟩⟩

@[simp, grind =]
theorem isIsomorphic_iff {p : Y → B} {x y : KernelPairGroupoid p} :
    IsIsomorphic x y ↔ p x = p y :=
  ⟨fun ⟨e⟩ ↦ eq_of_hom e.hom, fun h ↦ ⟨isoOfEq h⟩⟩

/-- Canonical equivalence `Quiver.Total (KernelPairGroupoid p) ≃ p.Pullback p` identifying total
arrows with pairs `(y₁, y₂)` in the same fiber of `p`. -/
@[expose]
def arrowEquiv (p : Y → B) : Quiver.Total (KernelPairGroupoid p) ≃ p.Pullback p where
  toFun a := ⟨((a.left : Y), (a.right : Y)), eq_of_hom a.hom⟩
  invFun q := ⟨q.1.1, q.1.2, homOfEq q.2⟩
  left_inv := by rintro ⟨x, y, _⟩; exact congrArg (Quiver.Total.mk x y) (Subsingleton.elim _ _)
  right_inv _ := Function.Pullback.ext rfl rfl

@[simp, grind =]
theorem arrowEquiv_apply (p : Y → B) (a : Quiver.Total (KernelPairGroupoid p)) :
    arrowEquiv p a = ⟨((a.left : Y), (a.right : Y)), eq_of_hom a.hom⟩ := by rfl

@[simp, grind =]
theorem arrowEquiv_symm_apply (p : Y → B) (q : p.Pullback p) :
    (arrowEquiv p).symm q = ⟨q.1.1, q.1.2, homOfEq q.2⟩ := by rfl

end Algebraic

section Topological

variable {Y B : Type*} [TopologicalSpace Y]

/-- Objects of `KernelPairGroupoid p` carry the topology of `Y`. -/
instance instTopologicalSpace (p : Y → B) : TopologicalSpace (KernelPairGroupoid p) :=
  InducedCategory.instTopologicalSpace (Discrete.mk ∘ p)

/-- Canonical identity homeomorphism `KernelPairGroupoid p ≃ₜ Y` on objects. -/
def objectHomeomorph (p : Y → B) : KernelPairGroupoid p ≃ₜ Y :=
  InducedCategory.objectHomeomorph (Discrete.mk ∘ p)

/-- Explicit definition of `CategoryTheory.KernelPairGroupoid.objectHomeomorph`. -/
theorem objectHomeomorph_def (p : Y → B) :
    objectHomeomorph p = InducedCategory.objectHomeomorph (Discrete.mk ∘ p) := by rfl

@[simp, grind =]
theorem objectHomeomorph_apply (p : Y → B) (y : KernelPairGroupoid p) :
    objectHomeomorph p y = (y : Y) :=
  InducedCategory.objectHomeomorph_apply (Discrete.mk ∘ p) y

@[simp, grind =]
theorem objectHomeomorph_symm_apply (p : Y → B) (y : Y) :
    (objectHomeomorph p).symm y = (y : KernelPairGroupoid p) :=
  InducedCategory.objectHomeomorph_symm_apply (Discrete.mk ∘ p) y

/-- Objects of `KernelPairGroupoid p` are Hausdorff whenever `Y` is Hausdorff. -/
instance instT2Space [T2Space Y] (p : Y → B) : T2Space (KernelPairGroupoid p) :=
  InducedCategory.instT2Space (Discrete.mk ∘ p)

/-- Objects of `KernelPairGroupoid p` are second countable whenever `Y` is second countable. -/
instance instSecondCountableTopology [SecondCountableTopology Y] (p : Y → B) :
    SecondCountableTopology (KernelPairGroupoid p) :=
  InducedCategory.instSecondCountableTopology (Discrete.mk ∘ p)

variable [TopologicalSpace B]

/-- Total arrows of `KernelPairGroupoid p` carry the induced pullback arrow topology from
`TauCeti.UnitGroupoid` on `Discrete B`. -/
instance instTopologicalSpaceTotal (p : Y → B) :
    TopologicalSpace (Quiver.Total (KernelPairGroupoid p)) :=
  InducedCategory.instTopologicalSpaceTotal (Discrete.mk ∘ p)

/-- Total arrows of `KernelPairGroupoid p` are Hausdorff whenever `Y` and `B` are Hausdorff. -/
instance instT2SpaceTotal [T2Space Y] [T2Space B] (p : Y → B) :
    T2Space (Quiver.Total (KernelPairGroupoid p)) :=
  have : T2Space (Quiver.Total (Discrete B)) :=
    (TauCeti.UnitGroupoid.arrowHomeomorph B).symm.t2Space
  InducedCategory.instT2SpaceTotal (Discrete.mk ∘ p)

/-- Total arrows of `KernelPairGroupoid p` are second countable whenever `Y` and `B` are second
countable. -/
instance instSecondCountableTopologyTotal [SecondCountableTopology Y] [SecondCountableTopology B]
    (p : Y → B) : SecondCountableTopology (Quiver.Total (KernelPairGroupoid p)) :=
  have : SecondCountableTopology (Quiver.Total (Discrete B)) :=
    (TauCeti.UnitGroupoid.arrowHomeomorph B).isInducing.secondCountableTopology
  InducedCategory.instSecondCountableTopologyTotal (Discrete.mk ∘ p)

private lemma continuous_discreteMk_comp {p : Y → B} (hp : Continuous p) :
    Continuous (Discrete.mk ∘ p) :=
  ((TauCeti.UnitGroupoid.objectHomeomorph B).symm.continuous.comp hp).congr fun y ↦
    TauCeti.UnitGroupoid.objectHomeomorph_symm_apply B (p y)

private lemma isLocalHomeomorph_discreteMk_comp {p : Y → B} (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph (Discrete.mk ∘ p) := by
  have heq : (Discrete.mk ∘ p) = ⇑(TauCeti.UnitGroupoid.objectHomeomorph B).symm ∘ p :=
    funext fun y ↦ (TauCeti.UnitGroupoid.objectHomeomorph_symm_apply B (p y)).symm
  rw [heq]
  exact (TauCeti.UnitGroupoid.objectHomeomorph B).symm.isLocalHomeomorph.comp hp

/-- For a continuous map `p : Y → B`, the total arrow space `Quiver.Total (KernelPairGroupoid p)` is
canonically homeomorphic to the fiber product `p.Pullback p = {q : Y × Y // p q.1 = p q.2}`. -/
def arrowHomeomorph {p : Y → B} (hp : Continuous p) :
    Quiver.Total (KernelPairGroupoid p) ≃ₜ p.Pullback p where
  toEquiv := arrowEquiv p
  continuous_toFun :=
    ((InducedCategory.continuous_source (f := Discrete.mk ∘ p)).prodMk
      (InducedCategory.continuous_target (f := Discrete.mk ∘ p))).subtype_mk _
  continuous_invFun :=
    InducedCategory.continuous_total_iff.mpr
      ⟨_root_.continuous_fst.comp continuous_subtype_val,
        _root_.continuous_snd.comp continuous_subtype_val,
        (TauCeti.UnitGroupoid.arrowHomeomorph B).isInducing.continuous_iff.mpr
          ((hp.comp (_root_.continuous_fst.comp continuous_subtype_val)).congr fun q ↦
            (TauCeti.UnitGroupoid.arrowHomeomorph_apply B
              ⟨Discrete.mk (p q.1.1), Discrete.mk (p q.1.2), Discrete.eqToHom q.2⟩).symm)⟩

/-- Explicit underlying equivalence of `CategoryTheory.KernelPairGroupoid.arrowHomeomorph`. -/
theorem arrowHomeomorph_def {p : Y → B} (hp : Continuous p) :
    (arrowHomeomorph hp).toEquiv = arrowEquiv p := by rfl

@[simp, grind =]
theorem arrowHomeomorph_apply {p : Y → B} (hp : Continuous p)
    (a : Quiver.Total (KernelPairGroupoid p)) :
    arrowHomeomorph hp a = ⟨((a.left : Y), (a.right : Y)), eq_of_hom a.hom⟩ := by rfl

@[simp, grind =]
theorem arrowHomeomorph_symm_apply {p : Y → B} (hp : Continuous p) (q : p.Pullback p) :
    (arrowHomeomorph hp).symm q = ⟨q.1.1, q.1.2, homOfEq q.2⟩ := by rfl

/-- For any continuous map `p : Y → B`, `KernelPairGroupoid p` is a topological groupoid. -/
theorem isTopologicalGroupoid {p : Y → B} (hp : Continuous p) :
    TauCeti.IsTopologicalGroupoid (KernelPairGroupoid p) :=
  InducedCategory.isTopologicalGroupoid_of_continuous (continuous_discreteMk_comp hp)

/-- For any continuous map `p : Y → B`, `KernelPairGroupoid p` is a topological category. -/
theorem isTopologicalCategory {p : Y → B} (hp : Continuous p) :
    IsTopologicalCategory (KernelPairGroupoid p) :=
  have := isTopologicalGroupoid hp
  inferInstance

/-- When `B` is Hausdorff and `p : Y → B` is continuous, the source-target anchor of
`KernelPairGroupoid p` is proper (requiring no separation assumption on `Y`). -/
theorem isProperMap_source_target [T2Space B] {p : Y → B} (hp : Continuous p) :
    IsProperMap (fun a : Quiver.Total (KernelPairGroupoid p) ↦ (a.left, a.right)) :=
  InducedCategory.isProperMap_source_target (continuous_discreteMk_comp hp)
    (TauCeti.UnitGroupoid.isProperMap_source_target B)

/-- When `B` is Hausdorff and `p : Y → B` is continuous, `KernelPairGroupoid p` is a proper
category. -/
theorem isProperCategory [T2Space B] {p : Y → B} (hp : Continuous p) :
    IsProperCategory (KernelPairGroupoid p) :=
  ⟨isProperMap_source_target hp⟩

/-- When `p : Y → B` is a local homeomorphism, the source map of `KernelPairGroupoid p` is a local
homeomorphism. -/
theorem isLocalHomeomorph_source {p : Y → B} (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph
      (Quiver.Total.left : Quiver.Total (KernelPairGroupoid p) → KernelPairGroupoid p) :=
  InducedCategory.isLocalHomeomorph_source (isLocalHomeomorph_discreteMk_comp hp)
    (TauCeti.UnitGroupoid.isLocalHomeomorph_source B)
    TauCeti.IsTopologicalGroupoid.continuous_target

/-- When `p : Y → B` is a local homeomorphism, the target map of `KernelPairGroupoid p` is a local
homeomorphism. -/
theorem isLocalHomeomorph_target {p : Y → B} (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph
      (Quiver.Total.right : Quiver.Total (KernelPairGroupoid p) → KernelPairGroupoid p) :=
  InducedCategory.isLocalHomeomorph_target (isLocalHomeomorph_discreteMk_comp hp)
    TauCeti.IsTopologicalGroupoid.continuous_source
    (TauCeti.UnitGroupoid.isLocalHomeomorph_target B)

/-- When `p : Y → B` is a local homeomorphism, `KernelPairGroupoid p` is an étale category. -/
theorem isEtaleCategory {p : Y → B} (hp : IsLocalHomeomorph p) :
    IsEtaleCategory (KernelPairGroupoid p) :=
  ⟨isLocalHomeomorph_source hp, isLocalHomeomorph_target hp⟩

/-- When `p : Y → B` is a quotient map, the coarse space
`Quotient (isIsomorphicSetoid (KernelPairGroupoid p))` is canonically homeomorphic to `B`. -/
noncomputable def isomorphismClassesHomeomorph {p : Y → B} (hp : IsQuotientMap p) :
    _root_.Quotient (isIsomorphicSetoid (KernelPairGroupoid p)) ≃ₜ B := by
  let φ : _root_.Quotient (isIsomorphicSetoid (KernelPairGroupoid p)) → B :=
    _root_.Quotient.lift p fun _ _ ⟨e⟩ ↦ eq_of_hom e.hom
  have hquot : IsQuotientMap φ :=
    (isQuotientMap_quotient_mk' (X := KernelPairGroupoid p)
      (s := isIsomorphicSetoid (KernelPairGroupoid p))).of_comp_isQuotientMap hp
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using _root_.Quotient.inductionOn with
    | h x =>
      induction q₂ using _root_.Quotient.inductionOn with
      | h y => exact _root_.Quotient.sound ⟨isoOfEq h⟩
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hquot, hinj⟩).homeomorph φ

@[simp, grind =]
theorem isomorphismClassesHomeomorph_apply_mk {p : Y → B} (hp : IsQuotientMap p)
    (y : KernelPairGroupoid p) :
    isomorphismClassesHomeomorph hp (_root_.Quotient.mk _ y) = p y := by rfl

@[simp]
theorem isomorphismClassesHomeomorph_symm_apply {p : Y → B} (hp : IsQuotientMap p)
    (y : KernelPairGroupoid p) :
    (isomorphismClassesHomeomorph hp).symm (p y) = _root_.Quotient.mk _ y := by
  simpa only [isomorphismClassesHomeomorph_apply_mk] using
    (isomorphismClassesHomeomorph hp).symm_apply_apply (_root_.Quotient.mk _ y)

end Topological

end KernelPairGroupoid

/-- The Čech cover groupoid `CechCoverGroupoid U` associated to an indexed family `U : ι → Opens B`
of open subsets of a topological space `B`, defined as the kernel-pair groupoid of the canonical
disjoint-union projection `(Σ i, U i) → B`. -/
@[expose, implicit_reducible]
def CechCoverGroupoid {B : Type*} [TopologicalSpace B] {ι : Type*}
    (U : ι → TopologicalSpace.Opens B) : Type _ :=
  KernelPairGroupoid (fun q : Σ i, U i ↦ (q.2 : B))

/-- Explicit definition of `CategoryTheory.CechCoverGroupoid`. -/
theorem cechCoverGroupoid_def {B : Type*} [TopologicalSpace B] {ι : Type*}
    (U : ι → TopologicalSpace.Opens B) :
    CechCoverGroupoid U = KernelPairGroupoid (fun q : Σ i, U i ↦ (q.2 : B)) := by rfl

namespace CechCoverGroupoid

variable {B : Type*} [TopologicalSpace B] {ι : Type*}

/-- Category structure on `CechCoverGroupoid U`. -/
instance instCategory (U : ι → TopologicalSpace.Opens B) : Category (CechCoverGroupoid U) :=
  KernelPairGroupoid.instCategory (fun q : Σ i, U i ↦ (q.2 : B))

/-- `IsGroupoid` instance on `CechCoverGroupoid U`. -/
instance instIsGroupoid (U : ι → TopologicalSpace.Opens B) : IsGroupoid (CechCoverGroupoid U) :=
  KernelPairGroupoid.instIsGroupoid (fun q : Σ i, U i ↦ (q.2 : B))

/-- At most one morphism exists between any two objects of `CechCoverGroupoid U`. -/
instance instSubsingletonHom (U : ι → TopologicalSpace.Opens B) (x y : CechCoverGroupoid U) :
    Subsingleton (x ⟶ y) :=
  KernelPairGroupoid.instSubsingletonHom (fun q : Σ i, U i ↦ (q.2 : B)) x y

/-- Every object of `CechCoverGroupoid U` has trivial automorphism group `Aut y`. -/
instance instUniqueAut (U : ι → TopologicalSpace.Opens B) (y : CechCoverGroupoid U) :
    Unique (Aut y) :=
  KernelPairGroupoid.instUniqueAut (fun q : Σ i, U i ↦ (q.2 : B)) y

/-- Disjoint-union topology on the objects of `CechCoverGroupoid U`. -/
instance instTopologicalSpace (U : ι → TopologicalSpace.Opens B) :
    TopologicalSpace (CechCoverGroupoid U) :=
  KernelPairGroupoid.instTopologicalSpace (fun q : Σ i, U i ↦ (q.2 : B))

/-- Canonical identity homeomorphism `CechCoverGroupoid U ≃ₜ Σ i, U i` on objects. -/
def objectHomeomorph (U : ι → TopologicalSpace.Opens B) : CechCoverGroupoid U ≃ₜ Σ i, U i :=
  KernelPairGroupoid.objectHomeomorph (fun q : Σ i, U i ↦ (q.2 : B))

/-- Explicit definition of `CategoryTheory.CechCoverGroupoid.objectHomeomorph`. -/
theorem objectHomeomorph_def (U : ι → TopologicalSpace.Opens B) :
    objectHomeomorph U = KernelPairGroupoid.objectHomeomorph (fun q : Σ i, U i ↦ (q.2 : B)) := by
  rfl

@[simp, grind =]
theorem objectHomeomorph_apply (U : ι → TopologicalSpace.Opens B) (q : CechCoverGroupoid U) :
    objectHomeomorph U q = (q : Σ i, U i) :=
  KernelPairGroupoid.objectHomeomorph_apply (fun q : Σ i, U i ↦ (q.2 : B)) q

@[simp, grind =]
theorem objectHomeomorph_symm_apply (U : ι → TopologicalSpace.Opens B) (q : Σ i, U i) :
    (objectHomeomorph U).symm q = (q : CechCoverGroupoid U) :=
  KernelPairGroupoid.objectHomeomorph_symm_apply (fun q : Σ i, U i ↦ (q.2 : B)) q

/-- Objects of `CechCoverGroupoid U` are Hausdorff whenever `B` is Hausdorff. -/
instance instT2Space [T2Space B] (U : ι → TopologicalSpace.Opens B) :
    T2Space (CechCoverGroupoid U) :=
  KernelPairGroupoid.instT2Space (fun q : Σ i, U i ↦ (q.2 : B))

/-- Total-arrow topology on `Quiver.Total (CechCoverGroupoid U)`. -/
instance instTopologicalSpaceTotal (U : ι → TopologicalSpace.Opens B) :
    TopologicalSpace (Quiver.Total (CechCoverGroupoid U)) :=
  KernelPairGroupoid.instTopologicalSpaceTotal (fun q : Σ i, U i ↦ (q.2 : B))

/-- Total arrows of `CechCoverGroupoid U` are Hausdorff whenever `B` is Hausdorff. -/
instance instT2SpaceTotal [T2Space B] (U : ι → TopologicalSpace.Opens B) :
    T2Space (Quiver.Total (CechCoverGroupoid U)) :=
  KernelPairGroupoid.instT2SpaceTotal (fun q : Σ i, U i ↦ (q.2 : B))

/-- For every indexed family `U : ι → Opens B` of open sets, `CechCoverGroupoid U` is automatically
a topological groupoid. -/
instance instIsTopologicalGroupoid (U : ι → TopologicalSpace.Opens B) :
    TauCeti.IsTopologicalGroupoid (CechCoverGroupoid U) :=
  KernelPairGroupoid.isTopologicalGroupoid (continuous_sigma fun _ ↦ continuous_subtype_val)

/-- For any open family `U : ι → Opens B` (covering or not), the disjoint-union projection
`(Σ i, U i) → B` is a local homeomorphism. -/
theorem isLocalHomeomorph_coverProj (U : ι → TopologicalSpace.Opens B) :
    IsLocalHomeomorph (fun q : Σ i, U i ↦ (q.2 : B)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr ?_
  rintro ⟨i, x⟩
  let e : ↥(U i) → Σ j, ↥(U j) := Sigma.mk (β := fun j ↦ ↥(U j)) i
  have he : IsOpenEmbedding e := IsOpenEmbedding.sigmaMk
  let S : Set (Σ j, ↥(U j)) := Set.range e
  refine ⟨S, he.isOpen_range.mem_nhds ⟨x, rfl⟩, ?_⟩
  have hsurj : Function.Surjective (Set.rangeFactorization e) := fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩
  have hrf : IsOpenEmbedding (Set.rangeFactorization e) :=
    ⟨IsEmbedding.subtypeVal.of_comp_iff.mp he.isEmbedding, by
      rw [hsurj.range_eq]
      exact isOpen_univ⟩
  refine .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp
      (continuous_sigma fun _ ↦ continuous_subtype_val).continuousOn) ?_ ?_
  · rintro ⟨_, y₁, rfl⟩ ⟨_, y₂, rfl⟩ h
    exact Subtype.ext (congrArg e (Subtype.ext h))
  · intro W hW
    rw [← hsurj.image_preimage W, Set.image_image]
    exact (U i).isOpen.isOpenMap_subtype_val _ (hW.preimage hrf.continuous)

/-- For any family `U : ι → Opens B` of open sets, the source map of `CechCoverGroupoid U` is a
local homeomorphism. -/
theorem isLocalHomeomorph_source (U : ι → TopologicalSpace.Opens B) :
    IsLocalHomeomorph
      (Quiver.Total.left : Quiver.Total (CechCoverGroupoid U) → CechCoverGroupoid U) :=
  KernelPairGroupoid.isLocalHomeomorph_source (isLocalHomeomorph_coverProj U)

/-- For any family `U : ι → Opens B` of open sets, the target map of `CechCoverGroupoid U` is a
local homeomorphism. -/
theorem isLocalHomeomorph_target (U : ι → TopologicalSpace.Opens B) :
    IsLocalHomeomorph
      (Quiver.Total.right : Quiver.Total (CechCoverGroupoid U) → CechCoverGroupoid U) :=
  KernelPairGroupoid.isLocalHomeomorph_target (isLocalHomeomorph_coverProj U)

/-- For any open family `U : ι → Opens B`, `CechCoverGroupoid U` is an étale category. -/
instance instIsEtaleCategory (U : ι → TopologicalSpace.Opens B) :
    IsEtaleCategory (CechCoverGroupoid U) :=
  ⟨isLocalHomeomorph_source U, isLocalHomeomorph_target U⟩

/-- When `B` is Hausdorff, the source-target anchor of `CechCoverGroupoid U` is a proper map. -/
theorem isProperMap_source_target [T2Space B] (U : ι → TopologicalSpace.Opens B) :
    IsProperMap (fun a : Quiver.Total (CechCoverGroupoid U) ↦ (a.left, a.right)) :=
  KernelPairGroupoid.isProperMap_source_target (continuous_sigma fun _ ↦ continuous_subtype_val)

/-- When `B` is Hausdorff, `CechCoverGroupoid U` is a proper category. -/
instance instIsProperCategory [T2Space B] (U : ι → TopologicalSpace.Opens B) :
    IsProperCategory (CechCoverGroupoid U) :=
  ⟨isProperMap_source_target U⟩

/-- Canonical equivalence `Quiver.Total (CechCoverGroupoid U) ≃ Σ p : ι × ι, ↥(U p.1 ⊓ U p.2)`
identifying total arrows with points in pairwise intersections `U i ∩ U j`. -/
@[expose]
def arrowEquiv (U : ι → TopologicalSpace.Opens B) :
    Quiver.Total (CechCoverGroupoid U) ≃ Σ p : ι × ι, ↥(U p.1 ⊓ U p.2) where
  toFun a :=
    ⟨((a.left : Σ i, U i).1, (a.right : Σ i, U i).1),
      ⟨((a.left : Σ i, U i).2 : B), (a.left : Σ i, U i).2.2,
        (KernelPairGroupoid.eq_of_hom a.hom).symm ▸ (a.right : Σ i, U i).2.2⟩⟩
  invFun r :=
    ⟨(⟨r.1.1, ⟨(r.2 : B), r.2.2.1⟩⟩ : Σ i, U i),
      (⟨r.1.2, ⟨(r.2 : B), r.2.2.2⟩⟩ : Σ i, U i),
      KernelPairGroupoid.homOfEq (p := fun q : Σ i, U i ↦ (q.2 : B)) rfl⟩
  left_inv a := by
    rcases a with ⟨⟨i, ⟨x, hx⟩⟩, ⟨j, ⟨y, hy⟩⟩, φ⟩
    have hxy : x = y := KernelPairGroupoid.eq_of_hom φ
    subst hxy
    exact congrArg (Quiver.Total.mk (V := CechCoverGroupoid U) ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨x, hy⟩⟩)
      (Subsingleton.elim _ _)
  right_inv _ := rfl

@[simp, grind =]
theorem arrowEquiv_apply (U : ι → TopologicalSpace.Opens B)
    (a : Quiver.Total (CechCoverGroupoid U)) :
    arrowEquiv U a =
      ⟨((a.left : Σ i, U i).1, (a.right : Σ i, U i).1),
        ⟨((a.left : Σ i, U i).2 : B), (a.left : Σ i, U i).2.2,
          (KernelPairGroupoid.eq_of_hom a.hom).symm ▸ (a.right : Σ i, U i).2.2⟩⟩ := by rfl

@[simp, grind =]
theorem arrowEquiv_symm_apply (U : ι → TopologicalSpace.Opens B)
    (r : Σ p : ι × ι, ↥(U p.1 ⊓ U p.2)) :
    (arrowEquiv U).symm r =
      ⟨(⟨r.1.1, ⟨(r.2 : B), r.2.2.1⟩⟩ : Σ i, U i),
        (⟨r.1.2, ⟨(r.2 : B), r.2.2.2⟩⟩ : Σ i, U i),
        KernelPairGroupoid.homOfEq (p := fun q : Σ i, U i ↦ (q.2 : B)) rfl⟩ := by rfl

/-- Canonical homeomorphism `Quiver.Total (CechCoverGroupoid U) ≃ₜ Σ p : ι × ι, ↥(U p.1 ⊓ U p.2)`
identifying total arrows with points in pairwise intersections `U i ∩ U j`. -/
def arrowHomeomorph (U : ι → TopologicalSpace.Opens B) :
    Quiver.Total (CechCoverGroupoid U) ≃ₜ Σ p : ι × ι, ↥(U p.1 ⊓ U p.2) := by
  have hcont : Continuous (fun q : Σ i, ↥(U i) ↦ (q.2 : B)) :=
    continuous_sigma fun _ ↦ continuous_subtype_val
  have hm (i : ι) : IsOpenEmbedding (Sigma.mk (β := fun j ↦ ↥(U j)) i) :=
    IsOpenEmbedding.sigmaMk
  refine { toEquiv := arrowEquiv U, continuous_toFun := ?_, continuous_invFun := ?_ }
  · refine continuous_def.mpr fun S hS ↦ ?_
    rw [isOpen_sigma_iff] at hS
    let O : ι × ι → Set B :=
      fun p ↦ Subtype.val '' (Sigma.mk (β := fun q : ι × ι ↦ ↥(U q.1 ⊓ U q.2)) p ⁻¹' S)
    have hO (p : ι × ι) : IsOpen (O p) :=
      (U p.1 ⊓ U p.2).isOpen.isOpenMap_subtype_val _ (hS p)
    let G : ι × ι → Set ((Σ i, ↥(U i)) × (Σ i, ↥(U i))) := fun p ↦
      (Sigma.mk (β := fun i ↦ ↥(U i)) p.1 '' ((Subtype.val : ↥(U p.1) → B) ⁻¹' O p)) ×ˢ
        (Sigma.mk (β := fun i ↦ ↥(U i)) p.2 '' ((Subtype.val : ↥(U p.2) → B) ⁻¹' O p))
    have hG (p : ι × ι) : IsOpen (G p) :=
      ((hm p.1).isOpenMap _ ((hO p).preimage continuous_subtype_val)).prod
        ((hm p.2).isOpenMap _ ((hO p).preimage continuous_subtype_val))
    have hpre :
        (arrowEquiv U).toFun ⁻¹' S =
          (fun a : Quiver.Total (CechCoverGroupoid U) ↦
            ((a.left : Σ i, ↥(U i)), (a.right : Σ i, ↥(U i)))) ⁻¹' (⋃ p : ι × ι, G p) := by
      ext a
      rcases a with ⟨⟨i, ⟨x, hx⟩⟩, ⟨j, ⟨y, hy⟩⟩, φ⟩
      have hxy : x = y := KernelPairGroupoid.eq_of_hom φ
      subst hxy
      simp only [Set.mem_preimage, Set.mem_iUnion, G, Set.mem_prod, Set.mem_image, O]
      refine ⟨fun ha ↦ ⟨(i, j), ⟨⟨x, hx⟩, ⟨⟨x, hx, hy⟩, ha, rfl⟩, rfl⟩,
        ⟨⟨x, hy⟩, ⟨⟨x, hx, hy⟩, ha, rfl⟩, rfl⟩⟩, ?_⟩
      rintro ⟨⟨i', j'⟩, ⟨u₁, ⟨z₁, hz₁, hzx₁⟩, hi'⟩, ⟨_, _, hj'⟩⟩
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hi'
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hj'
      have hz : z₁ = ⟨x, hx, hy⟩ := Subtype.ext hzx₁
      simpa only [Equiv.toFun_as_coe, arrowEquiv_apply, hz] using hz₁
    rw [hpre]
    exact (isOpen_iUnion hG).preimage
      ((InducedCategory.continuous_source (f := Discrete.mk ∘ fun q : Σ i, U i ↦ (q.2 : B))).prodMk
        (InducedCategory.continuous_target (f := Discrete.mk ∘ fun q : Σ i, U i ↦ (q.2 : B))))
  · refine continuous_sigma fun p : ι × ι ↦ ?_
    have hsub₁ : Continuous fun x : ↥(U p.1 ⊓ U p.2) ↦ (⟨(x : B), x.2.1⟩ : ↥(U p.1)) :=
      continuous_subtype_val.subtype_mk fun x ↦ x.2.1
    have hsub₂ : Continuous fun x : ↥(U p.1 ⊓ U p.2) ↦ (⟨(x : B), x.2.2⟩ : ↥(U p.2)) :=
      continuous_subtype_val.subtype_mk fun x ↦ x.2.2
    have hpb :
        Continuous fun x : ↥(U p.1 ⊓ U p.2) ↦
          (⟨(⟨p.1, ⟨(x : B), x.2.1⟩⟩, ⟨p.2, ⟨(x : B), x.2.2⟩⟩), rfl⟩ :
            Pullback (fun q : Σ i, ↥(U i) ↦ (q.2 : B)) (fun q : Σ i, ↥(U i) ↦ (q.2 : B))) :=
      (((hm p.1).continuous.comp hsub₁).prodMk ((hm p.2).continuous.comp hsub₂)).subtype_mk
        fun _ ↦ rfl
    exact ((KernelPairGroupoid.arrowHomeomorph hcont).symm.continuous.comp hpb).congr fun x ↦
      KernelPairGroupoid.arrowHomeomorph_symm_apply hcont
        ⟨(⟨p.1, ⟨(x : B), x.2.1⟩⟩, ⟨p.2, ⟨(x : B), x.2.2⟩⟩), rfl⟩

/-- Explicit underlying equivalence of `CategoryTheory.CechCoverGroupoid.arrowHomeomorph`. -/
theorem arrowHomeomorph_def (U : ι → TopologicalSpace.Opens B) :
    (arrowHomeomorph U).toEquiv = arrowEquiv U := by rfl

@[simp, grind =]
theorem arrowHomeomorph_apply (U : ι → TopologicalSpace.Opens B)
    (a : Quiver.Total (CechCoverGroupoid U)) :
    arrowHomeomorph U a =
      ⟨((a.left : Σ i, U i).1, (a.right : Σ i, U i).1),
        ⟨((a.left : Σ i, U i).2 : B), (a.left : Σ i, U i).2.2,
          (KernelPairGroupoid.eq_of_hom a.hom).symm ▸ (a.right : Σ i, U i).2.2⟩⟩ := by rfl

@[simp, grind =]
theorem arrowHomeomorph_symm_apply (U : ι → TopologicalSpace.Opens B)
    (r : Σ p : ι × ι, ↥(U p.1 ⊓ U p.2)) :
    (arrowHomeomorph U).symm r =
      ⟨(⟨r.1.1, ⟨(r.2 : B), r.2.2.1⟩⟩ : Σ i, U i),
        (⟨r.1.2, ⟨(r.2 : B), r.2.2.2⟩⟩ : Σ i, U i),
        KernelPairGroupoid.homOfEq (p := fun q : Σ i, U i ↦ (q.2 : B)) rfl⟩ := by rfl

/-- When `U : ι → Opens B` is an open cover of `B`, the disjoint-union projection `(Σ i, U i) → B`
is an open quotient map. -/
theorem isOpenQuotientMap_coverProj {U : ι → TopologicalSpace.Opens B}
    (hU : TopologicalSpace.IsOpenCover U) :
    IsOpenQuotientMap (fun q : Σ i, U i ↦ (q.2 : B)) :=
  ⟨fun b ↦ let ⟨i, hi⟩ := hU.exists_mem b; ⟨⟨i, ⟨b, hi⟩⟩, rfl⟩,
    continuous_sigma fun _ ↦ continuous_subtype_val,
    (isLocalHomeomorph_coverProj U).isOpenMap⟩

/-- For any open cover `U : ι → Opens B`, the coarse space
`Quotient (isIsomorphicSetoid (CechCoverGroupoid U))` is canonically homeomorphic to `B`. -/
noncomputable def isomorphismClassesHomeomorph {U : ι → TopologicalSpace.Opens B}
    (hU : TopologicalSpace.IsOpenCover U) :
    _root_.Quotient (isIsomorphicSetoid (CechCoverGroupoid U)) ≃ₜ B :=
  KernelPairGroupoid.isomorphismClassesHomeomorph (isOpenQuotientMap_coverProj hU).isQuotientMap

/-- Explicit definition of `CategoryTheory.CechCoverGroupoid.isomorphismClassesHomeomorph`. -/
theorem isomorphismClassesHomeomorph_def {U : ι → TopologicalSpace.Opens B}
    (hU : TopologicalSpace.IsOpenCover U) :
    isomorphismClassesHomeomorph hU =
      KernelPairGroupoid.isomorphismClassesHomeomorph
        (isOpenQuotientMap_coverProj hU).isQuotientMap := by rfl

@[simp, grind =]
theorem isomorphismClassesHomeomorph_apply_mk {U : ι → TopologicalSpace.Opens B}
    (hU : TopologicalSpace.IsOpenCover U) (q : CechCoverGroupoid U) :
    isomorphismClassesHomeomorph hU (_root_.Quotient.mk _ q) = ((q : Σ i, U i).2 : B) := by rfl

/-! ### Two-ray open cover of `ℝ` -/

/-- Two-set open cover of `ℝ` by `(-∞, 1)` and `(0, ∞)` overlapping on `(0, 1)`. -/
def realTwoSetCover : Bool → TopologicalSpace.Opens ℝ
  | false => ⟨Set.Iio 1, isOpen_Iio⟩
  | true => ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- Explicit definition of `CategoryTheory.CechCoverGroupoid.realTwoSetCover`. -/
theorem realTwoSetCover_def (b : Bool) :
    realTwoSetCover b =
      (match b with
        | false => ⟨Set.Iio 1, isOpen_Iio⟩
        | true => ⟨Set.Ioi 0, isOpen_Ioi⟩) := by rfl

@[simp, grind =]
theorem coe_realTwoSetCover_false : (realTwoSetCover false : Set ℝ) = Set.Iio 1 := by rfl

@[simp, grind =]
theorem coe_realTwoSetCover_true : (realTwoSetCover true : Set ℝ) = Set.Ioi 0 := by rfl

/-- The two open rays `(-∞, 1)` and `(0, ∞)` form an open cover of `ℝ`. -/
theorem isOpenCover_realTwoSetCover : TopologicalSpace.IsOpenCover realTwoSetCover := by
  rw [TopologicalSpace.IsOpenCover, eq_top_iff]
  rintro x -
  rw [TopologicalSpace.Opens.mem_iSup]
  rcases lt_or_ge x 1 with hx | hx
  · exact ⟨false, hx⟩
  · exact ⟨true, lt_of_lt_of_le zero_lt_one hx⟩

end CechCoverGroupoid

end CategoryTheory
