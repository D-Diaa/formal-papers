module

public import PaperLib.Topology.EtaleGroupoid.OpenBisection
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.Topology.Algebra.Group.ContinuousInv
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.TrivialGerbe

/-!
# Effective Étale Groupoids, the Effective Unit Locus, and Joint Effectiveness

This module develops effectiveness and joint effectiveness for étale topological groupoids on
`Quiver.Total C`, building on `PaperLib.Topology.EtaleGroupoid.OpenBisection` and
`TauCeti.Topology.CategoryTheory.Groupoid.Effective`:

* **Effectiveness**: `TopologicalGroupoid.IsEffectiveGroupoid` asserts `ineffectiveArrows C =
  unitSet C`, and
  `TopologicalGroupoid.IsEffectiveAt` characterizes pointwise effectiveness at `x : C` via
  triviality of the
  ineffective kernel and via open bisections (`TopologicalGroupoid.isEffectiveAt_iff_bisection`).
* **The effective unit locus**: `TopologicalGroupoid.effectiveUnits C` ($G^{(0)}_{\mathrm{eff}}$)
  has open
  invariant complement (`TopologicalGroupoid.compl_effectiveUnits_eq`,
  `TopologicalGroupoid.isOpen_compl_effectiveUnits`,
  `TopologicalGroupoid.isInvariant_compl_effectiveUnits`), hence is closed and invariant
  (`TopologicalGroupoid.isClosed_effectiveUnits`, `TopologicalGroupoid.isInvariant_effectiveUnits`);
  open invariant subsets
  of `effectiveUnits C` yield effective étale full subgroupoids
  (`TopologicalGroupoid.isEffectiveGroupoid_fullSubcategory_of_isOpen_of_isInvariant`).
* **Joint effectiveness**: `TopologicalGroupoid.IsJointlyEffectiveAt` and
  `TopologicalGroupoid.IsJointlyEffectiveWhereEffective` require finitely many non-unit open
  bisections at `x`
  to admit a common source `y` at which every bisection moves `y`, equivalently within any open
  neighborhood of `x` (`TopologicalGroupoid.isJointlyEffectiveAt_iff_nhds`). This holds at every
  point of an
  open subset of `effectiveUnits C` in Hausdorff object spaces (hence in every effective étale
  groupoid with Hausdorff objects), and unconditionally when every isotropy group is trivial or
  infinite cyclic
  (`TopologicalGroupoid.isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy`).
* **Concrete witnesses**: `[Nontrivial]` positive and negative witnesses on `UnitGroupoid Bool`,
  `SingleObj (Multiplicative ℤ)`, and the infinite-cyclic scaling action on `ℝ`.

## Main declarations

* `TopologicalGroupoid.IsEffectiveGroupoid`, `TopologicalGroupoid.isEffectiveGroupoid_iff_subset`,
  `TopologicalGroupoid.IsEffectiveAt`,
  `TopologicalGroupoid.isEffectiveAt_iff_ineffectiveKernel_eq_bot`,
  `TopologicalGroupoid.isEffectiveAt_iff_bisection`.
* `TopologicalGroupoid.effectiveUnits`, `TopologicalGroupoid.compl_effectiveUnits_eq`,
  `TopologicalGroupoid.isOpen_compl_effectiveUnits`,
  `TopologicalGroupoid.isInvariant_compl_effectiveUnits`,
  `TopologicalGroupoid.isClosed_effectiveUnits`, `TopologicalGroupoid.isInvariant_effectiveUnits`,
  `TopologicalGroupoid.isEffectiveGroupoid_iff_forall_isEffectiveAt`,
  `TopologicalGroupoid.isEffectiveGroupoid_fullSubcategory_of_isOpen`,
  `TopologicalGroupoid.isEffectiveGroupoid_fullSubcategory_of_isOpen_of_isInvariant`.
* `TopologicalGroupoid.IsJointlyEffectiveAt`, `TopologicalGroupoid.isJointlyEffectiveAt_iff_nhds`,
  `TopologicalGroupoid.IsJointlyEffectiveWhereEffective`.
* `TopologicalGroupoid.isJointlyEffectiveAt_of_mem_open_subset_effectiveUnits`,
  `TopologicalGroupoid.IsEffectiveGroupoid.isJointlyEffectiveAt`,
  `TopologicalGroupoid.IsEffectiveGroupoid.isJointlyEffectiveWhereEffective`,
  `TopologicalGroupoid.isJointlyEffectiveWhereEffective_of_infiniteCyclic_aut`,
  `TopologicalGroupoid.isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy`.
* `TopologicalGroupoid.exists_effective_unitGroupoid_bool_witness`,
  `TopologicalGroupoid.exists_nonEffective_oneObjectGroupoid_int_witness`,
  `TopologicalGroupoid.exists_infiniteCyclic_effective_real_witness`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology

open TauCeti

namespace TopologicalGroupoid

section Effectiveness

/-- A groupoid with topologized total arrows is effective when every ineffective arrow is an
identity arrow: `ineffectiveArrows C = unitSet C`. -/
def IsEffectiveGroupoid (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] : Prop :=
  ineffectiveArrows C = unitSet C

/-- Definitional unfolding of `TopologicalGroupoid.IsEffectiveGroupoid`. -/
theorem isEffectiveGroupoid_def (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] :
    IsEffectiveGroupoid C = (ineffectiveArrows C = unitSet C) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsEffectiveGroupoid`. -/
@[simp, grind =]
theorem isEffectiveGroupoid_iff (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] :
    IsEffectiveGroupoid C ↔ ineffectiveArrows C = unitSet C :=
  Iff.rfl

/-- In an étale groupoid, `unitSet C ⊆ ineffectiveArrows C` holds automatically, so effectiveness
reduces to `ineffectiveArrows C ⊆ unitSet C`. -/
theorem isEffectiveGroupoid_iff_subset {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsEffectiveGroupoid C ↔ ineffectiveArrows C ⊆ unitSet C := by
  rw [isEffectiveGroupoid_iff]
  refine ⟨fun h ↦ h.le, fun h ↦ subset_antisymm h fun a ha ↦ ?_⟩
  rw [mem_unitSet_iff] at ha
  rw [ha]
  let _instGrp : Groupoid C := Groupoid.ofIsGroupoid
  exact TauCeti.id_mem_ineffectiveArrows IsEtaleGroupoid.isLocalHomeomorph_source a.left

/-- A groupoid with topologized total arrows is effective at an object `x` if the only
ineffective automorphism of `x` is the identity `𝟙 x`. -/
def IsEffectiveAt (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] (x : C) : Prop :=
  ∀ f : x ⟶ x, (⟨x, x, f⟩ : Quiver.Total C) ∈ ineffectiveArrows C → f = 𝟙 x

/-- Definitional unfolding of `TopologicalGroupoid.IsEffectiveAt`. -/
theorem isEffectiveAt_def (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] (x : C) :
    IsEffectiveAt C x = (∀ f : x ⟶ x, (⟨x, x, f⟩ : Quiver.Total C) ∈ ineffectiveArrows C →
      f = 𝟙 x) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsEffectiveAt`. -/
@[simp, grind =]
theorem isEffectiveAt_iff (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] {x : C} :
    IsEffectiveAt C x ↔
      ∀ f : x ⟶ x, (⟨x, x, f⟩ : Quiver.Total C) ∈ ineffectiveArrows C → f = 𝟙 x :=
  Iff.rfl

/-- In an étale groupoid, `x` is effective if and only if the ineffective kernel at `x` is
trivial. -/
theorem isEffectiveAt_iff_ineffectiveKernel_eq_bot {C : Type*} [Groupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {x : C} :
    IsEffectiveAt C x ↔
      ineffectiveKernel IsEtaleGroupoid.isLocalHomeomorph_source x = ⊥ := by
  rw [isEffectiveAt_iff, Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g hg ↦ Aut.ext (Iso.ext (h g.asIso.hom
      ((mem_ineffectiveKernel (hs := IsEtaleGroupoid.isLocalHomeomorph_source)).mp hg))),
    fun h f hf ↦ ?_⟩
  let g : Aut x := .of (asIso f)
  have hg : g ∈ ineffectiveKernel IsEtaleGroupoid.isLocalHomeomorph_source x := by
    simpa [g] using hf
  simpa [g] using congrArg (fun e : Aut x ↦ e.asIso.hom) (h g hg)

/-- If `C` is effective at `x`, then any open bisection containing a non-identity isotropy arrow
`⟨x, x, f⟩` contains an arrow with distinct source and target. -/
theorem IsEffectiveAt.exists_left_ne_right_of_mem_openBisection {C : Type*} [Category C]
    [TopologicalSpace (Quiver.Total C)] {x : C} (hx : IsEffectiveAt C x) {f : x ⟶ x}
    (hf : f ≠ 𝟙 x) {B : Set (Quiver.Total C)} (hB : IsOpenBisection B)
    (hfB : (⟨x, x, f⟩ : Quiver.Total C) ∈ B) : ∃ a ∈ B, a.left ≠ a.right := by
  by_contra h
  push Not at h
  exact hf (hx f (mem_ineffectiveArrows_iff.mpr
    (Filter.eventually_of_mem (hB.isOpen.mem_nhds hfB) h)))

/-- In a Hausdorff étale groupoid, `IsEffectiveAt C x` holds if and only if every open bisection
disjoint from `unitSet C` containing a non-identity isotropy arrow at `x` contains an arrow with
distinct source and target. -/
theorem isEffectiveAt_iff_bisection {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    [T2Space (Quiver.Total C)] {x : C} :
    IsEffectiveAt C x ↔
      ∀ (f : x ⟶ x), f ≠ 𝟙 x →
        ∀ B : Set (Quiver.Total C), IsOpenBisection B →
          (⟨x, x, f⟩ : Quiver.Total C) ∈ B → B ⊆ (unitSet C)ᶜ →
          ∃ a ∈ B, a.left ≠ a.right := by
  refine ⟨fun hx f hf B hB hfB _ ↦ hx.exists_left_ne_right_of_mem_openBisection hf hB hfB,
    fun h f hf ↦ ?_⟩
  by_contra hne
  have hmem : (⟨x, x, f⟩ : Quiver.Total C) ∈ ineffectiveArrows C \ unitSet C :=
    ⟨hf, fun hunit ↦ hne (mk_mem_unitSet_iff.mp hunit)⟩
  obtain ⟨B, hB, hfB, hBsub⟩ := exists_isOpenBisection_mem_subset
    (isOpen_ineffectiveArrows.sdiff isClosed_unitSet) hmem
  obtain ⟨a, haB, hane⟩ := h f hne B hB hfB (fun b hb ↦ (hBsub hb).2)
  exact hane (left_eq_right_of_mem_ineffectiveArrows (hBsub haB).1)

end Effectiveness

section EffectiveUnits

/-- The effective unit locus `G^{(0)}_{eff}`: the objects at which `C` is effective. -/
def effectiveUnits (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] : Set C :=
  {x : C | IsEffectiveAt C x}

/-- Definitional unfolding of `TopologicalGroupoid.effectiveUnits`. -/
theorem effectiveUnits_def (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] :
    effectiveUnits C = {x : C | IsEffectiveAt C x} :=
  rfl

/-- Membership in `TopologicalGroupoid.effectiveUnits`. -/
@[simp, grind =]
theorem mem_effectiveUnits_iff {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]
    {x : C} : x ∈ effectiveUnits C ↔ IsEffectiveAt C x :=
  Iff.rfl

/-- The complement of `effectiveUnits C` is the source image of the non-unit ineffective
arrows. -/
theorem compl_effectiveUnits_eq (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)] :
    (effectiveUnits C)ᶜ = Quiver.Total.left '' (ineffectiveArrows C \ unitSet C) := by
  ext x
  simp only [Set.mem_compl_iff, mem_effectiveUnits_iff, isEffectiveAt_iff, not_forall,
    Set.mem_image, Set.mem_sdiff]
  constructor
  · rintro ⟨f, hf, hne⟩
    exact ⟨⟨x, x, f⟩, ⟨hf, fun hunit ↦ hne (mk_mem_unitSet_iff.mp hunit)⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hna⟩, rfl⟩
    have hlr : a.left = a.right := left_eq_right_of_mem_ineffectiveArrows ha
    refine ⟨Quiver.homOfEq a.hom rfl hlr.symm, ?_, ?_⟩
    · simpa only [Quiver.Total.mk_homOfEq] using ha
    · intro heq
      apply hna
      rw [← Quiver.Total.mk_homOfEq a rfl hlr.symm, heq]
      exact unit_mem_unitSet a.left

/-- In a Hausdorff étale groupoid, `(effectiveUnits C)ᶜ` is open. -/
theorem isOpen_compl_effectiveUnits {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)] :
    IsOpen (effectiveUnits C)ᶜ := by
  rw [compl_effectiveUnits_eq]
  exact IsEtaleGroupoid.isOpenMap_source _ (isOpen_ineffectiveArrows.sdiff isClosed_unitSet)

/-- In an étale groupoid, `(effectiveUnits C)ᶜ` is invariant. -/
theorem isInvariant_compl_effectiveUnits {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsInvariant (effectiveUnits C)ᶜ := by
  let _instGrp : Groupoid C := Groupoid.ofIsGroupoid
  intro a ha
  simp only [Set.mem_compl_iff, mem_effectiveUnits_iff, isEffectiveAt_iff, not_forall] at ha ⊢
  obtain ⟨f, hf, hne⟩ := ha
  refine ⟨inv a.hom ≫ f ≫ a.hom, ?_, ?_⟩
  · have hconj := (TauCeti.conj_mem_ineffectiveArrows_iff
      IsEtaleGroupoid.isLocalHomeomorph_source (inv a.hom) (g := f)).mpr hf
    simpa only [IsIso.inv_inv] using hconj
  · intro heq
    apply hne
    have hconj := congrArg (fun k ↦ a.hom ≫ k ≫ inv a.hom) heq
    simpa using hconj

/-- In a Hausdorff étale groupoid, `effectiveUnits C` is closed. -/
theorem isClosed_effectiveUnits {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)] :
    IsClosed (effectiveUnits C) :=
  isOpen_compl_iff.mp (isOpen_compl_effectiveUnits (C := C))

/-- In an étale groupoid, `effectiveUnits C` is invariant. -/
theorem isInvariant_effectiveUnits {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsInvariant (effectiveUnits C) := by
  simpa using isInvariant_compl_effectiveUnits.compl (C := C)

/-- An étale groupoid is effective if and only if it is effective at every object. -/
theorem isEffectiveGroupoid_iff_forall_isEffectiveAt {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsEffectiveGroupoid C ↔ ∀ x : C, IsEffectiveAt C x := by
  rw [isEffectiveGroupoid_iff_subset]
  refine ⟨fun h x f hf ↦ mk_mem_unitSet_iff.mp (h hf), fun h a ha ↦ ?_⟩
  have hlr : a.left = a.right := left_eq_right_of_mem_ineffectiveArrows ha
  have ha' : (⟨a.left, a.left, Quiver.homOfEq a.hom rfl hlr.symm⟩ : Quiver.Total C) ∈
      ineffectiveArrows C := by
    simpa only [Quiver.Total.mk_homOfEq] using ha
  rw [← Quiver.Total.mk_homOfEq a rfl hlr.symm, h a.left _ ha']
  exact unit_mem_unitSet a.left

/-- An étale groupoid is effective if and only if `effectiveUnits C = Set.univ`. -/
theorem isEffectiveGroupoid_iff_effectiveUnits_eq_univ {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsEffectiveGroupoid C ↔ effectiveUnits C = Set.univ := by
  rw [isEffectiveGroupoid_iff_forall_isEffectiveAt, Set.eq_univ_iff_forall]
  rfl

private theorem isEffectiveAt_fullSubcategory_of_isOpen {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    {U : Set C} (hUo : IsOpen U) (hUsub : U ⊆ effectiveUnits C)
    (x : ObjectProperty.FullSubcategory (fun y : C ↦ y ∈ U)) :
    IsEffectiveAt (ObjectProperty.FullSubcategory (fun y : C ↦ y ∈ U)) x := by
  let P : ObjectProperty C := fun y ↦ y ∈ U
  intro f hf
  let ι : Quiver.Total P.FullSubcategory → Quiver.Total C :=
    fun b ↦ ⟨b.left.obj, b.right.obj, b.hom.hom⟩
  have hι : IsOpenEmbedding ι := isOpenEmbedding_total_fullSubcategory hUo
    IsTopologicalGroupoid.continuous_source IsTopologicalGroupoid.continuous_target
  have himg_open : IsOpen (ι '' ineffectiveArrows P.FullSubcategory) :=
    hι.isOpenMap _ isOpen_ineffectiveArrows
  have himg_sub :
      ι '' ineffectiveArrows P.FullSubcategory ⊆ {c : Quiver.Total C | c.left = c.right} := by
    rintro c ⟨b, hb, rfl⟩
    exact congrArg ObjectProperty.FullSubcategory.obj (left_eq_right_of_mem_ineffectiveArrows hb)
  have hmemC : (⟨x.obj, x.obj, f.hom⟩ : Quiver.Total C) ∈ ineffectiveArrows C :=
    mem_ineffectiveArrows_iff.mpr
      (Filter.eventually_of_mem (himg_open.mem_nhds ⟨⟨x, x, f⟩, hf, rfl⟩) himg_sub)
  exact ObjectProperty.hom_ext _ (hUsub x.2 f.hom hmemC)

/-- The full subgroupoid on an open subset of `effectiveUnits C` is an effective étale
groupoid. -/
theorem isEffectiveGroupoid_fullSubcategory_of_isOpen {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {U : Set C} (hUo : IsOpen U) (hUsub : U ⊆ effectiveUnits C) :
    IsEffectiveGroupoid (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U)) := by
  let := isEtaleGroupoid_fullSubcategory_of_isOpen hUo
  exact isEffectiveGroupoid_iff_forall_isEffectiveAt.mpr
    (isEffectiveAt_fullSubcategory_of_isOpen hUo hUsub)

/-- The full subgroupoid on an open invariant subset of `effectiveUnits C` is an effective étale
groupoid. -/
theorem isEffectiveGroupoid_fullSubcategory_of_isOpen_of_isInvariant {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {U : Set C} (hUo : IsOpen U) (hUinv : IsInvariant U) (hUsub : U ⊆ effectiveUnits C) :
    IsEffectiveGroupoid (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ U)) := by
  let := isEtaleGroupoid_fullSubcategory_of_isInvariant hUinv
  exact isEffectiveGroupoid_iff_forall_isEffectiveAt.mpr
    (isEffectiveAt_fullSubcategory_of_isOpen hUo hUsub)

/-- The full subgroupoid on the interior of `effectiveUnits C` is an effective étale groupoid. -/
theorem isEffectiveGroupoid_fullSubcategory_interior_effectiveUnits {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsEffectiveGroupoid
      (ObjectProperty.FullSubcategory (fun x : C ↦ x ∈ interior (effectiveUnits C))) :=
  isEffectiveGroupoid_fullSubcategory_of_isOpen_of_isInvariant isOpen_interior
    isInvariant_effectiveUnits.interior interior_subset

end EffectiveUnits

section JointEffectiveness

/-- A groupoid with topologized total arrows is jointly effective at `x` if for every finite
tuple of non-identity isotropy arrows `f : Fin n → (x ⟶ x)` and open bisections `B i ⊆ (unitSet C)ᶜ`
containing `⟨x, x, f i⟩`, there exists a common source `y` and arrows `a i ∈ B i` from `y` whose
targets differ from `y`. -/
def IsJointlyEffectiveAt (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)]
    (x : C) : Prop :=
  ∀ (n : ℕ) (f : Fin n → (x ⟶ x)), (∀ i, f i ≠ 𝟙 x) →
    ∀ B : Fin n → Set (Quiver.Total C),
      (∀ i, IsOpenBisection (B i)) →
      (∀ i, (⟨x, x, f i⟩ : Quiver.Total C) ∈ B i) →
      (∀ i, B i ⊆ (unitSet C)ᶜ) →
      ∃ (y : C) (a : Fin n → Quiver.Total C),
        ∀ i, a i ∈ B i ∧ (a i).left = y ∧ (a i).right ≠ y

/-- Definitional unfolding of `TopologicalGroupoid.IsJointlyEffectiveAt`. -/
theorem isJointlyEffectiveAt_def (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)]
    (x : C) :
    IsJointlyEffectiveAt C x =
      (∀ (n : ℕ) (f : Fin n → (x ⟶ x)), (∀ i, f i ≠ 𝟙 x) →
        ∀ B : Fin n → Set (Quiver.Total C),
          (∀ i, IsOpenBisection (B i)) →
          (∀ i, (⟨x, x, f i⟩ : Quiver.Total C) ∈ B i) →
          (∀ i, B i ⊆ (unitSet C)ᶜ) →
          ∃ (y : C) (a : Fin n → Quiver.Total C),
            ∀ i, a i ∈ B i ∧ (a i).left = y ∧ (a i).right ≠ y) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsJointlyEffectiveAt`. -/
@[simp, grind =]
theorem isJointlyEffectiveAt_iff (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)]
    {x : C} :
    IsJointlyEffectiveAt C x ↔
      ∀ (n : ℕ) (f : Fin n → (x ⟶ x)), (∀ i, f i ≠ 𝟙 x) →
        ∀ B : Fin n → Set (Quiver.Total C),
          (∀ i, IsOpenBisection (B i)) →
          (∀ i, (⟨x, x, f i⟩ : Quiver.Total C) ∈ B i) →
          (∀ i, B i ⊆ (unitSet C)ᶜ) →
          ∃ (y : C) (a : Fin n → Quiver.Total C),
            ∀ i, a i ∈ B i ∧ (a i).left = y ∧ (a i).right ≠ y :=
  Iff.rfl

/-- In a Hausdorff topological groupoid, joint effectiveness at `x` allows arbitrary open
bisections `B i` containing `⟨x, x, f i⟩` and localizes the witnessing source `y` inside any open
neighborhood `U` of `x`. -/
theorem isJointlyEffectiveAt_iff_nhds {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    [T2Space (Quiver.Total C)] {x : C} :
    IsJointlyEffectiveAt C x ↔
      ∀ (n : ℕ) (f : Fin n → (x ⟶ x)), (∀ i, f i ≠ 𝟙 x) →
        ∀ B : Fin n → Set (Quiver.Total C),
          (∀ i, IsOpenBisection (B i)) →
          (∀ i, (⟨x, x, f i⟩ : Quiver.Total C) ∈ B i) →
          ∀ U : Set C, IsOpen U → x ∈ U →
            ∃ (y : C) (a : Fin n → Quiver.Total C),
              y ∈ U ∧ ∀ i, a i ∈ B i ∧ (a i).left = y ∧ (a i).right ≠ y := by
  refine ⟨fun hx n f hf B hB hfB U hUo hxU ↦ ?_, fun h n f hf B hB hfB _ ↦ ?_⟩
  · cases n with
    | zero => exact ⟨x, Fin.elim0, hxU, fun i ↦ i.elim0⟩
    | succ m =>
      let B' : Fin (m + 1) → Set (Quiver.Total C) :=
        fun i ↦ (B i ∩ Quiver.Total.left ⁻¹' U) \ unitSet C
      have hB' : ∀ i, IsOpenBisection (B' i) := fun i ↦
        ((hB i).inter_isOpen (hUo.preimage IsTopologicalGroupoid.continuous_source)).sdiff_unitSet
      have hfB' : ∀ i, (⟨x, x, f i⟩ : Quiver.Total C) ∈ B' i := fun i ↦
        ⟨⟨hfB i, hxU⟩, fun hmem ↦ hf i (mk_mem_unitSet_iff.mp hmem)⟩
      obtain ⟨y, a, ha⟩ := hx (m + 1) f hf B' hB' hfB' (fun _ _ hb ↦ hb.2)
      have hyU : y ∈ U := (ha 0).2.1 ▸ (ha 0).1.1.2
      exact ⟨y, a, hyU, fun i ↦ ⟨(ha i).1.1.1, (ha i).2⟩⟩
  · obtain ⟨y, a, -, ha⟩ := h n f hf B hB hfB Set.univ isOpen_univ (Set.mem_univ x)
    exact ⟨y, a, ha⟩

/-- A groupoid with topologized total arrows is jointly effective where effective if it is
jointly effective at every point of `effectiveUnits C`. -/
def IsJointlyEffectiveWhereEffective (C : Type*) [Category C]
    [TopologicalSpace (Quiver.Total C)] : Prop :=
  ∀ x ∈ effectiveUnits C, IsJointlyEffectiveAt C x

/-- Definitional unfolding of `TopologicalGroupoid.IsJointlyEffectiveWhereEffective`. -/
theorem isJointlyEffectiveWhereEffective_def (C : Type*) [Category C]
    [TopologicalSpace (Quiver.Total C)] :
    IsJointlyEffectiveWhereEffective C = (∀ x ∈ effectiveUnits C, IsJointlyEffectiveAt C x) :=
  rfl

/-- Logical characterization of `TopologicalGroupoid.IsJointlyEffectiveWhereEffective`. -/
@[simp, grind =]
theorem isJointlyEffectiveWhereEffective_iff (C : Type*) [Category C]
    [TopologicalSpace (Quiver.Total C)] :
    IsJointlyEffectiveWhereEffective C ↔ ∀ x ∈ effectiveUnits C, IsJointlyEffectiveAt C x :=
  Iff.rfl

private theorem exists_open_avoiding_prefix {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space C]
    {U : Set C} (hUo : IsOpen U) (hUsub : U ⊆ effectiveUnits C) {x : C} (hxU : x ∈ U)
    {n : ℕ} {B : Fin n → Set (Quiver.Total C)} (hB : ∀ i, IsOpenBisection (B i))
    (hfB : ∀ i, x ∈ (hB i).toOpenPartialHomeomorph.source) (hBunit : ∀ i, B i ⊆ (unitSet C)ᶜ) :
    ∀ m : ℕ, m ≤ n →
      ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
        (∀ i : Fin n, V ⊆ (hB i).toOpenPartialHomeomorph.source) ∧
        (∀ i : Fin n, (i : ℕ) < m → ∀ y ∈ V, (hB i).toOpenPartialHomeomorph y ≠ y)
  | 0, _ => by
    refine ⟨U ∩ ⋂ i : Fin n, (hB i).toOpenPartialHomeomorph.source, ?_, ?_,
      Set.inter_subset_left, fun i _ hy ↦ Set.mem_iInter.mp hy.2 i, fun i hi ↦ absurd hi (by omega)⟩
    · exact hUo.inter (isOpen_iInter_of_finite fun i ↦ (hB i).toOpenPartialHomeomorph.open_source)
    · exact ⟨x, hxU, Set.mem_iInter.mpr hfB⟩
  | m + 1, hm => by
    obtain ⟨V, hVo, hVne, hVU, hVsrc, hVne_fix⟩ :=
      exists_open_avoiding_prefix hUo hUsub hxU hB hfB hBunit m (Nat.le_of_succ_le hm)
    let i₀ : Fin n := ⟨m, hm⟩
    let φ : OpenPartialHomeomorph C C := (hB i₀).toOpenPartialHomeomorph
    have hex : ∃ z ∈ V, φ z ≠ z := by
      by_contra hall
      push Not at hall
      let D : Set (Quiver.Total C) := B i₀ ∩ Quiver.Total.left ⁻¹' V
      have hDo : IsOpen D :=
        (hB i₀).isOpen.inter (hVo.preimage IsTopologicalGroupoid.continuous_source)
      obtain ⟨z₀, hz₀⟩ := hVne
      have hz₀src : z₀ ∈ Quiver.Total.left '' B i₀ := hVsrc i₀ hz₀
      obtain ⟨a₀, ha₀B, ha₀l⟩ := hz₀src
      have ha₀D : a₀ ∈ D := ⟨ha₀B, by simpa [ha₀l] using hz₀⟩
      have hsub : D ⊆ {a : Quiver.Total C | a.left = a.right} := by
        intro a ha
        have hright : φ a.left = a.right := (hB i₀).toOpenPartialHomeomorph_apply ha.1
        exact (hall a.left ha.2).symm.trans hright
      have ha₀eff : a₀ ∈ ineffectiveArrows C :=
        mem_ineffectiveArrows_iff.mpr (Filter.eventually_of_mem (hDo.mem_nhds ha₀D) hsub)
      have hlr : a₀.left = a₀.right := left_eq_right_of_mem_ineffectiveArrows ha₀eff
      have ha₀' : (⟨z₀, z₀, Quiver.homOfEq a₀.hom ha₀l (ha₀l.symm.trans hlr).symm⟩ :
          Quiver.Total C) ∈ ineffectiveArrows C := by
        simpa only [Quiver.Total.mk_homOfEq] using ha₀eff
      have hid := hUsub (hVU hz₀) _ ha₀'
      have ha₀u : a₀ ∈ unitSet C := by
        rw [← Quiver.Total.mk_homOfEq a₀ ha₀l (ha₀l.symm.trans hlr).symm, hid]
        exact unit_mem_unitSet z₀
      exact hBunit i₀ ha₀B ha₀u
    obtain ⟨z, hzV, hzne⟩ := hex
    obtain ⟨O₁, O₂, hO₁, hO₂, hzO₁, hφzO₂, hdisj⟩ := t2_separation hzne.symm
    have hO₂pre : IsOpen (φ.source ∩ φ ⁻¹' O₂) :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source hO₂
    let V' : Set C := V ∩ O₁ ∩ (φ.source ∩ φ ⁻¹' O₂)
    refine ⟨V', (hVo.inter hO₁).inter hO₂pre, ⟨z, ⟨hzV, hzO₁⟩, hVsrc i₀ hzV, hφzO₂⟩,
      fun y hy ↦ hVU hy.1.1, fun i y hy ↦ hVsrc i hy.1.1, fun i hi y hy ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact hVne_fix i hlt y hy.1.1
    · have hii₀ : i = i₀ := Fin.ext heq
      subst hii₀
      intro hfix
      exact Set.disjoint_left.mp hdisj hy.1.2 (hfix ▸ hy.2.2)

/-- Every point of an open subset of `effectiveUnits C` in an étale groupoid with Hausdorff
object space is jointly effective. -/
theorem isJointlyEffectiveAt_of_mem_open_subset_effectiveUnits {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    [T2Space C] {U : Set C} (hUo : IsOpen U) (hUsub : U ⊆ effectiveUnits C) {x : C}
    (hxU : x ∈ U) : IsJointlyEffectiveAt C x := by
  intro n f _ B hB hfB hBunit
  have hsrc : ∀ i : Fin n, x ∈ (hB i).toOpenPartialHomeomorph.source :=
    fun i ↦ ⟨⟨x, x, f i⟩, hfB i, rfl⟩
  obtain ⟨V, -, ⟨y, hyV⟩, -, hVsrc, hVne⟩ :=
    exists_open_avoiding_prefix hUo hUsub hxU hB hsrc hBunit n le_rfl
  choose a haB hal using fun i : Fin n ↦ (show y ∈ Quiver.Total.left '' B i from hVsrc i hyV)
  refine ⟨y, a, fun i ↦ ⟨haB i, hal i, ?_⟩⟩
  rw [← (hB i).toOpenPartialHomeomorph_apply (haB i), hal i]
  exact hVne i i.isLt y hyV

/-- In an effective étale groupoid with Hausdorff object space, every object is jointly
effective. -/
theorem IsEffectiveGroupoid.isJointlyEffectiveAt {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space C]
    (hC : IsEffectiveGroupoid C) (x : C) : IsJointlyEffectiveAt C x :=
  isJointlyEffectiveAt_of_mem_open_subset_effectiveUnits isOpen_univ
    (fun _ _ ↦ isEffectiveGroupoid_iff_forall_isEffectiveAt.mp hC _) (Set.mem_univ x)

/-- Every effective étale groupoid with Hausdorff object space is jointly effective where
effective. -/
theorem IsEffectiveGroupoid.isJointlyEffectiveWhereEffective {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    [T2Space C] (hC : IsEffectiveGroupoid C) : IsJointlyEffectiveWhereEffective C :=
  fun x _ ↦ hC.isJointlyEffectiveAt x

private noncomputable def signedPowArrows {C : Type*} [Category C] [IsGroupoid C]
    (A : Set (Quiver.Total C)) (p : ℤ) : Set (Quiver.Total C) :=
  if 0 ≤ p then powArrows A p.natAbs else powArrows (invArrows A) p.natAbs

private theorem isOpenBisection_signedPowArrows {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    {A : Set (Quiver.Total C)} (hA : IsOpenBisection A) (p : ℤ) :
    IsOpenBisection (signedPowArrows A p) := by
  unfold signedPowArrows
  split_ifs
  · exact hA.powArrows p.natAbs
  · exact hA.invArrows.powArrows p.natAbs

private theorem zpow_mem_signedPowArrows {C : Type*} [Category C] [IsGroupoid C]
    {A : Set (Quiver.Total C)} {x : C} {γ : Aut x}
    (hγ : (⟨x, x, γ.asIso.hom⟩ : Quiver.Total C) ∈ A) (p : ℤ) :
    (⟨x, x, (γ ^ p).asIso.hom⟩ : Quiver.Total C) ∈ signedPowArrows A p := by
  unfold signedPowArrows
  split_ifs with hp
  · have hp1 : p = (p.natAbs : ℤ) := by omega
    have hpow : γ ^ p = γ ^ p.natAbs := by conv_lhs => rw [hp1, zpow_natCast]
    simpa [hpow] using pow_mem_powArrows hγ p.natAbs
  · have hp1 : p = -(p.natAbs : ℤ) := by omega
    have hpow : γ ^ p = (γ⁻¹) ^ p.natAbs := by
      conv_lhs => rw [hp1, zpow_neg, zpow_natCast, ← inv_pow]
    have hγinv : (⟨x, x, (γ⁻¹).asIso.hom⟩ : Quiver.Total C) ∈ invArrows A := by
      rw [mem_invArrows_iff]
      simpa using hγ
    simpa [hpow] using pow_mem_powArrows hγinv p.natAbs

private theorem exists_isOpen_signedPowArrows_subset {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    {x : C} {γ : Aut x} {p : ℤ} (hp : p ≠ 0) {U : Set (Quiver.Total C)} (hUo : IsOpen U)
    (hpU : (⟨x, x, (γ ^ p).asIso.hom⟩ : Quiver.Total C) ∈ U) :
    ∃ W : Set (Quiver.Total C), IsOpen W ∧ (⟨x, x, γ.asIso.hom⟩ : Quiver.Total C) ∈ W ∧
      signedPowArrows W p ⊆ U := by
  have hkpos : 0 < p.natAbs := Int.natAbs_pos.mpr hp
  have hk : p.natAbs = (p.natAbs - 1) + 1 := (Nat.succ_pred_eq_of_pos hkpos).symm
  by_cases hnonneg : 0 ≤ p
  · have hp1 : p = ((p.natAbs - 1 + 1 : ℕ) : ℤ) := by omega
    have hpow : γ ^ p = γ ^ ((p.natAbs - 1) + 1) := by conv_lhs => rw [hp1, zpow_natCast]
    rw [hpow] at hpU
    obtain ⟨W, hWo, hWm, hWsub⟩ := exists_isOpen_powArrows_subset (p.natAbs - 1) hUo hpU
    refine ⟨W, hWo, hWm, ?_⟩
    rw [signedPowArrows]
    split_ifs
    rw [hk]
    exact hWsub
  · have hp1 : p = -((p.natAbs - 1 + 1 : ℕ) : ℤ) := by omega
    have hpow : γ ^ p = (γ⁻¹) ^ ((p.natAbs - 1) + 1) := by
      conv_lhs => rw [hp1, zpow_neg, zpow_natCast, ← inv_pow]
    rw [hpow] at hpU
    obtain ⟨W', hW'o, hW'm, hW'sub⟩ := exists_isOpen_powArrows_subset (p.natAbs - 1) hUo hpU
    refine ⟨invArrows W', ?_, ?_, ?_⟩
    · have hpre : invArrows W' = (IsTopologicalGroupoid.inverseHomeomorph C) ⁻¹' W' := by
        ext c
        simp [mem_invArrows_iff]
      rw [hpre]
      exact hW'o.preimage (IsTopologicalGroupoid.inverseHomeomorph C).continuous
    · rw [mem_invArrows_iff]
      simpa using hW'm
    · rw [signedPowArrows]
      split_ifs
      rw [invArrows_invArrows, hk]
      exact hW'sub

private theorem continuousAt_iterate_of_fixed {C : Type*} [TopologicalSpace C]
    (e : OpenPartialHomeomorph C C) {x : C} (hx : x ∈ e.source) (hfix : e x = x) :
    ∀ j : ℕ, ContinuousAt (e^[j]) x ∧ e^[j] x = x
  | 0 => ⟨continuousAt_id, rfl⟩
  | j + 1 => by
    obtain ⟨hcont, heq⟩ := continuousAt_iterate_of_fixed e hx hfix j
    have hsrc' : e^[j] x ∈ e.source := by rw [heq]; exact hx
    have hc : ContinuousAt e (e^[j] x) := e.continuousAt hsrc'
    refine ⟨?_, by rw [Function.iterate_succ_apply', heq, hfix]⟩
    rw [Function.iterate_succ']
    exact hc.comp hcont

private theorem iterate_iterate_symm_eq_self {C : Type*} [TopologicalSpace C]
    (e : OpenPartialHomeomorph C C) {y : C} :
    ∀ k : ℕ, (∀ j < k, e.symm^[j] y ∈ e.target) → e^[k] (e.symm^[k] y) = y
  | 0, _ => rfl
  | k + 1, h => by
    have htgt : e.symm^[k] y ∈ e.target := h k (Nat.lt_succ_self k)
    conv_lhs => rw [Function.iterate_succ_apply' e.symm k y, Function.iterate_succ_apply e k]
    rw [e.right_inv htgt]
    exact iterate_iterate_symm_eq_self e k fun j hj ↦ h j (Nat.lt_succ_of_lt hj)

/-- If every automorphism group `Aut x` is trivial or infinite cyclic, then `C` is jointly
effective at every point of `effectiveUnits C`. -/
theorem isJointlyEffectiveWhereEffective_of_infiniteCyclic_aut {C : Type*} [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    (hiso : ∀ x : C, Subsingleton (Aut x) ∨ Nonempty (Aut x ≃* Multiplicative ℤ)) :
    IsJointlyEffectiveWhereEffective C := by
  intro x hx n f hf B hB hfB _
  cases n with
  | zero => exact ⟨x, Fin.elim0, fun i ↦ i.elim0⟩
  | succ m =>
    have hnot_sub : ¬ Subsingleton (Aut x) := by
      intro hsub
      apply hf 0
      exact congrArg (fun e : Aut x ↦ e.asIso.hom)
        (hsub.elim (.of (asIso (f 0))) 1)
    obtain ⟨e_aut⟩ := (hiso x).resolve_left hnot_sub
    let γ : Aut x := e_aut.symm (Multiplicative.ofAdd 1)
    let p : Fin (m + 1) → ℤ := fun i ↦ Multiplicative.toAdd (e_aut (.of (asIso (f i))))
    have hp_ne : ∀ i, p i ≠ 0 := by
      intro i hi
      apply hf i
      have h1 : e_aut (.of (asIso (f i))) = 1 := by
        simpa [p] using congrArg Multiplicative.ofAdd hi
      have h2 : (.of (asIso (f i)) : Aut x) = 1 := e_aut.injective (h1.trans e_aut.map_one.symm)
      simpa using congrArg (fun e : Aut x ↦ e.asIso.hom) h2
    have hγp : ∀ i, (γ ^ p i).asIso.hom = f i := by
      intro i
      have heq : γ ^ p i = .of (asIso (f i)) := by
        apply e_aut.injective
        simp only [γ, p, map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul,
          mul_one, ofAdd_toAdd]
      simpa using congrArg (fun e : Aut x ↦ e.asIso.hom) heq
    have hW : ∀ i : Fin (m + 1), ∃ W : Set (Quiver.Total C), IsOpen W ∧
        (⟨x, x, γ.asIso.hom⟩ : Quiver.Total C) ∈ W ∧ signedPowArrows W (p i) ⊆ B i := by
      intro i
      have hpU : (⟨x, x, (γ ^ p i).asIso.hom⟩ : Quiver.Total C) ∈ B i := by
        simpa [hγp i] using hfB i
      exact exists_isOpen_signedPowArrows_subset (hp_ne i) (hB i).isOpen hpU
    choose W hWo hWγ hWsub using hW
    obtain ⟨A₀, hA₀, hγA₀, -⟩ := exists_isOpenBisection_mem_subset isOpen_univ
      (Set.mem_univ (⟨x, x, γ.asIso.hom⟩ : Quiver.Total C))
    let A : Set (Quiver.Total C) := A₀ ∩ ⋂ i : Fin (m + 1), W i
    have hA : IsOpenBisection A :=
      hA₀.inter_isOpen (isOpen_iInter_of_finite fun i ↦ hWo i)
    have hγA : (⟨x, x, γ.asIso.hom⟩ : Quiver.Total C) ∈ A :=
      ⟨hγA₀, Set.mem_iInter.mpr hWγ⟩
    let Q : ℕ := ∏ i : Fin (m + 1), (p i).natAbs
    have hQpos : 0 < Q := Nat.pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (hp_ne i))
    let φ : OpenPartialHomeomorph C C := hA.toOpenPartialHomeomorph
    have hx_src : x ∈ φ.source := ⟨⟨x, x, γ.asIso.hom⟩, hγA, rfl⟩
    have hx_tgt : x ∈ φ.target := ⟨⟨x, x, γ.asIso.hom⟩, hγA, rfl⟩
    have hφx : φ x = x := hA.toOpenPartialHomeomorph_apply hγA
    have hφsx : φ.symm x = x := hA.toOpenPartialHomeomorph_symm_apply hγA
    have hV₀_nhds : ∀ j : Fin Q,
        (φ^[j.1] ⁻¹' φ.source ∩ φ.symm^[j.1] ⁻¹' φ.target) ∈ 𝓝 x := by
      intro j
      obtain ⟨hc₁, heq₁⟩ := continuousAt_iterate_of_fixed φ hx_src hφx j.1
      obtain ⟨hc₂, heq₂⟩ := continuousAt_iterate_of_fixed φ.symm hx_tgt hφsx j.1
      exact Filter.inter_mem (hc₁.preimage_mem_nhds (heq₁.symm ▸ φ.open_source.mem_nhds hx_src))
        (hc₂.preimage_mem_nhds (heq₂.symm ▸ φ.open_target.mem_nhds hx_tgt))
    obtain ⟨V₀, hV₀sub, hV₀o, hxV₀⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr hV₀_nhds)
    let A₁ : Set (Quiver.Total C) := A ∩ Quiver.Total.left ⁻¹' V₀
    have hA₁ : IsOpenBisection A₁ :=
      hA.inter_isOpen (hV₀o.preimage IsTopologicalGroupoid.continuous_source)
    have hγA₁ : (⟨x, x, γ.asIso.hom⟩ : Quiver.Total C) ∈ A₁ := ⟨hγA, hxV₀⟩
    have hγQne : (γ ^ Q).asIso.hom ≠ 𝟙 x := by
      intro heq
      have h1 : γ ^ Q = 1 := Aut.ext (Iso.ext heq)
      have h2 := congrArg e_aut h1
      simp only [γ, map_pow, MulEquiv.apply_symm_apply, map_one, ← ofAdd_nsmul, nsmul_eq_mul,
        mul_one, ofAdd_eq_one, Nat.cast_eq_zero] at h2
      exact hQpos.ne' h2
    obtain ⟨c, hcQ, hcne⟩ := hx.exists_left_ne_right_of_mem_openBisection hγQne
      (hA₁.powArrows Q) (pow_mem_powArrows hγA₁ Q)
    let y : C := c.left
    have hyV₀ : y ∈ V₀ := by
      obtain ⟨a₁, ha₁, ha₁y⟩ := left_mem_image_of_mem_powArrows hQpos hcQ
      change c.left ∈ V₀
      rw [← ha₁y]
      exact ha₁.2
    have hφQy : φ^[Q] y ≠ y := by
      have hcQ' : c ∈ powArrows A Q := powArrows_mono Set.inter_subset_left Q hcQ
      rw [← hA.right_eq_iterate_of_mem_powArrows hcQ']
      exact hcne.symm
    have ha_ex : ∀ i : Fin (m + 1),
        ∃ a ∈ B i, a.left = y ∧ a.right ≠ y := by
      intro i
      let k : ℕ := (p i).natAbs
      have hkpos : 0 < k := Int.natAbs_pos.mpr (hp_ne i)
      have hkdvd : k ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨r, hr⟩ := hkdvd
      have hkQ : k ≤ Q := by
        have hrpos : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | h
          · simp [hr] at hQpos
          · exact h
        calc k = k * 1 := (mul_one k).symm
          _ ≤ k * r := Nat.mul_le_mul_left k hrpos
          _ = Q := hr.symm
      have hφky : φ^[k] y ≠ y := by
        intro hfix
        apply hφQy
        rw [hr, Function.iterate_mul]
        exact Function.IsFixedPt.iterate hfix r
      have hsigned_sub : signedPowArrows A (p i) ⊆ B i := by
        refine Subset.trans ?_ (hWsub i)
        unfold signedPowArrows
        split_ifs
        · exact powArrows_mono (Set.inter_subset_right.trans (Set.iInter_subset _ i)) k
        · exact powArrows_mono
            (invArrows_mono (Set.inter_subset_right.trans (Set.iInter_subset _ i))) k
      by_cases hnonneg : 0 ≤ p i
      · have hsrc : ∀ j < k, φ^[j] y ∈ φ.source := fun j hj ↦
          (Set.mem_iInter.mp (hV₀sub hyV₀) ⟨j, hj.trans_le hkQ⟩).1
        obtain ⟨ai, hai, haiy⟩ := hA.exists_mem_powArrows_of_iterate_mem_source k hsrc
        have hai' : ai ∈ signedPowArrows A (p i) := by
          rw [signedPowArrows]
          split_ifs
          exact hai
        refine ⟨ai, hsigned_sub hai', haiy, ?_⟩
        rw [hA.right_eq_iterate_of_mem_powArrows hai, haiy]
        exact hφky
      · have htgt : ∀ j < k, φ.symm^[j] y ∈ φ.target := fun j hj ↦
          (Set.mem_iInter.mp (hV₀sub hyV₀) ⟨j, hj.trans_le hkQ⟩).2
        obtain ⟨ai, hai, haiy⟩ :=
          hA.exists_mem_powArrows_invArrows_of_iterate_mem_target k htgt
        have hai' : ai ∈ signedPowArrows A (p i) := by
          rw [signedPowArrows]
          split_ifs
          exact hai
        refine ⟨ai, hsigned_sub hai', haiy, ?_⟩
        rw [hA.right_eq_iterate_symm_of_mem_powArrows_invArrows hai, haiy]
        intro hfix
        apply hφky
        have hcancel := iterate_iterate_symm_eq_self φ k htgt
        rw [hfix] at hcancel
        exact hcancel
    choose a ha using ha_ex
    exact ⟨y, a, ha⟩

/-- If every isotropy group `x ⟶ x` is trivial or infinite cyclic, then `C` is jointly effective at
every point of `effectiveUnits C`. -/
theorem isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy {C : Type*} [Groupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    (hiso : ∀ x : C, Subsingleton (x ⟶ x) ∨ Nonempty ((x ⟶ x) ≃* Multiplicative ℤ)) :
    IsJointlyEffectiveWhereEffective C := by
  refine isJointlyEffectiveWhereEffective_of_infiniteCyclic_aut fun x ↦ ?_
  rcases hiso x with hsub | hne
  · left
    exact ⟨fun g₁ g₂ ↦ Aut.ext (Iso.ext (hsub.elim g₁.asIso.hom g₂.asIso.hom))⟩
  · right
    obtain ⟨e⟩ := hne
    refine ⟨{
      toFun g := e g.asIso.hom
      invFun z := .of ((Groupoid.isoEquivHom x x).symm (e.symm z))
      left_inv g := by
        apply Aut.ext
        apply Iso.ext
        simp
      right_inv z := by
        simp
      map_mul' g h := by
        simp only [Aut.mul_asIso, Iso.trans_hom]
        change e (h.asIso.hom * g.asIso.hom) = e g.asIso.hom * e h.asIso.hom
        rw [e.map_mul, mul_comm] }⟩

end JointEffectiveness

section Witnesses

/-- Every unit groupoid `Discrete X` is an effective étale groupoid. -/
theorem isEffectiveGroupoid_unitGroupoid (X : Type*) [TopologicalSpace X] :
    IsEffectiveGroupoid (Discrete X) := by
  refine isEffectiveGroupoid_iff_subset.mpr fun a _ ↦ ?_
  rw [mem_unitSet_iff]
  obtain ⟨⟨x⟩, ⟨y⟩, f⟩ := a
  obtain rfl := Discrete.eq_of_hom f
  exact Quiver.Total.ext rfl rfl (heq_of_eq (Subsingleton.elim _ _))

/-- Positive `[Nontrivial]` witness: `UnitGroupoid Bool` (`Discrete Bool`) is an effective étale
groupoid that is jointly effective where effective. -/
theorem exists_effective_unitGroupoid_bool_witness :
    ∃ (G : Type) (_ : SmallGroupoid G) (_ : TopologicalSpace G)
      (_ : TopologicalSpace (Quiver.Total G)) (_ : Nontrivial G) (_ : Nontrivial (Quiver.Total G)),
      IsEtaleGroupoid G ∧ IsEffectiveGroupoid G ∧ IsJointlyEffectiveWhereEffective G := by
  have hntG : Nontrivial (Discrete Bool) := ⟨⟨⟨false⟩, ⟨true⟩, by simp⟩⟩
  have hntA : Nontrivial (Quiver.Total (Discrete Bool)) :=
    ⟨⟨⟨⟨false⟩, ⟨false⟩, 𝟙 _⟩, ⟨⟨true⟩, ⟨true⟩, 𝟙 _⟩, by simp⟩⟩
  have ht2 : T2Space (Discrete Bool) := (UnitGroupoid.objectHomeomorph Bool).symm.t2Space
  have heff : IsEffectiveGroupoid (Discrete Bool) := isEffectiveGroupoid_unitGroupoid Bool
  exact ⟨Discrete Bool, inferInstance, inferInstance, inferInstance, hntG, hntA, inferInstance,
    heff, heff.isJointlyEffectiveWhereEffective⟩

/-- Negative witness: `SingleObj (Multiplicative ℤ)` is not effective because all arrows share the
unique object as both source and target. -/
theorem not_isEffectiveGroupoid_oneObjectGroupoid_int :
    ¬ IsEffectiveGroupoid (SingleObj (Multiplicative ℤ)) := by
  intro heff
  have hmem : (⟨SingleObj.star _, SingleObj.star _, Multiplicative.ofAdd (1 : ℤ)⟩ :
      Quiver.Total (SingleObj (Multiplicative ℤ))) ∈
      ineffectiveArrows (SingleObj (Multiplicative ℤ)) := by
    rw [mem_ineffectiveArrows_iff]
    exact Filter.Eventually.of_forall fun a ↦ Subsingleton.elim a.left a.right
  rw [isEffectiveGroupoid_iff] at heff
  rw [heff, mk_mem_unitSet_iff] at hmem
  rw [SingleObj.id_as_one] at hmem
  change Multiplicative.ofAdd (1 : ℤ) = (1 : Multiplicative ℤ) at hmem
  exact one_ne_zero (congrArg (fun g : Multiplicative ℤ ↦ Multiplicative.toAdd g) hmem)

/-- The effective unit locus of `SingleObj (Multiplicative ℤ)` is empty. -/
theorem effectiveUnits_oneObjectGroupoid_int :
    effectiveUnits (SingleObj (Multiplicative ℤ)) = ∅ := by
  ext x
  simp only [mem_effectiveUnits_iff, isEffectiveAt_iff, Set.mem_empty_iff_false, iff_false,
    not_forall]
  refine ⟨Multiplicative.ofAdd (1 : ℤ), ?_, ?_⟩
  · rw [mem_ineffectiveArrows_iff]
    exact Filter.Eventually.of_forall fun a ↦ Subsingleton.elim a.left a.right
  · intro h
    rw [SingleObj.id_as_one] at h
    change Multiplicative.ofAdd (1 : ℤ) = (1 : Multiplicative ℤ) at h
    exact one_ne_zero (congrArg (fun g : Multiplicative ℤ ↦ Multiplicative.toAdd g) h)

/-- Packaged negative `[Nontrivial]` witness on arrows and isotropy for
`SingleObj (Multiplicative ℤ)`. -/
theorem exists_nonEffective_oneObjectGroupoid_int_witness :
    ∃ (G : Type) (_ : SmallGroupoid G) (_ : TopologicalSpace G)
      (_ : TopologicalSpace (Quiver.Total G))
      (_ : Nontrivial (Quiver.Total G)) (_ : ∀ x : G, Nontrivial (x ⟶ x)),
      IsEtaleGroupoid G ∧ ¬ IsEffectiveGroupoid G ∧ effectiveUnits G = ∅ := by
  have hntA : Nontrivial (Quiver.Total (SingleObj (Multiplicative ℤ))) :=
    ⟨⟨⟨SingleObj.star _, SingleObj.star _, 𝟙 _⟩,
      ⟨SingleObj.star _, SingleObj.star _, Multiplicative.ofAdd (1 : ℤ)⟩,
      fun h ↦ by
        have h' := eq_of_heq (Quiver.Total.mk.inj h).2.2
        rw [SingleObj.id_as_one] at h'
        exact one_ne_zero (congrArg (fun g : Multiplicative ℤ ↦ Multiplicative.toAdd g) h').symm⟩⟩
  have hntHom : ∀ x : SingleObj (Multiplicative ℤ), Nontrivial (x ⟶ x) := fun x ↦
    ⟨⟨𝟙 x, Multiplicative.ofAdd (1 : ℤ), fun h ↦ by
      rw [SingleObj.id_as_one] at h
      exact one_ne_zero (congrArg (fun g : Multiplicative ℤ ↦ Multiplicative.toAdd g) h).symm⟩⟩
  exact ⟨SingleObj (Multiplicative ℤ), inferInstance, inferInstance, inferInstance, hntA, hntHom,
    inferInstance, not_isEffectiveGroupoid_oneObjectGroupoid_int,
    effectiveUnits_oneObjectGroupoid_int⟩

/-- Positive `[Nontrivial]` witness for
`isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy`:
the action groupoid of `n • x = 2^n * x` on `ℝ` is effective and jointly effective where effective,
with infinite cyclic isotropy at `0` and trivial isotropy on `ℝ \ {0}`. -/
theorem exists_infiniteCyclic_effective_real_witness :
    ∃ (G : Type) (_ : SmallGroupoid G) (_ : TopologicalSpace G)
      (_ : TopologicalSpace (Quiver.Total G)) (_ : Nontrivial G) (_ : Nontrivial (Quiver.Total G)),
      IsEtaleGroupoid G ∧ IsEffectiveGroupoid G ∧ IsJointlyEffectiveWhereEffective G ∧
      (∀ x : G, Subsingleton (x ⟶ x) ∨ Nonempty ((x ⟶ x) ≃* Multiplicative ℤ)) ∧
      (∃ x : G, Nonempty ((x ⟶ x) ≃* Multiplicative ℤ)) := by
  classical
  let _instMul : MulAction (Multiplicative ℤ) ℝ := {
    smul := fun g r ↦ (2 : ℝ) ^ Multiplicative.toAdd g * r
    one_smul := fun r ↦ show (2 : ℝ) ^ Multiplicative.toAdd (1 : Multiplicative ℤ) * r = r by simp
    mul_smul := fun g h r ↦
      show (2 : ℝ) ^ Multiplicative.toAdd (g * h) * r =
        (2 : ℝ) ^ Multiplicative.toAdd g * ((2 : ℝ) ^ Multiplicative.toAdd h * r) by
      simp only [toAdd_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring }
  let _instCont : ContinuousSMul (Multiplicative ℤ) ℝ := ⟨continuous_iff_continuousAt.mpr fun p ↦ by
    have h1 : ContinuousAt (fun q : Multiplicative ℤ × ℝ ↦ q.1) p := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun q : Multiplicative ℤ × ℝ ↦ (2 : ℝ) ^ Multiplicative.toAdd q.1) p :=
      (continuous_of_discreteTopology (f := fun g : Multiplicative ℤ ↦
        (2 : ℝ) ^ Multiplicative.toAdd g)).continuousAt.comp h1
    exact h2.mul continuous_snd.continuousAt⟩
  let G := ActionCategory (Multiplicative ℤ) ℝ
  let _instGrp : SmallGroupoid G := Groupoid.ofIsGroupoid
  have hntG : Nontrivial G :=
    ⟨⟨(ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 0,
      (ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 1,
      fun h ↦ zero_ne_one (congrArg ActionCategory.back h)⟩⟩
  have hntA : Nontrivial (Quiver.Total G) :=
    ⟨⟨⟨(ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 0,
        (ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 0, 𝟙 _⟩,
      ⟨(ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 1,
        (ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 1, 𝟙 _⟩,
      fun h ↦ zero_ne_one (congrArg (fun a : Quiver.Total G ↦ a.left.back) h)⟩⟩
  have hiso : ∀ x : G, Subsingleton (x ⟶ x) ∨ Nonempty ((x ⟶ x) ≃* Multiplicative ℤ) := by
    intro x
    by_cases hx0 : x.back = 0
    · right
      refine ⟨{
        toFun := fun f ↦ f.hom
        invFun := fun g ↦ Functor.Elements.homMk g (by
          change (2 : ℝ) ^ Multiplicative.toAdd g * x.back = x.back
          rw [hx0, mul_zero])
        left_inv := fun f ↦ Functor.Elements.hom_ext rfl
        right_inv := fun g ↦ rfl
        map_mul' := fun f₁ f₂ ↦ by
          rw [Groupoid.vertexGroup_mul, Functor.Elements.comp_hom]
          exact (SingleObj.comp_as_mul (Multiplicative ℤ) f₁.hom f₂.hom).trans
            (mul_comm (G := Multiplicative ℤ) f₂.hom f₁.hom) }⟩
    · left
      refine ⟨fun f₁ f₂ ↦ Functor.Elements.hom_ext ?_⟩
      have hf : ∀ f : x ⟶ x, (f.hom : Multiplicative ℤ) = 1 := by
        intro f
        have hval : (2 : ℝ) ^ Multiplicative.toAdd (f.hom : Multiplicative ℤ) * x.back = x.back :=
          f.map_val
        have hpow : (2 : ℝ) ^ Multiplicative.toAdd (f.hom : Multiplicative ℤ) = 1 := by
          have : ((2 : ℝ) ^ Multiplicative.toAdd (f.hom : Multiplicative ℤ) - 1) * x.back = 0 := by
            linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · linarith
          · exact absurd h0 hx0
        have hz : Multiplicative.toAdd (f.hom : Multiplicative ℤ) = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt1 : (2 : ℝ) ^ Multiplicative.toAdd (f.hom : Multiplicative ℤ) < 1 :=
              zpow_lt_one_of_neg₀ (by norm_num) hlt
            linarith
          · have hgt1 : (1 : ℝ) < (2 : ℝ) ^ Multiplicative.toAdd (f.hom : Multiplicative ℤ) :=
              one_lt_zpow₀ (by norm_num) hgt
            linarith
        exact congrArg Multiplicative.ofAdd hz
      exact (hf f₁).trans (hf f₂).symm
  have heff : IsEffectiveGroupoid G := by
    refine isEffectiveGroupoid_iff_subset.mpr fun a ha ↦ ?_
    rw [mem_ineffectiveArrows_iff] at ha
    have hev := ha.and (ActionGroupoid.eventually_back_right_eq_smul a)
    have hsmul : ∀ᶠ b in 𝓝 a, (a.hom.hom : Multiplicative ℤ) • b.left.back = b.left.back := by
      filter_upwards [hev] with b ⟨hlr, hsm⟩
      rw [← hsm, hlr]
    have hnear : ∀ᶠ r : ℝ in 𝓝 a.left.back,
        (2 : ℝ) ^ Multiplicative.toAdd (a.hom.hom : Multiplicative ℤ) * r = r := by
      have hopen : IsOpenMap (fun b : Quiver.Total G ↦ b.left.back) := by
        simpa only [Function.comp_def, ActionGroupoid.objectHomeomorph_apply] using
          (ActionGroupoid.objectHomeomorph (Multiplicative ℤ) ℝ).isOpenMap.comp
            IsEtaleGroupoid.isOpenMap_source
      have hm := hopen.image_mem_nhds hsmul
      filter_upwards [hm] with r ⟨b, hb, hbr⟩
      rw [← hbr]
      exact hb
    have hex_ne : ∃ r : ℝ, r ≠ 0 ∧
        (2 : ℝ) ^ Multiplicative.toAdd (a.hom.hom : Multiplicative ℤ) * r = r := by
      by_cases ha0 : a.left.back = 0
      · rw [ha0] at hnear
        obtain ⟨c, d, hcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
        refine ⟨d / 2, by linarith [hcd.2], hsub ⟨by linarith [hcd.1, hcd.2], by linarith [hcd.2]⟩⟩
      · exact ⟨a.left.back, ha0, hnear.self_of_nhds⟩
    obtain ⟨r, hr0, hr⟩ := hex_ne
    have hpow : (2 : ℝ) ^ Multiplicative.toAdd (a.hom.hom : Multiplicative ℤ) = 1 := by
      have hmul : ((2 : ℝ) ^ Multiplicative.toAdd (a.hom.hom : Multiplicative ℤ) - 1) * r = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exact absurd h0 hr0
    have hadd0 : Multiplicative.toAdd (a.hom.hom : Multiplicative ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hlt
        linarith
      · have := one_lt_zpow₀ (by norm_num : (1 : ℝ) < 2) hgt
        linarith
    have hhom1 : (a.hom.hom : Multiplicative ℤ) = (1 : Multiplicative ℤ) :=
      congrArg Multiplicative.ofAdd hadd0
    have hlr : a.left = a.right := by
      have hback : a.left.back = a.right.back := by
        have hmv : (a.hom.hom : Multiplicative ℤ) • a.left.back = a.right.back := a.hom.map_val
        rw [hhom1] at hmv
        exact (_instMul.one_smul _).symm.trans hmv
      exact (ActionCategory.objEquiv (Multiplicative ℤ) ℝ).symm.injective hback
    rw [mem_unitSet_iff]
    obtain ⟨x, y, f⟩ := a
    dsimp only at hlr hhom1
    subst hlr
    have hf1 : f = 𝟙 x := Functor.Elements.hom_ext (by
      change (f.hom : Multiplicative ℤ) = 𝟙 x.obj
      rw [SingleObj.id_as_one]
      exact hhom1)
    subst hf1
    rfl
  exact ⟨G, _instGrp, inferInstance, inferInstance, hntG, hntA, inferInstance, heff,
    isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy hiso, hiso,
    ⟨(ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 0, (hiso _).resolve_left (by
      intro hsub
      have h1 : Functor.Elements.homMk (Multiplicative.ofAdd (1 : ℤ)) (by
          change (2 : ℝ) ^ (1 : ℤ) * 0 = 0
          ring) = 𝟙 ((ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 0) := hsub.elim _ _
      have h1' := congrArg Functor.Elements.Hom.hom h1
      change Multiplicative.ofAdd (1 : ℤ) =
        𝟙 (((ActionCategory.objEquiv (Multiplicative ℤ) ℝ) 0).obj) at h1'
      rw [SingleObj.id_as_one] at h1'
      change Multiplicative.ofAdd (1 : ℤ) = (1 : Multiplicative ℤ) at h1'
      exact one_ne_zero (congrArg (fun g : Multiplicative ℤ ↦ Multiplicative.toAdd g) h1'))⟩⟩

end Witnesses

end TopologicalGroupoid
