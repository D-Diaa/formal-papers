module

public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.ZMod

/-!
# Open Bisections, Ample Groupoids, and Steinberg Convolution Algebras

This module develops the topological calculus of open and compact open bisections on topological
groupoids (`Quiver.Total C`), ample groupoids, and the Steinberg convolution algebra
`PaperLib.Algebra.SteinbergAlgebra R C` over a commutative ring `R`, proved in Lean with standard
Lean axioms:

- **Open bisections and set calculus** (`PaperLib.CategoryTheory.IsOpenBisection`,
  `PaperLib.CategoryTheory.bisectionInv`, `PaperLib.CategoryTheory.bisectionMul`,
  `PaperLib.CategoryTheory.unitArrowSet`): open subsets of `Quiver.Total C` whose source and
  target restrictions are open embeddings, closed under open subsets, inversion, and groupoid
  multiplication (preserving compactness when `C` is Hausdorff), with associativity,
  anti-multiplicativity of inversion, and unit-space laws.
- **Ample and commutative-arrow groupoids** (`PaperLib.CategoryTheory.IsAmpleGroupoid`,
  `PaperLib.CategoryTheory.IsCommutativeArrows`): topological groupoids with a basis of compact open
  bisections, automatic étaleness (`CategoryTheory.IsEtaleCategory C`), open/compact unit bisection
  theorems, commutative set multiplication, and discrete group models on `SingleObj G`.
- **Steinberg algebras** (`PaperLib.Algebra.steinbergSubmodule`,
  `PaperLib.Algebra.SteinbergAlgebra`): the `R`-span of compact open bisection indicators in
  `Quiver.Total C → R`, induction and `Finset` linear decompositions, finite source/target fiber
  supports, convolution `1_U * 1_V = 1_{UV}`, `NonUnitalRing` / `Ring` / `Algebra` / `CommRing` /
  `Nontrivial` instances, and a concrete involution witness on
  `SingleObj (Multiplicative (ZMod 2))`.

## Main definitions

- `PaperLib.CategoryTheory.IsOpenBisection`, `PaperLib.CategoryTheory.bisectionInv`,
  `PaperLib.CategoryTheory.bisectionMul`, `PaperLib.CategoryTheory.unitArrowSet`.
- `PaperLib.CategoryTheory.IsAmpleGroupoid`, `PaperLib.CategoryTheory.IsCommutativeArrows`,
  `PaperLib.CategoryTheory.instIsEtaleCategoryOfIsAmpleGroupoid`,
  `PaperLib.CategoryTheory.instIsAmpleGroupoidSingleObj`,
  `PaperLib.CategoryTheory.instIsCommutativeArrowsSingleObj`.
- `PaperLib.Algebra.steinbergSubmodule`, `PaperLib.Algebra.SteinbergAlgebra`,
  `PaperLib.Algebra.SteinbergAlgebra.indicator`.

## Main results

- `PaperLib.CategoryTheory.IsOpenBisection.bisectionInv`,
  `PaperLib.CategoryTheory.IsOpenBisection.bisectionMul`, `PaperLib.IsCompact.bisectionInv`,
  `PaperLib.IsCompact.bisectionMul`: closure of open and compact open bisections under inversion
  and groupoid multiplication.
- `PaperLib.CategoryTheory.IsAmpleGroupoid.isTopologicalBasis_compact_isOpenBisection`,
  `PaperLib.CategoryTheory.IsAmpleGroupoid.isOpenBisection_unitArrowSet`: topological basis of
  compact open bisections and openness of the unit arrow set in ample groupoids.
- `PaperLib.Algebra.SteinbergAlgebra.induction_on`,
  `PaperLib.Algebra.SteinbergAlgebra.exists_finset_sum_indicator`,
  `PaperLib.Algebra.SteinbergAlgebra.finite_right_fiber_support`,
  `PaperLib.Algebra.SteinbergAlgebra.finite_left_fiber_support`,
  `PaperLib.Algebra.SteinbergAlgebra.indicator_mul_indicator`,
  `PaperLib.Algebra.SteinbergAlgebra.mul_apply_eq_sum`,
  `PaperLib.Algebra.SteinbergAlgebra.exists_involution_generator_singleObj_zmod_two`: linear
  decomposition, fiber-finite support, multiplicative convolution of bisection indicators, and the
  concrete involution generator in `SteinbergAlgebra ℤ (SingleObj (Multiplicative (ZMod 2)))`.

## References

- J. Renault, *A Groupoid Approach to C\*-Algebras*, Lecture Notes in Mathematics 793, Springer,
  1980. DOI: 10.1007/bfb0091072.
- A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*, Progress in
  Mathematics 170, Birkhäuser, 1999. DOI: 10.1007/978-1-4612-1774-9.
- B. Steinberg, *A groupoid approach to discrete inverse semigroup algebras*, Advances in
  Mathematics, 2010. DOI: 10.1016/j.aim.2009.09.001.
- L. O. Clark, C. Farthing, A. Sims, and M. Tomforde, *A groupoid generalisation of Leavitt path
  algebras*, Semigroup Forum, 2014. DOI: 10.1007/s00233-014-9594-z.
-/

public section

open _root_.CategoryTheory Topology

namespace PaperLib

/-! ### Total-Arrow Groupoid Cancellation and Associativity Helpers -/

section TotalArrowHelpers

private theorem total_comp_assoc {C : Type*} [Category C] (a b c : Quiver.Total C)
    (hab : a.right = b.left) (hbc : b.right = c.left)
    (hab_c : (a.comp b hab).right = c.left) (ha_bc : a.right = (b.comp c hbc).left) :
    (a.comp b hab).comp c hab_c = a.comp (b.comp c hbc) ha_bc := by
  obtain ⟨w, x, f⟩ := a; obtain ⟨x', y, g⟩ := b; obtain ⟨y', z, k⟩ := c
  dsimp only at hab hbc; subst hab hbc; simp [Quiver.Total.comp_def]

private theorem total_id_comp {C : Type*} [Category C] (a : Quiver.Total C) {x : C}
    (hx : x = a.left) : (⟨x, x, 𝟙 x⟩ : Quiver.Total C).comp a hx = a := by
  obtain ⟨y, z, f⟩ := a; dsimp only at hx; subst hx; simp [Quiver.Total.comp_def]

private theorem total_comp_id {C : Type*} [Category C] (a : Quiver.Total C) {x : C}
    (hx : a.right = x) : a.comp ⟨x, x, 𝟙 x⟩ hx = a := by
  obtain ⟨y, z, f⟩ := a; dsimp only at hx; subst hx; simp [Quiver.Total.comp_def]

private theorem total_inv_inv {C : Type*} [Category C] [IsGroupoid C] (a : Quiver.Total C) :
    (⟨a.left, a.right, inv (inv a.hom)⟩ : Quiver.Total C) = a := by
  obtain ⟨x, y, f⟩ := a; simp

private theorem total_comp_comp_inv {C : Type*} [Category C] [IsGroupoid C]
    (a b : Quiver.Total C) (h : a.right = b.left) (h' : (a.comp b h).right = b.right) :
    (a.comp b h).comp ⟨b.right, b.left, inv b.hom⟩ h' = a := by
  obtain ⟨x, y, f⟩ := a; obtain ⟨y', z, g⟩ := b
  dsimp only at h; subst h; simp [Quiver.Total.comp_def]

private theorem total_comp_inv_comp_right {C : Type*} [Category C] [IsGroupoid C]
    (c a : Quiver.Total C) (h : c.right = a.right)
    (h' : (c.comp ⟨a.right, a.left, inv a.hom⟩ h).right = a.left) :
    (c.comp ⟨a.right, a.left, inv a.hom⟩ h).comp a h' = c := by
  obtain ⟨x, z, f⟩ := c; obtain ⟨y, z', g⟩ := a
  dsimp only at h; subst h; simp [Quiver.Total.comp_def]

private theorem total_inv_comp {C : Type*} [Category C] [IsGroupoid C]
    (a b : Quiver.Total C) (h : a.right = b.left) :
    (⟨(a.comp b h).right, (a.comp b h).left, inv (a.comp b h).hom⟩ : Quiver.Total C) =
      (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp
        ⟨a.right, a.left, inv a.hom⟩ h.symm := by
  obtain ⟨x, y, f⟩ := a; obtain ⟨y', z, g⟩ := b
  dsimp only at h; subst h
  rw [Quiver.Total.mk_comp_mk, Quiver.Total.mk_comp_mk]
  simp

end TotalArrowHelpers

/-! ### Open Bisections, Set Operations, and Ample Groupoids -/

namespace CategoryTheory

section OpenBisectionQuiver

variable {C : Type*} [Quiver C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- A subset `B` of total arrows `Quiver.Total C` is an open bisection if `B` is open and both the
source and target restrictions on `B` are open embeddings into `C`. -/
@[expose] def IsOpenBisection (B : Set (Quiver.Total C)) : Prop :=
  IsOpen B ∧
    Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.left) ∧
    Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.right)

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsOpenBisection`. -/
theorem isOpenBisection_def (B : Set (Quiver.Total C)) :
    IsOpenBisection B =
      (IsOpen B ∧
        Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.left) ∧
        Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.right)) := rfl

/-- Explicit conjunction characterization of `PaperLib.CategoryTheory.IsOpenBisection`. -/
@[grind =]
theorem isOpenBisection_iff {B : Set (Quiver.Total C)} :
    IsOpenBisection B ↔
      IsOpen B ∧
        Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.left) ∧
        Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.right) := Iff.rfl

namespace IsOpenBisection

/-- Every open bisection is an open subset of `Quiver.Total C`. -/
theorem isOpen {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) : IsOpen B := hB.1

/-- On an open bisection, the restricted source map is an open embedding. -/
theorem isOpenEmbedding_left {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.left) := hB.2.1

/-- On an open bisection, the restricted target map is an open embedding. -/
theorem isOpenEmbedding_right {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    Topology.IsOpenEmbedding (B.domRestrict Quiver.Total.right) := hB.2.2

/-- The source map `Quiver.Total.left` is injective on any open bisection. -/
theorem injOn_left {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    Set.InjOn Quiver.Total.left B := fun a ha b hb h ↦
  congrArg Subtype.val (hB.isOpenEmbedding_left.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

/-- The target map `Quiver.Total.right` is injective on any open bisection. -/
theorem injOn_right {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    Set.InjOn Quiver.Total.right B := fun a ha b hb h ↦
  congrArg Subtype.val (hB.isOpenEmbedding_right.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

/-- The empty set of total arrows is an open bisection. -/
theorem empty : IsOpenBisection (∅ : Set (Quiver.Total C)) :=
  ⟨isOpen_empty, .of_isEmpty _, .of_isEmpty _⟩

/-- Every open subset `W` of an open bisection `B` is again an open bisection. -/
theorem of_isOpen_subset {W B : Set (Quiver.Total C)} (hWB : W ⊆ B) (hW : IsOpen W)
    (hB : IsOpenBisection B) : IsOpenBisection W :=
  ⟨hW,
    hB.isOpenEmbedding_left.comp (.inclusion hWB (hW.preimage continuous_subtype_val)),
    hB.isOpenEmbedding_right.comp (.inclusion hWB (hW.preimage continuous_subtype_val))⟩

/-- Intersecting an open bisection with any open set of total arrows yields an open bisection. -/
theorem inter_isOpen {B V : Set (Quiver.Total C)} (hB : IsOpenBisection B) (hV : IsOpen V) :
    IsOpenBisection (B ∩ V) :=
  hB.of_isOpen_subset Set.inter_subset_left (hB.isOpen.inter hV)

end IsOpenBisection

end OpenBisectionQuiver

section SetOperations

/-- Groupoid inversion of a set of total arrows: `bisectionInv B` is the image of `B` under arrow
inversion `a ↦ ⟨a.right, a.left, inv a.hom⟩`. -/
@[expose] noncomputable def bisectionInv {C : Type*} [Category C] [IsGroupoid C]
    (B : Set (Quiver.Total C)) : Set (Quiver.Total C) :=
  (fun a : Quiver.Total C ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)) '' B

/-- Definitional unfolding of `PaperLib.CategoryTheory.bisectionInv`. -/
theorem bisectionInv_def {C : Type*} [Category C] [IsGroupoid C] (B : Set (Quiver.Total C)) :
    bisectionInv B =
      (fun a : Quiver.Total C ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)) '' B := rfl

/-- An arrow `γ` belongs to `bisectionInv B` if and only if its inverse belongs to `B`. -/
@[simp, grind =]
theorem mem_bisectionInv_iff {C : Type*} [Category C] [IsGroupoid C]
    {B : Set (Quiver.Total C)} {γ : Quiver.Total C} :
    γ ∈ bisectionInv B ↔ (⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C) ∈ B :=
  ⟨by rintro ⟨a, ha, rfl⟩; simpa using (total_inv_inv a).symm ▸ ha,
   fun hγ ↦ ⟨⟨γ.right, γ.left, inv γ.hom⟩, hγ, total_inv_inv γ⟩⟩

/-- Groupoid set inversion is involutive. -/
@[simp]
theorem bisectionInv_bisectionInv {C : Type*} [Category C] [IsGroupoid C]
    (B : Set (Quiver.Total C)) : bisectionInv (bisectionInv B) = B := by
  ext γ; simp

/-- Groupoid product of two sets of total arrows `U` and `V` in geometric multiplication order:
`γ ∈ bisectionMul U V` when `γ = v.comp u h` for `u ∈ U`, `v ∈ V` with `v.right = u.left`. -/
@[expose] def bisectionMul {C : Type*} [Category C] (U V : Set (Quiver.Total C)) :
    Set (Quiver.Total C) :=
  {γ | ∃ u ∈ U, ∃ v ∈ V, ∃ h : v.right = u.left, v.comp u h = γ}

/-- Definitional unfolding of `PaperLib.CategoryTheory.bisectionMul`. -/
theorem bisectionMul_def {C : Type*} [Category C] (U V : Set (Quiver.Total C)) :
    bisectionMul U V = {γ | ∃ u ∈ U, ∃ v ∈ V, ∃ h : v.right = u.left, v.comp u h = γ} := rfl

/-- Membership characterization for `PaperLib.CategoryTheory.bisectionMul`. -/
theorem mem_bisectionMul_iff {C : Type*} [Category C]
    {U V : Set (Quiver.Total C)} {γ : Quiver.Total C} :
    γ ∈ bisectionMul U V ↔ ∃ u ∈ U, ∃ v ∈ V, ∃ h : v.right = u.left, v.comp u h = γ := Iff.rfl

/-- Groupoid multiplication of sets of total arrows is associative. -/
theorem bisectionMul_assoc {C : Type*} [Category C] (U V W : Set (Quiver.Total C)) :
    bisectionMul (bisectionMul U V) W = bisectionMul U (bisectionMul V W) := by
  ext γ; simp only [mem_bisectionMul_iff]; constructor
  · rintro ⟨_, ⟨u, hu, v, hv, hvu, rfl⟩, w, hw, hwuv, rfl⟩
    have hwv : w.right = v.left := hwuv.trans (Quiver.Total.comp_left v u hvu)
    have hwu : (w.comp v hwv).right = u.left := (Quiver.Total.comp_right w v hwv).trans hvu
    exact ⟨u, hu, w.comp v hwv, ⟨v, hv, w, hw, hwv, rfl⟩, hwu,
      total_comp_assoc w v u hwv hvu hwu hwuv⟩
  · rintro ⟨u, hu, _, ⟨v, hv, w, hw, hwv, rfl⟩, hvwu, rfl⟩
    have hvu : v.right = u.left := (Quiver.Total.comp_right w v hwv).symm.trans hvwu
    have hwuv : w.right = (v.comp u hvu).left := hwv.trans (Quiver.Total.comp_left v u hvu).symm
    exact ⟨v.comp u hvu, ⟨u, hu, v, hv, hvu, rfl⟩, w, hw, hwuv,
      (total_comp_assoc w v u hwv hvu hvwu hwuv).symm⟩

/-- Groupoid inversion reverses set multiplication: `(UV)⁻¹ = V⁻¹ U⁻¹`. -/
theorem bisectionInv_bisectionMul {C : Type*} [Category C] [IsGroupoid C]
    (U V : Set (Quiver.Total C)) :
    bisectionInv (bisectionMul U V) = bisectionMul (bisectionInv V) (bisectionInv U) := by
  have hsub (A B : Set (Quiver.Total C)) :
      bisectionMul (bisectionInv B) (bisectionInv A) ⊆ bisectionInv (bisectionMul A B) := by
    rintro _ ⟨v', hv', u', hu', huv', rfl⟩
    rw [mem_bisectionInv_iff, mem_bisectionMul_iff]
    exact ⟨⟨u'.right, u'.left, inv u'.hom⟩, mem_bisectionInv_iff.mp hu',
      ⟨v'.right, v'.left, inv v'.hom⟩, mem_bisectionInv_iff.mp hv',
      huv'.symm, (total_inv_comp u' v' huv').symm⟩
  refine Set.Subset.antisymm ?_ (hsub U V)
  intro γ hγ
  obtain ⟨a, ha, rfl⟩ := hγ
  rw [← bisectionInv_bisectionInv U, ← bisectionInv_bisectionInv V] at ha
  exact mem_bisectionInv_iff.mp (hsub (bisectionInv V) (bisectionInv U) ha)

/-- The embedded object (unit) space inside `Quiver.Total C`, consisting of all identity arrows. -/
@[expose] def unitArrowSet (C : Type*) [Category C] : Set (Quiver.Total C) :=
  Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)

/-- Definitional unfolding of `PaperLib.CategoryTheory.unitArrowSet`. -/
theorem unitArrowSet_def (C : Type*) [Category C] :
    unitArrowSet C = Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) := rfl

/-- An arrow belongs to `unitArrowSet C` if and only if it is the identity arrow at some object. -/
@[grind =]
theorem mem_unitArrowSet_iff {C : Type*} [Category C] {γ : Quiver.Total C} :
    γ ∈ unitArrowSet C ↔ ∃ x : C, (⟨x, x, 𝟙 x⟩ : Quiver.Total C) = γ := Iff.rfl

/-- Left multiplication by `unitArrowSet C` is the identity on subsets of `Quiver.Total C`. -/
@[simp]
theorem bisectionMul_unitArrowSet_left {C : Type*} [Category C] (B : Set (Quiver.Total C)) :
    bisectionMul (unitArrowSet C) B = B := by
  ext γ; simp only [mem_bisectionMul_iff, mem_unitArrowSet_iff]; constructor
  · rintro ⟨_, ⟨x, rfl⟩, v, hv, hvx, rfl⟩
    rw [total_comp_id v hvx]; exact hv
  · intro hγ
    exact ⟨⟨γ.right, γ.right, 𝟙 γ.right⟩, ⟨γ.right, rfl⟩, γ, hγ, rfl, total_comp_id γ rfl⟩

/-- Right multiplication by `unitArrowSet C` is the identity on subsets of `Quiver.Total C`. -/
@[simp]
theorem bisectionMul_unitArrowSet_right {C : Type*} [Category C] (B : Set (Quiver.Total C)) :
    bisectionMul B (unitArrowSet C) = B := by
  ext γ; simp only [mem_bisectionMul_iff, mem_unitArrowSet_iff]; constructor
  · rintro ⟨u, hu, _, ⟨x, rfl⟩, hxu, rfl⟩
    rw [total_id_comp u hxu]; exact hu
  · intro hγ
    exact ⟨γ, hγ, ⟨γ.left, γ.left, 𝟙 γ.left⟩, ⟨γ.left, rfl⟩, rfl, total_id_comp γ rfl⟩

/-- For subsets `U, V` of `unitArrowSet C`, groupoid multiplication coincides with intersection. -/
theorem bisectionMul_eq_inter_of_subset_unitArrowSet {C : Type*} [Category C]
    {U V : Set (Quiver.Total C)} (hU : U ⊆ unitArrowSet C) (hV : V ⊆ unitArrowSet C) :
    bisectionMul U V = U ∩ V := by
  ext γ; simp only [mem_bisectionMul_iff, Set.mem_inter_iff]; constructor
  · rintro ⟨u, hu, v, hv, hvu, rfl⟩
    obtain ⟨x, rfl⟩ := hU hu; obtain ⟨y, rfl⟩ := hV hv
    have hyx : y = x := hvu
    subst hyx
    have hid : ((⟨y, y, 𝟙 y⟩ : Quiver.Total C).comp ⟨y, y, 𝟙 y⟩ rfl) = ⟨y, y, 𝟙 y⟩ := by simp
    rw [hid]; exact ⟨hu, hv⟩
  · rintro ⟨hγU, hγV⟩
    obtain ⟨x, rfl⟩ := hU hγU
    exact ⟨⟨x, x, 𝟙 x⟩, hγU, ⟨x, x, 𝟙 x⟩, hγV, rfl, by simp⟩

end SetOperations

section TopologicalGroupoidCalculus

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- Groupoid inversion preserves open bisections. -/
theorem IsOpenBisection.bisectionInv {B : Set (Quiver.Total C)} (hB : IsOpenBisection B) :
    IsOpenBisection (bisectionInv B) := by
  let e := TauCeti.IsTopologicalGroupoid.inverseHomeomorph C
  have he (a : Quiver.Total C) : e a = ⟨a.right, a.left, inv a.hom⟩ :=
    TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply C a
  have he_inv (a : Quiver.Total C) : e (e a) = a := by simp [e]
  have himg : CategoryTheory.bisectionInv B = e '' B := by ext γ; simp [bisectionInv_def, he]
  have hopen : IsOpen (CategoryTheory.bisectionInv B) := himg ▸ e.isOpenMap B hB.isOpen
  have hto (a : CategoryTheory.bisectionInv B) : e a.1 ∈ B := by
    rw [he]; exact mem_bisectionInv_iff.mp a.2
  have hinv (b : B) : e b.1 ∈ CategoryTheory.bisectionInv B := ⟨b.1, b.2, (he b.1).symm⟩
  let φ : CategoryTheory.bisectionInv B ≃ₜ B :=
    { toFun a := ⟨e a.1, hto a⟩
      invFun b := ⟨e b.1, hinv b⟩
      left_inv a := Subtype.ext (he_inv a.1)
      right_inv b := Subtype.ext (he_inv b.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk hinv }
  have hleft : (CategoryTheory.bisectionInv B).domRestrict Quiver.Total.left =
      B.domRestrict Quiver.Total.right ∘ φ := by funext a; simp [φ, he]
  have hright : (CategoryTheory.bisectionInv B).domRestrict Quiver.Total.right =
      B.domRestrict Quiver.Total.left ∘ φ := by funext a; simp [φ, he]
  exact ⟨hopen, hleft ▸ hB.isOpenEmbedding_right.comp φ.isOpenEmbedding,
    hright ▸ hB.isOpenEmbedding_left.comp φ.isOpenEmbedding⟩

private theorem isOpen_and_isOpenEmbedding_right_bisectionMul
    {U V : Set (Quiver.Total C)} (hU : IsOpenBisection U) (hV : IsOpenBisection V) :
    IsOpen (bisectionMul U V) ∧
      Topology.IsOpenEmbedding ((bisectionMul U V).domRestrict Quiver.Total.right) := by
  let fU : U → C := U.domRestrict Quiver.Total.right
  let hfU := hU.isOpenEmbedding_right
  let eUr : U ≃ₜ Set.range fU := hfU.toIsEmbedding.toHomeomorph
  let O_U : Set (Quiver.Total C) := Quiver.Total.right ⁻¹' Set.range fU
  have hO_U : IsOpen O_U :=
    hfU.isOpen_range.preimage TauCeti.IsTopologicalGroupoid.continuous_target
  let α : O_U → U := fun γ ↦ eUr.symm ⟨γ.1.right, γ.2⟩
  have hα_cont : Continuous α :=
    eUr.symm.continuous.comp ((TauCeti.IsTopologicalGroupoid.continuous_target.comp
      continuous_subtype_val).subtype_mk fun γ ↦ γ.2)
  have hα_right (γ : O_U) : (α γ).1.right = γ.1.right :=
    congrArg Subtype.val (eUr.apply_symm_apply ⟨γ.1.right, γ.2⟩)
  have hα_eq {γ : O_U} {u : Quiver.Total C} (hu : u ∈ U) (hur : u.right = γ.1.right) :
      α γ = ⟨u, hu⟩ :=
    eUr.injective (Subtype.ext ((hα_right γ).trans hur.symm))
  let β : O_U → Quiver.Total C := fun γ ↦
    γ.1.comp ⟨(α γ).1.right, (α γ).1.left, inv (α γ).1.hom⟩ (hα_right γ).symm
  have hβ_right (γ : O_U) : (β γ).right = (α γ).1.left := Quiver.Total.comp_right _ _ _
  have hβ_cont : Continuous β :=
    TauCeti.IsTopologicalGroupoid.continuous_comp.comp ((continuous_subtype_val.prodMk
      (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
        (continuous_subtype_val.comp hα_cont))).subtype_mk fun γ ↦ (hα_right γ).symm)
  have hUV_iff (γ : Quiver.Total C) :
      γ ∈ bisectionMul U V ↔ ∃ hγ : γ ∈ O_U, β ⟨γ, hγ⟩ ∈ V := by
    constructor
    · rintro ⟨u, hu, v, hv, hvu, rfl⟩
      have hγ : v.comp u hvu ∈ O_U := ⟨⟨u, hu⟩, (Quiver.Total.comp_right v u hvu).symm⟩
      refine ⟨hγ, ?_⟩
      have hαu : (α ⟨v.comp u hvu, hγ⟩).1 = u :=
        congrArg Subtype.val (hα_eq hu (Quiver.Total.comp_right v u hvu).symm)
      have hβv : β ⟨v.comp u hvu, hγ⟩ = v := by
        dsimp only [β]
        rw [Quiver.Total.comp_congr rfl
          (congrArg (fun a : Quiver.Total C ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)) hαu)
          _ (Quiver.Total.comp_right v u hvu)]
        exact total_comp_comp_inv v u hvu (Quiver.Total.comp_right v u hvu)
      rwa [hβv]
    · rintro ⟨hγ, hβV⟩
      exact ⟨(α ⟨γ, hγ⟩).1, (α ⟨γ, hγ⟩).2, β ⟨γ, hγ⟩, hβV, hβ_right ⟨γ, hγ⟩,
        total_comp_inv_comp_right γ (α ⟨γ, hγ⟩).1 (hα_right ⟨γ, hγ⟩).symm (hβ_right ⟨γ, hγ⟩)⟩
  have hUV_eq : bisectionMul U V = Subtype.val '' (β ⁻¹' V) := by
    ext γ; rw [hUV_iff]; constructor
    · rintro ⟨hγ, hβV⟩; exact ⟨⟨γ, hγ⟩, hβV, rfl⟩
    · rintro ⟨⟨a, ha⟩, hβa, rfl⟩; exact ⟨ha, hβa⟩
  have hUV_open : IsOpen (bisectionMul U V) :=
    hUV_eq ▸ hO_U.isOpenMap_subtype_val _ (hV.isOpen.preimage hβ_cont)
  let fV : V → C := V.domRestrict Quiver.Total.right
  let hfV := hV.isOpenEmbedding_right
  let eVr : V ≃ₜ Set.range fV := hfV.toIsEmbedding.toHomeomorph
  let U' : Set U := {u : U | u.1.left ∈ Set.range fV}
  have hU'_open : IsOpen U' := hfV.isOpen_range.preimage
    (TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_subtype_val)
  have hγO (γ : bisectionMul U V) : γ.1 ∈ O_U := ((hUV_iff γ.1).mp γ.2).1
  have hγU' (γ : bisectionMul U V) : α ⟨γ.1, hγO γ⟩ ∈ U' :=
    ⟨⟨β ⟨γ.1, hγO γ⟩, ((hUV_iff γ.1).mp γ.2).2⟩, hβ_right ⟨γ.1, hγO γ⟩⟩
  have hv_right (u : U') : (eVr.symm ⟨u.1.1.left, u.2⟩).1.right = u.1.1.left :=
    congrArg Subtype.val (eVr.apply_symm_apply ⟨u.1.1.left, u.2⟩)
  let φ : bisectionMul U V ≃ₜ U' :=
    { toFun γ := ⟨α ⟨γ.1, hγO γ⟩, hγU' γ⟩
      invFun u := ⟨(eVr.symm ⟨u.1.1.left, u.2⟩).1.comp u.1.1 (hv_right u),
        ⟨u.1.1, u.1.2, (eVr.symm ⟨u.1.1.left, u.2⟩).1, (eVr.symm ⟨u.1.1.left, u.2⟩).2,
          hv_right u, rfl⟩⟩
      left_inv γ := by
        apply Subtype.ext
        let γO : O_U := ⟨γ.1, hγO γ⟩
        have hβV : β γO ∈ V := ((hUV_iff γ.1).mp γ.2).2
        have hv_eq : eVr.symm ⟨(α γO).1.left, hγU' γ⟩ = ⟨β γO, hβV⟩ :=
          eVr.injective (Subtype.ext ((hv_right ⟨α γO, hγU' γ⟩).trans (hβ_right γO).symm))
        exact (Quiver.Total.comp_congr (congrArg Subtype.val hv_eq) rfl _ (hβ_right γO)).trans
          (total_comp_inv_comp_right γ.1 (α γO).1 (hα_right γO).symm (hβ_right γO))
      right_inv u := Subtype.ext (hα_eq u.1.2 (Quiver.Total.comp_right _ _ _).symm)
      continuous_toFun :=
        (hα_cont.comp (continuous_subtype_val.subtype_mk hγO)).subtype_mk hγU'
      continuous_invFun := by
        have hv_cont : Continuous (fun u : U' ↦ (eVr.symm ⟨u.1.1.left, u.2⟩).1) :=
          continuous_subtype_val.comp (eVr.symm.continuous.comp
            ((TauCeti.IsTopologicalGroupoid.continuous_source.comp
              (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun u ↦ u.2))
        have hu_cont : Continuous (fun u : U' ↦ u.1.1) :=
          continuous_subtype_val.comp continuous_subtype_val
        exact (TauCeti.IsTopologicalGroupoid.continuous_comp.comp
          ((hv_cont.prodMk hu_cont).subtype_mk hv_right)).subtype_mk _ }
  have hfac : (bisectionMul U V).domRestrict Quiver.Total.right =
      fU ∘ (Subtype.val : U' → U) ∘ φ :=
    funext fun γ ↦ (hα_right ⟨γ.1, hγO γ⟩).symm
  exact ⟨hUV_open,
    hfac ▸ hfU.comp (hU'_open.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding)⟩

/-- Open bisections of a topological groupoid are closed under groupoid set multiplication. -/
theorem IsOpenBisection.bisectionMul {U V : Set (Quiver.Total C)}
    (hU : IsOpenBisection U) (hV : IsOpenBisection V) :
    IsOpenBisection (bisectionMul U V) := by
  obtain ⟨hopen, hright⟩ := isOpen_and_isOpenEmbedding_right_bisectionMul hU hV
  obtain ⟨-, hinv_right⟩ :=
    isOpen_and_isOpenEmbedding_right_bisectionMul hV.bisectionInv hU.bisectionInv
  rw [← bisectionInv_bisectionMul] at hinv_right
  let e := TauCeti.IsTopologicalGroupoid.inverseHomeomorph C
  have he (a : Quiver.Total C) : e a = ⟨a.right, a.left, inv a.hom⟩ :=
    TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply C a
  have he_inv (a : Quiver.Total C) : e (e a) = a := by simp [e]
  have hto (γ : CategoryTheory.bisectionMul U V) :
      e γ.1 ∈ CategoryTheory.bisectionInv (CategoryTheory.bisectionMul U V) :=
    ⟨γ.1, γ.2, (he γ.1).symm⟩
  have hinv (γ : CategoryTheory.bisectionInv (CategoryTheory.bisectionMul U V)) :
      e γ.1 ∈ CategoryTheory.bisectionMul U V := by
    rw [he]; exact mem_bisectionInv_iff.mp γ.2
  let ψ : CategoryTheory.bisectionMul U V ≃ₜ
      CategoryTheory.bisectionInv (CategoryTheory.bisectionMul U V) :=
    { toFun γ := ⟨e γ.1, hto γ⟩
      invFun γ := ⟨e γ.1, hinv γ⟩
      left_inv γ := Subtype.ext (he_inv γ.1)
      right_inv γ := Subtype.ext (he_inv γ.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk hinv }
  have hleft : (CategoryTheory.bisectionMul U V).domRestrict Quiver.Total.left =
      (CategoryTheory.bisectionInv (CategoryTheory.bisectionMul U V)).domRestrict
        Quiver.Total.right ∘ ψ := by funext γ; simp [ψ, he]
  exact ⟨hopen, hleft ▸ hinv_right.comp ψ.isOpenEmbedding, hright⟩

end TopologicalGroupoidCalculus

section AmpleGroupoid

/-- A topological groupoid `C` is ample if `Quiver.Total C` admits a topological basis consisting
of compact open bisections. -/
class IsAmpleGroupoid (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Prop where
  /-- `C` is a topological groupoid. -/
  toIsTopologicalGroupoid : TauCeti.IsTopologicalGroupoid C
  /-- Existence of a topological basis of compact open bisections on `Quiver.Total C`. -/
  exists_topologicalBasis :
    ∃ ℬ : Set (Set (Quiver.Total C)),
      TopologicalSpace.IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, IsCompact B ∧ IsOpenBisection B

/-- Explicit characterization of `PaperLib.CategoryTheory.IsAmpleGroupoid`. -/
@[grind =]
theorem isAmpleGroupoid_iff (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    IsAmpleGroupoid C ↔
      TauCeti.IsTopologicalGroupoid C ∧
        ∃ ℬ : Set (Set (Quiver.Total C)),
          TopologicalSpace.IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, IsCompact B ∧ IsOpenBisection B :=
  ⟨fun h ↦ ⟨h.toIsTopologicalGroupoid, h.exists_topologicalBasis⟩,
   fun ⟨ht, hb⟩ ↦ { toIsTopologicalGroupoid := ht, exists_topologicalBasis := hb }⟩

namespace IsAmpleGroupoid

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C]

/-- In an ample groupoid, the collection of all compact open bisections is a topological basis for
`Quiver.Total C`. -/
theorem isTopologicalBasis_compact_isOpenBisection :
    TopologicalSpace.IsTopologicalBasis
      {B : Set (Quiver.Total C) | IsCompact B ∧ IsOpenBisection B} := by
  obtain ⟨ℬ, hℬ_basis, hℬ⟩ := exists_topologicalBasis (C := C)
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hB ↦ hB.2.isOpen) fun a U ha hU ↦ ?_
  obtain ⟨B, hBℬ, haB, hBU⟩ := hℬ_basis.mem_nhds_iff.mp (hU.mem_nhds ha)
  exact ⟨B, hℬ B hBℬ, haB, hBU⟩

end IsAmpleGroupoid

/-- Every ample groupoid is a topological groupoid, scoped under `PaperLib.CategoryTheory` to
avoid global orphan instances on `TauCeti.IsTopologicalGroupoid`. -/
scoped instance instIsTopologicalGroupoidOfIsAmpleGroupoid (C : Type*) [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C] :
    TauCeti.IsTopologicalGroupoid C :=
  IsAmpleGroupoid.toIsTopologicalGroupoid

/-- Every ample groupoid is an étale category: both source and target on `Quiver.Total C` are
local homeomorphisms. -/
@[expose] instance instIsEtaleCategoryOfIsAmpleGroupoid (C : Type*) [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C] :
    IsEtaleCategory C := by
  refine (isEtaleCategory_iff_isLocalHomeomorph_source C).mpr
    (isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun a ↦ ?_)
  obtain ⟨B, ⟨-, hBo⟩, haB, -⟩ :=
    (IsAmpleGroupoid.isTopologicalBasis_compact_isOpenBisection (C := C)).mem_nhds_iff.mp
      Filter.univ_mem
  exact ⟨B, hBo.isOpen.mem_nhds haB, hBo.isOpenEmbedding_left⟩

namespace IsAmpleGroupoid

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C]

/-- In an ample groupoid, the embedded unit space `unitArrowSet C` is an open bisection. -/
theorem isOpenBisection_unitArrowSet : IsOpenBisection (unitArrowSet C) := by
  have hu : Topology.IsOpenEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
    IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := C)
  let eu : C ≃ₜ unitArrowSet C := hu.toIsEmbedding.toHomeomorph
  have hleft : (unitArrowSet C).domRestrict Quiver.Total.left = eu.symm := by
    funext γ; apply eu.injective; rw [eu.apply_symm_apply]
    obtain ⟨x, hx⟩ := γ.2; apply Subtype.ext
    change (⟨γ.1.left, γ.1.left, 𝟙 γ.1.left⟩ : Quiver.Total C) = γ.1
    rw [← hx]
  have hright : (unitArrowSet C).domRestrict Quiver.Total.right = eu.symm := by
    rw [← hleft]; funext γ; obtain ⟨x, hx⟩ := γ.2
    change γ.1.right = γ.1.left; rw [← hx]
  exact ⟨hu.isOpen_range, hleft ▸ eu.symm.isOpenEmbedding, hright ▸ eu.symm.isOpenEmbedding⟩

/-- Every open subset of `unitArrowSet C` in an ample groupoid is an open bisection. -/
theorem isOpenBisection_of_isOpen_subset_unitArrowSet {U : Set (Quiver.Total C)}
    (hU : U ⊆ unitArrowSet C) (hUo : IsOpen U) : IsOpenBisection U :=
  isOpenBisection_unitArrowSet.of_isOpen_subset hU hUo

/-- When the object space `C` of an ample groupoid is compact, `unitArrowSet C` is compact. -/
theorem isCompact_unitArrowSet [CompactSpace C] : IsCompact (unitArrowSet C) :=
  isCompact_range TauCeti.IsTopologicalGroupoid.continuous_unit

end IsAmpleGroupoid

end AmpleGroupoid

section CommutativeArrowsAndSingleObj

/-- A category `C` has commutative total arrows if any two mutually composable total arrows commute
under composition. -/
class IsCommutativeArrows (C : Type*) [Category C] : Prop where
  /-- Commutativity of composition on mutually composable total arrows. -/
  comp_comm : ∀ (a b : Quiver.Total C) (h₁ : a.right = b.left) (h₂ : b.right = a.left),
    a.comp b h₁ = b.comp a h₂

/-- Explicit characterization of `PaperLib.CategoryTheory.IsCommutativeArrows`. -/
@[grind =]
theorem isCommutativeArrows_iff (C : Type*) [Category C] :
    IsCommutativeArrows C ↔
      ∀ (a b : Quiver.Total C) (h₁ : a.right = b.left) (h₂ : b.right = a.left),
        a.comp b h₁ = b.comp a h₂ :=
  ⟨fun h ↦ h.comp_comm, fun h ↦ ⟨h⟩⟩

/-- In a groupoid with commutative total arrows, every arrow is an endomorphism. -/
theorem IsCommutativeArrows.left_eq_right {C : Type*} [Category C] [IsGroupoid C]
    [IsCommutativeArrows C] (a : Quiver.Total C) : a.left = a.right := by
  have h := congrArg Quiver.Total.left
    (IsCommutativeArrows.comp_comm a ⟨a.right, a.left, inv a.hom⟩ rfl rfl)
  rwa [Quiver.Total.comp_left, Quiver.Total.comp_left] at h

/-- In a groupoid with commutative total arrows, set multiplication is commutative. -/
theorem bisectionMul_comm {C : Type*} [Category C] [IsGroupoid C] [IsCommutativeArrows C]
    (U V : Set (Quiver.Total C)) : bisectionMul U V = bisectionMul V U := by
  suffices ∀ A B : Set (Quiver.Total C), bisectionMul A B ⊆ bisectionMul B A from
    Set.Subset.antisymm (this U V) (this V U)
  rintro A B _ ⟨a, ha, b, hb, hba, rfl⟩
  have hab : a.right = b.left :=
    (IsCommutativeArrows.left_eq_right a).symm.trans
      (hba.symm.trans (IsCommutativeArrows.left_eq_right b).symm)
  exact ⟨b, hb, a, ha, hab, (IsCommutativeArrows.comp_comm b a hba hab).symm⟩

/-- Every singleton in the discrete total-arrow space of `SingleObj G` is an open bisection. -/
theorem isOpenBisection_singleton_singleObj {G : Type*} [Quiver (SingleObj G)]
    [TopologicalSpace (SingleObj G)] [TopologicalSpace (Quiver.Total (SingleObj G))]
    [DiscreteTopology (Quiver.Total (SingleObj G))] (a : Quiver.Total (SingleObj G)) :
    IsOpenBisection ({a} : Set (Quiver.Total (SingleObj G))) := by
  have hopen_map (f : ({a} : Set (Quiver.Total (SingleObj G))) → SingleObj G) :
      Topology.IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      (continuous_of_const fun _ _ ↦ Subsingleton.elim _ _)
      (fun x y _ ↦ Subsingleton.elim x y) fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · convert isOpen_univ; ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, hx, Subsingleton.elim _ _⟩⟩
  exact ⟨isOpen_discrete {a}, hopen_map _, hopen_map _⟩

/-- For a discrete space `G`, the canonical total-arrow topology on `SingleObj G` is discrete. -/
@[expose] scoped instance instDiscreteTopologyTotalSingleObj (G : Type*) [TopologicalSpace G]
    [DiscreteTopology G] : DiscreteTopology (Quiver.Total (SingleObj G)) :=
  (TauCeti.OneObjectGroupoid.arrowHomeomorph G).isEmbedding.discreteTopology

/-- A group `G` viewed as `SingleObj G` with discrete total-arrow topology is an ample groupoid. -/
@[expose] instance instIsAmpleGroupoidSingleObj (G : Type*) [Group G]
    [TopologicalSpace (SingleObj G)] [TopologicalSpace (Quiver.Total (SingleObj G))]
    [DiscreteTopology (Quiver.Total (SingleObj G))] : IsAmpleGroupoid (SingleObj G) where
  toIsTopologicalGroupoid :=
    { continuous_source := continuous_of_discreteTopology
      continuous_target := continuous_of_discreteTopology
      continuous_unit := continuous_of_const fun x y ↦ by cases Subsingleton.elim x y; rfl
      continuous_inverse := continuous_of_discreteTopology
      continuous_comp := continuous_of_discreteTopology }
  exists_topologicalBasis := ⟨Set.range fun a : Quiver.Total (SingleObj G) ↦ ({a} : Set _),
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _)
      fun a _ haU _ ↦ ⟨{a}, ⟨a, rfl⟩, rfl, Set.singleton_subset_iff.mpr haU⟩,
    by rintro _ ⟨a, rfl⟩; exact ⟨isCompact_singleton, isOpenBisection_singleton_singleObj a⟩⟩

/-- For any commutative monoid `G`, `SingleObj G` has commutative total arrows. -/
@[expose] instance instIsCommutativeArrowsSingleObj (G : Type*) [CommMonoid G] :
    IsCommutativeArrows (SingleObj G) where
  comp_comm := by
    rintro ⟨⟨⟩, ⟨⟩, g⟩ ⟨⟨⟩, ⟨⟩, h⟩ _ _
    simp [Quiver.Total.comp_def, SingleObj.comp_as_mul, SingleObj.id_as_one, mul_comm]

end CommutativeArrowsAndSingleObj

end CategoryTheory

section CompactBisectionOperations

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C]

/-- Groupoid inversion preserves compactness of sets of total arrows. -/
theorem IsCompact.bisectionInv {B : Set (Quiver.Total C)} (hB : IsCompact B) :
    IsCompact (CategoryTheory.bisectionInv B) :=
  hB.image TauCeti.IsTopologicalGroupoid.continuous_inverse

/-- In a topological groupoid whose object space `C` is Hausdorff, the groupoid product of two
compact subsets of `Quiver.Total C` is compact. -/
theorem IsCompact.bisectionMul [T2Space C] {U V : Set (Quiver.Total C)}
    (hU : IsCompact U) (hV : IsCompact V) :
    IsCompact (CategoryTheory.bisectionMul U V) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let K : Set (U × V) := {p : U × V | p.2.1.right = p.1.1.left}
  have hK_closed : IsClosed K := isClosed_eq
    (TauCeti.IsTopologicalGroupoid.continuous_target.comp
      (continuous_subtype_val.comp continuous_snd))
    (TauCeti.IsTopologicalGroupoid.continuous_source.comp
      (continuous_subtype_val.comp continuous_fst))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  let μ : K → Quiver.Total C := fun p ↦ p.1.2.1.comp p.1.1.1 p.2
  have hμ_cont : Continuous μ :=
    TauCeti.IsTopologicalGroupoid.continuous_comp.comp
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk
        fun p ↦ p.2)
  have hrange : Set.range μ = CategoryTheory.bisectionMul U V := by
    ext γ; simp only [Set.mem_range, CategoryTheory.mem_bisectionMul_iff]; constructor
    · rintro ⟨⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hvu⟩, rfl⟩; exact ⟨u, hu, v, hv, hvu, rfl⟩
    · rintro ⟨u, hu, v, hv, hvu, rfl⟩; exact ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), hvu⟩, rfl⟩
  exact hrange ▸ isCompact_range hμ_cont

end CompactBisectionOperations

/-! ### The Steinberg Convolution Algebra -/

namespace Algebra

open scoped PaperLib.CategoryTheory

/-- The `R`-submodule of functions `Quiver.Total C → R` spanned by the characteristic functions
`B.indicator 1` of compact open bisections `B` of `C`. -/
@[expose] def steinbergSubmodule (R : Type*) (C : Type*) [CommRing R] [Quiver C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] :
    Submodule R (Quiver.Total C → R) :=
  Submodule.span R {f : Quiver.Total C → R |
    ∃ B : Set (Quiver.Total C), IsCompact B ∧ CategoryTheory.IsOpenBisection B ∧
      f = B.indicator 1}

/-- Definitional unfolding of `PaperLib.Algebra.steinbergSubmodule`. -/
theorem steinbergSubmodule_def (R : Type*) (C : Type*) [CommRing R] [Quiver C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] :
    steinbergSubmodule R C =
      Submodule.span R {f : Quiver.Total C → R |
        ∃ B : Set (Quiver.Total C), IsCompact B ∧ CategoryTheory.IsOpenBisection B ∧
          f = B.indicator 1} := rfl

/-- Characteristic functions of compact open bisections belong to `steinbergSubmodule R C`. -/
theorem indicator_mem_steinbergSubmodule (R : Type*) {C : Type*} [CommRing R] [Quiver C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    {B : Set (Quiver.Total C)} (hBc : IsCompact B) (hBo : CategoryTheory.IsOpenBisection B) :
    B.indicator (1 : Quiver.Total C → R) ∈ steinbergSubmodule R C :=
  Submodule.subset_span ⟨B, hBc, hBo, rfl⟩

/-- The Steinberg algebra `SteinbergAlgebra R C` of a topological quiver/groupoid `C` over a
commutative ring `R`, realized as functions `Quiver.Total C → R` in `steinbergSubmodule R C`. -/
structure SteinbergAlgebra (R : Type*) (C : Type*) [CommRing R] [Quiver C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] where
  /-- Underlying function on total arrows `Quiver.Total C → R`. -/
  toFun : Quiver.Total C → R
  /-- Membership of the underlying function in `steinbergSubmodule R C`. -/
  mem_steinbergSubmodule' : toFun ∈ steinbergSubmodule R C

namespace SteinbergAlgebra

section QuiverModule

variable {R C : Type*} [CommRing R] [Quiver C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

/-- Evaluation of elements of `SteinbergAlgebra R C` as functions `Quiver.Total C → R`. -/
instance instFunLike : FunLike (SteinbergAlgebra R C) (Quiver.Total C) R where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for elements of `SteinbergAlgebra R C`. -/
@[ext]
theorem ext {f g : SteinbergAlgebra R C} (h : ∀ γ : Quiver.Total C, f γ = g γ) : f = g :=
  DFunLike.ext f g h

/-- Identification of `SteinbergAlgebra.toFun` with function coercion. -/
@[simp]
theorem toFun_eq_coe (f : SteinbergAlgebra R C) : f.toFun = ⇑f := rfl

/-- Function coercion of a constructed `SteinbergAlgebra` element. -/
@[simp]
theorem coe_mk (f : Quiver.Total C → R) (hf : f ∈ steinbergSubmodule R C) :
    ⇑(⟨f, hf⟩ : SteinbergAlgebra R C) = f := rfl

/-- Every coerced element of `SteinbergAlgebra R C` belongs to `steinbergSubmodule R C`. -/
theorem mem_steinbergSubmodule (f : SteinbergAlgebra R C) :
    (f : Quiver.Total C → R) ∈ steinbergSubmodule R C := f.mem_steinbergSubmodule'

/-- Pointwise zero element of `SteinbergAlgebra R C`. -/
instance instZero : Zero (SteinbergAlgebra R C) where
  zero := ⟨0, by exact (steinbergSubmodule R C).zero_mem⟩

/-- Pointwise addition on `SteinbergAlgebra R C`. -/
instance instAdd : Add (SteinbergAlgebra R C) where
  add f g := ⟨f + g, by exact (steinbergSubmodule R C).add_mem f.2 g.2⟩

/-- Pointwise negation on `SteinbergAlgebra R C`. -/
instance instNeg : Neg (SteinbergAlgebra R C) where
  neg f := ⟨-f, by exact (steinbergSubmodule R C).neg_mem f.2⟩

/-- Pointwise subtraction on `SteinbergAlgebra R C`. -/
instance instSub : Sub (SteinbergAlgebra R C) where
  sub f g := ⟨f - g, by exact (steinbergSubmodule R C).sub_mem f.2 g.2⟩

/-- Pointwise `ℕ`-scalar multiplication on `SteinbergAlgebra R C`. -/
instance instSMulNat : SMul ℕ (SteinbergAlgebra R C) where
  smul n f := ⟨n • ⇑f, by exact nsmul_mem f.2 n⟩

/-- Pointwise `ℤ`-scalar multiplication on `SteinbergAlgebra R C`. -/
instance instSMulInt : SMul ℤ (SteinbergAlgebra R C) where
  smul z f := ⟨z • ⇑f, by exact zsmul_mem f.2 z⟩

/-- Pointwise `R`-scalar multiplication on `SteinbergAlgebra R C`. -/
instance instSMul : SMul R (SteinbergAlgebra R C) where
  smul r f := ⟨r • ⇑f, by exact (steinbergSubmodule R C).smul_mem r f.2⟩

/-- Evaluation of `0 : SteinbergAlgebra R C` at a total arrow. -/
@[simp, grind =]
theorem zero_apply (γ : Quiver.Total C) : (0 : SteinbergAlgebra R C) γ = 0 := rfl

/-- Evaluation of `f + g` at a total arrow. -/
@[simp, grind =]
theorem add_apply (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f + g) γ = f γ + g γ := rfl

/-- Evaluation of `-f` at a total arrow. -/
@[simp, grind =]
theorem neg_apply (f : SteinbergAlgebra R C) (γ : Quiver.Total C) : (-f) γ = -f γ := rfl

/-- Evaluation of `f - g` at a total arrow. -/
@[simp, grind =]
theorem sub_apply (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f - g) γ = f γ - g γ := rfl

/-- Evaluation of `r • f` (`r : R`) at a total arrow. -/
@[simp, grind =]
theorem smul_apply (r : R) (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (r • f) γ = r • f γ := rfl

/-- Evaluation of `n • f` (`n : ℕ`) at a total arrow. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (n • f) γ = n • f γ := rfl

/-- Evaluation of `z • f` (`z : ℤ`) at a total arrow. -/
@[simp, grind =]
theorem zsmul_apply (z : ℤ) (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (z • f) γ = z • f γ := rfl

/-- Pointwise `AddCommGroup` structure on `SteinbergAlgebra R C`. -/
instance instAddCommGroup : AddCommGroup (SteinbergAlgebra R C) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `R`-module structure on `SteinbergAlgebra R C`. -/
instance instModule : Module R (SteinbergAlgebra R C) :=
  Function.Injective.module R
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Evaluation of a finite sum in `SteinbergAlgebra R C` at a total arrow. -/
@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SteinbergAlgebra R C)
    (γ : Quiver.Total C) : (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end QuiverModule

/-- The characteristic element `1_B ∈ SteinbergAlgebra R C` of a compact open bisection `B`. -/
@[expose] noncomputable def indicator (R : Type*) {C : Type*} [CommRing R] [Quiver C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] (B : Set (Quiver.Total C))
    (hBc : IsCompact B) (hBo : CategoryTheory.IsOpenBisection B) : SteinbergAlgebra R C :=
  ⟨B.indicator 1, by exact indicator_mem_steinbergSubmodule R hBc hBo⟩

/-- Definitional unfolding of `PaperLib.Algebra.SteinbergAlgebra.indicator`. -/
theorem indicator_def (R : Type*) {C : Type*} [CommRing R] [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] (B : Set (Quiver.Total C)) (hBc : IsCompact B)
    (hBo : CategoryTheory.IsOpenBisection B) :
    indicator R B hBc hBo = ⟨B.indicator 1, indicator_mem_steinbergSubmodule R hBc hBo⟩ := rfl

section QuiverModule

variable {R C : Type*} [CommRing R] [Quiver C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

/-- Function coercion of `SteinbergAlgebra.indicator` is `Set.indicator B 1`. -/
@[simp]
theorem coe_indicator (B : Set (Quiver.Total C)) (hBc : IsCompact B)
    (hBo : CategoryTheory.IsOpenBisection B) :
    ⇑(indicator R B hBc hBo) = B.indicator (1 : Quiver.Total C → R) := rfl

/-- Pointwise evaluation of `SteinbergAlgebra.indicator`. -/
theorem indicator_apply (B : Set (Quiver.Total C)) (hBc : IsCompact B)
    (hBo : CategoryTheory.IsOpenBisection B) (γ : Quiver.Total C) :
    indicator R B hBc hBo γ = B.indicator (1 : Quiver.Total C → R) γ := rfl

/-- `SteinbergAlgebra.indicator` evaluates to `1` on arrows in `B`. -/
theorem indicator_of_mem {B : Set (Quiver.Total C)} {hBc : IsCompact B}
    {hBo : CategoryTheory.IsOpenBisection B} {γ : Quiver.Total C} (hγ : γ ∈ B) :
    indicator R B hBc hBo γ = 1 := Set.indicator_of_mem hγ 1

/-- `SteinbergAlgebra.indicator` evaluates to `0` on arrows outside `B`. -/
theorem indicator_of_notMem {B : Set (Quiver.Total C)} {hBc : IsCompact B}
    {hBo : CategoryTheory.IsOpenBisection B} {γ : Quiver.Total C} (hγ : γ ∉ B) :
    indicator R B hBc hBo γ = 0 := Set.indicator_of_notMem hγ 1

/-- The characteristic element of the empty bisection is `0`. -/
@[simp]
theorem indicator_empty (hBc : IsCompact (∅ : Set (Quiver.Total C)))
    (hBo : CategoryTheory.IsOpenBisection (∅ : Set (Quiver.Total C))) :
    indicator R (∅ : Set (Quiver.Total C)) hBc hBo = 0 := by ext γ; simp

/-- Structural induction principle for `SteinbergAlgebra R C` along `0`, compact open bisection
indicators, addition, and `R`-scalar multiplication. -/
theorem induction_on {p : SteinbergAlgebra R C → Prop} (f : SteinbergAlgebra R C)
    (zero : p 0)
    (indicator : ∀ (B : Set (Quiver.Total C)) (hBc : IsCompact B)
      (hBo : CategoryTheory.IsOpenBisection B), p (SteinbergAlgebra.indicator R B hBc hBo))
    (add : ∀ f g : SteinbergAlgebra R C, p f → p g → p (f + g))
    (smul : ∀ (r : R) (f : SteinbergAlgebra R C), p f → p (r • f)) : p f := by
  have hspan : ∀ g ∈ steinbergSubmodule R C,
      ∃ hg : g ∈ steinbergSubmodule R C, p ⟨g, hg⟩ := fun g hg ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨B, hBc, hBo, rfl⟩
      exact ⟨indicator_mem_steinbergSubmodule R hBc hBo, indicator B hBc hBo⟩
    · exact ⟨(steinbergSubmodule R C).zero_mem, zero⟩
    · rintro g₁ g₂ - - ⟨hg₁, hp₁⟩ ⟨hg₂, hp₂⟩
      exact ⟨(steinbergSubmodule R C).add_mem hg₁ hg₂, add ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hp₁ hp₂⟩
    · rintro r g₁ - ⟨hg₁, hp₁⟩
      exact ⟨(steinbergSubmodule R C).smul_mem r hg₁, smul r ⟨g₁, hg₁⟩ hp₁⟩
  exact (hspan f.toFun f.mem_steinbergSubmodule').2

private theorem sum_attach_indicator_subset [DecidableEq (Set (Quiver.Total C))]
    {F G : Finset (Set (Quiver.Total C))} (hsub : F ⊆ G)
    (hF : ∀ B ∈ F, IsCompact B ∧ CategoryTheory.IsOpenBisection B)
    (hG : ∀ B ∈ G, IsCompact B ∧ CategoryTheory.IsOpenBisection B)
    (c : Set (Quiver.Total C) → R) :
    (∑ B ∈ G.attach, (if B.1 ∈ F then c B.1 else 0) •
        indicator R B.1 (hG B.1 B.2).1 (hG B.1 B.2).2) =
      ∑ B ∈ F.attach, c B.1 • indicator R B.1 (hF B.1 B.2).1 (hF B.1 B.2).2 := by
  ext γ; simp only [sum_apply, smul_apply, coe_indicator]
  rw [Finset.sum_attach G (fun B ↦
      (if B ∈ F then c B else 0) • B.indicator (1 : Quiver.Total C → R) γ),
    Finset.sum_attach F (fun B ↦ c B • B.indicator (1 : Quiver.Total C → R) γ)]
  refine (Finset.sum_subset hsub fun B _ hBF ↦ by simp [hBF]).symm.trans ?_
  exact Finset.sum_congr rfl fun B hBF ↦ by simp [hBF]

/-- Every element of `SteinbergAlgebra R C` can be written as a finite `R`-linear combination of
compact open bisection indicators. -/
theorem exists_finset_sum_indicator (f : SteinbergAlgebra R C) :
    ∃ F : Finset (Set (Quiver.Total C)),
      ∃ hF : ∀ B ∈ F, IsCompact B ∧ CategoryTheory.IsOpenBisection B,
        ∃ c : Set (Quiver.Total C) → R,
          f = ∑ B ∈ F.attach, c B.1 • indicator R B.1 (hF B.1 B.2).1 (hF B.1 B.2).2 := by
  classical
  refine f.induction_on (p := fun f ↦ ∃ F : Finset (Set (Quiver.Total C)),
      ∃ hF : ∀ B ∈ F, IsCompact B ∧ CategoryTheory.IsOpenBisection B,
        ∃ c : Set (Quiver.Total C) → R,
          f = ∑ B ∈ F.attach, c B.1 • indicator R B.1 (hF B.1 B.2).1 (hF B.1 B.2).2) ?_ ?_ ?_ ?_
  · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, 0, by simp⟩
  · intro B hBc hBo
    refine ⟨{B}, fun _ hB' ↦ Finset.mem_singleton.mp hB' ▸ ⟨hBc, hBo⟩, fun _ ↦ 1, ?_⟩
    ext γ
    simp [Finset.sum_attach ({B} : Finset _) (fun A ↦ A.indicator (1 : Quiver.Total C → R) γ)]
  · rintro f₁ f₂ ⟨F₁, hF₁, c₁, rfl⟩ ⟨F₂, hF₂, c₂, rfl⟩
    let hU : ∀ B ∈ F₁ ∪ F₂, IsCompact B ∧ CategoryTheory.IsOpenBisection B :=
      fun B hB ↦ (Finset.mem_union.mp hB).elim (hF₁ B) (hF₂ B)
    refine ⟨F₁ ∪ F₂, hU,
      fun B ↦ (if B ∈ F₁ then c₁ B else 0) + (if B ∈ F₂ then c₂ B else 0), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib,
      sum_attach_indicator_subset Finset.subset_union_left hF₁ hU c₁,
      sum_attach_indicator_subset Finset.subset_union_right hF₂ hU c₂]
  · rintro r f₁ ⟨F₁, hF₁, c₁, rfl⟩
    refine ⟨F₁, hF₁, fun B ↦ r * c₁ B, ?_⟩
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun B _ ↦ (mul_smul r _ _).symm

/-- For every `f : SteinbergAlgebra R C` and every object `x : C`, the target fiber of the support
of `f` over `x` is finite. -/
theorem finite_right_fiber_support (f : SteinbergAlgebra R C) (x : C) :
    {η : Quiver.Total C | η.right = x ∧ f η ≠ 0}.Finite := by
  refine f.induction_on (p := fun f ↦ {η : Quiver.Total C | η.right = x ∧ f η ≠ 0}.Finite)
    (by simp) ?_ ?_ ?_
  · intro B _ hBo
    refine Set.Subsingleton.finite fun η₁ h₁ η₂ h₂ ↦ hBo.injOn_right
      (by by_contra h; exact h₁.2 (indicator_of_notMem h))
      (by by_contra h; exact h₂.2 (indicator_of_notMem h)) (h₁.1.trans h₂.1.symm)
  · intro f₁ f₂ hf₁ hf₂
    refine (hf₁.union hf₂).subset fun η ⟨hηr, hηne⟩ ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, Classical.not_not] at hnot
    exact hηne (by simp [hnot.1 hηr, hnot.2 hηr])
  · intro r f₁ hf₁
    exact hf₁.subset fun η ⟨hηr, hηne⟩ ↦ ⟨hηr, fun h0 ↦ hηne (by simp [h0])⟩

/-- For every `f : SteinbergAlgebra R C` and every object `x : C`, the source fiber of the support
of `f` over `x` is finite. -/
theorem finite_left_fiber_support (f : SteinbergAlgebra R C) (x : C) :
    {η : Quiver.Total C | η.left = x ∧ f η ≠ 0}.Finite := by
  refine f.induction_on (p := fun f ↦ {η : Quiver.Total C | η.left = x ∧ f η ≠ 0}.Finite)
    (by simp) ?_ ?_ ?_
  · intro B _ hBo
    refine Set.Subsingleton.finite fun η₁ h₁ η₂ h₂ ↦ hBo.injOn_left
      (by by_contra h; exact h₁.2 (indicator_of_notMem h))
      (by by_contra h; exact h₂.2 (indicator_of_notMem h)) (h₁.1.trans h₂.1.symm)
  · intro f₁ f₂ hf₁ hf₂
    refine (hf₁.union hf₂).subset fun η ⟨hηl, hηne⟩ ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, Classical.not_not] at hnot
    exact hηne (by simp [hnot.1 hηl, hnot.2 hηl])
  · intro r f₁ hf₁
    exact hf₁.subset fun η ⟨hηl, hηne⟩ ↦ ⟨hηl, fun h0 ↦ hηne (by simp [h0])⟩

end QuiverModule

/-! ### Convolution Product and Non-Unital Algebra Structure -/

section Convolution

section RawConvAlgebraic

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C]

private noncomputable def rawConv (f g : Quiver.Total C → R) (γ : Quiver.Total C) : R :=
  ∑ᶠ (η : {η : Quiver.Total C // η.right = γ.right}),
    f η.1 * g (γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm)

omit [IsGroupoid C] in
private theorem rawConv_fiber_finite {f : Quiver.Total C → R}
    (hf : ∀ x : C, {η : Quiver.Total C | η.right = x ∧ f η ≠ 0}.Finite)
    (γ : Quiver.Total C) :
    {η : {η : Quiver.Total C // η.right = γ.right} | f η.1 ≠ 0}.Finite :=
  ((hf γ.right).preimage Subtype.val_injective.injOn).subset fun η hη ↦ ⟨η.2, hη⟩

private theorem rawConv_eq_sum_of_subset {f g : Quiver.Total C → R} {γ : Quiver.Total C}
    {F : Finset {η : Quiver.Total C // η.right = γ.right}}
    (hF : ∀ η : {η : Quiver.Total C // η.right = γ.right}, f η.1 ≠ 0 → η ∈ F) :
    rawConv f g γ =
      ∑ η ∈ F, f η.1 * g (γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm) :=
  finsum_eq_sum_of_support_subset _ fun η hη ↦ hF η fun hf0 ↦ hη (by simp [hf0])

private theorem rawConv_zero_left (g : Quiver.Total C → R) : rawConv 0 g = 0 := by
  funext γ; simp [rawConv]

private theorem rawConv_zero_right (f : Quiver.Total C → R) : rawConv f 0 = 0 := by
  funext γ; simp [rawConv]

private theorem rawConv_add_left {f₁ f₂ : Quiver.Total C → R}
    (hf₁ : ∀ x : C, {η : Quiver.Total C | η.right = x ∧ f₁ η ≠ 0}.Finite)
    (hf₂ : ∀ x : C, {η : Quiver.Total C | η.right = x ∧ f₂ η ≠ 0}.Finite)
    (g : Quiver.Total C → R) :
    rawConv (f₁ + f₂) g = rawConv f₁ g + rawConv f₂ g := by
  classical
  funext γ
  let hU := (rawConv_fiber_finite hf₁ γ).union (rawConv_fiber_finite hf₂ γ)
  have h₁ : ∀ η : {η : Quiver.Total C // η.right = γ.right}, f₁ η.1 ≠ 0 → η ∈ hU.toFinset :=
    fun _ h ↦ hU.mem_toFinset.mpr (Or.inl h)
  have h₂ : ∀ η : {η : Quiver.Total C // η.right = γ.right}, f₂ η.1 ≠ 0 → η ∈ hU.toFinset :=
    fun _ h ↦ hU.mem_toFinset.mpr (Or.inr h)
  have h₁₂ : ∀ η : {η : Quiver.Total C // η.right = γ.right},
      (f₁ + f₂) η.1 ≠ 0 → η ∈ hU.toFinset := fun η h ↦ by
    by_contra hnot
    exact h (by simp [show f₁ η.1 = 0 by by_contra hne; exact hnot (h₁ η hne),
      show f₂ η.1 = 0 by by_contra hne; exact hnot (h₂ η hne)])
  change rawConv (f₁ + f₂) g γ = rawConv f₁ g γ + rawConv f₂ g γ
  rw [rawConv_eq_sum_of_subset h₁₂, rawConv_eq_sum_of_subset h₁, rawConv_eq_sum_of_subset h₂,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ ↦ add_mul (f₁ η.1) (f₂ η.1) _

private theorem rawConv_smul_left (r : R) {f : Quiver.Total C → R}
    (hf : ∀ x : C, {η : Quiver.Total C | η.right = x ∧ f η ≠ 0}.Finite)
    (g : Quiver.Total C → R) : rawConv (r • f) g = r • rawConv f g := by
  classical
  funext γ
  have h₁ : ∀ η : {η : Quiver.Total C // η.right = γ.right},
      f η.1 ≠ 0 → η ∈ (rawConv_fiber_finite hf γ).toFinset :=
    fun _ h ↦ (rawConv_fiber_finite hf γ).mem_toFinset.mpr h
  have hr : ∀ η : {η : Quiver.Total C // η.right = γ.right},
      (r • f) η.1 ≠ 0 → η ∈ (rawConv_fiber_finite hf γ).toFinset :=
    fun η h ↦ h₁ η fun hf0 ↦ h (by simp [hf0])
  change rawConv (r • f) g γ = r * rawConv f g γ
  rw [rawConv_eq_sum_of_subset hr, rawConv_eq_sum_of_subset h₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ ↦ mul_assoc r (f η.1) _

private theorem rawConv_add_right {f : Quiver.Total C → R}
    (hf : ∀ x : C, {η : Quiver.Total C | η.right = x ∧ f η ≠ 0}.Finite)
    (g₁ g₂ : Quiver.Total C → R) : rawConv f (g₁ + g₂) = rawConv f g₁ + rawConv f g₂ := by
  classical
  funext γ
  have h₁ : ∀ η : {η : Quiver.Total C // η.right = γ.right},
      f η.1 ≠ 0 → η ∈ (rawConv_fiber_finite hf γ).toFinset :=
    fun _ h ↦ (rawConv_fiber_finite hf γ).mem_toFinset.mpr h
  change rawConv f (g₁ + g₂) γ = rawConv f g₁ γ + rawConv f g₂ γ
  rw [rawConv_eq_sum_of_subset h₁, rawConv_eq_sum_of_subset h₁, rawConv_eq_sum_of_subset h₁,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ ↦ mul_add (f η.1) _ _

private theorem rawConv_smul_right (r : R) {f : Quiver.Total C → R}
    (hf : ∀ x : C, {η : Quiver.Total C | η.right = x ∧ f η ≠ 0}.Finite)
    (g : Quiver.Total C → R) : rawConv f (r • g) = r • rawConv f g := by
  classical
  funext γ
  have h₁ : ∀ η : {η : Quiver.Total C // η.right = γ.right},
      f η.1 ≠ 0 → η ∈ (rawConv_fiber_finite hf γ).toFinset :=
    fun _ h ↦ (rawConv_fiber_finite hf γ).mem_toFinset.mpr h
  change rawConv f (r • g) γ = r * rawConv f g γ
  rw [rawConv_eq_sum_of_subset h₁, rawConv_eq_sum_of_subset h₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun η _ ↦ mul_left_comm (f η.1) r _

end RawConvAlgebraic

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

private theorem rawConv_indicator_indicator {U V : Set (Quiver.Total C)}
    (hUo : CategoryTheory.IsOpenBisection U) :
    rawConv (U.indicator (1 : Quiver.Total C → R)) (V.indicator (1 : Quiver.Total C → R)) =
      (CategoryTheory.bisectionMul U V).indicator (1 : Quiver.Total C → R) := by
  classical
  funext γ
  by_cases hγ : γ ∈ CategoryTheory.bisectionMul U V
  · rw [Set.indicator_of_mem hγ, Pi.one_apply]
    obtain ⟨u, hu, v, hv, hvu, rfl⟩ := hγ
    have hur : u.right = (v.comp u hvu).right := (Quiver.Total.comp_right v u hvu).symm
    let η₀ : {η : Quiver.Total C // η.right = (v.comp u hvu).right} := ⟨u, hur⟩
    rw [rawConv, finsum_eq_single _ η₀]
    · rw [total_comp_comp_inv v u hvu hur.symm,
        Set.indicator_of_mem hu, Set.indicator_of_mem hv, Pi.one_apply, Pi.one_apply, mul_one]
    · intro η hηne
      have hηU : η.1 ∉ U := fun hηU ↦
        hηne (Subtype.ext (hUo.injOn_right hηU hu (η.2.trans hur.symm)))
      rw [Set.indicator_of_notMem hηU, zero_mul]
  · rw [Set.indicator_of_notMem hγ, rawConv]
    refine finsum_eq_zero_of_forall_eq_zero fun η ↦ ?_
    by_cases hηU : η.1 ∈ U
    · let v := γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm
      have hv_r : v.right = η.1.left := Quiver.Total.comp_right _ _ _
      have hvV : v ∉ V := fun hvV ↦
        hγ ⟨η.1, hηU, v, hvV, hv_r, total_comp_inv_comp_right γ η.1 η.2.symm hv_r⟩
      rw [Set.indicator_of_notMem hvV, mul_zero]
    · rw [Set.indicator_of_notMem hηU, zero_mul]

variable [T2Space C] [TauCeti.IsTopologicalGroupoid C]

private theorem rawConv_mem_steinbergSubmodule (f g : SteinbergAlgebra R C) :
    rawConv f g ∈ steinbergSubmodule R C := by
  refine f.induction_on (p := fun f ↦ rawConv f g ∈ steinbergSubmodule R C) ?_ ?_ ?_ ?_
  · change rawConv 0 g ∈ _; rw [rawConv_zero_left]; exact (steinbergSubmodule R C).zero_mem
  · intro U hUc hUo
    refine g.induction_on
      (p := fun g ↦ rawConv (indicator R U hUc hUo) g ∈ steinbergSubmodule R C) ?_ ?_ ?_ ?_
    · change rawConv _ 0 ∈ _; rw [rawConv_zero_right]; exact (steinbergSubmodule R C).zero_mem
    · intro V hVc hVo
      rw [coe_indicator, coe_indicator, rawConv_indicator_indicator hUo]
      exact indicator_mem_steinbergSubmodule R (IsCompact.bisectionMul hUc hVc)
        (hUo.bisectionMul hVo)
    · intro g₁ g₂ hg₁ hg₂
      have hadd : ⇑(g₁ + g₂) = ⇑g₁ + ⇑g₂ := rfl
      rw [hadd, rawConv_add_right (indicator R U hUc hUo).finite_right_fiber_support]
      exact (steinbergSubmodule R C).add_mem hg₁ hg₂
    · intro r g₁ hg₁
      have hsmul : ⇑(r • g₁) = r • ⇑g₁ := rfl
      rw [hsmul, rawConv_smul_right r (indicator R U hUc hUo).finite_right_fiber_support]
      exact (steinbergSubmodule R C).smul_mem r hg₁
  · intro f₁ f₂ hf₁ hf₂
    have hadd : ⇑(f₁ + f₂) = ⇑f₁ + ⇑f₂ := rfl
    rw [hadd, rawConv_add_left f₁.finite_right_fiber_support f₂.finite_right_fiber_support]
    exact (steinbergSubmodule R C).add_mem hf₁ hf₂
  · intro r f₁ hf₁
    have hsmul : ⇑(r • f₁) = r • ⇑f₁ := rfl
    rw [hsmul, rawConv_smul_left r f₁.finite_right_fiber_support]
    exact (steinbergSubmodule R C).smul_mem r hf₁

/-- Convolution multiplication on `SteinbergAlgebra R C`. -/
noncomputable instance instMul : Mul (SteinbergAlgebra R C) where
  mul f g :=
    ⟨fun γ ↦ ∑ᶠ (η : {η : Quiver.Total C // η.right = γ.right}),
        f η.1 * g (γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm),
      by exact rawConv_mem_steinbergSubmodule f g⟩

/-- Pointwise convolution formula for `(f * g) γ` over the target fiber `η.right = γ.right`. -/
theorem mul_apply (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f * g) γ =
      ∑ᶠ (η : {η : Quiver.Total C // η.right = γ.right}),
        f η.1 * g (γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩ η.2.symm) := rfl

/-- Finite-sum formula for `(f * g) γ` over the finite target-fiber support of `f` at `γ.right`. -/
theorem mul_apply_eq_sum (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f * g) γ =
      ∑ η ∈ (f.finite_right_fiber_support γ.right).toFinset.attach,
        f η.1 * g (γ.comp ⟨η.1.right, η.1.left, inv η.1.hom⟩
          ((f.finite_right_fiber_support γ.right).mem_toFinset.mp η.2).1.symm) := by
  classical
  let hfin := f.finite_right_fiber_support γ.right
  let e : {η : Quiver.Total C // η ∈ hfin.toFinset} →
      {η : Quiver.Total C // η.right = γ.right} :=
    fun η ↦ ⟨η.1, (hfin.mem_toFinset.mp η.2).1⟩
  have he_inj : Function.Injective e := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : {η : Quiver.Total C // η.right = γ.right} → _) h)
  have hsub : ∀ η : {η : Quiver.Total C // η.right = γ.right},
      f η.1 ≠ 0 → η ∈ hfin.toFinset.attach.image e :=
    fun η hη ↦ Finset.mem_image.mpr
      ⟨⟨η.1, hfin.mem_toFinset.mpr ⟨η.2, hη⟩⟩, Finset.mem_attach _ _, rfl⟩
  exact (rawConv_eq_sum_of_subset (g := g) hsub).trans
    (Finset.sum_image fun _ _ _ _ h ↦ he_inj h)

/-- Convolution of two compact open bisection indicators equals the indicator of their groupoid
product `PaperLib.CategoryTheory.bisectionMul U V`. -/
@[simp]
theorem indicator_mul_indicator (U V : Set (Quiver.Total C))
    (hUc : IsCompact U) (hUo : CategoryTheory.IsOpenBisection U)
    (hVc : IsCompact V) (hVo : CategoryTheory.IsOpenBisection V) :
    indicator R U hUc hUo * indicator R V hVc hVo =
      indicator R (CategoryTheory.bisectionMul U V)
        (IsCompact.bisectionMul hUc hVc) (hUo.bisectionMul hVo) := by
  ext γ; exact congrFun (rawConv_indicator_indicator (R := R) (V := V) hUo) γ

/-- Convolution of indicators of compact open bisections contained in `unitArrowSet C` is the
indicator of their intersection `U ∩ V`. -/
theorem indicator_mul_indicator_of_subset_unitArrowSet {U V : Set (Quiver.Total C)}
    (hU : U ⊆ CategoryTheory.unitArrowSet C) (hV : V ⊆ CategoryTheory.unitArrowSet C)
    (hUc : IsCompact U) (hUo : CategoryTheory.IsOpenBisection U)
    (hVc : IsCompact V) (hVo : CategoryTheory.IsOpenBisection V) :
    indicator R U hUc hUo * indicator R V hVc hVo =
      indicator R (U ∩ V)
        (CategoryTheory.bisectionMul_eq_inter_of_subset_unitArrowSet hU hV ▸
          IsCompact.bisectionMul hUc hVc)
        (CategoryTheory.bisectionMul_eq_inter_of_subset_unitArrowSet hU hV ▸
          hUo.bisectionMul hVo) := by
  rw [indicator_mul_indicator]; ext γ
  simp [CategoryTheory.bisectionMul_eq_inter_of_subset_unitArrowSet hU hV]

private theorem zero_mul_steinberg (g : SteinbergAlgebra R C) : 0 * g = 0 := by
  ext γ; exact congrFun (rawConv_zero_left g) γ

private theorem mul_zero_steinberg (f : SteinbergAlgebra R C) : f * 0 = 0 := by
  ext γ; exact congrFun (rawConv_zero_right f) γ

private theorem add_mul_steinberg (f₁ f₂ g : SteinbergAlgebra R C) :
    (f₁ + f₂) * g = f₁ * g + f₂ * g := by
  ext γ
  exact congrFun (rawConv_add_left f₁.finite_right_fiber_support f₂.finite_right_fiber_support g) γ

private theorem mul_add_steinberg (f g₁ g₂ : SteinbergAlgebra R C) :
    f * (g₁ + g₂) = f * g₁ + f * g₂ := by
  ext γ; exact congrFun (rawConv_add_right f.finite_right_fiber_support g₁ g₂) γ

private theorem smul_mul_steinberg (r : R) (f g : SteinbergAlgebra R C) :
    (r • f) * g = r • (f * g) := by
  ext γ; exact congrFun (rawConv_smul_left r f.finite_right_fiber_support g) γ

private theorem mul_smul_steinberg (r : R) (f g : SteinbergAlgebra R C) :
    f * (r • g) = r • (f * g) := by
  ext γ; exact congrFun (rawConv_smul_right r f.finite_right_fiber_support g) γ

private theorem mul_assoc_steinberg (f g k : SteinbergAlgebra R C) :
    f * g * k = f * (g * k) := by
  refine f.induction_on (p := fun f ↦ f * g * k = f * (g * k)) (by simp [zero_mul_steinberg])
    ?_ (fun _ _ h₁ h₂ ↦ by simp [add_mul_steinberg, h₁, h₂])
    (fun _ _ h₁ ↦ by simp [smul_mul_steinberg, h₁])
  intro U hUc hUo
  refine g.induction_on
    (p := fun g ↦ indicator R U hUc hUo * g * k = indicator R U hUc hUo * (g * k))
    (by simp [mul_zero_steinberg, zero_mul_steinberg]) ?_
    (fun _ _ h₁ h₂ ↦ by simp [mul_add_steinberg, add_mul_steinberg, h₁, h₂])
    (fun _ _ h₁ ↦ by simp [mul_smul_steinberg, smul_mul_steinberg, h₁])
  intro V hVc hVo
  refine k.induction_on
    (p := fun k ↦ indicator R U hUc hUo * indicator R V hVc hVo * k =
      indicator R U hUc hUo * (indicator R V hVc hVo * k))
    (by simp [mul_zero_steinberg])
    (fun W hWc hWo ↦ by
      simp only [indicator_mul_indicator]; ext γ; simp [CategoryTheory.bisectionMul_assoc])
    (fun k₁ k₂ h₁ h₂ ↦ by rw [mul_add_steinberg, mul_add_steinberg, mul_add_steinberg, h₁, h₂])
    (fun r k₁ h₁ ↦ by rw [mul_smul_steinberg, mul_smul_steinberg, mul_smul_steinberg, h₁])

/-- Associative non-unital ring structure on `SteinbergAlgebra R C` under convolution. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (SteinbergAlgebra R C) :=
  { instAddCommGroup with
    mul := (· * ·)
    left_distrib := by exact mul_add_steinberg
    right_distrib := by exact add_mul_steinberg
    zero_mul := by exact zero_mul_steinberg
    mul_zero := by exact mul_zero_steinberg
    mul_assoc := by exact mul_assoc_steinberg }

/-- `R`-scalars commute with right convolution in `SteinbergAlgebra R C`. -/
instance instSMulCommClass :
    SMulCommClass R (SteinbergAlgebra R C) (SteinbergAlgebra R C) where
  smul_comm r f g := by exact (mul_smul_steinberg r f g).symm

/-- `R`-scalars associate with left convolution in `SteinbergAlgebra R C`. -/
instance instIsScalarTower :
    IsScalarTower R (SteinbergAlgebra R C) (SteinbergAlgebra R C) where
  smul_assoc r f g := by exact smul_mul_steinberg r f g

private theorem mul_comm_steinberg [CategoryTheory.IsCommutativeArrows C]
    (f g : SteinbergAlgebra R C) : f * g = g * f := by
  refine f.induction_on (p := fun f ↦ f * g = g * f) (by simp) ?_
    (fun _ _ h₁ h₂ ↦ by simp [add_mul, mul_add, h₁, h₂])
    (fun _ _ h₁ ↦ by simp [smul_mul_assoc, mul_smul_comm, h₁])
  intro U hUc hUo
  refine g.induction_on
    (p := fun g ↦ indicator R U hUc hUo * g = g * indicator R U hUc hUo) (by simp)
    (fun V hVc hVo ↦ by
      simp only [indicator_mul_indicator]; ext γ; simp [CategoryTheory.bisectionMul_comm])
    (fun _ _ h₁ h₂ ↦ by simp [mul_add, add_mul, h₁, h₂])
    (fun _ _ h₁ ↦ by simp [mul_smul_comm, smul_mul_assoc, h₁])

/-- Commutative non-unital ring structure on `SteinbergAlgebra R C` when arrows commute. -/
noncomputable instance instNonUnitalCommRing [CategoryTheory.IsCommutativeArrows C] :
    NonUnitalCommRing (SteinbergAlgebra R C) :=
  { instNonUnitalRing with mul_comm := by exact mul_comm_steinberg }

end Convolution

/-! ### Unital, Commutative, and Algebra Structures over Compact Unit Spaces -/

section UnitalAndNontrivial

variable {R C : Type*} [CommRing R] [Category C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [CategoryTheory.IsAmpleGroupoid C]

variable [CompactSpace C]

/-- Over a nontrivial coefficient ring `R` and a nonempty ample groupoid `C` with compact object
space, the Steinberg algebra `SteinbergAlgebra R C` is nontrivial. -/
instance instNontrivial [Nontrivial R] [Nonempty C] :
    Nontrivial (SteinbergAlgebra R C) := by
  obtain ⟨x⟩ := ‹Nonempty C›
  have hx : (⟨x, x, 𝟙 x⟩ : Quiver.Total C) ∈ CategoryTheory.unitArrowSet C := ⟨x, rfl⟩
  refine ⟨⟨indicator R (CategoryTheory.unitArrowSet C)
    CategoryTheory.IsAmpleGroupoid.isCompact_unitArrowSet
    CategoryTheory.IsAmpleGroupoid.isOpenBisection_unitArrowSet,
    0, fun h ↦ one_ne_zero (α := R) ?_⟩⟩
  simpa [indicator_of_mem hx] using DFunLike.congr_fun h ⟨x, x, 𝟙 x⟩

/-- Multiplicative identity `1 : SteinbergAlgebra R C` over a compact unit space `C`. -/
noncomputable instance instOne : One (SteinbergAlgebra R C) where
  one := indicator R (CategoryTheory.unitArrowSet C)
    CategoryTheory.IsAmpleGroupoid.isCompact_unitArrowSet
    CategoryTheory.IsAmpleGroupoid.isOpenBisection_unitArrowSet

/-- Definitional unfolding of `1 : SteinbergAlgebra R C` as the indicator of `unitArrowSet C`. -/
theorem one_def :
    (1 : SteinbergAlgebra R C) =
      indicator R (CategoryTheory.unitArrowSet C)
        CategoryTheory.IsAmpleGroupoid.isCompact_unitArrowSet
        CategoryTheory.IsAmpleGroupoid.isOpenBisection_unitArrowSet := rfl

/-- Evaluation of `1 : SteinbergAlgebra R C` at a total arrow. -/
theorem one_apply (γ : Quiver.Total C) :
    (1 : SteinbergAlgebra R C) γ =
      (CategoryTheory.unitArrowSet C).indicator (1 : Quiver.Total C → R) γ := rfl

variable [T2Space C]

private theorem one_mul_steinberg (f : SteinbergAlgebra R C) : 1 * f = f := by
  refine f.induction_on (p := fun f ↦ 1 * f = f) (by simp)
    (fun B hBc hBo ↦ by rw [one_def, indicator_mul_indicator]; ext γ; simp)
    (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂])
    (fun _ _ h₁ ↦ by simp [mul_smul_comm, h₁])

private theorem mul_one_steinberg (f : SteinbergAlgebra R C) : f * 1 = f := by
  refine f.induction_on (p := fun f ↦ f * 1 = f) (by simp)
    (fun B hBc hBo ↦ by rw [one_def, indicator_mul_indicator]; ext γ; simp)
    (fun _ _ h₁ h₂ ↦ by simp [add_mul, h₁, h₂])
    (fun _ _ h₁ ↦ by simp [smul_mul_assoc, h₁])

/-- Unital associative ring structure on `SteinbergAlgebra R C` when `C` is compact. -/
noncomputable instance instRing : Ring (SteinbergAlgebra R C) :=
  { instNonUnitalRing, instOne with
    one_mul := by exact one_mul_steinberg
    mul_one := by exact mul_one_steinberg }

/-- Associative unital `R`-algebra structure on `SteinbergAlgebra R C` when `C` is compact. -/
noncomputable instance instAlgebra : _root_.Algebra R (SteinbergAlgebra R C) :=
  _root_.Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Evaluation of `algebraMap R (SteinbergAlgebra R C) r` at a total arrow `γ`. -/
theorem algebraMap_apply (r : R) (γ : Quiver.Total C) :
    algebraMap R (SteinbergAlgebra R C) r γ =
      (CategoryTheory.unitArrowSet C).indicator (fun _ ↦ r) γ := by
  change (r • (1 : SteinbergAlgebra R C)) γ = _
  rw [smul_apply, one_apply]
  by_cases hγ : γ ∈ CategoryTheory.unitArrowSet C <;> simp [hγ]

/-- Commutative unital ring structure on `SteinbergAlgebra R C` when `C` is compact and arrows
commute. -/
noncomputable instance instCommRing [CategoryTheory.IsCommutativeArrows C] :
    CommRing (SteinbergAlgebra R C) :=
  { instRing with mul_comm := by exact mul_comm_steinberg }

end UnitalAndNontrivial

/-! ### Concrete Group-Algebra Witness on `SingleObj (Multiplicative (ZMod 2))` -/

section ConcreteModel

/-- On the discrete two-element group `Multiplicative (ZMod 2)` viewed as a one-object ample
groupoid over `ℤ`, the generator-arrow indicator `e_g` in
`SteinbergAlgebra ℤ (SingleObj (Multiplicative (ZMod 2)))` is distinct from both `0` and `1` and
satisfies `e_g * e_g = 1`. -/
theorem exists_involution_generator_singleObj_zmod_two :
    ∃ e : SteinbergAlgebra ℤ (SingleObj (Multiplicative (ZMod 2))),
      e ≠ 0 ∧ e ≠ 1 ∧ e * e = 1 := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let a : Quiver.Total (SingleObj (Multiplicative (ZMod 2))) :=
    ⟨SingleObj.star _, SingleObj.star _, g⟩
  let a₀ : Quiver.Total (SingleObj (Multiplicative (ZMod 2))) :=
    ⟨SingleObj.star _, SingleObj.star _, 𝟙 _⟩
  have hga₀ : a ≠ a₀ := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective (congrArg Quiver.Total.hom h))
  let e : SteinbergAlgebra ℤ (SingleObj (Multiplicative (ZMod 2))) :=
    indicator ℤ {a} isCompact_singleton (CategoryTheory.isOpenBisection_singleton_singleObj a)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro he0
    refine one_ne_zero (α := ℤ) ?_
    simpa [e, indicator_of_mem (Set.mem_singleton a)] using DFunLike.congr_fun he0 a
  · intro he1
    have ha₀_mem : a₀ ∈ CategoryTheory.unitArrowSet (SingleObj (Multiplicative (ZMod 2))) :=
      ⟨SingleObj.star _, rfl⟩
    have h01 := DFunLike.congr_fun he1 a₀
    rw [indicator_of_notMem (Set.mem_singleton_iff.not.mpr hga₀.symm),
      one_apply, Set.indicator_of_mem ha₀_mem, Pi.one_apply] at h01
    exact zero_ne_one h01
  · dsimp only [e]
    rw [indicator_mul_indicator, one_def]
    have haa : a.comp a rfl = a₀ := by
      have hgg : g * g = 1 := by rw [← ofAdd_add]; decide
      apply (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative (ZMod 2))).injective
      rw [TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
        TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
        TauCeti.OneObjectGroupoid.arrowHomeomorph_apply]
      exact hgg
    have hmul_eq : CategoryTheory.bisectionMul ({a} : Set _) ({a} : Set _) =
        CategoryTheory.unitArrowSet (SingleObj (Multiplicative (ZMod 2))) := by
      ext ξ
      simp only [CategoryTheory.mem_bisectionMul_iff, Set.mem_singleton_iff,
        CategoryTheory.mem_unitArrowSet_iff]
      exact ⟨by rintro ⟨_, rfl, _, rfl, _, rfl⟩; exact ⟨SingleObj.star _, haa.symm⟩,
        by rintro ⟨⟨⟩, rfl⟩; exact ⟨a, rfl, a, rfl, rfl, haa⟩⟩
    ext γ; simp [hmul_eq]

end ConcreteModel

end SteinbergAlgebra

end Algebra

end PaperLib
