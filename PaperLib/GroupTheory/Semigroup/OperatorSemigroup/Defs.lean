module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Operator Semigroups, T-Spaces, Morphisms, and Automorphism Subgroups

This module develops the basic theory of unary operator semigroups `Semigroup.OperatorSemigroup D`
acting on an arbitrary universe-polymorphic domain `D : Type*`, without requiring the identity
map `id : D → D` or nonemptiness of the operator set or subsets:

1. **Operator semigroups and generation (`Semigroup.OperatorSemigroup`)**: subsets of `D → D`
   closed under function composition, equipped with `SetLike`, inclusion `PartialOrder`, the
   induced `Semigroup` structure on `↥T`, and the inductive closure `GeneratedMem` / `generated`.
2. **Spans, `T`-spaces, and quasi-`T`-spaces (`tSpan`, `IsTSpace`, `IsQuasiTSpace`)**: the
   `T`-span `T.tSpan U = {f u | f ∈ T, u ∈ U}`, generated `T`-invariant sets `T.IsTSpace S`
   (`∃ U, T.tSpan U = S`), and `T`-invariant sets `T.IsQuasiTSpace S` (`T.tSpan S ⊆ S`), which
   coincide with `T`-spaces when `id ∈ T` and are closed under intersections and unions.
3. **Morphisms, endomorphism submonoids, and automorphism subgroups (`IsTMorphism`,
   `endSubmonoid`, `permToEndHom`, `autSubgroup`)**: equivariant maps between `T`-spaces, the
   submonoid `T.endSubmonoid hS ≤ Function.End S`, the canonical injective embedding
   `permToEndHom S : Equiv.Perm S →* Function.End S`, and `T.autSubgroup hS ≤ Equiv.Perm S`.
4. **Non-vacuity and sharpness witnesses**: concrete operator semigroups on `ℕ` and `ℤ` without
   `id` separating `IsQuasiTSpace` from `IsTSpace`, exhibiting nontrivial non-invertible
   endomorphisms and nontrivial automorphisms, and showing that the range of a `T`-morphism need
   not be a `T`-space when `id ∉ T`.

All declarations in this module rely only on standard Lean axioms.

## Main declarations

- `Semigroup.OperatorSemigroup`, `Semigroup.OperatorSemigroup.instSetLike`,
  `Semigroup.OperatorSemigroup.instPartialOrder`, `Semigroup.OperatorSemigroup.instSemigroup`,
  `Semigroup.OperatorSemigroup.GeneratedMem`, `Semigroup.OperatorSemigroup.generated`.
- `Semigroup.OperatorSemigroup.tSpan`, `Semigroup.OperatorSemigroup.IsTSpace`,
  `Semigroup.OperatorSemigroup.IsQuasiTSpace`.
- `Semigroup.OperatorSemigroup.IsTMorphism`, `Semigroup.OperatorSemigroup.endSubmonoid`,
  `Semigroup.OperatorSemigroup.permToEndHom`, `Semigroup.OperatorSemigroup.autSubgroup`.
- `Semigroup.OperatorSemigroup.exists_isQuasiTSpace_not_isTSpace`,
  `Semigroup.OperatorSemigroup.exists_nontrivial_endSubmonoid`,
  `Semigroup.OperatorSemigroup.exists_nontrivial_autSubgroup`,
  `Semigroup.OperatorSemigroup.exists_isTMorphism_not_isTSpace_range`.
-/

public section

namespace Semigroup

/-! ### 1. Unary Operator Semigroups and Generated Closure -/

/-- A unary operator semigroup on a domain `D` is a set of self-maps `D → D` closed under
function composition. The operator set may be empty and need not contain `id`. -/
structure OperatorSemigroup (D : Type*) where
  /-- The underlying set of unary operators on `D`. -/
  carrier : Set (D → D)
  /-- Closure under function composition. -/
  comp_mem' : ∀ {f g : D → D}, f ∈ carrier → g ∈ carrier → f ∘ g ∈ carrier

namespace OperatorSemigroup

section Basic

variable {D : Type*}

instance instSetLike : SetLike (OperatorSemigroup D) (D → D) where
  coe := OperatorSemigroup.carrier
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by congr!

instance instPartialOrder : PartialOrder (OperatorSemigroup D) :=
  .ofSetLike (OperatorSemigroup D)

@[simp] theorem mem_carrier {T : OperatorSemigroup D} {f : D → D} :
    f ∈ T.carrier ↔ f ∈ T := by rfl

/-- Coercion of an `OperatorSemigroup D` to `Set (D → D)` equals its `carrier` field. -/
theorem coe_carrier (T : OperatorSemigroup D) : (T : Set (D → D)) = T.carrier := by rfl

@[simp] theorem mem_mk {s : Set (D → D)} {h} {f : D → D} : f ∈ mk s h ↔ f ∈ s := by rfl

@[simp, norm_cast] theorem coe_mk (s : Set (D → D)) (h) :
    (mk s h : Set (D → D)) = s := by rfl

/-- Two operator semigroups are equal iff they contain the same operators. -/
@[ext] theorem ext {T₁ T₂ : OperatorSemigroup D} (h : ∀ f, f ∈ T₁ ↔ f ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Two operator semigroups are equal if their underlying sets are equal. -/
theorem ext' {T₁ T₂ : OperatorSemigroup D} (h : (T₁ : Set (D → D)) = T₂) : T₁ = T₂ :=
  SetLike.ext' h

/-- Inclusion of operator semigroups is inclusion of their carrier sets. -/
theorem le_def {T₁ T₂ : OperatorSemigroup D} : T₁ ≤ T₂ ↔ (T₁ : Set (D → D)) ⊆ T₂ := by
  exact SetLike.coe_subset_coe.symm

/-- An operator semigroup is closed under function composition. -/
theorem comp_mem (T : OperatorSemigroup D) {f g : D → D} (hf : f ∈ T) (hg : g ∈ T) :
    f ∘ g ∈ T := T.comp_mem' hf hg

/-- Coercion to `↥T` carries a `Semigroup` structure under function composition. -/
instance instSemigroup (T : OperatorSemigroup D) : Semigroup ↥T where
  mul f g := ⟨f.1 ∘ g.1, T.comp_mem' f.2 g.2⟩
  mul_assoc _ _ _ := rfl

@[simp, grind =] theorem coe_mul {T : OperatorSemigroup D} (f g : ↥T) :
    ((f * g : ↥T) : D → D) = (f : D → D) ∘ (g : D → D) := by rfl

/-- Pointwise evaluation of multiplication in `↥T`. -/
theorem mul_apply {T : OperatorSemigroup D} (f g : ↥T) (x : D) :
    (f * g : ↥T).1 x = f.1 (g.1 x) := by rfl

end Basic

section Generated

variable {D : Type*}

/-- Inductive membership predicate for the operator semigroup generated by `G : Set (D → D)`. -/
inductive GeneratedMem (G : Set (D → D)) : (D → D) → Prop
  /-- Every generator in `G` lies in the generated operator semigroup. -/
  | basic {f : D → D} (hf : f ∈ G) : GeneratedMem G f
  /-- The generated operator semigroup is closed under function composition. -/
  | comp {f g : D → D} (hf : GeneratedMem G f) (hg : GeneratedMem G g) :
      GeneratedMem G (f ∘ g)

/-- The operator semigroup generated by a set of operators `G : Set (D → D)`. -/
def generated (G : Set (D → D)) : OperatorSemigroup D where
  carrier := {f : D → D | GeneratedMem G f}
  comp_mem' := GeneratedMem.comp

@[simp] theorem generated_carrier (G : Set (D → D)) :
    (generated G).carrier = {f : D → D | GeneratedMem G f} := by rfl

/-- Coercion of `generated G` to `Set (D → D)`. -/
theorem coe_generated (G : Set (D → D)) :
    (generated G : Set (D → D)) = {f : D → D | GeneratedMem G f} := by rfl

/-- Membership in `generated G` is equivalent to inductive derivation `GeneratedMem G`. -/
theorem mem_generated_iff {G : Set (D → D)} {f : D → D} :
    f ∈ generated G ↔ GeneratedMem G f := by rfl

/-- Every generator belongs to the generated operator semigroup. -/
theorem subset_generated (G : Set (D → D)) : G ⊆ generated G :=
  fun _ hf ↦ GeneratedMem.basic hf

/-- A generator `f ∈ G` belongs to `generated G`. -/
theorem mem_generated_of_mem {G : Set (D → D)} {f : D → D} (hf : f ∈ G) : f ∈ generated G :=
  subset_generated G hf

/-- `generated G` is the smallest operator semigroup containing `G`. -/
theorem generated_le {G : Set (D → D)} {T : OperatorSemigroup D} : generated G ≤ T ↔ G ⊆ T := by
  refine ⟨fun h ↦ (subset_generated G).trans h, fun h f hf ↦ ?_⟩
  induction hf with
  | basic hG => exact h hG
  | comp _ _ ihf ihg => exact T.comp_mem ihf ihg

/-- `f ∈ generated G` iff `f` lies in every operator semigroup containing `G`. -/
theorem mem_generated_iff_forall {G : Set (D → D)} {f : D → D} :
    f ∈ generated G ↔ ∀ T : OperatorSemigroup D, G ⊆ T → f ∈ T :=
  ⟨fun hf _ hT ↦ generated_le.mpr hT hf, fun h ↦ h (generated G) (subset_generated G)⟩

/-- `generated G` equals the intersection of all operator semigroups containing `G`. -/
theorem coe_generated_eq_biInter (G : Set (D → D)) :
    (generated G : Set (D → D)) =
      ⋂ T ∈ {T : OperatorSemigroup D | (G : Set (D → D)) ⊆ T}, (T : Set (D → D)) := by
  ext f; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
  exact mem_generated_iff_forall

/-- Generation of operator semigroups is monotone in the generating set. -/
theorem generated_mono {G₁ G₂ : Set (D → D)} (h : G₁ ⊆ G₂) : generated G₁ ≤ generated G₂ :=
  generated_le.mpr (h.trans (subset_generated G₂))

/-- The operator semigroup generated by an operator semigroup `T` equals `T`. -/
@[simp] theorem generated_eq_self (T : OperatorSemigroup D) :
    generated (T : Set (D → D)) = T :=
  le_antisymm (generated_le.mpr Set.Subset.rfl) (subset_generated (T : Set (D → D)))

/-- Induction principle for elements of `generated G`. -/
theorem generated_induction {G : Set (D → D)} {P : (D → D) → Prop}
    (basic : ∀ f ∈ G, P f)
    (comp : ∀ f g, f ∈ generated G → g ∈ generated G → P f → P g → P (f ∘ g))
    {f : D → D} (hf : f ∈ generated G) : P f := by
  induction hf with
  | basic hG => exact basic _ hG
  | comp hf hg ihf ihg => exact comp _ _ hf hg ihf ihg

end Generated

/-! ### 2. T-Spans, T-Spaces, and Quasi-T-Spaces -/

section TSpan

variable {D : Type*}

/-- The `T`-span of a subset `U : Set D` under an operator semigroup `T : OperatorSemigroup D`,
consisting of all points `f u` with `f ∈ T` and `u ∈ U`. -/
def tSpan (T : OperatorSemigroup D) (U : Set D) : Set D :=
  {a : D | ∃ f ∈ T, ∃ u ∈ U, f u = a}

/-- Definitional equation for `OperatorSemigroup.tSpan`. -/
theorem tSpan_def (T : OperatorSemigroup D) (U : Set D) :
    T.tSpan U = {a : D | ∃ f ∈ T, ∃ u ∈ U, f u = a} := by rfl

@[simp, grind =] theorem mem_tSpan_iff {T : OperatorSemigroup D} {U : Set D} {a : D} :
    a ∈ T.tSpan U ↔ ∃ f ∈ T, ∃ u ∈ U, f u = a := by rfl

@[simp] theorem tSpan_empty_set (T : OperatorSemigroup D) : T.tSpan ∅ = ∅ := by ext a; simp

/-- The `T`-span of any subset under an empty operator semigroup is empty. -/
theorem tSpan_empty_carrier {T : OperatorSemigroup D} (hT : (T : Set (D → D)) = ∅)
    (U : Set D) : T.tSpan U = ∅ := by
  ext a; simp only [mem_tSpan_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro f hf; have hmem : f ∈ (T : Set (D → D)) := hf; rw [hT] at hmem; exact False.elim hmem

/-- `T.tSpan` is monotone in the subset `U`. -/
theorem tSpan_mono {T : OperatorSemigroup D} {U V : Set D} (h : U ⊆ V) :
    T.tSpan U ⊆ T.tSpan V := by rintro a ⟨f, hf, u, hu, rfl⟩; exact ⟨f, hf, u, h hu, rfl⟩

/-- `T.tSpan U` is monotone in the operator semigroup `T`. -/
theorem tSpan_mono_left {T₁ T₂ : OperatorSemigroup D} (h : T₁ ≤ T₂) (U : Set D) :
    T₁.tSpan U ⊆ T₂.tSpan U := by rintro a ⟨f, hf, u, hu, rfl⟩; exact ⟨f, h hf, u, hu, rfl⟩

/-- `T.tSpan` commutes with arbitrary indexed unions. -/
theorem tSpan_iUnion {T : OperatorSemigroup D} {ι : Sort*} (U : ι → Set D) :
    T.tSpan (⋃ i, U i) = ⋃ i, T.tSpan (U i) := by
  ext a; simp only [mem_tSpan_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨f, hf, u, ⟨i, hi⟩, rfl⟩; exact ⟨i, f, hf, u, hi, rfl⟩
  · rintro ⟨i, f, hf, u, hi, rfl⟩; exact ⟨f, hf, u, ⟨i, hi⟩, rfl⟩

/-- `T.tSpan` distributes over binary unions. -/
theorem tSpan_union (T : OperatorSemigroup D) (U V : Set D) :
    T.tSpan (U ∪ V) = T.tSpan U ∪ T.tSpan V := by
  ext a; simp only [mem_tSpan_iff, Set.mem_union]
  constructor
  · rintro ⟨f, hf, u, hu | hu, rfl⟩
    · exact Or.inl ⟨f, hf, u, hu, rfl⟩
    · exact Or.inr ⟨f, hf, u, hu, rfl⟩
  · rintro (⟨f, hf, u, hu, rfl⟩ | ⟨f, hf, u, hu, rfl⟩)
    · exact ⟨f, hf, u, Or.inl hu, rfl⟩
    · exact ⟨f, hf, u, Or.inr hu, rfl⟩

/-- The `T`-span of a singleton `{u}` is the orbit `{f u | f ∈ T}`. -/
theorem tSpan_singleton (T : OperatorSemigroup D) (u : D) :
    T.tSpan {u} = {a : D | ∃ f ∈ T, f u = a} := by ext a; simp

/-- Membership in the `T`-span of a singleton `{u}`. -/
theorem mem_tSpan_singleton_iff {T : OperatorSemigroup D} {u a : D} :
    a ∈ T.tSpan {u} ↔ ∃ f ∈ T, f u = a := by simp

/-- When `id ∈ T`, every subset `U` is contained in its `T`-span. -/
theorem subset_tSpan_of_id_mem {T : OperatorSemigroup D} (hid : id ∈ T) (U : Set D) :
    U ⊆ T.tSpan U := fun u hu ↦ ⟨id, hid, u, hu, rfl⟩

/-- Iterated `T`-span is contained in the single `T`-span. -/
theorem tSpan_tSpan_subset (T : OperatorSemigroup D) (U : Set D) :
    T.tSpan (T.tSpan U) ⊆ T.tSpan U := by
  rintro a ⟨f, hf, b, ⟨g, hg, u, hu, rfl⟩, rfl⟩
  exact ⟨f ∘ g, T.comp_mem hf hg, u, hu, rfl⟩

/-- When `id ∈ T`, `T.tSpan` is idempotent. -/
theorem tSpan_tSpan_of_id_mem {T : OperatorSemigroup D} (hid : id ∈ T) (U : Set D) :
    T.tSpan (T.tSpan U) = T.tSpan U :=
  Set.Subset.antisymm (T.tSpan_tSpan_subset U) (T.subset_tSpan_of_id_mem hid (T.tSpan U))

end TSpan

section IsTSpace

variable {D : Type*}

/-- A subset `S : Set D` is a *`T`-space* for an operator semigroup `T` if `S = T.tSpan U` for
some generating subset `U : Set D`. -/
def IsTSpace (T : OperatorSemigroup D) (S : Set D) : Prop := ∃ U : Set D, T.tSpan U = S

/-- Definitional equation for `OperatorSemigroup.IsTSpace`. -/
theorem isTSpace_def (T : OperatorSemigroup D) (S : Set D) :
    T.IsTSpace S = ∃ U : Set D, T.tSpan U = S := by rfl

/-- Characterization of `OperatorSemigroup.IsTSpace`. -/
theorem isTSpace_iff {T : OperatorSemigroup D} {S : Set D} :
    T.IsTSpace S ↔ ∃ U : Set D, T.tSpan U = S := by rfl

@[simp] theorem isTSpace_tSpan (T : OperatorSemigroup D) (U : Set D) : T.IsTSpace (T.tSpan U) :=
  ⟨U, rfl⟩

@[simp] theorem isTSpace_empty (T : OperatorSemigroup D) : T.IsTSpace ∅ :=
  ⟨∅, T.tSpan_empty_set⟩

/-- Every `T`-space is closed under the action of every operator `f ∈ T`. -/
theorem IsTSpace.apply_mem {T : OperatorSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {a : D} (ha : a ∈ S) {f : D → D} (hf : f ∈ T) : f a ∈ S := by
  rcases hS with ⟨U, rfl⟩; exact T.tSpan_tSpan_subset U ⟨f, hf, a, ha, rfl⟩

/-- For any `T`-space `S`, `T.tSpan S ⊆ S`. -/
theorem IsTSpace.tSpan_subset_self {T : OperatorSemigroup D} {S : Set D} (hS : T.IsTSpace S) :
    T.tSpan S ⊆ S := by rintro a ⟨f, hf, u, hu, rfl⟩; exact hS.apply_mem hu hf

/-- The `T`-span of any subset `A ⊆ S` of a `T`-space `S` is a `T`-space contained in `S`. -/
theorem IsTSpace.tSpan_subspace {T : OperatorSemigroup D} {S A : Set D} (hS : T.IsTSpace S)
    (hA : A ⊆ S) : T.IsTSpace (T.tSpan A) ∧ T.tSpan A ⊆ S :=
  ⟨T.isTSpace_tSpan A, (T.tSpan_mono hA).trans hS.tSpan_subset_self⟩

/-- Any indexed union of `T`-spaces is a `T`-space. -/
theorem isTSpace_iUnion {T : OperatorSemigroup D} {ι : Sort*} {S : ι → Set D}
    (h : ∀ i, T.IsTSpace (S i)) : T.IsTSpace (⋃ i, S i) := by
  choose U hU using h; refine ⟨⋃ i, U i, ?_⟩; rw [T.tSpan_iUnion]; exact Set.iUnion_congr hU

/-- The binary union of two `T`-spaces is a `T`-space. -/
theorem isTSpace_union {T : OperatorSemigroup D} {S₁ S₂ : Set D}
    (h₁ : T.IsTSpace S₁) (h₂ : T.IsTSpace S₂) : T.IsTSpace (S₁ ∪ S₂) := by
  rcases h₁ with ⟨U₁, rfl⟩; rcases h₂ with ⟨U₂, rfl⟩; exact ⟨U₁ ∪ U₂, T.tSpan_union U₁ U₂⟩

end IsTSpace

section IsQuasiTSpace

variable {D : Type*}

/-- A subset `S : Set D` is a *quasi-`T`-space* if `T.tSpan S ⊆ S`, i.e., `S` is invariant
under all operators in `T`. -/
def IsQuasiTSpace (T : OperatorSemigroup D) (S : Set D) : Prop := T.tSpan S ⊆ S

/-- Definitional equation for `OperatorSemigroup.IsQuasiTSpace`. -/
theorem isQuasiTSpace_def (T : OperatorSemigroup D) (S : Set D) :
    T.IsQuasiTSpace S = (T.tSpan S ⊆ S) := by rfl

@[simp, grind =] theorem isQuasiTSpace_iff {T : OperatorSemigroup D} {S : Set D} :
    T.IsQuasiTSpace S ↔ ∀ f ∈ T, ∀ a ∈ S, f a ∈ S := by
  refine ⟨fun h f hf a ha ↦ h ⟨f, hf, a, ha, rfl⟩, ?_⟩
  rintro h a ⟨f, hf, u, hu, rfl⟩; exact h f hf u hu

/-- Every `T`-space is a quasi-`T`-space. -/
theorem IsTSpace.isQuasiTSpace {T : OperatorSemigroup D} {S : Set D} (hS : T.IsTSpace S) :
    T.IsQuasiTSpace S := hS.tSpan_subset_self

/-- A quasi-`T`-space is closed under all operators `f ∈ T`. -/
theorem IsQuasiTSpace.apply_mem {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) {a : D} (ha : a ∈ S) {f : D → D} (hf : f ∈ T) : f a ∈ S :=
  isQuasiTSpace_iff.mp hS f hf a ha

/-- For any quasi-`T`-space `S`, `T.tSpan S ⊆ S`. -/
theorem IsQuasiTSpace.tSpan_subset_self {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) : T.tSpan S ⊆ S := hS

/-- A quasi-`T`-space `S` satisfying `S ⊆ T.tSpan S` is a `T`-space. -/
theorem IsQuasiTSpace.isTSpace_of_subset_tSpan {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) (hsub : S ⊆ T.tSpan S) : T.IsTSpace S :=
  ⟨S, Set.Subset.antisymm hS hsub⟩

/-- When `id ∈ T`, every quasi-`T`-space is a `T`-space. -/
theorem IsQuasiTSpace.isTSpace_of_id_mem {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) (hid : id ∈ T) : T.IsTSpace S :=
  hS.isTSpace_of_subset_tSpan (T.subset_tSpan_of_id_mem hid S)

/-- Arbitrary indexed intersections of quasi-`T`-spaces are quasi-`T`-spaces. -/
theorem isQuasiTSpace_iInter {T : OperatorSemigroup D} {ι : Sort*} {S : ι → Set D}
    (h : ∀ i, T.IsQuasiTSpace (S i)) : T.IsQuasiTSpace (⋂ i, S i) := by
  rw [isQuasiTSpace_iff]; intro f hf a ha; rw [Set.mem_iInter] at ha ⊢
  exact fun i ↦ isQuasiTSpace_iff.mp (h i) f hf a (ha i)

/-- Arbitrary intersections of families of quasi-`T`-spaces are quasi-`T`-spaces. -/
theorem isQuasiTSpace_sInter {T : OperatorSemigroup D} {C : Set (Set D)}
    (h : ∀ S ∈ C, T.IsQuasiTSpace S) : T.IsQuasiTSpace (⋂₀ C) := by
  rw [isQuasiTSpace_iff]
  exact fun f hf a ha S hS ↦ isQuasiTSpace_iff.mp (h S hS) f hf a (ha S hS)

/-- Arbitrary indexed unions of quasi-`T`-spaces are quasi-`T`-spaces. -/
theorem isQuasiTSpace_iUnion {T : OperatorSemigroup D} {ι : Sort*} {S : ι → Set D}
    (h : ∀ i, T.IsQuasiTSpace (S i)) : T.IsQuasiTSpace (⋃ i, S i) := by
  rw [isQuasiTSpace_iff]; intro f hf a ha; rw [Set.mem_iUnion] at ha ⊢
  rcases ha with ⟨i, hi⟩; exact ⟨i, isQuasiTSpace_iff.mp (h i) f hf a hi⟩

/-- Binary unions of quasi-`T`-spaces are quasi-`T`-spaces. -/
theorem isQuasiTSpace_union {T : OperatorSemigroup D} {S₁ S₂ : Set D}
    (h₁ : T.IsQuasiTSpace S₁) (h₂ : T.IsQuasiTSpace S₂) : T.IsQuasiTSpace (S₁ ∪ S₂) := by
  rw [isQuasiTSpace_iff]; rintro f hf a (ha | ha)
  · exact Or.inl (h₁.apply_mem ha hf)
  · exact Or.inr (h₂.apply_mem ha hf)

/-- The empty set is a quasi-`T`-space. -/
theorem isQuasiTSpace_empty (T : OperatorSemigroup D) : T.IsQuasiTSpace ∅ := by simp

/-- The universal set `Set.univ` is a quasi-`T`-space. -/
theorem isQuasiTSpace_univ (T : OperatorSemigroup D) : T.IsQuasiTSpace Set.univ := by simp

end IsQuasiTSpace

/-! ### 3. T-Morphisms, Endomorphism Submonoids, and Automorphism Subgroups -/

section IsTMorphism

variable {D : Type*}

/-- A map `σ : S₁ → S₂` is a *`T`-morphism* if `S₁` and `S₂` are `T`-spaces and `σ` commutes
with the action of every operator `f ∈ T`. -/
def IsTMorphism (T : OperatorSemigroup D) (S₁ S₂ : Set D) (σ : S₁ → S₂) : Prop :=
  T.IsTSpace S₁ ∧ T.IsTSpace S₂ ∧
    ∀ f ∈ T, ∀ a : S₁, ∀ ha : f a.1 ∈ S₁, ((σ ⟨f a.1, ha⟩ : S₂) : D) = f (σ a).1

/-- Definitional equation for `OperatorSemigroup.IsTMorphism`. -/
theorem isTMorphism_def (T : OperatorSemigroup D) (S₁ S₂ : Set D) (σ : S₁ → S₂) :
    T.IsTMorphism S₁ S₂ σ =
      (T.IsTSpace S₁ ∧ T.IsTSpace S₂ ∧
        ∀ f ∈ T, ∀ a : S₁, ∀ ha : f a.1 ∈ S₁, ((σ ⟨f a.1, ha⟩ : S₂) : D) = f (σ a).1) := by
  rfl

/-- Characterization of `T.IsTMorphism` when `S₁` and `S₂` are known to be `T`-spaces. -/
theorem isTMorphism_iff_of_isTSpace {T : OperatorSemigroup D} {S₁ S₂ : Set D}
    (hS₁ : T.IsTSpace S₁) (hS₂ : T.IsTSpace S₂) {σ : S₁ → S₂} :
    T.IsTMorphism S₁ S₂ σ ↔
      ∀ f (hf : f ∈ T), ∀ a : S₁, ((σ ⟨f a.1, hS₁.apply_mem a.2 hf⟩ : S₂) : D) = f (σ a).1 := by
  rw [isTMorphism_def]
  exact ⟨fun h f hf a ↦ h.2.2 f hf a (hS₁.apply_mem a.2 hf),
    fun h ↦ ⟨hS₁, hS₂, fun f hf a _ ↦ h f hf a⟩⟩

/-- The domain of a `T`-morphism is a `T`-space. -/
theorem IsTMorphism.isTSpace_dom {T : OperatorSemigroup D} {S₁ S₂ : Set D} {σ : S₁ → S₂}
    (hσ : T.IsTMorphism S₁ S₂ σ) : T.IsTSpace S₁ := by rw [isTMorphism_def] at hσ; exact hσ.1

/-- The codomain of a `T`-morphism is a `T`-space. -/
theorem IsTMorphism.isTSpace_cod {T : OperatorSemigroup D} {S₁ S₂ : Set D} {σ : S₁ → S₂}
    (hσ : T.IsTMorphism S₁ S₂ σ) : T.IsTSpace S₂ := by rw [isTMorphism_def] at hσ; exact hσ.2.1

/-- Equivariance evaluation lemma for a `T`-morphism. -/
theorem IsTMorphism.coe_apply {T : OperatorSemigroup D} {S₁ S₂ : Set D} {σ : S₁ → S₂}
    (hσ : T.IsTMorphism S₁ S₂ σ) {f : D → D} (hf : f ∈ T) (a : S₁) :
    ((σ ⟨f a.1, hσ.isTSpace_dom.apply_mem a.2 hf⟩ : S₂) : D) = f (σ a).1 := by
  rw [isTMorphism_def] at hσ; exact hσ.2.2 f hf a (hσ.1.apply_mem a.2 hf)

/-- The identity map on a `T`-space is a `T`-morphism. -/
theorem IsTMorphism.id {T : OperatorSemigroup D} {S : Set D} (hS : T.IsTSpace S) :
    T.IsTMorphism S S _root_.id := by rw [isTMorphism_def]; exact ⟨hS, hS, fun _ _ _ _ ↦ rfl⟩

/-- The composition of two `T`-morphisms is a `T`-morphism. -/
theorem IsTMorphism.comp {T : OperatorSemigroup D} {S₁ S₂ S₃ : Set D}
    {τ : S₂ → S₃} {σ : S₁ → S₂}
    (hτ : T.IsTMorphism S₂ S₃ τ) (hσ : T.IsTMorphism S₁ S₂ σ) :
    T.IsTMorphism S₁ S₃ (τ ∘ σ) := by
  rw [isTMorphism_def]
  refine ⟨hσ.isTSpace_dom, hτ.isTSpace_cod, fun f hf a ha ↦ ?_⟩
  have hσa : ((σ ⟨f a.1, ha⟩ : S₂) : D) = f (σ a).1 := hσ.coe_apply hf a
  have hfa : f (σ a).1 ∈ S₂ := hσ.isTSpace_cod.apply_mem (σ a).2 hf
  have hsub : σ ⟨f a.1, ha⟩ = ⟨f (σ a).1, hfa⟩ := Subtype.ext hσa
  calc
    (((τ ∘ σ) ⟨f a.1, ha⟩ : S₃) : D) = ((τ (σ ⟨f a.1, ha⟩) : S₃) : D) := rfl
    _ = ((τ ⟨f (σ a).1, hfa⟩ : S₃) : D) := by rw [hsub]
    _ = f (τ (σ a)).1 := hτ.coe_apply hf (σ a)

/-- The inverse of a bijective `T`-morphism is a `T`-morphism. -/
theorem IsTMorphism.symm {T : OperatorSemigroup D} {S₁ S₂ : Set D} {e : S₁ ≃ S₂}
    (he : T.IsTMorphism S₁ S₂ e) : T.IsTMorphism S₂ S₁ e.symm := by
  rw [isTMorphism_def]
  refine ⟨he.isTSpace_cod, he.isTSpace_dom, fun f hf b hb ↦ ?_⟩
  have hfa : f (e.symm b).1 ∈ S₁ := he.isTSpace_dom.apply_mem (e.symm b).2 hf
  have hcoe : ((e ⟨f (e.symm b).1, hfa⟩ : S₂) : D) = f b.1 := by
    simpa [e.apply_symm_apply b] using he.coe_apply hf (e.symm b)
  have hsub : e ⟨f (e.symm b).1, hfa⟩ = ⟨f b.1, hb⟩ := Subtype.ext hcoe
  have hinj := congrArg (fun x : S₂ ↦ ((e.symm x : S₁) : D)) hsub.symm
  simpa [e.symm_apply_apply] using hinj

/-- The range in `D` of a `T`-morphism is always a quasi-`T`-space. -/
theorem IsTMorphism.isQuasiTSpace_range {T : OperatorSemigroup D} {S₁ S₂ : Set D}
    {σ : S₁ → S₂} (hσ : T.IsTMorphism S₁ S₂ σ) :
    T.IsQuasiTSpace (Set.range fun a : S₁ ↦ ((σ a : S₂) : D)) := by
  rw [isQuasiTSpace_iff]; rintro f hf _ ⟨a, rfl⟩
  exact ⟨⟨f a.1, hσ.isTSpace_dom.apply_mem a.2 hf⟩, hσ.coe_apply hf a⟩

/-- When `id ∈ T`, the range in `D` of a `T`-morphism is a `T`-space. -/
theorem IsTMorphism.isTSpace_range_of_id_mem {T : OperatorSemigroup D} {S₁ S₂ : Set D}
    {σ : S₁ → S₂} (hσ : T.IsTMorphism S₁ S₂ σ) (hid : _root_.id ∈ T) :
    T.IsTSpace (Set.range fun a : S₁ ↦ ((σ a : S₂) : D)) :=
  hσ.isQuasiTSpace_range.isTSpace_of_id_mem hid

end IsTMorphism

section EndAndAut

variable {D : Type*}

/-- The submonoid of `Function.End S` consisting of `T`-endomorphisms of a `T`-space `S`. -/
def endSubmonoid (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    Submonoid (Function.End S) where
  carrier := {σ : Function.End S |
    ∀ f (hf : f ∈ T), ∀ a : S, ((σ ⟨f a.1, hS.apply_mem a.2 hf⟩ : S) : D) = f (σ a).1}
  one_mem' _ _ _ := rfl
  mul_mem' {σ τ} hσ hτ f hf a := by
    have hτa : ((τ ⟨f a.1, hS.apply_mem a.2 hf⟩ : S) : D) = f (τ a).1 := hτ f hf a
    have hfa : f (τ a).1 ∈ S := hS.apply_mem (τ a).2 hf
    have hsub : τ ⟨f a.1, hS.apply_mem a.2 hf⟩ = ⟨f (τ a).1, hfa⟩ := Subtype.ext hτa
    change ((σ (τ ⟨f a.1, hS.apply_mem a.2 hf⟩) : S) : D) = f ((σ (τ a) : S) : D)
    rw [hsub]; exact hσ f hf (τ a)

@[simp, grind =] theorem mem_endSubmonoid_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {σ : Function.End S} :
    σ ∈ T.endSubmonoid hS ↔
      ∀ f (hf : f ∈ T), ∀ a : S, ((σ ⟨f a.1, hS.apply_mem a.2 hf⟩ : S) : D) = f (σ a).1 := by
  rfl

/-- `σ ∈ T.endSubmonoid hS` iff `σ` is a `T`-morphism `S → S`. -/
theorem mem_endSubmonoid_iff_isTMorphism {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {σ : Function.End S} :
    σ ∈ T.endSubmonoid hS ↔ T.IsTMorphism S S σ :=
  (isTMorphism_iff_of_isTSpace hS hS).symm

/-- Canonical injective monoid homomorphism embedding `Equiv.Perm S` into `Function.End S`. -/
def permToEndHom (S : Type*) : Equiv.Perm S →* Function.End S where
  toFun e := (e : S → S)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional equation for `OperatorSemigroup.permToEndHom`. -/
theorem permToEndHom_def (S : Type*) (e : Equiv.Perm S) :
    permToEndHom S e = (e : S → S) := by rfl

@[simp, grind =] theorem permToEndHom_apply (S : Type*) (e : Equiv.Perm S) (x : S) :
    permToEndHom S e x = e x := by rfl

/-- `permToEndHom S` is injective. -/
theorem permToEndHom_injective (S : Type*) : Function.Injective (permToEndHom S) :=
  fun _ _ h ↦ Equiv.Perm.ext fun x ↦ congrFun h x

/-- The subgroup of `Equiv.Perm S` consisting of `T`-automorphisms of a `T`-space `S`. -/
def autSubgroup (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    Subgroup (Equiv.Perm S) where
  toSubmonoid := (T.endSubmonoid hS).comap (permToEndHom S)
  inv_mem' {e} he := by
    rw [Submonoid.mem_carrier, Submonoid.mem_comap] at he ⊢
    exact (mem_endSubmonoid_iff_isTMorphism hS).mpr
      ((mem_endSubmonoid_iff_isTMorphism hS).mp he).symm

@[simp, grind =] theorem mem_autSubgroup_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {e : Equiv.Perm S} :
    e ∈ T.autSubgroup hS ↔
      ∀ f (hf : f ∈ T), ∀ a : S, ((e ⟨f a.1, hS.apply_mem a.2 hf⟩ : S) : D) = f (e a).1 := by
  rfl

/-- `e ∈ T.autSubgroup hS` iff `e` is a `T`-morphism `S → S`. -/
theorem mem_autSubgroup_iff_isTMorphism {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {e : Equiv.Perm S} :
    e ∈ T.autSubgroup hS ↔ T.IsTMorphism S S e :=
  (mem_autSubgroup_iff hS).trans (isTMorphism_iff_of_isTSpace hS hS).symm

/-- Every `T`-automorphism maps under `permToEndHom` into `T.endSubmonoid hS`. -/
theorem mem_endSubmonoid_of_mem_autSubgroup {T : OperatorSemigroup D} {S : Set D}
    {hS : T.IsTSpace S} {e : Equiv.Perm S} (he : e ∈ T.autSubgroup hS) :
    permToEndHom S e ∈ T.endSubmonoid hS := he

/-- The underlying submonoid of `T.autSubgroup hS` is `(T.endSubmonoid hS).comap _`. -/
theorem autSubgroup_toSubmonoid (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    (T.autSubgroup hS).toSubmonoid = (T.endSubmonoid hS).comap (permToEndHom S) := by rfl

end EndAndAut

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def posShiftSemigroup : OperatorSemigroup ℕ where
  carrier := {f : ℕ → ℕ | ∃ k : ℕ, f = fun x ↦ x + k + 1}
  comp_mem' := by
    rintro f g ⟨k, rfl⟩ ⟨m, rfl⟩; refine ⟨k + m + 1, ?_⟩; ext x; dsimp; omega

private lemma id_notMem_posShiftSemigroup : id ∉ posShiftSemigroup := by
  rintro ⟨k, hk⟩; have h0 := congrFun hk 0; dsimp at h0; omega

private lemma tSpan_singleton_zero_posShift :
    posShiftSemigroup.tSpan {0} = {x : ℕ | 0 < x} := by
  ext x; simp only [mem_tSpan_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨k, rfl⟩, u, rfl, rfl⟩; dsimp; omega
  · intro hx; refine ⟨fun y ↦ y + (x - 1) + 1, ⟨x - 1, rfl⟩, 0, rfl, ?_⟩; dsimp; omega

/-- There exists a nonempty operator semigroup `T` on `ℕ` with `id ∉ T` and a subset `S` that
is a quasi-`T`-space but not a `T`-space. -/
theorem exists_isQuasiTSpace_not_isTSpace :
    ∃ (T : OperatorSemigroup ℕ) (S : Set ℕ),
      (T : Set (ℕ → ℕ)).Nonempty ∧ id ∉ T ∧ T.IsQuasiTSpace S ∧ ¬ T.IsTSpace S := by
  refine ⟨posShiftSemigroup, Set.univ, ⟨fun x ↦ x + 1, 0, rfl⟩,
    id_notMem_posShiftSemigroup, isQuasiTSpace_univ posShiftSemigroup, ?_⟩
  rintro ⟨U, hU⟩
  have h0 : (0 : ℕ) ∈ posShiftSemigroup.tSpan U := by rw [hU]; trivial
  rcases h0 with ⟨f, ⟨k, rfl⟩, u, _, hu⟩; dsimp at hu; omega

/-- There exists an operator semigroup `T` on `ℕ` with `id ∉ T` and a `T`-space `S` whose
endomorphism submonoid contains a non-identity, non-bijective `T`-endomorphism. -/
theorem exists_nontrivial_endSubmonoid :
    ∃ (T : OperatorSemigroup ℕ) (S : Set ℕ) (hS : T.IsTSpace S) (σ : Function.End S),
      id ∉ T ∧ σ ∈ T.endSubmonoid hS ∧ σ ≠ 1 ∧ σ ∉ Set.range (permToEndHom S) := by
  let S : Set ℕ := {x : ℕ | 0 < x}
  have hS : posShiftSemigroup.IsTSpace S := ⟨{0}, tSpan_singleton_zero_posShift⟩
  let σ : Function.End S := fun a ↦ ⟨a.1 + 1, Nat.succ_pos a.1⟩
  refine ⟨posShiftSemigroup, S, hS, σ, id_notMem_posShiftSemigroup, ?_, ?_, ?_⟩
  · rw [mem_endSubmonoid_iff hS]; rintro f ⟨k, rfl⟩ a; dsimp [σ]; omega
  · intro h1
    have hval : (σ ⟨1, Nat.one_pos⟩).1 = ((1 : Function.End S) ⟨1, Nat.one_pos⟩).1 := by
      rw [h1]
    change 2 = 1 at hval; omega
  · rintro ⟨e, he⟩
    let oneS : S := ⟨1, Nat.one_pos⟩
    have hval : (σ (e.symm oneS)).1 = (permToEndHom S e (e.symm oneS)).1 := by rw [he]
    rw [permToEndHom_apply, e.apply_symm_apply] at hval
    change (e.symm oneS).1 + 1 = 1 at hval
    have hpos : 0 < (e.symm oneS).1 := (e.symm oneS).2
    omega

private def intPosShiftSemigroup : OperatorSemigroup ℤ where
  carrier := {f : ℤ → ℤ | ∃ k : ℕ, f = fun x ↦ x + (k + 1 : ℤ)}
  comp_mem' := by
    rintro f g ⟨k, rfl⟩ ⟨m, rfl⟩; refine ⟨k + m + 1, ?_⟩; ext x; dsimp; omega

private lemma id_notMem_intPosShiftSemigroup : id ∉ intPosShiftSemigroup := by
  rintro ⟨k, hk⟩; have h0 := congrFun hk 0; dsimp at h0; omega

/-- There exists an operator semigroup `T` on `ℤ` with `id ∉ T` and a `T`-space `S` admitting a
nontrivial `T`-automorphism. -/
theorem exists_nontrivial_autSubgroup :
    ∃ (T : OperatorSemigroup ℤ) (S : Set ℤ) (hS : T.IsTSpace S) (e : Equiv.Perm S),
      id ∉ T ∧ e ∈ T.autSubgroup hS ∧ e ≠ 1 ∧
        permToEndHom S e ∈ T.endSubmonoid hS ∧ permToEndHom S e ≠ 1 := by
  have hU : intPosShiftSemigroup.IsTSpace Set.univ := by
    refine ⟨Set.univ, ?_⟩; ext x
    simp only [mem_tSpan_iff, Set.mem_univ, true_and, iff_true]
    refine ⟨fun y ↦ y + 1, ⟨0, ?_⟩, x - 1, ?_⟩
    · ext y; rfl
    · dsimp; omega
  let e : Equiv.Perm (Set.univ : Set ℤ) :=
    { toFun := fun a ↦ ⟨a.1 + 1, trivial⟩
      invFun := fun a ↦ ⟨a.1 - 1, trivial⟩
      left_inv := fun a ↦ Subtype.ext (by dsimp; omega)
      right_inv := fun a ↦ Subtype.ext (by dsimp; omega) }
  have heAut : e ∈ intPosShiftSemigroup.autSubgroup hU := by
    rw [mem_autSubgroup_iff hU]; rintro f ⟨k, rfl⟩ a; dsimp [e]; omega
  have heNe : e ≠ 1 := by
    intro h1
    have hval := congrArg (fun g : Equiv.Perm (Set.univ : Set ℤ) ↦ (g ⟨0, trivial⟩).1) h1
    dsimp [e] at hval; omega
  refine ⟨intPosShiftSemigroup, Set.univ, hU, e, id_notMem_intPosShiftSemigroup,
    heAut, heNe, mem_endSubmonoid_of_mem_autSubgroup heAut, ?_⟩
  intro h1; apply heNe; apply permToEndHom_injective (Set.univ : Set ℤ); simpa using h1

private def sinkF (n : ℕ) : ℕ := if n = 0 ∨ n = 1 then 2 else 3

private def sinkG (n : ℕ) : ℕ := if n = 0 then 4 else if n = 1 then 5 else 3

private def sinkH (_n : ℕ) : ℕ := 3

private lemma sinkF_comp_ge_two {φ : ℕ → ℕ} (hφ : ∀ x, 2 ≤ φ x) : sinkF ∘ φ = sinkH := by
  ext x; have hx := hφ x; dsimp [sinkF, sinkH]; split_ifs <;> [omega; rfl]

private lemma sinkG_comp_ge_two {φ : ℕ → ℕ} (hφ : ∀ x, 2 ≤ φ x) : sinkG ∘ φ = sinkH := by
  ext x; have hx := hφ x; dsimp [sinkG, sinkH]; split_ifs <;> [omega; omega; rfl]

private def sinkSemigroup : OperatorSemigroup ℕ where
  carrier := {sinkF, sinkG, sinkH}
  comp_mem' := by
    have hge : ∀ φ ∈ ({sinkF, sinkG, sinkH} : Set (ℕ → ℕ)), ∀ x, 2 ≤ φ x := by
      rintro φ (rfl | rfl | rfl) x
      · dsimp [sinkF]; split_ifs <;> omega
      · dsimp [sinkG]; split_ifs <;> omega
      · dsimp [sinkH]; omega
    rintro f g (rfl | rfl | rfl) hg
    · rw [sinkF_comp_ge_two (hge g hg)]; simp
    · rw [sinkG_comp_ge_two (hge g hg)]; simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)

/-- The range of a `T`-morphism need not be a `T`-space when `id ∉ T`, showing sharpness of
`IsTMorphism.isTSpace_range_of_id_mem`. -/
theorem exists_isTMorphism_not_isTSpace_range :
    ∃ (T : OperatorSemigroup ℕ) (S : Set ℕ) (σ : S → S),
      T.IsTMorphism S S σ ∧ ¬ T.IsTSpace (Set.range fun a : S ↦ ((σ a : S) : ℕ)) := by
  let S : Set ℕ := sinkSemigroup.tSpan {0}
  have hS : sinkSemigroup.IsTSpace S := sinkSemigroup.isTSpace_tSpan {0}
  have hSmem : ∀ a : S, a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 := by
    rintro ⟨x, f, hf, u, hu, rfl⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    rcases hf with rfl | rfl | rfl <;> simp [sinkF, sinkG, sinkH]
  have h2 : (2 : ℕ) ∈ S := ⟨sinkF, Or.inl rfl, 0, rfl, rfl⟩
  have h3 : (3 : ℕ) ∈ S := ⟨sinkH, Or.inr (Or.inr rfl), 0, rfl, rfl⟩
  let σ : S → S := fun a ↦ ⟨if a.1 = 2 then 2 else 3, by split_ifs <;> [exact h2; exact h3]⟩
  have hmorph : sinkSemigroup.IsTMorphism S S σ := by
    refine (isTMorphism_iff_of_isTSpace hS hS).mpr ?_
    intro f hf a
    have hfa : f a.1 = 3 := by
      rcases hSmem a with ha | ha | ha <;> rcases hf with rfl | rfl | rfl <;>
        simp [ha, sinkF, sinkG, sinkH]
    have hσa : f (σ a).1 = 3 := by
      change f (if a.1 = 2 then 2 else 3) = 3
      split_ifs <;> rcases hf with rfl | rfl | rfl <;> simp [sinkF, sinkG, sinkH]
    change (if f a.1 = 2 then 2 else 3) = f (σ a).1
    rw [hfa, hσa]; rfl
  refine ⟨sinkSemigroup, S, σ, hmorph, ?_⟩
  have hrange : (Set.range fun a : S ↦ ((σ a : S) : ℕ)) = {2, 3} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      change (if a.1 = 2 then 2 else 3) = 2 ∨ (if a.1 = 2 then 2 else 3) = 3
      split_ifs <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨⟨2, h2⟩, rfl⟩; exact ⟨⟨3, h3⟩, rfl⟩]
  rw [hrange]
  rintro ⟨U, hU⟩
  by_cases h0 : (0 : ℕ) ∈ U
  · have h4U : (4 : ℕ) ∈ ({2, 3} : Set ℕ) := by
      rw [← hU]; exact ⟨sinkG, Or.inr (Or.inl rfl), 0, h0, rfl⟩
    simp at h4U
  · by_cases h1 : (1 : ℕ) ∈ U
    · have h5U : (5 : ℕ) ∈ ({2, 3} : Set ℕ) := by
        rw [← hU]; exact ⟨sinkG, Or.inr (Or.inl rfl), 1, h1, rfl⟩
      simp at h5U
    · have h2U : (2 : ℕ) ∈ sinkSemigroup.tSpan U := by rw [hU]; simp
      rcases h2U with ⟨f, hf, u, hu, hfu⟩
      have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ hu)
      have hu1 : u ≠ 1 := fun h ↦ h1 (h ▸ hu)
      rcases hf with rfl | rfl | rfl
      · dsimp [sinkF] at hfu; split_ifs at hfu <;> omega
      · dsimp [sinkG] at hfu; split_ifs at hfu <;> omega
      · dsimp [sinkH] at hfu; omega

end Witnesses

end OperatorSemigroup

end Semigroup
